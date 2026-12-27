import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2669526 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3277079) (lf 548869) (lf 548869)) (node (lf 6936696433977169445004) (lf 105565330604086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1107989974220161190) (lf 14832853147)) (node (node (lf 92919001325703) (lf 3457353) (lf 92919001325703) (lf 92919001325703)) (lf 106113677861009) (lf 4228309023) (lf 123709890896033)) (node (node (lf 1677893651) (lf 3383707) (lf 1677893651) (lf 1677893651)) (lf 10920688686960707141640) (lf 1035945575865442498) (lf 9298226494919463764140)) (node (node (lf 1253401) (lf 105563719991326) (lf 1253401) (lf 1253401)) (lf 26941189333009) (lf 14966972559) (lf 140754200461528))) (node (node (node (lf 1089541) (lf 3522845) (lf 1089541) (lf 1089541)) (node (lf 122606352326811) (lf 126456722931776) (lf 122606352326811) (lf 122606352326811)) (lf 16845889723) (lf 123709890977949)) (node (node (lf 112711552868493) (lf 3408215) (lf 112711552868493) (lf 112711552868493)) (lf 29140078370853) (lf 35738356260897) (lf 1099008066820260004)) (node (node (lf 99516071190675) (lf 117657408552976) (lf 99516071190675) (lf 99516071190675)) (lf 1433773) (lf 876621) (lf 15906513073)) (node (node (lf 7969714099905612644488) (lf 12215148598) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953460909) (lf 1008921229322190992) (lf 9445872513900345131228))) (node (node (node (lf 13221798021) (lf 3195179) (lf 13221798021) (lf 13221798021)) (node (lf 18144022437905) (lf 16643981379) (lf 18144022437905) (lf 18144022437905)) (lf 106115557187741) (lf 6510338079)) (node (node (lf 113811198828687) (lf 3514795) (lf 113811198828687) (lf 113811198828687)) (lf 125906229436549) (lf 9445602264933595480224) (lf 1108012517094375590)) (node (node (lf 30238650343447) (lf 10201096216) (lf 30238650343447) (lf 30238650343447)) (lf 11879686309) (lf 1053962173398220994) (lf 2007219)) (node (node (lf 102815008776339) (lf 1925155) (lf 102815008776339) (lf 102815008776339)) (lf 12550856883) (lf 186923151294484) (lf 17249050817))) (node (node (node (lf 11208417415) (lf 3506487) (lf 11208417415) (lf 11208417415)) (node (lf 88521357631641) (lf 16913268832) (lf 88521357631641) (lf 88521357631641)) (lf 9298023808194401697964) (lf 1843297)) (node (node (lf 7674638256168252850312) (lf 3342703) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 127005875314855) (lf 6778626117) (lf 876643)) (node (node (lf 118207768879251) (lf 105563585773596) (lf 118207768879251) (lf 118207768879251)) (lf 7449468967) (lf 14832738445) (lf 16980549813)) (node (node (lf 85837127537679366701088780) (lf 11275165736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1098981675319574676) (lf 9076770979996205891734) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3408153) (lf 548883) (lf 548883)) (node (lf 8117414155484147122316) (lf 123157516910646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9076653868811560468630) (lf 16846119067)) (node (node (lf 92919001391241) (lf 3244363) (lf 92919001391241) (lf 92919001391241)) (lf 7084274890716363292816) (lf 106115691405471) (lf 9445746397716005191840)) (node (node (lf 15944596496389) (lf 3539327) (lf 15944596496389) (lf 15944596496389)) (lf 96768366002340) (lf 581701) (lf 7449731119)) (node (node (lf 1261025489527685140) (lf 123155906297886) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 35737416572945) (lf 6510223439) (lf 16980599003))) (node (node (node (lf 4630585349) (lf 3522847) (lf 4630585349) (lf 4630585349)) (node (lf 105014031999119) (lf 16913006656) (lf 105014031999119) (lf 105014031999119)) (lf 1548349) (lf 139103322218653)) (node (node (lf 918828892453732493) (lf 3539287) (lf 918828892453732493) (lf 918828892453732493)) (lf 55528894341157) (lf 11806208975238779502624) (lf 1099008066820014244)) (node (node (lf 99516071190661) (lf 9664552976) (lf 99516071190661) (lf 99516071190661)) (lf 1532079) (lf 745539) (lf 1153052362329948336)) (node (node (lf 972865490711117960) (lf 1597475) (lf 972865490711117960) (lf 972865490711117960)) (lf 11879653521) (lf 679955) (lf 9335178535360133824700))) (node (node (node (lf 2617319431) (lf 3326251) (lf 2617319431) (lf 2617319431)) (node (lf 53328528793617) (lf 123159664394326) (lf 53328528793617) (lf 53328528793617)) (lf 139100906021021) (lf 52232641437727)) (node (node (lf 44533509398543) (lf 3391845) (lf 44533509398543) (lf 44533509398543)) (lf 8412526040113556504708) (lf 565315) (lf 843877)) (node (node (lf 47832447000599) (lf 125354526933016) (lf 47832447000599) (lf 47832447000599)) (lf 11611185293) (lf 5436448781) (lf 2023603)) (node (node (lf 837756402579759250) (lf 16644333688) (lf 837756402579759250) (lf 837756402579759250)) (lf 1482805) (lf 1540282755446358038) (lf 141303956119745))) (node (node (node (lf 1122313) (lf 3309885) (lf 1122313) (lf 1122313)) (node (lf 88521357598865) (lf 136354743648356) (lf 88521357598865) (lf 88521357598865)) (lf 4362592315) (lf 1585320401457348688)) (node (node (lf 1812127763) (lf 3539315) (lf 1812127763) (lf 1812127763)) (lf 127005338427527) (lf 112163408068740) (lf 1925347)) (node (node (lf 100615582834823) (lf 123155772080156) (lf 100615582834823) (lf 100615582834823)) (lf 12819243183) (lf 6376005711) (lf 16712130743)) (node (node (lf 88521223397517) (lf 100067638165556) (lf 88521223397517) (lf 88521223397517)) (lf 1499191) (lf 123709622509721) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 1335429) (lf 1335429)) (node (lf 52231030448159) (lf 15772074038) (lf 52231030448159) (lf 52231030448159)) (lf 8254890043) (lf 53332555816989)) (node (node (lf 756688309946753158) (lf 3391821) (lf 756688309946753158) (lf 756688309946753158)) (lf 319523) (lf 105015911309471) (lf 1859683)) (node (node (lf 1677893637) (lf 9663963152) (lf 1677893637) (lf 1677893637)) (lf 96768365985928) (lf 581641) (lf 16040714415)) (node (node (lf 84122774184073) (lf 15771877406) (lf 84122774184073) (lf 84122774184073)) (lf 11879702697) (lf 6510223377) (lf 141304224768221))) (node (node (node (lf 9463472261) (lf 3162407) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140627843104910) (lf 15033983072) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738221977645) (lf 1826911)) (node (node (lf 43432789811215) (lf 3162463) (lf 43432789811215) (lf 43432789811215)) (lf 95119098552453) (lf 106115691323553) (lf 6912794663)) (node (node (lf 810731505810817156) (lf 85772107743256) (lf 810731505810817156) (lf 810731505810817156)) (lf 1053944579064430754) (lf 1679555) (lf 1007699)) (node (node (lf 10404369013426366930962) (lf 14362632278) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 3691421747) (lf 14698569875) (lf 210014909087806))) (node (node (node (lf 4764917767) (lf 3375413) (lf 4764917767) (lf 4764917767)) (node (lf 53328528777241) (lf 15772336214) (lf 53328528777241) (lf 53328528777241)) (lf 106115557073053) (lf 123710025195679)) (node (node (lf 82209907429036952849072136) (lf 3342697) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 56628540153895) (lf 1614019) (lf 843817)) (node (node (lf 47830836371463) (lf 136349643374616) (lf 47830836371463) (lf 47830836371463)) (lf 15906218125) (lf 14027432133) (lf 1859795)) (node (node (lf 981886983952621714) (lf 100066832859176) (lf 981886983952621714) (lf 981886983952621714)) (lf 1387141674136125460) (lf 119311441748167) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 3408193) (lf 22541666164741) (lf 22541666164741)) (node (lf 123705863954577) (lf 136354877866086) (lf 123705863954577) (lf 123705863954577)) (lf 35738356146207) (lf 1585320401457250336)) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (lf 8486322024707295297670) (lf 6912925767) (lf 16980484325)) (node (node (lf 118208171532435) (lf 15771861020) (lf 118208171532435) (lf 118208171532435)) (lf 11745419407) (lf 14027448519) (lf 2039929)) (node (node (lf 103914386186381) (lf 117659824472116) (lf 103914386186381) (lf 103914386186381)) (lf 1396149973036613654) (lf 123159866687640) (lf 3244301)))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 1597575) (lf 1597575)) (node (lf 86441664369572614550765582) (lf 13087801408) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12685107355) (lf 53332555702301)) (node (node (lf 9887797121270329483268) (lf 3473749) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1368227) (lf 864796144299262110) (lf 1876069)) (node (node (lf 3557007381) (lf 100065222246416) (lf 3557007381) (lf 3557007381)) (lf 876591) (lf 663561) (lf 16040960209)) (node (node (lf 119307817394325) (lf 11275624488) (lf 119307817394325) (lf 119307817394325)) (lf 106114751766697) (lf 15101206733) (lf 141304224653533))) (node (node (node (lf 11074117765) (lf 3326247) (lf 11074117765) (lf 11074117765)) (node (lf 18144022470681) (lf 15436636262) (lf 18144022470681) (lf 18144022470681)) (lf 11658630518499585720364) (lf 6510338135)) (node (node (lf 96217938927759) (lf 3375457) (lf 96217938927759) (lf 96217938927759)) (lf 125905424130181) (lf 141300197728417) (lf 131407143297191)) (node (node (lf 17044108140563) (lf 92369177608216) (lf 17044108140563) (lf 17044108140563)) (lf 3288702989) (lf 1794255) (lf 2023669)) (node (node (lf 120407194837147) (lf 15302156388) (lf 120407194837147) (lf 120407194837147)) (lf 3691405331) (lf 186923151409220) (lf 17249050873))) (node (node (node (lf 11208302727) (lf 3522869) (lf 11208302727) (lf 11208302727)) (node (lf 35736342700049) (lf 126458870415456) (lf 35736342700049) (lf 35736342700049)) (lf 139100905971885) (lf 122610245099679)) (node (node (lf 6493974569610265067656) (lf 3244399) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 100617059377319) (lf 1613893) (lf 991273)) (node (node (lf 84023517438318590189256710) (lf 10940022812) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228259887) (lf 14832738501) (lf 16980582645)) (node (node (lf 51129505521685) (lf 117659019165736) (lf 51129505521685) (lf 51129505521685)) (lf 103915996881045) (lf 122609976533143) (lf 3260675))) (node (node (node (lf 2751602697) (lf 3547567) (lf 2751602697) (lf 2751602697)) (node (lf 123705863938201) (lf 2064491) (lf 123705863938201) (lf 123705863938201)) (lf 4228341815) (lf 123710025179297)) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (lf 26940786663433) (lf 127008023109831) (lf 16980484269)) (node (node (lf 118209782210711) (lf 10940039198) (lf 118209782210711) (lf 118209782210711)) (lf 16040452239) (lf 14966972615) (lf 140754200477940)) (node (node (lf 121506840682637) (lf 12080472116) (lf 121506840682637) (lf 121506840682637)) (lf 105015642742935) (lf 6241869851) (lf 3178773))))) (node (node (node (node (node (lf 155655) (lf 3293463) (lf 155655) (lf 155655)) (node (lf 8117288054694580748428) (lf 12214362166) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1107989974220161174) (lf 14967070931)) (node (node (lf 84122371432581) (lf 3490121) (lf 84122371432581) (lf 84122371432581)) (lf 123705863905425) (lf 4228243487) (lf 123709622460577)) (node (node (lf 29139004465171) (lf 3408255) (lf 29139004465171) (lf 29139004465171)) (lf 97318121824421) (lf 963883583311200390) (lf 1957999)) (node (node (lf 18143619768341) (lf 10603749406) (lf 18143619768341) (lf 18143619768341)) (lf 35737416622097) (lf 16040714383) (lf 2056315))) (node (node (node (lf 872488965) (lf 3359007) (lf 872488965) (lf 872488965)) (node (lf 87421577519247) (lf 12885778496) (lf 87421577519247) (lf 87421577519247)) (lf 12550824091) (lf 139103053766813)) (node (node (lf 112710479093893) (lf 3424599) (lf 112710479093893) (lf 112710479093893)) (lf 29139809902597) (lf 11806208975238779502624) (lf 1062975421309026468)) (node (node (lf 99516339626131) (lf 123154966773776) (lf 99516339626131) (lf 99516339626131)) (lf 1417379) (lf 647235) (lf 140753462198480)) (node (node (lf 972865490711134356) (lf 12885426211) (lf 972865490711134356) (lf 972865490711134356)) (lf 11879686289) (lf 1728595) (lf 9445872513900345131196))) (node (node (node (lf 7231862348606289805445) (lf 3244331) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 35736342749209) (lf 16644595832) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472891) (lf 6376087639)) (node (node (lf 783713206245908614) (lf 3539297) (lf 783713206245908614) (lf 783713206245908614)) (lf 6641602578041397330052) (lf 1153027620231053472) (lf 1108016365720617126)) (node (node (lf 47830836387863) (lf 13087473688) (lf 47830836387863) (lf 47830836387863)) (lf 12685025453) (lf 1679437) (lf 2056439)) (node (node (lf 120407194820755) (lf 1335403) (lf 120407194820755) (lf 120407194820755)) (lf 12282388627) (lf 1761367) (lf 141304224555201))) (node (node (node (lf 13355901063) (lf 3522871) (lf 13355901063) (lf 13355901063)) (node (lf 88521357631633) (lf 126459138850916) (lf 88521357631633) (lf 88521357631633)) (lf 9298023808194401632412) (lf 53332690051153)) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 127004935774343) (lf 6778560517) (lf 1007723)) (node (node (lf 87421443301511) (lf 10469531676) (lf 87421443301511) (lf 87421443301511)) (lf 7449600047) (lf 8707854109071898083468) (lf 16443547829)) (node (node (lf 85837127663781805736280084) (lf 15771959336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1098977826827436180) (lf 9076798002144061472918) (lf 3416479)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424537) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8117414157133615890572) (lf 125356540198966) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1531963) (lf 9224371956933029675162)) (node (node (lf 684626317392527492) (lf 3260747) (lf 684626317392527492) (lf 684626317392527492)) (lf 8264866511433774596240) (lf 106115691372719) (lf 9445746397716005126304)) (node (node (lf 29139004497941) (lf 83572547584016) (lf 29139004497941) (lf 29139004497941)) (lf 792726454291169416) (lf 4765294601) (lf 13503516619794991923246)) (node (node (lf 1261021641035644936) (lf 125354929586206) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11215841098488869093392) (lf 53331750412305) (lf 16980598971))) (node (node (node (lf 2483200005) (lf 3178789) (lf 2483200005) (lf 2483200005)) (node (lf 7010483411371519295630) (lf 14362001475) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738222026805) (lf 139103053652125)) (node (node (lf 918828892453707908) (lf 3178845) (lf 918828892453707908) (lf 918828892453707908)) (lf 55528894275589) (lf 1441187619047604256) (lf 1892455)) (node (node (lf 99516339626117) (lf 15771762704) (lf 99516339626117) (lf 99516339626117)) (lf 1925295) (lf 876635) (lf 140753461969072)) (node (node (lf 1269787) (lf 1335363) (lf 1269787) (lf 1269787)) (lf 12953460881) (lf 5839151123) (lf 9445872510601273245884))) (node (node (node (lf 4764803079) (lf 3178801) (lf 4764803079) (lf 4764803079)) (node (lf 53330676293663) (lf 125358687682646) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138605) (lf 6376054815)) (node (node (lf 26939175837705) (lf 3457381) (lf 26939175837705) (lf 26939175837705)) (lf 1368103) (lf 581699) (lf 6913040425)) (node (node (lf 30238650327059) (lf 126454038577176) (lf 30238650327059) (lf 30238650327059)) (lf 15906218149) (lf 6241755205) (lf 2056419)) (node (node (lf 981871590655615122) (lf 2064419) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661720085) (lf 1540278906820018198) (lf 17248821441))) (node (node (node (lf 22541666164743) (lf 3326271) (lf 22541666164743) (lf 22541666164743)) (node (lf 106113677910169) (lf 16913301604) (lf 106113677910169) (lf 106113677910169)) (lf 35738356211759) (lf 12986944728738600452128)) (node (node (lf 5570224147) (lf 3252619) (lf 5570224147) (lf 5570224147)) (lf 127005875298439) (lf 125357547602052) (lf 2056427)) (node (node (lf 118207768879239) (lf 125354795368476) (lf 118207768879239) (lf 118207768879239)) (lf 11879702671) (lf 7449747535) (lf 16577781975)) (node (node (lf 103914654638235) (lf 105565196386356) (lf 103914654638235) (lf 103914654638235)) (lf 1396149973036711974) (lf 136903762043033) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 1597573) (lf 1597573)) (node (lf 52231030431767) (lf 136351656640566) (lf 52231030431767) (lf 52231030431767)) (lf 8254873627) (lf 6241869853)) (node (node (lf 756688309946753156) (lf 3375445) (lf 756688309946753156) (lf 756688309946753156)) (lf 417827) (lf 105015642808479) (lf 106993846205060452603936802)) (node (node (lf 3556974613) (lf 10939924496) (lf 3556974613) (lf 3556974613)) (lf 385069) (lf 663621) (lf 131407143362735)) (node (node (lf 88520954929289) (lf 136350046027806) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783057) (lf 15101206735) (lf 141304224768189))) (node (node (node (lf 10000343173) (lf 3211559) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140627843072142) (lf 15301640259) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738221977629) (lf 6510338139)) (node (node (lf 9961593105863934074886) (lf 3211615) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 125905692598437) (lf 141300197744817) (lf 61029808136231)) (node (node (lf 810733704834072708) (lf 86871619387416) (lf 810733704834072708) (lf 810733704834072708)) (lf 1417261) (lf 1794253) (lf 1007667)) (node (node (lf 10404369013426501148690) (lf 15033172003) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3959857203) (lf 981902380672499858) (lf 210014908956734))) (node (node (node (lf 4765048839) (lf 3391797) (lf 4765048839) (lf 4765048839)) (node (lf 35736342732817) (lf 136353804124246) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472877) (lf 123710025162959)) (node (node (lf 114908697059469) (lf 3178861) (lf 114908697059469) (lf 114908697059469)) (lf 56628540203047) (lf 1630403) (lf 991333)) (node (node (lf 47832447049751) (lf 16912678936) (lf 47832447049751) (lf 47832447049751)) (lf 8707709976289488437388) (lf 14832771277) (lf 1859763)) (node (node (lf 1286173) (lf 105564391079976) (lf 1286173) (lf 1286173)) (lf 1387137825643986964) (lf 119311441748119) (lf 3195139))) (node (node (node (lf 1677795333) (lf 3440961) (lf 1677795333) (lf 1677795333)) (node (lf 123708011454623) (lf 16913317990) (lf 123708011454623) (lf 123708011454623)) (lf 4362592303) (lf 1585320401323032608)) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (lf 1384489) (lf 5839052807) (lf 15906676941)) (node (node (lf 118209782145171) (lf 136349911810076) (lf 118209782145171) (lf 118209782145171)) (lf 16040452263) (lf 14966989007) (lf 3080313)) (node (node (lf 121506572230797) (lf 123157382692916) (lf 121506572230797) (lf 121506572230797)) (lf 11437260579116744491030) (lf 136354006220952) (lf 3293453)))) (node (node (node (node (lf 1335443) (lf 3391773) (lf 1335443) (lf 1335443)) (node (lf 88521357615255) (lf 117660629778496) (lf 88521357615255) (lf 88521357615255)) (lf 16845873339) (lf 6241755165)) (node (node (lf 86321394720901) (lf 3490133) (lf 86321394720901) (lf 86321394720901)) (lf 1466531) (lf 864796144030826654) (lf 6778560549)) (node (node (lf 3556941829) (lf 105562780467216) (lf 3556941829) (lf 3556941829)) (lf 483363) (lf 1477224662940811272) (lf 16040960177)) (node (node (lf 119307280490633) (lf 12080021539) (lf 119307280490633) (lf 119307280490633)) (lf 97318390276241) (lf 123709085556881) (lf 141304224653501))) (node (node (node (lf 13221601413) (lf 3375401) (lf 13221601413) (lf 13221601413)) (node (lf 18144022470673) (lf 876611) (lf 18144022470673) (lf 18144022470673)) (lf 11658630518499585654812) (lf 53332690001951)) (node (node (lf 113810124972175) (lf 3408225) (lf 113810124972175) (lf 113810124972175)) (lf 99517413499013) (lf 869299194305052832) (lf 1108016365720846534)) (node (node (lf 30238247673875) (lf 98966247473176) (lf 30238247673875) (lf 30238247673875)) (lf 7315267629) (lf 1925327) (lf 2056437)) (node (node (lf 102814874558611) (lf 15435874339) (lf 102814874558611) (lf 102814874558611)) (lf 12282405043) (lf 186923151409172) (lf 141304224751841))) (node (node (node (lf 13355786375) (lf 3359031) (lf 13355786375) (lf 13355786375)) (node (lf 53328528744465) (lf 15033262176) (lf 53328528744465) (lf 53328528744465)) (lf 139100905971869) (lf 122609976598687)) (node (node (lf 7674566190327676371080) (lf 3260783) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96218610196615) (lf 630853) (lf 1621361843396968488)) (node (node (lf 84023517546408279781031942) (lf 92369446043676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3288719375) (lf 15906480325) (lf 16712114405)) (node (node (lf 51131384602653) (lf 123156577386536) (lf 51131384602653) (lf 51131384602653)) (lf 134702322458773) (lf 9076798002144061571270) (lf 3293443))) (node (node (node (lf 2751668233) (lf 3211591) (lf 2751668233) (lf 2751668233)) (node (lf 106113677893777) (lf 2064619) (lf 106113677893777) (lf 106113677893777)) (lf 4228341791) (lf 123710025113761)) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288670247) (lf 118211393151111) (lf 15906480301)) (node (node (lf 118209782145159) (lf 92369580261406) (lf 118209782145159) (lf 118209782145159)) (lf 8781505959783715618958) (lf 16040714439) (lf 1153058410315284696)) (node (node (lf 121508719763613) (lf 15772057652) (lf 121508719763613) (lf 121508719763613)) (lf 135802505322663) (lf 6376087579) (lf 3326229))))) (node (node (node (node (node (lf 548871) (lf 3326231) (lf 548871) (lf 548871)) (node (lf 8117414157133615939732) (lf 13087719478) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1107986125593821334) (lf 14967070875)) (node (node (lf 92918464454789) (lf 3162443) (lf 92918464454789) (lf 92918464454789)) (lf 123708011454617) (lf 96111964126363120197550110) (lf 9445746397716005191888)) (node (node (lf 1946329107) (lf 3441023) (lf 1946329107) (lf 1946329107)) (lf 92919941079177) (lf 1035941177349128326) (lf 7449927759)) (node (node (lf 13745439023113) (lf 13087522846) (lf 13745439023113) (lf 13745439023113)) (lf 35737416605737) (lf 8781650092566125265038) (lf 1007707))) (node (node (node (lf 1409359877) (lf 3440927) (lf 1409359877) (lf 1409359877)) (node (lf 105014032031895) (lf 15772155968) (lf 105014032031895) (lf 105014032031895)) (lf 16845856923) (lf 139103322218701)) (node (node (lf 112711552966797) (lf 3473751) (lf 112711552966797) (lf 112711552966797)) (lf 55528894308389) (lf 1441187619047702576) (lf 1099004218327990436)) (node (node (lf 86321931657349) (lf 125353990062096) (lf 86321931657349) (lf 86321931657349)) (lf 1532077) (lf 745551) (lf 140753462198448)) (node (node (lf 972861642219094152) (lf 12886237248) (lf 972861642219094152) (lf 972861642219094152)) (lf 106114751733905) (lf 712787) (lf 9445872513900345000124))) (node (node (node (lf 1105927) (lf 3260715) (lf 1105927) (lf 1105927)) (node (lf 53328528793625) (lf 2064451) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665309) (lf 52232909938719)) (node (node (lf 927837190414786694) (lf 3195235) (lf 927837190414786694) (lf 927837190414786694)) (lf 8412526040113757855906) (lf 1153027620096835744) (lf 9076870067985174806694)) (node (node (lf 30238247673863) (lf 117657945423896) (lf 30238247673863) (lf 30238247673863)) (lf 15906250925) (lf 5436448837) (lf 2023651)) (node (node (lf 120409073901723) (lf 1925283) (lf 120409073901723) (lf 120409073901723)) (lf 12550824083) (lf 52232641372183) (lf 17249018081))) (node (node (node (lf 13356032135) (lf 3359035) (lf 13356032135) (lf 13356032135)) (node (lf 106113677910173) (lf 15301697636) (lf 106113677910173) (lf 106113677910173)) (lf 1564735) (lf 53332690051105)) (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (lf 100617059360903) (lf 125907840311429) (lf 1941739)) (node (node (lf 100615985504407) (lf 13087506460) (lf 100615985504407) (lf 100615985504407)) (lf 7449468943) (lf 1695823) (lf 16712130791)) (node (node (lf 85837127663781805736230924) (lf 136350717116456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9002857884217955877012) (lf 9076798001593970114710) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 3473689) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 126456051843126) (lf 1302559) (lf 1302559)) (lf 4228358203) (lf 1810525)) (node (node (lf 756683911430455428) (lf 3293515) (lf 756683911430455428) (lf 756683911430455428)) (lf 1335331) (lf 106115691372703) (lf 9445746397715736690848)) (node (node (lf 1946361877) (lf 85771570872336) (lf 1946361877) (lf 1946361877)) (lf 92919873962120) (lf 663623) (lf 16040911055)) (node (node (lf 1261025489527685128) (lf 126454441230366) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106114751783081) (lf 6510223437) (lf 16846119099))) (node (node (node (lf 4630683653) (lf 3227941) (lf 4630683653) (lf 4630683653)) (node (lf 8191075032088930599054) (lf 14362894422) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738222026781) (lf 1135030266232520908)) (node (node (lf 1171471) (lf 3195229) (lf 1171471) (lf 1171471)) (lf 88255274378863047984037892) (lf 1441187618913386528) (lf 7449927751)) (node (node (lf 702645114753925252) (lf 136349106503696) (lf 702645114753925252) (lf 702645114753925252)) (lf 1532067) (lf 12175328519692063703106) (lf 140753327751344)) (node (node (lf 32437673631771) (lf 1597603) (lf 32437673631771) (lf 32437673631771)) (lf 7084346957107568115856) (lf 14698602707) (lf 8255168575))) (node (node (node (lf 1543626759) (lf 3211569) (lf 1543626759) (lf 1543626759)) (node (lf 18143888220177) (lf 126458199326806) (lf 18143888220177) (lf 18143888220177)) (lf 106115557138589) (lf 105784551419033653416149022)) (node (node (lf 44531361882121) (lf 3457383) (lf 44531361882121) (lf 44531361882121)) (lf 30239724216359) (lf 680003) (lf 991335)) (node (node (lf 47832446984211) (lf 10201423896) (lf 47832446984211) (lf 47832446984211)) (lf 12684992653) (lf 5167947789) (lf 2056403)) (node (node (lf 981886983952629915) (lf 2064547) (lf 981886983952629915) (lf 981886983952629915)) (lf 11363464594523139899412) (lf 1540282755446259734) (lf 1157563659344150720))) (node (node (node (lf 1677795335) (lf 3350935) (lf 1677795335) (lf 1677795335)) (node (lf 123705863954585) (lf 15435915366) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211743) (lf 1585320401457348640)) (node (node (lf 10134659219) (lf 3375481) (lf 10134659219) (lf 10134659219)) (lf 6715398561535624495238) (lf 1630279) (lf 1941613)) (node (node (lf 118209782161559) (lf 126454307012636) (lf 118209782161559) (lf 118209782161559)) (lf 16040468655) (lf 5436465167) (lf 16577781943)) (node (node (lf 121506840682651) (lf 12080144436) (lf 121506840682651) (lf 121506840682651)) (lf 1396149973036711958) (lf 136904298930329) (lf 3457287)))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 1204359) (lf 1204359)) (node (lf 86441664369572614550798358) (lf 16912924726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178124558541550665754) (lf 6510321741)) (node (node (lf 24740957921293) (lf 3391829) (lf 24740957921293) (lf 24740957921293)) (lf 811043) (lf 864796144299327662) (lf 15504023779)) (node (node (lf 29139004465157) (lf 92368640737296) (lf 29139004465157) (lf 29139004465157)) (lf 483373) (lf 5436383241) (lf 1076488969238724782)) (node (node (lf 119307817394327) (lf 16912728094) (lf 119307817394327) (lf 119307817394327)) (lf 12953460911) (lf 123709085573265) (lf 139105067180253))) (node (node (node (lf 11074084997) (lf 3227943) (lf 11074084997) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 15302418532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738221912093) (lf 53332690034719)) (node (node (lf 87420906365063) (lf 3318163) (lf 87420906365063) (lf 87420906365063)) (lf 99517145063557) (lf 141300197744801) (lf 13208364209366475784230)) (node (node (lf 810733705035423876) (lf 10200834072) (lf 810733705035423876) (lf 810733705035423876)) (lf 3288703013) (lf 1925325) (lf 679987)) (node (node (lf 87421711769747) (lf 15033720928) (lf 87421711769747) (lf 87421711769747)) (lf 3557187603) (lf 6241804309) (lf 210014103650366))) (node (node (node (lf 79187223900077411688054791) (lf 3424565) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 53328528777233) (lf 16913186902) (lf 53328528777233) (lf 53328528777233)) (lf 139101174472861) (lf 123710025162911)) (node (node (lf 114908697059465) (lf 3342701) (lf 114908697059465) (lf 114908697059465)) (lf 56628540137479) (lf 1728707) (lf 8120999977)) (node (node (lf 47832446984199) (lf 86871887822876) (lf 47832446984199) (lf 47832446984199)) (lf 1433647) (lf 15906513101) (lf 1728691)) (node (node (lf 51129237069845) (lf 11274838056) (lf 51129237069845) (lf 51129237069845)) (lf 11363464594523139899412) (lf 122610110881991) (lf 3227907))) (node (node (node (lf 22541666230281) (lf 3506497) (lf 22541666230281) (lf 22541666230281)) (node (lf 88521223381137) (lf 16643981419) (lf 88521223381137) (lf 88521223381137)) (lf 4362592287) (lf 123710025212065)) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (lf 26940786663461) (lf 56630687883271) (lf 15906676909)) (node (node (lf 100615985488007) (lf 16912711708) (lf 100615985488007) (lf 100615985488007)) (lf 12819226767) (lf 16040730831) (lf 141303956283609)) (node (node (lf 88521223348365) (lf 125356405981236) (lf 88521223348365) (lf 88521223348365)) (lf 105015642841255) (lf 136354476007576) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3440925) (lf 1597587) (lf 1597587)) (node (lf 88521357615247) (lf 123158187999296) (lf 88521357615247) (lf 88521357615247)) (lf 12819325107) (lf 12839366271999406604316)) (node (node (lf 95118293082253) (lf 3539285) (lf 95118293082253) (lf 95118293082253)) (lf 1859747) (lf 860289795624386718) (lf 13134568224772871192612)) (node (node (lf 83417800140907063963435012) (lf 9664225296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 876603) (lf 630851) (lf 17248936113)) (node (node (lf 119307817394313) (lf 12080930868) (lf 119307817394313) (lf 119307817394313)) (lf 11879686313) (lf 14027432081) (lf 141304224522429))) (node (node (node (lf 11074183301) (lf 3506473) (lf 11074183301) (lf 11074183301)) (node (lf 35736342749213) (lf 1925187) (lf 35736342749213) (lf 35736342749213)) (lf 11658617006051033448476) (lf 6510338127)) (node (node (lf 96217938911367) (lf 3440993) (lf 96217938911367) (lf 96217938911367)) (lf 125906229502117) (lf 1153027620231151792) (lf 1108016365720846502)) (node (node (lf 47830433718291) (lf 100065759117336) (lf 47830433718291) (lf 47830433718291)) (lf 4094009381) (lf 1794243) (lf 2007267)) (node (node (lf 120407060603027) (lf 15436374118) (lf 120407060603027) (lf 120407060603027)) (lf 12550840499) (lf 186922480205844) (lf 141304224751809))) (node (node (node (lf 11208351879) (lf 3408183) (lf 11208351879) (lf 11208351879)) (node (lf 53330676293657) (lf 15772418144) (lf 53330676293657) (lf 53330676293657)) (lf 139100905906333) (lf 1008928926708973774)) (node (node (lf 7674638247921714299016) (lf 3285391) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 127005338443943) (lf 827461) (lf 893035)) (node (node (lf 87421443301523) (lf 98966515908636) (lf 87421443301523) (lf 87421443301523)) (lf 7449485359) (lf 13758931085) (lf 16712114357)) (node (node (lf 51131384569877) (lf 125355600674856) (lf 51131384569877) (lf 51131384569877)) (lf 846776247694688404) (lf 8191327264458147414166) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 3375433) (lf 84122371432583) (lf 84122371432583)) (node (lf 123705863938193) (lf 16913465464) (lf 123705863938193) (lf 123705863938193)) (lf 34638307647519) (lf 141302345490593)) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (lf 3288670245) (lf 127007486173319) (lf 139104127590605)) (node (node (lf 6715326495144419672198) (lf 98966650126366) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1450033) (lf 13893165199) (lf 136905708437720)) (node (node (lf 121506572181645) (lf 136351522422836) (lf 121506572181645) (lf 121506572181645)) (lf 135801968320663) (lf 8255135771) (lf 3211543))))) (node (node (node (node (node (lf 286739) (lf 3375385) (lf 286739) (lf 286739)) (node (lf 8117414157133615939724) (lf 117659958689846) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1107989974220062870) (lf 14698569883)) (node (node (lf 92919001325701) (lf 3195211) (lf 92919001325701) (lf 92919001325701)) (lf 123708011454609) (lf 106115691405495) (lf 8302034753247350751392)) (node (node (lf 3556941843) (lf 3506559) (lf 3556941843) (lf 3556941843)) (lf 792726454291169416) (lf 1035945575395639430) (lf 7449927727)) (node (node (lf 10330320810210796666888) (lf 117658348077086) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 26941055115281) (lf 1712209) (lf 1007675))) (node (node (node (lf 2483101701) (lf 3490079) (lf 2483101701) (lf 2483101701)) (node (lf 105014032031887) (lf 136352327729216) (lf 105014032031887) (lf 105014032031887)) (lf 9224227824150620029082) (lf 123709890863261)) (node (node (lf 918828891648401540) (lf 3490135) (lf 918828891648401540) (lf 918828891648401540)) (lf 29140078338053) (lf 1441187619047702560) (lf 9003074083391570215076)) (node (node (lf 99516339658901) (lf 126453501706256) (lf 99516339658901) (lf 99516339658901)) (lf 1925293) (lf 876623) (lf 130857723101360)) (node (node (lf 972865490711134344) (lf 548899) (lf 972865490711134344) (lf 972865490711134344)) (lf 12953460905) (lf 745555) (lf 9445872513899808129212))) (node (node (node (lf 1543577607) (lf 3309867) (lf 1543577607) (lf 1543577607)) (node (lf 35736342749201) (lf 2064579) (lf 35736342749201) (lf 35736342749201)) (lf 139100906021045) (lf 6376054863)) (node (node (lf 927837191354310790) (lf 3342691) (lf 927837191354310790) (lf 927837191354310790)) (lf 8412490009117514285188) (lf 1597507) (lf 8121016421)) (node (node (lf 47830433718279) (lf 123155503644696) (lf 47830433718279) (lf 47830433718279)) (lf 12684992677) (lf 6241787981) (lf 2023635)) (node (node (lf 120409073868947) (lf 16643981347) (lf 120409073868947) (lf 120409073868947)) (lf 6863008549520194945170) (lf 1540282755446358086) (lf 17249018049))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123705863954589) (lf 15772450916) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244535) (lf 53332689952801)) (node (node (lf 1543675923) (lf 3391859) (lf 1543675923) (lf 1543675923)) (lf 127005875364007) (lf 125358017388738) (lf 1958123)) (node (node (lf 118208171548823) (lf 117658213859356) (lf 118208171548823) (lf 118208171548823)) (lf 11879702695) (lf 5436465223) (lf 16712130775)) (node (node (lf 88521223397525) (lf 16912810024) (lf 88521223397525) (lf 88521223397525)) (lf 1098981675319459988) (lf 136904298930391) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 1204357) (lf 1204357)) (node (lf 52229017165847) (lf 12214689846) (lf 52229017165847) (lf 52229017165847)) (lf 4094124083) (lf 6510321755)) (node (node (lf 756688309476966532) (lf 3342667) (lf 756688309476966532) (lf 756688309476966532)) (lf 303139) (lf 106115691307167) (lf 9445746396616225063072)) (node (node (lf 29138736029701) (lf 86871082516496) (lf 29138736029701) (lf 29138736029701)) (lf 96768366002312) (lf 5436399625) (lf 16040911023)) (node (node (lf 1261025489527668744) (lf 10604077086) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 97318524493969) (lf 53331750395921) (lf 1135045110511911098))) (node (node (node (lf 4630814725) (lf 3309861) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140627843104918) (lf 15033172035) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 1008927827197264028)) (node (node (lf 25840603766799) (lf 3342685) (lf 25840603766799) (lf 25840603766799)) (lf 99517413531813) (lf 106115691421857) (lf 7449927719)) (node (node (lf 810733705035423890) (lf 16912613392) (lf 810733705035423890) (lf 810733705035423890)) (lf 1925307) (lf 1695949) (lf 1007715)) (node (node (lf 50029859676187) (lf 14362001443) (lf 50029859676187) (lf 50029859676187)) (lf 1466419) (lf 14430134419) (lf 210014909087838))) (node (node (node (lf 2617434119) (lf 3309873) (lf 2617434119) (lf 2617434119)) (node (lf 35736342732825) (lf 14362173526) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472885) (lf 123710025195735)) (node (node (lf 44533509398537) (lf 3309929) (lf 44533509398537) (lf 44533509398537)) (lf 30239321546759) (lf 811075) (lf 8121016361)) (node (node (lf 30238650327047) (lf 15771828248) (lf 30238650327047) (lf 30238650327047)) (lf 15906349229) (lf 100344827939109294114897932) (lf 2056371)) (node (node (lf 981886983818403986) (lf 98967321215016) (lf 981886983818403986) (lf 981886983818403986)) (lf 1387141674136125476) (lf 12617996332616565440534) (lf 3162371))) (node (node (node (lf 13745036271621) (lf 3375425) (lf 13745036271621) (lf 13745036271621)) (node (lf 106113677910161) (lf 15772467302) (lf 106113677910161) (lf 106113677910161)) (lf 4362592311) (lf 12986944728738600452128)) (node (node (lf 10403094675) (lf 3408249) (lf 10403094675) (lf 10403094675)) (lf 8486285992611741450374) (lf 5839118407) (lf 1639370194860736556)) (node (node (lf 100615985488019) (lf 10469859356) (lf 100615985488019) (lf 100615985488019)) (lf 12819226791) (lf 7449731143) (lf 16577650871)) (node (node (lf 86322065875085) (lf 13087703092) (lf 86322065875085) (lf 86322065875085)) (lf 1396146124410372118) (lf 136354476007638) (lf 3178765)))) (node (node (node (node (lf 1335431) (lf 3326235) (lf 1335431) (lf 1335431)) (node (lf 86441664369572614550798350) (lf 12885450816) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12819341499) (lf 6510321693)) (node (node (lf 42333143965709) (lf 3424597) (lf 42333143965709) (lf 42333143965709)) (lf 1351843) (lf 864796144299327646) (lf 8634112179769926238370)) (node (node (lf 1946329093) (lf 98965710602256) (lf 1946329093) (lf 1946329093)) (lf 483375) (lf 565257) (lf 17248936173)) (node (node (lf 119307280507017) (lf 11274616867) (lf 119307280507017) (lf 119307280507017)) (lf 11879702673) (lf 14027448465) (lf 139105067049149))) (node (node (node (lf 13221568645) (lf 3309863) (lf 13221568645) (lf 13221568645)) (node (lf 1318945) (lf 15435874371) (lf 1318945) (lf 1318945)) (lf 33538661785629) (lf 53332690001999)) (node (node (lf 113809185431687) (lf 3342687) (lf 113809185431687) (lf 113809185431687)) (lf 125906229469349) (lf 106115557105825) (lf 127008828350631)) (node (node (lf 1237015) (lf 10939990040) (lf 1237015) (lf 1237015)) (lf 4094042157) (lf 1695939) (lf 1666398938913718322)) (node (node (lf 102815008792731) (lf 15301640227) (lf 102815008792731) (lf 102815008792731)) (lf 3959873587) (lf 6241689621) (lf 1720442135247568958))) (node (node (node (lf 10134560903) (lf 3506485) (lf 10134560903) (lf 10134560903)) (node (lf 53330676293661) (lf 125359358771296) (lf 53330676293661) (lf 53330676293661)) (lf 103915996946589) (lf 123710025097375)) (node (node (lf 114908697043081) (lf 3211631) (lf 114908697043081) (lf 114908697043081)) (lf 88859811084653856798556166) (lf 1859779) (lf 827433)) (node (node (lf 84022336846697872777953286) (lf 10469269532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3288719399) (lf 14027432077) (lf 9224480056518695862450)) (node (node (lf 33537319477269) (lf 13087604776) (lf 33537319477269) (lf 33537319477269)) (lf 1387141674136010772) (lf 119311441649815) (lf 3252619))) (node (node (node (lf 1677860873) (lf 3522881) (lf 1677860873) (lf 1677860873)) (node (lf 106113677893785) (lf 16644923512) (lf 106113677893785) (lf 106113677893785)) (lf 34638576148511) (lf 123710025179345)) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (lf 22542605918217) (lf 98531217821735768159698950) (lf 16980484301)) (node (node (lf 118208171532423) (lf 10603487262) (lf 118208171532423) (lf 118208171532423)) (lf 16040583343) (lf 14027448463) (lf 1153058410315284696)) (node (node (lf 121506840682645) (lf 126455917625396) (lf 121506840682645) (lf 121506840682645)) (lf 105015642841239) (lf 1794139) (lf 3522833)))) (node (node (node (node (lf 873787397950718084) (lf 3490077) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 105014166282395) (lf 125357211287616) (lf 105014166282395) (lf 105014166282395)) (lf 12819325083) (lf 139103322218715)) (node (node (lf 112710479126669) (lf 3359063) (lf 112710479126669) (lf 112710479126669)) (lf 1351717) (lf 1581121) (lf 1099008066820260036)) (node (node (lf 86321931657363) (lf 13087408144) (lf 86321931657363) (lf 86321931657363)) (lf 10994736881380318609442) (lf 745549) (lf 17248919729)) (node (node (lf 720660063086346376) (lf 12214255651) (lf 720660063086346376) (lf 720660063086346376)) (lf 106114751766673) (lf 15101206673) (lf 139104127525053))) (node (node (node (lf 13221666949) (lf 3162411) (lf 13221666949) (lf 13221666949)) (node (lf 53328528793629) (lf 1597547) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187765) (lf 53332689936415)) (node (node (lf 113810124955783) (lf 3490145) (lf 113810124955783) (lf 113810124955783)) (lf 125905692565637) (lf 1153027620231151776) (lf 1071983720075411622)) (node (node (lf 17044108140551) (lf 105563317338136) (lf 17044108140551) (lf 17044108140551)) (lf 4094009357) (lf 1925339) (lf 2007251)) (node (node (lf 120409073885339) (lf 876579) (lf 120409073885339) (lf 120409073885339)) (lf 12148170899) (lf 1531274456344330260) (lf 17249050849))) (node (node (node (lf 13355835527) (lf 3424567) (lf 13355835527) (lf 13355835527)) (node (lf 53330676293649) (lf 136354475212896) (lf 53330676293649) (lf 53330676293649)) (lf 7084401006900703232156) (lf 1008928926708908190)) (node (node (lf 7674638256168252850316) (lf 3309935) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 100616656707719) (lf 565253) (lf 909419)) (node (node (lf 100615582834835) (lf 100066027552796) (lf 100615582834835) (lf 100615582834835)) (lf 4228243495) (lf 15906611405) (lf 16980549861)) (node (node (lf 85835946946058649289785356) (lf 126455112319016) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1098981675319574692) (lf 9076798002144061571222) (lf 3326211))) (node (node (node (lf 92918464454791) (lf 3408201) (lf 92918464454791) (lf 92918464454791)) (lf 123708011454621) (lf 4228309039) (lf 123709890961569)) (node (node (lf 15944596496403) (lf 3359103) (lf 15944596496403) (lf 15944596496403)) (lf 3288670217) (lf 127008023044231) (lf 139104127590573)) (node (node (lf 7896026205551422750854) (lf 100066161770526) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737416622121) (lf 16040845519) (lf 140754200477912)) (node (node (lf 121508719730829) (lf 16912908340) (lf 121508719730829) (lf 121508719730829)) (lf 855784546461073558) (lf 14967087323) (lf 3227927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a53fc4f10b8d 0x101a540c14d02aa 0x22f21ffc3ff0e92 0x19b4203c80b11e6) (w 0xf743a083e69507 0x4ac15d845707bb 0x2a161dd84028577 0x2a1e09582b507b9)) (q (w 0x802544c5a50b91 0x1eca545c3470692 0x18c2c24a8d8e62 0xdb40e886570466) (w 0x2322547c32906d2 0x1cec3d348c991fa 0x44c1e847a78f56 0xf82548c3b10f57))) (q (q (w 0x240444f4a93889a 0x2a5e480885a952b 0x6241f68a99900e 0x2a760898a9b8762) (w 0x2a7e2ae85590411 0x1a8e351873d0d51 0xc7c23f82cd07d5 0x1f5c4158843055a)) (q (w 0x2c3e787d50fa2 0xde61bc80c48d53 0x2a863a487530d79 0x742551c1490311) (w 0x2a96101820b0832 0xfb2553ca95100d 0x2aae3d98aa98e66 0x1f943f3890510c2)))) (q (q (q (w 0x1722556c8a3114e 0xec41f64aaf8e6a 0x1252559c1531563 0x16ea55ac3c50786) (w 0x4a400f4ab78b4a 0x1dac2824ab98242 0x23fa55dc5dd0bbe 0x54c2e54abd9202)) (q (w 0x1722560c5a5157f 0x16940a9864b155a 0x17743a385e29587 0x1fac47f87b48bbb) (w 0x27fc37889f48bc7 0x1d743b08a7c958b 0x1ef43dd8a1c958f 0x29843e48a289593))) (q (q (w 0x1d0c3d04ac99592 0x28a413989949597 0x9b40d34acd94c2 0x12242478330959f) (w 0x22ec47e881a95a3 0x23fc48088ec9037 0x24044494ad38ee6 0x9cc5134ad5913e)) (q (w 0x207256bca5f1326 0x79456cc85511e6 0x23f443843cd879a 0x1e0439c877e95b7) (w 0x1e0647d88868eff 0x23fc56ec9011171 0x16f2570c67115bf 0x16942e38ae395aa))))) (q (q (q (q (w 0x1fac472873695cb 0x2b9e3ac877691cb 0x2ba63f588ff0f65 0x23cc42a4aeb90de) (w 0x1f8c45d866e90ab 0x2bbe45c867095db 0x2252578ca9710a1 0x2bd645d8af391fa)) (q (w 0x1dca57bc6f10d3d 0x227a57cc7e511e2 0x2bee3358add95ba 0x22e257ecadd0b8d) (w 0x230445f4aff8bc6 0x19c4580c875117f 0x2c1656d88529607 0x104c0d94b078946))) (q (q (w 0x1dbc20144138bfa 0x2bb657688948bfb 0x207444bc8f3112d 0xf4a584c1e50b7e) (w 0x2c2e44d87e710ae 0x1eba586c6550bbd 0x22ec3394b0f8e62 0x22f2588c8950fc6)) (q (w 0x2b843d948bd95f2 0x2c5623787b29627 0x1dca58bc90110dd 0x225458cc7e311de) (w 0x2be657c88729637 0x1b1c52b4b1d8956 0x1fac43784aa963f 0x1ff40ab4b2191fe)))) (q (q (q (w 0x17ec2fc866e82af 0x19be54b886e8bf3 0xcc2591c74907c1 0x2c644294b258732) (w 0xec4593c3d31633 0x2cae23784aa9653 0xe9c2624b2d95f2 0x2cc6130822c965f)) (q (w 0x19ca599c3b107a5 0x206e30b81e11036 0x2cd620187410ef9 0x2cde3ae875913fd) (w 0x1ec259cc7690ef9 0x1bc43d34b3b8e66 0x1f763ee8802967b 0x200e3a0874f0f45))) (q (q (w 0x223240fc7e7103d 0xc7c2968847116a 0x2d063b3877a967f 0x2d0e3b0875913f9) (w 0xf825a2c2df0809 0x113c3d24b47877e 0x1e925a5c7611693 0x77c5a6c60d0852)) (q (w 0x1f844244b4f83c2 0x1cfc2f04849863e 0x2d4e54685c696a3 0x19a5aac2df07fd) (w 0x1d843d24b5785be 0x1e2c1984b5988b6 0x2d7631c867096b7 0x10123ffc8eb0ffd)))))) (q (q (q (q (q (w 0x2d863be8b5f8e82 0x25ea5b1c2611325 0xeec1f04b6584c2 0x20163f0880496cf) (w 0x214a5b4c3410661 0x290c00f4b6b91fa 0x1cfc3d24a439392 0x2dbe37b87a696db)) (q (w 0x230442b4b718c56 0x2c2c2de4b739136 0xf825bac3b11617 0xb641ff4b7788b6) (w 0x2dee58b88fe96f3 0x1702590cb210f69 0x230444d4b119622 0x2df65b985bc9137))) (q (q (w 0x2dfe15b83a70621 0xc3233ec67d0f49 0x23c25c0c2970532 0x23ba478c87311e6) (w 0x2e0e3b985bd15e6 0xd141984b858b4a 0x12262478489170f 0x1eca5c4c6550bb9)) (q (w 0x1bc43914b8b8f0a 0x1d1c3aa8404971b 0x2e4639987b2971f 0x1a125c9c7890c15) (w 0x1bc43924b958c4a 0x2e6639a85bc972f 0xc3a423c847063d 0x18a45ac4b9b85c6)))) (q (q (q (w 0x2e7e3a087a0973b 0x2e862d881bd0c15 0x1caa5d1c7030f69 0xe743964ba5874e) (w 0x2a342e44ba78df2 0x25e44c2801e9753 0x2eae3b78404930b 0x2eb614c829b1342)) (q (w 0x2ebe1dd876116ed 0x13125d8c3a7061d 0x129a5d9c27708aa 0x11bc2534bb58cde) (w 0x214c3f18871176f 0x6a25dcc3b107a2 0xfaa5ddc23700d2 0x47c00f4bbd88de))) (q (q (w 0x2ed41f54bbf824a 0x10cc1d88bb588de 0x4940d44bc184ae 0x15e4302865c9787) (w 0x1d5a32ec2330456 0x18e42e34bc58f1a 0x2f263f5889f178f 0x24ca5e5c73507a1)) (q (w 0x1e0446b4bcd8496 0x2d4a3c0c70b0a5a 0x1f943f38905114e 0x18e41f5885f10c2) (w 0x23cc45147e788de 0x171c5e8c905179f 0x1f9c3998735162a 0x11d425547e78c72))))) (q (q (q (q (w 0x23cc42f4bd38496 0x1f525eac90510bf 0x2c4218bd791d6 0x111c22c833097b3) (w 0x2c5eb888897b7 0x10843c74bd78a5a 0x2f761e187570806 0x1d5c07d84250f1d)) (q (w 0xec41e74bdf877e 0x2f8e1dd83e297c3 0x254a5f2cbc91125 0x2141884be78eb2) (w 0x6e4311860a97d3 0x2fb637e86a097d7 0x2fbe1e2878b0ead 0xfaa5f8c42907c1))) (q (q (w 0x11741984bf38762 0x2fde1058bf58892 0x1eca5fcc2b70d41 0x19045894bfb95be) (w 0x107c24a4b1388ea 0x1f7a5fec233045a 0x1c7c18847df8fc2 0xcc23f0c2b70d42)) (q (w 0xf842488bff868e 0x30061dd8a8507c6 0x1a7a601c3c10ead 0x254a602c5b909b2) (w 0x23044534c078f72 0x2d1a605c8611813 0x2a1c00f8b478246 0x303e3c187b2981b)))) (q (q (q (w 0x2eba608c3c10661 0x11bc5f94c138256 0x305e3c48756982b 0x306630b81190b75) (w 0x252260dc75d0ef1 0x1d943bc4c1d8dae 0x12fa603cc07183f 0x1b5c49c4c21890e)) (q (w 0x2f9e5f38c069847 0x2c063368b01094d 0x287a57ecafd0cd9 0x2bd43364c0789ba) (w 0x309e3ad8776984b 0x171a614c4290981 0x2c142534c2b8b4a 0x302c1f74b0587a2))) (q (q (w 0x220e4608882985b 0x63c408c7e91021 0x130c2288ad0985f 0x12fa618c265098a) (w 0xe641988ad10882 0x30d626e85c09867 0x16e2619c2651865 0x4344ae4c3789ba)) (q (w 0x30ee3ad87789873 0x30f63eb87d50015 0x63a61fc75b0d3d 0x2f942dd4c419012) (w 0x17c43bf4be58b4a 0x31163b28c3a9887 0x12f2623c6d7143d 0x16ea624c36f06ce))))))) (q (q (q (q (q (q (w 0x63a625c3d30e6a 0x1b5c4fa4a839506 0x1cac2aa8700989b 0x6dc11747018e4a) (w 0x314603a818c989f 0x314e31c8641130d 0x1c9c020855109d1 0x16b45e24c558d42)) (q (w 0x1bcc198854118af 0x238262cc6e50dea 0x23ec3e94c5b9092 0x1b7c385800b11ae) (w 0x1ec414981450c7a 0x31761f583f1162a 0x12aa62fc0fd17e1 0x30442014c6186fa))) (q (q (w 0x3162631c29905ce 0xa641738c6307ea 0x30fa62cc6e50dea 0x2f7262ac75b18aa) (w 0x7c27485330a6a 0x316461f86a10082 0x316602084ea97bb 0xf7a632c0fd0b81)) (q (w 0x10843ab4c678776 0xcc463183c118d3 0x218a635c2e70532 0xefc00f48638fd2) (w 0x31be16e833098db 0x2162638c1131665 0x2f6418f47e98fd2 0x2f6615e8c6690b3)))) (q (q (q (w 0x1a9401b855b09d1 0x1d7415b87e10d42 0xa7c26c86a48fc3 0x210e421831e98e7) (w 0xcc263ac8890a59 0x11141984c77887e 0xad46364c7988ae 0x182a636c3e707c2)) (q (w 0x1a40c74c7b8372 0x31fe30b8b1098fb 0x320642988fd1011 0xf4a641c759183d) (w 0x1f8c42988951732 0x32160c7880910a7 0xf82643c03d07c1 0x1ee46414c89868e))) (q (q (w 0x323608983d29917 0x323e0a084811539 0x1d64648c7b90ef1 0x1a41be83109927) (w 0x325e3b28c90992b 0x32663ac87bd0ef1 0xcc264dc7b91835 0x238c4404c9d8576)) (q (w 0x30e60898c389103 0x2c521e3c0f7078d 0x23fc5de8c9f8e66 0x328e3f58ca190b6) (w 0x329612e86711172 0x82a653c245191d 0x22542e04ca98136 0x1dc48a4cab8fc6))))) (q (q (q (q (w 0x101c3394cad80f6 0x1bfc3504caf831e 0x32ce26c85bc9963 0x1df265ac14107e1) (w 0x2a640c74cb78eb2 0x258265cc11317e6 0x2ef265dc25d04a2 0x183c5eb4cbd9722)) (q (w 0x19b40808111028a 0x201c45c818f031a 0x16342c48ca10fd6 0x63265fc25d194a) (w 0x2f7a660c3f11532 0x7c2d781c301de 0xdbc62e82350042 0x1ccc14c835506e2))) (q (q (w 0xfc409b8bbd0772 0x20225efc46f0596 0x63c2de8cc395e6 0x16e2662c11100e6) (w 0x14b444a8cc78c2a 0x1f5c43888890fc6 0x2c1ae87d50956 0x29ac26e8cc518ba)) (q (w 0x1ec45ef82ed0fc2 0xee44ff8b37028a 0x18f44ca87330e6a 0x2fcc1f886310c66) (w 0x23fc6508cb5177a 0xa643b286ab10b6 0x272c53d8a790596 0x2854237825d148a)))) (q (q (q (w 0x1f443e7800a8faf 0x27fc1d78c5e8f9f 0x29aa3e8c3b1166e 0x1ec26e89e70fc2) (w 0x27fc3e8818f0b7a 0x19ca3e8c7350762 0x1ec0c785130b6e 0x32344ff87e113ce)) (q (w 0x29ac3ad86a5053e 0x8d22dbc4d909ba 0x190409b89950372 0xdbc65f818d0c62) (w 0xbb42a0807b06e2 0x31543f086f313ce 0x29ec53c82cb0532 0x285412e8a451396))) (q (q (w 0x1b5c63689e68fc3 0x4344ba87e114d6 0x19414c84d301fa 0x30344ba47e18eba) (w 0x170403d861713ce 0x134c3ae87e1031e 0x1f8612e80650532 0x1ec14f831113cd)) (q (w 0x27fc65c8c8d00d2 0xb2c26985b70fc2 0x1f4450a846f04ba 0x12ac253837d0852) (w 0x214443788931172 0x134c3eb87eb100e 0x13e435b86b900ca 0x16de50a846f04ba)))))) (q (q (q (q (q (w 0x34c3bb85d70459 0x6e430582070e76 0x16b44ca897504c6 0x18c4320860d0c2e) (w 0x329433985a10a82 0x1c9439585870aaa 0x12ac253837d0852 0x1984269886f1172)) (q (w 0x34e237825d14f6 0x216c5f98c1b13fd 0x11bc2db80d30fd6 0x1ae41658765142a) (w 0xa9464240d389f2 0x2cdc535811309ba 0x2f722dbc07b0eb6 0x29aa3e8c2990eca))) (q (q (w 0x17443e887d78dae 0x279c2db877d0bae 0x134c12e80d305c2 0x13e435b80650eca) (w 0x914246899481a7 0x1d042db85d70806 0xb844f387790efe 0x34c51487c70eca)) (q (w 0x24bc1d58c308fa3 0x91412d8975132a 0x1f1c53d829904a2 0x131413785a08fc3) (w 0x1cac380834f0df6 0x279c4ca83a70e4a 0x2cdc3f085b7191e 0x1f1c53d86610eb6)))) (q (q (q (w 0x1d943e88779142a 0x28a43e384f90d72 0x120465a40d381a6 0x2cdc1528a6a8b6f) (w 0x322c06946fb8eb6 0x22542dd40d397ce 0x185c5f247018fc6 0x1f8630b85ba8fa3)) (q (w 0x5245518aa70b95 0x16945e347e38b4a 0x2f762f8877c91ff 0x2f7e06986610eca) (w 0x172a606c6170cd9 0x5241d88c55985a 0x12343e384be98bb 0x9741228a29132a))) (q (q (w 0x18e43d94c5f846e 0x62409b840308ca 0xf5c399842918be 0x201c4288905191a) (w 0x227c45187eb0fca 0x279c37d8bc70226 0x2cdc62e8a1505c2 0x29542d28bdf0e82)) (q (w 0x2f9c165876509da 0x4dc2e646fb81a6 0x16ec66181888fcb 0xa3c1498c8c8fd7) (w 0x31763308bdc97bf 0x202a62fc1450319 0x31b6439880b91e6 0xf042134c858312))))) (q (q (q (q (w 0x32d631c8afc9943 0x34c3b2875918b9 0x2b6c44a40d38df6 0x225630b895e8df7) (w 0x140a56dc14312fd 0x11a462d4c5d89a6 0x1ebc3d983630e16 0x2c5e58b889e98b7)) (q (w 0x134c39585710a05 0x32fe1d883ee9973 0x63a662c07b0319 0x18c42ef4cc9821e) (w 0x333604e80de9997 0x1734667cadd0ce1 0x334e1d180de99a3 0x63a66ac6d712d5))) (q (q (w 0x1b5c5254cd780f6 0x336e31c89d899b3 0xf4266ec1b501f5 0x1ee44ff4cdf8e66) (w 0x1f1c3f38a2899c3 0x338e27682cb142a 0x2a143ab815f0b65 0xd1c19884170836)) (q (w 0xeec1738be307c2 0x2ae43dc8a5519c6 0x140c29d853919c2 0x1d9414c877d0bd6) (w 0x34c35b806509a6 0x2cdc3b28779166e 0x338612b8cb49573 0x4643e84ce38c2e)))) (q (q (q (w 0x18b410289750fa3 0x1e2c20d842514aa 0x1f5c4f3462d8cc2 0x339e3ac875b19cb) (w 0x1df2674c61712e9 0xb843b285eb19ce 0x5944ca4ceb81a6 0x3f411b824b033e)) (q (w 0x146c2de867100d2 0x240443e88931172 0x23fc31c8a29113e 0x18b2676c5a50f8e) (w 0x16cc3ab8c6b032a 0xb0c1e0800f007a 0x1a7c35286f50662 0x1b5c5358ced09b2))) (q (q (w 0x1adc26984ed0532 0x1df41738ab90792 0x279c52a80d30eca 0x20c161419585c2) (w 0x1a9438f86f501c2 0x20c06d462d8d3e 0x18b4274803b0e3f 0x25d413a86d714d6)) (q (w 0x227c48088931832 0x6542c8892f11fe 0xa6452a89e70b4a 0x15c429c852f0792) (w 0x134c2818ce70afa 0xb8435b8ceb00ca 0x65655c84ed01a6 0x18b60da81bb0931)))))))) (q (q (q (q (q (q (q (w 0x1de20cac7b90329 0xb843b2819519ce 0x1ade2f5877c832b 0x14ec53d85030eb2) (w 0x1942698765032a 0x1d9435b419581a6 0x339e04480e098d7 0x2b0a675c7b90e55)) (q (w 0x1adc52a4ac38902 0xb2c3e38a290fce 0x34c3b28a1509da 0x1d943bc8195192e) (w 0x54c32e8994992f 0xdc41b78c55026e 0x13b414c82cb05da 0x295450a83b100ca))) (q (q (w 0x130c61989948cbb 0x2a041f984650902 0x14b444488eb0faa 0x183c30a811b1452) (w 0x16e42de8c1512ea 0x230444988611832 0x23fc44f88a71202 0xb7428184dd0aca)) (q (w 0x13b414c82cb0cba 0x272c330806509a6 0x29ac53d8a79148a 0x285455c83b10eb6) (w 0x1d6452a85a5032a 0x9dc514465d992e 0x218460c8c1512ea 0x229c48088c11126)))) (q (q (q (w 0x1f562d288ff113e 0x13b41658a550cba 0x65450a8ab901a6 0x1dfa32ecc970eb2) (w 0x1976069865d0bd6 0x2652444c6d713cd 0x18c43208abb02ce 0x1d643ad87d69503)) (q (w 0x25d413a80e29577 0x2f041a582c90072 0x1c9c0448a290622 0x164449787c70752) (w 0xf2414c82cb0b0e 0x146c5dd86709867 0x24045df887d1172 0x30545e0885b12ea))) (q (q (w 0x134c27682990596 0x1f1c514485b80ca 0x2aec4f38c3310b6 0x1d6c53584dd0eea) (w 0x134c5408759142a 0x1d643ba873f00ca 0x65406986b909f2 0x216e64b865d1572)) (q (w 0x68c43ec13707dd 0x218460c8975177e 0x229c48088c11126 0x169447f87d5113e) (w 0x19743ba885b14aa 0x325c3ac8a150762 0xa641658ab9032a 0x34c03284d309da))))) (q (q (q (q (w 0x6562368bf281a7 0x1d5a281c5790a05 0x140a32ec4250846 0x362281c4d30bb2) (w 0x26c38f45d986e2 0x118620c84608e3f 0x172a3bac3710189 0x1df21f9c3f31816)) (q (w 0x112c63b47d58eba 0x229e1d48ce690b7 0x1a94540c55b0d41 0x2aee2f687d49573) (w 0x1f8a5ddc5710d0d 0x129a5dfc10d049e 0x11d43d94bc1846e 0x5942014c338c96))) (q (q (w 0x12040a983f298ef 0x1cac2aa872487e7 0x339e1b880c6992f 0x257a676c4f90be1) (w 0x3b40964cef821a 0x2d062f38b4099e3 0x1e8c3a7834107bd 0x6bc59f4cf3868a)) (q (w 0x1f143bc4cf5835a 0xc9424c4cf78eca 0x1a543604cf98642 0x1f245a04cfb8eca) (w 0x194c2ed4cfd8eba 0xeec6438c6699ff 0x16b432785da990f 0x5cc2d785e09a03)))) (q (q (q (w 0x5cc5214d038ede 0x179433c85e09a0b 0x2a2456a85ba8cf3 0x1104228833095ab) (w 0x301e60385bc8883 0xc941de82c707bd 0x18c03284049a0f 0x342e1a4820a9a13)) (q (w 0x34363828707167d 0x69a687c6950d79 0x122c2204d1180b2 0x3082689c4c3098a) (w 0xe841ca83310882 0xe845684c219a26 0x233268ac4bf098a 0x195434648cd91c6))) (q (q (w 0x34660b68bac9a2f 0x346e2c986530d19 0x347652a864b1329 0x232a68fcb730b7d) (w 0xcc0d148cb91c6 0x1d6c3be4d21834e 0x1dfa692c7651a47 0x49c1ee4d278f8a)) (q (w 0x34ae1b384c29a53 0x12fc262839f15a1 0x34be3a783e09a5b 0x16f430680fd0f4a) (w 0xe841984d318b72 0x12fc26284870916 0xb2c27686c09a67 0x34de54a88ec9a6b)))))) (q (q (q (q (q (w 0x109a69cc4870661 0x2f445444d3b836e 0x34f633f85de97a3 0x34fe019803507b9) (w 0x8126a0c7030d75 0x1bc43d14d43836e 0x2da61b48b689a8b 0x2da26a3c05b0d81)) (q (w 0x13141f083e7077a 0x2f605e823287cf 0x352639e875307bd 0x352e39e875307c5) (w 0x2a6a6c5550d1d 0x25467a47df8fbe 0x33d611d81e303ca 0x1b026a7c64f0bb9))) (q (q (w 0x12fa6a8c6950ed6 0x10126a9c42908ca 0x2e41194d5585d6 0x356605a80e09aaf) (w 0xf8a6adc4170931 0x8526aec7630582 0x20942de85b903aa 0x228c48088f31126)) (q (w 0x169426e85c9113e 0x2a141b78404913f 0x164c39548a38776 0x1e2c451833091e7) (w 0x1db45424d5f8e86 0x2a144518d5a9ac3 0x322664483e29ab7 0x5fe007800d02fd)))) (q (q (q (w 0x21da6b1c41b0ead 0xd9c1ff487790f2 0x359e01c820a9acb 0x356a6b4c7830f51) (w 0xeec1f088a31802 0x16402e80d89ab7 0x9cc56884c29ad7 0x54006812c9adb)) (q (w 0x34661f48d189adf 0x35c622984430661 0x1aea6a0c4ed1a81 0x35942614d738d2a) (w 0x169456a4d758916 0x35de38186c495ab 0x2c72414c8791051 0x21dc2554d7988ea))) (q (q (w 0x26540a98a149af7 0x35fe3a586a69afb 0x1b943d14d818f42 0x12fc1f083e70e9e) (w 0x54c50643e7889e 0x13745354d83931a 0xe41a482c69b0b 0xde62c183789b0f)) (q (w 0x1dd2673c05d19cd 0xa5c6c3477580ba 0x1e3e375878e9b0f 0x140238ac6e70e29) (w 0x134c282450189a6 0x1a5e26b86968a0b 0x16ca273c4d109cd 0x134427445b389aa))))) (q (q (q (q (w 0x13ae26884ea89d3 0xbc2176c29905d9 0xa6417742f18532 0x141e269850685df) (w 0xb0a163c297058d 0xa5c16442c3852e 0xb1614b82c48593 0x2a126c4c75d18cd)) (q (w 0x134462c4d8b8ed2 0x2f8e3ae8be298b3 0x306a1e3c423078d 0xa5c5b44d8d8ed2) (w 0x363e0938a9296d3 0xb5a377c6dd0ddd 0x132c27b42d78522 0x1c2e36f870a89ef))) (q (q (w 0xab2349c6e10d25 0x1d7c5f642ad851e 0x32c63af8cb097db 0x1c7a63bc76918ed) (w 0x1d7c6c0471f84ea 0x33ce22c8cf29b03 0x341a631c76d18c5 0x9bc6964d07865a)) (q (w 0x343636f8d0c9a5b 0x30021b5c36b151d 0x1d846984a8f9146 0x1aa614786a89803) (w 0x2a3edc7db0015 0x1f6400547d38fa6 0x1563f680548017 0xc7a3ecc83f063d)))) (q (q (q (w 0x211418f47ed9082 0x10564328414863f 0x14b241fc8850a59 0x222c2964841910e) (w 0x2196446852c908b 0x153a296c88f0a59 0x231c349454f9122 0x1a4e4628692910b)) (q (w 0x1cda443c8e70e6d 0x2404411473791d2 0x105648084149047 0x221a2a7c8fd0a9d) (w 0x238c02a488791fa 0x203e460880e80ab 0x2082413c8c1104d 0x21e43fb482190f2))) (q (q (w 0x20c647c88308fef 0x1f6243cc8f91161 0x23e441f47d991f2 0x222e47d88ac907f) (w 0x1fb23e9c8fb0fa5 0x23ec42047ed91f6 0x1a4e47d86929083 0x20d2416c8eb1059)) (q (w 0x237446d483591d6 0x2e46e800a911b 0x211218fc8dd063d 0x22d43f9484591ba) (w 0x1f6e45a87da8fe7 0x21aa432c8b510c9 0x21b440b486b90da 0x20e64368838902f))))))) (q (q (q (q (q (q (w 0x7a3fdc86d0ff5 0x135400f45378a6e 0x1346268801e89ab 0x7a436c9a9003d) (w 0x131c00f488f947e 0x134e269801e898f 0x7a26bc4d7003d 0x14f400f45318a62)) (q (w 0x22464eb801e8a7b 0x7a456ca35003d 0x291c00f48b19432 0x2306516801e916b) (w 0x7a462ca05003d 0x250c00f48c79472 0x2376518801e91b7 0x7a471c9ef003d))) (q (q (w 0x259400f48e7923e 0x7600e8540803f 0x1502474c9ad0a81 0x642a040138026) (w 0x15064e288e88033 0xf1a34bc29d0d2d 0xa3443643c78536 0x223e4e1888e90db)) (q (w 0x135a263c9ab098d 0x1d7464344d7853a 0x221614a888491d3 0x2242349c2950d25) (w 0x26e445648919332 0x22c64d288b0915b 0x230245ac9cd1169 0x268446248c19362)))) (q (q (q (w 0x231e4de88c6918b 0x237246dc93711b5 0x267447148dd936a 0x239e48988e691c7) (w 0x33ca00fc959003d 0x318c1ff48eb8ec2 0x23ee1258b1291f3 0x25d21b5c01506d5)) (q (w 0xecc42c48fd8866 0xf441518859876a 0xd4163490187ae 0x247e1f18c891227) (w 0x4c00c801d1485 0x57c521494394ee 0x54c1f6496582d2 0x1db436049a988da))) (q (q (w 0xfb24ebc2e1135b 0xe7422f49ef90c6 0x1e9c3d0872d0f16 0x118a502c75f0de2) (w 0xf8c35083bd0dea 0xadc3b18d4b07ba 0x1bcc2cc872288c7 0xc341a082c89433)) (q (w 0x28c62408ab2945b 0x28d615b83bf07c5 0x11d43b988f1094d 0x27da51cc43311e3) (w 0x13cc61e4a3f89e2 0x291e2e485cd0b56 0x1916324864510c9 0x19261dd82b507c5))))) (q (q (q (q (w 0x1b4c4c54b138ec2 0x321e3698a0a98c7 0x33ce5c782df09a9 0x27d2698c5930d09) (w 0x1b4c5354d918da6 0x36565568a889b27 0x34e26cbc2e10d79 0x131425f8393073e)) (q (w 0x366624584c29a73 0x366e69c8d710726 0x1dbc0bd8d6b0809 0xda41ba80d89b3b) (w 0x368601e83de9b3f 0xcc4683cd07077a 0x131425f88eb06d2 0x361c1054da387ce))) (q (q (w 0x169c5eb4da587ba 0x4342e04bd78b52 0x185c0868b109b4f 0x36ae66185c09b53) (w 0x185c0868dad831e 0x2bcc5cc83d09b5f 0xd145ad4b9996d6 0x368a5adc7a70f4a)) (q (w 0xb1a6d1c44f0ec2 0xf7c1f0803d0696 0x36c63d387a50e9e 0x341e1de8d0707c1) (w 0x36ce1cf83930661 0x12ea6dac13b1879 0x18cc5c54db788ca 0x36e63a685e09717)))) (q (q (q (w 0x19b26ddc109031d 0x16b45f546358c6a 0x3ea5f5c7890cb2 0x6d41df85af02e2) (w 0x36cc4964dbd8246 0x20026dfc9c914ee 0x1f7a6e0c15b0016 0x6340888101028a)) (q (w 0x4040c44dc3831e 0x1ac3ef4dc58276 0x370e6e28dc300e2 0x18cc5c58adf0cd9) (w 0xee41f64adf8c1e 0x100a6e3c13b1b8b 0x1dbc1dd8179091a 0x372e07e85bc9b93))) (q (q (w 0x19b26e6c60f0b71 0x37463078dcf8c66 0x62231ac60f0c69 0x16ea6e9c1010272) (w 0x22e45798abd151a 0xfb26eac66d1176 0x1e2c3d24dd78e6a 0x10f418f88669bb3)) (q (w 0x18463088dce9bb7 0x25826e7c341058d 0x1ed26eec91b04c6 0x2aaa6efc4810c82) (w 0x176c2f08631026e 0x196c32c89429bc3 0x3fe07f87da9bc7 0x4c00c801d1161)))))) (q (q (q (q (q (w 0x379639983ea9163 0x3626f3c2cf07dd 0x1eca6f4c0b5013a 0x4fc0c64deb88f6) (w 0x5146da4ded80d6 0x37be0bc89809b6b 0x37c613d8265121d 0x201a6f9c14107d9)) (q (w 0x20a410a4df5957a 0x218c55e8aaa9bef 0x221a555c8c31172 0x5ec6824df9876e) (w 0xd641ae87b09a0b 0x133426485b89bf7 0xd641ae87b49bfb 0x20fc46986ee9bff))) (q (q (w 0x13ec00c48d38dba 0xd5c6f28dfa9c03 0x1f644254de586b2 0xcee19d86ee9c07) (w 0x2f6a377c8050a59 0x381614c86e706e6 0x381e0bd81731169 0x38261ac835707e1)) (q (w 0x382e0388111031d 0x16ec2e084e117ad 0x11344ba4e0d9bfa 0x113c5b34e0f889e) (w 0x204447b4e118ec2 0x38560d882169c27 0x319a70bc58918e9 0x280270cc761089e)))) (q (q (q (w 0x285a70dca150f82 0x1e9270eca450f82 0x235270fc3e50e9e 0xcee36e833b1092) (w 0x1b7637186df0f5d 0x11a446ac7870f65 0x387e3b08e1e9c43 0x18f4338856b0f5d)) (q (w 0x389602084d09c47 0x102270ac35b1c29 0x1be41634e2785ce 0x317e0358c5e9c53) (w 0x3ae08080eb0b75 0x22b2715c6410cd9 0x38b6009801d0032 0x23d2717c80f0311))) (q (q (w 0xa5c7124e319106 0x38ce0bc84089c4b 0x38d620480650bc9 0x1c2a458ca251161) (w 0x11c425548d991b2 0x38de3c387b088e3 0x165c38684f90b09 0x22b271cc65b0176)) (q (w 0xe144234e3b8026 0xb9c35e4e3d86fe 0x644604e3f8e1e 0x3906528801d0026) (w 0x390e2f287510d75 0x1b64722c6d714d1 0x392643b84a69c8f 0x129a710ce21167d))))) (q (q (q (q (w 0x63a725c80b10e6 0x188c4a14c6d98da 0x1e2c3d44e4d8c56 0x39460bc89929c9f) (w 0x2a5c55e8c9f07d9 0x394e3c48942993f 0x39561d5826f0981 0x16de0c68a990b6d)) (q (w 0x1b0435d83730661 0x1e9437c874b0f16 0x5042db4e578f4e 0x39663658a708b6f) (w 0x1e8a72dcb711285 0x2a646e34e5d8f16 0x31d42968c3d1b86 0x397e32089949b87))) (q (q (w 0x29aa730c70f0d85 0x398e36b8d8d0f72 0xcc45ed86f90f45 0x374c7058c3c9ccb) (w 0x1b5c5054ded9bda 0x3892731ce471cc6 0x18cc4324e678032 0x18cc63a4e698c7a)) (q (w 0x4346ea4e6b8c7a 0x169c6e64e6d8c2e 0x1c3427c86c29b9b 0x329431e8dc29cdf) (w 0x11bc28984df09b6 0x299c00c8e3a9ce3 0x1c3427c8e429c77 0x2fac22d8b711c76)))) (q (q (q (w 0x25ac6de8a6b0f72 0x4dc0a28e711b5e 0x16dc56f8cc11316 0x1d9c3688a6308de) (w 0x390e51989b714ca 0x2fac5b88e6f1c75 0x36f453587b908b6 0x504086898b12d6)) (q (w 0x21cc405818d031e 0x298c23782fb0956 0x1b5c72182cb05a2 0x1ec6238e470ece) (w 0x2af465e4e3b9cc6 0x24243da4cbd952e 0x18542c6866a9c87 0x26dc5198dc29cdf))) (q (q (w 0x18542c486d714ca 0x201c45c8e0b0cda 0x32946608cbd028a 0x3296318846f15be) (w 0x19c473785891b85 0x21d440588bf1c16 0x28cc17d84ab10e6 0xa4416786d714ca)) (q (w 0x18c42378adf194a 0x1ee422d8b70994b 0x38ec6528c46997b 0x19ca652c07b1cc6) (w 0xcc26e1c6150b1e 0xf7a705c3a1072a 0x19aa71dc29b052e 0x1f1c3bc4e639cd6))))))))) (q (q (q (q (q (q (q (q (w 0x1d9c3ae8ca51ce3 0x382c25e4ca59c8e 0x63c20386709ce7 0x17943a886c09ceb) (w 0x1f1c12e8c469cef 0x1d743bc8ca51c8e 0x1502623ce470ece 0x135c269829b182e)) (q (w 0x32962378c9e982f 0x1b0435d837305d9 0x1a5e37486969c8f 0x2c8273cc6cb1419) (w 0x16ea73dc4750c82 0x39fe3368e7d95ea 0x13526d0cda107c1 0x27c1054e818b5e))) (q (q (w 0x3a1641081e29d07 0x3a1e1cb80b901bd 0x261a744cc4719b1 0x341c7394e8b8282) (w 0x368471483de9ce7 0x38a63a187490f46 0xfb2238c38308e1 0x146a746c14108da)) (q (w 0x380c1c54e8f89da 0x11ac16983ea9c07 0x3a4e28a818e9d23 0x3a56070803101bd) (w 0x100231fc63f0ce1 0x2c6c6fe4e9785b2 0x138c08885c09d33 0x140e03185029d37)))) (q (q (q (w 0x3a763b385eb0ef5 0x19c274fc7c70efd 0x2aa750c25b0b22 0x3a8e06f80e10062) (w 0x312752c2571819 0x1944117822d06ea 0x1eec57340c58a72 0x125c194849a9d4f)) (q (w 0x126e3258ad4892f 0x1f0c1f3c76107cd 0x19f633a867c9d53 0x3a9a755c7bf0f41) (w 0x1e82756c5ed0ed2 0x540464eaf8de2 0x34840d181a70266 0x35c47058d989d63))) (q (q (w 0x3552699cd330886 0x16c2824d558eda 0x3ace2ef85e10ca6 0x3ad62f481671619) (w 0x166400c80130119 0x1646a34eb78b3e 0x3ae6379872c9a8f 0xf5614f87e907a9)) (q (w 0x17226bbcd770f69 0x19b445c8ebb952a 0x33462c88cd09d7b 0x1dea699c7c11a65) (w 0x22423bdc7590f7a 0x185c6ea4ebf80fa 0x2e3c2f04ec18232 0x12243d14ec382da))))) (q (q (q (q (w 0x12266188455097e 0x17842ef85790a09 0x277a762c7670b5e 0x15c0d44ec78d9a) (w 0x59c0d14ec98346 0x3b3622a895a9d97 0x1ea2767caf31831 0xaf43504ed18dfe)) (q (w 0x2a545444ed38dea 0x47c09288909dab 0x1aec06986bc9daf 0x92c31d86709db3) (w 0x3b7634a86a09db7 0x3b7e0928083033d 0x362770c695187d 0x2242771c0b906ce))) (q (q (w 0x1cc475d4ee58246 0x23ee33888fb1172 0x19b26d3c4dd1b4d 0x1a5476c4ebb97f6) (w 0x1d643bc4ee78eca 0x1bc45658c909dd3 0x20b463a4eeb8eb6 0x9bc6d984ba9ddb)) (q (w 0x3bc60d581e29ddf 0x3bce633848716d1 0x2f626cdc2871b35 0x4ac6ae445788ae) (w 0x3b960958ee49deb 0xfaa77bcad30f61 0x172a77cc2910526 0x34dc3b94efb8292)))) (q (q (q (w 0x132c77ecefb1a6f 0x2c6c2dc4eff899a 0x13340898b829e03 0x2c6c6004f038992) (w 0x133452287c1089e 0x3c1678189ed0992 0x131425f841f16d1 0x1a243e18a449e0f)) (q (w 0x3c2e54b88ec9e13 0x3c3e1f68f0d8ee6 0x1a543ab4f118762 0xec41e84f138eb6) (w 0x3c5e23783ec9e2b 0x38be1e88e2f10ad 0x179c517807b1b5d 0x258c4c185df0472))) (q (q (w 0x13245d081c301e6 0x180430286070c12 0x1a5451b4f198ece 0x3c763e486889e37) (w 0x3b9c1e3870f1939 0x141436b8a331e26 0x6e40df817d0bca 0x182429c8a3d1356)) (q (w 0x28bc3b386050c0e 0x250478c84c70bce 0x9446d74c9d8bd6 0x1ec64e89631b5f) (w 0x179c2f58a2f1282 0x36ac0c44c9d8992 0x43412886171e33 0x3c867538a449e3f)))))) (q (q (q (q (q (w 0x291278ec2851e39 0x3c963b38f23996e 0x3c923bdc77b1489 0x21c5e14c9d993a) (w 0x10a4777891c9787 0x20840c381e300ee 0x185c2e0889d1022 0x8944b1810d04a2)) (q (w 0x3cc0be81b9038a 0x132451e89ab026e 0x2472112c9410356 0x1a403b830f074a) (w 0x63440588249ddf 0x12043208245042a 0x258c0dc89830282 0x14140698eef1b5e))) (q (q (w 0x28bc4a082250bca 0x280c26485e70bd6 0x181430385390356 0x1dec64e89d50ece) (w 0x17ac79142258ece 0x6e44b1477b8ece 0x4dc079817d1e3e 0x3182412c9410992)) (q (w 0x1a444e830f10ee 0x43430b8daf0b82 0x116c5434c6184ba 0x131c64789ed148a) (w 0x258c0dc81bd1306 0x179428280d318c2 0x1dec4a0825d104a 0x181430385390992)))) (q (q (q (w 0x11bc64e89d50ece 0x8965018225142e 0x89451785e71e41 0x6e44c142258ece) (w 0x622412c9630ef7 0x9740c44c618216 0x3bbe08985bc993b 0x192c790caad0b9d)) (q (w 0x43430b85c09e47 0x18e42378aac9e4b 0x5243de8a17155b 0x3c9e26584cd1df6) (w 0x2912794cee91489 0x3ca67948f2b8f72 0x1a22796c7591489 0x132c77d4f2f84da))) (q (q (w 0x17b47974f31899a 0x1eec79889411e5f 0x3cce26588ff145e 0x3a92797c7bb1e5d) (w 0x4345514f358c72 0x28bc7978941049e 0x2a5440888b91e6a 0x6e44b18f331152)) (q (w 0x1a22799c6010c0a 0x28bc4a087bb0bda 0x85411b824b0486 0x192c2e788a91052) (w 0x2914799898302a6 0x18140d584cd0996 0x16f2799c46f0c02 0x3cde26484cd021a))))) (q (q (q (q (w 0x2acc4f6812b1525 0x6f44c184c70902 0x2bcc79b89630372 0x3cc445488a110c6) (w 0x1ef45a44a93942e 0x3c762f68f1c9e6f 0x11544f687d112c5 0x29143de87a51e6e)) (q (w 0x2a4c4a08f1d145e 0x1ce43a48f33142e 0x132c1128a2b1e52 0x180430286091406) (w 0x30645b983d0844b 0x2f244764a938232 0x2a4c4b14bc98ee6 0xec4266842908aa))) (q (q (w 0x2a4c70e87a49527 0x291424f86010c12 0x113c3e087a49527 0x18043048a9313da) (w 0x13345c14a93948a 0x382c2624f1d8992 0x115470e89ab147a 0x4644b18277037e)) (q (w 0x2a4c3b089ed1e3a 0x28ca549c49f148a 0x8fc75e4f1d8da6 0x1dca799c1530c76) (w 0x3cee4728f3991da 0x2a544b18ac10ef5 0x1dcc5c288ed0232 0x17a451584c90996)))) (q (q (q (w 0x2a4c51782851e12 0x181430082251482 0x2dfc519477b9406 0x1b64369806913aa) (w 0x2b0626484cb0a36 0x16f407e8ea91489 0x161c560887f15e6 0x132426689ab0d16)) (q (w 0x1f2c14286010c0a 0x2a4c517877b13da 0x1dee50182251482 0x1e9443fc75f1e39) (w 0x22743f48a910852 0x132426681130b7a 0x2b0678189ec9527 0x25041128f051481))) (q (q (w 0xcec34e477b8ef6 0xd5c19b842b0796 0x92c0ca84ab094e 0x258c0dc898308da) (w 0x2bcc4648c190b7a 0x23dc477887710c6 0x1d8451989ed0ee6 0x13244d384cd0ebe)) (q (w 0x656522851d099e 0x2eda19dc257176d 0x3c725bfc7a90852 0x95c4124ea98de2) (w 0x2be45bf4f058496 0x18240ca8f051d52 0x2eda0caca450c02 0x10a43b988f710ee))))))) (q (q (q (q (q (q (w 0x180430487bf0f4a 0x3c165228195145e 0x209612382531049 0x3c263df859f0d15) (w 0x3c1411b8825123a 0x28bc52286010c0a 0x280c522887f032a 0x1dec50b82251482)) (q (w 0x13342658abe832b 0x1dee3668a36844b 0x2e45fb48258ed6 0x2afe51e89ab0136) (w 0xf725fbc0c10465 0x132c5e44f05856e 0x37dc4544bc9899a 0x7a421689629bef))) (q (q (w 0x1fd406e80e10fda 0x32448e80b30112 0x23d445f86710b0e 0x28ec4d385230ee6) (w 0x129c19b837d000a 0x20a410b835b015a 0x11b443b84ab0356 0xbec1f541e98496)) (q (w 0x2cc3fa87ed076e 0xd6c0f489d50712 0x129c2558217066e 0x148c43b88631052) (w 0x6ac0028a3b134e 0x1dca059c24b08da 0x260c32080b311ee 0x210a0f4ca17145e)))) (q (q (q (w 0x3c4421581590ffe 0x240028a3b134e 0x1ffe30b8dfc8feb 0x2bcc51d89a71bb6) (w 0x218c6f287f511de 0x2c7419b88ed157a 0x1dcc47b8877094e 0x10446fc4f118302)) (q (w 0x3c426fcc4cf099a 0x21dc2538df9041a 0x3c463b988ef11ee 0x2afc5fa839701b1) (w 0x2bcc6fe860d0416 0x20c3b98a4511de 0x6d426381250136 0x95c12f8963123a))) (q (q (w 0x3cf651e89ab046e 0x7a479e846f1e21 0x28bc5e48a17145e 0x3aa43d041e99406) (w 0x2eee3298bba9e23 0x72c00980a31549 0x28ca051ca3d098e 0x1e0c36987570d2a)) (q (w 0x3dc2ef86310f66 0x2eec28280a301e6 0x2a9675a85e91bc2 0x2af4552887f1489) (w 0x1dcc47b88ed10c6 0x209475a898308da 0x28e43b089ec954b 0x3cc52285df0cfa))))) (q (q (q (q (w 0x7340e58419084a 0x2a9411b827912c6 0x20942f48eb51306 0x9e413681ca904b) (w 0x194c2c98686954b 0x38c43b940a38146 0x1a1c03485870a36 0x28c0b386550342)) (q (w 0x132c41285af154a 0x2e0a051c5e90992 0x1334051882581fa 0x132c79140a38992) (w 0x173a5ddc153099a 0x173e26684cb1bee 0x260c23681530c96 0x28ac0d5823704da))) (q (q (w 0x8944c14de18146 0x133426585ca9bef 0x3c8e36c89d49c63 0x3f40cf8f3d810e) (w 0x38c409b84c9170a 0x285c0518a2b1bc2 0x37860ca8a0303d2 0x37f40ee81d9176d)) (q (w 0x23dc477887715e6 0x7662648b850ee6 0x378426381b512c6 0x7a40518a2b1bee) (w 0x34dc5018195142e 0x7763068e988147 0x28a0f4cd1f07a1 0x15dc11940a383ba)))) (q (q (q (w 0x4641e84bb78d1a 0x28d63b18a349a3f 0x1dca6f0c6d513a9 0x34dc2e54df791ea) (w 0x6a279fc1371c63 0xd2c1614f419e7a 0x3d1622a87a69e87 0x146c2c387cb0d15)) (q (w 0x4dc318819f00d2 0x17bc2e585c7050a 0x132426684cb1456 0x220c4768a950ee2) (w 0xe9c5d94f4791ea 0x291470e89631e93 0x3d1c2f48a2f0c2e 0x13346fe85bd01fa))) (q (q (w 0x23bc579849f0992 0x258a7a3c6d913aa 0xa1413b8a2f0ffe 0x3cc79e84c68fff) (w 0x28aa79ec1a30352 0x6d44b14f4b8b96 0x1ffc7a38f3c9e9b 0x28c4778af303ba)) (q (w 0x13344778af31b96 0xf72051c7730992 0xefc26347ff9e0e 0x3c1e1ee83e10582) (w 0x378279ec44f07b9 0xf826f0c4c7056a 0x1d845198de101ee 0x195c5fb4de1889e)))))) (q (q (q (q (q (w 0x37847828f2297ef 0x2094522844f1e7a 0x250456084c9099a 0x1b3478d4de18146) (w 0x3dc0778b769e37 0x4345c14b778ec2 0x22a25c1c4c9099a 0x2fc425349ef93de)) (q (w 0x21dc2378bf1942e 0x1d84501877311ee 0x258c4a08a17049e 0x29146f080a316ee) (w 0x260a5bbc0f701de 0x50454e4f3d9e9a 0x6d44c1846d0486 0x3d365be83d09e8f))) (q (q (w 0x3d1c4b184330216 0x27b41d884c9099a 0x280c051894116ee 0x387a5bbcde1142e) (w 0x4ac4ea82b50f7e 0x258c36c845b0c52 0x250478189ed1706 0x2ddc2638a450146)) (q (w 0x37e419b8dda96ef 0x2c747a3c4a71bca 0x2bcc55e8f2508de 0x23bc476887710c6) (w 0x269c781877311ee 0x3d3e12e84c91476 0x2ddc5178941142e 0x28e50180a31bc2)))) (q (q (q (w 0x173e0a9863b0b9d 0x133426581371e41 0x16fc37d84a696ef 0x132426681190866) (w 0x16fc6d089ec8b7f 0x95c20c846f0b7f 0x1d644b181cf0c2e 0x116c6d046fb942e)) (q (w 0x1b241564de18eb2 0x31c46d682f705ae 0x20cc41681590226 0xc7c3f688431002) (w 0x19b42188de50c82 0x12ac5f983ed0f0e 0x2af447288bb094e 0x2bcc43b88630fd2))) (q (q (w 0x32d42dc889d1126 0x28ec4d384cd0996 0x132400480050002 0x20b61d8846f099e) (w 0x28ac4498a9511fd 0x133426585eb0b72 0x18e45bb4f218992 0x3c840d081671456)) (q (w 0x250448e81250106 0x92c12e825f1306 0x37844f6882d046e 0x2dde37d8a1708de) (w 0x133c266878311c9 0xdf418589d49ea3 0x305425582cb05ee 0x20440c7806908de))))) (q (q (q (q (w 0x227414f887710c6 0x97408985bd16ea 0x29027a9c4c9099a 0x28aa7aac0a30f72) (w 0x221c45088ff1d3a 0x132c7aa87a50f06 0xec43ac84cf099a 0x28c5208f531282)) (q (w 0x2c5c2534f559406 0x3b2a58bc46f11fe 0x132c58b8a2b0bd6 0x2c5e7a98941024a) (w 0x4dc51585eb0341 0x21bc54a8c9f11fe 0xdf4265846f094a 0x24740418abf01b2))) (q (q (w 0x74458b825f0cca 0x10a420c81f103d6 0x3d4c4a081251eaa 0x2ddc3068de113da) (w 0x290450b84c70df6 0x68650181950146 0x1a3c32b85550025 0x1eec2f68f2f0df7)) (q (w 0x44c5be8a90957f 0x4a58bc4c9099a 0x3cbc34786570b32 0x27b458b89410bda) (w 0x73c133862908b6 0x28f4214841903a2 0x1bec3444b178f76 0x3f46b383e48df7)))) (q (q (q (w 0xfb41d885bd13da 0x22a4450886315e6 0x179c51581491e62 0x99c55f89410df6) (w 0x1e943c5846f03a2 0x133451e86290f4e 0x2c5c3dd87590992 0x93c0868f188df7)) (q (w 0x17b451589410292 0x16fa55fc4c90bce 0x1a342ca891d04a6 0x183455f865708de) (w 0x43403b8dac8b7f 0x9b41388941123a 0x189400985bf046e 0x72c21287a50c1a))) (q (q (w 0x2c5c37d8963039e 0x28f40d08a2f0f76 0x1d640ca8a030992 0x285c26380a31482) (w 0x16fe3dd8b9c8343 0x1bee69f8f210351 0x3c1c5438c4713a9 0x2c5e7938a2b0256)) (q (w 0x18340f686fb1282 0x28bc095845b0eb2 0x1d243a78ee90b7e 0x16fc58b8a2e8df7) (w 0x1d3c22d87491dd2 0x2a1c6d24b178eb2 0x2c5c4a082611e0e 0x73c22d812b0df6)))))))) (q (q (q (q (q (q (q (w 0x6841e3842303a2 0x29043ac81951406 0x1de20d0c4c70146 0x74424483c78e86) (w 0x26ac0f684bf083e 0x11543de8759147a 0x12fc1b48b5a8df7 0x1e2c0e882651862)) (q (w 0x28f44d586fb0f4a 0x65422a87bd0eb2 0x1bee0518a410342 0x12fa58bc5950d19) (w 0x157c3de862f04e6 0x109420f87a50f46 0x1bec0e781cb0832 0x1d640ca81a10f7a))) (q (q (w 0x17820d0c0a31482 0x3c62212c5df0af2 0xf844f646fb8992 0x50411c86fa96ef) (w 0xa1425f46fb821a 0x258c31786fb1282 0x107c0e081bb1306 0x7062af860d0f7a)) (q (w 0x12fc2628369170d 0x18ba37dca3d1356 0x1bec0f681cd04e6 0x1e943d181c10abe) (w 0x19b20e0c7590f7a 0x97423681411556 0x196c51789830df7 0x28ba5bec6310ca6)))) (q (q (q (w 0x2e1e3d287bb1ea6 0x9744c181411e31 0x18bc5178113036a 0x18345be85df0bce) (w 0x1d9c07980f90992 0x27b45c38a3d003a 0x3dc077875907c2 0x17ac2124b7d942e)) (q (w 0x28f400e8b7d1282 0x2df63b380f301f2 0x1d645c3c7b90f49 0x88611081a2988f) (w 0x177c62386250cbe 0x3cc07c80ef0bd6 0x2dda6b3c52f0ece 0x1894517825d105a))) (q (q (w 0x359c4a08c470c1a 0x3dc077875916fa 0x33844b1482d942e 0x1834312862b145e) (w 0x1d645c384cd0996 0x13342658cb496fb 0x92c12b8f3c988f 0x359e3068c4719c3)) (q (w 0x260c48e8657162d 0x2c5e11b823d04a6 0x36961e88ad903c5 0x27b41d884330232) (w 0x18a44b18b1707c2 0x18346b38a2f0f76 0x1d6407780f70356 0x27b258bc759170e))))) (q (q (q (q (w 0x228457983e11832 0x258c5178759099a 0x173c4c181b5178e 0x13342658a2f19c2) (w 0x3bc07b846f0356 0x18a455f89628b9f 0x173c3dd87a50c1a 0x28ac5be801d162e)) (q (w 0x28f40e08a17105a 0x21441e841c18eb2 0xec4219811911ca 0x1d645bb84cf099a) (w 0x6d45dd89828b9f 0x3bc07b85cf12c6 0x179c3bb482d88de 0x1d643dd882d1456))) (q (q (w 0x17842bc865e905b 0x5044a085eb0bbe 0x28ac4848829042a 0x260c3208bbb0f66) (w 0x173c4b14abf945e 0x28bc6708abf036a 0x3bc0d5846f105a 0x173e07b80f301f2)) (q (w 0x2c32416c7431931 0x20b450b4abf8bce 0x173e3a187830b9e 0x2aca416c3b11be5) (w 0x173c0e04b0d90c6 0x36cc1c6808c8383 0x2b4413584c3033e 0x11542298d71039a)))) (q (q (q (w 0x106451e89ab0f7a 0x9a4044819e8b9f 0x2dde30b8c46962f 0x258c2f68a2f19c2) (w 0x2ddc5174b7d836a 0x2df40d1823704da 0x6d44b180f301de 0x2df63b2877696ef)) (q (w 0x1324266811903d1 0x2dde5bb8a1683d3 0x26a44308c090449 0x73422d89ed0762) (w 0x285c20c8b771306 0x1ddc3dd865e9353 0x17842bc8759036a 0x3e43b385eb0bbe))) (q (q (w 0x8840e64b7781e6 0x1d9c2f585df01de 0x28ac5bb80f301f2 0x3bc00785cf1352) (w 0x8860e0841901e6 0x173e4388af31e49 0x2afc517846f094e 0x13244b181cd049e)) (q (w 0x209c42b49a98ece 0x5041218a91042a 0x116c4c189ed08da 0x177c31889a9036a) (w 0x10a407980f90356 0x27b2413c7670832 0x22724d4c45b1ea6 0x43479286171d0a)))))) (q (q (q (q (q (w 0x28bc67089a912c6 0x6ac26488270bce 0x2efc4b148278852 0x1fa454889ed08b6) (w 0x10a42658f311152 0x2282413c8271456 0x42c2648f311732 0x28bc30b81e89353)) (q (w 0x26a45158767157e 0x258c0e689ed0762 0x209c50b8455089e 0x10a420c82211282) (w 0x68407c80f30382 0x28c52081951406 0x6561c484aa8147 0x29120d0c75d07c1))) (q (q (w 0x17b469340a38146 0x17b43e4877e8383 0x8861d8888683d3 0x309a413cc1b13d9) (w 0x120441649a98eca 0x3cc40898ae2905b 0x132426685e71456 0x176c03185de957f)) (q (w 0x2e1e27d85dc96ef 0x72c00c8bbb82ee 0x2efe00a86290c4a 0x309e236824b0955) (w 0x1ee43ac87670ef1 0xadc3648a32988f 0x179c3e287769933 0x311c5224ce18ece)))) (q (q (q (w 0x378664d8a449acf 0x1bc43504df393da 0x3b2e27486a49d0b 0x3002774cf2d183d) (w 0x16f4086896308b6 0x13242668abf13da 0x3cc44508af3148a 0x2afe51785ed1282)) (q (w 0x3bbe26484cd1ddd 0xf8a774cf2b1dd1 0x3f43bc87491932 0x1d7426484cd0b7a) (w 0x3bbc4f686d113aa 0x250479888a115e6 0x349c51787c50bda 0x1e0c4434c99945e))) (q (q (w 0x326664c8a369e0f 0x18142b985990031 0x8ca793c6890d1e 0x3cb600a8aa502c6) (w 0x28aa797c0770319 0x280c6b38ee91932 0x3cf616887e69933 0x3d4e26684cb178d)) (q (w 0xc3a7aac60d1bf9 0x1cac38186b50596 0x164448e83a900fe 0x233426784cb0b0e) (w 0x2d7235acf53114a 0xe9c48e8a1704be 0x12f450b48cd8752 0x27b420c841f182a))))) (q (q (q (q (w 0xb6c15b82b30662 0x26ac18783110596 0x23343648a33147a 0x22e435a851b00d2) (w 0x229454a88631102 0x1b444ea8f531152 0x28ac05184c90996 0x3ba451b8a031ace)) (q (w 0xc3a35acf2b1932 0x2f2452048cd8102 0x1ccc7874b5d8d6a 0x2b4405e83309933) (w 0x387205eca3d1356 0x280c35a8a411e9e 0x18240e74d679282 0x19040594ee98f16))) (q (q (w 0xcdc30b8ddb0fea 0x129c6fe8de51bf2 0x21dc4318af3157a 0x2c7447b88ef11da) (w 0x60451d89a70ee6 0x1abc38540b388de 0x20041f5888d06c2 0x1ecc3da81590e66)) (q (w 0x2af46fe8665194a 0x23bc476886315e6 0x2cc125877311ee 0x24002852308de) (w 0x3cea002c1811482 0x2ce26784cd0762 0x3872357cad10975 0x1ad45ae8d67000a)))) (q (q (q (w 0x1d345b640059406 0x3d4443f87a08feb 0x1e9c22d89ed0762 0x183430b89631d52) (w 0x23bc4768af31bfa 0x1ad45208773148a 0x28aa002c0051406 0x12041f6488d9792)) (q (w 0x2db6122866c96bb 0x1dea560c7611581 0x2bcc7aa4d6789fe 0x1dcc4f688ef16b2) (w 0x2b8c7984df99e06 0x3aa626484cd021a 0x28cc757c75f1d5d 0x3cb2787c7c30da6))) (q (q (w 0x73c00c841f017e 0x260c78786010c4a 0x224c3188a95044a 0x28f426585bd15ca) (w 0x5477484c9099a 0x8964b18ea91282 0x4644f6844f0ffd 0x1f0c142822501fa)) (q (w 0x258c7548941147a 0x8940ec8a16844b 0x29040518a2f12c6 0x7660028a030d6a) (w 0x89635a887f1481 0x4741d88f511e21 0x37f430e88af0ff6 0x2e1447788ed15e6))))))) (q (q (q (q (q (q (w 0x132400480010ee6 0x8940c085290a3a 0x28bc0ec862903a6 0x280c35a8a41000a) (w 0x60028a2f0f7e 0x132c0008efd1281 0x280c35a8a41099a 0x17942aa8e008003)) (q (w 0x74432a81770d16 0x1d0c3a6878b0c12 0x2a4c4f64009802a 0x1e9c0048b9d03b3) (w 0x28f4314827f08aa 0x72a112c7c31282 0x1302304c6050caa 0x107c34587a70e42))) (q (q (w 0x72c0e782730832 0x1d840ec47fb8f86 0x2f422981d98f4a 0x1f0c0bb8273038a) (w 0x72420c81d8817b 0x3ba43e187fb017a 0x8ca05ec0150c12 0x640bb841f017e)) (q (w 0x19fc31281cb039e 0x182405e8601177e 0x250400a8a3d044a 0x25045c18962817b) (w 0x2411b8bf083b3 0x28f46fc87a70e9e 0x16f407e88f710ee 0x13243b988ef15e6)))) (q (q (q (w 0x27b422d846f099a 0x2b040ec86291e06 0x28ac05e8a171282 0x29040028a2f0002) (w 0x1efc50180a30d6a 0x12aa004c005145e 0x11bc51d89a71e8e 0x60c3268c9e817b)) (q (w 0x22ac43c80bd0486 0x2af46fe85bd0c3a 0x23b443b886315e6 0x3c0c3b988f711de) (w 0x147426484cd0a46 0x2dda0ecc46f0a52 0x3c9a112c7430e9a 0x35343d3451d8f7e))) (q (q (w 0x2a94314851c8a47 0x5451e86050c12 0xa14344451d8bd2 0x359c2ee45298f86) (w 0x242f4816b0a3a 0x290405180011456 0x60028a2f0d6a 0x3542002c24f094d)) (q (w 0x2912004c4ff05c6 0x203c6fb40018002 0x250228ec18d0147 0x18264b18a411706) (w 0x1ad613f844d0409 0x19845018eff03b1 0x90c25341d983a6 0x1dc40ec86088ff7))))) (q (q (q (q (w 0x1ad44b141d98302 0x183407e810d13da 0x13346fe85bd1dde 0xe9c39646098992) (w 0x458d86088d6b 0x35c20ecc1d9142e 0x1c9426284c306ee 0x28cc4ea86f1074e)) (q (w 0x26ac3e186d30db2 0x18265228285147a 0x118a3ffc7bf1489 0x13a4094803b0406) (w 0x1a94350855b0de2 0xf3a43cc763056e 0x1e8414f8f5110a2 0x1d7c37884290d42))) (q (q (w 0x77452283b1167a 0x28cc3668a370d2a 0x21fe50187ff0da6 0x443f887913d9) (w 0x1b644ea860903ba 0x28cc3668a370d2a 0x21e60ec89410da6 0x1d7c3788bf91409)) (q (w 0x21e43418279148a 0x275451b86950ffe 0x1b4c36c86cd1466 0x7644a0860903ba) (w 0x18261b6872283b3 0xadc35086f11489 0x21e63b186d913aa 0x21e23ffc7ff0d1d)))) (q (q (q (w 0x35e243ccf1d1e36 0x382a43fc72d06fa 0xdbc26149ab8f16 0x2be42564a938612) (w 0x2b063788e5c954b 0x194c572c16b170d 0x2e0e34a86a495f3 0x2d225c3c64f1725)) (q (w 0x1d7c6a24b498f86 0x20925ceca331727 0x3d32412c4c9099a 0x1ffa5dfc4c9099a) (w 0x29a5f8c5990c4e 0x8141a6859f1e82 0x9e41018bf10ffe 0x16f4306811912c6))) (q (q (w 0x25044778af31bfa 0x13242668f030ee6 0x21e441289ed0002 0x11bc25241d983b2) (w 0x20963ac8b408fff 0x290243cc3b11e2d 0x1f525a0c1d90efe 0x1f145a04bf18eca)) (q (w 0x2afa5a0c1d91482 0x179c5158a450f76 0x19840ec8a411682 0x218c72141d99406) (w 0x2b8657087b4957f 0x3c825a0cf2b0efd 0x1b245198eeb0c1a 0x3ca43b28a37148a)))))) (q (q (q (q (q (w 0x7645178b411e56 0x3cac2e18c429683 0x38a5fccb4103b2 0x291264fc59d013e) (w 0x23943c186d7173a 0x3bbc5df88930852 0x133c26683b10226 0x291422d8b3c973b)) (q (w 0x2e744134bbf8c1a 0x280c5fc8a2b0ece 0x209e7958b411282 0x13125ceceef1be5) (w 0x8dc12e8a170f8e 0x2a440898429031e 0x22743f488111406 0x146c2c8891d0752))) (q (q (w 0x1d9c5ce88991102 0x2d044a08bf91456 0x76451784cb0992 0x1d9c6f9882713aa) (w 0xc4250bcbf91456 0x37844f68c71053e 0x1a403b891d0752 0x2e7444e87e9142e)) (q (w 0x28ac3b3882713aa 0x280c5a0894117f2 0x1cb42ba8724904f 0x28ec4d38e02923b) (w 0x209c78e8a40942f 0x2e7634a869e9683 0x1c925fcc29f0d45 0x95c2534d458e22)))) (q (q (q (w 0x20404384c69a9b 0x359e28285da898f 0x77641381dd1481 0x3a6250bc335142d) (w 0x29040ec8a2f0c2e 0x8dc05e4de1904e 0x116c5df82051c3a 0x37842de896301fa)) (q (w 0x132426683c91bfa 0x29145a081dd0002 0x2bcc47b886310ee 0x1dcc4768abd11de) (w 0x650188271482 0x12941ab82f5142d 0x2dfc2378c1504be 0x1e1c2148e1d079e))) (q (q (w 0x2cc7a887a90f42 0x1fa400089ed0762 0x23dc476887710c6 0x29040ec8a2f0ee6) (w 0x1d7c0ee8a03104e 0x65228b410de2 0x177a059c75b1921 0xf045b440bd8b5a)) (q (w 0xc34187840507fe 0x1b6451b89d505c2 0x7660008a3d0d9a 0x1dbc6918a4102da) (w 0xf0c20241dd8002 0x28dc4ea82e1098e 0x1dbc17ac6cd0db2 0x2413c00102da))))) (q (w 0x209c0ee42f585ea 0x43b78d231482 0x209e517888d03bb 0x3cfa263c4c71e45) (w 0x171a446c4cd0996 0x260c79c8a950c96 0x1334265888d159e 0x223641381dd1456)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(2,11806208975238779346969),(4,1040457422433755271),(5,14794586003383372529668),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(42,128450951049373550557331463),(81,2302073),(89,139104933036261),(94,9076798003793396162710),(98,557139212270719285252192338054),(105,1121523314164293729),(117,1531274452518756371),(127,1002751380351690879196421210116),(171,118476722705714804257079302),(191,963870386419851397),(202,11806208975237504303121),(208,1121499673456427156),(224,16711950489),(236,1107967980833022019),(238,1031443076353302595),(244,136904298733721),(272,15385134050509878386741),(274,1130525566757953671),(342,10773348923201055662084),(349,99517413433477),(353,810742502202318980),(354,1026919682631073957),(355,1026915284316102788),(356,1026919682631049348),(363,10847144907794660253702),(374,819750800968704134),(375,1035923583082487942),(376,1035927981531652230),(378,9076487217480654069827),(399,14794766160564486242338),(413,11806353092076122857501),(437,4564081965550534640428572447301767),(444,131401304367238),(483,140754334720244),(486,1866130252360779871084523250941964),(490,15975623494759893843988),(494,103366241058964),(499,77380587377131808972079252),(505,26297162157928486757777439),(511,104465886920854),(515,2892057),(521,1270082716897075218),(522,124826092160020613624643610),(530,9076770979996205965462),(544,8633945525139679756445),(555,9003042532902391095453),(560,9298023808193998979227),(561,76170776109298042581254292),(568,11806208966990563106833),(580,42540427933790804557171224708098810013),(587,105565935550622),(589,414378996554448916),(611,689131016531419203),(616,887298196832829572),(617,896305396087570564),(618,950348591616016516),(619,124804368744580),(627,15302492357),(628,13691822212),(629,15302434948),(635,12027736550504854511622),(640,126458200178887),(641,14966907031),(642,126457663250566),(643,126458200121478),(654,544953148775776264),(657,633901772974231069891986161824),(660,76472860125378542650794137),(662,15053020595190753755202),(664,923326993851793540),(667,932334193106534532),(670,986377388634980484),(672,119860593524899),(679,126034501605920164077404172),(729,119861130453138),(731,2029313002488157380616),(735,9335178538108174377117),(743,1445708811263516697),(748,53199193175658590463164552),(750,999917878962077846),(753,227056533880894),(764,12986944727088527310875),(766,968378385771675798),(772,1153051260939018415),(776,1585320401255530525),(790,7084410007501344563347),(794,1585320401255530527),(799,12986944721041146249247),(802,122407650373614628820762655),(804,9002835366219214913669),(814,9076897086833086128283),(823,2629943),(828,74357239909522245437104278),(830,76473782561664169179316385),(841,1769970735361318978),(843,15436906723),(849,129757741613220),(852,3456759802112509794809503356636015011421011972),(855,579414275993122874328551260319),(858,1153051260939149481),(859,1121531563521794201),(878,25636462686),(887,10293760624173689438274),(893,29319919527907518419558425),(896,229254349078548),(901,1648378493358686254),(906,131407076245678),(911,7674552683927042113669),(923,1945622115810689074),(954,113260906021007),(957,15436030019),(959,17181909208),(960,274854729019115366590001463342),(967,138555311210682),(979,1153060608667254972),(981,1387141674136125465),(999,14351864145614343290884),(1000,436896997308801053),(1001,14499438098204019703812),(1002,136905708208309),(1003,16913301545),(1004,14352044302795457003554),(1005,14942159955973048942596),(1006,3318039),(1007,15089733908562725355524),(1008,1531277205123080212),(1009,3210048751038095368212),(1010,1540314091997552710),(1011,3579060201954503745574),(1012,3547445),(1013,3394570222325865824276),(1014,14499618255385133416482),(1017,3318029),(1018,1153060607593439420),(1019,3547409),(1021,11806208975238779363353),(1023,1441187618913443888),(1025,1153060608666992819),(1026,3350807),(1029,3449113),(1031,3514649),(1032,3547417),(1035,3350811),(1037,29319402748837683754336268),(1039,3514653),(1040,3547421),(1041,3383583),(1042,1153060609539711191),(1043,8449617710833030078531),(1044,3547423),(1046,1396146124611641369),(1048,3186983),(1050,3252519),(1052,3350823),(1055,14352044320389790793794),(1056,14499618272979467206722),(1057,14610298719827390726178),(1058,14794766178158820032578),(1059,14905446625006743552034),(1060,15089914065743839068194),(1065,1878038431565905940),(1066,3449141),(1068,2150098842092411620113824656441348),(1069,8633945525140149616802),(1071,3449143),(1073,3547447),(1074,14942340130748496445506),(1077,3350847),(1078,80273342496803),(1083,3547457),(1084,1396151622304178198),(1086,1396198901304148006),(1087,77379960255354305398439967),(1088,3481929),(1089,3514697),(1090,1837524729771876418),(1091,1878068121400131634),(1092,16912810085),(1093,3219805),(1094,8449581647400253988931),(1095,80273342496875),(1096,756685010740740136),(1098,819740900598718518),(1099,3449173),(1101,3514709),(1103,250092300902420468911854297110),(1105,1107986125795221654),(1107,7674606730971398152334),(1110,1026900988382969956),(1112,981897982156210240),(1114,138548264091780),(1118,2891897),(1119,3514721),(1120,963850593599782998),(1122,819735405523927094),(1123,1035908187637710950),(1124,3416421),(1125,3481957),(1126,792726454291079303),(1129,4021795574921199894572),(1130,210013029646395),(1132,1783486482179801134),(1133,684627416702812184),(1134,1008886589873487968),(1137,810728206269186100),(1138,1860053722890649650),(1139,657604719426961424),(1140,1121499673590669445),(1141,1153060604975915181),(1144,544971293066526751),(1145,1153052361591742640),(1148,8634116662475879710870),(1149,240188780588218509647962955798),(1150,1134992872366907445),(1151,188022998622278),(1152,419245489656327939787882393942537349005318),(1161,1026915284316102793),(1166,140753327743152),(1167,73752887527039391577047177),(1185,1117012568181407864),(1202,9150409303414520447096),(1218,711649014467035166),(1236,1153058409308528856),(1237,9335183033459317022882),(1238,1040455772025577638),(1259,1040455772025577641),(1271,1544768760739938326),(1282,5192923325413826708133835431026844),(1292,1153052361860325581),(1302,68915413343130452315144324),(1304,1396163716932083743),(1306,1031423831812767891),(1308,4464404828952696447005),(1311,1035926876180766772),(1313,1116972980930379896),(1315,983027757818548724375484547076),(1343,1540287703718486098),(1344,9003042556543501901988),(1345,29319919527889374464344072),(1346,1107989974220185750),(1347,846776247090651269),(1348,188022797295638),(1349,6383316631413488566420),(1350,210013029818430),(1351,4990076947966394960892562672631956),(1352,1387141674270367769),(1353,77378373691278472095498400),(1354,3383639),(1355,3383607),(1356,2547993),(1357,18740379584583234373206036),(1358,2287643992258695602198),(1359,7564052382712138514580),(1360,130857387319462),(1361,10330568524683647590420),(1362,544971293066657824),(1363,2810137),(1364,1396183508611162134),(1365,1589822349669490710),(1366,12654903331561725681686),(1367,1540282755446104086),(1368,1396149973036736534),(1369,11437373172956055117855),(1370,864796143829500051),(1371,186923151450132),(1372,1099004218328064164),(1373,1121531562246447257),(1374,3383679),(1375,170981440864318),(1376,9445872510600803221691),(1377,5838921759),(1378,130304208306228),(1379,16443154552),(1380,141303955062848),(1381,9445872512251077689564),(1382,1134995623226376222),(1384,8633945526239057166495),(1385,3137657),(1386,423388948346355732),(1387,9150310206077084893214),(1388,2531613),(1389,6715326459403781218327),(1390,2892119),(1391,53332421361696),(1392,4058720597062372016160),(1393,188571747647508),(1394,8191327264457945718919),(1395,1153060609539883224),(1396,227057339187262),(1397,176479804309566),(1398,12581116359116990316576),(1399,1855536379099480096),(1400,2548021),(1401,3416405),(1402,2892117),(1403,1139544861513105604),(1404,8302007728900203028615),(1405,12654903335411828523040),(1406,29319919527919614859722784),(1407,194071185047614),(1408,29319919527907518889558048),(1409,1445708813008764960),(1410,19647332235247982129446932),(1411,11400380605617169367072),(1412,227805752716839498075793948684),(1413,3025572302003441532948),(1414,15975272215088604815391),(1415,210014103650387),(1416,3579082725450399875092),(1417,9334876759545986842757),(1418,1720442134173589559),(1419,6235715653377287422097),(1420,2531449),(1421,2793593),(1422,544971293200875552),(1423,1026943868463800416),(1424,4058707070319363227680),(1425,1112523260997050516),(1426,70729281728435107755532450),(1427,544964695325704212),(1428,544965795038658580),(1429,1441187618577842208),(1430,544971292731113504),(1431,1153027620096778400),(1432,67101249760377172994998414),(1433,1387138925356941332),(1434,9187586552975697830038),(1435,16712114228),(1436,136905573990583),(1437,210014103388211),(1438,1153060608197492924),(1439,2150158270771006118241827568320546),(1441,139104663568436),(1442,9076622340864785694855),(1443,1098981675319402643),(1444,76473782561664168978030773),(1445,9445872513898734166197),(1446,9445872513900343959613),(1447,47192786773696275059997253661658087436),(1448,9076901584935490994326),(1449,14094852755069543694398),(1450,855784545856962695),(1451,59848580340445931772117127),(1452,9445872513898734067869),(1453,5192923329947815094563755007525026),(1454,1396146124410314774),(1455,1108020210789826710),(1456,9187586552975227928726),(1457,9150310226421875671070),(1458,6198831174628346757150),(1459,1098981675453816980),(1460,1053947328648847525),(1461,3416373),(1462,12986944728738600050713),(1463,1153060607593390268),(1464,1153060606586618013),(1465,2793781),(1466,3025572303103154487316),(1467,9076798002144061571207),(1468,855784546259771542),(1469,3137857),(1470,1153058410180960472),(1472,11342733448),(1473,1099005318040944804),(1474,66526292508692),(1475,76472860116370793573269658),(1476,8302007728899599098006),(1477,210013231210558),(1478,1153060608801546448),(1479,116010759012502),(1480,210013029646387),(1481,1153060609606852796),(1482,77380587521269540660576461),(1483,1153060608801546416),(1484,1878038432035807252),(1485,1040428282288341127),(1486,1099008066954502340),(1487,9445872513899808129203),(1488,9224371956933029240979),(1489,210022760693822),(1490,1153052360450777257),(1491,1153060606787821737),(1492,14094852755069543628822),(1493,968374537145335958),(1494,118208439959606),(1495,1139511323186667668),(1496,106114214838408),(1497,9445872482559699689625),(1498,2398346975799809458208),(1499,5192853998655858964055549866664086),(1500,2398346975800010735636),(1501,8191327264457945768071),(1502,1396151622304153638),(1504,1441240395807178812),(1505,7969754636151019479173),(1506,74357940935341590908985522),(1507,1540284404713799750),(1508,66526963753027),(1509,1387154318989631508),(1510,5829855727766254919704),(1511,3449175),(1512,210562785665046),(1513,1441205211434975263),(1514,3137847),(1515,262468376417292007190525165572),(1516,9003042535651304448173),(1517,9335106447525834768546),(1518,9187586568371142574232),(1519,169328347734041),(1520,1387141674270367780),(1521,1121496924677243028),(1522,436899747228860436),(1523,136904701050904),(1524,792726454156796037),(1525,1139531116677685405),(1526,1139536614974398628),(1527,76473634987712128386293907),(1528,136904701575349),(1529,1396149973036736550),(1530,9335106447525364908189),(1531,68009715161149554038136982),(1532,129757741613093),(1533,194071990353982),(1534,549703412597448901392638066830),(1535,8633927509091902857378),(1536,102768140539723291105574980),(1537,75566940623001156505264311),(1538,102767697741326871419387986),(1539,12544812896396155289620),(1540,3514711),(1541,2810167),(1542,1585320401456857117),(1543,210023566000190),(1544,8633900483645847994530),(1545,1139511323186667653),(1546,1396151622304178214),(1547,42041825443638678169279933591151755396),(1548,1531277205123276829),(1549,140754200477877),(1550,125354526449688),(1551,140754200461543),(1552,77379886400858107520745629),(1553,92369178107928),(1554,1535780805556273184),(1555,11806353092075787255839),(1556,9445602264932790042685),(1557,188022797295686),(1558,1544764912113598486),(1559,1950076232515354632),(1560,77379886400854259230040221),(1561,1720442133703827487),(1562,186923755470868),(1563,186923755470930),(1564,98966515687445),(1565,140754200477925),(1566,14647012050793696116740),(1567,1121526064957112516),(1568,1873515038850056200),(1569,1153058408838643864),(1570,140754200355045),(1571,16980582615),(1572,1153027620096827559),(1573,12545173129388817154068),(1574,125356405588009),(1575,67102393593621030745907350),(1576,10330361346455935041553),(1577,117658348167263),(1578,26297162157928486757777430),(1579,74357940935341591244529842),(1580,15302434981),(1581,7748182558004821513694885544558626),(1582,117661570228358),(1583,10330424401798990340103),(1584,10330415389651731947542),(1585,125354929758238),(1586,186926976696388),(1587,1098981675453816996),(1588,74357940935336641831592114),(1589,1121530463137751193),(1590,1445673074249859080),(1591,70730683680981960566825122),(1592,1387138925356941337),(1593,1099004218326949925),(1594,14610298737421724516418),(1595,9187334333253817720985),(1596,8633927506343123763357),(1597,75566055071195379098968221),(1598,1261083214357930004),(1599,3579028675655385718804),(1600,2531609),(1601,140754468937959),(1602,1445673074249875476),(1603,125356540370998),(1604,1098977826827509908),(1605,16980582631),(1606,1387137825643986969),(1607,247727118711250969),(1608,139104933036276),(1609,16980582646),(1610,92919738802185),(1611,140753461944496),(1612,554009278781251606),(1613,139104933036213),(1614,10330613566177009647636),(1615,7563957791726800871560),(1616,9224227824150620070042),(1617,1860038327513047078),(1618,1860038327513047062),(1619,436879403981725721),(1620,66497856775238581375606917),(1621,229254348963860),(1622,92368640614409),(1623,29319845686869884097691656),(1624,1139536614974136484),(1625,186930197839892),(1626,3579082729299630407712),(1627,139104933036248),(1628,9445804940111704883334),(1629,864776896871931929),(1630,1139547608681193629),(1631,1396146124611698710),(1632,18740379517029239962648584),(1633,2793753),(1634,1261030437799796758),(1635,1531277205123473476),(1636,10330415389651463372805),(1637,9076770979996205498463),(1638,62870636653085369849487502),(1639,1544788004810915872),(1640,29319919505392267518197777),(1641,7674624745369370738828),(1642,125354794885148),(1643,1261030437799796756),(1644,125358687567913),(1645,963862685744357416),(1646,63475173286816934754680979),(1647,1387176309222187028),(1648,136905574064343),(1649,3579060208551909138461),(1650,16913301672),(1651,113260906135695),(1652,138548934877277),(1653,1139547610896007344),(1654,8523404687681248616600),(1655,819740897712480277),(1656,702645114888167556),(1657,63777589254200074196631684),(1658,25942836127355921462632720756362311845709443399697),(1659,136905574113505),(1660,105565935476894),(1661,1121523316177813670),(1662,1121520016703365301),(1663,74357239914028594649227462),(1664,9076811514592278274246),(1665,972895730301067411),(1666,9150553435095270719608),(1667,9003038032051945513128),(1668,1107994922022486151),(1669,66497856833789775383339156),(1670,274853821881965740856030101538),(1671,1108016365720871078),(1672,7969745628951496278151),(1673,633896029395829624506663829661),(1674,77379886400860856299815071),(1675,77379554463065167451390111),(1676,118209782243481),(1677,9445746394417134690464),(1678,138552827691103),(1679,1387141674136125469),(1680,972865490711134341),(1681,136905708314840),(1682,136904701681880),(1683,16711950552),(1684,846776246755106969),(1685,9445602264932722991264),(1686,77379886400860856299806865),(1687,1130537659506532500),(1688,9445746397716005191887),(1689,9335106449724992143520),(1690,1108012517093335079),(1691,2809977),(1692,633896029395852146353091379345),(1693,75564874335441879278280861),(1694,609134509597110200597730304150),(1695,103366240837765),(1696,1108012517093662791),(1697,66497856896837421320347796),(1698,1153051260871901359),(1699,1108012517093875847),(1700,124807187701924),(1701,124806717800596),(1702,11806353092076257116189),(1703,8302021240249378193558),(1704,1040457422433992870),(1705,1153027618216861757),(1706,1040432131183132807),(1707,67102393539577835217404049),(1708,62870636594538024132477063),(1709,4990076947966727011303534261092500),(1710,1031423832416747653),(1711,626473528607483721824894992534),(1712,1040435979809628310),(1713,74357940935336641697374386),(1714,855784546394038422),(1715,609136020754362200886062203014),(1716,9335151509363249086587),(1717,6494006103054195196039),(1718,633896030576466281221019943071),(1719,85772108734599),(1720,9335106449725394895010),(1721,1108016365720871110),(1722,9445602261084432236694),(1723,945860547475350514149565907006),(1724,544971292261220383),(1725,1950094376940470304),(1726,1135007172259405847),(1727,9261364533069014925476),(1728,77380587570812985120686244),(1729,8486322015906839584791),(1730,16913301573),(1731,125355601207437),(1732,1121499673590669476),(1733,1121500773102297238),(1734,140754199961781),(1735,9002880402216092672153),(1736,125356406153268),(1737,16913301625),(1738,423386197889835030),(1739,9076870067985174683817),(1740,9445602261084499468448),(1741,633901773306294968571034615953),(1742,532369531816794499237045960839),(1743,7047444454062500708488),(1744,1098981675319574661),(1745,5192923326925279062997258722361504),(1746,227799103071384259407772860436),(1747,1531279404817424409),(1748,3579028675655385718809),(1749,154487558275092),(1750,3394507171931082620936),(1751,436886549196644360),(1752,633901773675243375687850434728),(1753,8633945523490613641361),(1754,119988322814686348131360772),(1755,869298093987987519),(1756,9261373529272213880982),(1757,10330320812410021150725),(1758,968373436358566035),(1759,9150454357554480742416),(1760,1744450650320982405170890815881220),(1761,1585320400316006417),(1762,1396149973036482579),(1763,1396149973036507155),(1764,968380035039142047),(1765,186926976614468),(1766,186923487027268),(1767,1026918033095172228),(1768,193520556793888),(1769,1261025489930362899),(1770,3579091739246321729556),(1771,1396161518378606614),(1772,9445872510600199241915),(1773,262461726587306266396180365340),(1774,7084274891259944075280),(1775,1720435537305067551),(1777,9150589481488032718968),(1778,1720545485649223727),(1779,11437229051169969717255),(1780,435807185773826451725500874887),(1781,1720442134173540383),(1782,983009018435119846320362479641),(1783,7932964743439010234398),(1784,869283249304879120),(1786,3137817),(1787,3506297),(1789,210014908588079),(1791,210013029539887),(1794,1139542110049312935),(1795,1135025315879510148),(1796,1396146124343336982),(1797,1053948428160475298),(1798,6896281739058667942238757245206532),(1799,106115557138460),(1800,1139516820879220884),(1801,3088665),(1802,3189390417520020448685580660267959151621275666),(1803,119687567288490562035482690),(1804,1139516820879220900),(1805,141299458506806),(1807,77380587498732848476881044),(1808,519969070832907477834538448757599385255970),(1809,14094897806459651350560),(1810,108312969494662),(1811,74357461157846294518423702),(1812,633901773785995902122192183464),(1813,1585320401322639391),(1814,8634103167071704154212),(1815,18135842874288826065534996),(1816,544983389171138582),(1817,74356870862035935812698271),(1818,4990022472863264925714901640593543),(1819,210014103388219),(1820,1040449725315408017),(1821,134153036538019),(1822,122105418783587037975224354),(1823,1108012517094252719),(1824,981902380337037398),(1826,136354743648297),(1827,74357461319984127709347974),(1828,1950094376940568608),(1829,1265547233580253216),(1830,9335169515514481582200),(1831,9335151509363249086651),(1832,9150553435095270621214),(1833,9335183041156771053688),(1834,9445602264933595340945),(1835,42540427923887284243059351183133474978),(1836,1117019159478968361),(1837,633901773822772284584671551608),(1839,138549069095007),(1840,1108012515215138982),(1841,8032705744873831698109764559454240),(1842,5192923331761572821916468500611234),(1843,70730204155725630730969234),(1844,14942340134597927993410),(1845,14610298741271156064322),(1846,3579091722751634022425),(1847,1585320401457225760),(1848,136905708437697),(1849,42540245352485453219080271321361612962),(1850,29319919473846178935898120),(1851,74357461301979076122427542),(1852,1035927976631779369),(1853,4058720581117305683999),(1854,194069976989716),(1855,3579091739247663906836),(1856,968389929234120836),(1857,66498484090639526938181777),(1858,1139544861513105572),(1859,7674633752569565028492),(1860,8412530502476195242009),(1861,7895918079571503816727),(1862,11437274089915626545177),(1863,1477290084553752584),(1864,11437445232199360462895),(1865,10330541510782464761876),(1866,7674638256168252850309),(1867,9076653868811560542377),(1869,1531279404817391621),(1870,1153058410180829337),(1871,16711876801),(1872,1585320401456799761),(1873,515044718053547161499015979150),(1874,1585320401457127453),(1875,1139547611433017560),(1877,9335178535360133865692),(1878,1139547610023387289),(1879,1153060609606852828),(1880,534844504831993607548247916688),(1881,609136020865042665328319053961),(1882,9076811512392851906713),(1883,70730462464188607576211593),(1884,1153047412648550576),(1885,4501442454832206561312),(1886,29319919527919614859411478),(1887,50780529785106249844555816),(1888,3579091722753043333149),(1889,74356907868122320588816537),(1890,75264118746180299598749830),(1891,126455112474664),(1892,972865490711117959),(1893,9003042556543434522756),(1894,9334921799940239065116),(1895,1878054376430805021),(1896,76473782561666368001245357),(1897,1099004218327867565),(1898,227055460081686),(1899,6198813158030546354216),(1900,9187586565073077551201),(1901,12986944724889504325663),(1902,1099008066954502308),(1903,5903665252851260727429),(1904,1121526065091354820),(1905,52896666541324006669254792),(1906,6678478045741919027240),(1907,1121527164602982497),(1909,1153060609539743964),(1910,10810269458237556883522),(1911,186921473450009),(1912,85839452097665674579779604),(1913,604185468453016533304583037105),(1914,1031423832416821381),(1915,67078330368062),(1916,170428463505443),(1917,12617964804669589348377),(1920,66526628167748),(1921,66524950208537),(1922,1031427680908943508),(1923,1878139039900123186),(1924,9335065933273747423377),(1925,3088695),(1926,2547833),(1929,75567051312475548071641266),(1930,1387141674270367764),(1931,1396151622304153622),(1932,3394507171931082637332),(1934,15301812291),(1935,436886549196644374),(1938,1531277204183556121),(1940,16712122435),(1943,1261025489527685137),(1944,1540278905813262361),(1945,29319845718422571293335581),(1946,1585320400987365405),(1947,76473782584192612475347125),(1948,3375225),(1950,31133418915278655752429609),(1953,1067452079008948356),(1954,9445872506202152771741),(1956,9445872482559229927577),(1957,12618536761822265499670),(1958,3025572305851933671444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2669526,get4 s2669526 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2669526 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260c1368dcb0345 0x2bcc41384c90c96 0x23b454a85c711de 0x13340ee8a2b0996) (w 0x209e3b68a3683bb 0x131a0eec1dd0ee5 0x444681dd02be 0x131e170830c83bb)) (q (w 0x2904446c7691a45 0x38c20eec00103ba 0x132c0b68a2b099a 0x29124b1c001026e) (w 0x280e3ad89839922 0x44b18a410ed2 0x285e3af8af692c7 0x28bc3bc87171db1))) (q (q (w 0x7743ad85ed1dc2 0x77634a80010eda 0x258c0ecc2f503b1 0x77452080010eda) (w 0xbd63df8b3c83bb 0x1dea4b1c76f0811 0x1da44c141dd83ba 0x29043bdc75b0002)) (q (w 0x1da479441dd83ba 0x260e0008bc91482 0x3c7251ec5ff0cbd 0x1dbc59a41dd83ba) (w 0x2b3e2f5800102da 0x15e468480d30a09 0x1dbc39f85df0bc2 0x41fa85eb02da)))) (q (q (q (w 0x28ac0ee8a41159e 0x43b7877d1306 0x28ac0ee8a410bd6 0x5b43b78b611306) (w 0x77452085eb0002 0x28ba1fac9831456 0x29021fac3f50382 0x10120eec3f503ba)) (q (w 0xfc0d243f585c2 0x16c7614983806e 0x197a517c76f00b2 0xebc1e84acf8a66) (w 0x1b3441381d895ef 0x18c434341d98002 0x209e11e8a388d0f 0x28ca0ecc1d91481))) (q (q (w 0x27523bdc6c90ef6 0x316436b8037098e 0x7740008a3309d6 0x1a820eec77b146e) (w 0x280c0ee477b8e2e 0x7640eec0010ed2 0x280e30687a883b3 0x28e61dd876307c5)) (q (w 0x76409b816d1e95 0x132c3b988ed152a 0x7745208001099a 0xadc09083e283b3) (w 0xd2416141dd8ec6 0x6f60de80fa966b 0xfba5a0c2b71471 0x13fc7404aaf955e))))) (q (q (q (q (w 0x2d863b585dd0bbe 0x2dfe15b83bd07bd 0x1c92592c38d1649 0x1e9c5fa870f0722) (w 0xb741c8830e977f 0x31663b684009793 0x3092648c5a51c61 0x372e30b8c19047e)) (q (w 0x1af435f876b18b9 0x300e3b68c029bc3 0x37ce23c847f167d 0x1e8459e878b17fd) (w 0xdcc02084e90ab2 0x1bc435d869f0d42 0x1d943ac869519f6 0x1041614bff8f8a))) (q (q (w 0x37f634a89d69bf3 0x380612f824b121d 0x1e9a5e6c25d1799 0x393a701c4550f82) (w 0x1f7a70ec33117ea 0x236a718c1070236 0x253c0098019003a 0x187c2d68b86929f)) (q (w 0x390e20f81ce970f 0x318272ec4170661 0xc41834c618472 0xcc18340318072) (w 0x21641e84e99807a 0x390e721822c90b3 0x3aa62c882490ce1 0x1772761c5ef0345)))) (q (q (q (w 0x1e8a774c16d0bd2 0x3bf639e874b08aa 0x2a541f780530b95 0x55447b88ed10c6) (w 0x26ec27887e680a7 0x3bea3f3c2910eca 0x218449a8c090b4a 0x26cc5de84f10bda)) (q (w 0xa443b287e71376 0x302454447e78526 0x2ace559815310c2 0x11d40d880c9042d) (w 0x9d440a89111af2 0x159c2a38957108a 0x3b6c3368c0d0c6a 0x20a454a88bf0b8e))) (q (q (w 0x1dcc47b88ed11ea 0x269c18d80070b4a 0x2a32003c63b137e 0x11d469b85c915a6) (w 0x2d044db40c98c96 0xc6e36786c7132e 0x35724d3c7691925 0x57c43689bf8252)) (q (w 0x326a77fc3bb02d2 0x392c0c44c9b8ed2 0x3c3e64d89ca9c97 0x26ea74bc48b1d2d) (w 0x7d406e4f118da2 0x1da455d40dd81c2 0x2aee0b685e083eb 0x21b25a2c17b1689)))))) (q (q (q (q (q (w 0x774202812905be 0x3bfe1dd8eff1682 0x3c6e16f81690809 0x3c760b4815f10d9) (w 0xadc790c6c7136d 0x204793c30d1e47 0x484094886d05be 0x1db44dd8f0f138e)) (q (w 0x26ec78789c70636 0x1b1c4dd431b8eda 0xad404384c71e53 0xc6c77f89b71e3a) (w 0x3ca2263cf0f138e 0xeec263840505c2 0x271c18d8eff136e 0x1cfc07d431b9e1e))) (q (q (w 0xcc434b8c68898f 0xa341ed82af056e 0x1d844e54c699382 0x3bfe1dd841707be) (w 0x3c3c4e387631e41 0x3ca6709818e9e43 0x93c0348f2b8ee6 0x216c1a189a30622)) (q (w 0x3bfc1988f2107be 0x3c4091895718d2 0xc6c49a89c1051a 0x26ec54288a301fa) (w 0x271c1dd840505c2 0x3c846d04c699e1e 0xc4477f83310686 0x31a443682b50066)))) (q (q (q (w 0x2a1416f82e11376 0x270414684051146 0xcc1864c698776 0x3244d14eff856a) (w 0x25dc1ed83d91de6 0x5d44d7830d061e 0x3bfc436817b00ae 0x3c3c4e389c107f2)) (q (w 0x622064c0ed026e 0xf6e12780a38146 0xc441ed83a71345 0xad4095803312ae) (w 0x324200806110da 0xeec634813701da 0xc6c49a8f0f138e 0x15c79340c981fa))) (q (q (w 0x3b41fe8eff10da 0x271c064876d1376 0x3c8c4e343db9e1e 0x3243b689bb1e1e) (w 0x31a62458b7887fb 0xa341fe83df10b6 0x32439c83bb1382 0x32540c743fd87b6)) (q (w 0x23dc43b8811095a 0x31e44ab824f0ee6 0x24d407e89c1051a 0x271c1fe89a30636) (w 0x1ce41ef84291e1e 0xc2218dc3bb0192 0xc6c16c83ff06d2 0x1db44dd8f2307b6))))) (q (q (q (q (w 0x32678789c70192 0x2d0418dc6d3136d 0x32678789c70192 0x265a1edc2e71a1d) (w 0x271c06483fd8db2 0x8fc6ea40c99e1e 0x2c3c2e44c958c2e 0x343e51781a6961f)) (q (w 0x3bce15b86f11db9 0x3c3e14982911779 0x1722790c14907dd 0xadc7424c2d985a) (w 0x26ec36489b71e47 0x1d8460d87450eca 0x1de43b28f109e4f 0x3cb615e8cb09e23))) (q (q (w 0x3c9c4cb87611e21 0x3c9e13584be9e23 0x39ca79dcf0d07dd 0x113c25e8b93074e) (w 0x39ce3b089c1051a 0x3c4479fc773138d 0x39cc4d584bc9e23 0x26ae22789c1051a)) (q (w 0x268c4d584651df1 0x3c4447b88631e1e 0xc224d5c0c9133e 0x1ee479f4e73855e) (w 0xa445de8a9711da 0x3244cf89ab0526 0x26ae3e089aa8193 0x3264d580c91345)))) (q (q (q (w 0x1ec24d5c75d1d39 0x156c2744ef997aa 0x39c63ae8e709e1f 0x3c82788c2850985) (w 0x17c2790c2930522 0x3244e54f3f8302 0x3d062c886728193 0x1792730c2dd1cc1)) (q (w 0x15c46f04f47826e 0x9ac3574f4b8d7e 0x1d8c21f8b7e8d5f 0x3d46126818e9e9f) (w 0x31727a9c5a7110d 0x67a7aac6bd0af6 0x21b27abc1690102 0x67c20280870786))) (q (q (w 0x3d663b682e11eae 0x2444124863b19a1 0x3c740b2871f12ee 0x15f42b88f59026e) (w 0x170c276850718ba 0x37f418d45079eae 0x141e28386cd1376 0x1af238fcf5513ad)) (q (w 0x1b644e34cd18e7a 0x3d6e1f7899e9e3b 0x30ea7aec5ed0efd 0x2bc47904f5f8ed2) (w 0x3244cd828f18e2 0x2f7e58c8bde95e3 0xc6a790c0c91336 0x255a18dc7bf1d5e))))))) (q (q (q (q (q (q (w 0x183431485bb0232 0x272c18d80c91336 0xa5414988e50f06 0x4dc761431b8b4a) (w 0xa44283899f07de 0x26cc4e385c30526 0x24d454b89c707fa 0x26cc60c89571e42)) (q (w 0x3244cd89c70636 0x1c4bb45078b4a 0x8dc13b82611346 0xa3c1498b26800f) (w 0x3f4593c0c91336 0x30644ab80070a0e 0x3c8449a831b1366 0x271c064899b0b4a))) (q (q (w 0x271c58d89c71e72 0xc6e31c8668800f 0x1d64283c7690ef1 0x3d864e580071e43) (w 0x25dc4ab826b0911 0x26cc27883f30fa2 0x1d0c3b289bb0bda 0xa4c14887790efe)) (q (w 0x3244cd89c1051a 0x272c00387590b4a 0x3d844cf8af1126a 0x1de43f3877e851b) (w 0x268c4e580070eb2 0x141c4cf428d851a 0x1c4e58759051a 0x1e4e580070f72)))) (q (q (q (w 0x129a146c6290f49 0x1e1444343f388ea 0xf6e3b683da8913 0x1dfa3f3cb730b75) (w 0xb8428249c18bce 0x1d644e54af18af2 0x1de43dc89ca9ec3 0x3d8400389af0ece)) (q (w 0x3d8e04381a89ec3 0xa4409b816d1eb5 0x3d6e00389af0526 0x1c9439685750e29) (w 0x265c7b08f1c9ecb 0x3c367868f5a9e3b 0x18ac7adc04109d1 0x1d7c3d386a10d3e))) (q (q (w 0xf3c2148b930e96 0x46447b89570fd2 0x26dc3788b270ee6 0x271c14782930da6) (w 0x255e064899b1ec2 0x266c7b08bdf138d 0x3d9e49a8bdf8192 0x3da637b85990e59)) (q (w 0x1a32291c6250a45 0x2dc2141c2830b3e 0x255c4e54f6b88aa 0x3d8478689c692af) (w 0x16d478387a89e1b 0xa5614a82930c1a 0x25dc4888b1707f9 0x19b433986410b22))))) (q (q (q (q (w 0x3d6411b8f61138e 0x1b3436c89bb132e 0xf3c4cf8429052a 0x22fc378875f177a) (w 0x3f44db88630fd2 0x1b4c47b88ef11ea 0x1f044d18773164e 0x271c14782930522)) (q (w 0x3c34064899b1ec2 0x24d42f489b312ae 0x272c00389af17be 0x255c3e089ca8193) (w 0x3d8479c89c6851f 0x177c5788404852b 0x21b42d78d030786 0x1dbc0d28a2f010e))) (q (q (w 0xa5454b8bbd133e 0x26bc14982911e1a 0xa3c4d180c9000e 0x271c59380fd1ece) (w 0x2502003cf1d1ec2 0x133c44240c983b2 0xa3e267869283b3 0x322148cf310191)) (q (w 0x1f047b542939dde 0xff63b28ed8852b 0x115a267cf030191 0x1d7c56044578ec6) (w 0x1a4e3b28f128b6b 0x3cda436c7b91dd5 0x1d845a448858eba 0x24d63b78b449223)))) (q (q (q (w 0x2c8a4a0c76316fd 0x5476249578e72 0x11c6123847092ef 0x3ada1b5c53906d5) (w 0x1ce471449978b26 0x267e3b08db09337 0x2a4a4d1c24b1cf5 0x1f0c6cd49af871a)) (q (w 0x26de1288da89367 0x39b24ddc7611cc9 0x18e447d49c784a2 0x244006809291f7) (w 0x4bc00781348123 0x1afc3a286c28127 0x4d61df81dc825f 0x77636786d514c5))) (q (q (w 0x1afe2ac855d040d 0x14b2361c2af1c31 0x3fa4e5c60f0c2a 0x399a07fc0070212) (w 0x1b647634a93803a 0x2bc66f78a009583 0xf4a591c1d911c9 0xe8c3964b278556)) (q (w 0x2dcc1eb4b458df2 0x1e8c30684290b76 0x52456a4b498f42 0x7425bfca01127e) (w 0x824105800f04ce 0x2d62104cd87058e 0x324a5efc7890c46 0x366e3dc8b590e86)))))) (q (q (q (q (q (w 0x3f4093863916fd 0x1de43b389571436 0x116c3dc87591b1a 0x36a634b875696ff) (w 0x18a450e860d16fd 0x156c3d34b7f9b36 0x2a5c54a8aae9b37 0x2bcc7918c06955f)) (q (w 0x13c42d28efb1142 0x1d943b38a211436 0x28043ac8c1b0e8a 0x258408687b91b1a) (w 0x3bea6d8c93f16fe 0x1ec278818b154e 0x25840868def8292 0x16946d889d316fe))) (q (q (w 0x24fc3dc8d8d1402 0x3bec2768bfe9c53 0x201c5798a95180e 0x17c403d818b1012) (w 0x38a451087650eee 0x26942e185a50292 0x4345008759144a 0x274c49f8b7f12c2)) (q (w 0x1dde3dc8d8d1b62 0x1dde3bb8c471435 0x1a845ffc5591eb5 0x301e378886d0d3e) (w 0x22845798c37143e 0x13c430b85a5178e 0x1d942f68a21143a 0x1de43bf8a1b0e8a)))) (q (q (q (w 0x2dfc4b087771356 0x272a3bbc7b90eb2 0x1c61b85bd1c62 0x36c62f9868896ff) (w 0x2a9e0c48aa71511 0x38a6206840f07d5 0x38b2732c1490315 0x11643d34e2d94ce)) (q (w 0xb7c1864e678df2 0x340994e6d8102 0x13c42e54e7b802a 0x8d413081ce9d6f) (w 0xee41f74ec58466 0x1fe408e43b9829a 0x68a08ec0070f9e 0x29ba3fcc1610242))) (q (q (w 0x1b345394ec78d9a 0x192c2408ba89db3 0x1b4c52b4eeb82a6 0x3c0e16d83069ddf) (w 0x2552783c6cd14b1 0x2432786c90f04aa 0x3c36786823f0492 0x5240a681550239)) (q (w 0x3c7631487a89e27 0x3c8e2cc86270d15 0x8141ba834d1cb9 0xd361178b310406) (w 0xfb41f5804f02b1 0x15c02d85dc9cbb 0x3cde138822c9e63 0x16ea79ccc990f61))))) (q (q (q (q (w 0x1eaa58dc60d1636 0x16540094f598766 0x90c0c64f618b36 0x3dae3b38cb69ecf) (w 0x33d262dc00718b5 0x1c6864cf5800e 0x240600389009a1b 0x2a3e7c0070f9d)) (q (w 0x1c3e9400b800e 0x2f5e0038bd68fa7 0x30f23efc0070fbd 0x1c3ed4c3d800e) (w 0x211e00388468fb7 0x210a424c0071091 0x1c3ec4843800e 0x1fb600387ec8fb3))) (q (q (w 0x291a18fc007063d 0x1c7064a47800e 0x37060038dc09c1b 0x2cfa710c0071c41) (w 0x1c71e4b3f800e 0x376e0038dda9c7b 0x36d26f6c0071bd9 0x1c6f94db5800e)) (q (w 0x216600388589be7 0x1fea003c0071c61 0x137434e47fb88ea 0x20416f830e9c63) (w 0x1df43b28a0c9edb 0x4945214f6f9672 0x92c5824f71823e 0x3dce23a86411722)))) (q (q (q (w 0x20de3ed883705ad 0x3dd650586c71419 0x85410b804d0fbd 0x75608a81d50206) (w 0x6c410a804d042d 0x205c0ea8107000e 0x19c4737856b0a5a 0x21bc41186df0cda)) (q (w 0x211a026c875117e 0x2bcc14941d58fb6 0x3dcc2538871009a 0x92c5c587b30f0e) (w 0x13632084750f6a 0x365a10ac1131609 0x16444974f738d2a 0x16f4003852c9eef))) (q (q (w 0x3dee38a87269ef3 0x11d40268e491211 0xb64198404d8496 0x1d0c3a7878b080a) (w 0xd2c1a087269c93 0xab43ed882e9efb 0x211c4098e14905f 0x3a9a70ac7db187a)) (q (w 0x18e43da4f7f8bce 0x290c04081a69f03 0x2a9a7c1cbc312ca 0x1f7c2964f858292) (w 0x18ac311894e9f0f 0x12b42338e3c9f13 0x3be45f94f8b894e 0x3be6169870708fe)))))))) (q (q (q (q (q (q (q (w 0x16bc3b781730bbd 0x3e3e378872c9f1b 0x18ba6cdc5591b35 0x3e463d187a70f12) (w 0x3e4e18780350611 0x323a5cfc74f173d 0x17a43474f958472 0xd3c1054f97850a)) (q (w 0xa646374f9986a2 0x17727cdc12f18df 0x20ba7cecb610a0a 0xae1e783d10056) (w 0x20be32384ef0b8d 0x2a9a0abc7d302ad 0x117a7cfc2430286 0x1b027d0c3210652))) (q (q (w 0x3e8e3b582e309fe 0x1c2a08ec0e70239 0xb646084fa586ba 0x30463b483ff0806) (w 0x3e1a7d3c4331a3d 0x1db41fa4fa989b6 0x3eae3b48cb687eb 0x3eb63a58753084d)) (q (w 0x3ebe1d8814907d9 0x312a7d8c2e10d89 0x23dc47787e915e6 0x1a7c7ad86a09897) (w 0x3ed636c89e29f67 0x3eca7dbca77074e 0x14d637486e50a6a 0x3dca7d9c2cb0d79)))) (q (q (q (w 0x16c62e4f738eda 0x365e3b68d969f73 0x1aea7ddc4ed025d 0x1b9c7dec6bd00ca) (w 0x5b42024fbf8dd2 0x1b3c1d389e29f83 0x69c07681a89f87 0x3f1e1688bf29f8b)) (q (w 0x17927e1cfc314ed 0xb446604fc98e7e 0x3f363ad85349f97 0x3f0a7e7c1130315) (w 0x20440c54fc39f9a 0x1b2c7e18a669fa3 0x203c63049e393c6 0x278e1d389e29f87))) (q (q (w 0x317452e87c91381 0x1b9c35d8fbf07fa 0x29bc3b286e90a76 0x52455747c993c6) (w 0x102427687e49383 0x278e01f84e88fcb 0x1a823e4c7c91f6d 0x37e434f4aaf853e)) (q (w 0x4940cf4fb78d42 0x3f560a685c89fa7 0x1c8a688c0611a21 0xff452e87c50b3e) (w 0x3f5e37486e50dce 0xeb47eb8fb514ed 0xc9e19583270f92 0xeb6031805f17f9))))) (q (q (q (q (w 0xeb411a8263039d 0x14fc00a806300be 0x3784195832f092a 0x18b631680fa846b) (w 0x2ef22b4c5691f0d 0x2cb45084fb58e6a 0x29443b586bd05c2 0x29dc193837d0c72)) (q (w 0x289437486e707fa 0xea44954b2d8f92 0x1f245128b2d04be 0x365a596ca5d064e) (w 0x30aa6cbc6e90dce 0x8d40974fd7952a 0x24ac12589910a76 0x28442378b1d04be))) (q (q (w 0x1b9c1fe8a771b2e 0x289452e837d0dd2 0xfaa11ac3270f92 0x23b44318abd1722) (w 0x3f663b9892b91ee 0x2cb423782350596 0x29dc1938d971422 0x1ba452e86e707fa)) (q (w 0x73a11ac7c9144a 0x1aec07784d30256 0xf7c4c88739045e 0x8dc09b820f07ba) (w 0x12ac1f88429075e 0x11bc49587ff177a 0xb2c1718303092a 0xcbc19589c50dce)))) (q (q (q (w 0xc9c1be86e90a7e 0x21dc3e48a2507d2 0x3bea077c8f710c6 0x23dc43181491bae) (w 0x37820e7c8ed152a 0x2c744c88237075a 0x1dac528846f1dd6 0x1b9c07786bd025e)) (q (w 0xdf4374853b0656 0x2a543e48a2507d2 0x3c72077c8ed157a 0x29ec4b886bd0e72) (w 0x2fcc21484330596 0x1b9437386eb094a 0x1f24512837d0dd2 0x23dc4fd886310ee))) (q (q (w 0x11bc11a877301de 0x3172077c7c9144a 0x3efc35d8d270bce 0x1b9c0778a770eca) (w 0x3be11a86e90a76 0x83e23a82430955 0x284211acb8f0bbd 0xc9c077832b9b2e)) (q (w 0x2a5455e8b5281df 0x29dc237877311da 0x365c35e8a110eca 0x1b9c03284ff14a2) (w 0xc9c3e48a250dd2 0xcbe27680ef0c62 0x28941d6c46f1fb1 0xb2c07786310f92)))))) (q (q (q (q (q (w 0x1dac37386e90d7a 0x29743dd8a7a8a7f 0x14fc53b83fd0efe 0x3bc2ea86e90dce) (w 0x14ec1978c5d0656 0x1db47d8432b864e 0x4ba197c6e90dce 0xeb453b453b8dce)) (q (w 0x14ec16586bb0eca 0x1ba4373832f1422 0x18c419387c9144a 0xffa077c32b01de) (w 0x1d7c29a432782ca 0xcbe0778ec68657 0x29ba1d6c3bb0801 0x299a077c0ef0d92))) (q (q (w 0xcbc53b80ef1f9a 0x10ac218884881df 0x100229ac9cb065f 0x2ddc6b3453b8e82) (w 0x119409b84088a7f 0x1ba612e84aa8bab 0x1bae08f815d162d 0xf7a3e4c16d07fd)) (q (w 0x14124b8c7390e92 0xdf4595499180ca 0x1b9c0778724938b 0x1d9c35b40ef8dca) (w 0x29ec3dc80ee8d6f 0x1b9614f830881df 0x2e62373c29f07ad 0x34845b049fb8226)))) (q (q (q (w 0x16f2508c26d02ce 0x4ec0c44a2589ba 0x29761db83ea94a3 0x44c537c4dd1731) (w 0xcae1958a66965b 0x1cc03687d31099 0x1b4c1954a678716 0x3be53d80ef14ee)) (q (w 0x3702195c4691c6d 0xb3c61e4a7781d6 0x51c3ef4a7b9086 0x18c62e413d827a) (w 0x365e30a867296a7 0x375e06c81f30459 0x129a6f0c7ed1065 0x378416b4ec788ca))) (q (q (w 0x11cc23488469bc3 0x3c7624684c29dd7 0x3d163e186291e89 0x3b0a7d8c2cb07e1) (w 0x15ac59f4fbf824e 0x3f4e0438fd29f9b 0x200672e800b1001 0x33727ecc03709d1)) (q (w 0x97c0ca4fdb8786 0x3e9c39a8c18832b 0x3f7e08d8c3c9fbb 0xa320ebc1d70949) (w 0x3ea7f0c7bf08b6 0xf40964fe38246 0x62a7f2ce111c32 0x1694512406b80d6))))) (q (q (q (q (w 0x1ea43c187ae9fcf 0x99413f89889fd3 0x3fb623787b09fd7 0x16f42e5850b0315) (w 0xc7c4334fef8b4a 0xaa41eb431f8876 0x49c5d742a98862 0x2e8e5d1812e8877)) (q (w 0x3e1e26f84ef1f0d 0x3fc622787c30989 0x272a472c41111c9 0x3bc6af4ff38fbe) (w 0x3fd617586c09abf 0x121c24582990661 0x3fde0778403080a 0x3fc21c0c3811085))) (q (q (w 0x10c41eb4ff9850a 0x1e1c6f54ffb8542 0x3ff63c2852c9bd7 0x3ffe3da87b30ade) (w 0x1aa2800c47911a9 0x1a9a801c3b10542 0xa9480150058dfe 0x400e05a8066854b)) (q (w 0x1e1e3c3840d0f65 0x187445584ef107d 0xe1c1c0483f8a96 0x295c314896a8703) (w 0x22ae37886a2870f 0x2cf421486e71b01 0x18a44b746e78de2 0x13cc7c3500794b6)))) (q (q (q (w 0x1f0450e4f8789b6 0xe459a50098f7e 0xb443d68b22966b 0x22d23d6c3ef07da) (w 0x1d2c34f4b2382d2 0x37160a68dc4a017 0x2e72806c6ff0585 0x27d44fb8ac50ebe)) (q (w 0xcc60778330a01f 0x23e2568c0ef15a1 0x3bc54748f981de 0x30c60778c30951f) (w 0x31e25fac0ef17e9 0x3bc42d4c7981de 0x1106077844090b7 0x3452689c0ef1a25))) (q (q (w 0x3bc5b44d1581de 0x34b60778d2c96d3 0x35c26b6c0ef1ad9 0x3bc5ed4d7181de) (w 0x356e0778d5a97b7 0x368a009c0ef0025 0x3bc69c4da381de 0x2d6e0778b5a9a73)) (q (w 0x626d9c0ef1b65 0x3bc00e401981de 0x395e0778e56803b 0x265a4ddc0ef1375) (w 0x3bc705499781de 0x34ce0778d329c17 0x26ca610c0ef1841 0x3bc59249b381de))))))) (q (q (q (q (q (q (w 0x2efe0778bbe964b 0x3d8270ec0ef1c39 0x3bc1a64f6181de 0x1abe07786ae869b) (w 0x3042549c0ef1525 0x3bc7cd4c1181de 0x31be0778c6e9f37 0x2392077c0ef1c91)) (q (w 0x39c0ab48e5876e 0x57445a4e498192 0x404e00988e2a023 0x363a80ac17507fd) (w 0x11ac4234d8f8ec6 0x1d8471d8da2a02f 0x744624da3889e 0x7445a50198026))) (q (q (w 0x7400c88c6a037 0x994486501d8026 0x14a6eecddd04de 0x2bcc61b40538762) (w 0x40860298006a03f 0x404e00e80192025 0x408e15986f50d41 0x409615986f50d45)) (q (w 0x216c592848f0985 0x2c92813cf4f1e0a 0x7444850298886 0x2c94261502b8026) (w 0x1abc1598310a05b 0x40c62278b2ea05f 0x131425f84871649 0x35c45928d98a067)))) (q (q (q (w 0x8ca6ccd0330886 0x2fe0b180bf1c86 0x390e4f481131279 0x172a810c5a52041) (w 0x6480d404b8096 0xcd4252501b8026 0x211a015c3cf0056 0x27ca81ac42b0862)) (q (w 0x172a81bc9470226 0xa5c1f1503989e6 0x46449d503b8536 0x252261ccc391262) (w 0x256a81ec9f50226 0x55481c503f9fba 0x984134890ca073 0x255413a890ea083))) (q (q (w 0x2d944ad5041a082 0x410e1d4830e96cb 0x41163b182b71705 0xcc25aac16916a9) (w 0x3fba823c391073a 0x6dc19850498292 0x82c102809d2097 0x1c2de504d97ea)) (q (w 0x1d8c15b8c66a09f 0x124c2488330a0a3 0x9fc22a9032a0a7 0x40a68148f1ca0ab) (w 0x22c2724c11b1c91 0x9847df50578c46 0x41661a387a69f7f 0xd32677ccef1279))))) (q (q (q (q (w 0x2f6c3d2505b836a 0x4ac46d505d8ec2 0x285282fc9310246 0x648154b239646) (w 0x406600c9018a057 0xfd2830c4870661 0x350c19850638776 0xd7c16b4d4397ea)) (q (w 0xee61dc8dc506bf 0x39bc09e85670a59 0x60c08886711ba2 0x40c20c1c4cb0c72) (w 0x2a5482445678f86 0x23bc476881115e6 0x38644e6503191ee 0xb7c80a5049852e))) (q (q (w 0x40a68149032a02b 0x1d842278d2f1695 0x2f6c8298b78a0cb 0x1f0c82a506788b2) (w 0x1f0c1399028a0ab 0x2040b1819ea053 0x416e0ae905aa0d3 0x1314835c39915a1)) (q (w 0x2c946b64f279e4e 0x3c9c6b6c4530886 0x122c830506d8f86 0x41be1b082d6a0c3) (w 0x23727d4c4df1f51 0x1f7a838c16f02ea 0x25b2839c1010222 0x416a83aca73175e)))) (q (q (q (w 0x414c193505b8036 0x41de2498b78864f 0x41e65ed8369060d 0x41b2244c1d90911) (w 0x40a449f507b84da 0x164c345507d92a6 0x313c198507f8f7e 0x1efc5144c4fa0a6)) (q (w 0x409419850818f96 0xa5c45589cca107 0x1f2c1d38c30a10b 0x41f649b907ca10f) (w 0x3abc378875f2015 0x24dc82a8930a113 0x12445b4505592a6 0x39b65aa8e6d1eda))) (q (q (w 0xab2845c11f1169 0x41bc3da508d867a 0x1f7c244506f97e6 0x122626f84dd1f52) (w 0x344c847c38d0881 0x424613b9033a066 0x424e0b2826d0345 0x42560ba816f1485)) (q (w 0x25427aacf550d81 0x22d284bc973021a 0x42660b4815f1d5a 0x426e4b4810d128d) (w 0x22fc54481830b8d 0x356a0c1c5a51812 0x42761dd8c891fee 0x39f274bce9710b5)))))) (q (q (q (q (q (w 0x39f62d28f350c2e 0x2c2283cc3d920f1 0x427e30d84e1012e 0x1d5a850c7c50a0d) (w 0x4b2851c4d709aa 0x4296076800d02d2 0x3e4a74bc3bb1d2d 0x1eec14650a78722)) (q (w 0xe747dc830e851b 0x275c1bb857b0662 0xf043a983ff1542 0x42ae3b484052153) (w 0x32c2856c61715a9 0x1dc49650af8566 0x5740b18a42a163 0x42d638786bca167))) (q (q (w 0x164c85bc6211285 0x42e634686891e46 0x42ee2ca859b1285 0x16942de8cc31545) (w 0x3d0612f8f409987 0x3af285ec3910621 0xf8231dc63b0496 0xefc09181b5098e)) (q (w 0x42fe16d830e898f 0x167c34750c18722 0x195c72d50c38f7e 0x2f6c5b74e5b8f12) (w 0x195c32880b91286 0x3c243df859f114e 0x195c4a150c59392 0x1efc72d8db0a18f)))) (q (q (q (w 0x29f422d8ac71fc2 0x1b245384e5b84ce 0x3e6a865cbc92193 0x1b24538870f1972) (w 0x111c1c890cb0102 0x32e64e485c317b6 0x250c865c65720fd 0x1e943d387890dee)) (q (w 0x9b43df8e671972 0xf647818a42a19b 0x3c0e0cf81210252 0x250a062c1c30189) (w 0x20452180c51ed2 0x2f6c1c88f03010e 0x29f43df826d1392 0x1e2437b8942818b))) (q (q (w 0x432c06287a50f4e 0x9b453e8ac70f7e 0xef418183de818b 0x3e6c395812f1972) (w 0x13b4538870d174e 0x224c54a85cb1d6e 0x18944a18593186e 0x16943df90cd0c3e)) (q (w 0x29f486280c48607 0x1c4439440c584da 0x2f6c3cf83911e07 0x4a405f8a42a18b) (w 0x93c3f550cf8242 0x43464a88973212e 0x2a22869c0811485 0x25ca86ac639155a))))) (q (q (q (q (w 0x2d66306861716b2 0x32e286bc14921a9 0x2f443d94cb98f7e 0x24443c184810c96) (w 0x183424d4bd182a6 0xa1484b815317a2 0x297c2b3827f15ae 0x241c607449b944e)) (q (w 0x2a2475e8c0916b2 0x2cbc31c8465046e 0x16941d387c1097a 0x29f424d8a27089e) (w 0x2d666048fee8937 0x21744308af3101e 0x303e03f8de897a3 0x34a26f4c7bf1d5d))) (q (q (w 0x1bfc1984d2988b6 0x436e1b48232a1b3 0x159a86eccb10661 0x352486e50df850a) (w 0xc441b38bdb1282 0x13c43f14941861a 0x438613d84baa1bb 0x438e04380811169)) (q (w 0x4396456815d1315 0xf72873cf0f0d41 0x30da874c12718f2 0x185c79a8af595ea) (w 0x352c3cd86a0a1d7 0x2e044a0479b87ba 0x2fb42744941856e 0x43be165830ca1db)))) (q (q (q (w 0x1dfa7e8cfd11151 0x116c69750f18f72 0x3f4086896b0b7e 0xfc7874d2f8eba) (w 0xf8c787c6a50d42 0xcc2879c7450e92 0xf841ee83bd055e 0x303a87bcc7921eb)) (q (w 0xf1c442439b8736 0xb221e3c75d0f7a 0x22161a08f55001a 0xc3a607c29f21dd) (w 0x1cf439c830d110a 0x1884313801c910b 0x28b6516830ea1df 0x27a40a490d513d5))) (q (q (w 0x43ee1b087b0a1f3 0x365272dc6291cb5 0x191c7d450fd8292 0x440615c84e8a1ff) (w 0x1d2c61f86a10aa2 0x28fa881c75b0f42 0x3bec16584ed19f6 0x224c4318a9507e2)) (q (w 0x40ca51fc149113a 0x164c862510584fe 0x441e82489a4a18b 0x442615b90f31835) (w 0xc0e866860d0605 0x2bcc60084591971 0x264c3258a891142 0x135a181c5a50606))))))))) (q (q (q (q (q (q (q (q (w 0x250474280870102 0x3c3a65cc2b7026a 0x43362788a710d2a 0x1caa85bc627216d) (w 0x17fc317510b8722 0x443e26e8c00a21b 0xadc7828d491e1d 0x113c8878a692223)) (q (w 0x437612790dca21f 0x255a884c75d2211 0x113c59781998332 0x444e8788c930eee) (w 0x42d288ac5f121e1 0x404a88bc33118de 0x2b4288cc61f0c4a 0x446e3d184bf0dfe))) (q (q (w 0xf0c7b68f931485 0x59419383f5073a 0xfd2193c2e11392 0x2dd27b6c2e12152) (w 0x1b40c550a98556 0x40460b19010a23b 0x42aa88fc703025d 0x2f447d750ab85c2)) (q (w 0x1fa401551218292 0x226c7f7512390ee 0x214442b8a95101e 0x44961708f549fdf) (w 0x4322608d0531821 0x3424269512785c2 0x44ae08c8e7ca253 0xec460c8b731f4d)))) (q (q (q (w 0x44be1308fd2a25b 0x2422178c36705e1 0xb2c1f75131a246 0x2ace2368ab2a267) (w 0x3fbc1f78c0f18e1 0x303e1d8811317a2 0x290a6dbc4291b6d 0x94461251358786)) (q (w 0x250a612cc190c2e 0xd3434581b90b26 0x44de13c8f231392 0x3ee289cc4930811) (w 0x16445764fb98b26 0x25cc4968c1915db 0x44ee11b82770502 0x1a3a78ec26b1e39))) (q (q (w 0x250c85b913d8b32 0x42de85c86510cae 0x1fac44e82111619 0x44c2d285bb15aa) (w 0x1da48924b0d8286 0x449663684a6a173 0x1c0289fcc2f1139 0x2dac7d347018c1a)) (q (w 0x42e46a38884a283 0x307c39e876905c2 0xfbc69a8efa910b 0x3d7c4425143952a) (w 0x423e8478c30910b 0x451613b84410989 0x451e14b82990611 0x3d528a4cf930591))))) (q (q (q (q (w 0x7044a44f558eca 0x7a44a4514b94ae 0x44d41fa514d94ae 0x13b488f51359fa6) (w 0x9d42c8892ca23f 0x57c1258f8311f6 0x1f047b68a27026e 0x25ca7c1c9c90b86)) (q (w 0x2a245e188a11d9e 0x3b3e2d281372166 0x18544838d0d1fd1 0x29fc57e8c090c1a) (w 0x1bc47c18a7109e2 0x10a4218842b15be 0x2904125804d08ea 0x25cc2e185ef0ebe))) (q (q (w 0x297c2d286391b96 0x42ce8a0885c9f07 0x3f4c08f8e6d1485 0x39b60b282611d86) (w 0x1ed42b683651c41 0x302441489070432 0x18ec54485471152 0x2b7c31c85a511f6)) (q (w 0x3e1a1b2c4750496 0x20fc2e545478c1e 0x30247d385bd0b76 0x21744308b6b15e6) (w 0x15b61d885a507da 0x3ffa31dc4e32151 0x24242dc88ff0c2a 0x21844318af31812)))) (q (q (q (w 0x2a2241fc5a510ba 0x1acc83749ef93de 0x2a5455e88ff0f6a 0x218c3e98c151066) (w 0x2dd444e88930556 0x55423785a50b7a 0x62a155d0d5029a 0x51c40488a10096)) (q (w 0x44c12e8aa68097 0x2dd63e08a268d67 0x143c33846b38d66 0x2a5445d818f11fe) (w 0x22744498af31022 0x1d4c16c84088a1f 0x1a7c8298e1d0e8a 0x16ec26c860d204a))) (q (q (w 0x1694378850f0b7a 0x44c12e875f1392 0x29a42d28c2512e6 0x264c0a48a13026e) (w 0x264a359c6b30286 0x18944a14c258c96 0x41b46124e218c3e 0x25444e48a27050a)) (q (w 0xb5427a8c54984b 0x3e4c38d812e89eb 0x44d45df89650a06 0x1d4c6bb45039392) (w 0x29c4232876d07ea 0x449c27684f107fe 0x224c54a8abd0b8e 0x31562d284dd0b7a)))))) (q (q (q (q (q (w 0xd96026843106c9 0x25cc52082611326 0x3d244b94d77a256 0x2a244508af31832) (w 0x208c10b4fff8b4a 0x2bc23881b110de 0x1f6c61e88471026 0x544218842b15be)) (q (w 0x24b44c9804d08ea 0x290411b827504c2 0x46c083912b12e6 0x11c62339016815f) (w 0x114c2218ad12059 0x15b2411c26b1e4e 0x394a2b6c64308de 0x394e8658de90b32))) (q (q (w 0x1c8c82985830465 0x2e9e3788593174e 0x1d7c6f4874b1d09 0x405c15980eea02f) (w 0x3aae3af86f11d56 0x37a4396878b208d 0x394e4e486f11ca6 0x25cc08c87e71f4d)) (q (w 0x3b0a3f3c60d0c52 0x44c458a40af815e 0x3abc59e87830852 0x3512816c46f0762) (w 0x41b62248bf5208e 0x41b42da90471239 0x17cc85b491d8de2 0x192c7cf506d84ce)))) (q (q (q (w 0x128a837c9931f3f 0x3d6477588490706 0x203c5b588750552 0x93c21981131012) (w 0x63c037813c8553 0x14b443282a90312 0x10cc08985a5213e 0xaa63218647049e)) (q (w 0x2ec4108ef11e6d 0x16ec4a18137113a 0x183430f862521a2 0xaa449682711b62) (w 0x29042d285c30c62 0x93c21981130302 0x42d419842a992e6 0x414c20487530782))) (q (q (w 0x44ac4b944a38eda 0x164c2cc8a928c8f 0x405c50290890f12 0x143c6594a939bd2) (w 0x97408985a52112 0x183473f4ef194d2 0x44c2d286391de2 0x1fa45484ef184ba)) (q (w 0x2a244f784a11152 0x5241d881131f0a 0x21242188a909e6f 0x272c233846b16d6) (w 0x18dc54e87eb1012 0x204403b818688cf 0x50c0898a891152 0x18de21b8a90830f))))) (q (q (q (q (w 0x18c40c085c31b61 0x30a284fca5f04e6 0x3ebc54883a508ca 0x93443187e9125a) (w 0x1fac2dd8973113a 0x9cc84f860d0c52 0x52452f81130b4a 0x170c13f8db09853)) (q (w 0x18343188a5f0302 0x2dac31b8846a13f 0x2024322847708fa 0x8e4630861b153a) (w 0x264c586909f12e6 0x11de0a48a411852 0x2bb223ec5910cd5 0x24b44b98c190c2e))) (q (q (w 0x8dc2d2826f04ca 0x18de31c89c91b32 0x1be4322d0610979 0x2c363d38aed874e) (w 0x272422a8ad50c1a 0x42b44b94ad58c72 0x18dc4c9814315aa 0x296231bc1130c72)) (q (w 0x2b5660f877f0bda 0x247648e8f892059 0xaaa614c7df03b1 0x29fa155c63909ba) (w 0x3d244b54add95ba 0x18ac82b4c61943e 0x40b614b8e849e93 0x12fa82bc4551725)))) (q (q (q (w 0x9cc6b684c520d6 0xa9615182a49adb 0x25243bc874320ad 0x55427a50578eb2) (w 0x2d6e1b48b5a89eb 0x16f2146c4550519 0x226c5e385bb0a8e 0x16944288857152a)) (q (w 0x218c47282a48a8f 0xa8c614889d1126 0x22743f483d107a6 0x1da450642a38762) (w 0x19a2472c779183e 0x255c60d4af595ea 0x2b42614c93b089e 0x23ae7f884bf11d6))) (q (q (w 0x4482628c25b18a1 0xbdc0c54ff18226 0x30b44548c711022 0x5241d88a891fde) (w 0x2a22835c1130b4a 0x1eb4403509f9fa2 0xa8417b88490316 0x11e423f83ef18e2)) (q (w 0xec47f88bd11fde 0x41ac08985a50292 0xbde7e88eb68543 0x34e426184431b65) (w 0x3ea23d6c48d04de 0x12044f74fa98992 0x1d641464fd18c96 0x3fc63f483d6851b))))))) (q (q (q (q (q (q (w 0x3bea835cd3b0661 0x204454a818b0a22 0x13742de889d1126 0x25b411f889ea153) (w 0x26346c18bb30902 0x1b5c4ef8823074e 0x28344a589bd0c72 0x42b63de87690eca)) (q (w 0x1e8c25e86f915a1 0x324c36490aca16f 0x29640f4894aa15b 0x324c3b290ad0d92) (w 0x301e3ac8c06a15b 0x44863b2874514c6 0x242a893cc0713b9 0x8dc12a84c3074a))) (q (q (w 0x306407e8c28a263 0x19b445d8af31cfe 0x3ccc4998ad12262 0x42bc82b89310c2e) (w 0x24dc49e89490c72 0x1ef43b487450b4a 0x444c3e889f49853 0x30a46038c6109e2)) (q (w 0x1d1489086d1224e 0x30a685687bd1926 0x42b46148c072299 0x4452614cc930e8a) (w 0x31860c085c30cc2 0xa344b6810d2151 0x28340a48c6114b2 0x1da43b287430b4a)))) (q (q (q (w 0x4452146cc291926 0x113c1e38b2f0cfe 0xa36364828c878f 0x1f8a630c6d12241) (w 0x119435884bf046e 0xf447d783ef0852 0x5241d88bd11fde 0x301c5054bd18226)) (q (w 0x44843b4874517a2 0x324c614828d0f7a 0x273c2278b9297a3 0x3cce3de874313ba) (w 0x1ef43bf83c713e9 0x1d142e18f33180e 0xa346308bd10302 0x2882146cc931852))) (q (q (w 0x324c14687650d92 0xf1c6038a1e878f 0xa366498745051a 0x366a1e3c1531fa1) (w 0x1046fc84e908a6 0x1d7c378869f0d42 0xb3c6164bd18d2a 0x372c4b94c2982aa)) (q (w 0x318630b8972985b 0xf1a6fcd13b04ee 0x49c1f343c78762 0xf245e84f3384ee) (w 0x1a7c80686a49fa3 0x40366cc8a129fdf 0x3fba82bc3c71325 0x3f447224fef8ebe))))) (q (q (q (q (w 0x54c8064fd193ca 0x3f444118fff1326 0x27242d286391bf2 0x27945e88e449fa3) (w 0x26bc1ea88a89fff 0x10a46b88a890232 0x2ecc262815312e6 0x208c61283a71326)) (q (w 0x34cc50983b11ffe 0x254414283c91392 0x25447e88a5f051a 0xa3453887c1051a) (w 0x26be03086c087ab 0xb04612cd9b09d1 0x1bc4350869f1fa3 0x3ffe36b8a690d2a))) (q (q (w 0xa0445d847d1259 0x8fc8878b2f15e6 0x297c4c98c530c2e 0x3ffc4f290df1046) (w 0x16942e18f3312e6 0x27f43e0844f1392 0x254453883d51686 0x35c426043d5851a)) (q (w 0x403636a8a5688fb 0x1d7c74250ad93b6 0x266436a89b9221f 0x25fa889c297053a) (w 0x3db2890c95f1b96 0x451c170830f0326 0x2e04592830ea24f 0x2b7c7c38c009703)))) (q (q (q (w 0x39fc45d80e715e6 0x18e475e866d196a 0x113c7e851318b4a 0x1bc45e886a10d3e) (w 0x2b044ee875f0d2a 0xae4612869e9fa3 0x1d7c34a8e850de2 0xf1c8908a56984b)) (q (w 0x318c14291270c96 0x25244118bb3098a 0x170c1d39147184a 0x185c89851218b4a) (w 0x295c4b5823708ca 0x437c7998b2f097a 0x30948a389f51292 0x3cce89080c9074e))) (q (q (w 0xa042a985750b41 0x13143968725050a 0x298c1d386f1167a 0x1b4c7e88f331296) (w 0x233462e45a18db2 0x3e6c37885711292 0x35c4387872b0e4a 0x114c63783a7228e)) (q (w 0x2832466c5c30886 0x130c1e3819307fe 0x1c941b983771702 0x208c6b886f1131a) (w 0x26f453189f7074e 0x110c22788cd1296 0x1b643698fd10b42 0x22ec33443d587aa)))))) (q (q (q (q (q (w 0x1f4430b8af30a1a 0x168631c85a51832 0x30921eac7c107a9 0x278453287c1119a) (w 0x29d453686d90da6 0x1cb21eac28d07aa 0x1bc459e8f910aa6 0x25c67a47d18ebe)) (q (w 0x1d2c602409783ca 0x1bc459e8b930c1a 0x18e46fc48cd8ebe 0x30162d2828514be) (w 0x30143688b2f13c9 0x33d6146895107aa 0x27943648cb914d1 0x33d45a189fd0da2))) (q (q (w 0x33d6146895107aa 0x130c5348377172d 0x1b444f28b250d92 0x113c6b889fd180a) (w 0x25441ea8cf50886 0x1b343e0828d1392 0x1e2c65043d587aa 0x29d431c84768887)) (q (w 0x427c0348c0e88ef 0x11de089814908ee 0x316224dc1490935 0xeec17086c320c2) (w 0x30163af8a68972f 0x37da607c6c320c1 0x50c4c74ca18306 0xabc75e913115a2)))) (q (q (q (w 0x169483283dd0c1a 0x360c544414388ca 0x24146248bcf216a 0x1e2c56887b3093a) (w 0x399c3a1874b0f06 0x3f473f860d1696 0x2cbc11b85a50286 0xe9c25e8c0f08ca)) (q (w 0x33d61d391468287 0x360e638908d1521 0x262a6fbd0310ee5 0x41926fcca572052) (w 0x3f40868f05070e 0x23bc38090889e67 0x16945c2877309b2 0x423664083d68e03))) (q (q (w 0x29c2373c60d0dcd 0xbcc5e890df8da2 0x448614686d714d2 0x11da5dbc657176d) (w 0x61a23bc3d5051a 0x8dc56b892d0c96 0x18dc52f8d991366 0x44844f284771426)) (q (w 0xf5414689c913fa 0x11de0898df6830f 0x1c9431bc70f1ae1 0xe9c890cc251bef) (w 0x26746c889f7158a 0x28343789120a24f 0x298a890c3a71416 0x2a9c09b8f6d0e02))))) (q (q (q (q (w 0x170c8908d99046e 0x26e487690848e03 0x42160088297053a 0x3f4484286cd0e01) (w 0x1f42380c6d30db2 0x1bc43968b3d0d02 0x26341398a588fa3 0x1c943e88d710e1e)) (q (w 0x37e46cc86f11fd6 0x192c31c83a72242 0x44c23b90850e02 0x1b4c3668fd1224e) (w 0x1f041ea81870db2 0x1b447ff8a70830f 0x16d470544778ec2 0x61c22784768e03))) (q (q (w 0x126c1ea4477851a 0xa3423b89e5030e 0x126c5cb8a128937 0x444453486c914e2) (w 0x113c3b0847713ca 0x1f0414689c9030e 0x113c31c814288ef 0x330c28487e28287)) (q (w 0x8dc50581431e66 0x28cc5318b2f172e 0x1d847e890852222 0x1b3436986d9089e) (w 0xf540c384770f82 0x1e2438688b08287 0xd046cd8b930e4a 0x1a847db869f068e)))) (q (q (q (w 0x28843af86f10d2a 0xbcc36a86cf143e 0x15645df8a04830f 0x1a7c15c84e90aa2) (w 0x1bc43af86951d0a 0x1b4c3668a1f1442 0x289c0c389d3134a 0x1cb20c3c28d0286)) (q (w 0x1b4c51343d58dee 0x288223bc143051a 0x1a8434a849b8d9a 0x1bc436c89d3056e) (w 0x50c5138477143e 0x61e0c38761051a 0x289a3e8c60d1e01 0x2e5e0a1828d0db2))) (q (q (w 0x3be3a590af01dd 0x387438783910e4d 0xae427485590aa2 0x1a548578e850d3e) (w 0x1b342d08a2112c2 0x40243788b9713a6 0x61c1468a27134a 0x11dc50f875f13d6)) (q (w 0x3bcc51041878286 0x289c36986cd143e 0x274c0c38761051a 0xcc20a1c143172e) (w 0x5d462e41878df2 0xb9c865812f0946 0x182a146cbf504ce 0x11de39f873b037e)))))))) (q (q (q (q (q (q (q (w 0x25222d0c3670e49 0xd9c39546cb8d96 0xcc4829840906e6 0x37e63888722972f) (w 0x2e421b9c3730b41 0xd1c35045a196f6 0x1d145c98fb716f7 0x1ee4378875f0e86)) (q (w 0x3bce12789689d0b 0x1de2780ce850165 0xd043504e859d0a 0x188c3d44f339f6e) (w 0xb2c88f4feb8f12 0x3cf62788f3c9fff 0x282c79e8c1f14c5 0x1ee43ac81430dae))) (q (q (w 0x1c0c165812ea013 0x2e443da84ed177a 0x218c54a8abd178e 0x11bc31c889d1126) (w 0x42164d390089723 0x1e2c876ce3f0661 0x93c89f511f8e96 0x50c3068387156e)) (q (w 0x2e5c09b82f6a243 0x1d3c4dc911f14c6 0x1bdc71685930f16 0x1e943d387890df2) (w 0x3e7c03d898b2242 0x295c7568949207a 0x1ee43ac85a50dae 0x2fd25cbc7690286)))) (q (q (q (w 0x93c480896b06aa 0x1fa4025818f1ff6 0x10a444e8af31022 0x12e51989b914ca) (w 0x2fd422e870f0519 0x171c0a390fe851b 0x172e7c385a50b96 0x2dac54a83d1076a)) (q (w 0x184c0c78809100e 0x16643044613849e 0x17dc71686f71ed2 0xbdc09e88af0c3a) (w 0x28cc2e1828d14c6 0x99c86589b917ea 0x137c3098a5712d6 0x12c2dd85bd0a96))) (q (q (w 0x3e7c03d898b2242 0x295c7568949207a 0x10a436b8a651466 0x50c3dc85a5172e) (w 0x2df43688a628097 0x295c15089490bda 0x12c36b8a651416 0x313484287b90eb2)) (q (w 0x1a846cd8f5a8097 0x1d645c9874b187e 0x2962146c6f10f72 0x414c11942a18da2) (w 0x1d64742804a8a97 0x1e24815404b8f72 0x2dfc30685650f4a 0x43545c88155186e))))) (q (q (q (q (w 0x27843dc875916e2 0x44b44ad84dd13aa 0x269c4e881430b4a 0x20dc41f8bbc8bef) (w 0x11bc86a8155000e 0xd5408d810719b6 0x17dc2148bf51e9a 0x26644f085c30d56)) (q (w 0x256c1d884dd13aa 0x27440a185a5225a 0x17de36489df134e 0x33dc304c6c913bd) (w 0x273c3ac85f713b6 0x17dc78089dc8bef 0x13bc385404b8096 0x13cc2778ff28bef))) (q (q (w 0x16e45e3811b020e 0x24145798bcf0b7a 0x1c9c3818fe91206 0x10427485510c56) (w 0x1a84799845d09b2 0x169434a8fb70d3e 0x437c31c86f10ebe 0x29d452f912b12e6)) (q (w 0x1b5c53481431482 0x184e02589fd13ca 0x22743f48aaf07ad 0x25cc08c84330b76) (w 0x2cf43a5860d0c52 0x1d7c0a185a51726 0x1efc36b8a690de2 0x3abc3a58fb6907f)))) (q (q (q (w 0x1d7c314845d115f 0x1efc36b8a690de2 0x27f44f28613107e 0x3b7486f49018096) (w 0x16943cb8b49053e 0x1b5c53486f10ebe 0x117a3cbc83f0f7e 0x3abc3a5878b16f6)) (q (w 0x1d7c0a1849f0f2e 0x1efc36b8a690de2 0x27f44b98119107e 0x12c4f286131202) (w 0x184e1a882008097 0x40d23cbc165034d 0x1e2c86c483f8fb6 0x1bf431587a09203))) (q (q (w 0x2d2615283ce955f 0x2dee12e807b1ce9 0x1e9a5bfcc0b14fd 0x24065fa87a51202) (w 0x44e222fc41708bd 0x13a47f74b9785ce 0x1bfc82c8cb0979f 0x31361d88fa69817)) (q (w 0x43f2658c6291201 0x4946544cdb88de 0x16862d08b049953 0x7425cbc76d172d) (w 0x181c2d946058c0a 0x300c21380f981f2 0x1d9c7bf46078782 0x26fe1dd89be9d0b)))))) (q (q (q (q (q (w 0x3f82780c7bf1ed1 0xa748164f698ec2 0x38fe3b68e3e9fc3 0x2f5a557c75f155d) (w 0x1dac73b44cd899a 0x8d63b7823497af 0x4720abc0c902ad 0x44c724411d8192)) (q (w 0x39de81d90f69c93 0x24027f7ce3b21e9 0x1d7c65849018ebe 0x2a3e81d8a8e9963) (w 0x284247dc24b11f5 0x132c7c34a118caa 0x2fe00a80be8997 0x43ca793c26b1e4d))) (q (q (w 0x1f045764f878e72 0x3fce3b1911095db 0xd326add03b1ab5 0xc1dc434d84c2) (w 0xee63df90c48007 0x446a816c539219d 0x1b7462d50598ebe 0x1226264848898b7)) (q (w 0x13263b0845b168d 0xe6a7f0c75f1fc1 0x1d7c65c439b84c6 0x28462f48a109973) (w 0x416a05fc539017d 0x1f0c6b6505b823e 0x40b6093902c9adb 0x255a732c07b1cc9)))) (q (q (q (w 0x301a4abc45b024e 0x25b2603c0b30e8a 0x2832842ca591cfa 0x326c64590c58da2) (w 0x433e5798a249937 0x132c5328cfb14d9 0x3bec16585bd09da 0x2a5451283f11b8a)) (q (w 0x201c3218af3152e 0x39946f7909f1012 0x1ec64d846f0292 0x25aa265c1430b4a) (w 0x338e2d28a5719c6 0x251c79e8b7d1295 0x324a6f7c5c30be2 0x1b246714e6592ae))) (q (q (w 0x322c732908509e2 0x1d643dc8def180e 0xd2c3d1509f8286 0x326c265909ea1b3) (w 0x427e36489489937 0x322c3dd8f5d1296 0x252a265c4cb1936 0x301c2654c9b8da2)) (q (w 0x301c51289dc8997 0x18e453f88a115e6 0x1eec3bc50f38b4a 0x322c4ef90f313b6) (w 0x132c3ac89d10ed2 0x322c87989dea1eb 0x1bc44ee50f38996 0x116c3148a250f4e))))) (q (q (q (q (w 0x93c450895b15e6 0x43d42d287e31df6 0x322c4ef84f10286 0x132c87989db0f76) (w 0x1f8c7ae89388fc7 0x132c87989db0f76 0x1e2c0c344cb8096 0x2fd40c3c7a50f4e)) (q (w 0x1b8c37087368fc7 0x3cdc7d7856d10c6 0x423785a50762 0x15b60a490d507d2) (w 0x417987b91239 0x1cde4a4893707d2 0x24760a485a52151 0x3cde12c8077031d))) (q (q (w 0x2394854c7bb0be1 0x1d642e186c91ede 0xe443964f6f8302 0x282a87ad10321e7) (w 0x17c43dd8507180e 0x1d642e18f6f21e2 0x145c2de4f6f8302 0x5242d282f721ef)) (q (w 0xbdc64189f685ef 0x27d44f98a3f0f76 0x15b448e846f21f2 0x127c2d28f6f07d2) (w 0x1ee447242f78286 0x282a51fc7590d92 0x28fc7b7cc07134e 0x24ec1558946a1fb)))) (q (q (q (w 0x322c4fb50ff8192 0xaac3dc8ad4a207 0x3243ac86c92206 0xbcc17b90fd21fe) (w 0x301c53150ff8286 0x2d3489151119916 0x22a427a8be5029a 0x18e447f83b113de)) (q (w 0x324c8a589f50e86 0x1d642d287b9180e 0x50c23780c905e6 0x43fc87e911109e2) (w 0x32cc5c149ef85ee 0x132a5a6c5a51722 0x18a43f149ef93de 0x3e9c41b893106aa))) (q (q (w 0x40e41d8863b029a 0x24ec49b8879182a 0x2b5443187e9152a 0x2894364889d1126) (w 0x50c17987590b4a 0x198487e82f70192 0x183455b463b8f76 0x215c26c889b2112)) (q (w 0xa3421483d11e9a 0x169449d89490762 0x27bc3dd8f5d0c76 0xbde26582f721fa) (w 0x1e6c3be819b2151 0x250415b91091f0e 0x322c842463b8eb2 0x234c34e829f1a52))))))) (q (q (q (q (q (q (w 0x210446b870b0626 0x143439786690c2a 0x1b7458a87b509de 0x137431c8bc71716) (w 0x22ec44c88cb157a 0x50c23786c915e6 0x28944498a950522 0x322c52c42918b4a)) (q (w 0x28fc36491150522 0x322c53142918b86 0x13c47328ce28d3b 0x18ec14891150d3a) (w 0x252a148c1430b86 0x1a7651f86c9123a 0x252453190dd12d5 0x1d0c2df869d1416))) (q (q (w 0x306c6c68f5d183e 0xbdc31d82910f76 0x1d642e181430996 0xbde32890c68523) (w 0x143c51286b31de1 0x169452f825d0c72 0x25440a1804b13fa 0x4dc25144cb8522)) (q (w 0x167c5a2824f154e 0x41b449689730552 0x204417087bf1e6e 0x2894364889d14e2) (w 0x50c4e485a50b86 0xaa61488a7512a2 0x20441388f371259 0x250c09b889d174e)))) (q (q (q (w 0x18948688ab705ee 0x41b4549860d0c3e 0x132c1548a690f7e 0x127c4e485a50b86) (w 0x25440a1804b13fa 0x15b40a142a98522 0x50c154906e8997 0x27f44a884cb1426)) (q (w 0x39b432342a98522 0x50c4fe85c314be 0x132e154804b0522 0xc9e364832714e1) (w 0x189417b8ba71285 0x3bc6f487bf0c3e 0x132c136832714d2 0x12c15489c902ca))) (q (q (w 0x290415540ef8522 0x284c52f804b05e6 0xa444fe814301de 0xc9e3a587a88557) (w 0x2f94378910f0c1a 0xa7c5a68a7109e2 0x151c1e883d30852 0x29d452090d5029a)) (q (w 0x29a43af81430762 0x27f452f82ab0522 0xaae14880ef1426 0x6e409280a7040d) (w 0x250c37c91371e12 0x2dc43d3813705ee 0x1efc865897310f2 0x2274214843310c6))))) (q (q (q (q (w 0x9b426e8a251e9a 0x50c15587e70552 0x27f40778a130762 0x394a265c5a50522) (w 0x1f9c2658a690f7e 0x3bc50983b10286 0xaa413685a513fa 0x3be148804b0556)) (q (w 0x315444981371da9 0x284c155c5a5144a 0x3bc4c9864b0096 0x3e0c59e44cb8522) (w 0x1346ea84290c1a 0x11d43258a5f0496 0x29a402582a91426 0x3bc4c983c70996))) (q (q (w 0xaa614889fd0286 0x37f47b6857b16a5 0x1364844450f9ee6 0x2bcc2dd85bd0c1a) (w 0x143c5388a7f1142 0x27242d285c30f7e 0x29a40258a130c96 0x3bc4c983c70996)) (q (w 0x3be154829113fa 0x447c82986070661 0x1db45cb8f2d17b6 0xaa61dd87610d2a) (w 0x183426c900b0f51 0x151e1548a708997 0x2a545128a7f14d2 0x63c404880715e6)))) (q (q (q (w 0x27242d285c300f6 0x97431c8a1301de 0xa440a18f9f1326 0x254412e8aa7026e) (w 0x50c1488a5f0c72 0x10ec73e89728adb 0x181e0a1829101de 0x433422d8c611969)) (q (w 0x29a415b8b4120a2 0x18e43b085a50556 0xa44303895104ba 0x15b44f280ef0286) (w 0xa445098a5f0c0e 0x264c72d89728adb 0x181e4a88243049e 0xb641c88f932129))) (q (q (w 0x36844e48bdb20ce 0x192c8318993212a 0x1d8436482ab14e2 0xaae07783bb0522) (w 0xaac323c6d713c9 0x151a155c2911426 0x170c2e48a7f026e 0xaa22a3c9c90b4a)) (q (w 0x29c476e82c1212a 0x27947cf89930da2 0x1d840a189c90b86 0x29a43788a1301de) (w 0xaa614889510556 0x414480b83b91c41 0x357a34ec9c9056e 0x1d845c983df057a)))))) (q (q (w 0x2da46b246b38776 0x1a9c2c987110e52 0x189430f84e91286 0x228c6af87451d5e) (w 0x1acc5ed844708b2 0x1a7415489bf12ca 0x1efc1558a690de2 0x284c07787611392)) (w 0x154c56d0522 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,93702598165064096694992915),(2,11806208975238779346969),(3,1842008535035191302),(4,1040457422433755271),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(21,3568538476257635046128936893837132156448686086),(24,792726454290980997),(37,1139509673046507607),(38,436884902009806879),(41,13909236889828251312135),(42,128450951049373550557331463),(53,10330361342607443001351),(72,92369178460297),(73,98966516727957),(75,3166850113202627106908418604445470220431294481),(81,544953148775776276),(87,1520403212788034564587890623420537463366832267495957782549),(89,139104933036261),(94,9076798003793396162710),(95,67103020661321796974485639),(98,5030594721220891247617668860264568),(100,548888),(105,1121523314164293729),(110,62870636581021727692275848),(117,1531274452518756371),(119,1139509669825011732),(124,14363025563),(127,14942159953224739758086),(142,15717068780757343856017412),(151,130857387475110),(154,1031423831812808851),(158,15089828501747556081668),(161,16979255360),(171,16321605477540953080250372),(191,963870386419851397),(193,129661205300313452152299541),(195,77380587606836832189661346),(202,11806353092076256960529),(204,9113668956897898930329),(208,1121499673456427156),(222,66196437058138960729112723),(224,16711950489),(231,13909236883231651323929),(234,262463237744553761983627837444),(235,96716463925149483609071637),(236,224307217989731),(238,126459139006505),(244,136904298733721),(250,1121520014555783321),(260,310374907631947240924395466014091417723028),(263,1441187618107940889),(266,19647332235247982129446937),(272,15385134050509878386741),(274,1130525566757953671),(282,8191327264456335212694),(321,9445746397715736240273),(326,139104932896956),(327,216060880781411),(328,1139547602976170004),(329,22817562677),(330,139101979811997),(336,126458870366249),(337,3802421353022731113800506731092599344665346054),(338,51509734935509093791522631834990166022),(340,1139476682261315604),(342,10773348923201055662084),(349,99517413433477),(353,810742502202318980),(354,1026919682631073957),(355,1026915284316102788),(356,1026919682631049348),(363,10847144907794660253702),(374,819750800968704134),(375,1035923583082487942),(376,1035927981732978822),(378,1139536614907412668),(379,9150598493085333971064),(385,23386847579162714818519103480221470959647280627734),(397,1585320401323090000),(399,32038895677780574146494492),(403,9335151509363719110844),(405,210014103412795),(407,15089914069593136472110),(408,102266259734690),(413,11806353092076122857501),(422,4503239674595318867594980774559892),(431,10847144917140509089798),(434,262472607989657015174654320662),(437,557135889458790364289495687303),(441,140753327480999),(444,131401304367238),(448,14610298719827592028177),(451,9335079443514820132892),(461,6383334645262242160775),(470,1107989974220185766),(476,626465670110148971608518500514),(483,47832447229983),(486,1866130252360779871084523250941964),(490,1153060606788083888),(493,1071983720276615343),(494,103366241058964),(499,77380587377131808972079252),(505,1441187618913255455),(506,1040432131183288470),(510,1121527164602957921),(511,104465886920854),(515,2892057),(521,1270082716897075218),(522,124826092160020613624643610),(530,9076770979996205965462),(541,1139511323186667673),(544,869298643609600157),(545,9334908288592877379738),(555,1031424932129906845),(559,7084410015749225414812),(560,9298023808193998979227),(561,76170776109298042581254292),(563,210278847096134445764816597821364048976369100429377556),(568,14905446628856175190060),(571,9039904516195933970589),(574,633901771793504319193440600224),(580,8458027278841709084924122163724294),(587,105565935550622),(589,126456723087424),(593,69822218365786218780942486),(611,6936791010669057196179),(612,139100368904339),(613,76473561164708684319400005),(614,3911083585281550499844),(615,8120721461),(616,887298196832829572),(617,896305396087570564),(618,950348591616016516),(619,124804368744580),(627,15302492357),(628,13691822212),(629,15302434948),(634,3800421137435417001991),(635,12027736550504854511622),(640,126458200178887),(641,191585055368483264778712656605346142177738110465523832),(642,126457663250566),(643,140754200461495),(647,8523427204028507168930),(654,544953148775776264),(657,77380587521266241387331744),(660,76472860125378542650794137),(662,15053020595190753755202),(664,923326993851793540),(666,2150175606465101724100679696818222),(667,932334193106534532),(669,1108020211259728038),(670,986377388634980484),(671,74357424408491479600349390),(672,119860593524899),(675,56829628883522354680300134281255829591),(677,549700692145365843807275499662),(679,126034501605920164077404172),(691,9335065917328211648672),(692,2150170653798360943369593620054020),(720,794785917376331066018887893012),(729,119861130453138),(730,1153060608197230779),(731,2029313002488157380616),(735,9335178538108174377117),(741,846783026726225680077011755026),(743,1445708811263516697),(746,9076622340864583655447),(748,53199193175658590463164552),(750,999917878962077846),(753,227056533880894),(763,13503516617594961977390),(764,12986944727088527310875),(766,968378385771675798),(770,1004404982089474194),(771,5132063715993331540896546797658145),(772,126455112310824),(776,1585320401255530525),(777,71635791567149200395419796),(790,4259781443474712086255924619149459),(794,1585320401255530527),(795,9335128988614521233570),(797,9335174023512692531369),(799,12986944721041146249247),(802,77378373745326066140283042),(803,136350717116517),(804,9002835366219214913669),(814,9076897086833086128283),(823,2629943),(828,74357239909522245437104278),(830,76473782561664169179316385),(835,8302025743848535490655),(841,9224493560170953719986),(843,15436906723),(849,129757741613220),(852,3456759802112509794809503356636015011421011972),(855,58337607564905675761115289),(858,1153051260939149481),(859,136905573982361),(863,7564052382712339865754),(865,9334921796642577686697),(869,1026904284836732952),(878,25636462686),(882,96768366002213),(883,762648444787333518975123759124),(884,11806353092076257017881),(885,6235715655576511996049),(887,10293760624173689438274),(893,29319919527907518419558425),(896,77380587539267994372153506),(901,1648378493358686254),(906,131407076245678),(911,609136323133382032338839715974),(923,23112771313129088677822444064564207702198282502150),(954,113260906021007),(955,1139547607808778304),(957,9482725463602797232292),(959,17181909208),(960,274854729019115366590001463342),(963,210013029638203),(967,138555311210682),(971,7969817686545936883848),(979,1153060608667254972),(981,1387141674136125465),(982,77380587377132908483698833),(996,968378385771577497),(999,1751936540138848260),(1000,121504155713604),(1001,1769950938648330244),(1002,136905708208309),(1003,16913301545),(1004,1751958533056086060),(1005,1823994134176776196),(1006,3318039),(1007,1842008532686258180),(1008,1531277205123080212),(1009,77380587606836831250038941),(1010,6937193211099269804917620864696407),(1012,3547445),(1013,3394570222325865824276),(1014,1769972931565568044),(1017,3318029),(1018,1153060607593439420),(1019,3547409),(1020,7969961813278951940243),(1021,1441187618913247257),(1023,1441187618913443888),(1024,421964425521710937570674693505602948218884),(1025,1153060608666992819),(1026,3350807),(1029,3449113),(1031,3514649),(1032,3547417),(1035,3350811),(1037,29319402748837683754336268),(1039,3514653),(1040,3547421),(1041,77380587377125211902304409),(1042,1153060609539711191),(1043,544971292596756509),(1044,3547423),(1046,1396146124611641369),(1047,188022327492687),(1048,3186983),(1050,3252519),(1051,252559716987521837668862312452),(1052,3350823),(1055,2150098845719558045365482201071620),(1056,14499618272979467206722),(1057,1783483730447679532),(1058,14794766178158820032578),(1059,1819512527466643500),(1060,1842030525603495980),(1065,1878038431565905940),(1066,3449141),(1068,51177427936563469212387987540404125700),(1069,869298644079460514),(1071,3449143),(1073,3547447),(1074,14942340130748496445506),(1077,3350847),(1078,139104932896988),(1083,3547457),(1084,1396151622304178198),(1086,1396198901304148006),(1087,77379960255354305398439967),(1088,3481929),(1089,3514697),(1090,77380439974334148487053481),(1091,1878068121400131634),(1092,16912810085),(1093,3219805),(1094,136904567357623),(1095,80273342496875),(1096,756685010740740136),(1098,819740900598718518),(1099,3449173),(1101,3514709),(1103,250092300902420468911854297110),(1105,1107986125795221654),(1107,7674606730971398152334),(1109,139103590449316),(1110,1026900988382969956),(1111,5192923329947888922090038879420584),(1112,981897982156210240),(1114,138548264091780),(1118,2891897),(1119,3514721),(1120,963850593599782998),(1122,819735405523927094),(1123,1035908187637710950),(1124,3416421),(1126,12544939030730692329554),(1130,210013029646395),(1132,1783486482179801134),(1133,684627416702812184),(1134,1008886589873487968),(1137,810728206269186100),(1138,1153058410179903542),(1139,657604719426961424),(1140,1121499673590669445),(1141,5192923324203904674261184871137439),(1144,544971293066526751),(1145,1153052361591742640),(1148,1040435979809554582),(1149,3579060207452061687830),(1150,1134992872366907445),(1151,188022998622278),(1152,77380587539282836839481501),(1160,9335178524913699397813),(1161,1026915284316102793),(1167,73752887527039391577047177),(1173,1697908740726382630),(1178,968374537145360519),(1184,1139536611954204808),(1185,1117012568181407864),(1191,981897982155882520),(1195,1139546507558756505),(1201,7932955736241568268438),(1202,9150409303414520447096),(1208,135802303979684),(1211,9187514495383337353363),(1217,972885831676248197),(1218,711649014467035166),(1224,126457663250599),(1227,1013429776952918153),(1229,77380587620352029118341288),(1231,77380587534779238151790760),(1233,495449289687171103),(1235,16980582583),(1236,1153058409308528856),(1237,1153058408234393753),(1238,1040455772025577638),(1239,9076838540037124710535),(1241,9335065917328345809041),(1243,436893148883689497),(1245,77380587633839737786450082),(1247,1031424932129742981),(1248,15237433991081509568537),(1250,1441249191900143648),(1251,436900845062430745),(1253,15053020599040051101762),(1259,1040455772025577641),(1265,13691822229),(1277,1878038432035807257),(1281,9335178535360133562461),(1282,5192923325413826708133835431026844),(1288,8523409190178344132761),(1291,139103590695108),(1292,1153052361860325581),(1298,186923755388948),(1302,8412526038464355958916),(1303,7969961814377993674887),(1304,1396163716932083743),(1306,1031423831812767891),(1308,1031424932129833108),(1310,1008928926910234782),(1313,1116972980930379896),(1315,119998505593084561080893444),(1320,10330424396850718212115),(1326,1396149973305188390),(1331,1338760365869130634451910846971913),(1335,1878056573977665556),(1339,56494056015488096577583333567956566020),(1341,17613609726801645310645872814238875652),(1343,1540287703718486098),(1344,9003042556543501901988),(1345,29319919527889374464344072),(1346,1107989974220185750),(1347,846776247090651269),(1348,188022797295638),(1349,6383316631413488566420),(1350,210013029818430),(1351,74357940741665912788271252),(1352,1387141674270367769),(1353,5192923325414011229617768054988956),(1354,3383639),(1355,3383607),(1356,2547993),(1357,18740379584583234373206036),(1358,2287643992258695602198),(1359,7564052382712138514580),(1360,130857387319462),(1361,10330568524683647590420),(1362,544971293066657824),(1363,3468379716618840883220),(1364,1396183508611162134),(1365,1589822349669490710),(1366,12654903331561725681686),(1367,9445872513899338244253),(1368,1396149973036736534),(1369,3468379734762796261407),(1370,864796143829500051),(1372,1099004218328064164),(1373,74356907868128918665355417),(1374,3383679),(1375,170981440864318),(1376,15436415097),(1377,5838921759),(1378,130304208306228),(1379,16443154552),(1380,141303955062848),(1381,9445872512251077689564),(1382,1134995623226376222),(1383,1008928925903593630),(1384,869299742987010207),(1385,3137657),(1386,9445854496197192761440),(1387,9150310206077084893214),(1388,2531613),(1389,6715326459403781218327),(1390,1589827299619561554),(1391,53332421361696),(1392,4058720597062372016160),(1393,188571747647508),(1394,8191327264457945718919),(1395,1153060609539883224),(1396,227057339187262),(1397,176479804309566),(1398,76473302716614328085455010),(1399,1855536379099480096),(1400,7932964725840985636894),(1401,3416405),(1402,3726679203736405557328),(1403,1387207095547764756),(1404,8302007728900203028615),(1405,12654903335411828523040),(1406,29319919527919614859722784),(1407,194071185047614),(1408,29319919527907518889558048),(1409,1445708813008764960),(1410,19647332235247982129446932),(1411,11400380605617169367072),(1412,227805752716839498075793948684),(1413,3025572302003441532948),(1414,633901772789642016570312302754),(1415,14094852763866106617878),(1416,3579082725450399875092),(1417,9334876759545986842757),(1418,1720442134173589559),(1419,6235715653377287422097),(1420,2531449),(1421,121504155713556),(1422,544971293200875552),(1423,1026943868463800416),(1424,4058707070319363227680),(1425,9297848146915528572982),(1426,869296994543542434),(1427,11363649242107861958661),(1428,544965795038658580),(1429,1441187618577842208),(1430,1878056573977665561),(1431,1153027620096778400),(1432,67101249760377172994998414),(1433,1387138925356941332),(1434,98967322140813),(1435,16712114228),(1436,136905573990583),(1437,210014103388211),(1438,1153060608197492924),(1439,262470492037476332793191841836),(1440,1031424932129874068),(1441,139104663568436),(1443,1098981675319402643),(1444,3457034751261902914879335704010887528934686726),(1445,9445872513898734166197),(1447,47192786773696275059997253661658087436),(1448,9076901584935490994326),(1450,855784545856987271),(1451,59848580340445931772117127),(1452,129669839200694827579785236),(1453,633901773675207330947912835234),(1454,1396146124410314774),(1455,1108020210789826710),(1456,69823657410009289765077124),(1457,9150310226421875671070),(1458,6198831172421740118044),(1459,1098981675453816980),(1460,105015844151461),(1461,3416373),(1462,12986944728738600050713),(1463,1153060607593390268),(1464,1153060606586618013),(1465,2793781),(1466,1157564209099112512),(1467,9076798002144061571207),(1468,855784546259771542),(1469,29319919473864321951539220),(1470,1153058410180960472),(1471,1400676115270000722),(1472,869296994006646920),(1473,1099005318040944804),(1474,66526292508692),(1475,1139534415481462938),(1476,8302007728899599098006),(1477,210013231210558),(1478,1153060608801546448),(1479,116010759012502),(1481,1153060609606852796),(1482,77380587521269540660576461),(1483,8523220018653901873302),(1484,1878038432035807252),(1485,1040428282288341127),(1486,1099008066954502340),(1487,1153060608667254963),(1488,9224371956933029240979),(1489,14094352912690812010558),(1490,1153052360450777257),(1492,14094852755069543628822),(1493,968374537145335958),(1494,118208439959606),(1495,1139511323186667668),(1496,106114214838408),(1497,9445872482559699689625),(1498,2398346975799809458208),(1499,633893310161393813069164175510),(1500,2398346975800010735636),(1501,8191327264457945768071),(1502,1396151622304153638),(1503,633901773380108981306104496285),(1504,1441240395807178812),(1505,7969754636151019479173),(1506,74357940935341590908985522),(1507,1540284404713799750),(1508,127005338443912),(1509,1387154318989631508),(1510,711652310518341665),(1511,76473007717336732327542916),(1512,77380587548294985171763368),(1513,1441205211434975263),(1514,3137847),(1515,8523395679381877997718),(1516,9003042535651304448173),(1517,1139514621721690274),(1518,9187586568371142574232),(1519,1153060607526084765),(1520,1387141674270367780),(1521,1121496924677243028),(1523,136904701050904),(1524,792726454156796037),(1525,1139531116677685405),(1526,1139536614974398628),(1527,76473634987712128386293907),(1528,136904701575349),(1529,1396149973036736550),(1530,1139514621251829917),(1531,68009715161149554038136982),(1532,129757741613093),(1533,194071990353982),(1534,549703412597448901392638066830),(1535,14832672933),(1536,102768140539723291105574980),(1537,75566866777478066511241399),(1538,1139547061609234532),(1539,16980582629),(1540,3514711),(1541,9445872502354264948909),(1542,1585320401456857117),(1543,76471679394125893476884642),(1544,75262384554053699334561942),(1545,1139511323186667653),(1546,1396151622304178214),(1547,42041825443638678169279933591151755396),(1548,1531277205123276829),(1549,140754200477877),(1550,125354526449688),(1551,140754200461543),(1552,9445602261083559821469),(1553,92369178107928),(1554,9445872503453977641129),(1555,11806353092075787255839),(1556,28412966863738020437499911),(1557,188022797295686),(1558,614065412020169065424476348447),(1559,1950076232515354632),(1560,9445602257235269116061),(1561,1720442133703827487),(1562,186923755470868),(1563,186923755470930),(1564,98966516727829),(1565,140754200477925),(1566,1787965337157812228),(1567,1121526064957112516),(1568,1873515038850056200),(1569,1153058408838643864),(1570,140754200355045),(1571,16980582615),(1572,1153027620096827559),(1573,1697907640610619412),(1574,1387144423049437213),(1575,4503148070659668846165739286274198),(1576,10330613552982870114321),(1577,117658348167263),(1579,74357940935341591244529842),(1580,1040435979809603750),(1581,115456917238169915588354092),(1582,117661570228358),(1583,10330424401798990340103),(1584,1116978477548707933),(1585,125354929758238),(1586,186926976696388),(1587,1098981675453816996),(1588,869295345141883030),(1589,1121530463137751193),(1590,1445673074249859080),(1591,1040433780048076967),(1592,1387138925356941337),(1593,1099004218326949925),(1594,14610298737421724516418),(1595,9187334333253817720985),(1596,851279847053607069),(1597,75566055071195379098968221),(1598,1261083214357930004),(1599,3579028675655385718804),(1600,2531609),(1601,140754468937959),(1602,1445673074249875476),(1603,125356540370998),(1604,1098977826827509908),(1605,16980582631),(1606,1387137825643986969),(1607,247727118711250969),(1608,66526292525078),(1609,16980582646),(1610,3579091722751566913556),(1611,140753461944496),(1612,554009278781251606),(1613,126454038077464),(1614,10330613566177009647636),(1615,7563957791726800871560),(1616,36573917189987005699923989),(1617,1860038327513047078),(1618,1860038327513047062),(1619,436879403981725721),(1620,66497856775238581711151237),(1621,229254348963860),(1622,92368640614409),(1623,29319845686869884097691656),(1624,77380587539285585618550941),(1626,3579082729299630407712),(1627,139104933036248),(1628,1139536611954204825),(1629,864776896871931929),(1630,1139547608681193629),(1631,1396146124611698710),(1632,18740379517029239962648584),(1633,3210039743838840627220),(1634,1261030437799796758),(1635,1531277205123473476),(1636,10330415389651463372805),(1637,9076770979996205498463),(1638,62870636653085369849487502),(1639,1544788004810915872),(1640,1108020214481346726),(1641,7674624745369370738828),(1642,125354794885148),(1643,1261030437799796756),(1644,125358687567913),(1645,423386198091161625),(1646,63475173286816934754680979),(1647,1387176309222187028),(1648,136905574064343),(1650,16913301672),(1651,113260906135695),(1652,138548934877277),(1653,1139547610896007344),(1654,8523404687681248616600),(1655,819740904289386517),(1656,702645114888167556),(1657,63777589254200074196631684),(1658,12953395363),(1659,136905574113505),(1660,105565935476894),(1661,1121523316177813670),(1662,1121520016703365301),(1663,74357239914028594649227462),(1664,9076811514592278274246),(1665,972895730301067411),(1666,9150553435095270719608),(1667,9003038032051945513128),(1668,1107994922022486151),(1669,66497856833789775383339156),(1670,33551491928950896100589612),(1671,65289927183388373549236359),(1672,972869339471618183),(1673,77378373722804218773110941),(1674,9445602263832338890911),(1675,77379554463065167451390111),(1676,118209782243481),(1677,9445746394417134690464),(1678,138552827691103),(1679,1387141674136125469),(1680,972865490711134341),(1681,136905708314840),(1682,136904701681880),(1683,16711950552),(1684,1139510222534189209),(1685,9445602264932722991264),(1686,9445602263832338882705),(1687,626472923923402136805309620245),(1688,9445746397716005191887),(1689,1139516820879065248),(1690,1108012517093335079),(1691,2809977),(1692,77378373745326065200660625),(1693,75564874335441879278280861),(1694,609134509597110200597730304150),(1695,103366240837765),(1696,1108012517093662791),(1697,5131994375935777747448446611333268),(1698,1153051260871901359),(1699,1108012517093875847),(1700,124807187701924),(1701,124806717800596),(1702,11806353092076257116189),(1703,8302021240249378193558),(1704,1040457422433992870),(1705,1153027618216861757),(1706,1040432131183132807),(1707,67102393539577835217404049),(1708,62870636594538024132477063),(1709,74357940782199410422628500),(1710,1031423832416747653),(1711,76473819180408546650243222),(1712,1040435979809628310),(1713,74357940935336641697374386),(1715,609136020754362200886062203014),(1716,9335151509363249086587),(1717,6494006103054195196039),(1718,9335065917327406284959),(1719,85772108734599),(1720,1139516821281816738),(1721,1108016365720871110),(1722,9445602261084432236694),(1723,41209333716124503686017717993919127574),(1724,544971292261220383),(1725,1950094376940470304),(1726,1135007172259405847),(1727,9261364533069014925476),(1728,77380587570812985120686244),(1729,762659319474222659128772468740),(1730,16913301573),(1731,125355601207437),(1732,1121499673590669476),(1733,1121500773102297238),(1734,140754199961781),(1735,8449478080004806123673),(1736,125356406153268),(1737,16913301625),(1738,423386197889835030),(1739,1585320400517701664),(1740,77380587377132908953485472),(1741,1153060606586691772),(1742,532369531816794499237045960839),(1743,7047444454062500708488),(1744,1098981675319574661),(1745,77380587534764394274947232),(1746,227799103071384259407772860436),(1747,1531279404817424409),(1748,75566940623003356736667826),(1749,154487558275092),(1750,3394507171931082620936),(1751,436886549196644360),(1752,633900261816965561004399526040),(1753,869296994543485073),(1754,14647012062339038109700),(1755,869291495843684413),(1756,9261373529272213880982),(1757,10330320812410021150725),(1758,968373436358566035),(1759,9150454357554480742416),(1760,212945636025492529259076435972),(1761,1585320400316006417),(1762,1396163717401862163),(1763,1396149973036507155),(1764,968380035039142047),(1765,3579091733748159602717),(1766,186923487027268),(1767,1026918033095172228),(1768,193520556793888),(1769,1261025489930362899),(1770,3579091739246321729556),(1771,36890559731357079220254543251032359048),(1772,9445872510600199241915),(1773,32038784983802034472189980),(1774,725166955476254736),(1775,1720435537305067551),(1776,262474118076930293647676858374),(1777,9150589481488032718968),(1778,1720545485649223727),(1779,11437229051169969717255),(1780,1139548160047980764),(1781,210013029621791),(1782,119996218070693340481052697),(1783,42540346789291061824223429492201562136),(1784,869283249304879120),(1785,262470492037476332793527459884),(1786,3137817),(1787,633901773380108966464039813282),(1788,1153051260939264175),(1789,210014908588079),(1790,1040457421293019305),(1791,210013029539887),(1792,711647912471830561),(1793,1139540462862344349),(1794,1139542110049312935),(1795,1135025315879510148),(1796,1396146124343336982),(1797,106115355779234),(1798,841831266974935051541877407748),(1799,106115557138460),(1800,1139516820879220884),(1801,3088665),(1802,1753254225954763819422961832527388271059811970501207703556),(1803,119687567288490562035482690),(1804,1139516820879220900),(1805,141299458506806),(1806,626471413061253001856599474333),(1807,77380587498732848476881044),(1808,9335169517714511872120),(1809,14094897806459651350560),(1810,108312969494662),(1811,74357461157846294518423702),(1812,1396149423549374502),(1813,1585320401322639391),(1814,1026940575633997924),(1815,18135842874288826065534996),(1816,1603340847750594596),(1817,74356870862035935812698271),(1818,4990022472863264925714901640593543),(1819,210014103388219),(1820,1040449725315408017),(1821,134153036538019),(1822,14905446628855839596585),(1823,127008761110703),(1824,981902380337037398),(1825,819754098428919829),(1826,136354743648297),(1827,74357461319984127709347974),(1828,1992487067235100303366),(1829,19647332235236435579551764),(1830,9335169515514481582200),(1831,9335151509363249086651),(1832,9150553435095270621214),(1833,42540427928834510596286356460554936440),(1834,9445602264933595340945),(1835,5192923330552646988809733282431138),(1836,1117019159478968361),(1838,6288235297788053268561628361850898),(1839,138549069095007),(1840,1108012515215138985),(1841,8032705744873831698109764559454240),(1843,1153060607593193645),(1844,14942340134597927993410),(1845,14610298741271156064322),(1847,1585320401457225760),(1848,136905708019893),(1849,815248301188522150),(1850,29319919473846178935898120),(1851,9002826355171669549204),(1852,1035927976631779369),(1853,98966516703367),(1854,436896996973060116),(1855,3579091739247663906836),(1856,968389929234120836),(1857,66498484090639526938181777),(1858,139104932864215),(1859,7674633752569565028492),(1860,8412530502476195242009),(1861,7895918079571503816727),(1862,11437274089915626545177),(1863,1477290084553752584),(1864,11437445232199360462895),(1865,10330541510782464761876),(1866,7674638256168252850309),(1867,74356059200793093166407842),(1868,792726454291046533),(1869,1531279404817391621),(1870,1153058410180829337),(1871,16711876801),(1872,1585320401456799761),(1873,515044718053547161499015979150),(1874,1585320401457127453),(1875,1139547611433017560),(1876,1585320401456848913),(1877,626466879183601082323185189014),(1878,1139547610023387289),(1879,1153060609606852828),(1880,534844504831993607548247916688),(1881,609136020865042665328319053961),(1882,9076811512392851906713),(1883,1540287703248683030),(1884,1153047412648550576),(1885,4501442454832206561312),(1886,29319919527919614859411478),(1887,50780529785106249844555816),(1888,3579091722753043333149),(1889,74961665921310322167300244),(1890,4503234731298638596562915014361230),(1891,1441256888481579040),(1892,972865490711117959),(1893,9003042556543434522756),(1894,9334921799940239065116),(1895,2765586436666003950586972980638356115150266421),(1896,76473782561666368001245357),(1897,1099004218327867565),(1899,6198813158030546354216),(1900,16913318009),(1901,12986944724889504325663),(1902,1099008066954502308),(1903,5903665252851260727429),(1904,1121526065091354820),(1905,52896666541324006669254792),(1906,6678478045741919027240),(1907,1121527164602982497),(1908,8302034750497363517593),(1909,1819512527936544812),(1910,10810269458237556883522),(1911,125359358943328),(1913,8264843959344669401113),(1914,1031423832416821381),(1915,67078330368062),(1916,549495783079452719),(1917,12617964804669589348377),(1918,9445872506202622533789),(1919,815244452427899013),(1920,139103322087600),(1921,9445795929614452129967),(1922,1031427680908943508),(1923,126458870571104),(1924,9335065933273747423377),(1925,3088695),(1926,711654512695975969),(1927,1099004218327728277),(1928,9445746381771072995481),(1929,215421516141055859897210675204),(1930,1387141674270367764),(1931,1396151622304153622),(1932,3394507171931082637332),(1933,9076622340864785719431),(1934,9445602261084499337369),(1935,436886549196644374),(1936,140754468937911),(1937,9445746397714998100125),(1938,1531277204183556121),(1939,77378373745318368619258009),(1940,1697874653382606856),(1941,544953148775759880),(1942,1139536614974202029),(1943,1261025489527685137),(1944,999917878961578119),(1945,73753182891143742128267432),(1946,1585320400987365405),(1947,1261043631469527057),(1948,14093857468346309992470),(1949,544965794837348374),(1950,3800466176181140906025),(1951,123159866687513),(1952,1585320401322909713),(1953,1067452079008948356),(1954,1139540463197888669),(1955,9076798001593970114583),(1956,9335047910077265846336),(1957,8781690634858510205062),(1959,1031430430090764457),(1960,10330307299411780313096),(1961,1878068121400205362),(1962,9187519004480455884934),(1963,6752269527285920596103),(1964,1387141674538803225),(1965,13691822245),(1966,140754200305817),(1967,140754200338615),(1968,1013429776952729733),(1969,7969754636150751002757),(1970,1153051262415405230),(1971,10330469432297236119560),(1972,1139548159779184797),(1973,139104932790487),(1974,8523359632990726799510),(1975,139104931840054),(1976,9150292209824074612856),(1977,1071983720276615337),(1978,1035953270835585078),(1979,138548129570897),(1980,56494339979130904604181674308669972486),(1981,8707899145068238733486),(1982,130855843766437),(1983,1139547611433017559),(1984,1720435537305329726),(1986,3468379729263694389268),(1987,135805055443108),(1988,9335047910074916995096),(1989,1000352269719158943043713048608),(1990,999917878961954963),(1991,1153060608197394608),(1992,633901773675279406684966453404),(1993,96768366002309),(1994,247727118644125721),(1995,77379554481079565961142425),(1996,8744747577974843482260),(1997,8781690619463803961513),(1998,549710667369995814319500083332),(2000,864795044384989340),(2001,1040455773166313607),(2002,1648378493358686257),(2003,1387144422915194909),(2004,3911115110478472429574),(2005,139104932790455),(2006,1022421581635739802),(2007,11437373172956055117849),(2008,1396207697866973206),(2009,1108016365720846375),(2010,1396161518579933222),(2011,73753182891143742128226472),(2012,1013427577929916553),(2013,130857387212871),(2014,1108016365720846471),(2015,614085967227468738085703065750),(2016,9076766458802244731033),(2017,15827545123067422515222),(2018,972865490711109768),(2019,11437445230550093045801),(2020,9076901588234025877654),(2021,255034388472318876668064350216),(2022,2251609936497483573855380341899308),(2023,1261037034399776776),(2024,77380587377124659394543656),(2025,6235720159176139391109),(2026,12617996332616565317651),(2027,227055460081734),(2028,13691822217),(2029,63475357754257671850197139),(2030,12545173132138401669149),(2031,14647012061239258005510),(2032,16980418723),(2033,63475284052849770200481939),(2034,76471679358095995268432018),(2035,186923755429908),(2036,945862663575195233759448121438),(2037,9335151509363181977757),(2038,1720442135247331383),(2039,9002857884217687482516),(2040,1950091627557322772),(2041,125906699329705),(2042,9076838540037124972679),(2043,9076667379610442629270),(2044,9335065917328211706009),(2045,11363487112520941248532),(2046,15053097165180512075842),(2047,127001042673703),(2048,210013029621815),(2049,59847953106111429574983815),(2050,76473561133181838197891236),(2051,1139532208941039644),(2052,76473745596094779765743657),(2054,1026943868463743017),(2055,9334935305786890158132),(2056,1134994527540666500),(2057,981897982156111924),(2058,855784545857036423),(2059,1139536614907412644),(2060,981897982156128310),(2061,138553096519884),(2062,1035947774888738918),(2063,229254953140306),(2064,123626574292476865271996437),(2065,1099004218327802025),(2066,125907236135081),(2067,5192863893410169611654348871557268),(2068,76472859994753809337565343),(2069,981897982156013608),(2070,5030587289651646581056078001381496),(2071,4645149700917404220868956718833800),(2072,1697904891965677588),(2073,77378373722800370482413725),(2074,14905446628856040955950),(2075,1008905282778824725),(2076,1540278906819895303),(2077,134152566628500),(2078,1026919681288339477),(2079,841892320200977537016812445736),(2080,725163654659670032),(2081,92919873806472),(2082,1040457421158785193),(2083,102266461036706),(2084,106115154485411),(2085,6420241645857945133211),(2086,5131994375935408803559223275454609),(2087,123625209210898512878149638),(2088,1031427681043259561),(2089,860288145685758111),(2090,68009198620786993706270744),(2091,9150296695277598728245),(2092,5192923331761019234947770728317087),(2093,67103500276667713489936531),(2094,77380587633858429484122274),(2095,6678405983748827086872),(2096,869299743725289634),(2097,1040432131384615062),(2098,9445872497404247711892),(2100,6235720160275651002503),(2101,5071072874953927396989990335668381),(2104,8264965591174996852832),(2105,1842008533156143110),(2106,8486326532153937805340),(2107,824254950418931862),(2108,5131922579947303091869184766943368),(2109,76472859994746112286384281),(2110,68008829622849627174207512),(2111,9335065933273747808416),(2112,17248821312),(2113,8449491593552198967458),(2114,69521499471803822226546708),(2115,8301904120816986218653),(2116,1153060608197492932),(2117,9297866162413751025796),(2118,1265544484197007380),(2119,77378373749821968246628509),(2120,77378373722800370482389145),(2121,8302007711304795758740),(2122,9150409306713055330424),(2123,1116978479696379925),(2124,9187491959239097901188),(2125,1008892088639291413),(2126,74357940741665912989597844),(2127,125354526957592),(2128,136905574064311),(2129,619044377583409274917980520580),(2130,824244503850426503),(2131,96218610188421),(2133,75264155630643656852258966),(2134,1026943871618064480),(2135,1139536614974136489),(2136,1116971880478351369),(2137,1400655221797306397),(2138,1108012517094187174),(2139,5192923331761572637269982954406047),(2140,75264155684703895750516870),(2141,9150598490336890331256),(2142,96218610172040),(2143,792729753027149959),(2144,96218609942663),(2145,9335065932173967360145),(2146,126456051449897),(2148,136354877866085),(2149,9335065932173363380383),(2151,229254953058324),(2153,74959636504734939191738488),(2154,436896996973273110),(2155,436896996973273113),(2156,77380587633871624093409445),(2157,67101913924231918769062030),(2159,136354877866025),(2160,7121298999746992775313),(2161,1135000025098764425),(2162,68914417101837637952241694),(2163,9003042556542964760708),(2164,6678505071188846551193),(2165,3726679199887443632157),(2166,74357461319977530706722978),(2167,1013431426018943123),(2168,16980582616),(2169,1153051260939002025),(2170,633901773859746850171914674345),(2171,186922479812617),(2172,58035154767046295742218265),(2173,1720442132025958439),(2176,1031436478075707557),(2177,1139547607002824756),(2178,77379554359464781218594973),(2179,100617461981248),(2180,1153058409173917865),(2181,1153052360450629801),(2182,1008928926910218396),(2183,139103590695076),(2185,139099496538233),(2186,1139547609956532376),(2187,74357461319977529968500898),(2188,9335065932723052249140),(2190,1261021641035644935),(2191,76473819464162811703558306),(2193,589385676195812714953657517110199597547526),(2194,19647332235236435579535368),(2196,74356280534697629862477956),(2199,6235715655576512020613),(2201,1396207697397170198),(2206,9445746396616225038496),(2209,562197982728271766235549554999677363101718),(2210,77378373691277921869865113),(2211,11812544675),(2212,68915413338628502156787877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2669526 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaae8298d57189d 0xaa40a18cdb12a1 0x3efc4c9456d8522 0x39f4561813712e6) (w 0x1a762e18a5f21aa 0x2d1c7f790c11485 0x3ba359c45b150e 0x50c31c856d0d3a)) (q (w 0x1a76154829114be 0x2a546e385cb1985 0x190c5518807152e 0x170c4a8856d0c0e) (w 0x11bc0778a4114ea 0x1a7414881430552 0x1c8c3878bda8adb 0xb0427485991b36))) (q (q (w 0x1d8434a8edd0d3e 0x3fba2e5c6f10f7e 0xee4386902d2216 0x187c17b89430b26) (w 0x264c13680c50c4a 0x1b2409b815314e2 0x1b5c4f280c58606 0x3bc3b089c909ba)) (q (w 0x15b434e87bf0552 0x437c4f242a98522 0x29a465c85cb0c0f 0x1a7407789c90552) (w 0x312077c2910ada 0x1efc65c8a6909ba 0x29a2062c7611392 0xaa653882918d92)))) (q (q (q (w 0x38722b6c24f0311 0x1684253469d8652 0x1cbe6a087b48b43 0x1e6e12b825d1261) (w 0x282a3f3cf1321a9 0x3c4c44cc9d11cf2 0x232e08681110002 0x226646590d51131)) (q (w 0x44400087e712bd 0x2df444c47e7821a 0x116c3ac87b9051a 0x1f9e0a183c90fce) (w 0x24f43ac87b91bdd 0x3eac0a187e71272 0x29623f3c5c30be2 0xa345be8a570d92))) (q (q (w 0x426c22d87590f72 0x170c02585f10fce 0x1b244b547e781de 0x22e479a90751133) (w 0x322c05985c9152a 0x127c6ad81370b4a 0x314c3ac87690286 0x356c0b2843b0b86)) (q (w 0x1d643b48143093e 0x227c52b48cb81fa 0x8f44df864b08ea 0x232c4b488dd1312) (w 0x4dc0af816902ca 0x12c24f843b1ab6 0x1d6407780fd0286 0x40223f3c7e70ed2))))) (q (q (q (q (w 0x1b244ee489f980e 0x301c645889f13be 0xa8664582a0913f 0x276a0ebc1d70955) (w 0xa863f3889f0542 0xe143c3c7871bb5 0x97437484a706fe 0xb2c71e83008fcf)) (q (w 0x6140a384090fb6 0x98c4964147826e 0x1834408820b18a2 0x6162e48ebd1152) (w 0x6140a3876d1cb1 0x29d407e8a691b0e 0xa7c4f2825d1482 0x4f42c489ca828f))) (q (q (w 0x22e40c686710cda 0x151c4548a951022 0x264c1dd814700f6 0x11bc23a84691426) (w 0x116c1ee87e708ca 0x27f443a883d120e 0x97408681010306 0x254484b81110226)) (q (w 0x29d407780fd0b4a 0x50c31c89e51482 0x37ac71e84a8827b 0x1440ab87db08ea) (w 0x32d475e8877157a 0x185c21488c31172 0x45c0828f3504ae 0x10ec1dd897307c2)))) (q (q (q (w 0x3bc07e85a507d2 0x50c31c8a4114ea 0x29a20a3c7610302 0x12a615081858c8e) (w 0x21dc2168e3d03ad 0x185c3ed88c31602 0x18e408b8f3504ae 0x18ac2ae820a822f)) (q (w 0x29c434a869f09d2 0x1d8407e86f11e7a 0x264c4b9826108b6 0x45c08e80211586) (w 0x60453a8a4101ce 0x365407781550792 0x51c31c8a1308de 0x4f402584a90286))) (q (q (w 0x45e15089e514be 0x13c445d901f14c5 0x4762d28afd0cda 0x82209ecd2f1291) (w 0x1e9c70f878b0696 0x18a42df845b17be 0x9b40bf41478f76 0x32240d481a5058e)) (q (w 0x3a9c3a4891f07c6 0x5fe3ac85ed1d5a 0x5fc60e810d19a9 0x75e07e81470b86) (w 0x82649c810d12b5 0x51c2e1817f03ae 0x12c08b80ef01fa 0x5fe133868a828f)))))) (q (q (q (q (q (w 0x51a0ebc5950d15 0x4644b64147980e 0x436c5fe42a193ee 0x6160a38184858f) (w 0x437a254c2851b45 0x27944e4804b0b96 0x12e0a38117030a 0x11bc3838abf1d21)) (q (w 0x51e08990f8822f 0x27dc0c2c7b916f9 0x252a2a3c7590d92 0x151c08986c9030a) (w 0x3bc2e1903d0be2 0x40d489145478eb2 0x43540aa87368fcf 0x51c49d81070c72))) (q (q (w 0x1a642f88b391c86 0x1d6402585c30a8e 0x40dc0a1849f1872 0x1b24881414781de) (w 0x151e0778113207a 0x1a643148ac521e9 0x1eec61c899d1962 0x51c02581130a8e)) (q (w 0x31ec4a7454781de 0x432c3a587510cee 0x24cc85a8ceb04ce 0x1d945be82dd0e1e) (w 0x1f8c5df86f70722 0x18a4364894b078e 0x390c49d89371872 0x12c3ac87bb0a0e)))) (q (q (q (w 0x1cde2a380ef028e 0x252465886f121e9 0x18a42a389370e6e 0x30e402581470f76) (w 0x1b247b7414781de 0x231a2a3c75911ca 0x4dc7e9906919ba 0xa844c690d504c2)) (q (w 0x1d243a380fd14b2 0x45c3f388a88e6f 0x295c5328639178e 0x301c1d884f508de) (w 0x13c427a87db0d92 0x32402582f30b4a 0x3bc08d81070302 0x13c60a185470762))) (q (q (w 0xf1c27887370ef1 0x1d640778c1f0a8e 0x1ee40a1804b028e 0x440c36489f489e3) (w 0x3d72278c4f1180e 0x51e0a384f10f76 0x472278c5c32229 0x25b208ec2570c2e)) (q (w 0x47631c811d1132 0x2b5427ac6c914ad 0x322c6498957023a 0x170c31d87590f72) (w 0x13c40a1804b028e 0x252c086896c89e3 0x151c364813c8a8f 0x3d7460d87430b7e))))) (q (q (q (q (w 0x1eec60f910901de 0x1d64025814709e2 0x170c09b80ae827b 0x44c4a88a7501fa) (w 0x284a057ca5f0c72 0x254484b90d7175e 0x51e09e80ef01fa 0x3fba278c7610d65)) (q (w 0x3b3c761454797b6 0x18e41b28d771326 0x290453a80fd015e 0x25442e185ef14be) (w 0x12c0a180ef0226 0x2a1c86940af827a 0xd9622d84f10992 0x29a41b290eb12e5))) (q (q (w 0x3f42d281471972 0x297c025814301de 0x2be09e80af13fa 0x2a5c5b5886f0055) (w 0x20dc81a8c1510ba 0x51e3ed846f0762 0x140c7c987210d15 0x2efc7b682e112ca)) (q (w 0x1efc31482791392 0x405c020896486cb 0x1b245348eab2112 0x27247ab836514e2) (w 0xd963df82790c52 0x350c194870f1f35 0x1b245388bbf0df2 0x432c8348a6918ba)))) (q (q (q (w 0x9e431489c91ca6 0xd9450990570f7e 0x2bc08c89730b86 0x44c4a880fd0096) (w 0x4f44fe813d01de 0xf843a78f6886cb 0x2bc07780fd08b6 0x418a278c3650ec2)) (q (w 0x3141818a13026e 0x29c426e87bf0ec2 0x32e453480af0d92 0x3bc27890970096) (w 0x262a025c13d06ca 0x277a057c97b0daa 0x3160ee89dd0d8e 0x16945c284cb0b75))) (q (q (w 0x12c3b988ef15e6 0x276c3678a5881df 0x256c36a896a827b 0x1b6436989dc83bb) (w 0x337a1b2c04b0607 0x3ffc3da44cb8942 0x2a5431c8bc71256 0x316a278c8ed157a)) (q (w 0x18e45e38fe90ade 0x1ea43c181430b4a 0x1d7c3e887a88a07 0x154427445bf8de2) (w 0x2e1463983d68bdf 0x23dc3f481190866 0x11bc278463b8ee6 0x2f6c88f85be8d67))))))) (q (q (q (q (q (q (w 0x1d7c34f84d91e5a 0x1a5471f876d0de2 0x3abc3a190b48e6f 0x16e45ed860d06e6) (w 0x1a5434f84d9119a 0x276a1b9c6f10ebe 0xd1c28187798db2 0x23b455e8a950666)) (q (w 0x16e43068edd0d56 0x1d7c34a869f09b2 0x2bcc2d283650de2 0x140e025877311de) (w 0x1dcc35986d913a1 0x50c88983650e6e 0x3edc3bc85a50096 0x1d7c02586950a06))) (q (q (w 0x100a281c3650de2 0x2b0239bc7450ea6 0x3eda281c04b0a06 0x1de634a8edd068e) (w 0x1f46378875f1582 0x23343e883731581 0x1efc3b988ef15e6 0x444c2d283650a06)) (q (w 0x1cbc2e343658096 0x32421b9c4750c96 0x128c4eb813709da 0x1b4c025450385c2) (w 0x1cbe58f8a588b8f 0x1c0c20484650f69 0x4dc360812f0ea6 0x2af45e385c909da)))) (q (q (q (w 0x1f4631c876d152a 0x1dcc36988ed14ae 0x27a435989f28fcf 0x295c3598a0a907b) (w 0x22662d287730da6 0x169444c82e10fcd 0x1f9e025814306ca 0x249430682712185)) (q (w 0x44c2f98f370b76 0x5947b648998302 0x16942e188991292 0x26e43f383650ee2) (w 0x23bc57988f71022 0x50c2e389f50ee6 0x3f41a648998096 0x122432881b90b7a))) (q (q (w 0x2dc48658e2d105e 0x10a41c3896b04da 0xac09b8fa71292 0xec40298faf1b8a) (w 0x2264505846f10f2 0x218c3f48af3152a 0x23dc47788ed10ee 0x29944dc89f50ee6)) (q (w 0xbcc2d285c71466 0x1aac025814306ca 0xd363f387bf0cc2 0x2a542e481371ed9) (w 0xf1c32588ed1416 0x26e44fa898b0ee6 0x16942e1834d0b8e 0x298a1a6c04b06ca))))) (q (q (q (q (w 0xd342e388998d9a 0x1440ab434d8096 0x18e43598bc70b92 0x51a0abc8ed152a) (w 0x282470e805306aa 0x18340ab8a5b12d2 0x44c4778af30b72 0x133c28181070236)) (q (w 0x16945c2863b0ee6 0x1aac34c82f30286 0x1bc434f84d9215e 0x1a547f0820d0ebe) (w 0x1dca0a3c04b06ca 0x51c28185c7907a 0x42bc7f081430b4a 0x12c1a683650d2a))) (q (q (w 0x1f441b98988828f 0x2af454a876d05c2 0x140e2868eda86e7 0x23b454a8157178e) (w 0x26220abc8f5117e 0xdcc0ab8a09078e 0x23b4083811b0226 0x55e2d28773170a)) (q (w 0x51c0ab850f0b8d 0x3f840a185a50b86 0x1a5434f84d906ca 0x12c1a6875f0de2) (w 0x1bc43148bbe828f 0x13a20abc7bf1fc2 0x1efc0ab8a930c4a 0x3b7434f82b9028e)))) (q (q (q (w 0xd940a1849f0d2a 0x51e1a686f10ebe 0x16f20abc11b107d 0x140c0288e490a12) (w 0x169431c8bc70b92 0x23b454a88ef15e6 0x50c3b988f5117e 0xa7c45543738096)) (q (w 0x10a426c83d70a07 0x1d7c2d280ef0b7a 0x2bcc47b87e90de2 0x3be025877311de) (w 0x12c1f483731e0d 0x1ac41b088368b8f 0x1442378c150f6a 0x18e45e38373194a))) (q (q (w 0x133c1b282f30b4a 0x2af454a88f710c6 0x12c0a1877311da 0xb4c41f912280a3) (w 0x11bc60a83b100a6 0x14452c8a5b1412 0x3bc083811b0b8e 0x1dcc26788f710c6)) (q (w 0x1a641b282f30b4a 0x12c0a18147069a 0xdce36689f680a3 0x146028804b028e) (w 0x42247ab815f1c49 0x18a413c90171d56 0x1efc7f082a11296 0xaa150c6cd01fa)))))) (q (q (q (q (q (w 0x21dc23783b100a6 0xae3b988f70fd2 0xac029c6cd1419 0x2bcc46684290542) (w 0x3bc47781070226 0x50c2d28773099e 0x1a641b282f30096 0x1443df8147069a)) (q (w 0x146025814706e6 0x151a077ce130311 0x1b1c4a541478ec2 0x142c5e342a19292) (w 0x23b44088a95031e 0x9743b98b8511ee 0x1b1c4b5434d8b4a 0xd34150843b210a))) (q (q (w 0x12c39781431cfa 0x3f45d7811c8a17 0x1cbc02881430a16 0x263208ec04b0fce) (w 0x3cd4358896d1f7e 0x23d454a88bf178e 0x24ac150813711da 0x435c86a8ac30ee6)) (q (w 0x18e408e8f7508de 0x16942e187e70e5e 0x14402581430ee2 0x4b407688a2823b) (w 0x2d0422d8bdb007e 0x3cd449842a1a0a2 0x426c47a90d7117e 0x116c5c2877319de)))) (q (q (q (w 0x1d2c26c82a10b7e 0x3f8488788ab0e8a 0x169408e8cb9056e 0x1441b2804b0286) (w 0x2f6c6ec8330823b 0x1b4c45641438ec2 0x142e36988988543 0x26e22a3c6d31291)) (q (w 0x3ee439545bf8da6 0xe443878bc91f36 0x399c0a185c78652 0x1efc2d285c31636) (w 0xd9402885bf023a 0xc842e3463b8096 0x142c31d80fd028e 0xd9402585c30b7e))) (q (q (w 0x51e08e87bf00a2 0x6400e801309ad 0x18943a58b930772 0x3f8480b910f0c3e) (w 0x4743df8147056e 0x1e92028c36500a2 0x21e208ec74b0e7a 0x1b5c52b4147826e)) (q (w 0x6222e3c9db06cb 0x954498463b880e 0x1eb425f890b08aa 0x1ace11b8937091a) (w 0x24c448584551a71 0x1acc499823f0492 0x211a359c937046e 0xa6420247ad8fe6))))) (q (q (q (q (w 0x36cc06f47e78536 0x20f636c89ce8fe7 0x6e41118f6101b5 0x195c05d82328447) (w 0x12fc5ad84c4907f 0x42e403189d69133 0x3e4c1a582c8913f 0xda419848ab8612)) (q (w 0xb843b6871e9197 0x168623a85a08e3f 0x1cb2466c34b0611 0x19b2469c3a715da) (w 0x175425348bd917a 0x10cc57b824f0ada 0x4bc55087e48bab 0x2a343d784650e06))) (q (q (w 0x1db431c87d10e62 0x275a3e8cabd152a 0x88a3f2c4d709a6 0x211a111c09b04ce) (w 0x211a46bc42d086a 0x102248ec42f086e 0xb843e849578782 0x25961d983d08fa3)) (q (w 0x1f463b987d111d9 0x1dcc3818fbb039d 0x3ec40a48abd1e72 0x12b20e7c149152e) (w 0x27be21883d7066a 0x15cc1bd904b0461 0x2a3427845758aea 0x13c631c88ed157a)))) (q (q (q (w 0x3c224fbd0471e01 0x1b644b94a3f84e2 0x9f47844a9392b6 0x291c2b788d8956f) (w 0x12922b7c5cd161e 0x1b6452f44a58796 0x9fc44c48d993b6 0x17241b18a8c948f)) (q (w 0x291a2b7c56f161e 0x320a2e4c4550f86 0x2f545d44a478f7a 0x18e42378879155a) (w 0x2a5455e856e955b 0x2afe0a48ada8adf 0x41322d5c5ab1fa9 0x184470b4ad584c6))) (q (q (w 0x2fca56dce6f0ce2 0x36a57bc47f059a 0x21c8694afd816a 0x2c3e0aa8de69603) (w 0x3b7247cd06111f1 0xdbc6b84b1b8ebe 0x2c9a58fc4c3098a 0xe9c25e4b45822a)) (q (w 0x2d4e1358d32969b 0x10025adc6f10ef1 0x22aa5bec7470eaa 0x2e4663787250de2) (w 0x54c7d78fc310c1 0x2e9e15783de82a7 0x2d3485b8ad10e9e 0x54a5d4c44f074e)))))))) (q (q (q (q (q (q (q (w 0x1d2c5c941538902 0x2f1e846818e977f 0x1ca25f2d1330d81 0x164c83f8c1d8afe) (w 0x31462cb8922989f 0xcc20c3cd71030d 0x1e2c85790471a8a 0xf7a62ac6f10e96)) (q (w 0x316e14b829b089e 0x1352639c6d3143d 0xa146994c7b8a82 0x32ce73381429907) (w 0x35c22e5c5cb17a1 0xe5c7514cb5872a 0x235c7c54cc38642 0x163430c867299ab))) (q (q (w 0xdfe1bf84aa99b7 0xdfa235ccd508d6 0x113c457437f88e6 0x2d22457cb3d08a6) (w 0xec458785ab08f2 0x2c3c46a82a49693 0xec42d58b49079e 0x1bc445742a58dba)) (q (w 0x19b42328bfa8b57 0xe5c19848af897a 0x23561758c58872f 0x77a587ce3b1339) (w 0x2044084818f0046 0x20c75f41099042 0x1c60388dba83bf 0x1c2a5a4c0b91985)))) (q (q (q (w 0x274a1b1c7af06c6 0x16342964bfb8f82 0x120e24187b498b3 0x24344aa8165162d) (w 0x1f0435a4b1792be 0x13b42e28be48d6b 0x2ea63e08ba88b8b 0x2d32060c0c106f5)) (q (w 0x2d362278c0f0f82 0x2f962aa85510d3d 0x303e23784f10ee5 0x1752661c6d312d5) (w 0x1b344a545d58216 0x192c3988a7e99ab 0x192e55e8a951866 0x235a619c4d91b01))) (q (q (w 0x11bc0e740ff81fe 0x33762ad87a8839f 0x32ca574cae911d9 0x269266fc32d0652) (w 0x1db41d64c5b98b6 0x1ee45ba43ad85c2 0xe2c3ec884a96eb 0x95c12f890c99c7)) (q (w 0x34be23789d099d7 0xc1a69cc743223d 0xad4874838f0bb2 0x22413a80110136) (w 0x17ac5a88b38871f 0x174c5c745d98ede 0x4c00e888e8ba7 0x1b644f04b8f8032))))) (q (q (q (q (w 0x5b41ff82e11a83 0x14e42be8ec49a87 0x19044c78d431322 0x177c2f285e914b6) (w 0xf0c3aa83ff0c62 0x5b43b784030782 0x351656986dc9a87 0x119477b4d439a86)) (q (w 0x283c36f86e31a86 0x29e42f58faa9a87 0x355c6a18a749aaf 0x18dc6124d43941e) (w 0x1b344f08a6d1ee6 0x299231bc9c30db2 0x370231bc6370da6 0x1ec403680eb08ea))) (q (q (w 0x2bcc55e818f0312 0x23dc47788ed1022 0x1b8c31b8a230ee6 0x1efc5078a3b0dbe) (w 0x1984803810d0c1a 0x3ae5278d43129a 0x3ac26f80731b59 0x19fc0868f6b14ea)) (q (w 0x350c4a6860d200e 0x309611b8661149e 0x24a44b7810d1e6d 0x11d44c7827104ce) (w 0x23b44088abd0f62 0x18dc511877311ee 0x309434285e714ea 0x350c4a686df0dc6)))) (q (q (q (w 0x164c3df8a0f149e 0x23bc26f8caa9253 0x288c127877301d6 0x401c53a810d0c6e) (w 0x346c83f85e70c1a 0x350c4a687bf1252 0x3ae3308a0f149e 0x176a31bc70d1ae5)) (q (w 0x3ac53c49298e7e 0x30962f38d2681d7 0x1934242886b116d 0x14ac18c831d0a4e) (w 0x84410981888633 0x418c28285e48427 0x24d43b781730b5e 0x41e4200431d8776))) (q (q (w 0x2c4c5ed803305b2 0x24d418e888f1b42 0x1d841dd876f1386 0x63c17f8aa4863b) (w 0x25bc511810d049e 0x2044214845b089e 0x2e3a17fc77311ee 0x32ca242c61f0c4a)) (q (w 0x119420482e70f7e 0x1dcc4768abd0f62 0x1dbc36f86e31386 0x3684447486b8776) (w 0x223e3b083bb02e6 0x21ae43586cf14d9 0x21ac0bd82ff111d 0xbfe242831d13c2)))))) (q (q (q (q (q (w 0x6243d882110db9 0x23dc4768811157a 0x4dc0bc898f0ee6 0x100a108c6df0dc6) (w 0x29943df86f1173e 0x11c6e0431d8daa 0x17040c4818f09be 0xf442d4861d0942)) (q (w 0x14841d788871f4e 0x2bcc3f48a3b0dc2 0x22cc445831911de 0x1b8c3d882130c9a) (w 0x14ac47b88110dbe 0x23b455e86dd0a4e 0xbfc4fc81130ee6 0x350c4a680eb14f2))) (q (q (w 0x84e3308a0f149e 0xc6617086cd14d9 0xc744f082130812 0x23b455e87b108ca) (w 0x27e408982110ee6 0x1dbc36f86e305fe 0x283c5278d43129a 0x3ae0758a79090a)) (q (w 0x29e40758f7f14e9 0x3ae5278a0f0ede 0x29d43dd876f15cd 0x29d2108ca791a8a) (w 0x18c410885e71a8a 0x3ae5078a4f01d6 0x258c3aa85f50bbd 0x11943b8876f0632)))) (q (q (q (w 0x18c436f86e30f62 0x1b74320898f02f2 0x296c3b988ed157a 0x293c6a180eb1a82) (w 0x269c53c4211941e 0xbfe3e38f5e8427 0x16ea109c21314e9 0x44c0c443199796)) (q (w 0x283c1088212863b 0x84e1668a7a8423 0x2982166c7031641 0x97c33844858f8a) (w 0x178432d85048943 0x342462e45218bbe 0x1b04202870d0bae 0x19417645278d7a))) (q (q (w 0x29f2032c6bd0d76 0x226c5ac42ed8096 0xdbc695452b901e 0x10640f581c88c3b) (w 0xaa2326c21b01e6 0x86c05e8de90ed6 0x1e240288a53170e 0x292a154c61f0d12)) (q (w 0x3dac52686e18d92 0x187c3ac81851bd2 0xaa402587bb8f12 0x21ae3698a4a8553) (w 0x14141bd80170661 0x2f42ee876b1322 0x1c8438c886b0a72 0x86c10f821d1bd2))))) (q (q (q (q (w 0x1a241548051038a 0x1e843d2834f0d0a 0x21aa10ec7890c3e 0x8745c3821f9bd2) (w 0x187c15480510f12 0x86c2ef886a843b 0x1ce439f875f0c16 0x1e241548051043a)) (q (w 0x72210ec61f0d12 0x5428242a9865a 0x106432681c90bba 0x221e5bb8504865b) (w 0xcb43d287390a7d 0x36441d88f3a865b 0x1c647a582cb190e 0x72408e87a719be))) (q (q (w 0x4dc079864d02da 0xcb43b580bd16ee 0x9e410e85ad170e 0x14e434286891bd2) (w 0x37a4435861f0f12 0x14fe028861f0f12 0x3d2c71f82990661 0x176c5bb817d0a0a)) (q (w 0x1ce437c8719017a 0x7ac08e87a50f4e 0x14e42d68b87037e 0x2e8410e86850d12) (w 0x21aa0f5c61f0f12 0xa240f5871980a2 0x37a429f821d0d12 0x187c342859f0f12)))) (q (q (q (w 0x121c39084bc9117 0x19340be81c90f4e 0x1dac05e8b7701e6 0x14e42d68b87065a) (w 0x9fc10e86850f12 0x21ac390c61f0d12 0x187c3c48de91116 0xa2229fc53f00a2)) (q (w 0x1a14344859f0e42 0x7ae0f5821d0c3e 0x1440f587bb14a5 0x70452941eb8a7e) (w 0xec485988788513 0x289c4b987219426 0x5b43d28d271686 0x1dac05e81370c9a))) (q (q (w 0xa242d68b87065a 0x14fc0f5852904f2 0x1a243c4853900a2 0x23c20f5c21d0c3e) (w 0x2e5c4c8421d8486 0x14a632588ec865b 0x187c3c485e9043d 0x63a29fc05103d6)) (q (w 0x17cc0f5464b808e 0x36c23ddc53f0ee2 0x114c639488b84e6 0x3642447c6f90f4e) (w 0x2492459c8ef13f6 0x3cdc45984dd147e 0x2522459c8f71022 0x23bc459893b14de))))))) (q (q (q (q (q (q (w 0x1e9a459cc390ee6 0x22cc21488b78df2 0x14fc5f5861f111e 0x1e2482e83311d5e) (w 0x1eec5c381c50c3e 0x305c3af85be911f 0x17944478011002e 0x2e1c3b781790386)) (q (w 0x14cc29c87bb0b5a 0x179419684088387 0x1cfc39c849302f2 0x124c201432d8e82) (w 0x1eec10d8db08f77 0x1cfc3a0860b065a 0x187c3c485390e72 0x86e0e1853f0ee2))) (q (q (w 0xcb63b881790be5 0x7ac29f81c31146 0x3e841398d74911f 0x1eec3aa860b0372) (w 0x86c19687a5111e 0x187c0f5853f0386 0x222c7d0432d8f12 0x1eb404c47bb8ee2)) (q (w 0x11a430d80cb0672 0x129c0c781e3169e 0x21dc40888210212 0x93c552877311ee) (w 0x4343dd89111436 0x25140d581b912ce 0xcb43a3876f0c16 0xd5410d87a50852)))) (q (q (q (w 0xfa4075853f0386 0x32e028861f0f12 0x243a075c3770929 0x246a084c2590486) (w 0x6ae08489810482 0x12bc6b8864d16f1 0x6c15441c3961a 0x14f40bd8e348437)) (q (w 0x1d7c27382c50086 0x106421180a90f4a 0x14cc0e48325083e 0x86c2d6876f0f12) (w 0x418471383308087 0x72622988b68153 0x3dc2f285050152 0x10c00a80f3038e))) (q (q (w 0x86c0e180438122 0x9cc143827f0126 0x2e1c30f8b4b0a72 0x17a42d687890ede) (w 0x2463e1864f03d6 0x16b43b785390085 0x26cc3c48b4b0126 0x187c0f585e9170e)) (q (w 0x10e3e18d990c9e 0x2a605c8db308f9 0x1dd41bc8aa112c5 0x179402f85050152) (w 0x71424681790466 0x2a62d6876f0a72 0x382c37c90610981 0x10c22a8f45037e))))) (q (q (q (q (w 0x193c3e18b870152 0x82c55b80a68087 0x4c4065821b08aa 0xc8c00d80111392) (w 0x187c5a585330086 0x17a42f38b870f12 0x10e3e1864f03d6 0x10a054c83d13f9)) (q (w 0x1444f840438122 0x32e39c853a8123 0x294a025c04b14a5 0x10c30f821f1e42) (w 0x10e02887c30f12 0x3c82079cb250979 0x1c0425e40f78f86 0x113c3e182bd20c2))) (q (q (w 0x3fda098d0491c32 0xeec3618fe502e6 0x121c0e641bf8ede 0x16bc0b9840301f6) (w 0x2c320e1c76f0786 0x264432985df0cfe 0x1f0c6cc876f0cf2 0x1cfc57687a2838f)) (q (w 0x101425781c70e9a 0x36643b783f50806 0x2de46b841c78f86 0x34f43d241cd895e) (w 0x1d043aa81cd0cfa 0x36643b781c70e9e 0xfdc07941c78f86 0x109c59240f38782)))) (q (q (q (w 0xfe4466421b897a 0x1e8c10d90610962 0x40a488281cb1b32 0x87e3e180f30086) (w 0x134c158803106a5 0x19fc3ca80318bb6 0x22aa154c74d0cea 0xfe415487a70dfe)) (q (w 0x1e2c59284bd20c2 0x1f0c6cc876f043e 0x1d7c455421f82f6 0x19d433f80308553) (w 0x12c41fc82a90f4e 0x1cec39f821b20c2 0x36643b780f3043e 0x1f0c88281c30396))) (q (q (w 0x71c0bd80432052 0x3e4c045830e8063 0x12dc6b882d901e7 0x24c0e3817b0062) (w 0x44146cc89b3037e 0x90407740318f86 0x451c1d288e70ee6 0x44c09b817912f2)) (q (w 0x441c4ce8bad1392 0xc400d8011002e 0xc674283e9093e 0x12c459284b70885) (w 0x1e9433f823481df 0x7343a787410cfa 0x36640bd893505be 0x15ec39441c78f86)))))) (q (q (q (q (q (w 0x1a044a785dd0437 0x1e9c31286750cfe 0x70c0e580ef15da 0x127c83e81bf0126) (w 0x3664021905503a6 0xfe401889370f86 0x72c07784bd1f26 0x71c46d87c31b32)) (q (w 0x6fc04981c3126e 0x41540e9849f20fa 0x3e4a10fc0430062 0x3bc10f8d7105b2) (w 0x236c3e18d990396 0x24c0e18937038e 0x74c24f907d037e 0xc6021803120aa))) (q (q (w 0x234a021c9b115d9 0x366402187a70d02 0xc402889b10f86 0x2dac37283d68087) (w 0xb6409b81891012 0x10a425b8d71039a 0x4345a689f10086 0x44146cc8967046e)) (q (w 0x1f0c01889b1128a 0x1b644ec403180a2 0xc407b8a5300a2 0x1f0c412404380a2) (w 0x39143af85aa81df 0x2f4207bc9e50f86 0x1b4453887c30262 0x10c077803113ca)))) (q (q (q (w 0x3bc01889e51c8a 0xc418180438086 0x444c2e58ac08263 0xc409881bf8f86) (w 0x1444d840318086 0x4c63b78aba8087 0x10a0e1cc830061 0xc601881c31a32)) (q (w 0x70e099808d0351 0x1dac2ed87510d89 0x70c68d8012838f 0x1f0c758816b02c2) (w 0x18a431285e9050a 0x6428241c38c3e 0x1b6481541cb8ae2 0x187c31281cd9c42))) (q (q (w 0x6fe0df8302843f 0x3a7207bc1e901ed 0x6fc07b42358eb2 0x87a0dfc1c301ef) (w 0x194c0e641c38b2a 0x8d42f482850d1a 0x87e30f86250f86 0x1f0c11a81c3037d)) (q (w 0x3de07b821f01ee 0x12a42278b0f0e01 0x3dc1e487611ff2 0x353c00e40f78f86) (w 0x39ec09981910a0a 0x159c2f4830f1722 0x2ecc30e83290642 0x1f0c1c684c306ee))))) (q (q (q (q (w 0x2b2a0c8c28501ee 0x1d2c35e41bf8e72 0xe3426183770c3a 0x1e820e1c2850f86) (w 0x6fc75981c319a2 0x4cc0b08fc50b5e 0x6443128f970aaa 0x2ecc30e85e90ace)) (q (w 0x1f0c1c684c306ee 0x3c520c8c28501ee 0xfb442e811916d6 0x231400f88e30762) (w 0x68c764813702c2 0x159c2f480310322 0x119426284291766 0x3dc3e1838d0986))) (q (q (w 0x3a647b14191850a 0x1f0c1c6861d0322 0x64607b85e9050a 0x16fa0e1c64f03d5) (w 0x154414b89c91b02 0x148c7cb8d710aaa 0x1f0c11a85e90c4a 0x35c459741eb850a)) (q (w 0x70c0c881eb0a82 0x17a407b82850f86 0x64639c892881ef 0x17a41428d1b01ed) (w 0xe3418340f78f86 0x87e32a817c83d7 0x1e8211ac7431b71 0x6fe11a81bf16a2)))) (q (q (q (w 0x197a154c00d02f9 0xb162ee85e10c06 0x4440c780290b81 0x22ec57988c31022) (w 0x63401281888647 0xf045928498865b 0xde61ff840506d2 0x6240c780471c19)) (q (w 0xdc18543f79d36 0x2b42185c2b90d4a 0xa426643f988a6 0x63c2e085bb008e) (w 0x5cc07d44198312 0x382220fc5af0786 0x108e58e87731e16 0x6341db804903a9))) (q (q (w 0x108c1f683f1065a 0x23dc4318dc71022 0x2b4c6f241d58ee6 0x1d243aa85da865b) (w 0x134c26a85da876f 0x108e0288a0687e3 0x2d7a221c4330099 0xac418340d381a6)) (q (w 0x12566c6888488fb 0x126629785511ef5 0x12a614c829d0d81 0x1d6c3528f43187d) (w 0x148e310854089cf 0x1ada021ce850085 0x26f229dc9cd0eb2 0xa7414c86c91eaa))))))))) (q (q (q (q (q (q (q (q (w 0x14ee00b89c90a76 0x1d6c35086f11399 0xa7414b853b1372 0x2c6a29dc9371392) (w 0xa5c2df853f8de2 0x189c2914555939a 0x1b342aa89bc8a47 0x1bc4353453b8a76)) (q (w 0x155614e82970ebe 0xec4083811b1001 0x180e0838fde8b97 0x186e08385a90b75) (w 0x26742278761161d 0x19e61d383088c9b 0xa7614e82971571 0x38da33ece691dd5))) (q (q (w 0x154c344447988f2 0x1ade0bc82aa8d1b 0x1b0e2f481671711 0x1b1608081110fb5) (w 0x4142372c07b1f9d 0xd1c68547759d2e 0x3c6a3cacf990d4e 0x2fa3d6c7410e72)) (q (w 0x2dda05fc65704da 0x193c5bb47bb8ca6 0x1d2c2ac8cdc904b 0x4a4460483d8e7a) (w 0x21c46048858242 0x1e4c1f0488b8102 0x18da3c9c7610e9e 0xd2c7b2488f89f2)))) (q (q (q (w 0x3621a0c3210682 0x9ee13d80e30aee 0x1a7a455c7c71875 0x196405e48b38de6) (w 0x130c1a38ad0916f 0x23361378d2d074a 0x234e7fb83c10661 0x1dac35d857f0bb5)) (q (w 0x15ec2bf85dc9253 0x253e4d78e468aff 0x25be3b584f919fd 0x7424d7c6951359) (w 0x98482d49b38c02 0x80c230820a9387 0x14fc8808b9c88c3 0x13643734a3b8ebe))) (q (q (w 0x2f2373c5bd0b76 0x1d6c5c140bd8c9e 0x1f562f587d494b7 0x3012537c11f01f5) (w 0x19547ce4a7b8eb2 0x2ae654582c29543 0x29ca55dc6d113cd 0x2b4e5358acb8d92)) (q (w 0x211a573c6cf14e5 0x1732423c37f1cd2 0x52454a89c11a6a 0x127620b849c8b9b) (w 0x404a4e0c05113fd 0x2bb63958c970b2e 0x27c586c59d1d0d 0x2bb413187112026))))) (q (q (q (q (w 0xf562ce83d495db 0x27c43b38c9313fd 0x5c41f84b0f9382 0x38a258dcb6102ee) (w 0x404a597c145106e 0x70c68d9119227a 0x2d361b989fc9687 0x2d3e39183950e29)) (q (w 0x1cb25a8c3a517d1 0x6e41184b4f969e 0x39542208aed0172 0xeae4ce83ab04de) (w 0x25741d5825b122d 0xe5422043ab84a2 0x30c41328aed9a2a 0x1dbc243895696b3))) (q (q (w 0xe546b8870092af 0x1c063b5888e872b 0x19ca447c6f31739 0x1dbc2f2463b8c76) (w 0x1b461e4b5f82f2 0x28ec4e74b7780e6 0xdcc6c886d90de2 0x1dcc64c8ae896f3)) (q (w 0xfda574c4810282 0x2e0e30b8c0d0c7a 0x2e2632084750f69 0x3fb21cac7c10729) (w 0x19045744aa99552 0x2b3e2978ace95d3 0x1cec3a08ad120d5 0x1f0470181870df2)))) (q (q (q (w 0x374463a4b8f97ea 0x2e5e26d8cc69723 0x2bf21b1c3630f65 0x98c35b4bd180fa) (w 0x18f42c486688d6f 0xe9c85f844097d3 0x12045704c058102 0xf0c0b98404982f)) (q (w 0x19045b64c838ede 0x325e12d8f2e96db 0x18fa56dce6b15b5 0x11bc0ca463f8b12) (w 0x2f2e5e58c18832b 0x2bcc46187e90232 0x9ac7614c999176 0x331e34a90ae9957))) (q (q (w 0xee01d855d09d1 0xd0e20b83431195 0x3bfc5f1455d860e 0x2ca2465c2b505c2) (w 0x3346664810f004e 0x33764a2810b12cd 0x28b266fc0892085 0x1cf47aa800d0102)) (q (w 0x17ac3b28c1f1836 0x1d8c34a8ed2945b 0x2f162d88bc499ff 0xb9c1ed83770811) (w 0x105c1f043778eda 0x3d46b04d0b8776 0x3c63b180f11a16 0x358207ac17318b9)))))) (q (q (q (q (q (w 0x106c2108b6701da 0x1a543b680f10eae 0xf92078c7630776 0xaf4350834f1e1e) (w 0x1a54173833116cf 0x3c400d87630776 0xeec07684049a17 0xf9268cc76d1a16)) (q (w 0x1d8c15e86a1069e 0xcc407a83769a4f 0x1af42bd8d191a4e 0x6c0788d0b135a) (w 0xeec34a876d002a 0xb047878d5c81e3 0x16cc6b140f58ec6 0x1bd429c83e50662))) (q (q (w 0xb043508c5d1e1e 0x14fa1bbc763001a 0x418446a45b3852e 0x3c48248cff116a) (w 0x235634a83bb01ea 0x134a2d9c5b31399 0xf6c14c82eb06ee 0x1a543b686bd0d76)) (q (w 0x2d9a1bbc0f10776 0xf6e3b183bb0d2a 0x1db41758d091359 0x290a4d6c3bb0d2a) (w 0x1c5c6c68b678db2 0x1f9444884d10d3e 0x3c43b18695135a 0xeec34a80f506ee)))) (q (q (q (w 0x1d8c76940f58b66 0x26b65b3889086ef 0x2d9e3b684ff1fe9 0x1344272870d0025) (w 0x1c5c6c689ac89a3 0x1344352869f0582 0xb9c1ed833118ae 0x1b046fe86bb0952)) (q (w 0x3c43b183bb0eda 0xb9e34a80f516ce 0x13940098c5721d9 0xf6c26982c10d4a) (w 0x3c43b183bb0eda 0xb9c27c869516ce 0xa7476540f181ea 0x1a540788011052e))) (q (q (w 0x216c5ec40f18ec6 0x255207ac76320c2 0x5ec6aa42e78486 0x1346028894487b7) (w 0x4012360c05113b1 0x26224d6c763057a 0x2da25ecc923048e 0x1f0c4754d098782)) (q (w 0x3d42475c273089e 0x2ffc29f4d0b8216 0x31e25ffc6f1173a 0x3c1423186bd05ba) (w 0x1d8c15b8f0f1f0e 0xd7c1f744638d2a 0x14142f0435f87da 0xfbe49a876f07ea))))) (q (q (q (q (w 0x1e5e13685ed0f2d 0x12a68cc1b70461 0x1d640c24d278eb2 0x316e3b08c5a830b) (w 0x32a23eac7670fa9 0x112c5d34ca984ea 0x20fe138883e974f 0x2ada695c26b20d1)) (q (w 0x5b42ec4ab78c52 0x20962d688248bb3 0x38ca459c75b1165 0x122c07a4d358ede) (w 0x31567f08c5481eb 0x61a5adc75f16b5 0xa6458f41878f82 0x172631485c88533))) (q (q (w 0x24a2466c2971199 0x1dac58d492989f2 0x2c7e0b48d0e9637 0xaaa687d03b2139) (w 0x1efc62742ab84c6 0x16ae3e085aa989f 0x28ea24cc55b0931 0x1f9c1bc455b8de2)) (q (w 0x12a62548e5686f3 0x149a2bac5770ae9 0x8ec04b45278eda 0x15de06485ca812f) (w 0x172e53986c714d5 0x121c8308b251ce5 0x1b1e67a82e1075a 0x1444a990311429)))) (q (q (q (w 0x254c08989fe9477 0x11841a3820a99eb 0x31bc33c4347966a 0x1a541bb82b71e9e) (w 0x1af41b380648cf3 0x19440bf40658e4e 0x1b3c4c6417f8c42 0x2b348134b3592f6)) (q (w 0x3f467a8a292102 0x29ac36a89e6959b 0x398439e8e7698df 0x161269ec76d13ae) (w 0x9e44a94d418b26 0x350e07e81130416 0x439a6a2c6cd12d9 0x1a543b19045056e))) (q (q (w 0x170c2878a149a9f 0x2e12287c01700a2 0x20e481080030912 0x23bc1f480010762) (w 0x2a5441788f710c6 0xe2d2877311da 0x29c1d4859f1ab1 0x34ac040897508c2)) (q (w 0x33d408c860d04da 0x2e142dc902501fa 0x14b42a184db09d2 0xc0ec82210f0a) (w 0x23b45798a95105e 0x342d2877311de 0x41798699008a 0x1444ca8a7907d2))))))) (q (q (q (q (q (q (w 0x346a786ab078e 0x1446a789ff0a1e 0x1b644f340a7801a 0x274407889ce83b3) (w 0x29c0ec42218db2 0x1446c940a780a2 0xd8a053c0a708c3 0x1226470852d0c86)) (q (w 0x1a8401b871b0621 0x411415b8d4f08c6 0x118e33c86950ec6 0x420a244cffd0911) (w 0x350c102803b036e 0xac16b842906aa 0x218c34c8a29182a 0x2b0c4ca826d11ee))) (q (q (w 0x2bcc2dc860d01fa 0x20cc08c897511de 0x2e14083811b0fa6 0x1b64001848909b6) (w 0x170c38f8a152072 0x29e455e80a70d2a 0x1dcc4768a95105e 0x118c4ff86ab0b4a)) (q (w 0x291423089cd03b2 0x4644ba908700a2 0xc24484db170a 0x2734355846313fe) (w 0x265436c8a4514f2 0x40e44178abd1586 0x28543b988ed152a 0x1a542e181d90e3e)))) (q (q (q (w 0x1442d280a708c2 0x28ec0e78acc8007 0x23b44ca800312a6 0x273433087731586) (w 0x170c0ec871f142a 0x14405384610d2a 0xc0288ed88007 0xae1d383028007)) (q (w 0x134c26a81311189 0x4c63208c16814f 0x73e2cc85931c59 0x41ca230c0511495) (w 0x13560c7818d028a 0x18f4735852d16ee 0x190e2c68d968a1f 0x1b43ef907314a1))) (q (q (w 0x100238fc4d500e6 0x10341f64785a0c2 0x35fc5c9440f881e 0x20be3af87c10de2) (w 0x22cc00c84fd0c6d 0x19227ec7650d2a 0x1dac16082b70bde 0x1d8c5ce8edd0d2a)) (q (w 0x19543468d168c6f 0x69c02d8aa08d1b 0x1b0c2f4826d1a42 0x144526483982ce) (w 0x9f431490c29167 0x10a410e898c9477 0x1efc55b8b710caa 0x17a44a585e714e2))))) (q (q (q (q (w 0x8760288a4d1476 0x87610e82951441 0x87480e8653156d 0x2ada10ec051149a) (w 0x144526821d0c9e 0x28ee74288b2843b 0x1d0c29782251acd 0x2bac1f94a518e9a)) (q (w 0x1154510824708ea 0x19544c68b710852 0x249c3c18a510c62 0x31210ec8b3043a) (w 0x26f45b8844913ee 0x87451d8a71155e 0x11263298d30843b 0x18a40e1821d203a))) (q (q (w 0x407210ec7bf1166 0x27de314859920fe 0x27dc3c48de90a15 0x28ec53887bf0d16) (w 0x1bc487949f78c52 0x2a862858ac11962 0x8743df89bd0d06 0x2a82341ca3b14e2)) (q (w 0x1efc34189f70cee 0x26f451d8a71043a 0xf048118330843b 0x354c1e846778ea6) (w 0x2c12341c3b107da 0x3ada4fbc11911fa 0x25d251dc5a515c6 0xa1413c8a2913ee)))) (q (q (q (w 0x2aca4fbc3b1046e 0x285452a89951a3a 0x438c84c816102ba 0x9e451481a91786) (w 0x33d44ba85ed03d2 0x1dc456380fd0232 0x642550c9e7166e 0x1b245354191910e)) (q (w 0x1dfa557c75b110f 0x2b243bf4ab3890a 0x17342e28efa9593 0x22744498863152a) (w 0x169450a8a250762 0x1ce46128a55113e 0x1d6c5358b370e7a 0x21745798fe68b8b))) (q (q (w 0x1d6c5358b37028e 0x173633085ed1592 0x29542e6889f1429 0x23f41e845cd8e7a) (w 0x27dc42e8bc316d6 0x22d423a83b1028e 0x5ac0b08995142a 0x2b242e68eb502da)) (q (w 0x29cc2e289530bda 0x1ce43308aa1155e 0x51e4f38b370e7e 0x171633085e71565) (w 0x3f9c43091431125 0x3d744a98cf50a56 0x1cf439c8661090a 0x1d6c5358771158e)))))) (q (q (q (q (q (w 0x295459b83b10b4a 0x2abc53990ab142a 0x279c4e681470b8a 0x19842428f5c828f) (w 0x17168558aca8a57 0x14ac4a98149142a 0x51c09b8c2514aa 0x279c4e6875b14d6)) (q (w 0x28542428506828f 0x19840e089530292 0x62a295ca55028e 0x442467a8a3b0a2e) (w 0x20444a986c914d6 0x29cc2d28eb71152 0x19840e0848519ee 0x14ac52a814713ce))) (q (q (w 0x29ca0a3c14719c2 0x145e0a384858da2 0x1f5c28b875b19ed 0x32141074147828e) (w 0x4dc0bc89950486 0x6e4310860a8a2f 0x173636385ca8a57 0x119423a8c771329)) (q (w 0x149e17085268d8f 0x22242e189cd0b89 0x171609b875b14d6 0x227e0a3800314f9) (w 0x29f431c8a791941 0x23fa4fbc89f14c2 0x2e144768a950a12 0x227c5308a7d0ee6)))) (q (q (q (w 0x1f4453e49f793ee 0x29f40ec889f14c2 0x2d548458ec28fa3 0x26542328261225e) (w 0x4dc4ba8b891f02 0x23fc5448f350d5a 0x23d454a8abd117e 0x298431c85c311da)) (q (w 0x29f436789e7113e 0x29cc3b989f712a6 0x3f5a356ca7d0fa2 0x24ac4768a730d62) (w 0x28542378773181e 0x298453e86390d5a 0x3b6453e46ad913e 0x1f461d384c28d63))) (q (q (w 0x382c152843f13fd 0x291425f84c30852 0x9ac3e889e7139a 0x1fa454a8abd08ca) (w 0x23b4278899510c6 0x254c3b98ac311ee 0x298453e863913ee 0xa9650a86b1113e)) (q (w 0x39fc2e680fd1681 0x185c6e5823f13fe 0x10fc78e8994887f 0x27341d3909112ea) (w 0x25d413b8c208b9b 0x1dcc4778af31832 0x1b3c53988d513fe 0xa942e689e718de))))) (q (q (q (q (w 0x16944e686ad1452 0x29f431c89f712a6 0x29f2152c89f14c2 0x10fc6be45cd83b2) (w 0x29f431c85a5132a 0x227c15287cd14c2 0x143418d443f8b9a 0x3f43f08af31176)) (q (w 0x2a2409b843f1956 0x18e42d285c311fe 0x27dc4a982a50f9a 0x227c53089750c2e) (w 0x404415a8b508637 0x9547618995125e 0x27fc07e8237047e 0x22e460c87e1181a))) (q (q (w 0xc6c4508a9515e6 0x18e42d285c312ea 0xa943e685cd14c2 0xc6e4fb8953113e) (w 0x172a21fcd3714f9 0xb8c6028d7d205e 0x438c45a830f05be 0x4dc7e98ec3023e)) (q (w 0xc6c13b843f1512 0xa943e685cd074e 0x29842e189cd0c72 0x27dc4a98a7d113e) (w 0x2af436387b2854b 0x2c2c44983af0e66 0xf0c349431b8b7a 0x2a7c13080f903a2)))) (q (q (q (w 0x3f408c8975068e 0x14cc2ac878f0636 0x10419285f109d2 0x3b747db84d9053e) (w 0x239438b87791dc2 0x18e42d285c31a4a 0xa94773875b093e 0x27fc34a889f14c2)) (q (w 0x2aec5398a6b01e2 0x3e64f386d7142a 0x28a436b88ab14d5 0xa9450a876901f2) (w 0x17dc7c040f993ce 0x2af47e38af711fe 0x11bc4708a97152a 0x144460488fe8637))) (q (q (w 0x84c57b830110c2 0x10ac21890351c7a 0x41c08d87db079e 0x1c18d88511076) (w 0x18e42d283b11852 0x84c17e84a48427 0x1c237831b10de 0x18e42d283b11852)) (q (w 0x1f1c60f84848427 0x291453c82131452 0x29ac3ad889f14c2 0x29aa109c9ff054a) (w 0xa943e38889188a 0xd1a17ec9e7090a 0x13642738a5b024a 0x1a542dd85bd0c1a)))))))) (q (q (q (q (q (q (w 0x9843688a730546 0x39f44a9814d12ea 0xbf451490d7155a 0xf1c61489950426) (w 0x291453c89ff0762 0x18e44f382a50b4a 0x29ac07c889f14c2 0x6dc35f414d9112)) (q (w 0x3cd4820897518f2 0x21dc45f84e9032a 0x3b7448489070082 0x1c5c3da83311dc2) (w 0x307c381870f06ee 0x18e44e68ee70d2a 0x35f4561846f0eb6 0x435c4a983e921aa))) (q (q (w 0x1214152889f14c2 0x1f1c6228484832b 0x29ac0a681951452 0x3e44f382a51112) (w 0x53662e8e4681f3 0x65644f863914c1 0x13b409787031f01 0x298454a8abd1856)) (q (w 0x25d20cac195113e 0x3f409382139cfa 0x84a151c89f14c2 0x227c53080fd023e) (w 0x26541e38a148427 0x84c0cf815d02be 0x15bc577415d92a6 0x38c36481370b0e)))) (q (q (q (w 0xf401c8a6b033e 0x18e452280210572 0xea4188889f14c2 0x8607c89530112) (w 0x28545398b7f1829 0x8445a82df05c6 0x22466f82cb02ba 0x28a44a980f90b4a)) (q (w 0x298415286390f8e 0x413c2444021913e 0x23fc53f84ef0a12 0x2bcc54a8abd172e) (w 0x164433888bb1172 0x5540aec6390b4a 0x29845228a79155a 0x2b743384213913e))) (q (q (w 0x27348558f7714e6 0x227c53085a50b86 0x23ea17ec0f9054a 0x4dc0b289951eee) (w 0x24bc1098a1505fa 0x1f1c51486390042 0xa944a9889f14c2 0x3d7c24a8ad28043)) (q (w 0x84e15280f90b86 0x22ec47f850d0cd5 0x18e44498af3152a 0x144c57d88fe85fb) (w 0x169417e85b90a12 0x55402a42fd8c72 0x337c05680070596 0x3ddc453852d0b7a))))) (q (q (q (q (w 0x161c2c485190a26 0x16945228a79199e 0x285417e86150c1e 0x3e401086390426) (w 0x229444f8a6112a6 0x3de2003c8a115e6 0x1c27984ef0a12 0x291453c88a115e6)) (q (w 0xbf430a860f0b4a 0x29ba003c89f14c2 0x28b417188b5036a 0x307c622873f0e82) (w 0x4dc6be8a731fa6 0x25d40038a8914fe 0x18e410982fd0c2e 0x1dfc44f8a610b4a))) (q (q (w 0x254c15280f90042 0x23ec0a8815c800f 0x28a44978f77132a 0x25d413b827504c2) (w 0x291453c82fd0c2e 0x254c003889f14c2 0xc443e388cc800f 0x26544978089074a)) (q (w 0x95c11f82551452 0xa9407c8953000e 0x3c9a010c89f14c2 0x4dc5564055a11e) (w 0xb8445a8a15225e 0x92c4ca86eb05c6 0x97c497895301f2 0x25d4003889f14c2)))) (q (q (q (w 0x305450a40ad8042 0xacc43190111822 0x29fc53588a90572 0x18e40568a730d92) (w 0xa944a985a5139a 0x1c125899501f2 0xc44165889f14c2 0x24bc0448cdf0752)) (q (w 0x298407c895304be 0x24ba056c007113e 0x265430e824919be 0x1f1c1d38055228a) (w 0x29844e680ad1452 0xa9407c8953113e 0x844ba8007046e 0x131430e8440800f))) (q (q (w 0x119c7c24021861e 0x44c2d281491546 0x17145ee405584ba 0x28543b48639154e) (w 0x291453c825d00aa 0xa9444f8a610b86 0x15600381130302 0x15451487c71885)) (q (w 0x227c2e180070302 0x170c79f4007854a 0x221a056c89f00ab 0x1f1c3b28a732212) (w 0x1c1528b0f1ce2 0x654539415181f2 0x19c418286c91172 0x3ddc1f18a6b04be)))))) (q (q (q (q (w 0x4841df8135125e 0x11bc4a990e30112 0x18e40a88a2921ae 0x1c59b80f9161e) (w 0x55644f8a61054a 0x17c40cb819b1ab5 0x55450a87691672 0x2cdc58781510b86)) (q (w 0x55644f82a5000e 0x1c59b80ad1671 0x57c59140ad854a 0xa8c1f48d0f0c92) (w 0x28a43b480ad12a6 0x2cdc07c8b0f02a2 0x254a056c2a5000e 0x2b450a90d70546))) (q (q (w 0x29841528007161e 0x2b60a88a29113e 0x42f45e482b715a5 0x185c12b82fc82bb) (w 0x2b40ae8e7712ea 0x2cdc0a88a2902aa 0xa9407c8007161e 0x22d2003c89f14c2)) (q (w 0x44a2056c16b02c2 0x5461dd81290242 0x27346c984631db1 0x5763ea8a7c82ab) (w 0x5560038a5502aa 0x16ec2d385a91f51 0xeec5d541958b82 0x5740aa81d8832f)))) (q (q (q (w 0x11aa0aac00714aa 0x2c9423e415d8fb6 0x2a0a0ecc48720c2 0xe8c1cb421380f6) (w 0xa8e3ad8ce084ab 0x348a0c8c73f0321 0x190475d42a58ece 0x14b217ec4750496)) (q (w 0x170c2f843018e3e 0x219446f83628637 0x2a658780a8868f 0xd8e5878d9113f9) (w 0xd8a1cbc09d19a5 0x1d7c4ff43638d32 0xf0c20484210eae 0x238c19885af02e6))) (q (w 0xebe4ce82b90566 0x27fa1e3c7410ced 0x2485a83af0a7e 0xb841b189f50d2a) (w 0x264e089f10eda 0x2c3c4fe83e90441 0x273c36a800913ea 0x2658789fd0012)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,15100485719),(2,11806208975238779346969),(3,2064471),(4,127005875404852),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(16,633883637278926217959999512712),(21,125357279027321),(24,139103321989303),(29,1613965),(33,139104932864163),(37,139104865665144),(38,436884902009806879),(40,2072663),(41,126456051998774),(42,123159865647129),(50,609138439122577824249869156520),(53,10330361342607443001351),(56,10330361346456203501573),(72,139102583685172),(73,98966516727957),(75,386578382959305066761281567924922548912145),(81,544953148775776276),(83,534855082711522775972787028022),(84,12080971828),(86,1135025313866244228),(87,1026913084621398046),(89,139104933036261),(94,9076811514592278274198),(95,8301967165713808564359),(96,71938724074897649618436255),(98,126459139391609),(100,548888),(101,134702926586022),(105,616568497541970713639300284513),(110,62870636581021727692275848),(117,1076465876877131958),(119,1139547610023649473),(120,127008962437301),(121,6494015113552454615174),(122,8449478085502700003490),(123,1139534415212847257),(124,16912810071),(127,2150098845719558013830939430526982),(132,711647910324084761),(139,3800452653286959759407),(142,1153060608063275196),(151,130857387475110),(152,4058720589364112654367),(154,1031423831812808851),(158,1035951070872805472),(161,77380587498728999716487330),(163,16913473761),(166,609136323133382044984095867014),(168,74356280534699279129976981),(169,3209981195944106106905),(170,16912916633),(171,2150098845719558045365482402496518),(174,435579043268545366038795617218795034165252),(191,9445746396065931976861),(193,129661205300313452152299541),(194,139104932913368),(195,9335151500565344010402),(200,74357977846845786507894990),(202,12544263402265765904390),(203,968374537346662550),(204,9113668956897898930329),(208,1121499673456427156),(213,864777999537676313),(222,66196437058138960729112723),(223,633901773380059439514267467926),(224,16711950489),(225,9445872500154771898583),(227,71939609662750368669941926),(228,1153060607593291949),(229,1035947775090065607),(230,626472621581248774655329271976),(231,1026944424730042468),(234,20106723535092572172617941517043179542),(235,77379554490089513927573649),(236,477902588124312915239213531269),(238,1026913084487180316),(239,6198795139783477764136),(244,136904298733721),(245,7121231435306550722696),(250,1121520014555783321),(260,756690509506084885),(263,1441187618107940889),(264,7181353014),(265,29319919527894322736472084),(266,19647332235247982129446937),(269,9445795929614452318384),(270,1139537164662710374),(271,557140423225784329681402740870),(272,8523427178735578038324),(273,557121078272726585324201902213),(274,1130525566757953671),(282,1130522268155822230),(298,102266460979345),(317,62569032400989367489888392),(321,9445746397715736240273),(324,1013427574171172950),(326,139104932896956),(327,216060880781411),(328,136354743648359),(329,22817562677),(330,139101979811997),(332,9445872482559699771552),(334,134155788198051),(336,1026900988382969977),(337,136904567431383),(338,136904567357655),(340,6715326495144419672197),(341,549700692145365843257385468049),(342,10773348923201055662084),(349,99517413433477),(353,810742502202318980),(354,609134207144267341509550129302),(355,549703412597462412191520178318),(356,1026919682631049348),(358,8817967041336427544608),(363,10847144907794660253702),(371,5829873724570430832665),(374,16643981399),(375,1035923583082487942),(376,1035927981732978822),(378,1139536614907412668),(379,9150598493085333971064),(382,549492487027695647),(383,136904567169207),(384,5679337159514505195038023350485017),(385,15302197369),(389,73752924623188422783451269),(396,12545173129389287055380),(397,123159866179671),(398,1261037034869563414),(399,32038895677780574146494492),(401,1589821248144351237),(403,9335151509363719110844),(405,210014103412795),(406,1396182408629723183),(407,15089914069593136472110),(408,102266259734690),(413,11806353092076122857501),(416,140752924811429),(417,105016045478050),(419,7748182558004821513701483487002690),(422,4464548962834684518420),(431,767611684168060962188527058950),(434,125359358738473),(437,557135889458790364289495687303),(441,126455917781044),(443,125909249466541),(444,74355690211860725858812054),(447,1441187618040913952),(448,14610298719827592028177),(451,9335079443514820132892),(455,6678482549341814923397),(458,1139536612759576738),(459,7674624745370176069774),(461,6383334645262242160775),(469,42539799037951604385888415421611384857),(470,1040435979809628329),(475,999917878962077875),(476,626465670110148971608518500514),(483,8449433042908752453794),(486,1866130252360779871084523250941964),(490,1153060606586519697),(493,1040449723704950919),(494,103366241058964),(499,77380587377131808972079252),(503,534855084482648918173072826518),(504,609133602681357510002217107588),(505,1441187618913255455),(506,1040432131183288470),(507,6896712543703828633560620225208340),(508,9334921801041160978591),(510,1121527164602957921),(511,104465886920854),(515,2892057),(519,1396149423549374486),(521,1270082716897075218),(522,124826092160020613624643610),(524,6896712543703496529115799158464532),(527,968374535534575763),(529,139102583701558),(530,9076770979996205965462),(541,1139511323186667673),(544,869298643609600157),(545,436884901539864605),(548,9445746396616225120463),(555,1031424932129906845),(559,7084410015749225414812),(560,139103523487844),(568,14905446628856175190060),(571,9039904516195933970589),(572,210014103363639),(577,1720435537103675423),(578,16913317929),(587,105565935550622),(588,1035940627458949294),(589,126456723087424),(590,860291444891828382),(592,12986944728737795022865),(593,69822218365786218780942486),(596,633901773749102415626188144828),(611,6936791010669057196179),(612,139100368904339),(613,93091826302137192954470420),(614,3911083585281550499844),(615,8120721461),(616,139102583455768),(617,896305396087570564),(618,123622995529544924586516488),(619,124804368744580),(628,13691822212),(629,15302434948),(632,13909885416423077429303),(634,125359358795872),(635,12027736550504854511622),(638,9187519006129992007815),(640,126458200178887),(641,139103590449189),(642,126457663250566),(643,140754200461495),(645,15436906617),(647,381133865190024196579606932838417726382098),(651,623986766314824355126077235220),(654,544953148775776264),(656,609136020532996765649718132870),(657,1013431426018992285),(659,8523413694878892572841),(660,1697913690206511135),(661,75566165760667020611018909),(662,15053020595190753755202),(664,923326993851793540),(666,2150175606465101724100679696818222),(667,932334193106534532),(669,1335320),(670,986377388634980484),(671,139103724937380),(672,119860593524899),(675,125354527105048),(677,549700692145365843807275499662),(679,126034501605920164077404172),(682,139103590449315),(685,1139537714687344809),(686,57733181517058012800630920),(691,9335065917328211648672),(692,2150170653798360943369593620054020),(694,10330469431197724491796),(698,34730280319139297086324912641604313245),(699,6287759921559154501413065342492678),(703,1076479072627450006),(720,28412155107918484695408660),(725,9335151505514958430376),(729,15504023715),(730,1153060608197230779),(731,2029313002488157380616),(735,15302156409),(739,125359359328352),(740,9335151503314122981533),(743,1445708811263516697),(745,977399330800853158),(746,53175367506875337320618076055888175129),(748,1121514518004293785),(750,999917878962077846),(753,227056533880894),(759,14027366532),(764,12986944727088527310875),(766,968378385771675798),(769,1787965339506745350),(770,1004404982089474194),(771,136354878259320),(772,126455112310824),(776,1585320401255530525),(777,71635791567149200395419796),(781,186923151171603),(790,4259781443474712086255924619149459),(794,1585320401255530527),(795,71939794170730649237242037),(797,29319845686869884097708052),(799,1585320400450224159),(801,193520556679200),(802,77378373745326066140283042),(803,136350717116517),(804,9002835366219214913669),(805,10330320810210863775751),(806,139101174259764),(814,9076897086833086128283),(823,2629943),(828,1040457420957458601),(830,262472608284849956900842233900),(833,6288309625574591244827885333299220),(835,8302025743848535490655),(838,77379554463065167250063519),(841,9224493560170953719986),(843,15436906723),(846,626471413061253009003425054877),(849,129757741613220),(852,3456759802112509794809503356636015011421011972),(855,58337607564905675761115289),(857,633901771793472780796741034008),(858,1139540462057037993),(859,549710363957796167558068674705),(863,7564052382712339865754),(864,139102583586856),(865,1013428126947205273),(866,1823994134646661126),(869,1026904284836732952),(878,25636462686),(880,125358687707222),(882,1261037035473543190),(883,841892323448041415722456752148),(884,11806353092076257017881),(887,10293760624173689438274),(893,29319919527907518419558425),(896,127008962699471),(901,1648378493358686254),(906,131407076245678),(908,139103523487865),(911,15090697696477651927065),(912,74960115971417532077940758),(919,1035953273654157408),(923,124807321936022),(954,74357387384380798763606178),(955,1139547607808778304),(957,9482725463602797232292),(959,17181909208),(960,274854729019115366590001463342),(962,74356059173768746019111074),(963,945818230016512951721115615260),(969,1157564209300938900),(970,4949474988141426546028659145416852),(971,9187491959239500570760),(973,702645111263600673),(979,1153060608667254972),(981,1387141674136125465),(982,1103482525362364551),(989,74357239914028594649227399),(996,968378385771577497),(999,1751936540138848260),(1001,1769950938648330244),(1002,136903627546777),(1003,16913301545),(1004,1751958533056086060),(1005,1823994134176776196),(1006,3318039),(1007,1842008532686258180),(1008,1531277205123080212),(1009,77380587606836831250038941),(1010,69822218352273219801628804),(1011,135252212474006),(1012,3547445),(1013,3394570222325865824276),(1014,1769972931565568044),(1017,515041393876433066745964642444),(1018,1153060607593439420),(1019,3547409),(1020,7969961813278951940243),(1021,1441187618913247257),(1023,1441187618913443888),(1024,421964425521710937570674693505602948218884),(1025,1153060608666992819),(1026,3350807),(1029,3449113),(1031,3514649),(1032,3547417),(1035,3350811),(1037,29319402748837683754336268),(1039,3514653),(1040,3547421),(1041,77380587377125211902304409),(1042,9076811514592278274183),(1043,544971292596756509),(1044,3547423),(1046,1396146124611641369),(1047,9335083933376794034340),(1048,3186983),(1050,3252519),(1051,252559716987521837668862312452),(1052,8302003220349753483417),(1054,1139535514053419196),(1055,8301967182756440096913),(1056,14499618272979467206722),(1057,1783483730447679532),(1058,14794766178158820032578),(1059,435579043897374346502137561992874783219744),(1060,1842030525603495980),(1065,1878038431565905940),(1066,3449141),(1068,51177427936563469212387987540404125700),(1069,869298644079460514),(1071,3449143),(1073,3547447),(1074,14942340130748496445506),(1077,125358687854678),(1078,139104932896988),(1083,3547457),(1084,1396151622304178198),(1086,1396198901304148006),(1087,77379960255354305398439967),(1088,3481929),(1089,3514697),(1090,7896021699202881994838),(1091,16913301607),(1092,16912810085),(1093,7895967656007152246870),(1094,136904567357623),(1095,1099005318041018564),(1096,756685010740740136),(1098,819740900598718518),(1099,3449173),(1100,633901773675207332047424340128),(1101,3514709),(1105,1107986125795221654),(1109,136905708314817),(1110,1026900988382969956),(1111,5192774760215999110610611526664224),(1112,981897982156210240),(1113,139103657705574),(1114,138548264091780),(1115,9076784491345179041942),(1118,544988887534764064),(1119,3514721),(1120,963850593599782998),(1122,819735405523927094),(1123,1035908187637710950),(1124,3416421),(1125,9187518980838741319813),(1126,9445602253387179745425),(1129,74356059173766546995822742),(1131,14905446628856040898589),(1132,136354475606112),(1133,684627416702812184),(1134,1008886589873487968),(1139,657604719426961424),(1140,1121499673590669445),(1141,9335065917328211591327),(1144,544971293066526751),(1145,1153052361591742640),(1148,8523265057398753345686),(1150,1134992872366907445),(1152,77380587539282836839481501),(1160,9335178524913699397813),(1161,1026915284316102793),(1166,14905446626656480772125),(1167,73752887527039391577047177),(1172,8523413694331284504783),(1173,1697908740726382630),(1178,968374537145360519),(1184,1139536611954204808),(1185,1117012568181407864),(1191,74357461319984127709347991),(1195,7932969249239809179798),(1201,7932955736241568268438),(1202,1387141674538803220),(1207,8523409190731657134287),(1208,135802303979684),(1211,9187514495383337353363),(1217,972885831676248197),(1218,711649014467035166),(1224,126457663250599),(1227,1013429776952918153),(1229,77380587620352029118341288),(1231,77380587534779238151790760),(1233,495449289687171103),(1235,16980582583),(1236,1153058409308528856),(1237,1153058408234393753),(1238,9335083949869669720237),(1239,1040457421293019302),(1241,995397782834733202),(1243,436893148883689497),(1245,77380587633839737786450082),(1247,1031424932129742981),(1249,8191345248066774179987),(1250,1441249191900143648),(1251,436900845062430745),(1253,15053020599040051101762),(1259,1040455772025577641),(1265,13691822229),(1271,96725429056282854917668884),(1277,1878038432035807257),(1281,9335178535360133562461),(1282,5192923325413826708133835431026844),(1288,8523409190178344132761),(1291,139103590695108),(1292,1153052361860325581),(1298,186923755388948),(1303,7969961814377993674887),(1304,1396163716932083743),(1306,1031423831812767891),(1308,1031424932129833108),(1310,1008928926910234782),(1311,9335065933273747415185),(1313,1116972980930379896),(1315,139104932913345),(1320,9261301474976778084557),(1325,1121523316177797284),(1326,1396149973305188390),(1331,1338760365869130634451910846971913),(1339,56494056015488096577583333567956566020),(1341,139104663568484),(1344,9003042556543501901988),(1346,1107989974220185750),(1347,846776247090651269),(1349,6383316631413488566420),(1350,210013029818430),(1351,74357940741665912788271252),(1352,1387141674270367769),(1353,136350717411356),(1355,3383607),(1356,2547993),(1357,18740379584583234373206036),(1358,2287643992258695602198),(1359,7564052382712138514580),(1362,544971293066657824),(1364,115463853249954483406299158),(1365,1589822349669490710),(1368,1396149973036736534),(1370,864796143829500051),(1371,1139534415682314385),(1372,445709195115306919975552450692),(1374,3383679),(1375,819741999438700567),(1376,15436415097),(1377,5838921759),(1378,130304208306228),(1379,16443154552),(1381,16913317989),(1383,123160269267102),(1384,869299742987010207),(1385,16913318116),(1386,626464157218677831915835392145),(1387,9150310206077084893214),(1388,2531613),(1389,980554900497293899663631712285),(1391,53332421361696),(1392,4058720597062372016160),(1394,8191327264457945718919),(1395,138553901129769),(1396,544988884917018649),(1398,77378373695774924293267613),(1400,7932964725840985636894),(1401,3416405),(1402,3726679203736405557328),(1403,1396146124611772457),(1404,8302007728900203028615),(1406,62870046294216368882516103),(1407,194071185047614),(1408,9150346253019401756792),(1409,1445708813008764960),(1410,19647332235247982129446932),(1411,11400380605617169367072),(1412,227805752716839498075793948684),(1414,7563953288127307718796),(1415,16711581748),(1416,3579082725450399875092),(1417,9334876759545986842757),(1418,1720442134173589559),(1419,418470887030793752442518601744),(1420,2531449),(1421,69823657410009289765150852),(1422,544971293200875552),(1423,7969961814378463568007),(1424,4058707070319363227680),(1426,869296994543542434),(1427,11363649242107861958661),(1428,544965795038658580),(1429,1441187618577842208),(1430,1878056573977665561),(1431,3456754351945318668136057155427783325559963652),(1432,67101249760377172994998414),(1433,1387138925356941332),(1434,1035920283876139038),(1435,16712114228),(1436,136905573990583),(1437,210014103388211),(1438,1153060608197492924),(1439,262470492037476332793191841836),(1441,633901772974213054942042914868),(1442,11363649242107862032389),(1443,1098981675319402643),(1444,62871669679760696973426833),(1445,9445872513898734166197),(1446,136354878357556),(1447,9445795941709147390145),(1449,9334921796641302503577),(1450,855784545856987271),(1451,59848580340445931772117127),(1452,1153027618351866013),(1453,9335092958717722132648),(1454,1396146124410314774),(1455,8191322758108935544991),(1456,69823657410009289765077124),(1457,9150310226421875671070),(1458,6198831172421740118044),(1459,1040455773166428295),(1460,105015844151461),(1461,3416373),(1462,1585320401322631193),(1463,1153060607593390268),(1465,2793781),(1466,141304223694912),(1467,1787965337627672585),(1468,1139522867991355444),(1469,29319919473864321951539220),(1470,116011228913830),(1472,869296994006646920),(1473,58492928527080002236423563981728456724),(1475,1139534415481462938),(1476,1720435537305149471),(1477,210013231210558),(1478,1153060608801546448),(1479,76472675527308123969937565),(1480,980554900497293900763814707232),(1481,1153060609606852796),(1482,77380587521269540660576461),(1483,186923486953549),(1484,1878038432035807252),(1485,1040428282288341127),(1486,1099008066954502340),(1487,1153060608667254963),(1488,9224371956933029240979),(1489,14094352912690812010558),(1490,1153052360450777257),(1491,9002880402216092803241),(1492,76473560971027510788898975),(1494,118208439959606),(1495,1139511323186667668),(1496,106114214838408),(1497,9445872482559699689625),(1498,2398346975799809458208),(1499,633893310161393813069164175510),(1500,2398346975800010735636),(1501,8191327264457945768071),(1502,1396151622304153638),(1503,1153060608197550268),(1504,1441240395807178812),(1506,74357940935341589365407891),(1507,18135842811238431282331656),(1508,127005338443912),(1509,102770058298475037694599188),(1510,711652310518341665),(1511,76473007717336732327542916),(1512,62870046294220767264604295),(1513,1441205211434975263),(1514,3137847),(1515,8523395679381877997718),(1516,8264852992934283845665),(1517,1139514621721690274),(1519,1153060607526084765),(1520,1387141674270367780),(1521,1121496924677243028),(1522,1099004218328096973),(1523,136904701050904),(1524,193520556802127),(1525,1139531116677685405),(1526,1139536614974398628),(1527,76473634987712128386293907),(1528,136904701575349),(1529,1396149973036736550),(1530,1139514621251829917),(1531,68009715161149554038136982),(1532,129757741613093),(1533,1157564203729944616),(1534,549703412597448901392638066830),(1535,1139544861647347933),(1536,102768140539723291105574980),(1537,75566866777478066511241399),(1539,16980582629),(1541,9445872502354264948909),(1542,1585320401456857117),(1545,1139511323186667653),(1546,1396151622304178214),(1548,1531277205123276829),(1549,140754200477877),(1550,9445795937860856701104),(1551,140754200461543),(1553,92369178107928),(1554,16711950551),(1555,11806353092075787255839),(1558,614065412020169065424476348447),(1559,1950076232515354632),(1560,9445602257235269116061),(1561,77380587570812985120424005),(1562,186923755470868),(1563,186923755470930),(1564,98966516727829),(1565,140754200477925),(1566,1787965337157812228),(1567,1121526064957112516),(1568,1873515038850056200),(1570,140754200355045),(1571,16980582615),(1572,1153027620096827559),(1573,1697907640610619412),(1574,1387144423049437213),(1575,76473265967258962538922144),(1576,1008921229388414992),(1577,117658348167263),(1578,9445872514449094074537),(1579,74357940935341591244529842),(1580,123314344747334449559617602),(1581,139100368953408),(1582,117661570228358),(1583,10330424401798990340103),(1584,1116978477548707933),(1585,125354929758238),(1586,186926976696388),(1587,1098981675453816996),(1588,869295345141883030),(1589,1121530463137751193),(1590,1445673074249859080),(1592,1387138925356941337),(1593,125357211459648),(1594,14610298737421724516418),(1596,851279847053607069),(1597,65894242622850078675615876),(1598,1261083214357930004),(1599,3579028675655385718804),(1600,2531609),(1601,118209782268051),(1603,125356540370998),(1604,1098977826827509908),(1605,16980582631),(1606,1387137825643986969),(1607,247727118711250969),(1608,66526292525078),(1609,16980582646),(1610,3579091722751566913556),(1611,1261061223655587857),(1612,1589823998802698269),(1613,126454038077464),(1614,10330613566177009647636),(1615,7563957791726800871560),(1617,1860038327513047078),(1618,1860038327513047062),(1619,436879403981725721),(1620,8117414155484079988869),(1622,92368640614409),(1623,29319845686869884097691656),(1625,9445872497403442348194),(1626,1139516821281841314),(1627,139104933036248),(1628,1139536611954204825),(1629,864776896871931929),(1630,1139547608681193629),(1631,1396146124611698710),(1632,18740379517029239962648584),(1633,125354795540508),(1634,1261030437799796758),(1635,1139537714687090857),(1636,10330415389651463372805),(1637,9076770979996205498463),(1638,62870636653085369849487502),(1640,84629271732816998652125189),(1642,126454038732824),(1643,1261030437799796756),(1644,125358687567913),(1645,1585320400316006429),(1646,7895909108658213396501),(1648,136905574064343),(1649,32038674262801896899411984),(1650,16913301672),(1651,113260906135695),(1652,138548934877277),(1653,702640713217089569),(1654,8523404687681248616600),(1655,819740904289386517),(1656,702645114888167556),(1657,63777589254200074196631684),(1658,138550545940501),(1659,136905574113505),(1660,105565935476894),(1661,1121523316177813670),(1662,1121520016703365301),(1663,127008962420909),(1664,9076811514592278274246),(1665,972895730301067411),(1666,9150553435095270719608),(1667,9003038032051945513128),(1668,860288146155643045),(1669,10330415388002196004872),(1670,33551491928950896100589612),(1671,9076897063191639670932),(1672,972869339471618183),(1673,77378373722804218773110941),(1674,9445602263832338890911),(1675,77379554463065167451390111),(1676,67102393593621030745907342),(1677,9445746394417134690464),(1679,1387141674136125469),(1682,136904701681880),(1683,139104664338552),(1684,1139510222534189209),(1686,9445602263832338882705),(1687,819747495520755752),(1689,1139516820879065248),(1690,7932955736241568268447),(1692,9335183031809378451618),(1693,75564874335441879278280861),(1694,69822771817656272775520404),(1695,103366240837765),(1696,8781663611061588770958),(1698,126454307168284),(1699,1108012517093875847),(1700,124807187701924),(1701,124806717800596),(1702,11806353092076257116189),(1704,1040457422433992870),(1706,1040432131183132807),(1709,74357940782199410422628500),(1710,1031423832416747653),(1711,76473819180408546650243222),(1712,1040435979809628310),(1716,9335151509363249086587),(1717,6494006103054195196039),(1718,9335065917327406284959),(1719,85772108734599),(1720,1139516821281816738),(1724,544971292261220383),(1725,1950094376940470304),(1727,9261364533069014925476),(1729,762659319474222659128772468740),(1730,16913301573),(1732,1121499673590669476),(1733,1121500773102297238),(1735,8449478080004806123673),(1736,125356406153268),(1737,16913301625),(1742,532369531816794499237045960839),(1743,7047444454062500708488),(1744,1098981675319574661),(1746,227799103071384259407772860436),(1747,1531279404817424409),(1748,75566940623003356736667826),(1749,154487558275092),(1750,3394507171931082620936),(1751,436886549196644360),(1753,869296994543485073),(1754,14647012062339038109700),(1755,869291495843684413),(1758,968373436358566035),(1759,9150454357554480742416),(1760,212945636025492529259076435972),(1761,1585320400316006417),(1763,1396149973036507155),(1764,968380035039142047),(1766,186923487027268),(1767,1026918033095172228),(1768,193520556793888),(1769,1261025489930362899),(1770,3579091739246321729556),(1771,36890559731357079220254543251032359048),(1773,32038784983802034472189980),(1774,725166955476254736),(1775,1720435537305067551),(1776,262474118076930293647676858374),(1777,9150589481488032718968),(1778,1720545485649223727),(1780,1139548160047980764),(1781,210013029621791),(1782,119996218070693340481052697),(1784,869283249304879120),(1785,262470492037476332793527459884),(1786,3137817),(1787,633901773380108966464039813282),(1788,1153051260939264175),(1789,210014908588079),(1791,210013029539887),(1792,711647912471830561),(1793,1139540462862344349),(1794,1139542110049312935),(1795,1135025315879510148),(1797,106115355779234),(1799,106115557138460),(1800,1139516820879220884),(1802,1753254225954763819422961832527388271059811970501207703556),(1804,1139516820879220900),(1805,141299458506806),(1806,626471413061253001856599474333),(1808,9335169517714511872120),(1809,14094897806459651350560),(1810,108312969494662),(1812,1396149423549374502),(1813,1585320401322639391),(1814,1026940575633997924),(1815,18135842874288826065534996),(1816,1603340847750594596),(1820,1040449725315408017),(1822,14905446628855839596585),(1823,127008761110703),(1824,981902380337037398),(1826,136354743648297),(1827,74357461319984127709347974),(1829,19647332235236435579551764),(1830,9335169515514481582200),(1831,9335151509363249086651),(1832,9150553435095270621214),(1838,6288235297788053268561628361850898),(1839,138549069095007),(1840,1108012515215138985),(1841,8032705744873831698109764559454240),(1844,14942340134597927993410),(1845,14610298741271156064322),(1847,1585320401457225760),(1848,136905708019893),(1850,29319919473846178935898120),(1851,9002826355171669549204),(1853,98966516703367),(1856,968389929234120836),(1857,66498484090639526938181777),(1858,139104932864215),(1859,7674633752569565028492),(1860,8412530502476195242009),(1861,7895918079571503816727),(1862,11437274089915626545177),(1863,1477290084553752584),(1864,11437445232199360462895),(1865,10330541510782464761876),(1866,7674638256168252850309),(1867,74356059200793093166407842),(1869,1531279404817391621),(1871,16711876801),(1872,1585320401456799761),(1874,1585320401457127453),(1876,1585320401456848913),(1879,1153060609606852828),(1884,1153047412648550576),(1885,4501442454832206561312),(1888,3579091722753043333149),(1889,74961665921310322167300244),(1891,1441256888481579040),(1892,972865490711117959),(1894,9334921799940239065116),(1896,76473782561666368001245357),(1899,6198813158030546354216),(1900,16913318009),(1902,1099008066954502308),(1903,5903665252851260727429),(1904,1121526065091354820),(1905,52896666541324006669254792),(1906,6678478045741919027240),(1907,1121527164602982497),(1908,8302034750497363517593),(1909,1819512527936544812),(1910,10810269458237556883522),(1911,125359358943328),(1913,8264843959344669401113),(1914,1031423832416821381),(1916,549495783079452719),(1918,9445872506202622533789),(1920,139103322087600),(1921,9445795929614452129967),(1923,126458870571104),(1924,9335065933273747423377),(1926,711654512695975969),(1927,1099004218327728277),(1928,9445746381771072995481),(1930,1387141674270367764),(1931,1396151622304153622),(1932,3394507171931082637332),(1935,436886549196644374),(1937,9445746397714998100125),(1938,1531277204183556121),(1940,1697874653382606856),(1941,544953148775759880),(1942,1139536614974202029),(1944,999917878961578119),(1945,73753182891143742128267432),(1947,1261043631469527057),(1952,1585320401322909713),(1955,9076798001593970114583),(1956,9335047910077265846336),(1961,1878068121400205362),(1963,6752269527285920596103),(1964,1387141674538803225),(1965,13691822245),(1969,7969754636150751002757),(1971,10330469432297236119560),(1972,1139548159779184797),(1973,139104932790487),(1976,9150292209824074612856),(1982,130855843766437),(1987,135805055443108),(1988,9335047910074916995096),(1990,999917878961954963),(1991,1153060608197394608),(1992,633901773675279406684966453404),(1993,96768366002309),(1994,247727118644125721),(1998,549710667369995814319500083332),(2000,864795044384989340),(2001,1040455773166313607),(2002,1648378493358686257),(2003,1387144422915194909),(2006,1022421581635739802),(2009,1108016365720846375),(2010,1396161518579933222),(2011,73753182891143742128226472),(2014,1108016365720846471),(2016,9076766458802244731033),(2020,9076901588234025877654),(2021,255034388472318876668064350216),(2022,2251609936497483573855380341899308),(2023,1261037034399776776),(2024,77380587377124659394543656),(2028,13691822217),(2029,63475357754257671850197139),(2030,12545173132138401669149),(2033,63475284052849770200481939),(2036,945862663575195233759448121438),(2037,9335151509363181977757),(2038,1720442135247331383),(2040,1950091627557322772),(2041,125906699329705),(2043,9076667379610442629270),(2044,9335065917328211706009),(2045,11363487112520941248532),(2048,210013029621815),(2049,59847953106111429574983815),(2054,1026943868463743017),(2055,9334935305786890158132),(2058,855784545857036423),(2060,981897982156128310),(2061,138553096519884),(2062,1035947774888738918),(2063,229254953140306),(2069,981897982156013608),(2073,77378373722800370482413725),(2074,14905446628856040955950),(2075,1008905282778824725),(2079,841892320200977537016812445736),(2080,725163654659670032),(2083,102266461036706),(2088,1031427681043259561),(2089,860288145685758111),(2092,5192923331761019234947770728317087),(2095,6678405983748827086872),(2096,869299743725289634),(2097,1040432131384615062),(2098,9445872497404247711892),(2104,8264965591174996852832),(2105,1842008533156143110),(2107,824254950418931862),(2109,76472859994746112286384281),(2111,9335065933273747808416),(2116,1153060608197492932),(2120,77378373722800370482389145),(2121,8302007711304795758740),(2122,9150409306713055330424),(2123,1116978479696379925),(2127,125354526957592),(2128,136905574064311),(2129,619044377583409274917980520580),(2130,824244503850426503),(2131,96218610188421),(2134,1026943871618064480),(2136,1116971880478351369),(2138,1108012517094187174),(2141,9150598490336890331256),(2146,126456051449897),(2148,136354877866085),(2149,9335065932173363380383),(2151,229254953058324),(2154,436896996973273110),(2155,436896996973273113),(2156,77380587633871624093409445),(2159,136354877866025),(2160,7121298999746992775313),(2162,68914417101837637952241694),(2164,6678505071188846551193),(2167,1013431426018943123),(2168,16980582616),(2171,186922479812617),(2173,1720442132025958439),(2180,1153058409173917865),(2182,1008928926910218396),(2183,139103590695076),(2187,74357461319977529968500898),(2190,1261021641035644935),(2194,19647332235236435579535368),(2196,74356280534697629862477956),(2211,11812544675),(2212,68915413338628502156787877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2669526 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b421b1c6531dd1 0xec1a943af8ebe 0x63409f90728813 0x14b463a8b77031e) (w 0x1624338413f9ba6 0x190c31f813e831b 0x2c3c5a6413f8c6a 0x1d043d440098012)) (q (w 0x4fe122813e887f 0x118e39a85a91cb9 0x16e426c86cd201d 0x27fc58789fd186e) (w 0x1b342a1878088cf 0x27f44f689f916f2 0xfac3d88361161e 0x218c23387350e62))) (q (q (w 0x2fa44778af311ee 0x2af45c588f5117e 0x27a44f9877311da 0x27fc58789fd0012) (w 0x19a431883aa88cf 0x2b1435a85870ce6 0x1f04411893b13e6 0x1b4c05489ff133a)) (q (w 0x11bc24089eb12fa 0x23d445f846708ca 0x27f400489e90ee6 0x1a7488b43ab961e) (w 0x1d7c3b58695198e 0x1b4c6c88373158a 0x27fc58789fd133a 0xeac306861712ba)))) (q (q (q (w 0x27fa1d5c9f30152 0x28121d5c3ab0122 0x2de46c885990c4a 0xeac58789fd0f7e) (w 0x119e1d5827913fe 0x2443df85e91685 0x2a423389ff0756 0x119e5ad8b3c8123)) (q (w 0xea45958259122d 0x24ec00489e906fa 0x264f580a90122 0x21dc0048f0116f1) (w 0x27f41d5877311ee 0x3ae2004c9ff161e 0x156c4ff40918b32 0x1b644e783a70122))) (q (q (w 0x243e583731b22 0x2658789fd0756 0x654054c1452239 0x23dc477881115e6) (w 0x10dc2b58df286e7 0x2af478a8a8d0f5e 0x151447b88ed0fd2 0x170439885a70ee6)) (q (w 0x19a444d81191832 0x6821d5c617117e 0x2aa0d0c3bf0242 0xe4c6cf80e10aae) (w 0x341c70540ab8642 0x3fe42b38393872a 0x11ae1428761089e 0xe9c22787610725))))) (q (q (q (q (w 0x300426e8a4a8727 0x2af43a78a8d1726 0x22ec45c83e115e6 0x1d846ea866d01fa) (w 0x9ac629823708ca 0x12f42358a49098a 0x26c43e0844f0726 0x11f659e899e88d7)) (q (w 0x1f0423e860d08d5 0x664878446b889e 0x1b4c52941999926 0x11ac65c8a4b0332) (w 0x113c3e08393098a 0x2e320ccc1551362 0xcdc7e6446b8f7e 0x2e2c6f58e6f0ce2))) (q (q (w 0x22fc1f98b891bfe 0x23b447a8877157a 0x11d41258b1d11ee 0x122642d800888fb) (w 0x125630f87891bd1 0xec42198b0707a1 0x189472044a58232 0x113c00444e78c3e)) (q (w 0x216c15e83dc89df 0x62279c48f15a2 0x2e52284c8250f76 0x1d1c6ad450d8f7e) (w 0x2c6454845118e7e 0x8340b190e48a27 0x196c32c8e2c82c7 0x35e06b85848aaf)))) (q (q (q (w 0xdae2ca836b01c1 0x38206bc05b01ad 0x22b402b80610aea 0x292c0288a6a80c3) (w 0x155e04f85570ad7 0x6d46d980611c59 0x8c468c82330372 0x155c04d809f04c6)) (q (w 0x1864dc809d15a2 0x22b43c683c51a75 0x2d471683310882 0x2b4403080bb0172) (w 0x26c04f809d1372 0xf140ff8d3a80c3 0xcc4456878d1742 0x2ec05c80b51c5a))) (q (q (w 0x26c04f809d1372 0x435452b41ff8aae 0x15c5058a4b06d6 0x38b4456817502ee) (w 0x6e40da8331026e 0x7fc1188d190466 0x27c04e82631372 0x18450f85570136)) (q (w 0x252486b8a4a83ff 0x19c52b816302ee 0x35c07085710b2a 0xcc4075836f06d2) (w 0x26e48298a0b143e 0x2ff40bb856a80cf 0x26e482980670652 0x29a43e2817e80cf)))))) (q (q (q (q (q (w 0x167c86b8a570006 0x18450f90d714ae 0x2740ff90531416 0x292c04f8e2d1372) (w 0x8b40b181771292 0x98c0338e2d0372 0x1842ab809b013e 0x15aa030c09d03fe)) (q (w 0x22b40da822d02e2 0x155c04d826300c2 0x3ec0fe860a80c3 0x22b42d88421083a) (w 0x2d41138e2d0662 0x18411480bb0172 0x27c04d855703fe 0xd4a030c9b9013a))) (q (q (w 0x1bdc2b14067853e 0xf7400440d78b3a 0x58e5768c3081f7 0x13120b8c00714a9) (w 0xc420bfc44f0726 0x36d473541b9874a 0x201c54b882c83fb 0x89e39a87ea83ff)) (q (w 0x15a2114c6510a55 0x169c0148545028a 0x624339818f0b52 0x4343f08f25181a) (w 0x23dc40882510c2e 0x23d445f88ef15e6 0xb64065422d8ee6 0x43403a8f288463)))) (q (q (q (w 0x27644b389210ee6 0xca626c8bf880eb 0xffa1b4c00312cd 0x221b5c05900ae) (w 0xf0c0de43c59376 0x1b3c078898c87bb 0x1076004897b015e 0x2922295c15512a5)) (q (w 0xd3c309455780a2 0x31121a7ca8b0d42 0x1d9473845638f72 0x15be2b18a148ad3) (w 0x211c59f858916f5 0x3d622bac25d06fe 0x37442ba85858856 0x21d44618ffb0c86))) (q (q (w 0x2024407881116d6 0x1ec12e8113031e 0x2453c8a450aeb 0x5c22cac9e701e2) (w 0x149a2d2cb390bd6 0x254c2ca888d078e 0x38fc3ad85b30b4a 0x2f1400e43c78d2a)) (q (w 0x15bc2b183c68b2b 0xf0462b8012878f 0x3edc19882c30de6 0xbfc4d38a288b4b) (w 0x2ce21e3c56f078e 0x139400945b18bd6 0x17160a38a608b67 0xf1c2b785cb934e))))) (q (q (q (q (w 0x15be57f866c878f 0x14aa2e6c05112cd 0x2c0c5e9444f889e 0x222fbc24b0c82) (w 0x26cc100460b9d12 0x172e2e58a088c27 0x187639e87410a4d 0x188631386210025)) (q (w 0x172c3b28c93028d 0x168612185a0828f 0x28522e5c0771ce9 0x1dfa313c7651926) (w 0x141e31385070c3a 0x141c1e3875919c9 0xf1e1e387d68a0f 0x4ba283c507183d))) (q (q (w 0x134a30ec70d09f2 0x275c5b3871d1f26 0x320c283814707fa 0x34c2ec46358c4e) (w 0x28a2069c5b102da 0x16c628387c70f72 0x189c0a3876501a5 0xf6c26b852681a7)) (q (w 0x1d741dd88cb1672 0x51e31382e11906 0xf1e28387b9078d 0x1f9428b837d1f25) (w 0x2449a83f50226 0x18d40a38c830ea6 0x254c1e389e705c2 0x189c4e68a5501a6)))) (q (q (q (w 0x1c2d885070f72 0x1a069c5070f72 0xb7485a400780a2 0xb741c68308828f) (w 0xfd62f58e9e878f 0x15da283c75d19ed 0x30541e98517809e 0x11bc43187e910f2)) (q (w 0x322c0b845278762 0x16c43ea8be68b63 0x1ed45ea88788bb3 0x176c2f08631026e) (w 0x149c48445e188de 0xfb428b83ea8c4f 0x53c0ab45178762 0x149c43c83cf07a6))) (q (q (w 0xfa400088630fd2 0xb2c5eb41578762 0x18d643c8c15026e 0x1d6439e83fd0b89) (w 0x6f432f465198d6 0xf4c10688fd01fa 0x24243f48527079e 0x5845b086310f6a)) (q (w 0xc247c9829f09a6 0x1c0c38e85e10d72 0x24a423787c50ca2 0x1cfc3a087591f46) (w 0x17ac635877f0e7a 0x176400483b117ce 0x16c42e180d30eca 0x291c4a941bd8a76))))))) (q (q (q (q (q (q (w 0x17660de83cf927e 0x1d642f0ce9f1451 0x16c42ec85eb18d6 0x14450d41bd837a) (w 0x194664585c48bb3 0x19a650d80511451 0x19a42f581851451 0x120411f8eba8cd3)) (q (w 0xfd42d846778c82 0x1d9445546698cd2 0x1ab60098bce8d3b 0x2f421e7c669079d) (w 0xd14799466984d2 0x1ac62748a5a868b 0x254a363ca8114b5 0x1182375c9490ac6))) (q (q (w 0x29ac3bcc1850bd6 0x1bac328870d1dce 0x29ac3bc86ea8eff 0x1ed410686268ef3) (w 0xa7c5b08631159e 0x1c5c27286a1015a 0x14ec3308185111e 0x1d6c1e780d308de)) (q (w 0x194477387030d2a 0x242f589a90b86 0x406a056c6eb0faa 0x16c43ea80ad0d5a) (w 0x6f43bf87790d2a 0x1bc477040ad8dd6 0x534006817109d2 0x34c0de83e90eca)))) (q (q (q (w 0x1a5405685330a72 0x3d6c770400d8ef2 0x17ac4d487170d42 0x1d6c34a8ee7001a) (w 0x1bac05685330ef2 0x6f4444400d8ca2 0x31fa056c185001a 0x1b5c006414d84ae)) (q (w 0x2b42f581710d82 0x340de8c23037a 0x188487784d2801b 0x5260a48e8a815b) (w 0x4ba0c2c01318f5 0x2fc400441bd89fe 0x295c74489dc879f 0xb042d98a5a89cb))) (q (q (w 0x14b42c48ae08c43 0xfa4000871f0a1e 0xe14423450f95be 0x21d423c87b50dd2) (w 0x4403880f157a 0x189e12e846f07d2 0x189c662813b0a1d 0x263c287c25d08de)) (q (w 0x3d9a313c98112f6 0x141c00446ad8282 0xf3c00681810be2 0x1b1e34a86c68a0f) (w 0xb2c3a88f471981 0x32375c12f0d76 0x2202ac3cf00aa 0x198402a45698ad2))))) (q (q (q (q (w 0x37d43d740558ca2 0x3f41318cad031e 0x2a7c318865f046e 0x19742f287830d7e) (w 0x13f463c87030eae 0xef462b87010032 0x2467f83310eba 0x13fc4a78ee70e1e)) (q (w 0xf3c00681810be2 0x34c1f486510cc2 0x189a35fc6950eca 0x36c65681ab0b6e) (w 0x34c2b4800d03ce 0xf843288ee70e06 0x1afc3a68d3b084e 0x15442a182cb00ba))) (q (q (w 0x351c00c8cfb0076 0x31e438084ff09fa 0x17c43ae83bd18ae 0x19841e7800d0302) (w 0x1c3c0048cff0662 0x1d9434a86511dce 0x134c32e8fe283cf 0x79c72385d10bae)) (q (w 0xcc41de8c570c42 0x1d7406983e90eca 0x1c040048cff0d2a 0xf3c00681810be2) (w 0x1944773870f0cc2 0xa5c14e86b083cf 0x243ae81e70022 0x79c74489e683cf)))) (q (q (q (w 0x15400686510012 0x2a5c7da85b883cf 0xa76404880715e6 0xce46f28e291bb5) (w 0x153c55e8b2b094e 0x22ec45c887710c6 0x14b4321858d1186 0x1e8c376829d0e3e)) (q (w 0x1aec165860d0e96 0x33b4386861d0952 0x278456f84dd0aca 0x3a2423789dd2056) (w 0x116c65e8bdf04ba 0x79c3bb85630f72 0x60400087650be2 0x19841e780090eba))) (q (q (w 0x3402a81d30ca2 0x15606983e90ad2 0x1d9464985691451 0x1ab4718898a83cf) (w 0x21c443988c91016 0x10a439384a70dda 0x3cc6de8b4701aa 0x16c14f85f109ae)) (q (w 0x1a44184837b00d2 0xe443878bc9214e 0x60416e8e61028e 0x1d9433083cf0eba) (w 0x11bc006825d0012 0x194402a80d303ce 0x135c17181bc81ab 0x18c42f140f387fa)))))) (q (q (q (q (q (w 0x15c0c78bd7100e 0xb8c27f830f00d2 0x1c0c38e88b500af 0x4ac09185f101e6) (w 0x60406a8e7701fa 0x306c33083cf0eba 0x97400487651926 0x34c0f3846f001a)) (q (w 0x3b9a06ac65100aa 0x1d7434a82b70ef6 0x1d940048c1b0ca2 0x15602a80d5028f) (w 0x4ac09180f30be1 0xf3c004800d0302 0x28a206ac6510cc2 0x36f407941bd9926))) (q (q (w 0x3546a582b50be2 0xf3c006818107fa 0x35600486510cc2 0x48c2f880572145) (w 0xef421080fd0256 0x1c740758e77228e 0x125c06a87030e1e 0xf3c3ae818107d2)) (q (w 0x15423285690cc2 0x34c3b280091836 0x3432881e704ba 0x3563bb8a2880af) (w 0x34328800904ba 0x35606a800881e7 0x61214ec5ad0be1 0x150c34985950032)))) (q (q (q (w 0x143c1de842118ae 0x1a54773870301d6 0x29e452a8e890e02 0x243ae876513ce) (w 0x15a4006805700aa 0x19440f380d307d2 0x196c65686ea81d7 0x40ac676870d1c72)) (q (w 0x158c5ef85f11d12 0x1d9407587b9197a 0x19841e780090302 0x125c00684650ca2) (w 0x15c07980d307d2 0x60418d856900aa 0x194433083cf001a 0x36bc26d850e80ab))) (q (q (w 0x34c03d897514f2 0x3b9c381800d00aa 0x170c74485630ca2 0x1944004800d0a0e) (w 0xcc41de8c5680af 0x1c34387888f1162 0x36bc26c8a5b057a 0x3b9c02b89a512c2)) (q (w 0x1d9403d8e890d2a 0x15a402a80090eba 0x141c2e18651001a 0x3ae2b189e680af) (w 0x1cc6da88bb1721 0x3c7c579858d0b12 0x13746d389b71b5e 0xfa400080eb09ca))))) (q (q (q (q (w 0x32ec330800901a6 0x27842e1800d0ad2 0x194402a895b0c2e 0x2c4202bc50700ae) (w 0x3ae26e8dad0a32 0x32ec075810d12e9 0x51c6498a6b19d2 0x1944006856900aa)) (q (w 0x1ba202ac0570eca 0x9445c1405790ee 0x379417c8de081e7 0x10ac595818f0862) (w 0x9742378bbd094e 0x320459341478762 0x21720c2c0731992 0x30f41af85a9219e))) (q (q (w 0xfa400088351b6a 0x16243848ae083cf 0xbe67358c751086 0x1b4430880f0315) (w 0x46da81e710f2 0x1b5c08983b107d2 0x43e087818483cf 0x30520c2c42b1609)) (q (w 0x21c40a3431b9bc2 0x398a0a3cabd101e 0x1cc28a84db1b6a 0x22fc0c781890b82) (w 0xfa4000880f1136 0x322c53c800d01a6 0x279c0dc892e8673 0x34034807b00ee)))) (q (q (q (w 0x296c6c241b99916 0xa7c0dc8daf09b2 0x215c7d38c711452 0xec412886170672) (w 0x340858c8b01a6 0x6e664585c500aa 0xbe20ffc1ff0311 0x2b7c30a842b0862)) (q (w 0x11bc0f380eb042a 0x43c08983e90002 0x1aac075c3b104ba 0x346458a7901a6) (w 0x322c53585e100aa 0x3ae0758a2883cf 0x3aa0f3cd2503cd 0x3453c80d30d56))) (q (q (w 0x3ae6458a6b00aa 0x58e13287c702c5 0x34c0758ca7132a 0x1540068c8b139a) (w 0x51a10ac69d01d7 0x214442b8b6b152e 0xc2c35c85e4828f 0x406c38d829d0cb2)) (q (w 0x296c36386a109d2 0x279c0a38c71053e 0x2a742ba8137028a 0x1c34653846f132a) (w 0xfa400087650d56 0x29e433080d30302 0x79c02a8c8b0226 0x97477386950eb6)))))))) (q (q (q (q (q (q (q (w 0x3ac10a8a29001a 0x360dc8c8b12ea 0xb741c69149078d 0x37744aa40558642) (w 0x63c0a080771be2 0x34e24f82370312 0x322c52a800d0ca1 0x342e185b0801b)) (q (w 0x262c32a8a4a801b 0x51e3b38d0081d7 0x18220dcc44d0011 0x301c4ee41e7801a) (w 0x1eda0f3c9e703ce 0x3e44ec42159a1a 0x3b343d340f98d82 0x2fca14ec60d0c2e))) (q (q (w 0x368400442f990c6 0x130c65a84be8617 0xdee0e1902a8673 0xf1e56087010605) (w 0x23e0708e95011d 0xd1e2c48663068d 0x10621e7c64108f9 0x3a4c33943fd8226)) (q (w 0x60430b82091e4a 0x344f2442192b6 0x2af4554442793be 0x11bc47b88ed10c6) (w 0x10560d68414889b 0x2223ec5990a19 0x362c0044127824e 0x12fe3ea80088953)))) (q (q (q (w 0x13962ff865b2055 0x2e5a1dfc3bf0011 0x23a400444fd95e6 0x143639d8d7e8a0f) (w 0x27ba0e4c7c10391 0x762287c24f0216 0x220ecc3ad05c2 0xf7c00442af855e)) (q (w 0xf7e1f18008875b 0x2215dc2bb0011 0xf8400443e3950a 0x112e225800887c3) (w 0x221f2c3e50011 0x4ac004454f950e 0x4ce1e481328257 0x22091c1230011))) (q (q (w 0x4a400441218242 0x15463b080088253 0x222b1c7630011 0xeec00442b5856a) (w 0xef61de80088777 0x22222c4450011 0xadc0044447888e 0xaf615e8008856f)) (q (w 0xb0a160c2c10011 0xf2416442c38792 0xf661ec80088593 0x2222dc45b0011) (w 0x2b1c004445988b2 0x15d65d780088ad3 0x222cacc670011 0x2a3c00445ad9b12))))) (q (q (q (q (w 0x16de60980088b63 0x222e8cc790011 0x34fc00445d797c6 0x178e64480088bc3) (w 0x222f8cbdb0011 0x228c00446099ab6 0x189e6ae80088c43 0x22328cd490011)) (q (w 0x36f400446599a96 0x1a4658980088cbb 0x221f3c3e70011 0x247c0044693946a) (w 0x1ab670880088d3b 0x22358ce190011 0x383c00446bf9b92 0x1ba670280088d8f))) (q (q (w 0x22375c99b0011 0x115c00446ed9dca 0x1c5e5a5800888af 0x2238dc9110011) (w 0x26ac004471d9dea 0x1d7651c80088e77 0x2209ac1350011 0x1fe4004476197be)) (q (w 0x1d961e48e7a8ec7 0x22049c3c90125 0x26fc004477792e2 0x1dee1e48fa08ef3) (w 0x223bfcd5f0011 0x3da4004443b8876 0x1e3e68780088f1b 0x223ddc3c9206d)))) (q (q (q (w 0x3a5c00447d19ac2 0x1f5e6c780088fab 0x223f2c3c91871 0x418c00447f9a0be) (w 0x131e26380089047 0x2241ad0510011 0x419400445678ace 0x211e87480089077)) (q (w 0x2242dcf870011 0x2d1c00448899a52 0x223e4a08008911b 0x2244fd1090011) (w 0xee400448a19972 0x228e1e48fb68773 0x22452cf2d0011 0x132400448a79fe6))) (q (q (w 0x22a61e48b5a8993 0x117a0a1c1430011 0x2e9c004445f8792 0x23265d480089163) (w 0x22465cc5b0011 0xe3c00448d59966 0x7d60fa8008871f 0x22470ccfd0011)) (q (w 0xf2455c47938f26 0x3d607a800891c7 0x33d2472c8eb0011 0x34f400448e98792) (w 0x19e633c800891d7 0x223bac7750011 0xddc00448fb9ce2 0x23f64d6800886ef)))))) (q (q (q (q (q (w 0x119a078c0f10011 0x18dc00444678792 0x65e0cb80088c6f 0x220aac1550011) (w 0x54400446498c92 0x14ae295800882a3 0x220bfc17f0011 0x6640044885910a)) (q (w 0x16961e485a48333 0x22288c5110011 0xe4c00444f389e6 0x6860d080088727) (w 0x22227c44f0011 0xf241a248ff99fe 0x1561e48054868b 0x3232004c1d90011))) (q (q (w 0x9c0ecc5bd0e6a 0x52405143c98052 0x294a488ca53140e 0xec468f42ed85da) (w 0x8e40868910922f 0x4641f34911930e 0xdcc3b9491f81fa 0x21f45db4373821a)) (q (w 0x118c4ec8465059e 0x1f0c4d8820d20f6 0x2d72167c735128a 0x20141678987029e) (w 0x136c39a85a70a5a 0x28ac0ca85c10b76 0xda4273856506e6 0x293c211860d0c52)))) (q (q (q (w 0x23bc57988f710c6 0x26c448f80310ee6 0xb3e31483690f86 0x6541f380451109) (w 0xdce4d88a4f123e 0x1d2035c14500d5 0x17ca126c921049a 0x2bcc3e1877106e6)) (q (w 0xda4306877311de 0xb3c27385650c52 0x13744178a4a859f 0x10a42e084d9053e) (w 0xb3c08c8c4b122e 0x1fa4306862906d2 0x1dcc4778af311ee 0x2262167c0310846))) (q (q (w 0xdce3e1855109de 0xb3c3e18b3d0e31 0x115448b83688be7 0xb3c1b985f30852) (w 0x26c43b988f70fd2 0xda2167c0310846 0x9fc13984d11222 0x1dc401882cf050a)) (q (w 0x9344a242cf82e2 0x5d40b788c086e7 0x43411c80a28be7 0x201603b8d0a8e33) (w 0x21f600686d11499 0x10a422a8cdd07a1 0x35b47ca898687a3 0x9bc40289209133))))) (q (q (q (q (w 0xe9c0b184c312ce 0x26c45f984650f8e 0x215c407887d13b2 0x214454b882d130e) (w 0xc24466892082c7 0x58c40782cb100a 0x27643e383a710ae 0x10a45c9416390fa)) (q (w 0xa7c1a08bc70592 0xc3c1848f9300d2 0x11941e884bc8987 0x20144038a9717e6) (w 0xb2c14c826f1242 0x35b452482510986 0x344d8816314aa 0x1f1c1d387430762))) (q (q (w 0x33744b3887d13b2 0x8e454d41638302 0x58c4c381490902 0x58e0c0896719ba) (w 0x62c06980690041 0x2184407811303a6 0xe9c4c38149105a 0x21f40b189d916b2)) (q (w 0x2762010c9b10f8e 0x17244b3887d1132 0x34e3b88d271362 0x8601088ab1495) (w 0x261a0c5cd270b91 0x196435243d180a2 0x154e2a989428987 0x29c46d45ff8bfe)))) (q (q (q (w 0x99c79140a78a76 0x1d3c4f183e48f8f 0x2cf45c9882f0ab2 0x20162b184ef0f82) (w 0xf7a43ece6f18e9 0x25ca3a4c7390e92 0x1b444f2489986d2 0x3c43ba8606919b)) (q (w 0x1c529876f1392 0x2486446079426 0x4322004c9c90bc2 0x2452181731046) (w 0x27243ea83bb126a 0x294c72289e50ede 0x181c5348a13000e 0x181e11f8e2a8013))) (q (q (w 0x2342cd80a10fe5 0x109406383ef1286 0xa142f480bd034e 0xc9419085af1392) (w 0x1dbc52183c31fee 0x32544b940a182da 0x11940d180fd1ee2 0x297c320876f0806)) (q (w 0x290c1e1820d0142 0x46464a43ef82da 0x154c66647758c82 0x3332063c321018e) (w 0x13e42f285730b02 0xf7404e820b018e 0x5b43b7819b011a 0x67a063ca430b5e))))))) (q (q (q (q (q (q (w 0x25cc22880c71ee2 0x297c20184650eea 0xbbc1f7820d0142 0xf0c7fb83211906) (w 0x31e0b6876f1486 0x2af47b88a8d1859 0x3aa404688b9033e 0xc940638dbf073e)) (q (w 0x1dbc20184651fee 0x8340508a5f0c82 0x2360b68a430786 0x25cc84887c114f9) (w 0x11944e4808d0eea 0x28452f876f0806 0x5b452183c3041a 0x9dc7608972811b))) (q (q (w 0x297c320808d046e 0xf0c20184650142 0x5b4106876f1486 0x11ec2178414811b) (w 0x2c461e80d10702 0x1cd439885a909be 0x2bcc60c85c1032a 0x230c45d88b90fee)) (q (w 0x4642c886410cd6 0x279403cc0790c2e 0x24b411b80451482 0x297c13b89730502) (w 0x1e8c53e40a1850a 0x12d425783070696 0x1eb43a788d306f2 0x31a416f8b0116aa)))) (q (q (q (w 0x1dbc4e480a1126a 0x28600a816d041a 0x279403e80791259 0x8fc0998f57033e) (w 0x11400a8a4103a6 0xd443538e4480f3 0x2b3c471820109d2 0x66c02d85e50c0a)) (q (w 0x17a44f28015041a 0x289437f8a688163 0x2af453e8a8d0f52 0x22ec45c860d15e6) (w 0x19041248ea91baa 0x18142ff8206818f 0x38c13d805f0bca 0x24b46df809d01b2))) (q (q (w 0x2c40cf80fd018e 0x1d3c3a0875308a2 0xffc202846520c2 0x8343b789570ba6) (w 0x17a452f801502da 0x17e4e4808d163e 0x25cc02f82eb21bd 0x2c7c2f48a5f00f2)) (q (w 0x27940b6808d0142 0x2c041e08b8080bf 0x5402f893505be 0x184c105405f811a) (w 0x233203cc32508a2 0x23e44698a7118d2 0x2862298a7c811b 0x2c64e48d3314f9))))) (q (q (q (q (w 0x1e8c35384b50e6d 0x29ec15f86ff0a1a 0x170461a84d914d2 0x19ac53e88bb15e6) (w 0x185c08c82370c82 0x24b42c8827712e6 0x2841428a5f0502 0x5b402f80b1011a)) (q (w 0x23a02fc76f1392 0x2bcc18c408d8b3e 0x17c529408f96d6 0x17e53a80071426) (w 0x1a3a048c3a70121 0x14c2050cd1b1c42 0xce2058c125023e 0x103c6ed40c78f82))) (q (q (w 0x21dc43184a710f2 0xfe468a40d188de 0x1b82099c7c10672 0x81e0068a4d180e) (w 0xc6652a827b94a6 0xc62192caf31869 0xf3c3b943398db2 0xd461df83e08697)) (q (w 0x4d4445888f14a9 0xe063288f0e86f3 0xce619c837913b1 0x294a1bcc23d130d) (w 0x524503439f8db2 0x1bc435a4149957e 0x1e746fc85f087bb 0xfe63e0908887df)))) (q (q (q (w 0x12820c8c7390321 0x19046f5440f8b22 0x27442148512882b 0xc438d89390f4a) (w 0x79c4f280f70f86 0x11ee215896488a3 0x116a250c86d13cd 0x3fa439984290f56)) (q (w 0x1b344f245538f5e 0x256a2e9c1e70b03 0x2fec701829d0c0e 0xa764e989e70de2) (w 0x256c27783ab13a1 0x2fec7018b3d16a6 0x27544cc89e10de2 0x25ec4e981e713ca))) (q (q (w 0x40aa14ec8bf053a 0x44c79b43ab8dfa 0x18163df868a8bff 0x3a1c1a38bf51ad1) (w 0x245433686710842 0x197c750825d1b9a 0x27544cc89e113b6 0x23bc57988f71022)) (q (w 0x23d445f88ed157a 0x277c00689e50ee6 0x119c1b688d4868f 0x2f943df8f0108d6) (w 0xd1a1b6c75f0d2a 0x24542108b1b04c6 0x4fc750825d12f6 0x2f941b689db0bea)))))) (q (q (q (q (q (w 0x2bcc45f85430a66 0x23bc47a84e91022 0x136401d804111ee 0x1c045ce89d30ee6) (w 0x1d7c378853f0b56 0x27544cc89e10d82 0x24e400689e50d2a 0xd1e4f385d313be)) (q (w 0x279c3df836d06f5 0xc4ec87010bd2 0x277c00689e51332 0x2b521b6c3470ba6) (w 0x2f943348e871dae 0x256c01d804109d2 0x2e744bd89152082 0x14fc1e7840f1d4a))) (q (q (w 0x279c3af829d0de2 0x23d445f836d13b6 0x27544cc89e10ee6 0xd1c00689e50d2a) (w 0x2f8214ec5d313be 0x1d7c2d54335866a 0x17940228e80868f 0x1aac2e184ed09ee)) (q (w 0x40fc110436d8ed6 0x11c712844d1386 0x19044bd8631008a 0x2bcc47b87e9053a) (w 0x344f2877311de 0x9412b881a8443 0x6cc61e895b0046 0x25ec4ea80e51386)))) (q (q (q (w 0x16f40738158804b 0x17944e885a3089a 0x9444884ff16ce 0x1dac2e1851b0442) (w 0x23d444188ef15e6 0x274c4768abd0656 0x60463a84d9068e 0xdb442288150ffa)) (q (w 0x13a42a1884110f6 0x198458d85f502ce 0x14fc020864112f6 0x275431986f10d3e) (w 0x344f2877313c2 0x18f44f3875f0d2a 0x964cc829d0c62 0x3bac07883330b49))) (q (q (w 0x16e439887b11a5e 0x150c73480250cc6 0x1a7c02084d909d2 0x1c0438786f10a7e) (w 0x23bc4768af3157a 0x27544cc89e10ee6 0x1d7c4f2876b053a 0x279c381834713a6)) (q (w 0x18da012c00d0d2a 0x170408c80e581e2 0x17d44e1895b0c2e 0x13640208e251636) (w 0x18c44cc869f0d42 0x25ec34a8fbd0ebe 0x23bc579829d0c82 0x19844f380250ee6))))) (q (q (q (q (w 0x1bc400689e50ed6 0x1bc44f3402593ce 0x3c47be88a281cf 0x1a8402085ef00ca) (w 0x1dac34a80e70d3e 0x39e3af89e680cb 0x22a417a406580ca 0x136414f81d882b3)) (q (w 0x766089869f0d42 0x944ed815913cd 0x3fb43c18de882b3 0x27443b988ed157a) (w 0xeaa110c00d13ca 0x50c3d387890e26 0x274c27787c308a2 0x1a544cc88a50442))) (q (q (w 0x194381802513b6 0x279c0ac80f101ce 0x1f40b5819e804b 0xa3c7a9884080cb) (w 0xfb402782d71066 0x44c28b40e787d6 0x51c412850482b3 0x2f020a3c7670bce)) (q (w 0x1cd437342218852 0x72a147c1191f4e 0x1d342ed868514a2 0x277c2508580853b) (w 0x51a012c0f9004a 0x3e20a3c00d0a72 0x10cc5dc40f98546 0xc38089d885af)))) (q (q (q (w 0x187c81580f913ca 0x2b0401289e70c4a 0x65207cc0f913ca 0x278407e86ed008a) (w 0x169c26d8eec8657 0x2ac2156c02f055a 0x6521a3cbf3009e 0xf1c4f2436d8c06)) (q (w 0x94311862b2056 0x301c00389d913ce 0x2fa4156437b93ce 0x22fc19e8c190b82) (w 0x23d46258af3011e 0x79c4f2877311de 0x27841bd895b0232 0x94306869913aa))) (q (q (w 0x39a0f3c0f913b6 0xc5c2068e2905aa 0x127c35f843913a2 0x1c4ec89d513c2) (w 0x235c6fd8b1c81cf 0x39c4e982571dd6 0x23dc43188ef13c2 0x39e3b988ed157a)) (q (w 0x274c0f082370265 0xc5419f84350366 0x279c34c899901ce 0x25ec47b882103ce) (w 0x1cc439a81950c0e 0x219c40a88650b52 0x169c2e084db108a 0x27844778af30fc2))))))))) (q (q (q (q (q (q (q (q (w 0x1dcc47a88bf17d2 0x276c012860d13ca 0x274a073c9d501f2 0x78c11b82570266) (w 0x25ec4cc83150366 0x8b46f98462855b 0xcfe2d388410ffa 0x1afc4e98eeb1a99)) (q (w 0x39c156833f13a2 0x136c4228865102a 0x1f842e085a90b4e 0x27644f389d513c2) (w 0x218c43b81e7000e 0x23bc57988f71042 0x1834303897b17d2 0x1dcc47a88bf004a))) (q (q (w 0x39e4f280f913b6 0xab64e8876f0f1d 0x18044e984f3045d 0x4434317823704ae) (w 0x79c4cc85430c86 0x256c303897b02ce 0x3e44ed80250c1a 0x4ca117c00713b2)) (q (w 0x25ec4cc833f84d6 0x22fc012860d0c0e 0x3e44ed877311ea 0x235a1bdc9d313ce) (w 0x39a425583ab9bca 0x95c752846f0676 0x59c156822f06f6 0x25ec07380fd0412)))) (q (q (q (w 0x27544f0895b0c0e 0x1c4ec80250c1a 0x21dc0f389e70ebe 0x23b455e88f710c6) (w 0x276c3b988f5117e 0x367a073c9e501f2 0x2cc45fe81f303be 0x13940b380bb0466)) (q (w 0x25ec5b289150cba 0x278424f83cf1e82 0x23d445f860d13aa 0x1a7a0efc1d30ee6) (w 0x1e64160875309d2 0x9dc1f380fb0fae 0x27644cc81df13a6 0xcac22d875f000e))) (q (q (w 0x2fa44778af303ce 0x27943b988f5117e 0x40ac30680f913b6 0x9407386230c56) (w 0x13e456041df93ce 0x224416083e5076e 0x25ec32e84e51776 0x278449c85f5027e)) (q (w 0x1d7c00389d913aa 0xcac22d88f71022 0x2fa44778af303ce 0x27943b988f5117e) (w 0x40ac30680f913b6 0x9407386230c56 0x10ec0ef402593ce 0x79c4f380e7004a))))) (q (q (q (q (w 0x1d9c05989e6804b 0x96012800713b2 0x1062073c5cf0675 0xf9207cc5c10a8a) (w 0x1b2421341df98ca 0x9601289dd0606 0x18945b741e78db2 0x8be02882ce8413)) (q (w 0xaa2119c0510512 0x3dc119400f801e 0x2524380894a8467 0x8cc26886d30d9a) (w 0x134407789508513 0x7a402542a98512 0xa2614482a901ee 0x946b68ac307a1))) (q (q (w 0xa2402180210da2 0x18a40eb40218096 0x8e41208973125a 0x4ca021cc8f046e) (w 0x2724021899315ae 0x198401086531d0a 0x8614487c3093e 0x14400680ef1499)) (q (w 0x35c45688bf681df 0x17943a6905908a6 0x1a0a0ebc6530f86 0x20244038b6b152e) (w 0x940eb81370dca 0x35b414481130f86 0x13e4021899315ae 0x29a453886530ed6)))) (q (q (q (w 0x84077804b1392 0xa243e1849f0cc2 0x1704306907e8043 0x1374089885d15e6) (w 0xfac165861c81df 0x1f0c6b884c108ca 0x198456b80ef0762 0x944e483a7093e)) (q (w 0x8402586530dae 0x123c06040ef8512 0xe9c077871305ba 0x8436b80251326) (w 0x194c02180212192 0x8614487c30096 0x840288e8501a5 0x164c1ee40218512))) (q (q (w 0x1f0c34c86d91fa2 0x1c3447940438042 0x1f0c021850b0056 0x1540c340218042) (w 0x38b430f85bf0057 0x941d38f010da6 0x318a021c0210db2 0x11dc0e2896b1f2a)) (q (w 0x724021873d222e 0x38b430f864f170e 0x843b5855b0b7e 0x941d38f010da6) (w 0x125480e40438db2 0xe9c78080430a16 0x1b6401286cd0042 0x2524048855a8087)))))) (q (q (q (q (q (w 0x3dc02187c31296 0x1b6401286d30d9a 0x3480e4043845e 0x272401540559286) (w 0x25cc7ca89928057 0x1cf488b8477038a 0x2544538876b0056 0x51c5c381c91392)) (q (w 0x1b2402a861f0c9e 0x3c04010804301ee 0x3384534402b874e 0x92060ca7b0123) (w 0x10c06086d70056 0x3c042d984e88057 0x1e841ca83f90f12 0xa8c37889c91c42))) (q (q (w 0x10c3e1802b0ebe 0x187c02a40218042 0x942d586d10c4a 0x34e603804a8057) (w 0x17341e8815302c5 0x35b40c58c9309a2 0x8402181e9228e 0x10c010804b074e)) (q (w 0x9436b846081df 0x10c01080d301de 0x10e32789428043 0x1d0c329896f0539) (w 0x87c11a40d38e9a 0x742a084d307e2 0x34c37b85090026 0x1c5c3d387430e9a)))) (q (q (q (w 0x8411984ef07d2 0x79a069c7c30386 0x194c33a8e210ace 0x3be069802111c2) (w 0x742a0817d1f39 0xf920a3c0190026 0x14dc096829b052e 0x154427783e082a7)) (q (w 0x2e4c3754163877e 0x2e9427785df0e86 0x16bc0b180ed0afe 0x3bc0a385930042) (w 0x8cc0e180d30c4a 0xf82076c7c307d2 0x4b40a984fb076e 0x842a884ef01da))) (q (q (w 0x189407781470c52 0x8cc3e181c301a6 0xe4c39540ed87d2 0x3b4008800f0afe) (w 0xfa407781470b26 0x1f0c0e180210466 0x732007c0d30c4a 0x3c13985671a36)) (q (w 0x1f0c0e1802111c2 0xc3a007c0d30c4a 0x2c940a1808b1892 0x1d3c3c588b10616) (w 0x19fc41d87171ade 0x232c2b3827f050e 0x154427787c3093e 0x3e00782330042))))) (q (q (q (q (w 0x30453887010055 0x154401286d10dae 0xae007802111c2 0x3e015800f03cd) (w 0x94240807b1f95 0x3452687c3113e 0x173411c83e90292 0x8cc26885510b92)) (q (w 0x8bc02588e507a2 0x3c02889b10042 0xac36484608057 0x8bc025800d149a) (w 0x92007c051001e 0x7fa015c6d71f46 0x2fca045c2450282 0x11fc54b8abd21f6))) (q (q (w 0x22341858a428183 0xf8c83b87390ba2 0x34e80a83bb1392 0x153c32482310ba1) (w 0x272406990950256 0x21403f8a4281a7 0x157420040ed804a 0x3354078854681df)) (q (w 0xb9424989628287 0xd24350414782f6 0x1ea425a874b0416 0x52637f875f0f4e) (w 0x1d5c159869505dd 0xf0c2d78c8306a6 0x1dbc0e881f3002a 0x242c12488bc82a7)))) (q (q (q (w 0x25440a98201013a 0x1e443de84b3096a 0x24cc01889470c82 0x183437f875f1fd6) (w 0x122c6b884d10292 0x24dc246848720c2 0x5f60fc834e82a7 0x17940c5c5731839)) (q (w 0xafc29b912902f6 0x5f403c84b106a6 0x1dbc0a48f89083e 0x1d3477e848d09a2) (w 0x1bfc0a987a30e9e 0x24dc6b8875f20c2 0xd1426240798916 0x3bf403c81ed2066))) (q (q (w 0x122c6b8814902a6 0x3d483086ff0ebe 0x1f9464a4079926e 0x190423280791262) (w 0x12344998031128e 0x3aea03cc93701ea 0x1e0c01889470d66 0x1f0448087a30c1a)) (q (w 0x19042458d7108ca 0x12344998031128e 0x24dc83086ff0ebe 0x24dc07a80790126) (w 0x269c369895080f3 0x1e64a980791292 0x1f3a049c8350049 0xd7a07ac13b028a))))))) (q (q (q (q (q (q (w 0x3d465f8fcf0092 0x1266c1882b1062 0x1220a4c00d18c1 0x23dc43188110fd2) (w 0xc50340498ee6 0xa147b141539412 0xec4024417d8bd2 0x7161138f168093)) (q (w 0x26c43cf83ef09cd 0x1cc6da8ada839b 0x22fc0c7818919b6 0x14e431741d1901e) (w 0x138c0fe41d78a5e 0x920f4ce4b09c2 0xc450341f38da2 0x44c71741fd801e))) (q (q (w 0x432c50c8e4083ff 0x1ebc23a8703130e 0x3abc3c187890f66 0x1efc3b988ed157a) (w 0x81c52981fd1436 0x259c32b8378843f 0x286c10f862909ce 0x17c2113c63103fa)) (q (w 0x2bcc394828f0e22 0x23dc477837d0fd2 0x259c2c98773154a 0x286c4d8862909ce) (w 0x10a43df86f103fa 0x261a117c20714a6 0x313c865837d1af2 0x81c52981fd1436)))) (q (q (q (w 0x18c410f42318de2 0x8c472085990c0a 0x1efc1178eaf0f12 0x16641138604843f) (w 0x91c4904227843e 0x313c8658255130e 0x1e243c582271c82 0x286c3df89b11d5e)) (q (w 0x89e10f86f103fa 0x1dcc08c808f11dd 0x261c4908b490be2 0x259c2c9823d04a6) (w 0x1834314862509ce 0x286c4d8821f044e 0x10a41038a5303fa 0x23bc04783b8843f))) (q (q (w 0x2514086877300ea 0x10a44d8826d04e2 0x259c273860d046e 0x89e1038a5303f6) (w 0x1c0c08c8b3b1609 0x21bc23581cd157a 0x89c4c3847507e6 0x286c0fd868112ce)) (q (w 0x87c11b842903fa 0x8dc21488f0839b 0x294c0fe8a1b043e 0x3c0472041fb840e) (w 0x251403a8c55208e 0x261c136827104ce 0x3abc3c4878b03f6 0x26c410f8237039a))))) (q (q (q (q (w 0x1d61038a530f7e 0x294c136827106e5 0x25120e6c967040e 0x259c12681fb8672) (w 0x37c01d88fc843f 0x2d2405d82550662 0x1fa4579828f043e 0x7343b988f711de)) (q (w 0x16d40fe8a1b1362 0x18a44b3874b0c4a 0xbd42738c550b26 0x294c03a87bf1726) (w 0x8f443f40df840e 0x259c2c980df130e 0x1d417a862909ce 0x7f450d87bf0de2))) (q (q (w 0x21ac03ac20714a6 0x297a0e6c31901bf 0x3ec25c873b0da6 0x171a0fec1290352) (w 0x7f652b81fd056a 0x1b6410fc3110049 0x12dc25c873b14be 0x6a40fe82c101f6)) (q (w 0x13bc0aa41fd8252 0x7f60fe85e1044f 0x4a407d82c11ddd 0x21c1c68310845f) (w 0x1b6452b80250582 0x297c11784890da6 0x440cc81fd0bd6 0x29a42b186a483fb)))) (q (q (q (w 0x9447086d90dae 0x6a401a8659006e 0x7f40be82850bd2 0x22b20bec1990252) (w 0x1b4c46380250cf2 0x238452186cd0db2 0x7f62f482850ec6 0x1b4c012869314ad)) (q (w 0x2374090822f8db2 0x8c60cc817d03fa 0x1cec0d084b90ec5 0x23741188a5f0bd6) (w 0x5f60cc817d03fa 0x13fc16287011ddd 0x297c1358f070ed6 0x1c5a0d0c16b097e))) (q (q (w 0x177411a8acf221a 0x6640d0817c83fb 0x944538a568343 0x297a118c6d90da6) (w 0xf82119c4bf1e0e 0x122211ac73d0ea6 0x1b6411880251792 0x5c0d0819d0466)) (q (w 0x6640be84bf14be 0x8ce04081e68343 0x297a11cca5f033e 0x7aa118c4bf0462) (w 0xf6417488d90102 0x5c11c82310912 0x297c783816b097e 0xadc01241eb897e)))))) (q (q (q (q (q (w 0x5f40d081ea8463 0x354453441a18332 0x1a3c2af86d7169e 0x344447087cb132e) (w 0x194c00c802500b6 0x69c0408f310c9e 0x7ae14285e902d6 0x17a40b58233034d)) (q (w 0x5f40d081eb050a 0xefc1ef417d8332 0x1f040bf41a18242 0x58e090816282ff) (w 0x1b4c4568b9b0a15 0x55445083a702c6 0xef41e241eb856a 0xc1c1d6836f0e9e))) (q (q (w 0x19343e084bd03d6 0xe9c0aa855109de 0x134c0fe41eb83ce 0x58e32681630f82) (w 0x7f62278641115d 0x64c0ce816302a9 0x204330827704d6 0x19340bf4163810e)) (q (w 0x6640b181550327 0x58e0f581e702fa 0x23ea0f3c5eb0549 0x5fc0aa41eb8ece) (w 0x8ce0f589c904ee 0x2630b86770011 0x4d415b8b010621 0x1cc42c88af4826b)))) (q (q (q (w 0x264c0fe892d0c82 0x5fc46482370502 0x6040aa856916ea 0x4d453489c9093e) (w 0x8cc4b98617074e 0x5f40b1819903d6 0x25cc0048992826b 0x2e4c5d9826b0f06)) (q (w 0x127c5ba839302fe 0x58c534817d1392 0x5f609083508013 0x26113800902a9) (w 0x191a0bfc16d0c41 0x1644588416382c6 0x58c00441eb89ba 0x5ac5214009826a))) (q (q (w 0x12fc004413582c2 0x1440aa40098332 0x8ec49140098012 0x58e786898912d2) (w 0xc62040c0810049 0x5844bb416b87ea 0x5aa0b0c5eb001a 0x920b5c771000e)) (q (w 0x2ec40124199861a 0x19740328a4283fb 0x89e0b38edf024e 0x12b423483851091) (w 0x8ce1bf832f094e 0x216211cc3a106a5 0x1fa4253850f06b2 0x2a9447b804710ee))))) (q (q (q (q (w 0x10cc3b98f2b0146 0xb64077423b8216 0x1a4418580330be2 0xce15a83bb0aa2) (w 0x3be4aa838f1309 0xad44b485d71131 0x8f4487424d871e 0xc4c9427384a6)) (q (w 0x8f4499427f930e 0xb9c4984287849e 0x90c4a34287850e 0x5e4144cbcd1312) (w 0x95c00f428f82da 0x92c4aa429791ba 0x3bcc4a3429b84ae 0x8f44c2429d8f36))) (q (q (w 0xa960948121003e 0x17a444c823d04fd 0x20c487427f8bda 0xaa64aa898504a6) (w 0x91c00f80831219 0x6a40af82a9047a 0x7e11b81a31d92 0x1f43b482731131)) (q (w 0x34440d38405032e 0x9fc00f82a5214a 0x24b200fc2370776 0x94c0d4c9210006) (w 0x16420287691132 0x20e40b283bb00fa 0x7c05f81810a76 0x2d5c56082ec84e7)))) (q (q (q (w 0x226412981a9016a 0x20e428082730f2e 0x14ec1dd80bf1aaa 0x2fe00f81650302) (w 0x17a452180031109 0x69c3cb81290242 0x250a139c165033e 0x14f40fa88850006)) (q (w 0x66c2988537014e 0x14ec1f481290242 0xce443540a78302 0x17a417685e90006) (w 0x9cc05390930bda 0x7e11b801f017e 0x414c20287390bc5 0x29e1dd836b00b2))) (q (q (w 0x211c67c83051225 0x18841f184050ac6 0x60429d83bb0c12 0x10ec0aa40bf824e) (w 0x10ec2e2401f803e 0x8f4125896914be 0x1b244c541f5803e 0x26140068779131a)) (q (w 0x5a40b281f51326 0x92c4c241f582be 0x38045ec427391ba 0x92c12690ac84ff) (w 0x1de4094816d047a 0x57c139827f03ea 0x93600f816502d2 0x262412b80ef015d)))))))) (q (q (q (q (q (q (w 0x1de413f81f5049a 0x5940b4815f04e6 0x94c4b440af803e 0x18844238ceb1246) (w 0x67c04180350e92 0x60429d82370252 0x2372041c0af003e 0x67c28880a71fb6)) (q (w 0x3be0c0853b024e 0x14ec053822f11b9 0x1da43c7415f8302 0x57c52f81f5966e) (w 0x8dc0578083033e 0x155c0aa415f803e 0x9361a48d9c845f 0x2964117893503e5))) (q (q (w 0x57c09082971aaa 0x8dc1dd898901de 0x20c057801f093e 0x16545b4824c81df) (w 0xf8c2f890530922 0x15442e6876f028e 0x33ac14b81550776 0x8dc09381210536)) (q (w 0x2bc00f81810a76 0x2a4a0a3c2570106 0x97c12b83e9162e 0x2bc077814703ea) (w 0x24b41138ec282ab 0x158c181415f9326 0x224761876f0c12 0x239a0f9c1f5033e)))) (q (q (q (w 0x7cc13f80a71fb6 0x14440fa815502be 0x3bc12f8147033e 0x127c0c0853b046e) (w 0x20e04180af003e 0x1dcc52c85291491 0x2fc52f876d0ede 0x25a4093819f03ea)) (q (w 0x20c106823d0496 0x8dc24f801f015e 0x20e1218143003f 0xf441ed89351669) (w 0x265426485b7130a 0x5c2041c0830776 0x17ca053c76f0aea 0xc46040af8006))) (q (q (w 0x7bc2cd8afc817f 0x16441f822b0032 0x1d1c3a1822907f6 0xc66c40ef816a) (w 0x414c1cd8457004a 0x9640d480ef07fe 0x2bc05f8143002e 0x1dbc053812b0246)) (q (w 0x20c3b8801f046e 0x17841118200814f 0x3a1c2e840af8136 0x26c82983e3015e) (w 0x2fe4d8812b0576 0x131c460805915f9 0x188482985d1013a 0x2fc2f983e3080a))))) (q (q (q (q (w 0x167c1dd80031362 0x20c3b882370352 0x7c0a18259014e 0x2d7c6798302817f) (w 0x414c15d84572252 0x195432e87e707c6 0x20c05380bf02f2 0x97449140838776)) (q (w 0x97c4a340a79216 0xe8c6ce40bf84b2 0x312077c3bb11b6 0x97446e83db126a) (w 0xaec22b809d01de 0x19743f383e320a6 0x8dc1dd876f02f2 0x20c05f80a70512))) (q (q (w 0x355409e40ef803e 0xaec26388dd0736 0xf8c31090530ba2 0x23aa0a3c9b50776) (w 0x324439790ad09da 0x4dc838812b0c4e 0x3120a3c3bb028e 0x41c409586270c92)) (q (w 0x3163b687390776 0x4f483b85d11069 0x51c3b680c50e5e 0x50c12e89b51492) (w 0xa2405f80a701de 0x35aa041c01f0106 0x27446e85ad16d2 0x124409581230ba2)))) (q (q (q (w 0x7d4202862120a6 0x26d452f87690952 0x373c2d640c58776 0x115c04e839b1ad6) (w 0x414c09587f90ba2 0x12a40fa84050c42 0x97429d89510ed2 0x74c11b83bb018a)) (q (w 0x2fc05382890106 0x3b8c20040c5803e 0x26c82985d1006a 0x3be2f183e107be) (w 0x1fe446d8b370ed2 0x74c1dd853b12a2 0x1da409580ee8247 0x26d452f9071166e))) (q (q (w 0x5d40b7812304ba 0xa2405f80a7018a 0x20c00f82370776 0xb641b3808c818b) (w 0x36a046c0b902ea 0x4ac313809b0d3a 0x8a484a90bb01a6 0x32c5be87430ed2)) (q (w 0x124c05c808d0802 0x4ac057408d8776 0x2be59b90a08137 0x26e2e8809b212a) (w 0x23404d80af1391 0x264c1218950811b 0x31404680af0137 0x23600f8083046e)))))) (q (q (q (w 0x1fe446d8627213d 0x252c499817502de 0x2544485800d048e 0x20c0e9801f0776) (w 0x1b2449240cb811a 0x249c095862701b7 0x5d40b7800d11ce 0x32c12c8109125a)) (q (w 0x23604183bb011a 0x1f9c829845701b5 0x343b484a9124e 0x20c12c8109125a) (w 0x115c36540cb811a 0x24cc16f9053004a 0x91c4a584050ff2 0x343b484a903ea))) (q (q (w 0x32c29d89511216 0x20c0e9801f0776 0x30ec6e740cb811a 0x16b42cf87c501c2) (w 0x174402c805d05be 0x1014310812b0ff2 0x14ec4a8876903ea 0x74c00f82370776)) (q (w 0x32c04680c50106 0x3be05780c481b7 0xdac17b809f15f9 0x2d41cb90530556) (w 0x84c59f1392 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,15100485719),(2,11806208975238779346969),(3,87),(4,12953264180),(5,1805979735667294212),(6,2040039),(7,139103321989175),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,824242848810827809),(16,1139534413735321653),(18,1376296),(21,1040455773166035045),(24,139103321989303),(25,76473634712961211813634100),(29,1613965),(33,74961702855361106359713912),(36,2454424132035447047184275103490052),(37,139104865665144),(38,436884902009806879),(40,2072663),(41,126456051998774),(42,981897982155620454),(43,15975317252734615683097),(47,74960521948436178028371999),(48,8412431456273702166628),(50,7932820611758059298951),(51,8707709976289488240677),(53,10330424401798520537095),(56,10330361346456203501573),(58,1139536614907363414),(60,869299743725125656),(64,84121834545192),(65,6752215462644009041953),(69,3578916077418297106452),(70,6752215479136683458593),(71,1878051626175340564),(72,9003038052394789175396),(73,1031427681042202664),(75,386578382959305066761281567924922548912145),(77,9150296712871999447073),(80,5192923331156408854785504388055160),(81,544953148775776276),(83,8264825971334438985744),(84,1261038133911388167),(85,3914977999496187675971710406951044),(86,68010231742054406217244806),(87,136904298651700),(88,7563894739682481840262),(89,139104933036261),(94,9076811514592278274198),(95,1008889883777048593),(96,1860053720004730927),(98,8264965590069713207329),(99,1139516821348827296),(100,548888),(101,6752215475288392761377),(104,8782545821316575711963044823400470),(105,614075690214249837972197146676),(106,136902083084340),(107,9335043405928150999180),(109,6752215431856810893336),(110,62870636581021727692275848),(111,1139534415145148502),(114,8781713155606768705588),(115,29318960175615746804785177),(117,8412728730129971986462),(118,9150242665829321605160),(119,9187302793755190788129),(120,127008962437172),(121,7140250064340820585500923136253972),(122,14351864157159685283844),(123,1139534415212847257),(124,6896712543703496542627697552203796),(125,103365100077108),(127,2150098845719558013830939430526982),(132,41210631864627630963868935834536304760),(135,3726481021159518445573),(139,3800452653286959759407),(142,1153060608063275196),(144,84122639949876),(147,86321931657268),(148,84122639835188),(149,86321663090740),(151,130857387475110),(152,4058720589364112654367),(153,1139516819469762719),(154,9150553418602596302968),(159,106395802780203535967707161),(161,824242302813110296),(164,1040417283883409501),(166,3579028675657600311316),(168,74356280534688833165500468),(169,963870383936372790),(171,71946615420221892529018204732533178386),(172,93694924139367856106356757),(174,435579043268545366038795617218795034165252),(176,136903627317395),(177,1008893188419747873),(181,16711688345),(184,2064598),(190,1098981673440272436),(191,9076766458802043297844),(193,129661205300313452152299541),(194,19647332230744382502076436),(195,9335151500565344010402),(197,1153051261945897136),(198,1585320401457242144),(200,9039940546092263465166),(201,139101174235188),(202,12544263402265765904390),(203,968374536339898420),(204,91270472073256),(208,1098968479300739124),(213,864777999537676313),(220,106115556941876),(222,136905708011584),(223,633901773380059439514267467926),(224,16711950489),(225,9445872500154771898583),(226,767550632049111352064086294548),(227,71939609662750368669941926),(228,139102986444973),(229,1035947775090065607),(230,139103322161238),(231,1026944424730042468),(232,8701416192573781456079710201258004),(234,20106723535092572172617941517043179542),(235,123160135065756),(236,841892323005242996769425891353),(238,1026913084487180316),(239,841872978125832581925652955188),(243,136904567349401),(244,9683574666995101976991819654781388837570956435476),(245,3726679202632866889745),(253,1031441968183803928),(254,106114013265960),(255,2213848007115335213078),(259,139104932773974),(260,1153060607928934588),(263,1441187618107940889),(264,7181353014),(265,29319919527894322736472084),(266,63473111507745439605254032235312922668),(269,9445795929614452318384),(270,1139537164662710374),(271,96768030212136),(272,1441255795412443198),(274,1130525566757953671),(276,9224385467181551575197),(278,36573917189971610389684249),(280,125905154768936),(281,123624471449220305413021728),(282,124807187431476),(284,8707732500884695056524),(285,2454434025279854960995234027347972),(298,102266460979345),(317,139102583193686),(319,1008893187613794337),(321,9445746397715736240273),(323,711654513232584737),(324,1008893188150665249),(326,139104932896956),(327,8265109719557211693089),(328,136354743648359),(329,22817562677),(330,139101979811997),(332,9445872482559699771552),(334,1008892088639037473),(336,1026900988382969977),(337,136904567431383),(343,95119098552372),(346,92919806599220),(349,95118292983860),(350,125905692565556),(353,774711505958502453),(355,549703412597462412191520178318),(356,1026915284114505781),(358,8817967041336427544608),(363,2398324456700952944660),(374,16644751480),(375,1035923583082487942),(376,1035927981732978822),(378,1139536614907412668),(380,1950092727203307558),(382,549492487027695647),(383,136904567169207),(384,5679337159514505195038023350485017),(389,1098981675117879348),(396,14362280022),(397,421967749321874574138931736313600869203974),(398,1261037034869563414),(399,32038895677780574146494492),(401,1589821248144351237),(402,229254953140244),(403,9335151509363719110844),(404,129757740572709),(406,1396182408629723183),(407,15089914069593136472110),(408,102266259734690),(410,11363464595622852960301),(413,11806353092076122857501),(415,1139516819469754521),(416,140752924811429),(417,105016045478050),(419,1396149973036736519),(421,4464589500728956428319),(422,4464548962834684518420),(433,8302003220901925413017),(434,125359358738473),(436,1013427574372507676),(438,983027153798383299427280789510),(443,125909249400884),(448,9003042535650029117492),(451,9335079443514820132892),(458,1139536612759576738),(459,7674624745370176069774),(463,136353803845673),(469,8195039359760950904449614490247197),(470,1098981675118133300),(471,9335178527112722612397),(477,12282388532),(478,12550823988),(484,102770058100297410422054917),(486,1866130252360779871084523250941964),(487,113945723088179528672485407),(488,139102583504926),(490,1153060606586519697),(493,1040449723704950919),(495,1098976176620339252),(496,1098981675118002228),(497,1107989974219931700),(498,9002857882567748780084),(503,626468994656157425334517776436),(507,6896712543703828633560620225208340),(510,6896712543703496529115800567808025),(511,104465886920854),(515,2892057),(516,8707750515283405938852),(519,1585320401457127441),(521,1270082716897075218),(522,210013230948383),(526,6752265022584633327646),(527,968374535534575763),(529,139102583701558),(530,9076770979996205965462),(543,9335178530961013309619),(544,869298643609600157),(545,436884901539864605),(546,103916399468596),(547,139100906020916),(548,9445746396616225120463),(549,106115557072948),(555,1031424931592904756),(556,139100905906228),(557,139100905775156),(559,7084410015748688412725),(568,14905446628856175190060),(571,9039904516195933970589),(572,210014103363639),(573,1387144423317872660),(574,1139534415682797773),(577,1720435537103675423),(578,16913317929),(580,869298643609600052),(587,105565935550622),(588,1035940627458949294),(589,126456723087424),(590,860291444891828382),(593,69822218365786218780942486),(594,19647332212729983858376733),(596,1121500773102043188),(609,9003042540048075620404),(611,6936691930377273630772),(612,139098758209588),(613,93091826302137192954470420),(614,3911083585281550499844),(615,8120721461),(618,123622995529544924586516488),(619,124804368744580),(628,13691822212),(629,15302434948),(631,139101174472756),(632,13909885416423077429303),(634,125359358795872),(638,229254684622925),(641,139103590449189),(642,126457663250566),(643,1121499673590276148),(645,15436906617),(646,1130533264211607716),(647,96725429056282854917644313),(649,544968543952085017),(654,544953148775776264),(656,609136020532996765649718132870),(657,1013431426018992285),(659,1072082068324585489291119149080),(661,16911859736),(662,15053020595190753755202),(664,923326993851793540),(666,2150175606465101724100679696818222),(667,932334193106534532),(670,986377388634980484),(671,139103724937380),(675,125354527105048),(677,549700692145365843807275499662),(680,16980549684),(681,63476884407359070706900355388371877913),(682,139103590449315),(683,139103255052384),(689,16443547700),(692,16442654772),(693,15302574180),(694,10330469431197724491796),(695,4058720597063177322528),(699,6287759921559154501413065342492678),(706,1387144423317872665),(714,1098981675453677620),(720,28412155107918484628250644),(728,74357940741653817556369460),(729,1031444175261311109),(730,1153060608197230779),(731,1139511321575858228),(735,15302156409),(738,16913473632),(741,29319919473846178935898129),(742,139102583488540),(744,851275997957562420),(746,53175367506875337320618076055888175129),(748,139102583783488),(759,14027366532),(760,1139514621251829812),(763,436893148682518559),(764,12986944727088527310875),(766,968378385771675798),(767,1261043633348616209),(771,1585320401322631197),(773,8412152194057900466201),(776,1585320401255530525),(781,186923151171603),(782,127008023109798),(784,1107986125392363572),(790,4259781443474712086255924619149459),(794,767592648014341266775235551285),(795,71939794170730649237241908),(797,29319845686869884097708052),(799,1585320400450224159),(801,193520556679200),(802,77378373745326066140283042),(805,10330320810210863775751),(808,124807187562548),(812,124805576818740),(814,968361341596360756),(820,7674561691126296838279),(823,2629943),(830,262472608284849956900842233900),(835,8302025743848535490655),(838,77379554463065167250063519),(843,15436906723),(849,129757741613220),(852,3456759802112509794809503356636015011421011972),(854,1139516820878950452),(855,58337607564905675761115289),(856,1139516820879081524),(859,549710363957796167558068674705),(865,1013428126947205273),(866,1823994134646661126),(867,106115556081692),(878,25636462686),(884,1139542110049198132),(887,10293760624173689438274),(893,29319919527907518419558425),(896,127008962699471),(901,1648378493358686254),(906,131407076245678),(908,544952599288422422),(910,1031422181739896884),(911,15090697696477651927065),(912,74960115971417532077940758),(923,124807321936022),(942,1031424930988851252),(944,1153060607525888052),(946,85771907293237),(955,135802303840308),(957,864795044049289269),(959,76473819180403598176731188),(960,274854729019115366590001463342),(962,74356059173768746019111074),(963,945818230016512951721115615260),(966,1139548159778988084),(967,9076897063189559279668),(969,1157564209300668468),(970,4949474988141426546028659145416852),(973,702645111263600673),(979,1153060608667254972),(989,1008889885857587221),(995,9445746397714998091933),(996,968378385771577497),(999,1751936540138848260),(1000,1040435979809374260),(1001,1769950938648330244),(1004,1751958533056086060),(1005,1823994134176776196),(1006,3318039),(1007,1842008532686258180),(1009,77380587606836831250038941),(1010,85772107948053),(1011,135252212474006),(1012,3547445),(1013,3394570222325865824276),(1014,1769972931565568044),(1018,1153060607593439420),(1020,5608481308422950846488),(1021,1441187618913247257),(1023,1441187618913443888),(1024,421964425521710937570674693505602948218884),(1025,1153060608666992819),(1026,1139536612759470132),(1029,3449113),(1031,3514649),(1032,3547417),(1035,3350811),(1039,3514653),(1040,3547421),(1041,1040432130579152948),(1043,544971292596756509),(1044,3547423),(1046,1396146124611641369),(1047,9335083933376794034340),(1050,1031427681043161140),(1051,252559716987521837668862312452),(1054,1139535514053419196),(1055,8301967182756440096913),(1057,1783483730447679532),(1060,1842030525603495980),(1065,1878038431565905940),(1066,3449141),(1069,135805055303732),(1071,3449143),(1073,3547447),(1074,14942340130748496445506),(1077,125358687854678),(1083,3547457),(1084,1396151622304178198),(1086,8032705744873831707122461506551840),(1088,3481929),(1091,16913301607),(1092,1139500876215558196),(1098,819740900598718518),(1099,3449173),(1101,3514709),(1109,136905708314817),(1110,1026900988382969956),(1113,139103657705574),(1114,138548264091780),(1115,9076784491345179041942),(1118,544988887534764064),(1119,3514721),(1122,819735405523927094),(1123,1035908187637710950),(1129,74356059173766546995822742),(1130,9445872497402972487732),(1131,14905446628856040898589),(1140,138548666081301),(1148,8523265057398753345686),(1149,136905708019764),(1151,127008962355252),(1163,1387141674270367773),(1166,14905446626656480772125),(1172,8523413694331284504783),(1173,1697908740726382630),(1178,968374537145360519),(1185,1117012568181407864),(1217,972885831676248197),(1218,711649014467035166),(1224,126457663250599),(1233,495449289687171103),(1235,16980582583),(1239,1040457421293019302),(1249,8191345248066774179987),(1250,1441249191900143648),(1251,436900845062430745),(1253,15053020599040051101762),(1265,13691822229),(1271,96725429056282854917668884),(1277,1878038432035807257),(1281,9335178535360133562461),(1288,8523409190178344132761),(1291,139103590695108),(1298,186923755388948),(1303,7969961814377993674887),(1304,1396163716932083743),(1310,1008928926910234782),(1311,9335065933273747415185),(1313,1116972980930379896),(1326,1396149973305188390),(1331,1338760365869130634451910846971913),(1339,56494056015488096577583333567956566020),(1341,139104663568484),(1350,210013029818430),(1352,1387141674270367769),(1355,3383607),(1356,2547993),(1358,2287643992258695602198),(1365,1589822349669490710),(1370,864796143829500051),(1371,1139534415682314385),(1374,3383679),(1381,16913317989),(1384,869299742987010207),(1385,16913318116),(1388,2531613),(1391,53332421361696),(1392,4058720597062372016160),(1394,8191327264457945718919),(1395,138553901129769),(1396,544988884917018649),(1400,7932964725840985636894),(1401,3416405),(1403,1396146124611772457),(1404,8302007728900203028615),(1406,62870046294216368882516103),(1410,19647332235247982129446932),(1412,227805752716839498075793948684),(1414,7563953288127307718796),(1418,1720442134173589559),(1422,544971293200875552),(1424,4058707070319363227680),(1428,544965795038658580),(1429,1441187618577842208),(1430,1878056573977665561),(1431,3456754351945318668136057155427783325559963652),(1432,67101249760377172994998414),(1433,1387138925356941332),(1438,1153060608197492924),(1439,262470492037476332793191841836),(1442,11363649242107862032389),(1449,9334921796641302503577),(1457,9150310226421875671070),(1459,1040455773166428295),(1461,3416373),(1462,1585320401322631193),(1465,2793781),(1466,141304223694912),(1469,29319919473864321951539220),(1476,1720435537305149471),(1477,210013231210558),(1479,76472675527308123969937565),(1481,1153060609606852796),(1484,1878038432035807252),(1486,1099008066954502340),(1487,1153060608667254963),(1489,14094352912690812010558),(1494,118208439959606),(1497,9445872482559699689625),(1498,2398346975799809458208),(1500,2398346975800010735636),(1502,1396151622304153638),(1503,1153060608197550268),(1507,18135842811238431282331656),(1509,102770058298475037694599188),(1513,1441205211434975263),(1520,1387141674270367780),(1522,1099004218328096973),(1524,193520556802127),(1525,1139531116677685405),(1526,1139536614974398628),(1527,76473634987712128386293907),(1529,1396149973036736550),(1530,1139514621251829917),(1535,1139544861647347933),(1537,75566866777478066511241399),(1539,16980582629),(1541,9445872502354264948909),(1546,1396151622304178214),(1548,1531277205123276829),(1554,16711950551),(1555,11806353092075787255839),(1559,1950076232515354632),(1561,77380587570812985120424005),(1562,186923755470868),(1565,140754200477925),(1566,1787965337157812228),(1567,1121526064957112516),(1568,1873515038850056200),(1571,16980582615),(1574,1387144423049437213),(1576,1008921229388414992),(1579,74357940935341591244529842),(1580,123314344747334449559617602),(1582,117661570228358),(1583,10330424401798990340103),(1584,1116978477548707933),(1585,125354929758238),(1590,1445673074249859080),(1592,1387138925356941337),(1593,125357211459648),(1598,1261083214357930004),(1601,118209782268051),(1603,125356540370998),(1606,1387137825643986969),(1609,16980582646),(1611,1261061223655587857),(1612,1589823998802698269),(1613,126454038077464),(1614,10330613566177009647636),(1615,7563957791726800871560),(1617,1860038327513047078),(1618,1860038327513047062),(1619,436879403981725721),(1620,8117414155484079988869),(1623,29319845686869884097691656),(1627,139104933036248),(1629,864776896871931929),(1633,125354795540508),(1637,9076770979996205498463),(1640,84629271732816998652125189),(1642,126454038732824),(1643,1261030437799796756),(1645,1585320400316006429),(1648,136905574064343),(1649,32038674262801896899411984),(1651,113260906135695),(1652,138548934877277),(1655,819740904289386517),(1656,702645114888167556),(1660,105565935476894),(1665,972895730301067411),(1666,9150553435095270719608),(1668,860288146155643045),(1670,33551491928950896100589612),(1673,77378373722804218773110941),(1675,77379554463065167451390111),(1677,9445746394417134690464),(1686,9445602263832338882705),(1689,1139516820879065248),(1690,7932955736241568268447),(1692,9335183031809378451618),(1696,8781663611061588770958),(1698,126454307168284),(1702,11806353092076257116189),(1716,9335151509363249086587),(1719,85772108734599),(1720,1139516821281816738),(1724,544971292261220383),(1725,1950094376940470304),(1729,762659319474222659128772468740),(1730,16913301573),(1737,16913301625),(1743,7047444454062500708488),(1746,227799103071384259407772860436),(1747,1531279404817424409),(1748,75566940623003356736667826),(1749,154487558275092),(1750,3394507171931082620936),(1751,436886549196644360),(1754,14647012062339038109700),(1755,869291495843684413),(1760,212945636025492529259076435972),(1761,1585320400316006417),(1763,1396149973036507155),(1768,193520556793888),(1770,3579091739246321729556),(1771,36890559731357079220254543251032359048),(1773,32038784983802034472189980),(1775,1720435537305067551),(1776,262474118076930293647676858374),(1777,9150589481488032718968),(1778,1720545485649223727),(1782,119996218070693340481052697),(1785,262470492037476332793527459884),(1787,633901773380108966464039813282),(1791,210013029539887),(1795,1135025315879510148),(1802,1753254225954763819422961832527388271059811970501207703556),(1805,141299458506806),(1806,626471413061253001856599474333),(1808,9335169517714511872120),(1809,14094897806459651350560),(1810,108312969494662),(1812,1396149423549374502),(1814,1026940575633997924),(1822,14905446628855839596585),(1823,127008761110703),(1826,136354743648297),(1829,19647332235236435579551764),(1830,9335169515514481582200),(1831,9335151509363249086651),(1832,9150553435095270621214),(1838,6288235297788053268561628361850898),(1839,138549069095007),(1844,14942340134597927993410),(1845,14610298741271156064322),(1850,29319919473846178935898120),(1857,66498484090639526938181777),(1858,139104932864215),(1859,7674633752569565028492),(1862,11437274089915626545177),(1863,1477290084553752584),(1864,11437445232199360462895),(1869,1531279404817391621),(1872,1585320401456799761),(1874,1585320401457127453),(1879,1153060609606852828),(1885,4501442454832206561312),(1891,1441256888481579040),(1900,16913318009),(1902,1099008066954502308),(1903,5903665252851260727429),(1909,1819512527936544812),(1911,125359358943328),(1916,549495783079452719),(1920,139103322087600),(1921,9445795929614452129967),(1924,9335065933273747423377),(1927,1099004218327728277),(1928,9445746381771072995481),(1930,1387141674270367764),(1932,3394507171931082637332),(1935,436886549196644374),(1938,1531277204183556121),(1941,544953148775759880),(1947,1261043631469527057),(1952,1585320401322909713),(1956,9335047910077265846336),(1965,13691822245),(1973,139104932790487),(1976,9150292209824074612856),(1982,130855843766437),(1988,9335047910074916995096),(1990,999917878961954963),(1991,1153060608197394608),(1992,633901773675279406684966453404),(2002,1648378493358686257),(2003,1387144422915194909),(2006,1022421581635739802),(2009,1108016365720846375),(2016,9076766458802244731033),(2020,9076901588234025877654),(2028,13691822217),(2029,63475357754257671850197139),(2030,12545173132138401669149),(2037,9335151509363181977757),(2038,1720442135247331383),(2040,1950091627557322772),(2043,9076667379610442629270),(2045,11363487112520941248532),(2048,210013029621815),(2049,59847953106111429574983815),(2054,1026943868463743017),(2060,981897982156128310),(2061,138553096519884),(2063,229254953140306),(2074,14905446628856040955950),(2089,860288145685758111),(2096,869299743725289634),(2111,9335065933273747808416),(2123,1116978479696379925),(2136,1116971880478351369),(2138,1108012517094187174),(2146,126456051449897),(2148,136354877866085),(2155,436896996973273113),(2156,77380587633871624093409445),(2159,136354877866025),(2160,7121298999746992775313),(2168,16980582616),(2171,186922479812617),(2182,1008928926910218396),(2183,139103590695076),(2194,19647332235236435579535368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2669526 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a4743809f1285 0x34c3a1874705de 0xf8c3e883ff107e 0x290a069c1090b3e) (w 0x414c2e882bb098e 0x272408480d30926 0x36c12180ef1326 0x20c062808d0196)) (q (w 0x93c4a84083846e 0x5e41b4408d92e6 0xf8c3b78368818b 0x7c14e8287018a) (w 0x772062c083049e 0x17c42ca82af057a 0x124c4ba89590aa2 0x93c062895920a6))) (q (q (w 0x50c00f8083050e 0x2bc14e40c5803e 0x7c04180c5011a 0x20e3868d40803f) (w 0x26544d3841d1325 0x1a5c5f78330815f 0x17c42ca8835055e 0x5cc2d786211046)) (q (w 0x2bc49a8033130a 0x154402889870ede 0xce1dd899512f2 0x362057c7bf0411) (w 0x2cc40f781b704aa 0x231403e80b500ca 0x26844e182751dbe 0x14343d4406582ce)))) (q (q (q (w 0x9d42ce8afc816b 0x196c80c807d013e 0x9d476f407d97d6 0x2312065c167018b) (w 0x2c410180cb036a 0x27c13a89a100fa 0x1945f5865b2032 0x188c80c40658846)) (q (w 0x1b24463407d8c56 0x22d2065c9c9001a 0x135c71284eb221e 0x34c2aa85be81a7) (w 0x155445680cb116a 0x285a065c8b501a6 0x22d415080d309ae 0x364364805481b3))) (q (q (w 0x32c29b85310a7a 0x34c26b8a17115a 0x6c0654055916a 0x29e05f80a68037) (w 0x2b205fc16f1fb5 0x1d7c5ff40ad8a46 0x34e1dd87848197 0x130a06cc7e711a5)) (q (w 0x1b7c3c040db8ac6 0x2ae1ba80aa81df 0x18b2084c6390305 0x1e7c1f74123956a) (w 0x50e08883c8827b 0x920a3c1130aed 0xe7401241558732 0x5be158802482bf))))) (q (q (q (q (w 0x920bac2af0049 0xe940124183871a 0x6de1d380248353 0x920eec3a90049) (w 0x22401241ef8722 0x21e04380248113 0x92042c0850049 0xad4012407f80fe)) (q (w 0x7d616c802483e7 0x92100c2db0049 0xb8c012420385ba 0x88e17080248413) (w 0x92113c2b30049 0xb7c01242298572 0x8f61848024845f 0x92123c3070049))) (q (q (w 0xbcc1774025861e 0x94e17982c2849b 0x752079c10d01e5 0x95658e84a7066e) (w 0xffc25d81f50881 0xfa40bc848d175a 0xa1e111824684e7 0x26bc76c429783ba)) (q (w 0xbac573429b9b26 0x89c123429d845e 0xf0420242a182be 0xa9685a82a10662) (w 0x1db434a806300b6 0x364c76c829b0db2 0xa9202dc9cd053a 0x18e4e6876d0d2a)))) (q (q (q (w 0x6dc0d58d791451 0x8a4123829706fa 0x5e47038953132a 0x1472031c06302da) (w 0x2654042892f0482 0x5b40bc8e0712a6 0x8f20d5c069026e 0x9060db88f9044e)) (q (w 0xd414bcc8300a9 0x90c4748f2a806b 0x21c14b429d92a6 0x27ec2148352852f) (w 0x1bd435184d90076 0x1dcc25188ef02be 0xa5c4a9829d132a 0x6ac1208a29006a))) (q (q (w 0x15ec62e806300d2 0x1db407886950d7a 0x364c76c829b0db2 0x1dbc7e04063939a) (w 0x23dc0138ff08357 0x10cc3b9823b1e56 0x16c031423b8216 0x8ea031c22300b7)) (q (w 0x291453c829b849e 0x6cc28a85f8853b 0x3a4023800b102a 0x19ac2c580988017) (w 0x13340058e6b062a 0x226c7928c190a9a 0x30f454887ef10ae 0x63c0238dc10f9e)))))) (q (q (q (q (q (w 0x44c64c808f1012 0x2b64548400b81d2 0x11c0058dc103ca 0x44c0478809031e) (w 0x1cd4584400b81d2 0x9c0148023079a 0x225c42a8bca8047 0x8c00581e3103a)) (q (w 0x44c0478809031e 0xfdc31e87b68017 0x2bdc5f98d8306c2 0x2a5c55e889710aa) (w 0x11fc0898819103a 0x6dc16582468047 0x217c013caf717e6 0x289c3ed891d08fe))) (q (q (w 0x1eda014c29f0866 0x15341fe8e6b0e12 0x218c01342a59e4a 0xa448282a5113a) (w 0x44c0c78069053e 0x1f6c48e847f187a 0xa92013c433144e 0x214442b8abd1136)) (q (w 0xa401383d28053 0x30f43ed891d08fe 0x242415240278226 0xa642e886315e6) (w 0x1ef46968077124d 0x29cc51089bd131a 0x2fcc1698027001a 0xec421984290052)))) (q (q (q (w 0x10dc421847f045a 0x9e089818f085e 0x2af45f983610f6d 0xff444e889310c6) (w 0x6cc292851f0bf6 0x44c011802703c2 0x10dc421847f1026 0x3343354023885e)) (q (w 0x9e3f88e6b0132 0x78401385490ce5 0x227457988211176 0x8c39884130b76) (w 0x204c21b8113031e 0xd8473587b68047 0x2fcc35484e10e62 0x2af41e98f251832))) (q (q (w 0x201c5b58af3152e 0x20ac23f80231012 0xec46da80f51086 0x10bc089813b028a) (w 0x2dcc74d4023886e 0x2a013c3b1168a 0x2e0a082510046 0x1cc455e88c31c45)) (q (w 0x201c40884371be6 0x7fc54e87eb09c2 0x9c0058f19063a 0x8e128810d0762) (w 0x272a014c6410df5 0x26633986710c7a 0x3360af81ef0661 0x10a07acb751679))))) (q (q (q (q (w 0xe412940438ca6 0x78604080548367 0xffa0ffc11f00a9 0x7fa152c22f02f6) (w 0x5b40d381a3145e 0x2fb41138e1c8347 0x9fa154c75f0dfa 0x33205fc5af017e)) (q (w 0x9fe0d580250782 0xaae14f85270461 0x3ea156c5791321 0xa5a094c12903e6) (w 0xdbc12642af8446 0xf0c0b98c830806 0x87c17881988563 0x101468480248567))) (q (q (w 0x7d419842b587fe 0xae60af821e856f 0x298215fc2310eb9 0xb0e2e182c18aae) (w 0x2cca162c2230049 0x2972016c02f005a 0xbe1c28e3d08e2 0x662167c223135d)) (q (w 0xd0c11e4199856a 0x15c410d42b58802 0x44342828fc88437 0x8bc11181d71f22) (w 0x8e44018561080a 0x12f483081c90df2 0xb4e0b6876f036e 0x34a16cc1b71765)))) (q (q (q (w 0x34e225848903ea 0x4600880170035 0x1641988175043d 0x32c59e40178402) (w 0x3e3200dc6f11bee 0xa5c02a8d03055a 0x6760408087033a 0x35c406c834105a5)) (q (w 0x1dbc0b682d903ea 0x418425790d88403 0x1f24123874f0e82 0x1dbc0ce8201080a) (w 0x6760db8d3302da 0x42d200dc3950035 0x7402a42018406 0x187c009c0130032))) (q (q (w 0x3c047ad40198c4a 0x1d2c066869f221e 0x4459e8eaf0836 0x30a00ec75f0de2) (w 0x2b9436181c706e2 0x13e46a085e90506 0xc450641c78ca6 0xb540ca42ad9442)) (q (w 0xb6e5df910e85a7 0xb760088231027a 0x39216fc04104a5 0x8c435140e58de2) (w 0xa1614284c485c3 0x1a8200bc0170479 0xb8e3af86ff044e 0xb96040808700a9))))))) (q (q (q (q (q (q (w 0x5d42ca42e78786 0x8bc0bd819685d3 0x154422c82e882f7 0xbae197852c85d3) (w 0x4236814104a9 0x1f403242ef87d2 0x1f64af891912fe 0x224172819b017d)) (q (w 0x254c14e8974817f 0xa7610e896c8337 0x90c17742f194e6 0xbbe05d80128487) (w 0x22fc47b8811027d 0xb42e042f391ea 0x13643a981de85ef 0x77e2b186a30d42))) (q (q (w 0x29e450a822d12e9 0x87a181c00114c2 0x9144a9430583de 0x6a48704307932a) (w 0xc2667382468353 0x88c0b682af0331 0xf7a186c69516ce 0x8047878331077a)) (q (w 0x1a5447f82310ac6 0xef41d6430f8022 0x11c40678b1c8623 0x162c296886509aa) (w 0x23dc40883e90002 0x33e2c7825d0ee6 0xc560f782030049 0x82403f81772005)))) (q (q (q (w 0xca42e0420989fe 0x2bcc47b87e907a6 0x3134178431d91de 0xca613a8e8285e3) (w 0xef462b432b8162 0xd0600489488673 0x1f6c362813b1939 0x287a1a1c3e90002)) (q (w 0x1dc53343418682 0xd261188246868b 0x6c21a7cb6719a9 0x6c610c821701d2) (w 0x9fc10bcc8305c9 0x49402a42198446 0xb663e082d884ff 0x3821a8c16d033d))) (q (q (w 0xbbe1318c9f05de 0xcfa1acc08903ba 0x165c009433f8022 0xbbe0ee8c9f05de) (w 0x19650a80651231 0x22406281ff06a1 0x1540928350818b 0xa9420183c305ca)) (q (w 0x31449341ff8ede 0x375a062c223045e 0x19404480bb058e 0x74c50a891900fa) (w 0x654022805480cb 0x49607e811f024a 0x285403e865b00c9 0x842032c16703a6))))) (q (q (q (q (w 0x1f637186df1fda 0xb9208fc11f04fd 0x26520cac205036a 0x24ca0dac98105b2) (w 0x92406c820582f2 0x12ec48581550306 0x24f43b780790352 0x1f4a0c1c93f046e)) (q (w 0x5643fe85c1005a 0xec406483471cba 0x89c10f41a98c36 0xb1e008813284ff) (w 0x1ed21afc1f51ae1 0xc321b3c7af0996 0x318c4c683698ed6 0xaa4009436b92fe))) (q (q (w 0x1a545f582010553 0x14c50a876b0e02 0xdbe008860d190e 0x6641a8822f023d) (w 0x16bc09143718ede 0x124c04082e5023e 0x59c1b781ff06e2 0x1b341b5411f84c2)) (q (w 0xd4402282968247 0x39ac03280c506da 0x1b343218f41024a 0x170c108834b093e) (w 0x18f40b3826115e6 0x23d445f866d11de 0x127c091811f0ee6 0x3242e182110696)))) (q (q (q (w 0x16c7c482a8808b 0x1c0434a8e3f116e 0x24cc3b781790446 0x17d449e8cd50a8e) (w 0x19843b8834b008a 0x4406485c30422 0x280416c8a14808b 0x31cc186849a80b7)) (q (w 0x1f0476c411f8ede 0x2040aa82af1a26 0x9dc0ff837120c2 0x4402d816d023e) (w 0x8e401d86a2824b 0x55635786f5044e 0x8f211cc2d91db1 0x6dc11182c5006a))) (q (q (w 0x1e603c8cd5054a 0x114092893f127a 0x19624f8064808b 0xdc404380bf0345) (w 0x97c091816700ca 0x19611b86610496 0x48c12486cd0189 0x7fc0408297091a)) (q (w 0x16c0b6811f06e2 0x16e022823700ca 0xa3c25182e312a5 0x1a5411186610512) (w 0x11040c140658022 0x1a5471f8065127e 0x16c49e8cd50a8e 0x3872022c011008a)))))) (q (q (q (q (q (w 0x1d7c37882e30402 0x28543b586950196 0x16e0088c8700a6 0x1d7c37882e31c39) (w 0x37042d490f680cb 0x11c3f48af30286 0x3cac47b88ef079e 0x9743b984cf0146)) (q (w 0x11408985c30422 0x260415084a2817f 0x31cc24d82f30446 0x6dc13f40c58022) (w 0x88c0fa850b01b2 0x4dc03480c50332 0x133c08980a31e56 0x28a401a853e81b3))) (q (q (w 0x246c11180c50412 0x31cc24d898115e2 0x36412d8245099e 0x170c108876f0ee6) (w 0x34cc1398306818b 0x36411b80c5036e 0x2fc02d876f0ee6 0x170c10880450302)) (q (w 0xda449840458022 0x3f746618d4512be 0x23dc47787e915e6 0x1a540ec405b8ee6) (w 0x48e3af80bf8de2 0x3514092c7e915e6 0x8ec47b88ef1986 0x32ec0cd8773099e)))) (q (q (q (w 0x84424f805b0302 0x386c00d405b8b86 0x14c0088a01142a 0x47c49f4053990e) (w 0x443e0819c823f 0xb120a1c6611db2 0x6dc0a18223042e 0x16c029811f00f2)) (q (w 0x5e41204079808a 0x330c6a289550446 0x1dcc06c824504a2 0x1e4029876f018a) (w 0x170c108804500b6 0xc9c88740458022 0x142c76c875f0de2 0x12ac332836680a7))) (q (q (w 0x1aac6f08de506c2 0xcf4214842b00a6 0x149c3068f15053e 0x30541a381a902b2) (w 0x170c03e846f079e 0x218c43b83e90002 0x23bc57988f70fd2 0x1143b988ed157a)) (q (w 0x1a44e2821e80a7 0x9746468f2b053e 0x21dc1d880530226 0x1143b988f70fd2) (w 0x447a4806480a7 0x1dac10087011452 0x14c639849b0d2a 0x1c0c7d9892a80b7))))) (q (q (q (q (w 0x2af43208ddf0902 0x8e466a406591da 0x11040aa81b480f3 0x364c34a820100ca) (w 0x31600881b705b2 0x151c4a987c10035 0x1e43b58011018a 0x14c022877300b6)) (q (w 0x4004060831e80b7 0x16f433287310dba 0x20440168cd10b82 0x23b455e88ef15e6) (w 0x1fa4646833d0226 0x144c1d8877311ee 0x4366804880f3 0x16c03c86d307d2))) (q (q (w 0x14e02281d300a6 0x35144ba82ab0a7d 0x313403e83cf1986 0x23dc3f483e90002) (w 0x16e3b988ed157a 0x46418e86f11db1 0x1e62858d450c2e 0xa7c4b081191651)) (q (w 0x1d7c29f80cb030e 0x9ac6db40c58022 0x26540d48917036e 0x254c67489751452) (w 0x1a541008065018a 0x2bcc47b87e910c6 0x318a032c77311de 0x364c19f86170c0e)))) (q (q (q (w 0x1942a38c731986 0x1dcc03c88f5117e 0x1dac2e1805b0762 0xec43b9805300f2) (w 0x1a6c532405b808a 0x4661822d1e4a 0x33a417b406587d2 0x19434c853f0092)) (q (w 0x16c0898c8d053e 0x2bcc02980790d56 0x447b88ef0fd2 0x1141f483b10ee6) (w 0x7c45868012808b 0x2e435b822b0cb6 0x5e45fa845d0926 0x14e0088beb04c6))) (q (q (w 0x2ec1cb865b0a95 0x4413181790b2e 0x199411989ca80b7 0x8cc29640658c7a) (w 0x1e6319858d0cce 0xec3ca81b30169 0x1d7c3d4820b0e96 0x2fd4058820a816b)) (q (w 0x2e7471f8b670076 0x4437b875f0d2a 0xec7ad8b9c8077 0x32c29f86f10ebe) (w 0x19a4315832a8077 0x14c5f580610026 0x4401d898b00b6 0x34342418b3e80a7)))))))) (q (q (q (q (q (q (q (w 0x2c61d9818480c3 0x21d440588bf027d 0xf0415b40b990e6 0x31620183ff0666) (w 0x69a06cc16d0409 0xb9408fc26102ce 0x2a64748414382c2 0x162c67141558e3e)) (q (w 0x18f457081171642 0x98c177411788de 0x5620c2c0690307 0x11bc02684a70cde) (w 0x24241ab82f8830f 0x18f438487b51642 0x230c04c419b88de 0xcbc59f81570b12))) (q (q (w 0xbba0abc42b0862 0x24b44c9808917d6 0x67611b825f0496 0x24b208bcd0d022d) (w 0x61679b818f030a 0xf5c53484d90a05 0x2dac0898b2d1732 0x21242c480988347)) (q (w 0x21d446189ef167e 0x2024407881116d6 0x11d44c98beb030a 0x44c5208a7508d2) (w 0x129c0d188708133 0x230c1c58056834f 0x213473a867100ee 0x2cfc3f68e690b12)))) (q (q (q (w 0x2c40d38431206a 0x44c5208a750132 0x11d45b181fe80af 0x6c203bc16d08ca) (w 0x2c84484835b1052 0x186189870700c2 0x18204cc0110431 0x1c1457041a78c82)) (q (w 0x10fa0d4c63d0b12 0x6541a841b18e9e 0x6c40d5822f1ee2 0x124c8298bf50df2) (w 0x440b6826103fe 0x9740ce8950832b 0x56c405864a833b 0x129c72583b510e6))) (q (q (w 0x2a34512415b960a 0x22ec45c8af3157a 0x162408b86710db6 0x40d459f88d11cd2) (w 0x2ee40588431065e 0x11bc1d88a4114ea 0x61c1e58156822f 0x290453a8117020e)) (q (w 0x4c47d285f6822f 0x1540dd8fac8263 0x160c2be80b70d76 0x27419882c90612) (w 0x9d465480e301c2 0x164449681dd0112 0x1a643b581310b0e 0x190403086db14e2))))) (q (q (q (q (w 0x74c24f8993092e 0x233c18b835508de 0x284c0cd886511be 0x2760088a751482) (w 0x29ec1d786f11c39 0x3be4364878314d2 0x2de008835517ea 0x2b844618fa51af5)) (q (w 0xd6449640e38ce2 0x2892098c5870b22 0x304579873102b2 0x12ac4378871152e) (w 0xb94177892d0706 0x4c407186311386 0x2fac13080b70db6 0x233c46f809d041a))) (q (q (w 0x2fd44e58865102e 0x254408b83550336 0x29d430a860f0b86 0x1834237819d1482) (w 0x1b6a04ec0111426 0x21943ef88cf021e 0x5140cd80b71396 0x27454e80570276)) (q (w 0x183c50983b108de 0x6745208a750c2a 0x14d4026409d8c1a 0x1dc53889930352) (w 0x15c4a88099032a 0x290453a86150c1e 0x15e04e860d033a 0x190403088171395)))) (q (q (q (w 0x65453889930352 0x183c0e989510132 0x6745208a750c2a 0x15c23983170c1a) (w 0x1d2c1714061813a 0x29ec37887a91c3a 0x1de0088bf514d2 0x2024052806710a5)) (q (w 0x6144a1815f0df2 0x18740bc8beb0946 0x19e00881130446 0x2b844848519185d) (w 0x2e4107835d1712 0x44c03389930c82 0x6745208a7500c2 0x13745fa809d08e6))) (q (q (w 0xd5403b86c914e2 0x15e008860d00ae 0x56a030c1871771 0x13410881a90dde) (w 0x1c445f2801280cf 0x1de39687250e96 0x21d202bcc4700ad 0x27612b833b03a2)) (q (w 0x1752052c6f10e4d 0x2de43b88110fd2 0x15e623805718c1 0x17ac0a140e394fa) (w 0x314775410f92a6 0x1a8a062c01108ca 0x57c37a82270812 0x2cfc40b81a6822f)))))) (q (q (q (q (q (w 0x10c421581a91396 0x1854307804d08ea 0x5bc03482b88277 0x162402a83311cea) (w 0x21941e183c103ea 0xa9420183ff1cd2 0x9743b38465018a 0xf0420140c58022)) (q (w 0x50e00890530662 0xd540a18117110d 0x2c42148431167e 0x5e406280670352) (w 0x29143b385c3142a 0x9740068a7314f2 0x55459f40678226 0x6a405884311396))) (q (q (w 0x19c1d8846f00c2 0x1854089813b132a 0x97467481d30c1e 0x29cc53c8a450b86) (w 0x92c09d4067801a 0x33a40e9810f132a 0x29cc53c8a4500ce 0x15e02b80e3001a)) (q (w 0x2bcc05f40678da2 0x20245348a7b16d6 0x44c12e8cd70dae 0x2c602b8a7d14e2) (w 0x3fec68680650aa5 0x2af443a86f10b0a 0x203c5348a7b16d6 0x335c36b8809100e)))) (q (q (q (w 0x9745208a750c1a 0x25cc08986150c1e 0x15c53e80b10c2e 0x1c0c1c489a28163) (w 0xca45f28f7d125a 0x13427482530852 0x14fc3788b9d0082 0x1b5c5348a7b0d2a)) (q (w 0x94a05fc0fd14fa 0x2e7405a804108ba 0x29a453d853f0de2 0x2fc4c982610dae) (w 0x183405ac0fd14fa 0x25cc058895100ae 0x14c50940bf8c2e 0x24b458a8b8904ea))) (q (q (w 0x19420787830e06 0x2f9422e83af1efa 0x94c43888bb1206 0x1364020885309d2) (w 0x14fc3788b9d053e 0x1b5c5348a7b0d2a 0x290453a80570c1a 0x25cc058895114fa)) (q (w 0x19c53880bf0c2e 0x443c16f8c3e8083 0x14e3788eaf0e96 0x1f8c19086d714c6) (w 0x1d643dc861712da 0x3402b860d14e6 0x15c36880110082 0x14e3dc80528083))))) (q (q (q (q (w 0xd9202bc21d14b1 0x54158405380a6 0x171200ac767001a 0x13d2032c041188e) (w 0x19e0068a5903ce 0x302a058c07b18d9 0x1be452b87a10e96 0x1d643dc80530dae)) (q (w 0xb8c0fa814280a7 0x4a05fc73707fe 0x195413387c720fe 0x30cc4fd40c58f7e) (w 0x63c5e38809053e 0x10a43c480c50136 0x29a417a8eaf0de2 0x2544089807b0dae))) (q (q (w 0x26c63e40e38f7e 0x77432a8043193e 0x17fc4968ab704fa 0x20a04dc9510226) (w 0x31400980c309f2 0x2adc19887e308ee 0x1be43b582010056 0x4743d38a710086)) (q (w 0x68c21486c9015e 0x74534809b1012 0x444a887bf01c6 0x2c605884aa8107) (w 0x10452f860d0105 0x30e0328a7d00ca 0x28434485990085 0x9e453e80a18f7e)))) (q (q (q (w 0x10452f80c30bd2 0x117a061c0650c1a 0x16844c940e399f2 0x42c21986310caa) (w 0x4a087c97312a2 0x1efc23e81c30892 0x68c43887fa8277 0x28fc4c9843314fa)) (q (w 0x68c40485ff125a 0x25cc4a8843314fa 0x10452f80c3021e 0x1292087c60d00ca) (w 0x1c54509872906fa 0x6ac50941558bfa 0x1c8c1be86b9094a 0x2e7c0df81550e5a))) (q (q (w 0x5b439041558dee 0x1dec0718155026e 0x19ec4c980af08ea 0x194c32a8043046e) (w 0x127c09d80a10f7e 0x18340aac5e912e6 0x19452f810f0186 0x1060328a7d0082)) (q (w 0x1962c8825b0b95 0x1de75786f100ed 0x28a4455800d15a5 0x30e3b38041188e) (w 0x50c087c1f507fd 0x56e10d85e482af 0x61e132848f0981 0x2e3a0cac08b1325))))))) (q (q (q (q (q (q (w 0x61e0088455030e 0x264c65386451425 0x72422a81b7030e 0x3d453486d70022) (w 0x11544a8860d16ea 0x289c52f861712e6 0x30c53e80410186 0x3c0188a128187)) (q (w 0x289c0c3ca7d0063 0x3094061819b8082 0xb6463040c38186 0x3d422a8c60834f) (w 0x69c7228a270c1a 0x10451380c314fa 0x3dc53e40f594be 0x3d60cd80f4834f))) (q (q (w 0x17ac3b38cb71451 0x3d40b580410337 0x2c0c440418186 0x30e46183231022) (w 0x8c00585a70fd5 0x2e0858251004e 0x8e08582510185 0x19cc53485871f1d)) (q (w 0x290401182510016 0x2e2e1804114ea 0x8e26f80731b5d 0x2dd44b981b70015) (w 0x12f2013ca7d093e 0x1234061c3ff06be 0x30a07ac01102f2 0x16747c840c38022)))) (q (q (q (w 0x1c5451e81910e52 0x12bc0e486f903ae 0x64600890610916 0x34140fa80850049) (w 0x64425e80c31ae2 0x2dd407a828b0bea 0x4469981b7093e 0x297c0138a1314fa)) (q (w 0x2c52f402592a2 0x127c5ba80f51426 0x2e4a88973036e 0x8f4145807f0069) (w 0x6dc11182c51a66 0x22c50940278022 0x297c0058993004e 0x944a889730216))) (q (q (w 0x994163400b94fa 0x297c08981950016 0x8bc202402592a2 0x107c0b78d0500aa) (w 0x7e40f6880306a6 0x41840e486f903ee 0x284c3b78d33097a 0x127c22a8b75004a)) (q (w 0x2e008800b036e 0x24b48588591195d 0x2e0058a7c804b 0x22ec1918af314ed) (w 0x290453a809c804f 0x25cc0858a270866 0x336c33e407f92a2 0x230c2878d4d0cda))))) (q (q (q (q (w 0x203c4088b6b10ea 0x216219825d1012 0x37041da80e91b49 0x15b40c7804700e6) (w 0x10cc12e8443010a 0x29d402085c30216 0x289c4b9807f1482 0x11e52f89510016)) (q (w 0x2fa41ab858d05d5 0x2e2c2538b2b0ce6 0x2af443a88c3182a 0x201c4078811152e) (w 0x612039c46f04ba 0x329c039899317d6 0x9745208a750082 0x297c5138a7d0226))) (q (q (w 0xd7409c834480ff 0x20442558189031e 0x10c42b788c310ee 0x13423a864116da) (w 0x136406b408b84ba 0x250c034809f1b5a 0x98c02d82ef1c9a 0x22c4c98179116e)) (q (w 0x17d4089802514fa 0x289c12e8a410082 0x1fc509876f14be 0x2e4a8800b008e) (w 0x264c513826f0265 0x230c53e8b6d010a 0x9403d818f1022 0x2c5208a750082)))) (q (q (q (w 0x25440858a5f04a2 0x4469640258022 0x19cc2c48078808f 0x203c40888751186) (w 0x1ec02dc213031e 0xa7c4178a7c80ff 0x16ec2148735191a 0x13645b58af3011e)) (q (w 0x44c66b8dad1012 0x21636b8a6900f6 0x289c5ba8455008d 0x96c4c9892d14fa) (w 0x2c0208085048a 0x944b9895114be 0x29d403f4025944e 0x10412e81131482))) (q (q (w 0x2c52f8951004a 0x86c0c585da8017 0x2e4c72687430e9a 0x11543788395167a) (w 0x4419840258022 0x1fe0088ad0808f 0x1742042c01117e9 0x446b8408b8022)) (q (w 0x30e00885f0813f 0x1dfa06bc0111c39 0x4450840e98022 0x4ce008905281eb) (w 0x1f8a09cc0111a71 0x445a9416f8022 0x62600888d4830b 0x5420c5c0110729)))))) (q (q (q (q (q (w 0x4406341518022 0x4f6008813c818f 0x5a066c0110199 0x4400d40178022) (w 0x34e00880d28037 0x2a008c0110569 0x24b20c3ca27030e 0x164c2ff872d03ba)) (q (w 0x740d18e211012 0x61c00587bf0de2 0x25cc2198a7d12a2 0xa1c8644191830e) (w 0xf5c0ee8a13053e 0x1fa403490b1189a 0x369c26e889d1b5a 0x29a421989510216))) (q (q (w 0x1044b9808d0322 0x1efc00e4191830e 0x2c53e8629032b 0x36ac04d41a38322) (w 0x2544020811309ba 0x29a453e81870016 0x202204dc1910346 0x42c2198cd7011e)) (q (w 0x61c0208973011a 0x20a04dc9510136 0x61c005809b0c52 0x3264339400b94fa) (w 0x26e2e180608107 0x852085c43304ae 0x6b42a680950e62 0x7942e08c19035e)))) (q (q (q (w 0x20845798abd03c6 0x19ac46188bb1172 0x190411f81190b22 0x27c01e80aa812b) (w 0x31c262819f048e 0x6dc14080890532 0x27c01c8d9e807b 0x31c2628135048e)) (q (w 0xa04044803d0532 0x137c3544039836e 0x170461a82d50296 0x2bcc1f583ed07a6) (w 0x230c45d88630fd2 0x2543358437085e 0x120401c892d0b22 0xcfc4c9823f0c82))) (q (q (w 0x290453a804116ea 0x25cc08c83b1144e 0x1b4453e800b14be 0x22ea01eca711426) (w 0x6c3358a69064a 0x58c32085910232 0xcfc01c8993125a 0x297c4b9804116ea)) (q (w 0xe653e8a270016 0x2dd404ac01b1c89 0xf401c8a7d144e 0x264c0c28a7c8073) (w 0xe400583e900be 0x289c00581a7144e 0xf612b82d68073 0xec408181151001))))) (q (q (q (q (w 0x21bc16a8a97007a 0x110c237833b176a 0x2c0c08a410b86 0x25cc12b83b10866) (w 0x25c4c9403d8072 0x346c141826d125a 0x55471085650ca6 0x290453a80410f7e)) (q (w 0x2c2f489730866 0x2a5c40f8e9114fa 0x464626885110ae 0x297c01c83b112e6) (w 0x13a201eca71007a 0x87c35180870932 0x124c099815f044e 0x1e202fc6f1017e))) (q (q (w 0x20c3368be910e2 0x95c2198c99011e 0x17c14840798232 0x1e453e805f94e2) (w 0x290453a84431326 0x284c3b7816d14be 0x2c4b98039007a 0x2e4c14840838082)) (q (w 0x1d343aa840301c6 0x388468d842504da 0xe424f87bf02aa 0x17a40b6876f14e2) (w 0x2c01e8a130106 0x260c11486a4807b 0x3e3402a873f0ea2 0x1dbc3298ae5084a)))) (q (q (q (w 0x297a04bc5e902da 0x27e01c89730216 0x2c04f80991425 0x10403c40838106) (w 0x25cc01c8a751482 0x29f203cc08314be 0x1c340e3403d807a 0x1efc0aa8e210107)) (q (w 0xf400580790072 0xb6453e403994fa 0xf6513800b0072 0x250c3a1874d02b5) (w 0x62c3788b931bc6 0x1f0422a829517d6 0x27e86f803c80f3 0x30540d4815905a5))) (q (q (w 0x1dbc02f40ab88de 0x218c57980ab1426 0x4c433988c31176 0x1042e1819d17d6) (w 0x83404f8a7114ea 0x29f400581670072 0x1c1c27e8b3e80bf 0x10ac0d487311176)) (q (w 0x2b7c336856f0862 0x1904026847505fa 0x1b4402f40bf8496 0x290402080bf1326) (w 0x297c538809f14ea 0x29ec3788fea80bf 0x17a457c409f94d2 0x29f431480a0818f))))))))) (q (q (q (q (q (q (q (q (w 0xe400585e904f2 0x378202fc05f0143 0x21e45de8de5009e 0x21dc4318abd0956) (w 0x4c433988c31172 0x26c5f584310856 0x1042378a7d033a 0xec4355803914ea)) (q (w 0x17c04c8a13007a 0x309a027ca5f0016 0x53c43b88291c2a 0x10ac461811b020e) (w 0x19b46ea8aab0862 0x2904320804d15be 0x26e236824b14ea 0x74c020804f1326))) (q (q (w 0x284c52f803d0072 0xf602f800b0132 0x59c01c80791c89 0x13e01e8a7d0016) (w 0x136444e80b50b81 0x284c14f8b9d0a4e 0x32c01d853f0de2 0x1042e18a6914f6)) (q (w 0x83401e805f0302 0xe40278a2704c2 0xf2005ca5f0016 0x29f4005803b8dae) (w 0x17c3e080948017 0xf601e8a2714fa 0x35c2d985ef1ef9 0x1bc404f8e3f173a)))) (q (q (q (w 0x284c53d80cb0a7e 0x26c53e84290e06 0x190423a804d0ade 0x29a434a824b03a6) (w 0x10401d8a690e02 0x264c52f805f0072 0x2e050803d0016 0x2ac0c7806d004d)) (q (w 0x22ec431881115e6 0x97431d86731186 0x23c6204027817e 0xe60898433049e) (w 0x1b0c68b868d0395 0x1e6c16b403b84da 0x3f6201ec7e51262 0x89c10f86a30932))) (q (q (w 0x136190815f0dea 0x13e3b388ab0379 0x17e0068c9314e5 0x311c443406d8ece) (w 0x2c027806d80da 0x29cc214828c809f 0x19ca03cc00d00c2 0x226c0c785c10a2a)) (q (w 0x23c42b88091176 0x256089825d1522 0x2b7c0d4871f18b1 0x44c2378073004e) (w 0xfa4000825d14f2 0x1e404a8429051a 0x5e40ab402784ba 0x2fc02689950266))))) (q (q (q (q (w 0x1d9c0068a15148a 0x17c62385c30422 0x17e3b385c3004e 0x1d9c02f8c930b89) (w 0x1cb42cb8f8880bf 0x1840f78077014e 0xa343788429010a 0xf44a98beb0f72)) (q (w 0xa8c4a3875b0b86 0x50c099810e807b 0xf449e80d9009a 0x252c4a380bf1266) (w 0x3402f80c9129a 0x16a01ec2a30ece 0x1ec12e8a370226 0x170c01382110da2))) (q (q (w 0x1c8a013c03d001a 0x202438885ff18a2 0x18ac311808f0026 0x1bc40298429010a) (w 0xe44b487b9051a 0x1eec2e282a300f6 0x326c01e82a3004e 0x2c036800d007a)) (q (w 0x692013c04f0082 0x59c08f85210eca 0xf60b5819a8073 0x29cc53c80bf1329) (w 0xb943be873f0072 0x17ac3b3800d21e2 0xf40b081810192 0x347b584848073)))) (q (q (q (w 0x19a01cc0390bd6 0x2c01380390382 0x88c35e400b8082 0x101c75040278d2a) (w 0x2c1764039992e 0x1a40c190b0807b 0x13e07681828083 0x88c20282e70331)) (q (w 0xe242fb40538eda 0x81c52a405b8b22 0x1c01e800b00bf 0x295c1c38f088017) (w 0x1c18c403d924a 0x19e1a38de080c3 0x29ca013c76d004d 0xa6c005406d9166))) (q (q (w 0x1de3988a2480e7 0x20da03cc6d90015 0x11452640859bca 0x2882047c00b14b2) (w 0x256539802105e2 0xf6a04dcbeb0189 0x8f401a8b670ea6 0x27e11181b703fa)) (q (w 0xa7404a80730559 0x1fa476c8a37011e 0x1ce005877311ee 0x23e530812314ad) (w 0x11452a81231495 0x23dc3f486d3011e 0x2c3b988ef15e6 0x18c50a408f80e6)))))) (q (q (q (q (q (w 0x1efc065801c80c7 0x8dc12c803c812b 0x33440758c730866 0x12441680211522) (w 0x23dc3f4881110c6 0x86330800b0ee6 0x2adc1ea864f0025 0x17fc4b5892503ba)) (q (w 0x27c30e8c73016e 0x2540108c870446 0x1b4c06f87bf0ed6 0x2bcc14988f71022) (w 0x86005877311de 0x304205831b063d 0x45c39881db008e 0xa9c21485bd0b82))) (q (q (w 0x31c40548cd1005a 0x23b436980491522 0x23dc3f4881110c6 0x1dcc4778af30526) (w 0x80403181130016 0x29546c9876b0d2a 0x2c039808f0042 0x29e40928a648043)) (q (w 0x8447b88ef14da 0x1c00586d30ee6 0x2852010c00b0db2 0x1b34010402d8846) (w 0x63443240218016 0xf666d86111cd2 0x2ca414f853f12a5 0x8449e800b1296)))) (q (q (q (w 0xf612b803c8093 0x11c02a85af1805 0x1d7c17182290272 0x1241a789530a7e) (w 0x2c2a386950402 0x844a589450ed6 0x18e3e0801a8093 0x1ce21883350ffd)) (q (w 0x252c02280950f75 0x842a38049128a 0x12601089530016 0x84024805112a5) (w 0x2c36c800b0d9a 0x29cc02b896c8043 0x11bc0338c148093 0xb2c3188ba280af))) (q (q (w 0x218c2378c150c6a 0x19e4768abd11ee 0x842047c1331a69 0x1c527409f800e) (w 0x2c04c886a8143 0x29e005850b0042 0x15ec029816918b9 0x1db401382cf061a)) (q (w 0x6400e40278042 0x29cc52c80970f7e 0x84053802700da 0xb040e68a54803b) (w 0xdf411b82cc804f 0x3c04318868f0e46 0x4c09d85990dee 0x70c23780830032))))) (q (q (q (q (w 0x364c07b87bf18e6 0x7464380210bd2 0x2c777800b10d6 0xa1204bc00b0a16) (w 0x6dc3e58f11093a 0x166434340a781ea 0x2b438180130f6a 0x25d435e80bd04f2)) (q (w 0x21e47d382cb026e 0x1fa455e84ff182a 0x23dc476806710c6 0x285423783b10ee6) (w 0x80405380951452 0x1dac00586950e02 0x1ea2033c0210bd2 0x1e2c5f084290196))) (q (q (w 0x23dc023829f0fd2 0x1d7c37882e30a7e 0x282453087730402 0x1a54013876b00ce) (w 0x7604b801d0016 0x70c01d88271319 0x12407b87bf1442 0x296452685e914e6)) (q (w 0x76010800b003a 0x2c00e80030585 0x9e0b280528007 0x186431f836101dd) (w 0x181c11f8bf31716 0x2af445f84811bbe 0x23b447a898710c6 0x29543b9833f11ee)))) (q (q (q (w 0xc01081810192 0x1dc525403b8016 0xa7c02b853f0182 0xd1c0a3852708f6) (w 0x11bc1a5807309e2 0x3240b880a10bb2 0x21dc47680210302 0x2bcc47b87e910c6)) (q (w 0x1aac001877311de 0x1aac00180450016 0x28c401d40498016 0xcfc16c83d10b9a) (w 0x218c024802102e2 0x2c355877311ee 0x2c3558003008a 0xf3c01383d08077))) (q (q (w 0x27c01685d90ee6 0x840c080c902e2 0x2c35580030076 0x9e02881708043) (w 0x9c0b8806310d5 0xc022800b0042 0x1b2001c00b0d56 0xe00580030d9a)) (q (w 0x72010c00b008a 0x170c00580210d9a 0x2ec00c40038006 0xe03c80028017) (w 0x111c2da401d8672 0xc0fd40218006 0x4bc2c38e8e804f 0xee00690c4805b))))))) (q (q (q (q (q (q (w 0xc2b18a0303bd 0x116c3cd84a6808b 0x443c3a580450852 0x532024c0030de2) (w 0x48405287f90b0e 0x5c11e80550dd2 0x111c07e803f03de 0x194432c84d90186)) (q (w 0x8c4378910f05c2 0x21c159403f8006 0xfc295405380aa 0xc295403f8006) (w 0x30c727804680af 0x32c07288ff0e1e 0x15c37886d114e2 0xc01f85630db2))) (q (q (w 0x126a01fc03f073e 0x8c442d830f0012 0x216c1878cd50006 0xfc36c80030462) (w 0x25440048a2680c7 0xfe001803f00c6 0x194404083050185 0x68429f910f00a6)) (q (w 0x14e00182310ac6 0x278a01fc007007d 0x272a031c3e5107a 0x161c034867309aa) (w 0x1c0c165872b0692 0x104423c8e291c46 0xcdc11687cd1bb6 0x129c024837d065a)))) (q (q (q (w 0x19842378b2b00fa 0x8c412e849f0302 0x23dc408886310ee 0x23b455e88ef15e6) (w 0xc3b988f5117e 0x116c3a580448093 0xc11886f1221e 0x1b644a8a1500cf)) (q (w 0x18f40338cef01f1 0x1b43368673142a 0x23d44088af3117e 0x283c3b988f711de) (w 0x60412e80010092 0x42447a4049807e 0x435c507834d0ee6 0x1b436c804880db))) (q (q (w 0x388c7d24049807e 0xbc208847905a2 0x1f459584a71c7a 0x1b646f825d08de) (w 0x213c26a806f0715 0x39ac73489cb187a 0x376c20890011c46 0x1ce00183370c2a)) (q (w 0x33c362884f0715 0x22f4339863d01f2 0xcb419b814500e6 0x9542538dc7045a) (w 0x11bc03e8b2b1ba2 0x2044431887704ba 0x2af44778af311ee 0x1dcc47a88bf11da))))) (q (q (q (q (w 0x19441bb807e80e7 0x6dc36382650976 0x8c45148303132a 0x453c822d0006) (w 0x8b44b040778cc2 0x1dc40280671446 0x1dcc4778af30462 0xfc57480010092)) (q (w 0x285403bc6d90006 0x201436c823080f3 0x12403b8a0100f2 0x374418040498006) (w 0x1e61c080fa80ef 0x443c170875300c5 0x8c453e86f108b6 0x1e1a031c0030ac6))) (q (q (w 0xe148928631157a 0x2c403d8225100e 0x35c1aa85f519ae 0x1c7407e82bd00aa) (w 0x6c42378793075a 0x116c26487a70f52 0x1c53e8a530de2 0x60433085630c1a)) (q (w 0xc12e81d314ea 0x2af443a806c80f7 0x39a4403880f152e 0x19b45f4864300ee) (w 0xbec017406d84ba 0x20445958c5f0686 0x230c191887710c6 0x97403d800700da)))) (q (q (q (w 0x4509806314ea 0x29f2017c049007e 0x17d401240638092 0x289c031804b0f82) (w 0xfc0c08661005e 0x36d40e240258092 0x10b45958de51086 0x21d44308907086a)) (q (w 0x29d401181d1013a 0x8c2011c2510c2e 0x20143e0801b21be 0x8c5138a7d0006) (w 0x944b98181212e 0x124000803f1426 0xc603852a8037 0x201c09f40238036))) (q (q (w 0x960a08aab194a 0x11bc53c8e5f132a 0xc2228310805f 0x4ac01b80da807f) (w 0x33400b821f00aa 0x8c42b1865d007e 0x10a403c40178006 0x5c4ba810d013a)) (q (w 0x8c46038a79005e 0xc003805f0ac6 0x346038484802f 0x1d9c47d80d5002e) (w 0x5e001800700be 0x400b8c071429 0x1da00bc01b0046 0x21d440588bf0c86)))))) (q (q (q (q (q (w 0x17a00dc25d10e6 0x164c16e4023800e 0x251c3df81950032 0xbe001801700a6) (w 0xaea01bc0030759 0xc1f0403f8006 0x14e00180fa8093 0x10f202fc0030241)) (q (w 0xc2a840638006 0x1de001856280db 0x111a03cc0030775 0xc277407b8006) (w 0x21e001845a8103 0x12a204ac0030ad1 0xc2d840978006 0x27e00185b6813b))) (q (q (w 0x141a045c0030115 0xc06140a18006 0x29e0018620814b 0x1ab2054c0030cb9) (w 0xc35840ab8006 0x2c60018dda815b 0xc2a05ac0030c15 0xc22b40b78006)) (q (w 0x2f600187608177 0x3a205fc0030eed 0xc3c640c18006 0x316001878e8187) (w 0x2222066c00310b5 0xc26440cf8006 0x35e001818881ab 0x18da06dc00301e1)))) (q (q (q (w 0xc0cb40df8006 0x3a6001815081c7 0x23fa075c0030325 0xc09340ed8006) (w 0x3c600181b881df 0x4f207ac0031009 0xc11840f78006 0x26001800881f7)) (q (w 0x5f2019c0030065 0xc11a41038006 0x42600181f2820f 0x5d200fc003003d) (w 0xc0bf410b8006 0x39600180e4821f 0xafa049c0030125 0xc09441138006))) (q (q (w 0x45e00182e8822b 0x34a08cc00302f5 0xc1a040d38006 0x1b4401780568007) (w 0x1f140668c3a8237 0x1ec40528d68819b 0x39406587030e1e 0x2af402b80770de2)) (q (w 0x28743b9846f11da 0xb04006800914be 0x46c00b8a59128e 0x37c38780468197) (w 0x1b6453840df81da 0x1d401082a301be 0x1c378802f0f7e 0xbe08d80cb00ae))))) (q (q (q (q (w 0x1d2c00284290089 0x3ec033910f12d2 0x23bc57988f710ee 0x1b3c23786f10ee6) (w 0x1b4407d4005802e 0x5c0028a1d01ea 0x1600b802f14c2 0x743d485590025)) (q (w 0x2e7406f807b0f16 0x292437887010ed6 0x5c03b800714c2 0x5c0028a590d2a) (w 0xbe3b380b2800b 0x1452f801714c2 0x1600b82c1002e 0xb6c00c859301ed))) (q (q (w 0x11607d87bf032a 0x11453e86ab1db1 0x406a033c0050546 0x3b7402386f3003a) (w 0x3b4380876b0402 0x1dc0338a730d2a 0x76002804501f6 0x1bc43df802101bd)) (q (w 0x1b4436c8a7114fa 0x76002801d0546 0x140b8805100e9 0x3ec0664005803a) (w 0x28240228a14803b 0x284c36c8005002e 0x1400b8a090546 0x284c01d801c8043)))) (q (q (q (w 0x14504802102a6 0x332c5464005802e 0x171453e40178b46 0x8602f8054803b) (w 0x1c013876f0021 0x1e402b80a503ea 0x9e002809301f6 0xee05281f50021)) (q (w 0x24c07d807914fa 0x3b1c2014045800a 0x28c47b813710ee 0x24c21480790ee6) (w 0x1400f811301fa 0x397c23a89c680a3 0x105c04b81790066 0x29844ba804d008e))) (q (q (w 0x440fa80a50116 0x1dbc02880450546 0x24c07d80db00f2 0x142022c027000a) (w 0x1840b8910f0e8a 0x9e07d8027008a 0x1e4069803b1451 0x9c002809301f6)) (q (w 0x5c40568a1a8077 0x14003803b0ede 0x3942013c02701f6 0xee232840308ea) (w 0x190420a8ea50161 0x11e36c8026808b 0x202c45f8ded10f9 0x268c43988750e0a)))))))) (q (q (q (q (q (q (w 0x11d456f8641041e 0x22e407c8672809b 0x9a028c8071126 0x36c538805f8da2) (w 0x15a023c047000a 0x2dea017c047005e 0x17402c80dd0b0e 0x15409680fd01c6)) (q (w 0x10a405080491c0e 0x16c1be87fb125e 0x1714320804d0172 0x1dc0598a4514e6) (w 0x1dbc00f80db00f2 0x541f485c30422 0xbc0c08047000a 0x2ec6b74015804e))) (q (q (w 0x38c0538133049a 0x1dc0bc809d012e 0x143b7802701b6 0x124368898c8093) (w 0x36c0178181002a 0x560138005008e 0x5c445986cf0095 0x54002802701b6)) (q (w 0x9c00a8022804f 0x5402f8a20802b 0x11a00ac00501b6 0x16002801505fe) (w 0xf46a683ab1639 0x4240f0819e802b 0x33c05480ef04c2 0x95c00a402382ce)))) (q (q (q (w 0x14435401588de 0xe2c037818e804f 0x5146da884b01fe 0x10b40ea88430fb2) (w 0x129c6f2807d066e 0x218c4088abd1656 0x11bc47b88ed10ee 0xf60028c72805f)) (q (w 0x147774047944e 0x12e0028c628093 0x5400280231985 0x23d445f886300ae) (w 0x2af403e834b0096 0x23dc43b800111da 0x1b6400285470ee6 0x560248005190e))) (q (q (w 0x405a8073190d 0x1400a8eef000a 0x22ec398901e802b 0x152011cebb0cda) (w 0x35408a81070056 0x15c07786d7010e 0x29a43648a7112a2 0x1f7472e402b800a)) (q (w 0x16e41c188d70e6a 0x218c57984ab094e 0x230c45d810510ee 0x95c26e8f4103d6) (w 0x67c08480208097 0x2241048269043e 0x59c025892d03ba 0x95c01186411326))))) (q (q (q (q (w 0x29c401589730292 0x11bc53a86d70d92 0x144a88a691426 0x92010c01514be) (w 0x214255402588de 0x21dc4318abd1946 0x44408081450d92 0x19401c88c31172)) (q (w 0xae12e846f1d42 0xac01cc04f1259 0x944c980a917d6 0x960028a6914ea) (w 0xc5c23c86c90e15 0xcdc4038063157a 0x237c25584a70e3e 0x39a400d89cb10d2))) (q (q (w 0x185453e80250c7a 0x9742378a6914ea 0x342012c00503a6 0x2c43648863165e) (w 0x9747a083831186 0x4440808039066e 0x29f45f580411b5a 0x2a400d84ab094e)) (q (w 0xa401189930c7a 0x97453a8001004a 0x13740e98a1308de 0x6e52f800514d2) (w 0x2cfc3ed83231b85 0x185c12e842d11ae 0x9740f480e6804b 0x3c7a014c46f138e)))) (q (q (q (w 0x9459f814509c2 0x3ca012c435085a 0x21d4579880b117e 0xe2a015c87110e6) (w 0x37943ec80251096 0x10b421a802b0956 0x2a5c55e8dc70052 0x185c4e3863d00a2)) (q (w 0x2b7c00d8973212e 0x840c080b504ba 0x29d45348a5f08de 0x1400080151426) (w 0x45c0994001808e 0x36449980570806 0x3243b780790696 0x5404c850a802b))) (q (q (w 0x4ca00ac6d9000a 0x2a42018055007e 0x4643b7807902f2 0x37fc19b80448037) (w 0x21dc0198bd30ff6 0x22fc4768abd11ee 0x318a010c77311ea 0x8600280210c82)) (q (w 0x19b4339863d01f1 0x10a40298ce901fa 0x4cc253810b022e 0x5e400d840308ca) (w 0x204457988bf0042 0x23dc47788f510ee 0x1e400a80b50ee6 0x7c1f482110ede)))))) (w 0xac0050002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,9150593985086854971478),(1,125351036977176),(2,229),(3,87),(4,1581209),(5,9335065932719897845903),(6,2040039),(7,139103321989175),(8,74355911599816155940028456),(9,14631420108),(10,614085967264411744934275235905),(11,115461492544177078362857534),(12,139103322218702),(14,16912416864),(17,3726679203736405393440),(19,14362288214),(22,99140698899025102100791304),(23,62642323685871838794146703551276228633),(24,1139547060267655288),(25,12282216478),(26,7932924201697455186054),(27,134153036513444),(29,614092616356379124335714508863),(30,12885893184),(31,11611119749),(33,9150598493086072537208),(36,15033376864),(41,12617810068),(42,9798992004),(43,2064408),(53,10330424401798520537095),(54,2072821),(56,10330361346456203501573),(60,1499315),(63,106115691282591),(64,16980123837),(65,9445773420962701238425),(67,16980091037),(70,9150287705672744706081),(71,7932924208294994952351),(72,9003038052394789175396),(74,2007160),(76,1040449723704746024),(77,9335065932173900243101),(79,139100503122053),(82,16980091054),(84,118208171581587),(85,139101174423700),(87,139103322087612),(90,1026874047126118425),(91,134153036513413),(94,140754468692125),(95,16577429668),(96,1139548706716352662),(97,139104999973021),(98,1108019661033881748),(99,1013428127551135879),(106,16979828883),(107,140754468700334),(113,118209782268054),(116,1107994922022281365),(117,16980123808),(120,12953559197),(129,134153036308627),(133,11611185192),(135,1108003718115483801),(138,103364361756712),(139,139100503253032),(140,118209782013992),(142,1153060608063275196),(153,105015642783903),(157,9335065933273747882199),(174,435579043268545366038795617218795034165252),(183,9445872510600199127197),(219,12953460776),(225,9445872500154771898583),(231,1026944424730042468),(238,11879456808),(247,11879702568),(256,1108012517094187048),(257,127005338427432),(259,139104932773974),(272,1441255795412443198),(273,127005875298344),(289,96718530158653470008401945),(317,139102583193686),(330,139101979811997),(385,9298167919532173107225),(394,127005338173480),(396,14362280022),(433,8302003220901925413017),(451,9335079443514820132892),(675,125354527105048),(693,15302574180),(694,10330469431197724491796),(908,544952599288422422),(1018,1153060607593439420),(1025,1153060608666992819),(1032,3547417),(1073,3547447),(1083,3547457),(1088,3481929),(1172,8523413694331284504783),(1251,436900845062430745),(1298,186923755388948),(1311,9335065933273747415185),(1355,3383607),(1374,3383679),(1381,16913317989),(1396,544988884917018649),(1401,3416405),(1554,16711950551),(1571,16980582615),(1585,125354929758238),(1601,118209782268051),(1603,125356540370998),(1648,136905574064343),(1656,702645114888167556),(1730,16913301573),(1737,16913301625),(1748,75566940623003356736667826),(1750,3394507171931082620936),(1763,1396149973036507155),(1814,1026940575633997924),(1826,136354743648297),(1858,139104932864215),(1862,11437274089915626545177),(1911,125359358943328),(1920,139103322087600),(1921,9445795929614452129967),(2043,9076667379610442629270),(2054,1026943868463743017),(2123,1116978479696379925),(2136,1116971880478351369),(2148,136354877866085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2669526 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x6e06a809f00a9 0x5601e80150091 0x254453480992191 0x7e0028e45000a) (w 0x8608c801b14f9 0x963b780790075 0x100c099811714f9 0x271c320899302f2)) (q (w 0x2d40108973004a 0x545138a5f003e 0x1400080790ede 0x40138a528003) (w 0x99403f84ba8003 0x242a3401581e2 0x6dc3e084bc803f 0x6c67840218102))) (q (q (w 0x2ac08b80b71fee 0x2403c876f0232 0x2ba463140258102 0x1b540014029800a) (w 0x2001c49f016a 0x16f200fc005003e 0x3f40bb80171b0a 0x119402980bf00aa)) (q (w 0x5425d810b007e 0x3c413280a9036e 0xc0c00280090bea 0x2af44778af307d2) (w 0x56014877311da 0x42c37c8803006d 0x1b43e0802100fe 0xa400a80178102)))) (q (q (q (w 0x364a00ac001003e 0x14643401f800a 0x5400f806d004a 0x560028eef0002) (w 0x5480680050005 0xe01380050002 0x24a4538401594fa 0x1834364811d0fea)) (q (w 0x8dc00986410046 0x2f423289930bea 0x8414a801701d6 0x2452f8a690f82) (w 0xc52980050102 0x271a00fc001002a 0x5c23289930c82 0x244a88a5f0042))) (q (q (w 0x7c000801512e6 0x297c4a880b50006 0x1400080090006 0x2b2c0028a6a8003) (w 0x81a001c001001a 0x60008003188e 0x2001c16d0189 0x142b54001800e)) (q (w 0xe1c04d896a8013 0x24200ac0050cc2 0x4525806d0d9a 0x21dc1104017800a) (w 0x73c47b868f015e 0x70c3b980191c5a 0x29a43df85e90106 0x57200fc005001a))))) (q (q (q (q (w 0x93c017807100d6 0x371c4c58015021a 0x21dc43188110486 0x7c4a4877311ee) (w 0x5c531800d14d2 0x40078a1f08de 0x145258a651466 0x3a41b18018801b)) (q (w 0x1b4087800301ae 0xe3b780010f7e 0x4dc019871912d5 0x464071808f0036) (w 0x1e453581170446 0x298c36c80051416 0x282c00189490d9a 0x145358a4b001a))) (q (q (w 0x1b40008a4b0122 0x22001c00514d6 0x152001c0030b86 0x4540818013018e) (w 0x1efc0e1806d015e 0x18a404d40098bd2 0x3e3698002801b 0x643cf85931e05)) (q (w 0x10a009c0a50f7e 0x7bc009813b1e02 0x17a47428009014a 0xc00080570dae) (w 0x2461289508013 0x26000800f0632 0x320c06082231b51 0x2dc02a85af02e6)))) (q (q (q (w 0x1e43b78119022e 0x4322002c00500da 0x5bc08e87430402 0x25431480870186) (w 0x198400e8e850f7e 0x289439a8e8c8027 0x20244038af3152e 0x4c4b990970ada)) (q (w 0x7474281810282 0x2c07040138cc2 0x167c0ee8271147e 0x195474280692162) (w 0x80c016872a8017 0x220406b81ef0e1e 0x63c6d6880d0c1a 0x2c046909709ba))) (q (q (w 0x4c5388993001a 0x1efc0c086d70d92 0x198400e8031144e 0x2e04a800119c2) (w 0xc5411180350021 0x1408c8a71014a 0x1e43b786d70d92 0x9ec670800b1426)) (q (w 0x43308095003a 0x1c00780090006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h42 h44 h52 h58 h59 h62 h63 h64 h92 h100 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2669526 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z718,Z4050,Z718,Z718⟩,(R Z1389 u92 92),(R u101 Z2311 101)⟩,⟨⟨Z175,Z3656,Z175,Z175⟩,Z820,(R u63 Z1572 63),Z2476⟩,⟨⟨(R u42 Z463 42),Z3881,(R u42 Z463 42),(R u42 Z463 42)⟩,(R Z1010 u28 28),(R Z1812 u100 100),Z2804⟩,⟨⟨Z565,Z3966,Z565,Z565⟩,Z1188,(R u101 Z1999 101),(R (R Z3104 u92 92) u116 116)⟩⟩,⟨⟨⟨Z35,Z3458,Z35,Z35⟩,⟨Z754,Z4072,Z754,Z754⟩,(R u85 Z1488 85),Z2359⟩,⟨⟨Z289,Z3718,Z289,Z289⟩,Z894,Z1609,(R Z2589 u116 116)⟩,⟨⟨Z488,Z3908,Z488,Z488⟩,(R u85 Z1060 85),(R u37 Z1876 37),(R u120 Z2901 120)⟩,⟨⟨Z613,Z3986,Z613,Z613⟩,(R u120 Z1223 120),(R Z2059 u100 100),Z3205⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z782,Z4097,Z782,Z782⟩,Z1529,(R u63 Z2392 63)⟩,⟨⟨Z346,Z3763,Z346,Z346⟩,Z929,Z1656,(R Z2644 u116 116)⟩,⟨⟨Z518,Z3926,Z518,Z518⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2934 121)⟩,⟨⟨Z656,Z4006,Z656,Z656⟩,(R u121 Z1274 121),(R (R (R u42 Z2143 42) u44 44) u58 58),(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z804,(R Z4139 u62 62),Z804,Z804⟩,Z1548,Z2435⟩,⟨⟨Z404,Z3825,Z404,Z404⟩,Z971,(R u42 Z1729 42),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z542,Z3946,Z542,Z542⟩,(R u21 Z1142 21),(R u101 Z1940 101),(R u121 Z2979 121)⟩,⟨⟨Z693,Z4028,Z693,Z693⟩,(R Z1337 u92 92),Z2220,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3433,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z722,Z4056,Z722,Z722⟩,Z1393,(R u101 Z2322 101)⟩,⟨⟨Z184,Z3665,Z184,Z184⟩,Z824,Z1582,Z2484⟩,⟨⟨Z470,Z3886,Z470,Z470⟩,(R (R Z1037 u92 92) u116 116),(R u52 (R u36 Z1821 36) 52),(R u63 Z2826 63)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3972,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1199,(R u36 Z2016 36),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z767,(R Z4077 u62 62),Z767,Z767⟩,Z1500,Z2371⟩,⟨⟨(R Z297 u69 69),Z3724,(R Z297 u69 69),(R Z297 u69 69)⟩,Z901,(R Z1630 u64 64),(R Z2593 u116 116)⟩,⟨⟨Z499,Z3912,Z499,Z499⟩,(R u85 Z1066 85),(R u37 Z1882 37),(R u120 Z2909 120)⟩,⟨⟨(R Z617 u92 92),Z3990,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u120 Z1227 120),(R u57 (R u42 Z2074 42) 57),Z3209⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z786,Z4124,Z786,Z786⟩,Z1536,Z2400⟩,⟨⟨Z363,Z3776,Z363,Z363⟩,Z934,(R u37 (R u1 Z1666 1) 37),(R u52 (R u36 Z2650 36) 52)⟩,⟨⟨Z522,Z3932,Z522,Z522⟩,(R u85 Z1108 85),(R u37 Z1909 37),(R u121 Z2938 121)⟩,⟨⟨(R Z665 u69 69),Z4012,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1288,(R (R Z2193 u44 44) u59 59),Z3309⟩⟩,⟨⟨⟨Z141,Z3603,Z141,Z141⟩,⟨Z808,Z4145,Z808,Z808⟩,(R u63 Z1557 63),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z417 1),Z3841,(R u1 Z417 1),(R u1 Z417 1)⟩,Z981,(R (R Z1760 u100 100) u106 106),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z546,Z3952,Z546,Z546⟩,(R u85 Z1157 85),(R u37 Z1960 37),(R u121 Z3029 121)⟩,⟨⟨Z699,Z4034,Z699,Z699⟩,Z1341,Z2256,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z734,Z4060,Z734,Z734⟩,(R u21 Z1456 21),Z2333⟩,⟨⟨(R Z192 u100 100),Z3672,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 (R u1 Z842 1) 21),Z1591,Z2488⟩,⟨⟨(R u42 Z474 42),Z3898,(R u42 Z474 42),(R u42 Z474 42)⟩,(R (R Z1041 u92 92) u116 116),(R u52 (R u36 Z1828 36) 52),(R u120 Z2842 120)⟩,⟨⟨Z593,Z3976,Z593,Z593⟩,(R u120 Z1215 120),(R u36 Z2029 36),Z3187⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z774,Z4086,Z774,Z774⟩,Z1511,Z2382⟩,⟨⟨Z309,Z3750,Z309,Z309⟩,Z921,Z1640,(R u52 Z2604 52)⟩,⟨⟨(R Z509 u106 106),Z3918,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1890 101),(R u57 Z2924 57)⟩,⟨⟨(R Z643 u5 5),Z3998,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u57 Z1239 57),(R u121 Z2109 121),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3563,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z790,Z4128,Z790,Z790⟩,Z1540,Z2412⟩,⟨⟨Z378,Z3800,Z378,Z378⟩,Z945,(R u101 (R u65 Z1692 65) 101),(R u52 (R u36 Z2657 36) 52)⟩,⟨⟨Z530,Z3937,Z530,Z530⟩,(R u85 Z1112 85),(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨(R Z670 u69 69),Z4018,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1311 u28 28) u58 58),Z2198,Z3318⟩⟩,⟨⟨⟨Z155,Z3615,Z155,Z155⟩,⟨Z812,Z4151,Z812,Z812⟩,Z1561,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z441 65),Z3860,(R u65 Z441 65),(R u65 Z441 65)⟩,Z988,(R u36 Z1773 36),(R u120 Z2790 120)⟩,⟨⟨Z551,Z3956,Z551,Z551⟩,(R u85 Z1167 85),(R u101 Z1985 101),Z3052⟩,⟨⟨Z705,Z4040,Z705,Z705⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2271 u100 100) u106 106),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z749,Z4066,Z749,Z749⟩,(R u85 Z1481 85),Z2344⟩,⟨⟨(R Z270 u5 5),Z3712,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 (R u65 Z868 65) 85),(R Z1603 u127 127),Z2541⟩,⟨⟨(R u42 Z478 42),Z3902,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u21 Z1052 21),(R u52 (R u36 Z1837 36) 52),(R u120 Z2888 120)⟩,⟨⟨Z604,Z3982,Z604,Z604⟩,Z1219,(R u120 Z2051 120),Z3198⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z778,Z4090,Z778,Z778⟩,(R Z1522 u62 62),(R u63 Z2388 63)⟩,⟨⟨Z334,Z3758,Z334,Z334⟩,Z925,Z1648,Z2639⟩,⟨⟨Z513,Z3922,Z513,Z513⟩,(R u21 Z1079 21),(R u101 Z1895 101),(R u121 Z2930 121)⟩,⟨⟨Z648,Z4002,Z648,Z648⟩,(R u57 Z1251 57),(R (R (R u42 Z2138 42) u44 44) u58 58),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z794,Z4134,Z794,Z794⟩,Z1544,Z2421⟩,⟨⟨Z400,Z3821,Z400,Z400⟩,Z967,Z1712,(R u52 (R u36 Z2667 36) 52)⟩,⟨⟨Z534,Z3942,Z534,Z534⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R u121 Z2973 121)⟩,⟨⟨Z684,Z4024,Z684,Z684⟩,Z1331,Z2214,Z3323⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3620,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z816,(R Z4158 u62 62),Z816,Z816⟩,(R u63 Z1566 63),Z2468⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,Z995,Z1808,(R u120 Z2794 120)⟩,⟨⟨Z557,Z3962,Z557,Z557⟩,(R u85 Z1171 85),(R u101 Z1995 101),(R (R Z3100 u92 92) u116 116)⟩,⟨⟨Z712,Z4044,Z712,Z712⟩,Z1384,(R u37 Z2285 37),Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3428,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z719,Z4051,Z719,Z719⟩,(R Z1390 u92 92),(R u101 Z2313 101)⟩,⟨⟨Z178,Z3658,Z178,Z178⟩,Z821,(R u63 Z1573 63),Z2479⟩,⟨⟨Z465,Z3882,Z465,Z465⟩,Z1016,(R Z1813 u100 100),Z2806⟩,⟨⟨Z566,Z3967,Z566,Z566⟩,Z1190,(R u101 Z2000 101),Z3105⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z761,Z4073,Z761,Z761⟩,(R u85 Z1490 85),Z2365⟩,⟨⟨Z291,Z3719,Z291,Z291⟩,Z897,(R Z1627 u28 28),(R Z2590 u116 116)⟩,⟨⟨Z491,Z3909,Z491,Z491⟩,(R u85 Z1061 85),(R u37 Z1878 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R Z614 u92 92),Z3987,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u120 Z1224 120),Z2064,Z3206⟩⟩,⟨⟨⟨Z87,Z3521,Z87,Z87⟩,⟨Z783,Z4098,Z783,Z783⟩,Z1530,(R u63 Z2394 63)⟩,⟨⟨(R Z347 u69 69),Z3764,(R Z347 u69 69),(R Z347 u69 69)⟩,Z930,(R Z1657 u92 92),(R Z2645 u116 116)⟩,⟨⟨Z519,Z3927,Z519,Z519⟩,(R u85 Z1104 85),Z1905,(R u121 Z2935 121)⟩,⟨⟨Z657,Z4007,Z657,Z657⟩,(R u121 Z1277 121),Z2170,Z3306⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z805,Z4141,Z805,Z805⟩,Z1550,Z2437⟩,⟨⟨Z405,Z3830,Z405,Z405⟩,Z972,(R u42 Z1732 42),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z543,Z3947,Z543,Z543⟩,(R u21 Z1144 21),Z1957,(R u121 Z2981 121)⟩,⟨⟨Z694,Z4029,Z694,Z694⟩,(R Z1338 u92 92),Z2221,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3434,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z723,Z4057,Z723,Z723⟩,Z1447,Z2325⟩,⟨⟨(R Z189 u100 100),Z3666,(R Z189 u100 100),(R Z189 u100 100)⟩,Z825,Z1584,Z2485⟩,⟨⟨Z471,Z3895,Z471,Z471⟩,(R Z1038 u116 116),(R u36 Z1822 36),(R Z2829 u56 56)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3973,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1205 u56 56),Z2020,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z771,Z4083,Z771,Z771⟩,Z1501,Z2375⟩,⟨⟨(R Z298 u69 69),Z3742,(R Z298 u69 69),(R Z298 u69 69)⟩,Z903,(R (R Z1631 u28 28) u64 64),Z2594⟩,⟨⟨Z502,Z3913,Z502,Z502⟩,(R u85 Z1068 85),(R u37 Z1885 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z618,Z3991,Z618,Z618⟩,(R u120 Z1228 120),(R u57 Z2080 57),Z3210⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z787,Z4125,Z787,Z787⟩,Z1537,(R u63 Z2401 63)⟩,⟨⟨Z365,Z3780,Z365,Z365⟩,Z936,(R u37 (R u1 Z1672 1) 37),(R u52 Z2651 52)⟩,⟨⟨Z524,Z3933,Z524,Z524⟩,(R u85 Z1109 85),(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨⟨(R Z666 u69 69),(R Z4013 u62 62),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1305,(R (R Z2194 u44 44) u59 59),(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z149,Z3612,Z149,Z149⟩,⟨Z809,(R Z4146 u62 62),Z809,Z809⟩,Z1558,(R Z2457 u44 44)⟩,⟨⟨(R u1 Z421 1),Z3854,(R u1 Z421 1),(R u1 Z421 1)⟩,Z982,(R (R Z1762 u100 100) u106 106),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z547,Z3953,Z547,Z547⟩,(R u85 Z1158 85),(R u37 Z1961 37),(R u121 Z3039 121)⟩,⟨⟨Z700,Z4035,Z700,Z700⟩,(R (R Z1363 u28 28) u59 59),Z2259,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z743,Z4062,Z743,Z743⟩,(R u21 Z1467 21),(R u42 Z2336 42)⟩,⟨⟨(R Z193 u100 100),Z3707,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 (R u1 Z847 1) 21),Z1596,Z2511⟩,⟨⟨(R u42 Z475 42),Z3899,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u21 Z1044 21),(R u52 (R u36 Z1830 36) 52),Z2851⟩,⟨⟨Z596,Z3978,Z596,Z596⟩,Z1216,(R u120 Z2045 120),Z3188⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z775,Z4087,Z775,Z775⟩,Z1512,(R u63 Z2385 63)⟩,⟨⟨(R Z323 u5 5),Z3752,(R Z323 u5 5),(R Z323 u5 5)⟩,Z922,Z1641,Z2613⟩,⟨⟨(R Z510 u106 106),Z3919,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1076,(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨(R Z644 u5 5),Z3999,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u57 Z1242 57),(R Z2112 u106 106),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z791,Z4130,Z791,Z791⟩,Z1541,Z2413⟩,⟨⟨Z383,Z3810,Z383,Z383⟩,Z954,(R u101 (R u65 Z1698 65) 101),(R u52 (R u36 Z2661 36) 52)⟩,⟨⟨Z531,(R Z3938 u62 62),Z531,Z531⟩,Z1128,(R u101 Z1933 101),(R u121 Z2943 121)⟩,⟨⟨Z671,Z4019,Z671,Z671⟩,(R (R Z1312 u28 28) u58 58),Z2200,Z3319⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3616,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z813,(R Z4152 u62 62),Z813,Z813⟩,(R u63 Z1562 63),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u65 Z443 65),Z3861,(R u65 Z443 65),(R u65 Z443 65)⟩,Z989,(R u36 Z1774 36),(R u120 Z2791 120)⟩,⟨⟨Z554,Z3958,Z554,Z554⟩,(R u85 Z1168 85),(R u101 Z1986 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z706,Z4041,Z706,Z706⟩,(R Z1367 u59 59),(R (R Z2273 u100 100) u106 106),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3452,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z751,Z4069,Z751,Z751⟩,(R u85 Z1482 85),(R u42 Z2347 42)⟩,⟨⟨Z284,Z3713,Z284,Z284⟩,(R u85 (R u65 Z873 65) 85),(R Z1604 u127 127),(R u52 Z2557 52)⟩,⟨⟨(R u42 Z479 42),Z3903,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u21 Z1053 21),(R (R u36 Z1840 36) u44 44),(R u120 Z2889 120)⟩,⟨⟨Z606,Z3983,Z606,Z606⟩,Z1220,Z2052,Z3199⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3508,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z779,Z4091,Z779,Z779⟩,(R Z1524 u62 62),Z2389⟩,⟨⟨Z335,Z3759,Z335,Z335⟩,Z926,(R Z1653 u92 92),(R Z2641 u116 116)⟩,⟨⟨Z515,Z3923,Z515,Z515⟩,(R u21 Z1080 21),(R u101 Z1896 101),(R u121 Z2931 121)⟩,⟨⟨Z650,Z4003,Z650,Z650⟩,(R u121 Z1265 121),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3302⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z795,Z4135,Z795,Z795⟩,Z1545,Z2426⟩,⟨⟨Z401,Z3822,Z401,Z401⟩,Z968,(R u42 (R u36 Z1723 36) 42),(R (R u52 Z2669 52) u56 56)⟩,⟨⟨Z538,Z3943,Z538,Z538⟩,(R u21 Z1132 21),(R u101 Z1937 101),(R u121 Z2974 121)⟩,⟨⟨Z687,Z4025,Z687,Z687⟩,Z1334,Z2217,Z3325⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3644,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z817,(R Z4159 u62 62),Z817,Z817⟩,(R u63 Z1569 63),Z2470⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,(R u52 Z996 52),Z1809,(R u120 Z2795 120)⟩,⟨⟨Z558,Z3963,Z558,Z558⟩,Z1180,(R u101 Z1996 101),(R Z3101 u92 92)⟩,⟨⟨Z713,Z4045,Z713,Z713⟩,Z1385,(R u37 Z2291 37),Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3430,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z720,Z4052,Z720,Z720⟩,(R Z1391 u92 92),(R u101 Z2317 101)⟩,⟨⟨Z179,Z3661,Z179,Z179⟩,Z822,Z1574,Z2482⟩,⟨⟨(R u42 Z466 42),Z3883,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1018,(R Z1814 u100 100),(R u63 Z2823 63)⟩,⟨⟨Z567,Z3968,Z567,Z567⟩,Z1193,Z2009,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z762,Z4074,Z762,Z762⟩,(R u85 Z1493 85),Z2369⟩,⟨⟨Z293,Z3721,Z293,Z293⟩,Z898,(R (R Z1628 u28 28) u64 64),(R Z2591 u116 116)⟩,⟨⟨Z496,Z3910,Z496,Z496⟩,(R u85 Z1062 85),(R u37 Z1879 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R Z615 u92 92),Z3988,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1225,(R u57 (R u42 Z2067 42) 57),Z3207⟩⟩,⟨⟨⟨Z88,Z3522,Z88,Z88⟩,⟨Z784,(R Z4099 u62 62),Z784,Z784⟩,Z1532,Z2395⟩,⟨⟨(R Z349 u69 69),Z3767,(R Z349 u69 69),(R Z349 u69 69)⟩,Z931,(R Z1658 u92 92),Z2646⟩,⟨⟨Z520,Z3930,Z520,Z520⟩,(R u85 Z1106 85),(R u37 Z1906 37),(R u121 Z2936 121)⟩,⟨⟨Z660,Z4008,Z660,Z660⟩,(R u121 Z1280 121),Z2188,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z806,Z4142,Z806,Z806⟩,Z1553,Z2439⟩,⟨⟨Z406,Z3833,Z406,Z406⟩,Z979,Z1757,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z544,Z3948,Z544,Z544⟩,(R u21 Z1145 21),Z1958,(R u121 Z3027 121)⟩,⟨⟨Z697,Z4031,Z697,Z697⟩,Z1339,Z2222,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3436,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z4058,Z724,Z724⟩,(R u21 Z1449 21),Z2329⟩,⟨⟨(R Z190 u100 100),Z3668,(R Z190 u100 100),(R Z190 u100 100)⟩,Z830,Z1585,Z2486⟩,⟨⟨(R u42 Z472 42),Z3896,(R u42 Z472 42),(R u42 Z472 42)⟩,(R (R Z1039 u92 92) u116 116),(R u52 (R u36 Z1824 36) 52),(R u120 Z2838 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3974,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1213,(R u36 Z2022 36),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z772,Z4084,Z772,Z772⟩,Z1503,(R Z2376 u106 106)⟩,⟨⟨Z300,Z3743,Z300,Z300⟩,Z906,(R (R Z1632 u28 28) u64 64),(R u52 Z2600 52)⟩,⟨⟨(R Z507 u106 106),Z3915,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u85 Z1069 85),(R u37 (R Z1888 u5 5) 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z621,Z3992,Z621,Z621⟩,Z1229,(R u121 Z2102 121),(R u63 Z3227 63)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z788,Z4126,Z788,Z788⟩,Z1538,Z2404⟩,⟨⟨Z366,Z3789,Z366,Z366⟩,Z941,(R u37 (R u1 Z1677 1) 37),(R u52 (R u36 Z2655 36) 52)⟩,⟨⟨Z528,Z3934,Z528,Z528⟩,(R u85 Z1110 85),(R u37 Z1912 37),(R u121 Z2940 121)⟩,⟨⟨(R Z668 u69 69),(R Z4014 u62 62),(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1309 u28 28),(R (R Z2195 u44 44) u59 59),(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3613,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z810,Z4148,Z810,Z810⟩,Z1559,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u65 Z434 65),Z3858,(R u65 Z434 65),(R u65 Z434 65)⟩,Z983,Z1765,Z2753⟩,⟨⟨Z548,Z3954,Z548,Z548⟩,(R u85 Z1159 85),(R u37 Z1962 37),(R u121 Z3040 121)⟩,⟨⟨Z701,Z4036,Z701,Z701⟩,(R (R Z1364 u28 28) u59 59),Z2268,Z3345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z747,(R Z4063 u62 62),Z747,Z747⟩,Z1470,(R u42 Z2340 42)⟩,⟨⟨Z261,Z3708,Z261,Z261⟩,(R u21 (R u1 Z849 1) 21),(R Z1601 u127 127),(R u121 Z2516 121)⟩,⟨⟨Z476,Z3900,Z476,Z476⟩,(R u21 Z1046 21),(R u36 Z1831 36),(R Z2858 u127 127)⟩,⟨⟨Z598,(R Z3979 u62 62),Z598,Z598⟩,(R u120 Z1217 120),Z2046,Z3192⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z776,Z4088,Z776,Z776⟩,Z1514,Z2386⟩,⟨⟨Z331,Z3756,Z331,Z331⟩,Z923,Z1642,(R Z2620 u59 59)⟩,⟨⟨(R Z511 u106 106),Z3920,(R Z511 u106 106),(R Z511 u106 106)⟩,(R u21 Z1077 21),(R u101 Z1892 101),(R u57 Z2928 57)⟩,⟨⟨Z645,Z4000,Z645,Z645⟩,(R u57 Z1245 57),(R u42 Z2124 42),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z113,Z3566,Z113,Z113⟩,⟨Z792,(R Z4131 u62 62),Z792,Z792⟩,Z1542,Z2415⟩,⟨⟨Z386,Z3817,Z386,Z386⟩,Z956,(R u101 (R u65 Z1703 65) 101),(R u52 Z2662 52)⟩,⟨⟨Z532,Z3940,Z532,Z532⟩,Z1129,(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨⟨Z678,Z4020,Z678,Z678⟩,(R Z1313 u58 58),Z2201,Z3321⟩⟩,⟨⟨⟨Z158,Z3618,Z158,Z158⟩,⟨Z814,Z4156,Z814,Z814⟩,(R u63 Z1563 63),Z2465⟩,⟨⟨(R u65 Z447 65),Z3863,(R u65 Z447 65),(R u65 Z447 65)⟩,Z990,Z1785,(R u120 Z2792 120)⟩,⟨⟨Z555,(R Z3959 u62 62),Z555,Z555⟩,(R u85 Z1169 85),(R u101 Z1987 101),Z3090⟩,⟨⟨Z708,Z4042,Z708,Z708⟩,Z1378,(R (R Z2275 u100 100) u106 106),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3454,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z752,Z4070,Z752,Z752⟩,(R u85 Z1484 85),(R Z2353 u62 62)⟩,⟨⟨Z287,Z3715,Z287,Z287⟩,(R u85 (R u65 Z875 65) 85),(R Z1605 u127 127),(R Z2566 u58 58)⟩,⟨⟨Z480,Z3904,Z480,Z480⟩,(R u21 Z1057 21),(R u37 Z1874 37),(R u120 Z2894 120)⟩,⟨⟨Z609,Z3984,Z609,Z609⟩,(R u120 Z1221 120),(R u120 Z2053 120),Z3200⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3514,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z780,Z4092,Z780,Z780⟩,(R Z1525 u62 62),(R u63 Z2390 63)⟩,⟨⟨Z343,Z3760,Z343,Z343⟩,Z927,(R Z1654 u92 92),(R Z2642 u116 116)⟩,⟨⟨Z516,Z3924,Z516,Z516⟩,(R u21 Z1081 21),(R u101 Z1898 101),(R u121 Z2932 121)⟩,⟨⟨Z651,Z4004,Z651,Z651⟩,(R u121 Z1268 121),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3303⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z796,Z4136,Z796,Z796⟩,Z1546,(R Z2429 u127 127)⟩,⟨⟨Z402,Z3823,Z402,Z402⟩,Z969,(R u42 (R u36 Z1726 36) 42),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z539,Z3944,Z539,Z539⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u121 Z2976 121)⟩,⟨⟨Z690,Z4026,Z690,Z690⟩,(R Z1335 u92 92),Z2218,Z3326⟩⟩,⟨⟨⟨Z172,Z3652,Z172,Z172⟩,⟨Z818,(R Z4165 u62 62),Z818,Z818⟩,Z1570,Z2471⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,(R u52 Z1002 52),Z1810,Z2796⟩,⟨⟨Z559,Z3964,Z559,Z559⟩,Z1182,(R u101 Z1997 101),(R (R Z3102 u92 92) u116 116)⟩,⟨⟨Z715,Z4047,Z715,Z715⟩,Z1387,(R u37 Z2296 37),Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3432,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z721,Z4055,Z721,Z721⟩,(R Z1392 u92 92),(R u101 Z2320 101)⟩,⟨⟨Z181,Z3663,Z181,Z181⟩,Z823,Z1580,Z2483⟩,⟨⟨(R u42 Z469 42),Z3885,(R u42 Z469 42),(R u42 Z469 42)⟩,(R Z1036 u92 92),(R Z1815 u100 100),(R u63 Z2824 63)⟩,⟨⟨(R Z587 u44 44),Z3971,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1194,Z2011,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z764,Z4076,Z764,Z764⟩,Z1496,Z2370⟩,⟨⟨(R Z296 u69 69),Z3722,(R Z296 u69 69),(R Z296 u69 69)⟩,Z900,(R (R Z1629 u28 28) u64 64),Z2592⟩,⟨⟨Z497,Z3911,Z497,Z497⟩,(R u85 Z1064 85),(R u37 Z1880 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R Z616 u92 92),Z3989,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u120 Z1226 120),(R u57 (R u42 Z2070 42) 57),Z3208⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3524,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z785,(R Z4100 u62 62),Z785,Z785⟩,Z1533,(R u63 Z2399 63)⟩,⟨⟨(R Z352 u69 69),Z3774,(R Z352 u69 69),(R Z352 u69 69)⟩,Z932,Z1659,(R u52 Z2649 52)⟩,⟨⟨Z521,Z3931,Z521,Z521⟩,(R u85 Z1107 85),(R u37 Z1907 37),(R u121 Z2937 121)⟩,⟨⟨Z663,Z4011,Z663,Z663⟩,Z1282,(R (R Z2191 u44 44) u59 59),(R u120 Z3308 120)⟩⟩,⟨⟨⟨Z139,Z3602,Z139,Z139⟩,⟨Z807,Z4143,Z807,Z807⟩,Z1554,Z2444⟩,⟨⟨(R u1 Z408 1),Z3835,(R u1 Z408 1),(R u1 Z408 1)⟩,Z980,(R (R Z1759 u100 100) u106 106),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z545,Z3951,Z545,Z545⟩,(R u85 Z1156 85),(R u37 Z1959 37),(R u121 Z3028 121)⟩,⟨⟨Z698,(R Z4032 u62 62),Z698,Z698⟩,(R Z1340 u92 92),Z2255,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z731,Z4059,Z731,Z731⟩,(R u21 Z1452 21),(R u42 Z2330 42)⟩,⟨⟨(R Z191 u100 100),Z3670,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 (R u1 Z836 1) 21),Z1587,Z2487⟩,⟨⟨Z473,Z3897,Z473,Z473⟩,(R (R Z1040 u92 92) u116 116),(R u36 Z1825 36),(R u120 Z2839 120)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3975,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1214,Z2026,(R Z3155 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z773,Z4085,Z773,Z773⟩,Z1506,(R Z2377 u106 106)⟩,⟨⟨Z308,Z3749,Z308,Z308⟩,Z920,Z1635,(R u52 Z2601 52)⟩,⟨⟨(R Z508 u106 106),(R Z3916 u62 62),(R Z508 u106 106),(R Z508 u106 106)⟩,(R u85 Z1073 85),(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨Z622,Z3997,Z622,Z622⟩,Z1235,(R u121 Z2106 121),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3550,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z789,Z4127,Z789,Z789⟩,Z1539,Z2409⟩,⟨⟨Z372,Z3799,Z372,Z372⟩,Z944,(R u37 (R u1 Z1678 1) 37),(R u52 Z2656 52)⟩,⟨⟨Z529,Z3935,Z529,Z529⟩,(R u85 Z1111 85),Z1931,(R u121 Z2941 121)⟩,⟨⟨(R Z669 u69 69),Z4017,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1310 u28 28) u58 58),(R Z2196 u59 59),Z3317⟩⟩,⟨⟨⟨Z152,Z3614,Z152,Z152⟩,⟨Z811,Z4149,Z811,Z811⟩,(R u63 Z1560 63),(R Z2459 u64 64)⟩,⟨⟨(R u65 Z437 65),Z3859,(R u65 Z437 65),(R u65 Z437 65)⟩,Z985,(R u36 Z1770 36),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z550,Z3955,Z550,Z550⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R u121 Z3041 121)⟩,⟨⟨Z702,Z4037,Z702,Z702⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2270 u100 100) u106 106),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3449,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z748,Z4065,Z748,Z748⟩,(R u85 Z1475 85),(R u42 Z2342 42)⟩,⟨⟨Z262,Z3710,Z262,Z262⟩,(R u85 (R u65 Z862 65) 85),(R Z1602 u127 127),Z2537⟩,⟨⟨(R u42 Z477 42),Z3901,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u21 Z1050 21),(R u52 (R u36 Z1834 36) 52),(R u120 Z2887 120)⟩,⟨⟨Z600,Z3981,Z600,Z600⟩,(R u120 Z1218 120),(R u120 Z2047 120),Z3194⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z777,Z4089,Z777,Z777⟩,Z1517,Z2387⟩,⟨⟨Z333,Z3757,Z333,Z333⟩,Z924,Z1646,Z2636⟩,⟨⟨Z512,Z3921,Z512,Z512⟩,(R u21 Z1078 21),(R u101 Z1894 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z647,Z4001,Z647,Z647⟩,(R u57 Z1248 57),(R u42 Z2135 42),(R u63 (R Z3237 u59 59) 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3569,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z793,Z4133,Z793,Z793⟩,Z1543,Z2417⟩,⟨⟨Z392,Z3820,Z392,Z392⟩,Z959,(R u101 (R u65 Z1704 65) 101),(R u52 (R u36 Z2663 36) 52)⟩,⟨⟨Z533,Z3941,Z533,Z533⟩,(R u21 Z1130 21),(R u101 Z1935 101),(R u121 Z2945 121)⟩,⟨⟨Z683,Z4021,Z683,Z683⟩,(R (R Z1314 u28 28) u58 58),Z2205,Z3322⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3619,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z815,Z4157,Z815,Z815⟩,Z1565,Z2466⟩,⟨⟨(R u65 Z449 65),Z3864,(R u65 Z449 65),(R u65 Z449 65)⟩,Z992,Z1791,(R u120 Z2793 120)⟩,⟨⟨Z556,Z3961,Z556,Z556⟩,(R u85 Z1170 85),(R u101 Z1988 101),(R Z3099 u116 116)⟩,⟨⟨Z710,Z4043,Z710,Z710⟩,Z1379,Z2276,Z3399⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3456,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z753,Z4071,Z753,Z753⟩,(R u85 Z1487 85),Z2358⟩,⟨⟨Z288,Z3716,Z288,Z288⟩,Z883,Z1606,(R Z2588 u116 116)⟩,⟨⟨Z486,Z3905,Z486,Z486⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),(R u120 Z2900 120)⟩,⟨⟨(R Z612 u92 92),Z3985,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1222,(R u120 Z2057 120),Z3204⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z781,Z4093,Z781,Z781⟩,Z1527,Z2391⟩,⟨⟨Z344,Z3762,Z344,Z344⟩,Z928,(R Z1655 u92 92),(R Z2643 u116 116)⟩,⟨⟨Z517,Z3925,Z517,Z517⟩,(R u21 Z1084 21),(R u101 Z1901 101),(R u121 Z2933 121)⟩,⟨⟨Z654,Z4005,Z654,Z654⟩,(R u121 Z1271 121),(R (R u42 Z2142 42) u58 58),(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z797,Z4138,Z797,Z797⟩,Z1547,(R Z2432 u127 127)⟩,⟨⟨Z403,Z3824,Z403,Z403⟩,Z970,(R u42 (R u36 Z1727 36) 42),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z541,Z3945,Z541,Z541⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u121 Z2977 121)⟩,⟨⟨Z692,Z4027,Z692,Z692⟩,(R Z1336 u92 92),Z2219,Z3327⟩⟩,⟨⟨⟨Z173,Z3653,Z173,Z173⟩,Z819,(R u63 Z1571 63),Z2474⟩,⟨⟨Z460,Z3880,Z460,Z460⟩,(R u52 Z1008 52),Z1811,Z2797⟩,⟨⟨Z564,Z3965,Z564,Z564⟩,Z1187,(R u101 Z1998 101),(R (R Z3103 u92 92) u116 116)⟩,⟨⟨Z717,(R Z4048 u62 62),Z717,Z717⟩,(R Z1388 u92 92),(R u101 Z2304 101),Z3425⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
