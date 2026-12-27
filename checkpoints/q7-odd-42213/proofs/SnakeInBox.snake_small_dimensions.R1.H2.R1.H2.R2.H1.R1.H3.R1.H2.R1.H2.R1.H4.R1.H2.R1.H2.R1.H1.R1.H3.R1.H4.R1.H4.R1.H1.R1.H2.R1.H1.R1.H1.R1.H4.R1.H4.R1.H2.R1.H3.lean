import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2735435 : Store4 := (node (node (node (node (node (lf 548869) (lf 56630687883271) (lf 3227941) (lf 548869)) (node (lf 47832446984211) (lf 15101206733) (lf 12886376512) (lf 47832446984211)) (node (lf 127005338427527) (lf 15101321435) (lf 15772336214) (lf 127005338427527)) (node (lf 1499305) (lf 110621361574202983892762670) (lf 1499305) (lf 1499305))) (node (node (lf 13221568645) (lf 15638077637) (lf 10939924496) (lf 13221568645)) (node (lf 1220745) (lf 52232641372183) (lf 117659958689846) (lf 1220745)) (node (lf 1925295) (lf 53332622835744) (lf 17047519358) (lf 1925295)) (node (lf 139101174472891) (lf 2023603) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 9731907717) (lf 7315628109) (lf 1474595) (lf 9731907717)) (node (lf 1318945) (lf 15101272277) (lf 16913006656) (lf 1318945)) (node (lf 4228259887) (lf 495453140528185382) (lf 4228259887) (lf 4228259887)) (node (lf 12953575599) (lf 16980598971) (lf 12953575599) (lf 12953575599))) (node (node (lf 7674638247921714299016) (lf 14966972615) (lf 12080971816) (lf 7674638247921714299016)) (node (lf 1466531) (lf 139103322218715) (lf 2064451) (lf 1466531)) (node (lf 35737416572945) (lf 893035) (lf 35737416572945) (lf 35737416572945)) (node (lf 17248559281) (lf 9445881521099733975230) (lf 17248559281) (lf 17248559281)))) (node (node (node (lf 1204357) (lf 13893165191) (lf 3227975) (lf 1204357)) (node (lf 12282159251) (lf 14698586323) (lf 14362771542) (lf 12282159251)) (node (lf 8486322024707295297670) (lf 140202833862863) (lf 15302656096) (lf 8486322024707295297670)) (node (lf 1581225) (lf 140203773255855) (lf 1581225) (lf 1581225))) (node (node (lf 13221666949) (lf 1044953874766020744) (lf 9664225296) (lf 13221666949)) (node (lf 1269787) (lf 51682885550102) (lf 12214730806) (lf 1269787)) (node (lf 1417261) (lf 9445746397716005191840) (lf 139653412798566) (lf 1417261)) (node (lf 139101174472877) (lf 1859795) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 9887797121270329483268) (lf 14832738501) (lf 548899) (lf 9887797121270329483268)) (node (lf 53330676293649) (lf 6376104027) (lf 14362001475) (lf 53330676293649)) (node (lf 16040468655) (lf 9076870068535266164902) (lf 16040468655) (lf 16040468655)) (node (lf 140200551866551) (lf 139104127525053) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 12013756563) (lf 14966972559) (lf 13087604776) (lf 12013756563)) (node (lf 125905424130181) (lf 139103322218701) (lf 14363033686) (lf 125905424130181)) (node (lf 106114751766673) (lf 1925347) (lf 106114751766673) (lf 106114751766673)) (node (lf 581699) (lf 141304359002337) (lf 581699) (lf 581699)))) (node (node (node (lf 1335431) (lf 127008023109831) (lf 3293515) (lf 1335431)) (node (lf 1761431) (lf 14698569875) (lf 1474667) (lf 1761431)) (node (lf 468400752277356552) (lf 17114587355) (lf 15033303136) (lf 468400752277356552)) (node (lf 12685107355) (lf 62129856716849) (lf 12685107355) (lf 12685107355))) (node (node (lf 13355786375) (lf 1695949) (lf 123154966773776) (lf 13355786375)) (node (lf 414348759649124364) (lf 9076770979996205891734) (lf 14228652096) (lf 414348759649124364)) (node (lf 12685025453) (lf 130307497435301) (lf 2064619) (lf 12685025453)) (node (lf 1564735) (lf 17114783975) (lf 1564735) (lf 1564735))) (node (node (lf 11745239183) (lf 15906480269) (lf 14362632278) (lf 11745239183)) (node (lf 12953329809) (lf 14967070875) (lf 1867843) (lf 12953329809)) (node (lf 16040452239) (lf 62129454243881) (lf 16040452239) (lf 16040452239)) (node (lf 17114325175) (lf 1139548160517701820) (lf 17114325175) (lf 17114325175))) (node (node (lf 12147925139) (lf 53331750412305) (lf 15302197288) (lf 12147925139)) (node (lf 6641602578041397330052) (lf 53332690034775) (lf 1736811) (lf 6641602578041397330052)) (node (lf 1499191) (lf 139104127590605) (lf 1499191) (lf 1499191)) (node (lf 14295867589) (lf 141304157438144) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 873787397950718084) (lf 14027382981) (lf 3211631) (lf 873787397950718084)) (node (lf 14429642899) (lf 972894631594852500) (lf 17047126142) (lf 14429642899)) (node (lf 1433773) (lf 9371954918371161194702) (lf 1867883) (lf 1433773)) (node (lf 1548349) (lf 508966138500743216) (lf 1548349) (lf 1548349))) (node (node (lf 1122313) (lf 1925339) (lf 16912613392) (lf 1122313)) (node (lf 999903581619568790) (lf 15101272279) (lf 126456722931776) (lf 999903581619568790)) (node (lf 15906218149) (lf 1062977070777794724) (lf 17046683760) (lf 15906218149)) (node (lf 69823350956087) (lf 16577781943) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 13892706439) (lf 14027448519) (lf 917539) (lf 13892706439)) (node (lf 303139) (lf 1810525) (lf 1925187) (lf 303139)) (node (lf 62125695688745) (lf 15638257833) (lf 62125695688745) (lf 62125695688745)) (node (lf 35738289143856) (lf 8523726910) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 14295408773) (lf 12396716465226540220432) (lf 11275206696) (lf 14295408773)) (node (lf 56628540203047) (lf 69825498701903) (lf 17047388286) (lf 56628540203047)) (node (lf 3691298838) (lf 1957999) (lf 3691298838) (lf 3691298838)) (node (lf 15369543813) (lf 3211535) (lf 15369543813) (lf 15369543813))))) (node (node (node (node (lf 548871) (lf 12027736546106338197510) (lf 3162411) (lf 548871)) (node (lf 47832446984199) (lf 14027432081) (lf 1474627) (lf 47832446984199)) (node (lf 127005875298439) (lf 123710025162959) (lf 14362214486) (lf 127005875298439)) (node (lf 12953493673) (lf 140203773452495) (lf 12953493673) (lf 12953493673))) (node (node (lf 10000375941) (lf 1044953874766020804) (lf 92368640737296) (lf 10000375941)) (node (lf 1777813) (lf 6308945990) (lf 123157516910646) (lf 1777813)) (node (lf 1532067) (lf 53332488618016) (lf 15772467302) (lf 1532067)) (node (lf 139100906021045) (lf 2056419) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1122437) (lf 14027432133) (lf 1474723) (lf 1122437)) (node (lf 4362346513) (lf 1777877) (lf 139650862661696) (lf 4362346513)) (node (lf 7449600047) (lf 9076870068535266394310) (lf 7449600047) (lf 7449600047)) (node (lf 140200686117039) (lf 17114816699) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 7674638256168252850316) (lf 16040714439) (lf 100066832859176) (lf 7674638256168252850316)) (node (lf 1859747) (lf 139103053766869) (lf 2064579) (lf 1859747)) (node (lf 62126769446953) (lf 909419) (lf 62126769446953) (lf 62126769446953)) (node (lf 17248559265) (lf 9445881521099197104318) (lf 17248559265) (lf 17248559265)))) (node (node (node (lf 1335429) (lf 15503909063) (lf 3293511) (lf 1335429)) (node (lf 14429642899) (lf 14295916691) (lf 15033860192) (lf 14429642899)) (node (lf 1384489) (lf 15101321423) (lf 126458870415456) (lf 1384489)) (node (lf 105565331554472) (lf 1144045712696983758) (lf 105565331554472) (lf 105565331554472))) (node (node (lf 7231862348606289805445) (lf 1044953874766004360) (lf 13087408144) (lf 7231862348606289805445)) (node (lf 14698111123) (lf 9076798002144061571270) (lf 16912924726) (lf 14698111123)) (node (lf 4094042157) (lf 9445746397715736690848) (lf 917611) (lf 4094042157)) (node (lf 139100905971885) (lf 1859763) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 112161729912964) (lf 15906480325) (lf 1335363) (lf 112161729912964)) (node (lf 1319057) (lf 51683221266458) (lf 14362894422) (lf 1319057)) (node (lf 16040452263) (lf 9076870067985174806694) (lf 16040452263) (lf 16040452263)) (node (lf 17114325179) (lf 1153060609606910172) (lf 17114325179) (lf 17114325179))) (node (node (lf 14161240211) (lf 16040714383) (lf 14228455464) (lf 14161240211)) (node (lf 125906229502117) (lf 139103053717709) (lf 15034122336) (lf 125906229502117)) (node (lf 864788446912544936) (lf 2056427) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1614019) (lf 141304359002305) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1597575) (lf 127007486173319) (lf 3293521) (lf 1597575)) (node (lf 12282159239) (lf 121510330671253) (lf 1925300) (lf 12282159239)) (node (lf 8560081976655523119240) (lf 14967038159) (lf 16913268832) (lf 8560081976655523119240)) (node (lf 12819325083) (lf 508967238281003088) (lf 12819325083) (lf 12819325083))) (node (node (lf 13355835527) (lf 1695939) (lf 126453501706256) (lf 13355835527)) (node (lf 10805797015) (lf 9076798002144061472918) (lf 117660629778496) (lf 10805797015)) (node (lf 11879686285) (lf 1062977070778040516) (lf 17046683755) (lf 11879686285)) (node (lf 35738356244535) (lf 17114783959) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 13892722831) (lf 1695823) (lf 15033720928) (lf 13892722831)) (node (lf 15100813457) (lf 14698569883) (lf 1867971) (lf 15100813457)) (node (lf 8781505959783715618958) (lf 7047274537) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 17114325167) (lf 1153060608667254972) (lf 17114325167) (lf 17114325167))) (node (node (lf 14295408787) (lf 62128917192781) (lf 126455112319016) (lf 14295408787)) (node (lf 8412526040113556504708) (lf 69825498701915) (lf 1925332) (lf 8412526040113556504708)) (node (lf 34638307581975) (lf 139104127590573) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369609413) (lf 3227907) (lf 15369609413) (lf 15369609413)))) (node (node (node (lf 2483101701) (lf 15637995717) (lf 3252619) (lf 2483101701)) (node (lf 14429642887) (lf 990909030104334484) (lf 105565330604086) (lf 14429642887)) (node (lf 1417379) (lf 1843297) (lf 1925348) (lf 1417379)) (node (lf 4362575931) (lf 2056439) (lf 4362575931) (lf 4362575931))) (node (node (lf 9731907719) (lf 1053962173398220994) (lf 139647641436176) (lf 9731907719)) (node (lf 999903581619568782) (lf 15101272279) (lf 12885778496) (lf 999903581619568782)) (node (lf 12684992653) (lf 1892455) (lf 17047715966) (lf 12684992653)) (node (lf 69823350956079) (lf 16577650871) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 13892968591) (lf 14966989007) (lf 1335408) (lf 13892968591)) (node (lf 319523) (lf 6510321755) (lf 1925315) (lf 319523)) (node (lf 62126769446959) (lf 15638241449) (lf 62126769446959) (lf 62126769446959)) (node (lf 35738289143840) (lf 8523595838) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 14295670933) (lf 15101206735) (lf 16912810024) (lf 14295670933)) (node (lf 96218610196615) (lf 69825364451415) (lf 123159664394326) (lf 96218610196615)) (node (lf 9076653868811560468630) (lf 69826572574823) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 125908377247941) (lf 3293461) (lf 125908377247941) (lf 125908377247941))))) (node (node (node (node (lf 548883) (lf 14430101703) (lf 3244331) (lf 548883)) (node (lf 1252047976952643590) (lf 15101206673) (lf 1597620) (lf 1252047976952643590)) (node (lf 6715398561535624495238) (lf 140202833862871) (lf 16913186902) (lf 6715398561535624495238)) (node (lf 1581237) (lf 140203773452463) (lf 1581237) (lf 1581237))) (node (node (lf 11074117765) (lf 972891882010476680) (lf 12080775184) (lf 11074117765)) (node (lf 1777801) (lf 6308945942) (lf 15302311990) (lf 1777801)) (node (lf 1925307) (lf 9445746397716005191888) (lf 15435956326) (lf 1925307)) (node (lf 106115557138605) (lf 2056403) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 1187977) (lf 14832771277) (lf 12885426211) (lf 1187977)) (node (lf 6509830161) (lf 1843417) (lf 1736771) (lf 6509830161)) (node (lf 4058562945784431820814) (lf 8781695141208057757862) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 17114341567) (lf 141304224653533) (lf 17114341567) (lf 17114341567))) (node (node (lf 7674638256168252850312) (lf 13893165199) (lf 105564391079976) (lf 7674638256168252850312)) (node (lf 1351717) (lf 123709890928845) (lf 17046683715) (lf 1351717)) (node (lf 62126769446929) (lf 1941739) (lf 62126769446929) (lf 62126769446929)) (node (lf 9445602264933595480224) (lf 9445881518900173848766) (lf 9445602264933595480224) (lf 9445602264933595480224)))) (node (node (node (lf 1597573) (lf 14430036103) (lf 3195211) (lf 1597573)) (node (lf 1237127) (lf 14698602707) (lf 1867956) (lf 1237127)) (node (lf 468400752277372964) (lf 17114603743) (lf 15033262176) (lf 468400752277372964)) (node (lf 4228358203) (lf 1076488969238724782) (lf 4228358203) (lf 4228358203))) (node (node (lf 4764917767) (lf 630851) (lf 14228258832) (lf 4764917767)) (node (lf 14698373275) (lf 8191327264458147414166) (lf 12885450816) (lf 14698373275)) (node (lf 7315267629) (lf 9445746396616225063072) (lf 1925232) (lf 7315267629)) (node (lf 864795044787683500) (lf 1728691) (lf 864795044787683500) (lf 864795044787683500))) (node (node (lf 1216014781417381894) (lf 15906611405) (lf 1597603) (lf 1216014781417381894)) (node (lf 1581217) (lf 14967087323) (lf 15033172035) (lf 1581217)) (node (lf 12819226767) (lf 1908841) (lf 12819226767) (lf 12819226767)) (node (lf 12819292335) (lf 1153060609606910140) (lf 12819292335) (lf 12819292335))) (node (node (lf 7748434236364146507923) (lf 1712209) (lf 117659019165736) (lf 7748434236364146507923)) (node (lf 125905692565637) (lf 1135030266232520908) (lf 1867988) (lf 125905692565637)) (node (lf 12148170899) (lf 1941613) (lf 12148170899) (lf 12148170899)) (node (lf 1630403) (lf 141304224555201) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1335443) (lf 127008023044231) (lf 3318163) (lf 1335443)) (node (lf 14429642887) (lf 990910679573217476) (lf 1474672) (lf 14429642887)) (node (lf 385069) (lf 17114587351) (lf 139653010145376) (lf 385069)) (node (lf 12550824091) (lf 508967238281003056) (lf 12550824091) (lf 12550824091))) (node (node (lf 13355901063) (lf 1794255) (lf 15771762704) (lf 13355901063)) (node (lf 855771900466610318) (lf 14564384981) (lf 123158187999296) (lf 855771900466610318)) (node (lf 15906250925) (lf 1044961022799544484) (lf 17047576702) (lf 15906250925)) (node (lf 69823350956091) (lf 17114783927) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 113811198713999) (lf 5436465223) (lf 1867939) (lf 113811198713999)) (node (lf 15101075617) (lf 16846119067) (lf 15435874371) (lf 15101075617)) (node (lf 1450033) (lf 7584161833) (lf 1450033) (lf 1450033)) (node (lf 9371810785588751548590) (lf 2089087) (lf 9371810785588751548590) (lf 9371810785588751548590))) (node (node (lf 117110136283283) (lf 53331750395921) (lf 11275165736) (lf 117110136283283)) (node (lf 1368103) (lf 53332690001999) (lf 1736816) (lf 1368103)) (node (lf 4161200166) (lf 1067481769849749676) (lf 4161200166) (lf 4161200166)) (node (lf 15369674949) (lf 3252619) (lf 15369674949) (lf 15369674949)))) (node (node (node (lf 9463472261) (lf 13356277897) (lf 3187075) (lf 9463472261)) (node (lf 1319063) (lf 990910679573102740) (lf 12214362166) (lf 1319063)) (node (lf 1925293) (lf 53332622934096) (lf 1867888) (lf 1925293)) (node (lf 4362575917) (lf 2023651) (lf 4362575917) (lf 4362575917))) (node (node (lf 11342520455) (lf 1679437) (lf 11274616867) (lf 11342520455)) (node (lf 999903581619536014) (lf 1777879) (lf 15772155968) (lf 999903581619536014)) (node (lf 15906349229) (lf 60480119693350) (lf 15906349229) (lf 15906349229)) (node (lf 140200686117051) (lf 17114833147) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 6493974569610265067656) (lf 16040730831) (lf 2064547) (lf 6493974569610265067656)) (node (lf 1351843) (lf 6510321741) (lf 917571) (lf 1351843)) (node (lf 35737416605737) (lf 128108541542568) (lf 35737416605737) (lf 35737416605737)) (node (lf 35738289045536) (lf 9445881521099734106334) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 117110136283269) (lf 14027448465) (lf 139649252048936) (lf 117110136283269)) (node (lf 127004935774343) (lf 123710025195735) (lf 15302574166) (lf 127004935774343)) (node (lf 1499317) (lf 62129856897103) (lf 1499317) (lf 1499317)) (node (lf 125908377182341) (lf 3227927) (lf 125908377182341) (lf 125908377182341))))) (node (node (node (node (lf 9518817198302440767492) (lf 15503843527) (lf 3309867) (lf 9518817198302440767492)) (node (lf 1237139) (lf 14430150867) (lf 1736884) (lf 1237139)) (node (lf 8486322024707362447522) (lf 15101321431) (lf 139652339056726) (lf 8486322024707362447522)) (node (lf 1482921) (lf 131407143362735) (lf 1482921) (lf 1482921))) (node (node (lf 13221601413) (lf 1044953874094915720) (lf 105562780467216) (lf 13221601413)) (node (lf 972865490509791368) (lf 5839044630) (lf 15772074038) (lf 972865490509791368)) (node (lf 1053944579064430754) (lf 8302034753247350751392) (lf 16913317990) (lf 1053944579064430754)) (node (lf 139101174472885) (lf 2056371) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1384585) (lf 15906513101) (lf 12886237248) (lf 1384585)) (node (lf 6510092321) (lf 1794139) (lf 1736899) (lf 6510092321)) (node (lf 12819243183) (lf 9076843046387410583718) (lf 12819243183) (lf 12819243183)) (node (lf 12819325111) (lf 141304224522429) (lf 12819325111) (lf 12819325111))) (node (node (lf 10403094675) (lf 16040845519) (lf 11274838056) (lf 10403094675)) (node (lf 1315075282931302404) (lf 139103322218709) (lf 17047249022) (lf 1315075282931302404)) (node (lf 106114751783057) (lf 1958123) (lf 106114751783057) (lf 106114751783057)) (node (lf 1597507) (lf 9408965512754617893054) (lf 1597507) (lf 1597507)))) (node (node (node (lf 1204359) (lf 15503777927) (lf 3244363) (lf 1204359)) (node (lf 1499287) (lf 14430134419) (lf 15436513382) (lf 1499287)) (node (lf 468400752277372936) (lf 14967070935) (lf 15772418144) (lf 468400752277372936)) (node (lf 12819341499) (lf 1144045712696787118) (lf 12819341499) (lf 12819341499))) (node (node (lf 11208302727) (lf 12175328519692063703106) (lf 117657408552976) (lf 11208302727)) (node (lf 119859250946194) (lf 9076798002144061571222) (lf 13087801408) (lf 119859250946194)) (node (lf 4094009381) (lf 15504023779) (lf 2064491) (lf 4094009381)) (node (lf 1135012671898730668) (lf 1126035161941164210) (lf 1135012671898730668) (lf 1135012671898730668))) (node (node (lf 9731956871) (lf 14832738445) (lf 1736867) (lf 9731956871)) (node (lf 1843361) (lf 14832853147) (lf 15033983072) (lf 1843361)) (node (lf 16040583343) (lf 7584161895) (lf 16040583343) (lf 16040583343)) (node (lf 140200551833775) (lf 1153060609606779068) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 151734014066692) (lf 62128917192783) (lf 123156577386536) (lf 151734014066692)) (node (lf 125906229436549) (lf 1826911) (lf 15436775526) (lf 125906229436549)) (node (lf 846776247694688404) (lf 1639370194860736556) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728707) (lf 141304291655872) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1597587) (lf 8486466157489704943750) (lf 3309933) (lf 1597587)) (node (lf 14429905047) (lf 990910679573217428) (lf 2064564) (lf 14429905047)) (node (lf 10994736881380318609442) (lf 17114587343) (lf 15436906598) (lf 10994736881380318609442)) (node (lf 16845856923) (lf 508967238012370992) (lf 16845856923) (lf 16845856923))) (node (node (lf 7305658333200028598407) (lf 1794243) (lf 9664593936) (lf 7305658333200028598407)) (node (lf 999887088542466190) (lf 14564384981) (lf 15302393920) (lf 999887088542466190)) (node (lf 12684992677) (lf 1062975421309026468) (lf 2064496) (lf 12684992677)) (node (lf 35738356211759) (lf 16577781975) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 11745222791) (lf 7449747535) (lf 1925283) (lf 11745222791)) (node (lf 15101075617) (lf 9224371956933029675162) (lf 876611) (lf 15101075617)) (node (lf 35737416622121) (lf 15638257893) (lf 35737416622121) (lf 35737416622121)) (node (lf 1581121) (lf 8523726942) (lf 1581121) (lf 1581121))) (node (node (lf 12147925125) (lf 62128917192721) (lf 15771959336) (lf 12147925125)) (node (lf 56628540153895) (lf 69825498701911) (lf 2064596) (lf 56628540153895)) (node (lf 4161200150) (lf 1135037413930401964) (lf 4161200150) (lf 4161200150)) (node (lf 14295801989) (lf 3293453) (lf 14295801989) (lf 14295801989)))) (node (node (node (lf 11074084997) (lf 15638077639) (lf 3219847) (lf 11074084997)) (node (lf 1237129) (lf 1761367) (lf 14228570166) (lf 1237129)) (node (lf 1532079) (lf 53332622934048) (lf 2064612) (lf 1532079)) (node (lf 106115557187765) (lf 2023635) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1122439) (lf 6241787981) (lf 11275624488) (lf 1122439)) (node (lf 999903581216882830) (lf 15101272277) (lf 12885819456) (lf 999903581216882830)) (node (lf 15906218125) (lf 57181517430822) (lf 15906218125) (lf 15906218125)) (node (lf 140200686117047) (lf 16980599003) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 7674566190327676371080) (lf 14027448463) (lf 17046986878) (lf 7674566190327676371080)) (node (lf 1368227) (lf 123709890978005) (lf 1597552) (lf 1368227)) (node (lf 62126769446957) (lf 1925227) (lf 62126769446957) (lf 62126769446957)) (node (lf 35738154827808) (lf 9445881521099734106302) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 1237015) (lf 123709085573265) (lf 12215287862) (lf 1237015)) (node (lf 127005875364007) (lf 140202833862875) (lf 126458199326806) (lf 127005875364007)) (node (lf 1581239) (lf 62129856897071) (lf 1581239) (lf 1581239)) (node (lf 1630279) (lf 3178789) (lf 1630279) (lf 1630279))))))
set_option maxRecDepth 65536 in
private def p2735435 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f60de81c3024d 0x70e1cf83a507b9 0x14f618583010475 0x14fe1e583a5052d) (w 0xaba2a0c3bd0795 0x151604885438766 0x151e043808d0031 0xab6156839f0565)) (q (w 0xa62159c303040a 0x11922a4c07d03ee 0x12022a5c187030a 0x121a2a6c4610312) (w 0xfac1e7454f8586 0x1ec14b4551877a 0x15561de83ce8aa7 0x29a2abc1a70aa1))) (q (q (w 0xb0c2754559819e 0xb0c258455b858a 0x157e1ad83328abb 0xa52158c20b0561) (w 0xef41e6456183e2 0x159610682ac8ac7 0x15522b3c1b907b5 0xdb41e8455587d2)) (q (w 0x152c2a6456985b2 0x126403d84f88a97 0x125403d84f48a9b 0x101c20a84108ad7) (w 0xf3a2b6c117045e 0xc542a2456f834e 0xff620d83fc8a8b 0x15c6230818108fd)))) (q (q (q (w 0x15c40c3817d08c5 0x15ce0dc81dc8ae3 0x12020e4c1c9024d 0xab22bac48b01ae) (w 0xefc16b4577860e 0x101e20381168af3 0x15ee067830d0655 0x151e263844f0a8d)) (q (w 0x5d22bec045014d 0x5940ef457f8372 0x160e16883188b03 0x4322c2c1f50669) (w 0xef41ee458781ca 0xcd409c83768b13 0x6ac093458b8666 0xbdc15141ab8346))) (q (q (w 0x163e1b883328b1b 0x49a2c8c16d00d9 0x9dc19043c38786 0xfd41f980068b27) (w 0xfce2028116800f 0x49a1fac40f045d 0x1fc154419f833e 0xf0e1b583c2880b)) (q (w 0xcd2207c3bd07bd 0x7441f3459583fa 0x16660fe829c8b2f 0x166e23682f708f9) (w 0xa9a2cec287055d 0x5840ef459f80fe 0x2ec04380ae8b43 0x6940cf40bb817a))))) (q (q (q (q (w 0x6961838326833f 0x67a2d1c37b07ad 0x14f20cfc1a70a62 0xf5a29ec4850926) (w 0xdec27745a586f2 0xc41a345a789ea 0x16a603d82988063 0xd5428e45ab850e)) (q (w 0x7260e781c88b5b 0x8a20e7c1ff0545 0xdec1ca45af841e 0x58c0b084368b63) (w 0x16d617382968b67 0x16de0d481a1024d 0x16e61e583a3066d 0xf0c09381cb07c1))) (q (q (w 0xf8c1cd83e48787 0x41e06f810687c7 0x85a1c5c3670715 0xd9c1c6421783da) (w 0xace15c82b2871b 0x422082c0df0209 0xd9c1c7410981be 0xdd61b28374871f)) (q (w 0x3c21bbc36506ed 0x37407940f181ba 0xf9615b85aa81e7 0x80a1b7c36106dd) (w 0xd8c1c0420383d2 0x39e06c80e68703 0x8ba08bc403022d 0x10441174403881a)))) (q (q (q (w 0x45e20e8116845f 0x1002201c41f0805 0x106c20444018836 0xfde20a83f68813) (w 0x102a1fdc41507f5 0x1054209440b882a 0x8be20a822e881b 0x62208c4db0031)) (q (w 0x7bc00c42338466 0x7ae0f5801883df 0x620f3c1e70031 0x8dc00c41ed83da) (w 0x104e2348018846f 0x6220ac4d30031 0x12bc00c441b898e 0x107e2718018883b))) (q (q (w 0x62234c4e70031 0x132c00c44af89be 0x132e2678018898f 0x62242c4850031) (w 0x5c11d40198856 0x10ae226823a802f 0x8ea006c00d0475 0x115c21540138026)) (q (w 0x104622b84108477 0x104a0f3c44b03cd 0x115420a4413887e 0x106e227841a882b) (w 0x107a20ec4470839 0x117c234441f88ba 0x113622d84ae8857 0x132a227c451098d)))))) (q (q (q (q (q (w 0x110c242445188a6 0x66210801888af 0xa7414581f703dd 0xf3a210c2e7052e) (w 0x12161ba8469827a 0xa5c14e824b074a 0x772257c2e70a7e 0x12141e544c782ca)) (q (w 0x154c14581ea890b 0x92c24244cb853a 0xb9c2a083bd052a 0x134e0cc81de899f) (w 0x1760a3814d00b9 0xf820a6c13906e9 0x59c09344db877a 0xbcc1ed416982d2))) (q (q (w 0xc8c2b4839889bf 0x139e0b181de89c7 0x14fe1b083630729 0x36606d80d90219) (w 0x36e117841706dd 0xf3a179c2f3063d 0x14c031436f8782 0xbce16d82f2882f)) (q (w 0xcfa2b4c19d03bd 0x1f40f3433f81ee 0x82411245ab80ea 0x158617585608b77) (w 0x3400980170839 0x34009842a8b7b 0xdb41c945bf8a6a 0x170e0e281e48b83)))) (q (q (q (w 0xa5a2e2c09b0ac9 0xc4c15645c7856a 0x172e0e884da8b93 0x171a13cc40d04f1) (w 0xe9c1e7440d850e 0xd8c1eb45c782de 0x173e0da83da8b9b 0x14dc29c83eb097d)) (q (w 0x174e10583428ba3 0xbe4190825707ad 0x5c009841484af 0x39408842f9801a) (w 0x69c22e819e882b 0x175617782ac833f 0x17522dec4bd0b79 0xbb22eac07f03fe))) (q (q (w 0x5ea2ebc2990492 0x5c0f645d981ea 0x55c0ae84068bb7 0x34009844e8bbb) (w 0x16fa2efc501002e 0x13e22dfc535002e 0xb6418f4315862a 0x81410685da8bc3)) (q (w 0x5c009844c8bb7 0xec11445e38a5a 0xd0c0a581048bcb 0x841114105868e) (w 0x3dc08645e78452 0x17ae14781ee8bd3 0x5d2149c29302dd 0x18a0bac1b701f2))))) (q (q (q (q (w 0x12a2f6c065003a 0x760318065003a 0xcae185827b0655 0x4cc011824f0095) (w 0x103a011c05f00ca 0xbbc151424f876a 0x17c6173829c8bdf 0xa92017c02f0061)) (q (w 0xfac207403180fe 0x17d601f81ee8be7 0xe522d8c34f0b61 0xa1c14a45f782aa) (w 0x2fe05780be8bf3 0x17ee15f81f50529 0xa614a8029052d 0x79a2fec5ab052d))) (q (q (w 0x54405e45ff80ce 0x1e42ff460187c6 0x180e2c684e48bff 0x154a302c1850905) (w 0xb0c14b45538582 0x181c2d584828c0f 0xb3c16984c50b57 0x13142fe84828c0f)) (q (w 0x182616084c48bfb 0x5ba2cfc1e90b3d 0x1344241860b81de 0x2405781950322) (w 0x18360b284dc8013 0x119c26e83550219 0x6640b7818701ca 0xa9c0b9860d03be)))) (q (q (q (w 0x81c1a1417383d2 0x18361d883830687 0x79c03481730905 0x2626285ff0012) (w 0x1ac00b82eb0b55 0xb0c053406989b2 0x14c03481e70082 0x2421480cb017a)) (q (w 0x17fc270859f0362 0x7a42f780c7098a 0xb0c2cc84d08013 0x112c2d5828b03de) (w 0x12403780b080d3 0x17740b083f707f6 0x1400084d70892 0x61c2334001845a))) (q (q (w 0xb640cd84830002 0x76c0ee812b00d2 0x1632000c5ff0152 0x4262404983d2) (w 0x181c25680c70012 0xff41f94001893a 0xadc2a24009810a 0x1be2628069850e)) (q (w 0x5d4095819b0011 0x13540ed81dd02ee 0x5c18982ad0422 0x17f412481fd03ce) (w 0x120c14382b707ca 0x112426c84d1098a 0x244002800309ae 0x1bc27240038992))))))) (q (q (q (q (q (q (w 0x133406380030372 0x133400084c9095a 0x32000c607093a 0xc1c15983270502) (w 0xc9a001c2bb0122 0x79a002c30304f6 0x692001c4d90006 0x1400180170502)) (q (w 0xe06782bb09b2 0x1312002c1e9054d 0xb1402180a700f2 0x1324067800500fe) (w 0x2630380010006 0x132c05380470315 0x79c03384c50582 0x112c002807f0012))) (q (q (w 0x406780030992 0x340f340038c0e 0x7d414c4005802e 0x138417384c48013) (w 0x3c2000c0010006 0xedc15840038272 0x1be0f4833e80cf 0xa6a000c6050001)) (q (w 0xc341f140858662 0x4ae18b83e28163 0xdcc1de81a90799 0x64417583ce82e7) (w 0x5de065857c82eb 0x772108c5d7052d 0x64c1f0422d82c2 0x41c01b4197832e)))) (q (q (q (w 0x1641048357011a 0x2bc0098333023e 0xea416983c505d6 0x1ec2d48187053a) (w 0x131424181f50586 0x3c26c84e109a2 0x41e000803f0002 0x1582124c3130025)) (q (w 0x2ba158c287056a 0x922159c3c105aa 0x83415882ad05a2 0x25426c84c5056e) (w 0x78e0f180a6841b 0x62a106c20d09c1 0x834000403d807a 0x2bc0ba8012841b))) (q (q (w 0xef400782d1062e 0xb4c167829682eb 0x13940ba81968493 0xcc42d48049073e) (w 0x6540c8816f079a 0x3c26c82b3015e 0x1ec12484d109c2 0x131416184c50906)) (q (w 0x41c000820d0992 0x5d618985c4820f 0x2bc0d682d30aa5 0xf3c1e58191027a) (w 0x6560eb82e70566 0x5940cbc0c303b9 0xc9c1428429041b 0x33c0f482a305de))))) (q (q (q (q (w 0x139426e81b90582 0x4007819507d2 0x41c26682e7093a 0x3542cf80bc832b) (w 0x2bc0e0805705a2 0xfb41e781910b6e 0x112c1738195095a 0xacc08384cd09b2)) (q (w 0x6462628001001e 0x6561f680d70651 0xaec04a83070ac9 0x40c884c9012b) (w 0x62708107099a 0x41e03d81f50539 0x1be26a806f08cd 0x1c40b6828f00d9))) (q (q (w 0x4c002406d8116 0xd6c037400589b2 0x16ea037c34d06ae 0xb940fa800504f6) (w 0xfc262810705be 0x92609f83768323 0xace124806f0671 0x9ec167c06f0455)) (q (w 0xc0e037849c85ab 0xacc1d182e105ad 0x1dc077802b066a 0x1b414682fd03ce) (w 0x64416a80050002 0xace181849d0c12 0x79c148830105ad 0x162c07782e1077e)))) (q (q (q (w 0xacc10b832f066a 0x13640028303044e 0x18240c882d50002 0xa041674291893a) (w 0xa46304849d0522 0x1324067859f014d 0x7e40f3807100da 0x18240c880010522)) (q (w 0x1b614580088003 0x10c0f38071098a 0x630481910002 0x15e20c8c30b064d) (w 0x4268429185fa 0xace1f6856e8003 0xf8a167c1b903b1 0x120a16ac25b04ba))) (q (q (w 0xe941e540018002 0x90e1218247052a 0x19a0f3c07303cd 0x1bc1134067851e) (w 0x1e40398233007e 0x81426881f50012 0xa1c15b849d0896 0xb5e0638572851f)) (q (w 0xbac171828f0009 0xbf60f38008851f 0x8ac1d48209003e 0x7d419983390446) (w 0xfc0f343038586 0xea41138009003e 0xc0c199833904b2 0xbf200fc1f50586)))))) (q (q (q (q (q (w 0x97401f80430386 0xb0c111822704b6 0x3c42c241e783ea 0x16a41ce80470086) (w 0x9640e183dd0456 0xef40f3826104c6 0x7c1b981f50586 0x134400f83c50c06)) (q (w 0x1414784c903d2 0x426682eb05c6 0x403784d08003 0xfc0534001893a) (w 0x131400084e0800b 0x7e16181068003 0x120c00084d1098a 0x1be03d840c8003))) (q (q (w 0xaba083c1f50bf1 0xc3c15741e7851a 0xc1994223851a 0x2001c3a9066a) (w 0x1cc036426182fa 0x98e0d881d880db 0x1672147c3b50b2d 0x98424142fd8776)) (q (w 0x3400b841a84c3 0x106a181c4f30026 0x17aa038c07100ee 0xedc15682af042a) (w 0xb841468290842b 0x64e0c980ae851b 0xa4613d82810025 0x49a0e4c1c9049d)))) (q (q (q (w 0xf3c1e5813d031e 0x14b400685e2849f 0x64e0c980b68617 0x5460a8826b0719) (w 0xa9212ac2550405 0x58c06c426b85ee 0xc36161854881b3 0x111422c835501b1)) (q (w 0x3660c38185087a 0xb641b6819907a1 0x324191839903be 0x174a198c16504ee) (w 0xbbc1f14339865e 0xec41f0433f86f2 0x36606c84408777 0x19a1f2c25b0659))) (q (q (w 0x94412440678116 0x5ce1f581728117 0x41a038c07b00e1 0xb0c0364107856a) (w 0x19e15e806680db 0x1082121c2450485 0xfa42674249857e 0xfde03d84ca84a3)) (q (w 0xd2206dc36101b5 0x2121a2c345073a 0xf3c1e985c7074a 0xd261f48588810b) (w 0xeea1b0c3b50b95 0xbe21ddc3bd07d6 0x5f425542f98a36 0x206040817887f7))))) (q (q (q (q (w 0x621fec3ff01cd 0x10d4009800d002e 0xf961f2832887ff 0xe4c1cb812d01b5) (w 0xe5e17d83d6825b 0x8fe190823f063d 0x101a003c0d9000d 0x3641f9440781b2)) (q (w 0x45e06c811687e7 0x1772210c0d90ad9 0xd5c19c40d981b2 0x3400984508673) (w 0x362214c50f002e 0x10f60ed81df0366 0x2ba220c0f702f1 0xbf2035c06b05a6))) (q (q (w 0x47c0d64097812e 0xaf42be41198232 0xb4e161829c823f 0x14b217ec1f700f2) (w 0x1024101444586aa 0xdac1e6420387ea 0x3dc087440986ca 0xd940fa8332821f)) (q (w 0x1cc208436986d2 0x112617384f28823 0x10121b4c35b06d1 0xee41a5817b03fe) (w 0x4840cf8408880b 0xec42f9419f8a62 0xd401980be8813 0x6142494035801e)))) (q (q (q (w 0x112e06381dc817f 0x6e429a83b107cd 0x11661b3836b0362 0x124a208c0790821) (w 0x3dc2bf4483830e 0x80404182a6893b 0x2fc241816a8107 0x2c205fc121023a)) (q (w 0xab2058c3670362 0xaf415642018122 0x12b61bf842086cf 0x692264c06f09e5) (w 0xedc19c41a58572 0x2c61f480b08573 0xce613982dd0645 0x6d60dd81b5080d))) (q (q (w 0x67e29883ed033d 0x7640cc844907a1 0x11da0ddc36506d6 0x6ec0b18449830e) (w 0x6e40cf84bd0a62 0x67c25e817d094e 0x6c003419f8a5a 0x143c0cf8492800f)) (q (w 0x10d4106852c833f 0xfa4058857b050a 0x14d41628531097a 0x124c0c2850f033e) (w 0x124a0cfc0c70163 0x4bc2f441bb82fa 0xbc422c84210a46 0xb64137831f05de)))))))) (q (q (q (q (q (q (q (w 0xce40cc83d109c6 0x6cc0db819f03be 0x13641b2835f06d6 0x58c05881bb094e) (w 0x4be05881630896 0x14b20cfc0c70645 0x14c42498449025e 0x4be2498185097a)) (q (w 0x10d20ddc07b09e5 0x2c406080c9023e 0xc7c16c84c886bf 0x124c0dd80b106be) (w 0x1404048812f0a02 0x124c0c284bd025e 0x326064822c8163 0x25c253849d0979))) (q (q (w 0x4bc28082b705de 0x6ee05885350a46 0x33414c821d014d 0xab415783b70376) (w 0xa1c15b854308ee 0x4bc28082ef09e6 0xcc05b421d8162 0x8740398411015e)) (q (w 0x150c1db81bb019a 0xa1c15b82ad055e 0x8e4092847709e6 0x2c4177812f0a02) (w 0x61c07981128067 0x11c1b481f70436 0x47420881090532 0xadc14380bf0242)))) (q (q (q (w 0xd40c481d4816f 0xabc2a183b7016e 0xa1c15b8097055a 0x494090803309e6) (w 0xbbc09785010472 0x4bc28080910162 0x120c23b4033888a 0x176408640338066)) (q (w 0x77c0ce81b4806b 0x2de0e283ba8163 0x2c606c80b103b9 0x128a05fc17d0951) (w 0x74c20740f382fa 0x107a084c3b1070a 0x61424a4113807e 0x4860b1853e823b))) (q (q (w 0x4960d883ab02f5 0x15a2097c04f006d 0x61424541bb82ba 0xd8424d41d5896a) (w 0xed40df83e0843b 0x8b607b8340837f 0x6fa049c09308a1 0x126423f8481077a)) (q (w 0x8e60bf8480837f 0x126424083eb037d 0xabe0c284c2837f 0xe621a0c37301e1) (w 0xabc24c435f82c6 0x6f601981bc855f 0x16da093c033024d 0xcc0d543658066))))) (q (q (q (q (w 0xda601983c28357 0x5a2006c0330019 0xcc00941698066 0x5e01980168027) (w 0x93a1b5c0330bb5 0xcc0e4424f8066 0xce01982908393 0x120424c80b7091d)) (q (w 0x2260448092816f 0xe4c1c081590731 0x566043841e8127 0xf8c148c1510179) (w 0xe6600684568727 0x125a1d5c1b7080d 0x5c20f41bf837e 0x9ec019800d0777))) (q (q (w 0x91c24243c38502 0x5c00983988823 0x3400b84128733 0x1640c980bc883f) (w 0x4c1dd4059811a 0x72c1c94193801a 0x72e1b481270762 0xf8a1c9c1d30c01)) (q (w 0xe4c0e543bb83a6 0x7340e381268397 0xc4418b85bc838f 0x3ec02b8036839b) (w 0xe4e009841e81f7 0x107e0db815b03b9 0x1242002c2c50009 0x22c0154435830e)))) (q (q (q (w 0xe0c1d883488117 0x56604681588707 0x111605e815107cd 0xeaa1cec39d0669) (w 0xdcc2b143ab8366 0x21c046841c8893 0x11de0b981bc88b3 0xef41ef826709b5)) (q (w 0x6ac224836887bf 0x3c21b4c4db03a6 0xd0419a4137826e 0x3bc19a43418666) (w 0x16b423841f983f2 0x11cc1aa8524866b 0x11f41aa85388893 0x6f41c284088907))) (q (q (w 0x163a1c2c3650352 0xe3420741f383e6 0x10261778360871b 0xd8418883170615) (w 0xe361ef838c8623 0xf2a0c7c18f0359 0xdf425644118822 0x23c148828e86fb)) (q (w 0xadc04b428f83a2 0x4861aa8120812f 0x80a087c353021d 0x3c02c41e983d2) (w 0x1661b1837c801f 0xcaa007c235001d 0x97c1c74203819e 0xdc07d8229068a)))))) (q (q (q (q (q (w 0x8a207dc20f01fa 0xd4408640fd807e 0x10602080a68453 0xe620a3c14707c5) (w 0xd4c23c4235862e 0xd54288425f869e 0xc04194429188de 0x9ec0c842b785c2)) (q (w 0xc0610781ec8323 0xcae0d5836f024d 0xa8a1a2c3a3079d 0x14f212ac40b04aa) (w 0xbac1c942438486 0xec097434f85c6 0xbbc17b80b68077 0x4be2048538816f))) (q (q (w 0xd461de84690a81 0xee081820f0075 0xc0e17082e90605 0xd8e19783570b09) (w 0x14c05e825b00c9 0xdc40fd833686df 0x10260af81b486fb 0x3a619780e90b29)) (q (w 0x101e0cd819d080d 0x10260ed840903bd 0x7aa165c2fb0595 0x7ec11d8013002e) (w 0x7fc15342fb83fa 0xbac1cc440b80fe 0x8402f446985c6 0x5942114027804e)))) (q (q (q (w 0x4941a5449382c6 0x10941c780c3098e 0x33c01d819100ae 0x40c107803f006e) (w 0xee4039807908ae 0xde16082e7092a 0xa2c22b80210ab1 0x49616085f10b6a)) (q (w 0x58c0ee80c10009 0x40c0bd85710362 0xdc2da83ad024a 0xb0424a83b902e2) (w 0x16047848b0472 0xde160835901f5 0xfb425783e505f5 0xb9c0538021083a))) (q (q (w 0x16d4144828b0be2 0xb04053803f0582 0x28401b818a81f7 0x75c039807908ae) (w 0x654121832c806f 0xdc240857507da 0xde00282c105ce 0x840eb803d08ad)) (q (w 0xa2c06780a701f6 0x1401b85b50be2 0xbf422b40058582 0x141738087011a) (w 0xa2414a40058916 0x2ba01bc2e30043 0x15c05e80b505a2 0xa414b807303d6))))) (q (q (q (q (w 0x9a418c4029852a 0x2d201ec0b9016a 0x5e403f802900d6 0x2f2014c15301ea) (w 0x1441b780b50b06 0x1ae0c2844280af 0x5e403f80cd0395 0x5cc0c1847901ee)) (q (w 0x12a41d885250a3a 0xc2c188831707be 0x116c2ab82e305d6 0xcda050c1c5092a) (w 0xa241d740af8526 0x2d607080e30476 0x2e61de81d3049d 0x1504242824b0539))) (q (q (w 0xe9414a40e3877a 0xb8c175842881f7 0x49616185608207 0x38a0b9c3790255) (w 0x38e17382c100f6 0xe1c08082130695 0x1044160857a8203 0x7ba0bdc2e7077a)) (q (w 0x4641c641838476 0xb9c2aa8351031e 0x6461848382831f 0x1fc01480a500ad) (w 0xa60a980f502f2 0x77202bc4070879 0x15e02b81b702ae 0x296179822f0161)))) (q (q (q (w 0x17d2058c40703bd 0xbf414b80a70516 0x21c0f540f58586 0xb0c07a829d011a) (w 0xb0c07e408d85fa 0x8fc12b80a481fb 0x2c606c80b082a7 0x18e031813b0039)) (q (w 0x18206cc55d0011 0x153c14a4061808a 0xbbc1dd413b873e 0x5a402a801c82af) (w 0x6f41c483e280ab 0xd920cac1a906ca 0x1560d481a100aa 0x6f61c481cd0775))) (q (q (w 0x74e2ae803102ed 0x84e062842700f6 0x126211cc0c10b85 0x3340f24243830a) (w 0x14c0304269838a 0xc8c1368277084e 0xa6c051829480c3 0x12dc0c2848c8147)) (q (w 0x73e0e782248527 0x92c14ac2c3008a 0x124c1de8541090a 0x9b40ef847908fa) (w 0x58c28e424b8642 0x8bc1d58462852f 0x12141f0823d076a 0xef417782f505e2))))))) (q (q (q (q (q (q (w 0x11e423e824b02be 0x77c14b846708ea 0xa4c0cc81db0362 0x118a11ec293018e) (w 0x9cc1b084210366 0x11d423c847d02be 0xa5c0a0c14108ce 0xc8c17782f505e2)) (q (w 0x6640ef81db063e 0xa4c11e82d9018e 0xe441cb822e847b 0x11e2125c1df0812) (w 0x8fc12b824b014a 0x173c2e680490642 0x66411e80c705ee 0x56c203423d8526))) (q (q (w 0x8bc1d581dd03b6 0xd84178827308c6 0x31c18b831f0646 0xd3c1ba82530252) (w 0x158c1e7824d05b2 0x11e423a8467077a 0x954016858c8497 0x49c094826b036a)) (q (w 0x11cc231840501fe 0x168c2b381b106f2 0xe9c1e083db07ae 0xc8416c83cf068a) (w 0x31c23a843f063e 0x11e4125847d0b36 0x8bc20340ff853e 0xe54272814305b6)))) (q (q (q (w 0xf4c1e7836d077a 0xc8411f82d904de 0x7740ef8121063e 0x8bc058412982c6) (w 0xe5427282730286 0xf3c1b683bd06be 0x2c60b1812107a6 0x10840a1c1430729)) (q (w 0x674268824b81b6 0xbd40c681630242 0xb64191827305e2 0x4a417a82f10162) (w 0x58c0ef81dd031a 0x31c07f83350a3a 0x1240a980fe8163 0x2c417b85cf0b9a))) (q (q (w 0x126149823d018e 0x2c623281a708c1 0x3fe25f81a70929 0x18a094c13b081d) (w 0x4a40a8813b81a2 0x7d423b838502d2 0x120422184250342 0xdc4190827704da)) (q (w 0x1262094c01f0a82 0x4a40a8c4c3034e 0x4ee0b4813a8253 0x54e11682a102f1) (w 0x11dc07b83e306f2 0x120422180b7037e 0x54a05bc2ef06aa 0x55c25c837901ee))))) (q (q (q (q (w 0x111c10e81270212 0xd4405b81a70346 0x4a40a882ef06aa 0x2c602480b101fe) (w 0x69c22181950731 0x16f40de81aa816f 0x2dc084c4470902 0x4ea094c31f05de)) (q (w 0x16fc21d81a100a6 0x9dc09484c308be 0xb8c175832304da 0x2c607f80b105b2) (w 0xe640fa82c30041 0x5a4028801d05aa 0x110c212847706ca 0xdc41a881a1034e))) (q (q (w 0x7c24040218a82 0x304062802101ff 0x4c40b5402182a2 0x69c11a80b68253) (w 0x2de17582e30212 0x1540e0825b0175 0xd94062843b00a2 0x130c22f85bf0342)) (q (w 0x8417182eb016e 0x8605880c10092 0x3441bc85f703c9 0x9dc177842307c6) (w 0xe5202ac323063e 0x15411c815502e6 0xf7c1d8847304be 0x15441b682d9069e)))) (q (q (q (w 0x119423e84770ac6 0x9a202ac43f08f2 0xf8c1bc839502aa 0xc7c17780b1838a) (w 0x76065801c816f 0x89205dc0450449 0xffc161804503da 0x4c00682fb002e)) (q (w 0xc7413683170476 0x2c406282d905de 0xb8c2b1837106da 0x12fa058c3bd079e) (w 0xdb405b40a18142 0xef41e782d90ac6 0x8402a80a106aa 0xe7c18640b78092))) (q (q (w 0x5ac03083690096 0x16f418f81bd05de 0xdcc05b84470902 0xb8c16c856306e2) (w 0x8405083bd079e 0xd5405840618092 0x12401080550142 0x182c22c405580c2)) (q (w 0x7341b481cb0742 0x154223848100f6 0xdcc1b880610182 0xabc01080490ac6) (w 0xb0c022822a8043 0xdc407885b880ab 0x14406880630bda 0x7ec14a406182ce)))))) (q (q (q (q (q (w 0x9b403084248143 0xc7c190859305b2 0x1254221836503ea 0x1860d381a905ee) (w 0x1441ea829f0051 0xbdc18e82d90b4a 0x9b405080628053 0x7040bf847f0052)) (q (w 0xd94212816700a2 0x68417b8443018a 0x8403080c1034e 0x7d414a40298092) (w 0x9b4030c42700a3 0x28617b83210b26 0x28417b82130901 0x1240108029097e))) (q (q (w 0xf3c1d280a28053 0xbdc0fa831f05b2 0x28e0fa80a28143 0x1632058c0fb079d) (w 0x2de022822503fe 0x6142a781f50161 0x10940fa80b68163 0x9dc13681850a9e)) (q (w 0x2c417b82d9063a 0x2de08080128163 0x8402480b10239 0xd5c1a140b18052) (w 0xf5c2de84b906f2 0xdc41cd83bf0b46 0xb641e983cf068a 0x1ec06c40d1863e)))) (q (q (q (w 0x3c61e783a50902 0x114029802303a5 0x16f41368277084e 0xb6417182eb063a) (w 0xbdc06880c101e2 0x8401480b1097e 0x7c24a40218092 0x2c62f080490053)) (q (w 0x16cc03f80cb0395 0x149407b81df02f2 0xd4405c83e10762 0x2e61de847908b6) (w 0x3460d583890775 0xb8c175830b092a 0xbbc09784a90172 0x116c0cc80210162))) (q (q (w 0x2c601080c70a72 0x8fc0da825704f1 0x5740b081db0642 0x14ac0cc82f703be) (w 0x8405880c708f2 0xc8413680508163 0x97c2e085408173 0xde4191847305b2)) (q (w 0xf841f181410762 0x2e417782f505e2 0x77c24981db0362 0x84024847d077a) (w 0x124a078c0b10332 0x66417b81df0172 0x8402484e701e2 0x8406380b10332))))) (q (q (q (q (w 0xe7c16180088163 0x116c24a856b06d2 0x31c16c831f05de 0x2629c83bd079e) (w 0x173c29584dd0149 0x11e417b8257047e 0x8402480b10012 0x51a004c021018e)) (q (w 0x9b400e816b0292 0x31c18b80530646 0xdc416c834f0846 0x158c1e7833106e6) (w 0x760eb847d077a 0xb641ca833f063d 0xef42b183cf06da 0xbc4139824a814b))) (q (q (w 0xb6418f832305ea 0x67424c854d010a 0x6c4052818d0242 0x774273826102c6) (w 0x12400e80c702c6 0x7600480b10042 0xf3c197860d069d 0x120c12f83bd0892)) (q (w 0x12400e834d06aa 0x282004c0090162 0x840588009018e 0x7628480098092) (w 0x74010c01f0915 0x98c16a40498012 0x66408c812900c6 0x11bc288816303ae)))) (q (q (q (w 0x10c4029831701a2 0x12417581030186 0x7540b184d30182 0x144423784530a2a) (w 0x69c24540a18012 0x4a403140a58012 0x5f405e811904b6 0x76425181b1011e)) (q (w 0x30c2188053059e 0x58c0cc81df0182 0x40c2378511096a 0x284052804905d6) (w 0x6c409540498012 0x30c20b843080c7 0x1ec0b7408f8182 0x7740d883df0742))) (q (q (w 0x58c1af826d011e 0x4d409c813f03aa 0x1444148846f06ea 0x40c2b1824d06da) (w 0x122c02483bd079e 0x18c0ec408f8012 0x100400d80e680c7 0x3dc08783f3021a)) (q (w 0xc5c2c440a186fe 0x66c050850b0762 0x7242518063033a 0x114c286839506f2) (w 0x23c0ea837302c6 0xdb4288829108de 0xef41e781030ac6 0x18e00480490a2a))))))))) (q (q (q (q (q (q (q (q (w 0x114408085b10a15 0x1d403e832b0852 0xdcc1b8839b077e 0xf3c1a2808506da) (w 0x75203ac45307a6 0x81c05d407d8012 0x30c218855b03ea 0x16c4285826d03ba)) (q (w 0xdb40dc816306be 0x21c05e408581e6 0x8cc218805d00b6 0x304061803905de) (w 0x77408885670202 0x6e4229849d0a16 0x71c044803480b7 0x49c025805b0946))) (q (q (w 0x2bc07280eb01de 0xe6c1d183a70782 0xbac0818085079a 0xa44229848b00ea) (w 0x1f40b180630092 0x74004846f0a22 0x760f080648013 0x77c0ed815f0755)) (q (w 0xc601880f4806b 0x72024c04f0039 0xfac121401d80a6 0xb7418e405b85ee) (w 0x1734299405d84e6 0x1d6090852a80c7 0x129203ec0bf0929 0x2160be822f0756)))) (q (q (q (w 0x21e268851905b6 0x21c18f82f10109 0x9bc06384d10a32 0x12340cc819d09c6) (w 0xef406384e703ba 0xc6c00481d707de 0x11c4149851d02c6 0x9040cf4085866a)) (q (w 0x1474042827306be 0x2162388293066a 0x2142c980b90845 0x11e414f83eb0b36) (w 0x21e18d800908ca 0x7d400f82fd0681 0xcbc19983c50113 0x113401f81ce811f))) (q (q (w 0x7d416182fd00da 0xc84136831f05b2 0x146028843a8143 0xa8c152802d03d1) (w 0x18c02885a3005b 0x9dc137806107d6 0xc8416d826d0142 0x45406d4051863e)) (q (w 0x3fa030c0930702 0x14419182d900b6 0x9940f085ec80b7 0x124112842b042e) (w 0x7d4161806d008a 0x24e1f5843b019a 0x20408780070219 0x8b404180f70722))))) (q (q (q (q (w 0x89414781ff0936 0xef40fa80450196 0x24c1f7855d084e 0xcec02d826d04ee) (w 0x1744177831b053e 0xbd417883f505ee 0x4b2003c26100a2 0x7d402a405b80c2)) (q (w 0xfac049843b06ae 0x1141ab822a80ab 0x157421384b903ea 0x16c136827700aa) (w 0xa7c2018419000e 0xbdc17a82f10ba2 0x14ca003c26100a2 0xbdc00384bb07d6))) (q (q (w 0x21418d800900a2 0xce42e84007810e 0x24003823f05ee 0x7d404740078636) (w 0xd4c028c34d0892 0xc6c0048087000e 0x15ac0184007810a 0x16e22d85d105ee)) (q (w 0xc74185826d0039 0x11402d82d905d6 0xbdc06080c5086e 0xb0c0fa80370ba2) (w 0x21418d8009097e 0x9f41c9401d800e 0x9f42df405b8506 0x1fc0f140618506)))) (q (q (q (w 0x7fc0f682a900f2 0xdc03082250092 0x7d4161806d008a 0x1261f5845f0876) (w 0xb2c0d880a90079 0x9bc01682c709be 0x18c18d829f063a 0x123a016c2a500fe)) (q (w 0x28c00f800306ae 0xb2001c1f505fa 0x1242d1800305b2 0x21400e80c100ba) (w 0x31418d800907d6 0xdc0304003800e 0x15421d81f50586 0xa7c062800305ee))) (q (q (w 0x241f58007010a 0xa0c14a40038636 0x62c01d828f039a 0x1ec03c841d08b2) (w 0xef403681f503a6 0x2f40e8818a803b 0x7c20e8459009e 0xcda016c06d05fa)) (q (w 0x107406c80250752 0x14c007805f0046 0xbac1e285bd04fa 0x11400e82ef005a) (w 0xfbc06080c5084e 0xdc036831b0012 0x214001855d03ea 0x97c0284003800e)))))) (q (q (q (q (q (w 0xbc416d831e800f 0x7606d8142801f 0xfc00c82770899 0xa8c0ff8225008a) (w 0xc8416c826d05fa 0x1b416181f5063e 0x8bc02b807c804b 0xb6295847904c2)) (q (w 0x8c112840b02ed 0x10dc02280cb00a6 0xc2c136802d04ea 0xa416c82eb0646) (w 0x7d41618037001e 0x214001802505ea 0xa60eb83ee8047 0x1640ad80f90289))) (q (q (w 0x6740cd84070756 0x118c0418035009a 0x8ac1ab828f08e6 0x114065805b07f2) (w 0x11d4211822f0806 0x74203402d84c2 0x139c11781dd033a 0xcc4016807502c6)) (q (w 0xa41de80230672 0xdc01282ef05ea 0x2400781f50586 0x98400180850636) (w 0x8e0fa82d2803b 0x1c00180c70039 0xe18d8009010a 0x61c24a40078312)))) (q (q (q (w 0x1e00384b6803b 0x9622d856b0119 0xa601881870885 0x8bc01a841f080d) (w 0xa403d8491005b 0x96130802504de 0x7413b81870849 0xc00780250196)) (q (w 0xc7c16c823f0642 0xc0858571000e 0x96085854a800f 0x1c0018029818e) (w 0xb0c1ad822a800f 0x9b4018c04703ea 0xa400380030642 0xea40f940078006))) (q (q (w 0xd601280028053 0x7421a83390059 0xbc417a82610006 0xd40638035000e) (w 0xc0858570800f 0xc041134003800e 0xb0c023806d03ea 0x1e1b180dd01d2)) (q (w 0x85c00980290249 0xc401b822704b2 0x760fa82c3008e 0x63a014c00d03dd) (w 0xfa412880e3073e 0x11c400f84608063 0xc23782e7006b 0xf600185088077))))) (q (q (q (q (w 0x752010c0030041 0x161c05740478006 0x16a407b83ad0752 0x11c0b1848b01e6) (w 0x7d401083c5078e 0xec12f82c3007a 0x8600185110012 0xbe201dc03301f9)) (q (w 0xcc0f880fd0412 0x154c1fb85f10512 0x115417e848d00f6 0xd7401082bf05ce) (w 0xdf409b83d0808f 0x894104801306e2 0x7c22b803f0066 0xafc0fa803705fa))) (q (q (w 0x17ec14583a9074a 0x84023803785ce 0x142c01b85170043 0x94010c0210006) (w 0xfe0dc83d8804b 0x1474290804786f6 0xf40eb82c10062 0x6042524025804a)) (q (w 0x72012c021004a 0x94010829f06b6 0x961f4817a803b 0x740108187091d) (w 0xc0128004803b 0x12da001c03d003a 0xb9c2a983a50566 0xea002c03d0006)))) (q (q (q (w 0x81c05a4021841e 0xb0401083f7020a 0xa241d483a5073e 0x5ba010c2fd0aa6) (w 0x6aa012c3d1029a 0xc9a018c249016e 0x58c13381df0182 0x116c21f80b50696)) (q (w 0x940cc803101be 0x7c4010821b0442 0xeb41d48289000a 0x5f42f8839f074a) (w 0x74160807b0aa6 0x61c01e800305ce 0x7f419b40038006 0xf14004400581de))) (q (q (w 0x7d419980370112 0x741ab8007065e 0x134c1e740038006 0x12c421684f502ca) (w 0x1e17083bf0006 0x8da004c5810a05 0x79c1ce80dd01de 0x2541568219043e)) (q (w 0x12cc004842e803b 0x1c208801d0013 0x66419280d30182 0x2b40d680b30156) (w 0xf2c09e832901aa 0x761df82e1079e 0x66400e828d0011 0x35400383bf079e))))))) (q (q (q (q (q (q (w 0xb8419480d30182 0x26001841a800f 0xaaa00ec3b30691 0x62010c1ed03de) (w 0x31c0ef811f02c2 0x96048841d0332 0x30406585a10031 0x113c20e8199004a)) (q (w 0xc27540198826 0x12240018486804b 0x76182801c8063 0x2c00a800908b9) (w 0xb9c0d740098022 0x61c0b7801908a6 0x106c221807100de 0x48c06e80e10236))) (q (q (w 0x440058015089e 0x692004c06b0012 0x2442bb400b850a 0xb0c20d40118576) (w 0x7bc0f5841b0b52 0x1a00ac4570012 0xbd4117400787d2 0xde0b182288033)) (q (w 0xee1b582050019 0x85404d80990041 0xf615e82008043 0xe62024c24505d9) (w 0xc401e830f0626 0xf61188031040a 0x121c0188469020d 0x52c1a34031807a)))) (q (q (q (w 0xedc105832f06ae 0x123201ec38b071e 0x82c1b340318062 0x13e02185f4809b) (w 0x1622018c031092d 0xef41f0824f029e 0x1cc03c823280a3 0x166173830280ab)) (q (w 0x80a003c2ff000d 0x34c005405b858a 0x861db80208017 0x17623d83550a6d) (w 0x52030c161032d 0xc2354063801a 0xb0427b406b88f6 0x10e021811280e7))) (q (q (w 0x10c0b6841502dd 0x58c06184e70332 0xe40c284c10a6e 0x1ec03980cf014e) (w 0xe60c3847b00ba 0x1cc01c81770871 0x22c002403980f6 0x8ac103835d01de)) (q (w 0xea40c983c3044a 0x7dc2a482e505be 0x1ec0c3845d011a 0x27c0ac80cf00e6) (w 0x84201cc5130072 0x10c14585910156 0xe418d807b014e 0x64c12e81c28087))))) (q (q (q (q (w 0xbbc112824507e2 0xa9c152853b03fe 0xc34282828904d6 0x27c0ac809103ee) (w 0x1174046804300fe 0xe40c2831b00f6 0x6202ec09d0087 0xc8c19082c905ba)) (q (w 0x9c400784208033 0x15c0db801904ea 0x77c0ce819b0192 0x30401c84e10a5e) (w 0x13040c3847b02c2 0x10c0658439019a 0x127423d401987f6 0xedc2558527030e))) (q (q (w 0x14ec1668223012e 0x1bc14380690422 0x130402e80190a0a 0xc6c03d8043019a) (w 0x13dc16180198072 0x10e10785e48073 0x177a02bc1b7022d 0x13b202ec2e105d2)) (q (w 0xc27a406f8006 0x1e60c2803080e7 0xc203fc0730a6d 0x9427d408182fa) (w 0x1be03784fc804b 0x16ba041c0910b91 0xcc014402f805e 0x60a014c28104f6)))) (q (q (q (w 0x4cc025400d801a 0x18a019c06500be 0x3200bc0170026 0xbac00b400d8026) (w 0xa0400b401385c6 0xde07b8036802f 0x20a025c1b300ad 0x2641564057840a)) (q (w 0x11b415a805680bf 0x11ec01a834f00d6 0x1060658040806b 0xc202bc05b00b1) (w 0x5bc018405b80f6 0x19603b803080c7 0xc2035c1870061 0x16a4018407781de))) (q (q (w 0x7e00f803080f7 0xc2038c0710061 0x14018408383f2 0xe601c8030800b) (w 0x5a00cc0190061 0x1e425f401784f6 0xb84174803a8063 0x21e03c84b2810b)) (q (w 0xca044c3c906ed 0xaa019c23104fe 0xae0768337027e 0x1dc002808900c5) (w 0x1540f680230056 0xea41d682310412 0x2402782c3044a 0x62002c1f500da)))))) (q (q (q (q (q (w 0xa24006801f05d6 0x1603682c3000a 0x89c12382590019 0xb0c0fa835b0abe) (w 0x2402782890752 0x12200cc00500da 0xfc25040238006 0x140c283808106f6)) (q (w 0xae011808709fe 0x9423680c9085d 0x1260eb83f10006 0x6c40248023010d) (w 0xd5c01583dd07ce 0x9f412c825b044e 0x7c122800d04ba 0x13c00280290032))) (q (q (w 0xe7c1d28289050e 0xb0c03681f50012 0x14161807a800b 0xd4235400583ea) (w 0x661058010801b 0xfb419682b7002d 0xfb402b80d7058a 0x1284001849e803f)) (q (w 0x8600480208047 0x52006c06b0019 0xf412e802f0bce 0xedc15c8357065e) (w 0x144a014c0670416 0xcf2012c29f004a 0x7c258402b81ee 0xd602c8050805f)))) (q (q (q (w 0x1e00380170af5 0xd2007c0c7001d 0xc141d883e90322 0x9bc17a8320802f) (w 0x31c0078339005a 0x1a016c49f001f 0x1e1f4831b0ab6 0x102007c4f1001d)) (q (w 0x20424f40358122 0x6c40268444807b 0xf5418a83b303ba 0xcc421680cb0122) (w 0x13d40b18355077a 0x13ac27b80c7001a 0x12603c84b08083 0xac27740418082))) (q (q (w 0x13dc00e801706f2 0xf427a83550012 0xb200bc041001a 0x13a426284f10102) (w 0x5c03c84b109d6 0x1e27b800709ea 0xff200bc0790935 0x1a4003401d8096)) (q (w 0xb6004803a8057 0x13da004c0090109 0xac27f402f805e 0xac259403b8a52) (w 0x8c255403d8986 0x148401584fc8047 0x10600384f88057 0xc4c0ba805f0029))))) (q (q (q (q (w 0xb8c00981f7005a 0xa1c15a840d0532 0x562ea822c8027 0xb5a009c2b10025) (w 0x58c225402d82c6 0x6e424e85250097 0x1400382bd0052 0x6ec00e81dc809b)) (q (w 0xdc087801b018e 0x13429c803b02c6 0x1c15e802900ea 0x141a00dc00d000a) (w 0x3400d8503005a 0x1424f8005000e 0x7603c803c8037 0xdec2d180150881))) (q (q (w 0x1c15e80290972 0x1e425f8355000a 0x21c00e80170a96 0x12c03940158036) (w 0x13e400281b909ee 0x1c00a800d093e 0x140244007800a 0x142754007800e)) (q (w 0x169c01f4015800e 0x5dc0218070802f 0x184216401b850a 0x156c04185470036) (w 0x6e400b832f06ae 0x3400a8007005e 0x19401a4007800a 0x140038040802b)))) (q (q (q (w 0x5600a8020800f 0x2040028007093d 0xe402d8012800b 0x4e28184f5000f) (w 0x3200bc0050a11 0x4c003849f005a 0x1c00284fc800f 0x1425b4007802e)) (q (w 0x1e03c8081000e 0xc01c401380fe 0x12c200bc0070007 0x5c40008017001e) (w 0x147a000c0070026 0x8a007c00500de 0x1c14f80010102 0x6003802500f2))) (q (q (w 0x18421b83070029 0x415d849d0a4a 0x1f4281800d0372 0x11c003c07f0062) (w 0x2c10684328027 0x400880190012 0xbbc2b34007800e 0xca004c001064e)) (q (w 0x81c0298225004e 0x114142800900ba 0x1c27f8061085e 0xe4067800d0026) (w 0x129400082c50372 0x12da003c081000a 0x1c002851f003e 0xa7c00740018002)))))))) (w 0x1401580018002 0x80410006 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2735435 : (runProg 5 (evenMask 217) (s2735435,get4 s2735435 0) p2735435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h60 h64 h76 h79 h92 h100 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2735435 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1785,Z3491,(R u1 Z7 1)⟩,⟨Z528,(R u100 Z2048 100),(R Z4035 u26 26),Z528⟩,⟨Z981,(R u79 Z2412 79),Z4128,Z981⟩,⟨(R u92 (R u76 Z1428 76) 92),Z2832,(R u92 (R u76 Z1428 76) 92),(R u92 (R u76 Z1428 76) 92)⟩⟩,⟨⟨(R u65 Z65 65),(R u100 Z1856 100),Z3899,(R u65 Z65 65)⟩,⟨(R u92 (R u76 Z605 76) 92),Z2188,Z4055,(R u92 (R u76 Z605 76) 92)⟩,⟨(R u85 Z1068 85),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4147 u50 50),(R u85 Z1068 85)⟩,⟨Z1530,(R u121 Z2938 121),Z1530,Z1530⟩⟩,⟨⟨(R u76 Z178 76),(R u37 Z1913 37),(R Z3983 u26 26),(R u76 Z178 76)⟩,⟨Z777,(R u76 Z2262 76),(R Z4077 u62 62),Z777⟩,⟨(R u21 Z1131 21),(R (R Z2619 u59 59) u179 179),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u79 Z1587 79),(R u121 Z3138 121),(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨Z402,(R u101 Z1995 101),(R Z4017 u26 26),Z402⟩,⟨(R u85 (R u65 Z873 65) 85),Z2358,(R Z4099 u62 62),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1199,(R u37 (R u21 Z2710 21) 37),Z1199,Z1199⟩,⟨(R u92 Z1650 92),Z3260,(R u92 Z1650 92),(R u92 Z1650 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u100 Z1798 100),Z3645,(R u65 Z21 65)⟩,⟨(R u76 Z541 76),(R u121 Z2096 121),(R Z4040 u26 26),(R u76 Z541 76)⟩,⟨Z988,Z2416,(R Z4133 u50 50),Z988⟩,⟨(R u92 (R u76 Z1437 76) 92),Z2852,(R u92 (R u76 Z1437 76) 92),(R u92 (R u76 Z1437 76) 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u100 Z1869 100),Z3904,(R u65 Z70 65)⟩,⟨Z618,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z4061 u120 120),Z618⟩,⟨Z1076,Z2484,Z4153,Z1076⟩,⟨Z1541,(R u121 Z2942 121),Z1541,Z1541⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1936 101),Z3989,(R Z270 u5 5)⟩,⟨Z797,(R u37 Z2278 37),Z4083,Z797⟩,⟨(R u85 Z1159 85),Z2645,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1592,Z3204,Z1592,Z1592⟩⟩,⟨⟨(R u65 Z449 65),(R u101 Z1999 101),Z4021,(R u65 Z449 65)⟩,⟨Z925,Z2369,(R Z4114 u42 42),Z925⟩,⟨Z1222,(R u101 (R u85 Z2745 85) 101),Z1222,Z1222⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3293,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1808,Z3668,(R u65 Z26 65)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u121 Z2109 121),(R Z4044 u26 26),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u79 Z2424 79),(R Z4137 u120 120),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u85 Z1481 85),Z2869,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1889 101),Z3909,(R u65 Z118 65)⟩,⟨(R (R u14 Z693 14) u142 142),Z2220,(R Z4068 u42 42),(R (R u14 Z693 14) u142 142)⟩,⟨(R u85 Z1104 85),Z2586,(R Z4159 u62 62),(R u85 Z1104 85)⟩,⟨Z1553,(R u121 Z3036 121),Z1553,Z1553⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z1941 101),Z3998,(R u79 Z334 79)⟩,⟨(R u79 Z811 79),(R u101 Z2317 101),(R Z4087 u50 50),(R u79 Z811 79)⟩,⟨(R u85 Z1171 85),Z2654,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u79 Z1598 79),(R Z3209 u122 122),(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨(R u76 Z488 76),Z2020,(R Z4026 u50 50),(R u76 Z488 76)⟩,⟨Z930,Z2383,(R Z4118 u42 42),Z930⟩,⟨Z1341,Z2796,Z1341,Z1341⟩,⟨(R u100 Z1749 100),(R (R Z3316 u120 120) u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u100 Z1845 100),Z3820,(R (R u65 Z34 65) u69 69)⟩,⟨(R u79 Z551 79),(R Z2167 u122 122),(R Z4049 u26 26),(R u79 Z551 79)⟩,⟨(R u85 Z1060 85),Z2429,(R Z4142 u50 50),(R u85 Z1060 85)⟩,⟨Z1500,(R (R Z2885 u64 64) u184 184),Z1500,Z1500⟩⟩,⟨⟨Z141,(R u101 Z1901 101),(R Z3916 u62 62),Z141⟩,⟨(R u79 Z773 79),(R u100 Z2254 100),Z4072,(R u79 Z773 79)⟩,⟨(R u85 Z1109 85),(R Z2593 u122 122),(R Z4164 u120 120),(R u85 Z1109 85)⟩,⟨Z1560,(R u121 Z3040 121),Z1560,Z1560⟩⟩,⟨⟨(R u79 Z344 79),(R u101 Z1985 101),(R Z4009 u120 120),(R u79 Z344 79)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2329,Z4092,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1189,(R u100 Z2683 100),Z1189,Z1189⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u76 Z500 76),(R Z2034 u36 36),(R Z4030 u120 120),(R u76 Z500 76)⟩,⟨Z954,Z2390,(R Z4123 u42 42),Z954⟩,⟨(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2806,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1754 100),Z3384,(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1788 u36 36),Z3517,(R u1 Z11 1)⟩,⟨Z532,(R u100 Z2050 100),(R Z4036 u26 26),Z532⟩,⟨Z982,Z2413,(R Z4129 u120 120),Z982⟩,⟨(R u92 Z1431 92),Z2849,(R u92 Z1431 92),(R u92 Z1431 92)⟩⟩,⟨⟨(R u65 Z66 65),(R u100 Z1865 100),Z3900,(R u65 Z66 65)⟩,⟨(R u92 (R u76 Z607 76) 92),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z4056,(R u92 (R u76 Z607 76) 92)⟩,⟨(R u85 Z1069 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4149,(R u85 Z1069 85)⟩,⟨Z1533,(R u121 Z2939 121),Z1533,Z1533⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u101 Z1932 101),(R Z3984 u26 26),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u14 Z791 14),(R u100 (R u76 Z2264 76) 100),Z4078,(R u14 Z791 14)⟩,⟨(R u21 Z1144 21),Z2641,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1588,(R u121 Z3144 121),Z1588,Z1588⟩⟩,⟨⟨Z403,(R u101 Z1996 101),Z4018,Z403⟩,⟨(R u85 (R u65 Z875 65) 85),Z2361,(R Z4100 u62 62),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1200,(R u37 (R u21 Z2716 21) 37),Z1200,Z1200⟩,⟨(R u92 Z1651 92),Z3261,(R u92 Z1651 92),(R u92 Z1651 92)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u100 Z1799 100),Z3649,(R u65 Z22 65)⟩,⟨(R u76 Z542 76),(R u121 Z2100 121),(R Z4041 u26 26),(R u76 Z542 76)⟩,⟨Z989,(R u79 Z2417 79),Z4134,Z989⟩,⟨(R (R u92 Z1442 92) u124 124),(R Z2853 u120 120),(R (R u92 Z1442 92) u124 124),(R (R u92 Z1442 92) u124 124)⟩⟩,⟨⟨Z87,(R u100 Z1870 100),Z3905,Z87⟩,⟨(R u79 Z657 79),Z2217,(R Z4063 u62 62),(R u79 Z657 79)⟩,⟨(R u21 Z1078 21),Z2486,(R Z4154 u120 120),(R u21 Z1078 21)⟩,⟨Z1544,(R u121 Z2943 121),Z1544,Z1544⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u101 Z1937 101),Z3991,(R (R Z298 u69 69) u78 78)⟩,⟨(R u79 (R u76 Z808 76) 79),(R (R (R Z2299 u41 41) u61 61) u173 173),Z4084,(R u79 (R u76 Z808 76) 79)⟩,⟨(R u85 Z1168 85),Z2646,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u79 Z1595 79),(R Z3205 u122 122),(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u65 Z450 65),(R u101 Z2000 101),(R Z4023 u42 42),(R u65 Z450 65)⟩,⟨Z927,Z2372,(R Z4115 u42 42),Z927⟩,⟨(R Z1230 u120 120),(R u101 (R u85 Z2746 85) 101),(R Z1230 u120 120),(R Z1230 u120 120)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3294,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1810,Z3694,(R u65 Z27 65)⟩,⟨(R u76 Z546 76),Z2161,(R Z4045 u26 26),(R u76 Z546 76)⟩,⟨Z1038,(R u79 Z2426 79),(R Z4139 u62 62),Z1038⟩,⟨(R u85 Z1487 85),(R (R Z2880 u64 64) u184 184),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u101 Z1894 101),Z3911,(R u65 Z127 65)⟩,⟨(R u79 Z751 79),Z2221,Z4069,(R u79 Z751 79)⟩,⟨(R u85 Z1105 85),(R Z2588 u122 122),Z4160,(R u85 Z1105 85)⟩,⟨Z1554,(R u121 Z3037 121),Z1554,Z1554⟩⟩,⟨⟨(R u79 Z335 79),Z1958,Z4000,(R u79 Z335 79)⟩,⟨(R u79 Z812 79),(R u101 Z2320 101),(R Z4088 u50 50),(R u79 Z812 79)⟩,⟨Z1180,(R u60 Z2656 60),Z1180,Z1180⟩,⟨(R u79 Z1599 79),(R Z3210 u122 122),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨(R u76 Z489 76),Z2025,Z4027,(R u76 Z489 76)⟩,⟨Z934,Z2385,(R Z4119 u42 42),Z934⟩,⟨Z1358,Z2797,Z1358,Z1358⟩,⟨(R u100 Z1750 100),Z3321,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u100 Z1847 100),Z3854,(R u1 Z38 1)⟩,⟨(R u79 Z556 79),(R Z2168 u122 122),Z4050,(R u79 Z556 79)⟩,⟨(R u85 Z1061 85),Z2435,(R Z4143 u50 50),(R u85 Z1061 85)⟩,⟨(R u14 Z1503 14),(R u121 Z2935 121),(R u14 Z1503 14),(R u14 Z1503 14)⟩⟩,⟨⟨(R u100 Z174 100),(R u101 (R Z1904 u69 69) 101),Z3917,(R u100 Z174 100)⟩,⟨(R u79 Z774 79),(R u76 Z2256 76),Z4073,(R u79 Z774 79)⟩,⟨(R u85 Z1110 85),Z2594,(R Z4167 u62 62),(R u85 Z1110 85)⟩,⟨Z1562,(R u121 Z3041 121),Z1562,Z1562⟩⟩,⟨⟨(R u79 Z346 79),(R u101 Z1986 101),(R Z4010 u120 120),(R u79 Z346 79)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u14 Z2333 14),Z4094,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1191,(R u100 Z2689 100),Z1191,Z1191⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u76 Z501 76),(R u100 Z2042 100),(R Z4032 u62 62),(R u76 Z501 76)⟩,⟨Z968,Z2394,Z4124,Z968⟩,⟨Z1393,Z2811,Z1393,Z1393⟩,⟨Z1755,Z3418,Z1755,Z1755⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u100 Z1796 100),Z3521,(R u1 Z16 1)⟩,⟨(R (R Z534 u12 12) u15 15),(R u100 Z2055 100),(R Z4037 u26 26),(R (R Z534 u12 12) u15 15)⟩,⟨Z983,Z2414,(R Z4131 u62 62),Z983⟩,⟨(R u92 (R u76 Z1432 76) 92),Z2850,(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩⟩,⟨⟨(R u65 Z67 65),(R u100 Z1866 100),(R Z3901 u26 26),(R u65 Z67 65)⟩,⟨(R u92 (R u76 Z611 76) 92),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R Z4057 u50 50),(R u92 (R u76 Z611 76) 92)⟩,⟨(R u85 Z1073 85),Z2482,(R Z4150 u120 120),(R u85 Z1073 85)⟩,⟨Z1537,(R u121 Z2940 121),Z1537,Z1537⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u101 Z1933 101),Z3987,(R u100 (R u76 Z185 76) 100)⟩,⟨(R u14 Z792 14),(R u100 (R u76 Z2267 76) 100),(R Z4081 u42 42),(R u14 Z792 14)⟩,⟨(R Z1154 u151 151),Z2643,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R u79 Z1589 79),Z3198,(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨Z404,(R u101 Z1997 101),Z4019,Z404⟩,⟨Z883,Z2366,Z4101,Z883⟩,⟨Z1202,(R u101 (R u85 Z2736 85) 101),Z1202,Z1202⟩,⟨Z1656,Z3262,Z1656,Z1656⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u100 Z1800 100),Z3663,(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u121 Z2102 121),(R (R Z4042 u26 26) u50 50),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u79 Z2418 79),Z4135,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u21 Z1449 21),(R Z2855 u120 120),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1874 37),(R Z3907 u42 42),(R u1 Z103 1)⟩,⟨(R u79 Z660 79),Z2218,Z4065,(R u79 Z660 79)⟩,⟨(R u21 Z1080 21),Z2487,(R Z4155 u120 120),(R u21 Z1080 21)⟩,⟨(R Z1547 u78 78),(R u121 Z2944 121),(R Z1547 u78 78),(R Z1547 u78 78)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u101 Z1939 101),Z3992,(R (R Z322 u5 5) u15 15)⟩,⟨(R u79 (R u76 Z809 76) 79),(R u101 Z2304 101),Z4085,(R u79 (R u76 Z809 76) 79)⟩,⟨(R u85 Z1169 85),Z2647,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u79 Z1596 79),(R Z3206 u122 122),(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨Z455,Z2011,Z4024,Z455⟩,⟨Z928,(R Z2379 u78 78),(R (R Z4116 u42 42) u50 50),Z928⟩,⟨(R u121 Z1271 121),Z2753,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3306,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1811,Z3756,(R u65 Z31 65)⟩,⟨(R u76 Z547 76),(R Z2164 u122 122),(R (R Z4046 u26 26) u120 120),(R u76 Z547 76)⟩,⟨(R u21 Z1044 21),(R u79 Z2427 79),Z4140,(R u21 Z1044 21)⟩,⟨(R u85 Z1490 85),(R (R Z2881 u64 64) u184 184),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1895 101),Z3913,(R u65 Z129 65)⟩,⟨(R u79 Z771 79),(R u100 Z2251 100),Z4070,(R u79 Z771 79)⟩,⟨(R u85 Z1106 85),(R Z2591 u122 122),Z4161,(R u85 Z1106 85)⟩,⟨Z1557,(R u121 Z3038 121),Z1557,Z1557⟩⟩,⟨⟨Z336,(R u37 Z1959 37),(R Z4002 u50 50),Z336⟩,⟨(R u79 Z813 79),(R u101 Z2322 101),Z4089,(R u79 Z813 79)⟩,⟨Z1182,(R u60 Z2665 60),Z1182,Z1182⟩,⟨Z1601,Z3211,Z1601,Z1601⟩⟩,⟨⟨Z495,Z2026,Z4028,Z495⟩,⟨Z936,Z2387,(R (R Z4120 u42 42) u120 120),Z936⟩,⟨(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R Z2802 u120 120),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1752 100),Z3322,(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u100 Z1848 100),Z3866,(R u65 Z62 65)⟩,⟨(R u92 (R u76 Z597 76) 92),(R Z2169 u122 122),Z4051,(R u92 (R u76 Z597 76) 92)⟩,⟨(R u85 Z1064 85),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4144 u50 50) u120 120),(R u85 Z1064 85)⟩,⟨(R u14 Z1514 14),(R u121 Z2936 121),(R u14 Z1514 14),(R u14 Z1514 14)⟩⟩,⟨⟨(R u76 Z175 76),Z1905,Z3981,(R u76 Z175 76)⟩,⟨(R u79 Z775 79),(R u100 (R u76 Z2258 76) 100),Z4074,(R u79 Z775 79)⟩,⟨(R u85 Z1111 85),(R (R (R Z2616 u49 49) u59 59) u179 179),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1583,(R u121 Z3132 121),Z1583,Z1583⟩⟩,⟨⟨Z400,(R u101 Z1987 101),(R Z4014 u62 62),Z400⟩,⟨(R u85 (R u65 Z862 65) 85),(R u14 Z2344 14),(R Z4095 u120 120),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1193,(R (R Z2695 u120 120) u124 124),Z1193,Z1193⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3258,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z505,(R u100 Z2044 100),Z4033,Z505⟩,⟨Z972,Z2409,(R Z4125 u50 50),Z972⟩,⟨(R u92 (R u76 Z1423 76) 92),Z2812,(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨Z1758,Z3425,Z1758,Z1758⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u100 Z1797 100),Z3524,(R (R u1 Z18 1) u5 5)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u121 Z2093 121),(R (R Z4039 u26 26) u42 42),(R u79 (R u76 Z539 76) 79)⟩,⟨Z984,(R u79 Z2415 79),Z4132,Z984⟩,⟨(R u92 (R u76 Z1434 76) 92),Z2851,(R u92 (R u76 Z1434 76) 92),(R u92 (R u76 Z1434 76) 92)⟩⟩,⟨⟨(R u65 Z68 65),(R u100 Z1868 100),Z3903,(R u65 Z68 65)⟩,⟨(R u76 Z613 76),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z4060,(R u76 Z613 76)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2483,(R Z4152 u62 62),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1539,(R u121 Z2941 121),Z1539,Z1539⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u101 Z1934 101),Z3988,(R u100 (R u76 Z187 76) 100)⟩,⟨(R u14 Z793 14),Z2276,(R Z4082 u42 42),(R u14 Z793 14)⟩,⟨(R u85 Z1157 85),Z2644,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u79 Z1591 79),Z3200,(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1998 101),Z4020,(R u65 Z437 65)⟩,⟨(R (R Z908 u26 26) u50 50),Z2367,Z4102,(R (R Z908 u26 26) u50 50)⟩,⟨Z1216,(R u101 (R u85 Z2742 85) 101),Z1216,Z1216⟩,⟨Z1659,Z3263,Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u100 Z1801 100),Z3665,(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u121 Z2106 121),(R Z4043 u26 26),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u79 Z2421 79),Z4136,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u85 Z1475 85),(R Z2856 u120 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 (R Z1888 u5 5) 37),Z3908,(R u65 Z117 65)⟩,⟨(R (R Z669 u69 69) u78 78),Z2219,Z4066,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1081 21),(R u121 Z2516 121),(R Z4158 u62 62),(R u21 Z1081 21)⟩,⟨(R Z1550 u78 78),(R (R u121 Z2945 121) u122 122),(R Z1550 u78 78),(R Z1550 u78 78)⟩⟩,⟨⟨(R u79 Z331 79),(R u101 Z1940 101),(R Z3996 u42 42),(R u79 Z331 79)⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z2311 101),Z4086,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u85 Z1170 85),(R u60 Z2652 60),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1597,(R Z3207 u122 122),Z1597,Z1597⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z2019,Z4025,(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z929,Z2382,(R Z4117 u42 42),Z929⟩,⟨(R Z1339 u122 122),(R (R Z2778 u50 50) u62 62),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z3315 u120 120) u124 124),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1817,Z3816,(R u65 Z32 65)⟩,⟨(R u76 Z548 76),(R Z2166 u122 122),(R (R Z4048 u26 26) u62 62),(R u76 Z548 76)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u79 Z2428 79),(R Z4141 u50 50),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1493 85),(R (R Z2884 u64 64) u184 184),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z139,(R u101 Z1898 101),(R Z3914 u120 120),Z139⟩,⟨(R u79 Z772 79),(R u76 Z2253 76),(R Z4071 u50 50),(R u79 Z772 79)⟩,⟨(R u85 Z1107 85),(R Z2592 u122 122),(R (R Z4163 u62 62) u120 120),(R u85 Z1107 85)⟩,⟨Z1558,(R u121 Z3039 121),Z1558,Z1558⟩⟩,⟨⟨(R u79 Z343 79),(R u37 Z1961 37),Z4008,(R u79 Z343 79)⟩,⟨(R u76 Z822 76),Z2325,Z4091,(R u76 Z822 76)⟩,⟨Z1187,(R u100 Z2676 100),Z1187,Z1187⟩,⟨Z1606,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z1606,Z1606⟩⟩,⟨⟨(R u76 Z499 76),Z2031,Z4029,(R u76 Z499 76)⟩,⟨Z945,Z2388,(R (R Z4122 u42 42) u62 62),Z945⟩,⟨(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R Z2803 u120 120),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1753 100),Z3378,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u100 Z1850 100),Z3868,(R u65 Z64 65)⟩,⟨(R u92 (R u76 Z599 76) 92),Z2170,(R Z4054 u42 42),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u85 Z1066 85),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4146 u50 50) u62 62),(R u85 Z1066 85)⟩,⟨Z1527,(R u121 Z2937 121),Z1527,Z1527⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u37 Z1907 37),Z3982,(R u100 (R u76 Z176 76) 100)⟩,⟨(R u79 Z776 79),(R u100 Z2260 100),(R Z4075 u120 120),(R u79 Z776 79)⟩,⟨(R u85 Z1112 85),(R (R (R Z2618 u49 49) u59 59) u179 179),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1586,(R u121 Z3137 121),Z1586,Z1586⟩⟩,⟨⟨Z401,(R u101 Z1988 101),Z4016,Z401⟩,⟨(R u85 (R u65 Z868 65) 85),Z2356,(R Z4096 u120 120),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1197,Z2700,Z1197,Z1197⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3259,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z512,Z2046,(R Z4034 u26 26),Z512⟩,⟨Z980,Z2411,Z4126,Z980⟩,⟨(R u92 (R u76 Z1426 76) 92),Z2813,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨Z1765,Z3488,Z1765,Z1765⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2735435 ok2735435)
