import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2733471 : Store4 := (node (node (node (node (node (lf 286725) (lf 1433647) (lf 999917328870719638) (lf 125353990062096)) (node (lf 112710479126669) (lf 12282306713) (lf 131407143297191) (lf 1925155)) (node (lf 100615985488019) (lf 4362592305) (lf 2056419) (lf 17046683715)) (node (lf 4362280977) (lf 1925327) (lf 3522857) (lf 4362280977))) (node (node (lf 13221568645) (lf 1450033) (lf 53332690001951) (lf 117657945423896)) (node (lf 792713258540826760) (lf 12550824091) (lf 13282196222757368004648) (lf 100067638165556)) (node (lf 1269787) (lf 13490495621) (lf 16980598971) (lf 125359358771296)) (node (lf 1368103) (lf 14966972615) (lf 3227975) (lf 1368103))) (node (node (lf 11208417415) (lf 12953460905) (lf 140202699612319) (lf 117658213859356)) (node (lf 99516071190675) (lf 103915996946589) (lf 16980484325) (lf 109963377180726)) (node (lf 103914386137229) (lf 118210990497927) (lf 1720444884026638398) (lf 16912449643)) (node (lf 1384489) (lf 114912724066449) (lf 3342697) (lf 1384489))) (node (node (lf 92919001325703) (lf 103915996881045) (lf 1053968771944571074) (lf 123155906297886)) (node (lf 30238247673875) (lf 140200686117051) (lf 17114718415) (lf 138551351017536)) (node (lf 8191210140077751713934) (lf 119310502125765) (lf 3482023) (lf 8191210140077751713934)) (node (lf 1532077) (lf 14497235140) (lf 3441023) (lf 1532077)))) (node (node (node (lf 1204357) (lf 7449468967) (lf 123709622509769) (lf 138548129792016)) (node (lf 918828891648401540) (lf 12953395353) (lf 1071984270166769830) (lf 98967321215016)) (node (lf 118208171532423) (lf 1597507) (lf 1859763) (lf 125357748158536)) (node (lf 303139) (lf 14027432133) (lf 3178801) (lf 303139))) (node (node (lf 11074183301) (lf 106114751783081) (lf 69825364418591) (lf 15771828248)) (node (lf 936845489248239752) (lf 106115557187765) (lf 15638257865) (lf 109963242962996)) (node (lf 120407060603027) (lf 15369543813) (lf 9372081034554964132026) (lf 138553498501216)) (node (lf 56627600613383) (lf 16040714383) (lf 3457353) (lf 56627600613383))) (node (node (lf 1122313) (lf 12282405043) (lf 140202699514015) (lf 10469965852)) (node (lf 12147925139) (lf 7084401006900703232156) (lf 16980484269) (lf 126456051843126)) (node (lf 103364630364300) (lf 127007486173319) (lf 140204511576254) (lf 139654889193596)) (node (lf 10920940888539839889416) (lf 15101206729) (lf 3342703) (lf 10920940888539839889416))) (node (node (lf 92918464454789) (lf 170428463505430) (lf 1062977070778040516) (lf 138549069316126)) (node (lf 47832447000599) (lf 140200686117039) (lf 140203773452463) (lf 14362001475)) (node (lf 2080579601) (lf 8560262142083443769540) (lf 3178761) (lf 2080579601)) (node (lf 3288703013) (lf 14497120404) (lf 85771570872336) (lf 3288703013)))) (node (node (node (lf 1597587) (lf 16040468655) (lf 123709622395033) (lf 10200834072)) (node (lf 113810124972175) (lf 105565331456152) (lf 57731273498697) (lf 109962437656616)) (node (lf 7895918115861830975622) (lf 1630403) (lf 991333) (lf 139651399532616)) (node (lf 125905692598437) (lf 1062963875027648652) (lf 3359031) (lf 125905692598437))) (node (node (lf 1105927) (lf 12953460911) (lf 123710025162959) (lf 86871887822876)) (node (lf 10403111059) (lf 139100906021045) (lf 128108474212521) (lf 126455917625396)) (node (lf 120409073901723) (lf 56630687899719) (lf 139105000063164) (lf 15301804132)) (node (lf 127005875314855) (lf 123709085573321) (lf 3424599) (lf 127005875314855))) (node (node (lf 40133852274697) (lf 12282388627) (lf 6510338129) (lf 92369580261406)) (node (lf 10268876933) (lf 69823350956091) (lf 139104127393965) (lf 13087801408)) (node (lf 122606218076311) (lf 8486466157489704943750) (lf 3187075) (lf 122606218076311)) (node (lf 11879653543) (lf 1761491) (lf 3449251) (lf 11879653543))) (node (node (lf 92919001391241) (lf 12819292311) (lf 1062977070777794724) (lf 12214255651)) (node (lf 87421443301523) (lf 140200551866527) (lf 16040927409) (lf 15301640259)) (node (lf 6509813777) (lf 8560262142083443769480) (lf 3277077) (lf 6509813777)) (node (lf 15906250925) (lf 188022327394326) (lf 98965710602256) (lf 15906250925)))) (node (node (node (lf 4630585349) (lf 12819226767) (lf 16846119067) (lf 105563317338136)) (node (lf 783713206245908614) (lf 12685107355) (lf 57731273269289) (lf 126455112319016)) (node (lf 14563877015) (lf 55530236715013) (lf 827445) (lf 15772336214)) (node (lf 125906229502117) (lf 14027448519) (lf 3522871) (lf 125906229502117))) (node (node (lf 13355786375) (lf 106114751766673) (lf 123710025097375) (lf 100066027552796)) (node (lf 1220629) (lf 139101174472885) (lf 1941739) (lf 139650057355316)) (node (lf 981886983952621714) (lf 118211393167559) (lf 2089087) (lf 15436021862)) (node (lf 127005338427527) (lf 123709085573265) (lf 3318163) (lf 127005338427527))) (node (node (lf 79791760533807327459983364) (lf 103915996995749) (lf 15101313232) (lf 10603749406)) (node (lf 12147990677) (lf 69823216705591) (lf 13503584176538449985582) (lf 125357211287616)) (node (lf 999886538786652302) (lf 12101532526851584983048) (lf 3293443) (lf 999886538786652302)) (node (lf 8560081976655523119240) (lf 14430134419) (lf 3187075) (lf 8560081976655523119240))) (node (node (lf 7379454317793297612932) (lf 12282405033) (lf 1612349146718330918) (lf 14362001443)) (node (lf 100615985504407) (lf 140200551768223) (lf 1071986469257216176) (lf 983107)) (node (lf 6509797401) (lf 1679555) (lf 3326247) (lf 6509797401)) (node (lf 12684992653) (lf 999917878962176198) (lf 13087408144) (lf 12684992653))))) (node (node (node (node (lf 286727) (lf 3288719399) (lf 15101272279) (lf 126453501706256)) (node (lf 112711552868493) (lf 12953493673) (lf 1071984270166999238) (lf 983075)) (node (lf 118208171532435) (lf 1441187619047702576) (lf 2056403) (lf 17047249022)) (node (lf 6509764625) (lf 1794243) (lf 3162411) (lf 6509764625))) (node (node (lf 10000375941) (lf 35737416605737) (lf 69825498701855) (lf 123155503644696)) (node (lf 936828446616682632) (lf 16845856923) (lf 15638257893) (lf 105565196386356)) (node (lf 87421711769747) (lf 125907571875973) (lf 17114816731) (lf 126458870415456)) (node (lf 56628003282983) (lf 16040714439) (lf 3293511) (lf 56628003282983))) (node (node (lf 13355901063) (lf 11879653521) (lf 140202699579599) (lf 123155772080156)) (node (lf 10268876947) (lf 139100905971885) (lf 15906676941) (lf 117659958689846)) (node (lf 846763051944411276) (lf 127007083520135) (lf 140203773386943) (lf 16913358972)) (node (lf 57727649128457) (lf 15101206733) (lf 3162479) (lf 57727649128457))) (node (node (lf 110511187370119) (lf 846776247694688404) (lf 1876069) (lf 125354929586206)) (node (lf 47830433718291) (lf 106115691372719) (lf 17114718383) (lf 139650862661696)) (node (lf 2080612377) (lf 128106595147973) (lf 3514795) (lf 2080612377)) (node (lf 1925293) (lf 14497235092) (lf 3473791) (lf 1925293)))) (node (node (node (lf 1597573) (lf 11879702695) (lf 15101272265) (lf 139647641436176)) (node (lf 918828892453707908) (lf 105565331554472) (lf 1071983720075411622) (lf 100066832859176)) (node (lf 118209782210711) (lf 565315) (lf 1728691) (lf 126457259802696)) (node (lf 319523) (lf 15906513101) (lf 3375413) (lf 319523))) (node (node (lf 13221666949) (lf 97318524493969) (lf 123710025195735) (lf 10201530392)) (node (lf 1234000593027235859) (lf 106115557187741) (lf 15638257833) (lf 117659824472116)) (node (lf 120409073885339) (lf 8412634141899923931268) (lf 2072701) (lf 139653010145376)) (node (lf 88859811084653856798556166) (lf 8781650092566125265038) (lf 3490121) (lf 88859811084653856798556166))) (node (node (lf 40133852209159) (lf 12550840499) (lf 9371954918371161194702) (lf 138548935098396)) (node (lf 99516339658901) (lf 9298023808194401697964) (lf 15906480301) (lf 12214796342)) (node (lf 103364630315148) (lf 127008023044231) (lf 140203706269886) (lf 103364630315148)) (node (lf 10920940892388331929608) (lf 123709085524113) (lf 3482023) (lf 10920940892388331929608))) (node (node (lf 110510650499205) (lf 170427993604118) (lf 1062977070778040484) (lf 139648580960286)) (node (lf 47832446984211) (lf 140200686117023) (lf 131407143362735) (lf 14362894422)) (node (lf 4362330137) (lf 7969930299079227113608) (lf 3211529) (lf 4362330137)) (node (lf 11879686309) (lf 1761367) (lf 86871082516496) (lf 11879686309)))) (node (node (node (lf 106662426886276) (lf 12819226791) (lf 1008925627905540248) (lf 92369177608216)) (node (lf 96217938911367) (lf 105565197238424) (lf 57731273498665) (lf 117659019165736)) (node (lf 1253401) (lf 1728707) (lf 991285) (lf 123159664394326)) (node (lf 125906229469349) (lf 5436465223) (lf 3424567) (lf 125906229469349))) (node (node (lf 9597689991) (lf 11879702673) (lf 140202833862871) (lf 10469269532)) (node (lf 14161207443) (lf 139100906021021) (lf 15638012073) (lf 12080472116)) (node (lf 120409073868947) (lf 56630687883271) (lf 16980590780) (lf 138553766936676)) (node (lf 127004935774343) (lf 14027448521) (lf 3473751) (lf 127004935774343))) (node (node (lf 40134926016521) (lf 12550824083) (lf 123709958062288) (lf 98966650126366)) (node (lf 12147957909) (lf 35738356211743) (lf 9298226494919463764140) (lf 109964048269376)) (node (lf 105014032031887) (lf 1646665) (lf 3195139) (lf 105014032031887)) (node (lf 11879653541) (lf 1794259) (lf 3473785) (lf 11879653541))) (node (node (lf 110511187435657) (lf 12282290327) (lf 1892455) (lf 12885426211)) (node (lf 100615582834835) (lf 105015642808479) (lf 15906709713) (lf 15302418532)) (node (lf 6510092319) (lf 8560262142083443753096) (lf 3375385) (lf 6510092319)) (node (lf 12684992677) (lf 1540282755446259734) (lf 100065222246416) (lf 12684992677)))) (node (node (node (lf 9463472261) (lf 16040583343) (lf 1126021967331868826) (lf 10201096216)) (node (lf 927837190414786694) (lf 16845873339) (lf 66527500738633) (lf 11275272232)) (node (lf 10268876937) (lf 13758963909) (lf 25233924200) (lf 14362280022)) (node (lf 125906229436549) (lf 14966989007) (lf 3350935) (lf 125906229436549))) (node (node (lf 10134610055) (lf 12953460909) (lf 140202833862815) (lf 105563585773596)) (node (lf 29139004497941) (lf 106115557073053) (lf 1958123) (lf 105565330604086)) (node (lf 1286173) (lf 127007486189767) (lf 210015244632158) (lf 138553901154406)) (node (lf 127005875298439) (lf 14027448465) (lf 3514795) (lf 127005875298439))) (node (node (lf 84122371432583) (lf 12685058213) (lf 123709958062288) (lf 13087522846)) (node (lf 12147925125) (lf 69823216672799) (lf 17114718439) (lf 126456722931776)) (node (lf 999903581552459926) (lf 12101532530700077023240) (lf 3326211) (lf 999903581552459926)) (node (lf 385059) (lf 14698569875) (lf 3219847) (lf 385059))) (node (node (lf 86321394720901) (lf 12282405017) (lf 1612345848116068390) (lf 15033172003)) (node (lf 118208171548823) (lf 7084410014100092207262) (lf 130857723101360) (lf 1597560)) (node (lf 4362313745) (lf 1794253) (lf 3375401) (lf 4362313745)) (node (lf 15906349229) (lf 999917878962176150) (lf 109960827043856) (lf 15906349229))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228259887) (lf 14564384969) (lf 15771762704)) (node (lf 112711552966797) (lf 12953493657) (lf 1071984270166999206) (lf 16912449571)) (node (lf 118209782145171) (lf 12953559217) (lf 2056371) (lf 117661166649416)) (node (lf 6510092313) (lf 1053962173398220994) (lf 3244331) (lf 6510092313))) (node (node (lf 11074117765) (lf 35737416572945) (lf 69825364451415) (lf 125354526933016)) (node (lf 936845489248256140) (lf 9224227824150620029082) (lf 128108608659657) (lf 12080144436)) (node (lf 102815008792731) (lf 15369609413) (lf 17114816699) (lf 15772418144)) (node (lf 30239321546759) (lf 13893165199) (lf 3375433) (lf 30239321546759))) (node (node (lf 13356032135) (lf 12953460881) (lf 122609976598687) (lf 125354795368476)) (node (lf 99516339626131) (lf 139100905971869) (lf 15906676909) (lf 123157516910646)) (node (lf 86321998758028) (lf 127008023109831) (lf 140204511707358) (lf 16912449656)) (node (lf 10920688686960707141640) (lf 123709085556881) (lf 3285391) (lf 10920688686960707141640))) (node (node (lf 110512261111943) (lf 1499191) (lf 128108474179749) (lf 126454441230366)) (node (lf 30238650343447) (lf 106115691372703) (lf 16040714415) (lf 13422362691)) (node (lf 4362330141) (lf 119310502125705) (lf 3547567) (lf 4362330141)) (node (lf 1532079) (lf 118761350267028) (lf 3539327) (lf 1532079)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 15101272217) (lf 85772107743256)) (node (lf 87420906365063) (lf 105565331554456) (lf 1908841) (lf 105564391079976)) (node (lf 118209782145159) (lf 581699) (lf 137454121795762) (lf 13422755912)) (node (lf 1351717) (lf 15906480325) (lf 3506485) (lf 1351717))) (node (node (lf 13221798021) (lf 11879702697) (lf 140202833862875) (lf 138548666662936)) (node (lf 10134659219) (lf 139101174472891) (lf 15638241481) (lf 123157382692916)) (node (lf 102815008776339) (lf 1630279) (lf 139105067180221) (lf 126459138850916)) (node (lf 96218610196615) (lf 1712209) (lf 3342667) (lf 96218610196615))) (node (node (lf 40133852209157) (lf 12148170899) (lf 9371954918371161129118) (lf 139648446742556)) (node (lf 10537345173) (lf 9298010295745849426076) (lf 139104127590605) (lf 138550679928886)) (node (lf 1302559) (lf 7896134315035445444742) (lf 1148555359906676926) (lf 1302559)) (node (lf 10920940892388331913224) (lf 14027399313) (lf 3252619) (lf 10920940892388331913224))) (node (node (lf 92919001325701) (lf 1396149973036613654) (lf 1044961022799544484) (lf 11274616867)) (node (lf 47832447049751) (lf 105015911309471) (lf 140203773255855) (lf 15033172035)) (node (lf 6509813785) (lf 8560226109437932765320) (lf 3490067) (lf 6509813785)) (node (lf 12685025453) (lf 188022797295686) (lf 9663963152) (lf 12685025453)))) (node (node (node (lf 1089541) (lf 11745419407) (lf 16846151899) (lf 98966247473176)) (node (lf 113810124955783) (lf 12819341499) (lf 66527500755017) (lf 123156577386536)) (node (lf 1261021641035644936) (lf 1859779) (lf 1024101) (lf 125358687682646)) (node (lf 125905424130181) (lf 7449747535) (lf 3473719) (lf 125905424130181))) (node (node (lf 10134560903) (lf 97318390276241) (lf 123710025162911) (lf 92369446043676)) (node (lf 12013756563) (lf 106115557138605) (lf 1049465172316979368) (lf 12080578612)) (node (lf 837756402579759250) (lf 98531217785703672605851654) (lf 139105000063164) (lf 139653278580836)) (node (lf 100617059360903) (lf 114912858284177) (lf 3490135) (lf 100617059360903))) (node (node (lf 40134926082057) (lf 1482805) (lf 123709958062288) (lf 100066161770526)) (node (lf 99516339626117) (lf 69823350956087) (lf 1957999) (lf 117660629778496)) (node (lf 122608365592731) (lf 12101532530700077023300) (lf 3227907) (lf 122608365592731)) (node (lf 15637749925) (lf 1728659) (lf 3506553) (lf 15637749925))) (node (node (lf 110512261177481) (lf 855784546461073558) (lf 61029808136231) (lf 1597475)) (node (lf 118207768879251) (lf 140200551833775) (lf 130857723298000) (lf 15436636262)) (node (lf 1946361873) (lf 12175328519692063703106) (lf 3522841) (lf 1946361873)) (node (lf 11611185293) (lf 1540282755446259734) (lf 105562780467216) (lf 11611185293)))) (node (node (node (lf 10000343173) (lf 16040452239) (lf 1826911) (lf 13087473688)) (node (lf 927837191354310790) (lf 12819325083) (lf 66527500738601) (lf 138549740404776)) (node (lf 14563877001) (lf 125907840344261) (lf 17114833147) (lf 138552827412566)) (node (lf 810742502202318980) (lf 16040730831) (lf 3522881) (lf 810742502202318980))) (node (node (lf 11208351879) (lf 11879686289) (lf 140202699612375) (lf 13087506460)) (node (lf 10182728842672787832836) (lf 139101174472877) (lf 1925347) (lf 12214362166)) (node (lf 86322065875085) (lf 113812943986823) (lf 210015244632126) (lf 139653412798566)) (node (lf 819750800968704134) (lf 123709085556937) (lf 3359079) (lf 819750800968704134))) (node (node (lf 92918464454791) (lf 12685058197) (lf 15101264080) (lf 109961766567966)) (node (lf 6641530511650192507012) (lf 106115691405495) (lf 16040911055) (lf 15772155968)) (node (lf 999903581552459918) (lf 12101532530700077006856) (lf 3350935) (lf 999903581552459918)) (node (lf 10994736881380318609442) (lf 14161584277) (lf 3359103) (lf 10994736881380318609442))) (node (node (lf 112709673787525) (lf 12953510057) (lf 131407277777095) (lf 15301640227)) (node (lf 118207768879239) (lf 9371810785588751548590) (lf 130857454665904) (lf 16912449603)) (node (lf 6509797393) (lf 1695939) (lf 3457321) (lf 6509797393)) (node (lf 15906218125) (lf 972895731106496662) (lf 117657408552976) (lf 15906218125))))) (node (node (node (node (lf 1106053) (lf 7449485359) (lf 14564384921) (lf 9664659472)) (node (lf 774704907479523460) (lf 12148088985) (lf 1044962122311188646) (lf 17046683683)) (node (lf 100615985488007) (lf 106115624304816) (lf 1859795) (lf 123158724870216)) (node (lf 6510092305) (lf 5436448837) (lf 3326251) (lf 6510092305))) (node (node (lf 13221601413) (lf 11215908654132681342992) (lf 69825364418639) (lf 126454038577176)) (node (lf 936845489248256136) (lf 1548349) (lf 128108608659625) (lf 13087703092)) (node (lf 120407194837147) (lf 13758931077) (lf 16846119099) (lf 15033368672)) (node (lf 56628540153895) (lf 16040845519) (lf 3424585) (lf 56628540153895))) (node (node (lf 7305658333200028598407) (lf 7084346957107568115856) (lf 140202699579551) (lf 126454307012636)) (node (lf 10537312403) (lf 139100905906333) (lf 16980484301) (lf 125356540198966)) (node (lf 103364630364308) (lf 118211393151111) (lf 140204511707326) (lf 17046683768)) (node (lf 10920940892388331929636) (lf 14027432081) (lf 3309935) (lf 10920940892388331929636))) (node (node (lf 84122371432581) (lf 170428463505446) (lf 130307497435301) (lf 10604183582)) (node (lf 47830836387863) (lf 106115691307167) (lf 140203773452495) (lf 13423370312)) (node (lf 6509813789) (lf 119311039013061) (lf 3383707) (lf 6509813789)) (node (lf 128655344124076) (lf 14094467220) (lf 83572547584016) (lf 128655344124076)))) (node (node (node (lf 1597575) (lf 11879702671) (lf 14564270233) (lf 86871619387416)) (node (lf 96217938927759) (lf 100067639099544) (lf 66527500755045) (lf 13087604776)) (node (lf 6715326495144419672198) (lf 1614019) (lf 1024121) (lf 138551887888456)) (node (lf 55528357437477) (lf 13758931085) (lf 3522869) (lf 55528357437477))) (node (node (lf 7231862348606289805445) (lf 106114751783057) (lf 123710025195679) (lf 139648178307096)) (node (lf 12013707411) (lf 103916399665309) (lf 15638241449) (lf 125356405981236)) (node (lf 120407194820755) (lf 47834058006599) (lf 16980590828) (lf 15772450916)) (node (lf 127005338443943) (lf 53331750363153) (lf 3359063) (lf 127005338443943))) (node (node (lf 22541666230281) (lf 12550856883) (lf 1843297) (lf 10603487262)) (node (lf 99516071190661) (lf 1564735) (lf 139104127590573) (lf 12885450816)) (node (lf 87421577519247) (lf 8486430125394151096454) (lf 3162371) (lf 87421577519247)) (node (lf 97318121824421) (lf 15101206673) (lf 3375481) (lf 97318121824421))) (node (node (lf 110511187370117) (lf 1396149973036613654) (lf 1062975421309026468) (lf 12080021539)) (node (lf 47832446984199) (lf 140200551866551) (lf 9372022478413690945710) (lf 15033983072)) (node (lf 4362330129) (lf 8560262138234951729288) (lf 3178773) (lf 4362330129)) (node (lf 11879686285) (lf 188022797295638) (lf 92368640737296) (lf 11879686285)))) (node (node (node (lf 1409359877) (lf 16040452263) (lf 14967070875) (lf 100065759117336)) (node (lf 113811198828687) (lf 12685107379) (lf 66527500754985) (lf 125355600674856)) (node (lf 10268893321) (lf 1613893) (lf 1024053) (lf 126458199326806)) (node (lf 99517413499013) (lf 7449731143) (lf 3506487) (lf 99517413499013))) (node (node (lf 11208302727) (lf 11879686313) (lf 140202833862863) (lf 98966515908636)) (node (lf 7748434236364146507923) (lf 106115557138589) (lf 909419) (lf 138550545711156)) (node (lf 981886983818403986) (lf 98531217821735768159698950) (lf 16980476092) (lf 15435915366)) (node (lf 127005875364007) (lf 15101206735) (lf 3539287) (lf 127005875364007))) (node (node (lf 79790579942186610048679940) (lf 1387141674136010772) (lf 15101313240) (lf 105563719991326)) (node (lf 10537312389) (lf 69823350956063) (lf 13503516619794991923246) (lf 123158187999296)) (node (lf 855771350710796430) (lf 12101424440460528091144) (lf 3260675) (lf 855771350710796430)) (node (lf 11879653513) (lf 14698602707) (lf 3539321) (lf 11879653513))) (node (node (lf 110512261243017) (lf 12953510069) (lf 1612349146718330950) (lf 13422362659)) (node (lf 87421443301511) (lf 140200551833759) (lf 130857723297968) (lf 1925187)) (node (lf 4362313753) (lf 1695949) (lf 3309863) (lf 4362313753)) (node (lf 15906218149) (lf 119311441649815) (lf 9664225296) (lf 15906218149)))) (node (node (node (lf 11074084997) (lf 8781505959783715618958) (lf 69825498701911) (lf 109961363914776)) (node (lf 114910844559501) (lf 16845889723) (lf 66527500509225) (lf 139649252048936)) (node (lf 972861642219094152) (lf 15369576645) (lf 16980599003) (lf 139652339056726)) (node (lf 1026915284316102788) (lf 14027448463) (lf 3547567) (lf 1026915284316102788))) (node (node (lf 13355835527) (lf 106114751733905) (lf 122610245099679) (lf 109961632350236)) (node (lf 10182836931262867980292) (lf 139101174472861) (lf 2056427) (lf 13087719478)) (node (lf 103914386186381) (lf 127008023060679) (lf 210015244501054) (lf 1925240)) (node (lf 1035923583082487942) (lf 14027432137) (lf 3457383) (lf 1035923583082487942))) (node (node (lf 110510650499207) (lf 12148056213) (lf 15504023779) (lf 117658348077086)) (node (lf 1237015) (lf 106115691405471) (lf 16040911023) (lf 12885884992)) (node (lf 999903581552427150) (lf 114912455614661) (lf 3449251) (lf 999903581552427150)) (node (lf 1433773) (lf 14564237461) (lf 3383707) (lf 1433773))) (node (node (lf 95118293082253) (lf 12953510041) (lf 131407277777063) (lf 15435874339)) (node (lf 118209782161559) (lf 1581121) (lf 129757943038128) (lf 16913031292)) (node (lf 6510092317) (lf 1794255) (lf 3506473) (lf 6510092317)) (node (lf 8707709976289488437388) (lf 999917878962077846) (lf 123154966773776) (lf 8707709976289488437388))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14fa3a5c33107d9 0xba40f3474d85b6 0xe3c04442e185c2 0x1d4622183f88e9f) (w 0x16943a9c5df0b5d 0x15842df847a8eab 0x69c1f985618b66 0x16423abc3310932)) (q (w 0x108c3a647598bbe 0x1d7610e809a8eb7 0x15123afc5090909 0xac19547618a06) (w 0x14bc1f083e30982 0x4e23b1c3d30a3e 0x1d960a2814b0532 0x16c42af85e10a7d))) (q (q (w 0x1d9e28183e28abf 0x3b413447698a5e 0x1db628e852e8ed7 0x17723b7c0fb07f5) (w 0x3140a145dd8bbe 0x3dc00947718246 0x157c1f7477381e2 0x1dde07684290eeb)) (q (w 0x1de6218833907fd 0x1dee06d832107c9 0x1df6128824f026d 0x1dfe35b84c10d5d) (w 0x1e0614382850d19 0xb7e16f82e703cd 0x1e0e315840f0e19 0x14ca3c2c40f0d51)))) (q (q (q (w 0x34c1f147878a3a 0x1e2e260876c8f13 0x1b84371878d8db2 0x1b7c144869a8f1f) (w 0x1e4e15c87868f23 0x1e5628e82c30a65 0x1c1a3cbc2f903cd 0x15223ccc40d081e)) (q (w 0x1304234479b85d6 0x103c369479d863e 0x1e8625884688f3f 0x1e8e34682810d75) (w 0x1e8c13f82890d15 0x1e9619f83fc8f47 0x1e0430982830c31 0x1ea618d83e08f4f))) (q (q (w 0x14fa3d5c34107fd 0x123c39047ad85aa 0x1ec606986368f5f 0x11723d9c31b07d1) (w 0x2140a447b58792 0x1ee606986b48f6f 0x1a223ddc4c10a6d 0x1e063c086a30512)) (q (w 0x14ca3dec0d30d71 0x15742c347bf8572 0xf441f1458783ba 0x1f0e16285328f83) (w 0x1dba3e2c52103cd 0x3343d8476f888e 0x1a2414086a08f63 0xa1c13d868a8f8f))))) (q (q (q (q (w 0x1bec00947c78f8e 0x1f2626385368df7 0x4a3e5c34107f9 0x14743e147cd8246) (w 0x1f4617781e68f9f 0x106a2dec5df0b79 0x10ec22d47d38a3e 0x159c2d783ee8fab)) (q (w 0x196e32d80128faf 0x1f6607d80fd01ea 0x1f6437587730cbd 0x1f6619483e48ee7) (w 0x99a3edc5150c49 0x105c22547dd85aa 0x57c0ab83a10897 0x1f8618f846c8fbf))) (q (q (w 0x183a3f1c5270a19 0x16d41f647e582e6 0x107c13385970ac6 0x17442d847e785aa) (w 0x16bc1f647e98bc2 0x17442d345af8ace 0x1fae28e85448b4f 0x164e2f085d10b25)) (q (w 0x179a3f6c53f04ce 0x17342aa47ef80a6 0x79a2aac0050b0a 0xfb2158c2b10586) (w 0x49c20d47f1883e 0xacc16381e68fe7 0x56414e82fc8567 0x15742ad47f582be)))) (q (q (q (w 0x157612680b68ab7 0x16d23fbc24f0a19 0x1fee2cb87f98b76 0x14323fec2d50fd9) (w 0xb6c3f647ff8a3e 0x165c13348018846 0x11a22b1c5b50ac6 0x132c1c245b58986)) (q (w 0xc4427e84f70732 0x13f40f884f48997 0x201627a84d31007 0x74610581d10379) (w 0x9aa403c52503cd 0xe6427e48098ff6 0x16ae2dd85aa9017 0x15fe0e5835b0afe))) (q (q (w 0xc1a2bac5650ae9 0x56a406c2130416 0xf5c3f1480f824a 0x16062b285809023) (w 0x99c2ccc5650b31 0x20560d781e69027 0x7722b2c5650b1d 0xc5c23645558aaa)) (q (w 0x94c286458f831a 0x16140ee42538a4a 0x205e02a83588b0b 0x79a154c2a903cd) (w 0x1fca40cc2c1055e 0x11aa40dc5230882 0x172c2d4481d8982 0x15402885ee8b53)))))) (q (q (q (q (q (w 0x207e267846a8bdf 0x18ea410c0e504d9 0x12411c18502f2 0x20822a7c5510a9e) (w 0x20241f8455185b6 0x15f62e5857c9013 0x201a412c0df07e5 0x11042a64807897e)) (q (w 0x13c2fe48278a46 0x20ae169826c9053 0x11b2416c51d0a8d 0x1644135482f8652) (w 0x48c0a345678ace 0x20ce03f80a49063 0x52c0a3807b0f99 0x8f405247cd87be))) (q (q (w 0x20de19483e8906b 0x20e61ea82510a19 0x31c41dc123016d 0x20fe178854c907b) (w 0x16462c885df0af5 0x1dda2efc071014d 0x49c0a3477785b6 0x210e1e883fa9083)) (q (w 0xa8615182a10a19 0x17842e885b10fe1 0xb2e14c82ca8547 0x26a2d8c525107d) (w 0x1fec1f8409b842a 0xad4154426f84de 0x174612185de8553 0x14fa2efc3d107c9)))) (q (q (q (w 0x72a16bc42905ae 0x23c053483f80aa 0x240038110908b 0x177e20185de908f) (w 0x212608283d907f9 0x13fa425c1050df5 0x17ea23fc4fb08fe 0x79a2fdc055009e)) (q (w 0x1212155c2ab0576 0xef422e484d88be 0x16fe2e585be909f 0x116a2e5c3b708b5) (w 0x14fa428c3b70862 0x10a43344853859e 0x87a42ac71d0e92 0x1d4c2e7421f811e))) (q (q (w 0x216609282a490af 0x210a3f4c7e907dd 0x4940a3485b8806 0x127c24b870a90bb) (w 0x2186260853090bf 0x151a431c0d307c9 0x219e24588658a02 0x218a434c4db0a89)) (q (w 0x156c002486b87a2 0x21b621583fe8ab7 0x121a437c43307fd 0x9ba438c45f0946) (w 0x23c0af426f8662 0x21d604680a690e7 0x16723e8c2f50fa1 0x940a5459d8b3e))))) (q (q (q (q (w 0x21de198847a8b3f 0x1fa621487e905ad 0xdc243cc8070a8d 0x11a243dc3c90952) (w 0x79a43ec4c3063a 0xb3243fc2bd055a 0x120a166c1df03ca 0xd0c43d488188be)) (q (w 0x1524271880690f7 0x16c43cb88838a96 0x1404237479789b6 0xbc42a448858a5e) (w 0x67a443c80703ce 0x1d72444c02503ea 0x9c3a7475d8752 0x26e01e809a8e9f))) (q (q (w 0x13ba294c4bf0a51 0xc441a844bb8976 0xd3e188834e86a3 0xd32230c31508c1) (w 0xc3c195434d8622 0x13be20487788657 0x21aa269c4b909a5 0x62c0d54779880e)) (q (w 0xcde18683368357 0x136219ac30d0669 0x12dc26b44d9896e 0x21ae248887689af) (w 0x132a415c0ed1055 0xe0c3b141e383c6 0x1d8e18787cc8997 0x122acc5590009)))) (q (q (q (w 0x155c00245538aa6 0x2ae2b680aa800b 0xdd20eec58303b9 0x16ec05543758b5a) (w 0x155e2ec85c28157 0x154a0eec5d903b9 0x17342d045538bb6 0x162e280048adb)) (q (w 0x15622c1c5b90b45 0x166c2bc45598b72 0xdf61be80128af3 0x4a189c3130025) (w 0x19d4009430f861e 0xc2618480128b37 0x4a188c3110025 0xde40094315862a))) (q (q (w 0xe0e1c1801286f3 0x4a2d0c68f0025 0x1b9c00945a38de6 0x16e636880128b5b) (w 0x4a2ddc6ff0025 0x1bac00945c38e06 0x173635f80128b8b 0x4a2ecc6f50025)) (q (w 0x1bbc00945db8c3a 0x19d635380128c3b 0x4a2fcc5f90025 0x441c240138c7a) (w 0x2e00583848023 0x132a007c00f0709 0x2c189438586f6 0x1d8427084cb801e))))))) (q (q (q (q (q (q (w 0x10dc265463d87aa 0xf4c25c84c70c7a 0x132e1f1876907aa 0x18f624f849d0e11) (w 0x1a3e256831f06e5 0x4437d46a78792 0x1afe39f800b001e 0x9a2368c2d30ed5)) (q (w 0x1bae2f286e78b32 0x13fc29082370591 0x12bc26085370a5e 0x130c1e184f48593) (w 0x10b421b800e8ddf 0x1aa419886b08de7 0x12ac26d84f68deb 0x152410d82fa8dff))) (q (q (w 0x1cca381c51d0fd6 0x1f36287876b8a22 0xc3a2e5c4370b95 0x222e1f4878907aa) (w 0x1444446c5130d5d 0x1aa424d86ae911f 0x224e20283e49123 0x225610682190141)) (q (w 0x14dc29981f10f89 0x68c0d4855483e3 0x1f1628e85488aab 0x8e611c822f03cd) (w 0x216244bc50307f9 0x8e429088598496 0x6240e34899860e 0xf5c3f9489b8316)))) (q (q (q (w 0x2da44ec51f087e 0x48c12683d90206 0x384134489f818a 0x22862be85d281c3) (w 0x1afa451c4470f89 0x148429948a5887a 0x22a617587c4914f 0x22a002c0050ae1)) (q (w 0x3641f14571871e 0x1d4619c87509157 0x22b6222843f0d7d 0x16e22f1c5e30a75) (w 0x22be005800f0022 0x22c603d806b0151 0xc1a43ac05f10e9 0x1fc05048b385d6))) (q (q (w 0x39413448b5811a 0x1eae08487aa916f 0xcaa45cc5dd0a7d 0xf9c1c788bb804e) (w 0x1f2a45ec0d90296 0x21d437d47cb8212 0x42437d48759162 0x43442548b18206)) (q (w 0x814103853c9097 0x89c0ee8588840b 0x89e16c826683bb 0x87a2c4c33f07f1) (w 0xbdc3e2421f85e6 0x1600280be917f 0x2fe32b84470dc5 0x230615c82b70c95))))) (q (q (q (q (w 0x230e3a484470cd1 0x722462c4db09f9 0x132416f48c780aa 0x98c28285329193) (w 0xb46168853e9197 0x136c254833f0905 0x233e1e883e6919b 0xc3a468c05506b5)) (q (w 0xebc1ae48d3805a 0x235e0db827491ab 0x226629b88c91131 0x2c008800f0b45) (w 0x236626d854c8b47 0x1e9246dc317119d 0x16ea3d2c3d1080a 0x174c28d48dd81b6))) (q (q (w 0x16ac2ea48df8afa 0xf4406c83e691c3 0x2396085827491c7 0x1e6a36ec6dd115d) (w 0x1e6e3a486691186 0x1faa457c0e504d5 0x16fc2e948e789c2 0x2441dd80a48ba7)) (q (w 0x23ae008831091d3 0x23b628881850db1 0xbac441823b060d 0x23c62e484d691df) (w 0x1cbc28788990e65 0x198c0c18601056e 0x23b40bc864502da 0x232427f48998a22)))) (q (q (q (w 0x6dc24248c9860e 0x3c2e248ed89be 0x1c6638c80110016 0x1cc2479c5110e29) (w 0x212c1fd48f58a2a 0xd0408683fc9097 0x23e61e8840091ef 0x9a247dc5210a69)) (q (w 0xb8443c48fd8eb2 0x14ca43cc23b0462 0x132429b48ff8a3e 0x240e0d381c89203) (w 0x1d122e3c5c709ad 0x147c35f49058a2a 0x24261228306920f 0x232612283cd1191))) (q (q (w 0x162620283d10b11 0x79a485c4d50a75 0x14842438483042e 0x14dc29984c90a02) (w 0x243e20287a8921b 0x164c3ad491187a2 0xf4445e49138aa2 0xf3443a4915856e)) (q (w 0x181c44f8245122a 0x60c32486df0cce 0x1c6c0bc818502da 0x86c44348759132) (w 0x1e563ca87c50fd6 0x226633484230e91 0xd6244fc4df0911 0x3c4694915862e)))))) (q (q (q (q (q (w 0x2466005832a922f 0x120a48dc2d504d1 0x220a48ec5450a02 0x974299491f85f2) (w 0x8ec11881e69243 0x37c19684008477 0x24961a583fc9247 0x23ae19c834111d5)) (q (w 0x249e13188890285 0xc42494c2330149 0xf443bd492b8192 0x23f616a88fc925b) (w 0x121c24182170379 0x118625e8460925f 0x201225ec0c907c9 0x2040a5480589c2))) (q (q (w 0x24ce263876c9263 0x24d6119808f0149 0x24de27182f90a8d 0x2226444850b04c5) (w 0x235249cc0e50cbd 0xb4c13448d580a2 0xcb41fc493b81ca 0x24fe1c6832a927b)) (q (w 0x11da4a0c32d06ad 0xd521cac3950726 0x6c0524943865a 0x10f41fc4945814e) (w 0x11f41d1834e928f 0x2526058813888fb 0x294053801b0115 0x252e1d283508037)))) (q (q (q (w 0x14ba4a6c3a106a1 0xe641a6494f8982 0x21e626d887892a3 0x1a624a9c0630625) (w 0x2a24aac691092a 0xf4c1f3495780fe 0x256e289868892b3 0x2576262819908d5)) (q (w 0x2824afc45f08d5 0x25860de808f0416 0x258e08081070b41 0x1e1a4b2c33107e5) (w 0xf441f04967857e 0x102c18f83e092d3 0x25b620187c092d7 0x5124b7c20b037d))) (q (q (w 0x62c133415182a2 0x25ce07483f092e3 0xf3c1ab80510bed 0x17de185830d075a) (w 0xf8a4bac45f0a19 0x152a015c3e10056 0x144c37c497789c6 0x25ee206878892f3)) (q (w 0x1bc24bec50f0df9 0x14bc260897f8a22 0x260e1e784589303 0x120a372c3c90dc9) (w 0x107c2af49858676 0x1dba4c3c30d0fe2 0x152a3b7c3d1080e 0x262e2708989886e))))) (q (q (q (q (w 0xedc008800b0611 0xc3424f83588613 0x117c497430b8616 0x7dc0ce492f867e) (w 0x263e15f8536931b 0x14ca4c8c4e70915 0xf0c1844993857e 0xc2c470851a8613)) (q (w 0xf92185c055093e 0x10ec2a548e1863e 0x1384224854a932b 0x147415e8530932f) (w 0xa6429944cf899e 0x17de2fb86e48533 0x24da372c3d10055 0xe841fe49378a3a))) (q (q (w 0x1bdc184499987f6 0xfe402183fa8613 0x26761e1845c9337 0xcaa4cfc4d50911) (w 0x1fb24d0c4c1098e 0x1f9a4d1c2d5034e 0xb544c347e7834e 0x269620f87ac930f)) (q (w 0x224e18f83d11125 0x101c4d3c0cd07c5 0xecc1b949a987a2 0x144c3c486a49357) (w 0x26b637c83d1080e 0x1be24d7c2850d9d 0xa6409a497d92fa 0x26c6281899a8533)))) (q (q (q (w 0x11624d9c2b7028d 0x196416a87010876 0x1664074893b04d2 0x17dc18689730b6e) (w 0x1ba44b985b30b52 0xc3635e830d0806 0x1eea2d4c24109fd 0x1bc435285b38572)) (q (w 0x143c28885130dfa 0xc3618685b78d9e 0xc36186840d0c35 0x14bc28f800f0611) (w 0xedc28786fd0982 0xc2637b845d0786 0x34c2fbc31f07d1 0xc2618683088cb3))) (q (q (w 0x25fa186c3d507c5 0x130447d43098612 0x1bc61ea88e08d9f 0x1f4a37bc45f08d9) (w 0xb5418146fd8856 0x10b4291841a8fa7 0xe6c1ce854a9277 0x26d64cd831092ff)) (q (w 0x14ba4dbc33b06d1 0x26ee1f089b98a06 0x246a4dec3890716 0xc2437c49bf81d2) (w 0x107c16a855e8613 0x270604080a88abf 0xb143dd49c3878e 0x271e1d984fc938b)))))))) (q (q (q (q (q (q (q (w 0x1be22dbc5b70df1 0x6142db46f99302 0x13da2dbc3090dda 0x3443ec498189ca) (w 0x196620786588fb3 0x1be64be851d0df1 0x1be43808987135d 0x186c35e89790d4a)) (q (w 0xc2618486ed0b6e 0x1af606984070f81 0x186a376c31f12d1 0xc2437485b7135a) (w 0x16de1eb83fa8613 0x141c236898d08d1 0x9ec4bc86a48dd3 0x1bc606186f08df3))) (q (q (w 0xc22380c4c508e1 0x10dc47346f98df2 0x25a6262846a91cf 0x186a4bcc2f704e9) (w 0x2012185c6f90616 0x2162402c377076e 0x201c40c885985e2 0x25f611e823303ce)) (q (w 0xd424c3c0810289 0xda41b983a30072 0x26b6016819c931b 0x18ea4d7c46903e6) (w 0x6143f249c9858a 0x79c15988fa8fcb 0x3c00885da91f7 0x1572314c6290016)))) (q (q (q (w 0x1bf24e5c3d50192 0xa7409b46fd87ae 0xec41de800e939b 0x27463e8882c939f) (w 0x1d644e9c0e904d1 0x275e14a81e693ab 0x2766299852f03f6 0x5624a3c3d7128d)) (q (w 0x107c1f749cd939a 0x21de0c5887693b7 0x231e0c4818b118d 0x19dc46384af0cd9) (w 0x175c2c0848d095a 0x277e287868293bb 0x15a2496c4051259 0xe5c02c84d90aae))) (q (q (w 0x16623c847b044a 0x13664ee85110cf9 0x1364246851b0d05 0x1366341827b0c22) (w 0x30606080cf0b35 0x1fa2067c50f0d09 0x103c3bd455781ce 0x72443b80588ad3)) (q (w 0x6dc42640599136 0x2136064859a8fd3 0x33a43bc8df118d 0x33e288867d0982) (w 0x1e76287879d0d09 0x127433e845f09b2 0x127c33b84970cfe 0x277634182790cda))))) (q (q (q (q (w 0x88426c83cd09fd 0x17b443b86771136 0x72413d8611009e 0x62c28d85d70b02) (w 0x9e433689dd0312 0x136634180cf0d06 0x1a1c0e285910fb9 0x19b42f6886f044a)) (q (w 0x124030805b0072 0x71607e81890316 0x71407e80d3023d 0xa1433984d90ce2) (w 0x33e0678768838b 0x19dc33f892f0cf9 0x164624f8497093a 0x71406080cf0d05))) (q (q (w 0x12342c8866c8183 0x64c260895e819f 0x126c24a867d0cfe 0x10cc3e241c5891a) (w 0x1f744b88687059e 0x16fc23c45918316 0x10ec22b44798b2a 0x1f7441586870c9e)) (q (w 0x15ee0c5857b0eb2 0x17b4415c3cf08b9 0x15ee2bd889b044a 0x66426f86cf03cd) (w 0x130423584f504b6 0x19fc33e83c908be 0x127c24b849d0cee 0x19b4339857b091a)))) (q (q (q (w 0x19e414382850d06 0x136433886810182 0x3a433c40c1881a 0x15ee0c5859104d6) (w 0x19fc2cd806510f5 0x127424780c90cda 0xf44496867d07c6 0xfba2c8c40b0dda)) (q (w 0x3a41e48453083a 0x1fe420585910cf2 0x304308857b0b2e 0x19b22c8c4d90ce2) (w 0x19dc0e2c1c5093e 0x1d642e7851b0b22 0x19c406086110af6 0x1eec33e40c189b2))) (q (q (w 0x30433982b90a22 0x66440f40c18d06 0x184443b86828af7 0xb3c45186868b23) (w 0x22bc4b887dd0c9e 0x19cc28d85d70b32 0x19e42c8866d0506 0x184426c86710316)) (q (w 0x129c33645918d06 0x15f419888c70cfe 0x14442ca88090cfa 0x62c2c880e904d6) (w 0x1a0c30884d90ce2 0x12b433e457d891a 0x1a0c2be86770a22 0x226c11083068afb)))))) (q (q (q (q (q (w 0x164628d85d70b02 0x11fc23483670f95 0x21c422f85030476 0xd0433f85310d9e) (w 0x33c24b84c10cee 0x19b443a8591038a 0xb5433982b90506 0x13643388681059e)) (q (w 0x19ec33c857d0c22 0x2132067c6830182 0x101449688e10f56 0x14fc33e841d07a2) (w 0x146c0e285110cee 0x1d642cc85cf0bca 0x136433880cf12e2 0x193a067c6830cf2))) (q (q (w 0x19c40c580cf1002 0x33e060867b09b2 0x144433b88930cf9 0x228a23fc51b038a) (w 0x22bc4b8864f059e 0x248423f45318316 0x147429887590b9e 0x19c433c80cf0d0e)) (q (w 0x33e341861109b2 0x19ec3e781790c65 0x1a1a23fc6110182 0x165c3fc847f13b6) (w 0x184406780e904d6 0x19c4060867b0316 0x117c3ce40c189b2 0x127433b867f0cfa)))) (q (q (q (w 0x146c24681c5092e 0x7163ac85cf019f 0x16223fc4db1059 0x16f423f867f092e) (w 0x33c2eb85cf0b02 0x1a1c32788a30cf2 0x25c43ee82cf05a6 0xa143368673038a)) (q (w 0x62c0608113050e 0x76c0c480030002 0x626c86710d06 0xe16a85930a79) (w 0x227a02cc8a10391 0x277c34240c1835e 0xc7c1f340018002 0x62627089c6819f))) (q (q (w 0xf9a0c5c4110f69 0x138c43f41c58a06 0x1366115884483b7 0x1172298c39b08b9) (w 0x1a0a2bec3c90816 0x37c1f745918a26 0x13fc1ce84ba8b27 0xf0c27f459589ee)) (q (w 0xf3c22d459b898e 0x184615f87c88bdb 0x600085910cdd 0x1bb22c8c6f90c35) (w 0x103c378461b880a 0x193e20586a68c67 0x302336c48f08f5 0xe0440240c18956))))) (q (q (q (q (w 0x19be069888a8703 0x19c624b849d0e59 0x1806300848f0c05 0x1394301c011122d) (w 0x7540e9836709fa 0xb41c6819f0656 0x7dc1f183e703ce 0x12fc28185210a3e)) (q (w 0xb143e188cb0a6e 0x217c4aa402d81b2 0x17ec3f7861e83a7 0xd9e0d3826a83ab) (w 0xb616287bb0059 0x11721c6c38d0a6d 0x38c1f845fb8796 0xcc423b40e38662))) (q (q (w 0x16be2d785ce88ef 0x2362339c0e90229 0x1cbc2d146778a3a 0x132416185368b47) (w 0x7ec4ec88828cf3 0x168c21687eb09c6 0x239c3c3852f098e 0x114a33dc51d0e5e)) (q (w 0x1cd233ec3c90816 0xcc41f8467f8a22 0x1a0e06d892a8d03 0x1a0c1f3836107c5) (w 0x1a1e3e687448d0b 0xf9a353c50f0e7d 0xcac1f346ed861e 0x108c210871e8de3)))) (q (q (q (w 0x197c20f866a8df3 0x144439046f98df2 0x3b421483ee8e5f 0x1e7639787268e7f) (w 0x1bb23d5c50f0e51 0x1ed618686ed8626 0x18c23e1c50f0e39 0x17a23e5c5eb02fa)) (q (w 0x5c63e5816702e2 0x3c00580110bf1 0x14c422b46058c0a 0x1f2e1e184588a63) (w 0x275a3f7c40307c1 0x5140a3821903f2 0xf9a400c15b02b2 0x42aa48058a0e))) (q (q (w 0x153e000854e8aab 0x156a2a9c0010aa5 0x42ac455b8002 0x161e00085868ab3) (w 0x7722c2c0010b09 0x400241dd8002 0x18ac203871a8003 0x15642bb81aa800b)) (q (w 0x141c25687e08ab3 0x2c007861c8aef 0xfea392c7250022 0x20b21ecc3d9020a) (w 0x141429741db83b6 0x7f40fd814a9013 0x217e40a8488909b 0xfb2437c0ff1085))))))) (q (q (q (q (q (q (w 0x121a197c427065e 0x135a0d9c1b30696 0x1f442a64207840e 0x34420783e8884f) (w 0x741b544d78642 0xf9a2a6c32107d2 0x1424152487781b6 0xe41a642a58a02)) (q (w 0x222e251848490f7 0x226e24280450905 0x99a409c8130bad 0x69c410489f834e) (w 0x22860d381ca9043 0x20922b3c0e90acd 0x20962458275065a 0x14ba451c5110b45))) (q (q (w 0x11a225cc4b9097e 0xfca25fc46b135a 0x25ca457c41f0abe 0x1fba463c5cf0ea6) (w 0x1d4c3a547ef87a2 0x12e625c87429197 0x175c2cc81a70fb9 0xccc07783f08e87)) (q (w 0x248602a81cc922f 0x1722495c7430a35 0x1bac2a045878b0e 0x172620f80e905aa) (w 0x107c45784750fd9 0x172607482d50b92 0xf823f6c18d04ad 0xfc1a748af8656)))) (q (q (q (w 0x24be014819c925b 0x63e0c782230399 0xf5412881011079 0x6a4199866c839b) (w 0xcce35384b88353 0x20da25cc05506b9 0x9c0a5466d81ae 0x20f621d88be8d4f)) (q (w 0x57c01e8215037d 0x18c24aac97905ee 0x25c631c864d12f2 0x1c84399867b0e69) (w 0xdd421282d08cf7 0xdd621d895485a3 0x29c1d2808d06a1 0x10ec4c1442586da))) (q (q (w 0x10ec17b854a92ab 0xae44e449c789b6 0x19de17586769393 0x1b8a4ebc9830be9) (w 0x22fe35d8657117e 0x253c162851d0c99 0x11d413649dd8f76 0x23bc15d888293bf)) (q (w 0xcd42c185c69107 0x18343e7862c866b 0xda22c1c6150c5e 0x16ea2e3c4a90792) (w 0x1e2c357406380c6 0x18ba477c6b70d72 0x278630a862d0f26 0x1b324f1c1bb090d))))) (q (q (q (q (w 0xda24f2c62d04f6 0x23402349e7895a 0x128c26d888093d3 0x18e415f86ba93d7) (w 0x274619989d093db 0x11c23e8c3330fa1 0x1b824f7c4c1095a 0xf40df478d8f1a)) (q (w 0xa9c3f6888493e3 0x2aa3f6c4c10f76 0x3ac1f840ab81d6 0x117c26d888a93e7) (w 0x27d628084689117 0x11a24fbc4e90fd5 0x222c35849f98946 0x27e24fdc6af0d72))) (q (q (w 0x1ac43bf89f988be 0xccc17049fd8d5e 0x79e19981e685c3 0xaca16fc33305bd) (w 0xccc40c42b38666 0xaa619982a89033 0x1e5a155c3330555 0xccc43f47978666)) (q (w 0xac619982b090ff 0x2a443c333110d 0xccc0f8400b8666 0x8e6199823883e3) (w 0x42007c333001d 0xccc37940118666 0x232619988c88de7 0x24323cac3330f29)))) (q (q (q (w 0xccc48c490d8666 0x8ee199823a9233 0x23aa43cc33310f1 0xccc4ec48eb8666) (w 0x25f6199897c93b3 0x23ea4e7c333139d 0xccc40048fb8666 0x180e19986029003)) (q (w 0x217a213c333084d 0xccc40a485f8666 0x76e19981da902b 0x1a8c35c86770d61) (w 0xa1430b43338ca6 0x3c42dd467784ee 0x2806005867493ff 0x280e00580110b99))) (q (q (w 0x16ea502c4df043d 0x273c0058a078022 0x1762504c3bd0762 0x282e0058011001e) (w 0x2806008800f1401 0x1c02506c19112d1 0x1682380c4af0322 0x25da507c00b0022)) (q (w 0xbe40f3497785f2 0x1c0e12587029423 0x3dc04a89cd02bd 0x273603d802e812b) (w 0x281a37bc4a70ded 0x17a2503c00b001e 0x13042384a138302 0x64c37b4a15895e)))))) (q (q (q (q (q (w 0x5be0b785e68def 0x79a50bc08f0141 0x79a50cc22d046e 0x51c03f8a1b824a) (w 0x79a50ec2b30296 0x1862176c2f305da 0xe8c2a24a1f93c2 0x1db21a8c3510742)) (q (w 0x24c0234a218992 0x3c0094047835a 0x176a0d6c00b0022 0x288e30680c501aa) (w 0x28961e484b309f9 0x283a513c43b0f29 0x3c5014a0f801e 0xb8c16e81e69407))) (q (q (w 0x1dfc25784f685bb 0x15e447842e38d5e 0x41c30e48f18356 0x10e45004a298202) (w 0xedc22c4a2b885e 0xbb440781e6945b 0x12bc26089f4901f 0x8ec18349f5929e)) (q (w 0x41c08086fa945f 0x28ce37a83ec9463 0x1bea0c8c191103d 0x121240fc0f101ee) (w 0x201c42c4a3589be 0x15844b9485983ce 0x28de21c86be8ac3 0x13ea51cc4391459)))) (q (q (q (w 0x110435f4a3b89ca 0x107c2af83ee947b 0x22d602e88b48abf 0x28fe26084af08d5) (w 0x1212520c0f10b99 0x22d2521c53d09aa 0x3a42af4235846a 0x18dc15f86a2916b)) (q (w 0x291e2448738948b 0x2762524c3cf0be1 0x292e3e287eb0436 0x250a443c91f110d) (w 0x139c3f5491f875a 0x130c18e84709287 0x10b421b86be949b 0x294622f8a3e949f))) (q (q (w 0x28d251ec4491479 0x140429081e7102a 0x27fe07b89fe94a7 0x290252ac1230df5) (w 0xf0c35f4a4181ee 0x295e22b8531085e 0xdb252cc2f304e9 0x51252dc049065a)) (q (w 0xcb44cf4a5d824e 0xe761ce86be933f 0x122a52fc3ad06a9 0x13240f34a61869a) (w 0x20b2532c53714c7 0x241a533c4e905f2 0x241e51c894f0786 0x29a64a78501147d))))) (q (q (q (q (w 0x253c27f85211431 0x241e25784c1120e 0x79a114c22903e1 0x14241278a6b946a) (w 0x180a127c2ed04ea 0x27d428f83b70786 0xb264a78a690592 0x29a607880f70b71)) (q (w 0x2432212c0750849 0x14ca060c0c10566 0xea43fa490d8566 0xb821d4c4eb074e) (w 0x1f12267c549099e 0x13ae28e8547074e 0x1fd64278a2b08ad 0x26b2515c07509b1))) (q (q (w 0x11a423582bd0572 0x1d563aa83ec935b 0x1222536c09303cd 0x3b43334a6f8416) (w 0xc8c0cd846c94e3 0x29ce43f83068647 0xc7430183b309fd 0x11ac234851f0476)) (q (w 0x1a5424e872094eb 0x1b3c2808a7494ef 0x20b253ac4c110c2 0x13a42424a7989d2) (w 0x29f624e862494f7 0x29fe357849d0d11 0x1df2528c19314a1 0x1df60af8157085e)))) (q (q (q (w 0x21fc15e82e114f1 0x29d62568a7494f3 0x28ba23cc47904d5 0x8a41834a8185be) (w 0x2a0e07487748453 0x29d639a8a750e21 0x1b72542c6cf0475 0x218427b851f09ba)) (q (w 0x11a40f981eb071a 0x130422f846b097e 0x127424b86d90db6 0x29ea1c6c48d0382) (w 0x13d253dc1e7102a 0x79c36e84df0766 0x130443086cf0a3e 0x13dc1af8a6e90c3))) (q (q (w 0x218415884df09ea 0x117c2bd8469063a 0x127c24b86d30db6 0x79a1afc4c1091a) (w 0x23b4532486189be 0x299629985010a42 0xd32422c2331089 0x28e4244824f020e)) (q (w 0x2612537c2b3036e 0x82c27b498589ba 0x2742544ca35150f 0x274615982c709c6) (w 0x190a543c217150d 0x6844cf4a8b82ee 0xbc61788a10933f 0x29ba508c3310fcd))))))))) (q (q (q (q (q (q (q (q (w 0x29be15982c709be 0x257a546c2ed02bd 0x10e4229495f8946 0x2a46266852e951f) (w 0x2a4e2978501097d 0x282a54aca670565 0x2a542994a978882 0x2a660db8a58952b)) (q (w 0x4e20f9c1f308dd 0x16c37d4139882e 0x24c10e8a609537 0x9c2b84093812e) (w 0x876203886e812f 0x29022b8c4030dc9 0x12b4526486f81f2 0x261625489849483))) (q (q (w 0x2282526c4470f29 0x14ac4fe48a1892e 0x216640c885893fb 0x252381c2490e05) (w 0x139c1d44095801a 0x24e10a80928753 0xe32441c2eb1105 0x12ac060435f86be)) (q (w 0xe3624884768183 0x276204ac37f0129 0x19ca23bc7c513ee 0x10bc229449180aa) (w 0x14dc2908a628ce7 0xace15989f78a66 0x227a530c33d06d9 0x263427a489f859e)))) (q (q (q (w 0x2636282827489eb 0x14d251bc42f146d 0x21cc4074a638a02 0x49c0ad480f85da) (w 0x5fc0c2860c90e7 0x2a7e1dc8458953b 0x1162137c1a704dd 0xee435f4aa1946e)) (q (w 0x28ae1e68a2a9547 0x1a62552c63d0d21 0x19c63388697091e 0x1a6634a84970e45) (w 0x1a5a53eca7d0c25 0x18f631e8aa50936 0x1fc4409899f0a81 0x173c2ee8753083e))) (q (q (w 0x168e33985a2933f 0x267a339c42f08ad 0x26bc4af4aa585aa 0x123c35849af88be) (w 0x1c8a553c5130d5e 0x73c37f47af8f5e 0x73e260895f1116 0x1bfe312848f0c4d)) (q (w 0x229e15888a703cd 0x1c2e24d848f0e15 0x1c2c38484950e59 0x2aa6008865a8e17) (w 0x3c008800b0629 0x2ab628085329557 0x1ad4557c5190e61 0x20ee1ea883a9563))))) (q (q (q (q (w 0xfa2559c51d1529 0x26bc3dd4ab58052 0xc3255bc4a30982 0x10841994ab9818e) (w 0x1e1a199c41d083e 0x137c27e4a7994f2 0xca455a882e9577 0x1ad455b8aae956b)) (q (w 0x213c51b8456957b 0x7c2427c7270cce 0x181a55fc307045e 0x213c22e81690796) (w 0x1a82427c7270816 0x144c3514ac18a26 0x27f418f86a89587 0x2b162888513111e))) (q (q (w 0x281643f81b71409 0xacc563c231060d 0x9145024ac9857e 0xb9456485e9157e) (w 0x28142898652940b 0x5e40c1816d0526 0x2b12502cabd051e 0x1852562c51b093e)) (q (w 0x2af45028ac98a26 0x2b16562895a940b 0x52a2fdc40b0bf5 0x57a565c07b01ae) (w 0x2b3e21c8acd8122 0x2b4622f84a50fc1 0x2440af839b014d 0x7c40db898c95a7)))) (q (q (q (w 0x1ab20f8c3070a66 0x281655e8a050a26 0x1df4049840b0fe9 0xafc43f8a990a12) (w 0x39c32982e503e2 0x17c2049c3eb01be 0x15402786a90bf6 0x256c2898093022a)) (q (w 0x11cc56285d70aea 0x2b041498abd140a 0x2b2455e404f957a 0x61436f404f809e) (w 0x7c610681e681cf 0x11fa106c0e70e4d 0x1ea435f477d93b2 0x2aba3fac5030a3e))) (q (q (w 0x29942be8a6f0592 0x199c25586b507d6 0x83436586df02d6 0x9f43654a05809e) (w 0x1ab2502c04f140a 0x2b0c2898abd830a 0x117c0ca882e95ab 0x2b5656a8a04832b)) (q (w 0x15f40bb8a6f0c6d 0x29be28983eb14ca 0x144c537816b0ca5 0x90c1e78aba94df) (w 0x29bc5614ad78566 0x13c2558ad5140a 0x1ea2027c04f04fa 0x11da4dcc4c71372)))))) (q (q (q (q (q (w 0x2b0223bc51d0876 0x2b24027ca05009e 0x17c2027c04f0c56 0x5dc0c0863715ae) (w 0x1a8c0c286ad0956 0x21fc47f4a058a26 0xb8c26e84df0c06 0x117c51f83250482)) (q (w 0x14ac288888f13fa 0x281428982e388e6 0x23fe06386748c07 0x13c1328603051d) (w 0x31e06388308c07 0x12ac3038ad70c91 0x180c36f860302ee 0x13c074811500a2))) (q (q (w 0x1d6448d86de9063 0x13c07488310ae6 0x61439348318c06 0x28fe07487d6940b) (w 0x83630188310419 0x5ac33384770e8d 0x2acc39544778dbe 0x5dc0c286430cc2)) (q (w 0x11fc3a3483182d6 0x20c2537c9d3059e 0x20c6301820d08ee 0x208c0b68a950cad) (w 0x20c436b86e30a3a 0x836301820d08ee 0x11541b9831b146d 0x181c255840b0796)))) (q (q (q (w 0x180c50286670e1a 0x454024816b041a 0x83602780e90302 0x15cc3ac891b14dd) (w 0x13c30180e9041a 0xf2e20f8a3e841b 0x836301820d0dbd 0x7f42688aa30151)) (q (w 0x14dc29982df0a3e 0x129c0ec41fd957e 0x205428c818d0e62 0xa9c15e82ad04ae) (w 0x16642f2853e88ef 0xb3c33389d30852 0x2aa0fecabf03fa 0x23c2ac815d0242))) (q (q (w 0x199c135841d05be 0x16340b18759147e 0x11dc32482010b16 0x7f415f82bd10fe) (w 0xc242398607047e 0x45402481c104ca 0x12c026805101d2 0x1cc2025c0e9022a)) (q (w 0x1cfc3338519120e 0x12e02585730ea6 0x113c025884f0e19 0x8d416f82288097) (w 0x2b2c06386fb009b 0x19243038667057e 0x1c9c0bc818302da 0x29e43a3404b8096))))) (q (q (q (q (w 0x13c301820d0096 0xa3a025c6030d6a 0x12e027804b04ca 0x18aa027c4ab1549) (w 0x12c055c6150a26 0x486533877c8097 0x17da0fec5011485 0xd844a8420d8816)) (q (w 0x201427e810707c6 0x8b426f824f0a0e 0x30415982c711da 0x3060d884ab14ca) (w 0x1404282890b1049 0x8a63a985dd10a6 0x1d7a127c5130e4d 0xc3a135c80909e6))) (q (q (w 0xca4192800f0022 0x4418983e6858f 0xc26007800b1232 0x199a1b0c1b70565) (w 0x1b7c060842982d6 0xfac14685130c92 0xa4c02580bb0172 0x1d3c16e8abe88ef)) (q (w 0xf9c15f814b109a 0xafc4c785330a06 0x144c3658649094f 0x11dc02580bb0172) (w 0xa4c164888e88ef 0xa4a164c4770d6a 0x2e41f582c90182 0x155c32986a10096)))) (q (q (q (w 0x1a8c55e84770d46 0xf4c50040c188ee 0xc5c1dc83c507ce 0xeb40ba84b90be2) (w 0xfba164c41d08b2 0x18dc35482c90126 0x2adc253857d14fe 0x173c3a986890172)) (q (w 0x9f456285d50b56 0xd84114409388e6 0x5e431b82bf0a66 0x173c04986ad0666) (w 0x30417f827d158a 0x11cc23b86b50d42 0xf4c3f940938096 0x69400040c18a3e))) (q (q (w 0x69647e85ce8003 0x8a604982650519 0x1afc4c286a7127d 0x14cc281851f07ce) (w 0x18444c787bb155a 0x2ec2898649057e 0xa36114804b0172 0xa3435a82e3051d)) (q (w 0x24e04982650452 0xc22114c3d3058d 0x10a436f428d885a 0x1d1c32489671566) (w 0x12c05d80930a26 0x48628e81208177 0xb2605d80930d72 0x253c263840b0519))))))) (q (q (q (q (q (q (w 0x1db4265886911ce 0x1ae428e804b0172 0x1ab2025c0bb0126 0xb24329804b02da) (w 0x84051404b8176 0x2f2010c32b004e 0x5c2c8854f0ade 0x24e02580aa802f)) (q (w 0xf82055c08d0145 0x2c0088313061e 0x14c41c283c3001e 0x2ee206818b08ba) (w 0x132454040bd8126 0x62e29985370a42 0x1ab205ec0bd049d 0x2f604980bd0176))) (q (q (w 0xf8a146c18b0ccd 0xf4c1f042c987a6 0xbd428e89d885c7 0xd860b1862a8667) (w 0x26ba23bc27f0d95 0x22a2253c4c10946 0x173a268c933147a 0x112c0af44f39196)) (q (w 0x112e0478ad302ae 0x153e15c878b111d 0x1e1a2acc5110d8d 0x1444396454f8a9e) (w 0x15ce28886628adf 0x3b4288875714e9 0x1634141869e8b1b 0x15ec430458d8572)))) (q (q (q (w 0x128c54286cf09ee 0x144439a84c108be 0x1ae415c858d0e7a 0x14ac288878c8af7) (w 0x17de28886d88b1b 0x28040f3844112ed 0x265c15c82bd055a 0x180e499878705d6)) (q (w 0xae428887bb0e69 0x1b42301c6030d72 0x59c32446638eb2 0x1a9e35a8667005a) (w 0x1b3e4998a3d0f29 0x1e1c15e82e103b5 0xa5e14b850c83b7 0x7860ef81e105f5))) (q (q (w 0x3c0f38313052d 0x110423080110016 0x14743e2847f132e 0x288429989d9126e) (w 0x24dc499851d0f16 0xc4c06e83e6852f 0xb1c008800b001e 0xafc0c542fb899a)) (q (w 0x27d428f82c6899b 0x93c35646d1929e 0x1cb600880dc849f 0x1cb239ec5130d71) (w 0xe141e183090016 0xafc2be845d0a62 0x140c1f0472d8176 0xf9c05c87ec8e9f))))) (q (q (q (q (w 0xe9e1d384fa8ebf 0xf9a3b6c3b7145a 0x28ea3bec46f125e 0xab6156887f0476) (w 0x1cf23c6c42d10d1 0x69c43547ed8f16 0x13ec1dd85fe9013 0x1a5a412c221044a)) (q (w 0x62c32d46978a22 0x62e007800b0022 0x19ee29585110cf5 0xba418c27b0d95) (w 0x5dc317484d84b6 0x118c29589dd0f1e 0x25ec3dd82b90f16 0x27da429c94f0a06))) (q (q (w 0x26040f3486190fe 0x140429081911432 0x1892473c4af0982 0xf0c22949078a22) (w 0x2406486f09233 0x228c1e9893b026a 0x7940168933144e 0x4d633f8679114e)) (q (w 0x4d451284e30cfd 0x4d633c88a7045a 0x28b2378c17513ad 0x246e33f88a3886e) (w 0x512457c02b115d 0x1b4245dc3e71176 0x1ea2473c94f11ce 0xc4c1f0492f881e)))) (q (q (q (w 0x69c1988560926f 0x24fe20685308ac3 0x254620583b108a5 0x1c324c0c0ad01b9) (w 0xd8432449978ac2 0x131c28188ae86c3 0x1cb639685370a66 0x26ea457c3b7151d)) (q (w 0xc4a17dc2c705f6 0x140c54889af801e 0xbec1f08ab90cda 0x10dc4a142fb858e) (w 0x26ee33c88a69287 0x2a5a4ebc4990ac1 0x24cc35887950892 0x1be42bd866a93b3))) (q (q (w 0x189a2bdc3eb0c06 0x1892301c64702f2 0xb4322828502f2 0x5fc36c46f98d5e) (w 0x1abc01686450df2 0x1be628985110e42 0xf8c08f83d512a5 0x281607483ee93ef)) (q (w 0x27da3c9c7930b19 0xc3a4fbc40f09ae 0x27dc1f480f701e2 0x1dd2512c4d7081e) (w 0xcd23bac2db01da 0x1fc423a8209072e 0xb54077854104ce 0x289219ac41f13b6)))))) (q (q (q (q (q (w 0x177419a4397819a 0x21da3acc7590ea6 0xae44ad47f18642 0x1be443bc68d0f76) (w 0x1eec15c873c944f 0x118c295878f0f16 0x1aa437a8a5e8e7b 0x8ec256831709f6)) (q (w 0xaf42538a930efa 0x14043dd84c10572 0x1bd64a785210a06 0xf9c27d83bb058d) (w 0x18642fa80d30466 0x26ec4e4882302fa 0x144c37a86a3005a 0x140c28f853b09aa))) (q (q (w 0x107c260894f0f76 0x16ac2e785dd0e7a 0x6a29dc51b0baa 0x280200dc0a503f2) (w 0x26b20fcc2b9055a 0x13044a787bb0a02 0x14ec246835f055b 0x57a1afc6f9144e)) (q (w 0xeec2f585e710de 0xf9a29dc39f0736 0x277237ac88504c2 0x1cf63c586b902fe) (w 0x1a24016817f0c69 0x232c3c2486f8a26 0x5fc30a8637134e 0x125c28d85cf030a)))) (q (q (q (w 0x253c28184a70d62 0x144c39e841f0f76 0x9ec30644a790de 0x1eb40c2817f0c72) (w 0x107c28d85cf0bba 0x26ec26e8a888f0b 0xb1c3c2848d03a6 0x129c01686f5063e)) (q (w 0x140c28f85130e7a 0x13044a787bb0a02 0x93a1afc6f906be 0x93e1af86f90b66) (w 0x79a253c78b0df1 0x24d42ff45b38466 0x5ec0bb82cf0a76 0x198441287d30606))) (q (q (w 0x173c2ce85dd05ae 0x139424f851b0bae 0xc7c19482c70e0e 0xac437a8643012e) (w 0x144c356802d0cf2 0x13044a785030a3e 0x93c36b86950df2 0xa9c1af84a70e56)) (q (w 0x179a04bc6f90f76 0x2912127c60d02fa 0x103c1f0435f9392 0x1d3c29944a7863e) (w 0x22f4444814a8a77 0x164e2c989f68df3 0x170a39ec7110f7a 0x8402d83e707aa))))) (q (q (q (q (w 0x23c040807b014e 0x33450e8233126a 0x86326866b0c16 0x841e383bb0611) (w 0x19ac0c38a250c16 0x8632680cd02e6 0xc263298a250d51 0xf4c0938a251175)) (q (w 0x5cc010866b06f6 0xfa2010c64d019a 0x3342c945c3819a 0xc7c20785c28b27) (w 0x1c46388864d0b87 0x112a3a7c5130d51 0x113c04b42338466 0x1ef626f88608f0b))) (q (q (w 0x153e289854f0af5 0x1b8a2bdc285111d 0x27622c6c6630b1a 0xa1c32941218242) (w 0x21be14386b8904b 0x86371817f0041 0x194c0bf802d0c61 0x1e4c35148858cae)) (q (w 0x221427981208f27 0x146c2e7858d0042 0xc22010c5130af6 0x4860bf87b1050e) (w 0x163439e87850f26 0x173c3a980210a26 0x1e02010c57b0a36 0xcbc47843098382)))) (q (q (q (w 0x150407782090e96 0x17dc16a88fd1026 0x17743a987850382 0x842bd851b0b9e) (w 0x29a406189f68413 0xdcc0468321061e 0x5f42fa83cd0ba2 0x1dc25983970c76)) (q (w 0x1d6432b86d30f3e 0x1e1401087750412 0x862bd851b0b9e 0x1e1428981c10f8d) (w 0x1f1a010c0210413 0x7043d144f38a26 0x19742c986308af7 0x18e41cb86c08b1b))) (q (q (w 0x5cc0bf858d0502 0xe5c31d457b8af6 0x1e3a1cbc6d30cae 0x1e122a7c7750a9e) (w 0xa1c561858d8512 0x1cf60bf85938f0a 0x153e29581730a9d 0x287426c83bb0da1)) (q (w 0x193430580cd00e2 0x28ca26cc78b0cd6 0x136416a8513133e 0xa1c2a78593030e) (w 0x173c3a98785095e 0xd4c01084630a36 0xdca104c2090e7a 0xc7c20780770962)))))))) (q (q (q (q (q (q (q (w 0xcd43c5871089b3 0x118c2a7858d072e 0x177401082090e7a 0x175c2cc85cf0ea6) (w 0xed40d640218a36 0x103c26c83c105c6 0x6b631f85e9063e 0x1d4c10480210af5)) (q (w 0x863c2851b0b9e 0x1cda104c7950cad 0x191a19ac4b7071a 0xe5e36d817f121a) (w 0x15c2b589f30aa5 0x21a44bb839680af 0x6402b43978a3a 0xcc448b835506b6))) (q (q (w 0x1d4c2d583970b22 0x61c28d85cf0baa 0x144c1448309104a 0x107408987850382) (w 0x6601084510842 0x6402bc51310dd 0x13cc010841f0f0a 0x1a8a00cc7850382)) (q (w 0x1e1428982890412 0x8260108421083a 0x1e1410485130241 0x15c00c80210842) (w 0x66010841f0f0a 0x195c0bc89670c61 0x8fc2f440218c1e 0x15e1758967060e)))) (q (q (q (w 0x15c31d87cf0d45 0x5b40c1835f0042 0x14ac2898a1f02f2 0x8629c80190f0a) (w 0x5fc30a87cf0c19 0x640108513030a 0x144c14186148043 0x15e00c86190f0a)) (q (w 0x93c515887f1191 0x173a090c4b3099a 0x15c104c51b147e 0x274c1678abe8613) (w 0x1b8c326860b057e 0x175c2cc8309083e 0x15c0bc81830a36 0x13c31340578042))) (q (q (w 0x204c2a083ed08ea 0x1e14317841f05aa 0x173c2ee87530042 0x61400c80570a36) (w 0xc7c1b6402180ae 0x9e43c2404f8962 0x144c30a80210c2e 0x144c35840578032)) (q (w 0xe5e00589ae8613 0x2b2c063804d0b99 0x18e44f686550be6 0x61401087850d76) (w 0x15c0c1816d02f2 0x28ac3a586d2809b 0x146c2e787530566 0x9f431d86570bea))))) (q (q (q (q (w 0x5b40bc81850f0a 0xed602680570306 0x107420f827d117d 0xed413e86da8783) (w 0x643c280930782 0x15c0b681850042 0x1e140268279009a 0x860e087a68033)) (q (w 0x64c30f831f13dd 0xa1c312404d850e 0x123c3c2804d00af 0x1b62026c019092a) (w 0xa0c36943b58506 0xed40c98a15063e 0x6424a848f0f0a 0xfb614186da8783))) (q (q (w 0x189a228c6630b9d 0x144402b4475850e 0x12ce553801880af 0x12de00c84950e9d) (w 0x24bc17183b30db9 0xc7c20784d90512 0x263c1e6817089b3 0x136430c81210b52)) (q (w 0x12dc18f84690a0e 0x130400c848d0612 0x18fa090c7850966 0x180a25bc6d3131e) (w 0x17a226cc6db131e 0x13ce2d4898f079a 0x17d412183cd0849 0x12dc18f84f30cae)))) (q (q (q (w 0x5b40c184d9092a 0x1304090811302f2 0x12343c283eb0966 0xf041f641218032) (w 0x2b0a090c7850242 0x1e1401080930512 0x14441da40218242 0x84089804b14a2)) (q (w 0x252a010c7850242 0xf342e88371007e 0x1bfc300840f00ee 0x1d3a025c48d0e16) (w 0x2b243c281ad0b86 0x12c0bf8309092a 0x1e1400c8185030e 0x11d2025c02107d6))) (q (q (w 0x6143c2804b009a 0xa8c3d6404b8042 0x79426f885f065a 0x1ae431b841f11f6) (w 0x130422f81910a26 0x12343c2888f039e 0x84560817f0032 0x294402b40198096)) (q (w 0x840c2804b0032 0x8b455d40198f0a 0xa0404940219376 0x15e0058312809b) (w 0x1de35884950d51 0x1e1400c804d0095 0x663c2801904f2 0x12e04b80bb120d)))))) (q (q (q (q (q (w 0x283c50188211415 0x86c27e83b70316 0x147c2cd8307059e 0x13615c87bf0462) (w 0x1aec36d85610da5 0x223c4dd804d0d1a 0x12c28d85d70b32 0xa42025c671012e)) (q (w 0x12c04b82ff0176 0x12c2be80968097 0x13600c872e8097 0x48628888af0b45) (w 0x28120c5c0bb0099 0x146c42b867d083a 0x19c40c589070ab2 0x12e026804b096a))) (q (q (w 0x64656480bb012d 0x6b632e85610cc9 0x1df40e7ca39058d 0x21dc0d68ac3057a) (w 0x173c3a9873f0322 0x147c28085370a36 0x14bc281896b03a6 0x25c02587ed0982)) (q (w 0x158430c41919582 0x1a3435d86db0da6 0x14dc0c882b912f6 0x14bc281896b03a6) (w 0x64604b804b0982 0xb1c1e1875f1401 0x88420e876d08b2 0x15942ee87d30f5a)))) (q (q (q (w 0x146c2eb85cf0b3a 0x140c28f8537054e 0x205a0d6c4c10a5e 0x6b45604281862e) (w 0x140c4b581d30fda 0x25c02584c10a5e 0x8843b641ad8322 0x146c2eb859d0fa6)) (q (w 0xa8e19888168513 0x1a2c36486c10c2e 0x146c2ea85ab0512 0x25ec37a8317058e) (w 0x74c0c881ad10a6 0xa9c281851f12d6 0x130404b85370a5e 0x144c0fc404b8096))) (q (q (w 0x1df419282c7076e 0x14043dd84c1057a 0x6464a7851f0a06 0xcc402a89150ebd) (w 0x140c0c886d30d46 0x2b244ad888f129e 0x175c2ea85650b56 0x74c04b80bb0a36)) (q (w 0x7e613b85f6835b 0xa02144c04b035a 0x1b4c30c86f50662 0x253c43b82b90a06) (w 0x16ac14484c10f76 0x6b413d851b0baa 0x223a0d6c1d30096 0x25c0d686db0322))))) (q (q (q (q (w 0x12c0d686db04ee 0x19440e7875e8323 0x253c28f85030d12 0xa8c51c865c835b) (w 0x253c28f8317058e 0x7ce0f9877c839f 0xb1c0e78a390cc9 0xb5c0d68ac903e6)) (q (w 0x1fb428085030a3e 0x223c26087bb129e 0x17542b285dd0b56 0x2ec28d85d70b9e) (w 0x6b60c881d3012e 0x12c0d6827b120d 0x15542ad82d08503 0xcd40c78319072a))) (q (q (w 0x63e1c381a910d6 0x63c0d4c1770c89 0x15407182a311a2 0x175c2c0830b0662) (w 0x173c2ee85bd0ea6 0x38e28d85d50b56 0x38c0c7c5110e11 0x1a5c140867b0ade)) (q (w 0x6b401681910032 0x82c27d40e383a6 0x26ec176898d09ca 0xa0633c865112c6) (w 0x191a144ca390c1d 0xa0414481cf02ee 0xb5c19482c7076e 0x214c281851f0dea)))) (q (q (q (w 0x38c26087bb129e 0x173c2ea85dd0b56 0x6b4016827b0a36 0x25c02581d30322) (w 0xc7c25684f481c7 0x7e444741918982 0x102c1e481910096 0x6b61f5809701c6)) (q (w 0x15ca0e7c40b1371 0x241c33d81210aae 0x6b4447827b039e 0x38c20583c90322) (w 0x641f5804b012e 0x25e2e9851a8097 0x206a071c0d10dd1 0xe41b4412187a6))) (q (q (w 0x41c13a419186e6 0x14441da86ae835b 0x4d20e7c04b0a26 0x62c48341359236) (w 0x4d609a888e8503 0x14f2144c0db0bb5 0x3a416a88c713be 0x173c2ee85d70b32)) (q (w 0xecc1df800a8547 0x12c09a804c85a3 0x1b1c13c888c826b 0x146c09a82a30a22) (w 0x4d60e782810096 0x4d43d7857d0e15 0x239c02541358032 0x231c28d4135826a))))))) (q (q (q (q (q (q (w 0x239c09a856e839f 0x1141a6404b8096 0x275209ac483090a 0x107437842a385aa) (w 0x2b1a16bc63b0fae 0x275416782d70572 0x26ec016851b0b9e 0x1340c5890701d2)) (q (w 0x7e42ac418b911e 0x6a20c5c88f0316 0xb40c582810a22 0x6ec0d6418b911e) (w 0x6b60f289ba8353 0x122443d825b03b1 0x8450c84df076e 0x205425585331376))) (q (q (w 0x229a010c679035a 0x12ac0108501146a 0xfac33c81ad102a 0x18f4447804d0096) (w 0x86026857d0316 0x11ba026c46704c5 0x6405e418b8652 0x2a1c51a40198096)) (q (w 0xac422f84a30982 0x6600c80210096 0x1eea025c19b0315 0x2ac400cc0210032) (w 0x2f600c8aae8043 0x1a9a0c5c5a506b1 0x7e612a80190d9e 0x7e43a387e71061)))) (q (q (q (w 0x1c9c31582850dbe 0x64010869b0662 0xa060bc864883f3 0xb400c82b18e4e) (w 0x1ce20fcc1f90042 0x1c320fcc1f90032 0x18aa0fcc1f90032 0x640fc82d78176)) (q (w 0xc260bb86de83f3 0x7e44cb86cb04ee 0x124c010802d0c92 0x6439c869b0e62) (w 0xa140bc862a83f3 0xc2e00c802d0c92 0x1924185817f0dbd 0x1c9c0108019005a))) (q (q (w 0xc2431540218032 0x24c00c802d0c92 0xc2601081f90176 0xa343a387770d95) (w 0xc2453c82b904ee 0x840fc80bb0126 0xb6429f40218032 0xf4420183f8851b)) (q (w 0xc2e26e88808613 0xf8218cc2c70fdd 0x79a071c3e901c6 0x1140de4335847a) (w 0xe121b8c4850906 0x1b521c3c4530792 0x248c1ad43958032 0xed628986aa86b7))))) (q (q (q (q (w 0x17aa17ec21b05f9 0x17d21e0c18102d6 0xfb61e0865702d2 0xa62212c04504e9) (w 0x235c0f342998a3e 0xaf4480446785ba 0x10041a7846708eb 0x340588133016a)) (q (w 0x1bf41eb837f0532 0x2d621583870812 0x4ce047823914e5 0x26c3ae826b04e9) (w 0x100401f834f0266 0x4c4172810b02be 0xc1a04dc3d706fe 0x4ac11d84c905ba))) (q (q (w 0x26c05a82bf131e 0x11641c384090dfa 0x144c38d409b8856 0x1efc095c6ab016b) (w 0x7e204dc09b0a3e 0x44c049840b129e 0x70404d851f0f7e 0x19cc1b086668263)) (q (w 0x1a6a098c1130262 0x6416b813104fa 0x26e28f89930136 0x9dc049857d03f1) (w 0xb1a098c94f04fa 0x14b43be83050eda 0x140413e809b057a 0x4c43dd850304ee)))) (q (q (q (w 0x102c29887f48267 0x9dc049801903f2 0x4c613e81310266 0xc3a099c3a10a99) (w 0x244447b88eb1092 0x100c3f785710e5a 0x9dc095809b07a2 0x10c417d412b8262)) (q (w 0xf4420185711096 0xf644da41f98e36 0x15c417d84310612 0x7e2135c3d10806) (w 0x4ac04d826b076a 0x1a4204dc13104ee 0x26a095c5ef03aa 0x127438a409b84fe))) (q (q (w 0x122a098c6930e36 0xc3c3f741f98a0e 0x9f6215838684d7 0xc3a14cc8970a5d) (w 0x222a15ec10d020a 0x294a16bc9eb008a 0x3644b642e58956 0x80e1018266860b)) (q (w 0x99e188831307f1 0x16ec2ec8a510b41 0x143c33a8495093e 0x4421b0c5130a36) (w 0x10f4500437f815a 0x6435543878886 0xf66260895e876b 0xd3a1fcc5130df5)))))) (q (q (q (q (q (w 0x16fc2f1434f8732 0xb6616c853c88cf 0x115a249c43310b5 0x42c40744b38856) (w 0x25621c8094896f 0x266a26cc4311335 0x143c31644e58856 0xc5227ac01909e7)) (q (w 0xfec4cd80f50fb2 0xc2a18ac507080e 0x7dc2ca430b868a 0x28a0f5c1df03d6) (w 0x2820fbc0910776 0x9d21a2c0a9073e 0x20e40d881e7053e 0x6c608288ed04a2))) (q (q (w 0x240a128c50f0e91 0x141405b439f80aa 0x12f61ea84bc816f 0xf341a1805f06d9) (w 0x14b624f89208a57 0xb2e0a282cb0295 0x273229ec42b0b6d 0x82c4f4454d8652)) (q (w 0x153e04687df0896 0x2a2a9c50f0d69 0xfa219cc8eb0672 0x3d433a4555864a) (w 0xce41fe40f581fa 0x156e00380dc8ab3 0x220a2b0c50f0d6d 0x1bac29f4565888e)))) (q (q (q (w 0x15ae0938a008a7f 0x7422b7c41f1505 0x1162418485008a 0x2a120e8c3b50ac1) (w 0x38a2b9c23110fe 0x1054286457b880e 0xf8c05680af07f6 0x27e2057c45f07a2)) (q (w 0x163616384158986 0x19d4057830b1402 0x117c34481b3032a 0x12343548077093e) (w 0x106a2c8c88f0c36 0xb1c21f812f016e 0x158205bc3d107be 0xb94297412f93fa))) (q (q (w 0x126c28786b70efe 0x127c344848d141a 0x224403b845f0d52 0x29ea03bc591080a) (w 0x40c05b425384a6 0x2dc3ad8652816f 0x118c20186ad025e 0x94c35c830b08e6)) (q (w 0x146c2e785dd07a2 0x65433a81b10d42 0x117c2518a0d0366 0xb1c09741b180ee) (w 0x11cc23181b1015e 0x6cc0ca86750616 0x1ada0cac45f0946 0xb1c1f241b191ce))))) (q (q (q (q (w 0xf4420380c3015e 0x94e287877e8367 0x128c22f8463097e 0x5b432942e5832a) (w 0x2dc20dc6ad07bf 0x11a416380af0806 0xc2c22f82e5098a 0x163c1ac40af8946)) (q (w 0x17542c085ab0392 0xcb402a851b0bae 0x23344f581a10d52 0x11cc23186b913f6) (w 0x4ba05bc4a308be 0x1612097c47308c6 0xb642b681e9040a 0xcdc0e581c90d42))) (q (q (w 0xe4c0d081bb09aa 0xd6425c88710906 0x1aa4018834b00aa 0xc5c194831f0cea) (w 0x16042ee85ab025e 0x146c2eb85cf0baa 0x117c23983eb0d66 0x1a2405b80af0946)) (q (w 0xe0a018c077032a 0xb1c07a81b3124a 0x15ea057c3d10652 0x101c05740b78946) (w 0x6540188615016e 0x94a018c4a30616 0xe1c1fd40af88c6 0x11ac0f584be816f)))) (q (q (q (w 0x2dc0578031062a 0xc94203832901ea 0x59c3d840af87a2 0x2de356865307c6) (w 0x101c057842b087e 0x106a057c2c707a2 0xd62097c42b087e 0x146c2ea85ab127a)) (q (w 0xc5c03b83d102cf 0x4bc18f86a900aa 0x2bc30a82c70d12 0x18dc44e8560825f) (w 0x1ab40b681790ca6 0x1854163812f0806 0xd9c35040af815e 0xf7a097c0df057a))) (q (q (w 0xcb409788f9088a 0x17542cc85ab06b2 0x1ab402a851b0bae 0x1dc20384030c2a) (w 0xca418b80310d62 0x2bc344831f0d52 0x65605c83e2825f 0x59c21884450835)) (q (w 0xc5c03b83d100aa 0x2bc344831f0d52 0x3d44cc4167825e 0x2bc09781670c2a) (w 0x6c2057c32907a2 0x1002057c0af0a1e 0xb5c1a6412f8216 0x13144fc416793d6)))))))))) (q (q (q (q (q (w 0x10fc2228a008363 0x7ae08186748367 0x94e35a861b0769 0x6e117808f0035) (w 0x1faa117c06f12a5 0x223a15ec4e10886 0xc2a129c6b504a6 0x16c05542d98946)) (q (w 0x146c45c85ce85cb 0x94c2a986b68617 0x101c37242538d52 0x6cc05b40f581ea) (w 0xf8416383250856 0x2de1e88407111e 0x69c34484af015d 0xc4358807708f6))) (q (q (w 0x1a841968097111e 0xf8405b821d07fe 0x1dc07a840707a2 0x3d420383d11332) (w 0x35c47f40318d6a 0x2be08481ea812f 0xf441f08325111d 0x1fcc50040b78d6a)) (q (w 0x4241ff89b1068e 0x25c0b686530366 0x185405b87c107a2 0x342ad40f58062) (w 0x8760bc863683d7 0x3d6018861501ea 0xc5621584311401 0x16ac1ae80511491)))) (q (q (q (w 0x114c1d6851b0baa 0xc5412983e1062e 0x1dc05b80f50d5a 0xc430a83d10d6a) (w 0x11c50d8158816f 0x11e084808d046a 0xaac04782e702bd 0x233c3b181850d46)) (q (w 0x100c35680310c2a 0x28207ac097016e 0x1a8c0a2823f029e 0x3d4057818500f6) (w 0x100c35680310c2a 0x11e0238097016e 0x23542f8816d0ca6 0xd54196835d0092))) (q (q (w 0x17542d584b90d12 0x1dc20186ad0a36 0x1aa401886150d6a 0x185410e80b7080a) (w 0x2dc20186ad0062 0xc40bc861481eb 0x8d605b84030d5a 0x56207ac8db01e9)) (q (w 0x42404683470ad6 0x17c407a8097008e 0x1014354804900a2 0xc430a816d0ca6) (w 0x18dc05b84030d5a 0xd6c08a4047846a 0x101435483d1008e 0x17542d585d70aea))))) (q (q (w 0xc430a80770a36 0x452023c0b70d6a 0x1a2402a88d11246 0xc430a83d1008e) (w 0x175c2ba84050d52 0x1dc28d85d50b56 0x28a023c0b70d6a 0x2bc08a807b0092)) (w 0x5181be 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338775222962880103470760982626308),(1,1400689310483095607),(2,119305065381912),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,1033125766064871907334),(12,16979533911),(13,515044718680813029445344657553),(16,1139536063473451095),(21,14497235077),(22,16980025501),(24,118209580834868),(34,8781695141208057626801),(35,67103316007396899702603796),(37,1062975421308903557),(38,71637304308265030409142420),(39,8449545644995675234440),(40,3122397005193418364742437459249067892117020692),(43,8043730788922128744582),(44,13909313428480787251208),(49,76169742915970285777748092),(59,968372884052189236),(73,1139537711398584407),(74,8301967165713808564359),(75,810734254589788212),(77,139103321989303),(85,7674561686727914750087),(87,7932910687049342812212),(90,14362001461),(91,118761685680180),(93,16980385945),(94,139103522447413),(95,8228216236355917185054),(96,1139532766213562525),(99,103364764606611),(103,125908175888532),(112,1396149973036507155),(113,70126147119319534840119449),(115,105561170124825),(144,140202430685341),(149,7379454317793766481929),(151,8191322758108935544991),(152,1026938374059794518),(153,8228220748757074518149),(154,71939646596776410226475208),(156,1004404982089474194),(168,8227964015537009361036),(179,9408879935014238273736),(183,684626312559845400),(184,86871888756833),(196,1148545462221480112),(197,15200585531234789654536),(199,125357748330568),(200,8560262142083443753095),(202,14497234965),(210,1697926882869567510),(212,8523251546600273862791),(213,10847144907794660253702),(214,16980074677),(216,127008962543789),(217,8228216242956611608628),(226,16845930644),(230,100615985537171),(231,4464580488032411901977),(232,117659824758836),(233,1035937876733272169),(234,900803498021822473),(237,17114833089),(238,32038895664264827462058000),(240,864796144030818462),(241,8781695134059420057773),(243,12483674284),(245,810733705035423879),(248,105015844151468),(249,584376917884746612275928268968),(251,932332543772033160),(252,1071983719068778662),(254,115461677083684206663426110),(257,1396149973036703791),(258,210015244132399),(259,1648378493358686257),(260,4464580491881843449881),(262,125909182521492),(270,810733701343641625),(271,71937838568131166416920721),(275,1396185707433091110),(276,125908243038405),(279,950370032562618505),(281,5152286701149666038393783142457480),(282,118209580007453),(284,106115355779217),(285,12953534641),(295,702645114417979416),(296,139654889193593),(307,8191327264453851922564),(309,1013428123457339524),(311,31133049917342388060495894),(318,1139534415481471191),(320,85769960824857),(324,6678405983749633261592),(326,1720444882952609847),(331,17114833055),(332,9335115469570778382486),(336,124258908332187),(337,15237582609869884022809),(338,1022421581635739802),(340,106115557138606),(341,106115557081245),(342,1139538264443068584),(344,123155772276761),(345,16979968157),(350,140204712845519),(355,125908712800453),(356,14698610836),(357,76169410996188443938291852),(358,1135011022027219100),(360,119860794826885),(363,140203236565127),(364,127008962699471),(366,106115691372716),(367,106115691282591),(368,140200686117036),(369,14698610884),(370,7674561691126296838279),(374,105015642783903),(376,140200551743647),(381,76473007681314534123274392),(382,9372022455321329352886),(386,123709488013469),(388,123709958054086),(389,572023680109625406),(390,14496727187),(391,108311694327940),(392,109411205955716),(393,116008275722372),(396,1031448024357462222),(401,8560320698774204096645),(405,1026932878649892996),(407,1540300897388191817),(409,140204712648887),(410,102266461077649),(412,981902929958609095),(418,932341889620869256),(422,963883583378350214),(423,1035942826683719814),(424,9408965503956914069638),(431,1139514613868953628),(432,113647476310160123131535433),(435,1396172513025007638),(440,71939646596776408078729384),(442,631418941572030871145016451222),(444,112709740839044),(446,113809252466820),(447,7895918115861831000198),(448,9408974512256620175567),(449,120406322233476),(450,139102919524552),(454,13208364209366677250121),(458,1139528366354800704),(459,981900731069595794),(462,1076480171736399992),(463,732891939128613175295111102489),(467,1062972121566273712),(468,72241841050086835198615702),(480,86871082803225),(485,15237582615368918556697),(492,139103724937380),(495,810734800855269401),(502,105563720646681),(508,80273342496821),(522,127008962617540),(530,7342659925882862485639),(531,9408965508355497320620),(532,86869472190489),(549,42207532655818064223487422192606650504),(552,1697904892637011999),(560,15436906723),(563,197370860912734),(570,16980123821),(571,106113140719670),(572,4058752127205888016406),(574,1076488417469587590),(575,140204712976574),(584,84628017435285879810891796),(585,140202833797270),(595,125908175888537),(601,123709756735703),(603,67103315912816914783772817),(605,1144045712428351662),(606,118760410620051),(613,1148557008301654164),(614,139101174227101),(615,9408979025751919280321),(616,1148557006153703544),(617,1135037413527748780),(619,13490135173),(620,8302007728900404797575),(626,8302021240249378291847),(629,140204712779966),(631,1013428127551529110),(633,138548666638360),(634,83571004596248),(660,1144052860663316666),(661,8560329692229227651207),(662,89464975092337560468619289),(664,15101264079),(669,139102718034108),(670,1013430327178879126),(671,572008833883758614),(678,69217054412140212074381445),(679,42207532655818064186521871503011676295),(680,11437553313091718209561),(681,12080619572),(682,125908578574484),(683,572004985794191385),(684,65894427130826514845212822),(686,7748447747163028619411),(687,4685909891719199383574),(689,188570405363750),(690,1148536115432775837),(691,1860034478551121945),(692,945866434814353541),(693,62267206792470830632886324),(695,4685909891718998056985),(696,15101255813),(697,139103590424753),(698,3547417),(699,125908242997412),(700,3350823),(702,1843401),(703,257515709381291302889053274120),(704,3547433),(705,5608377720133963186200),(707,1652879341253935148),(708,127008492937417),(710,1040457422635385037),(716,3547447),(717,1139538264174731440),(718,3547457),(719,846767450192248965),(720,756685010740740136),(723,3449161),(725,3514697),(726,900800198816596040),(727,207264250781766),(728,1148548761762881695),(729,102266461061265),(730,1044961022799618244),(732,864771401797632064),(733,1134987379439861884),(734,3383655),(738,963850593599782998),(739,8523409190730717511876),(740,38387195238940657437827097),(741,140202833805519),(742,819735405523927094),(749,684627416702812184),(750,3383679),(751,123709488136340),(758,123709958062225),(759,756683907134595081),(764,657604719426961424),(765,15101141137),(770,981897982155816976),(776,139101979811997),(781,15369691337),(782,1008886589873487968),(788,981897982155882520),(793,125907571515539),(798,1026930677478531177),(807,125909182521480),(812,125907571744921),(813,711649014467035166),(822,125908578181253),(823,972877035583094916),(826,810728206269186100),(827,106115019227160),(830,15101313225),(831,139653278580857),(832,1540287703248609302),(833,109413554888838),(834,945866436022542470),(835,16913301628),(839,1031443075883933832),(843,125355600846888),(844,8486511172590022500448),(862,14429888665),(863,119860593524856),(872,139103590531241),(883,238048428613654),(884,70126147096801536703266948),(886,81373659447428),(887,1071984270032773325),(889,1148541615004549255),(891,1040457421158785193),(892,68916151262439593802440852),(893,80273342496888),(895,8486529178192438960152),(896,125907236135081),(897,77078356052838589461323934),(908,981902380337037398),(914,1008926177124515936),(919,125359358943328),(929,13909417045358889328681),(933,1540287703718486089),(934,1720444882952577055),(936,9408812373322977894601),(937,3383639),(938,180875971715142),(939,31133308234815862091358230),(944,140203706269907),(946,8043492071200085131404),(947,16846094484),(948,139104060375188),(949,138553766936697),(951,140202162249881),(952,6936791010669057171596),(953,689133764974657566),(955,69824827285535),(956,118210654806169),(957,972892981723308165),(961,119305065267224),(963,17114833084),(964,118761350144153),(965,17114833125),(966,1148555359436939483),(968,84120693112872),(971,1148544913472061599),(972,119307280056392),(973,76171550976138523995766814),(974,15302656096),(976,8707894651363880632489),(978,127008023060630),(980,118761350340809),(981,138553498476640),(982,1720444882952658999),(985,118761014763668),(986,118757189009540),(987,923341289315082394),(988,84122639728692),(989,16980418748),(990,139104261824705),(991,139104999710901),(992,14497276052),(993,138552827387990),(994,140204712902846),(996,16980222140),(997,15101313229),(998,16913301625),(1000,140200551833772),(1001,11806488200064943972400),(1002,1148541614534819999),(1003,227055460081686),(1005,125354527137816),(1006,1396185707835744294),(1008,1044961022799585444),(1009,1017933926403367090),(1010,86871619936321),(1012,8781695141208258961583),(1015,15101255876),(1016,115462211281029),(1017,9224371956382669463709),(1019,1126024165750956215),(1020,3514711),(1021,2810167),(1022,572008834085085222),(1023,1139534965237235890),(1024,8191070527389791600788),(1025,130857454665901),(1026,15235317908),(1027,140204578291884),(1028,108202661339699891323461673),(1029,1071984268556165296),(1030,106115489980583),(1031,67102135271649454511538321),(1032,1017933926738911410),(1033,207262103035942),(1036,103915996954781),(1038,1139538264443338916),(1039,716156463525953656),(1041,105563586043929),(1043,1148548761561579679),(1044,7895855029175781105673),(1045,15101264017),(1046,140204713033918),(1047,1044961022799282309),(1049,7674638263315883761806),(1050,936843839980814476),(1051,125908578107525),(1053,6567757048903082606739),(1054,1148557008301383839),(1055,89464347903039054343880729),(1056,986391683158745236),(1057,122060287959190),(1058,936844940431990920),(1059,963857191877664901),(1060,972895730301067411),(1062,59244338845609597581983877),(1063,110508972441625),(1064,123709555400911),(1066,9372081014208897974367),(1068,9408654724793481027741),(1069,123709958054038),(1070,846779544954445972),(1072,16980123822),(1073,972892981387763865),(1074,140203706310846),(1075,9408911461310067622054),(1076,140204511650014),(1078,8302021240249378193558),(1080,127008962560166),(1081,8191340761509711290518),(1082,1026920227353051161),(1084,140203236270257),(1086,1044961022799618249),(1087,139101174472878),(1091,140202632118431),(1093,140203236565158),(1097,125908511432852),(1098,860283745827127432),(1100,9372080983420290474079),(1101,1071984270166999175),(1103,1396220894757969961),(1104,89464975227449398050234376),(1105,17114603727),(1106,9408843898520101027960),(1108,1148557008100139167),(1109,118761350144157),(1110,1004420928095117432),(1111,123709555335327),(1112,968361341193584760),(1113,1148524020469465247),(1114,4685909891719199383577),(1115,1396149973036556313),(1118,8412661163497084067997),(1120,869298644079050780),(1121,9298163434072474353694),(1122,1148545463832150192),(1125,1860043277261791305),(1127,14430011540),(1129,108312969494662),(1131,8523251546600273993878),(1132,1148555359436914878),(1134,9297974246605583335548),(1135,19932323944),(1136,1031443076018151572),(1137,118210654806173),(1138,7932955736241568268447),(1139,16980418729),(1140,932341890560434316),(1142,1044962122311065775),(1143,810717210481557556),(1145,125358687854678),(1146,15301845112),(1147,7969961829224622252167),(1148,122060220711062),(1149,1139540459775164573),(1154,16912416869),(1155,125354527105048),(1156,106115624304785),(1157,210022760964190),(1159,118211594526921),(1161,4685909874125201203225),(1164,123709958062285),(1166,9408911461862038290630),(1167,12102005474083973177412),(1171,564557484106178380711255556244),(1172,936844939492442252),(1173,38387859353261304466300969),(1174,1035941177416278159),(1176,923341288241266833),(1177,17114833101),(1178,936844940431990924),(1179,972885281450541188),(1180,7895918079571503816727),(1181,1148541614736162970),(1183,15101190297),(1184,12101960372664677203976),(1185,1148557008704381135),(1186,936845489248256133),(1187,1148538315999994054),(1188,981886983952621719),(1190,1035950524204638342),(1191,16980590821),(1192,123709957988553),(1194,140202833338513),(1195,7674638263315883761800),(1196,14698446996),(1198,1044961022799421613),(1200,450660955346230907172350394502),(1202,12618036868861838041110),(1203,140204712665245),(1204,1044961022799356068),(1205,125909182595273),(1206,15101255828),(1207,1035925232349929606),(1208,440756830163169145189180882972),(1209,1540278906014588953),(1210,1126026915805282482),(1211,140202632143007),(1212,9408663734191356371094),(1213,123709152469145),(1214,9408654726441876037777),(1215,140201759989950),(1216,6641530511650326749316),(1217,15101313169),(1218,127008761307337),(1219,923324245609709713),(1220,1148548761964372158),(1221,140202833731774),(1224,9408879933364501004454),(1225,139104999710877),(1226,1148548761964232863),(1229,999917878962176135),(1230,15101264077),(1232,1139541011276013700),(1233,4685936917165254303785),(1234,14093884482798926438455),(1236,14429692057),(1237,8560262141533687939208),(1241,869294244422172820),(1243,70126220906302428560302276),(1245,16980025518),(1246,139102718140621),(1247,11437553330685716389913),(1248,7674768869354344947848),(1249,923334691171475592),(1250,139103590326429),(1251,1148544913673478303),(1253,99516138307731),(1254,59243416400319521383055493),(1255,1013429776953188487),(1256,1148557005885464733),(1258,1860034479021023257),(1259,3800421132487614603289),(1261,1540300898059345942),(1264,7121127828872801714200),(1265,8560329705973257527431),(1266,1135006620221620248),(1267,8449581677641186459844),(1268,59847953106111429574983815),(1269,140203236565190),(1271,1139536613296603300),(1272,1035923583082487951),(1274,139103590449321),(1276,129757876101316),(1279,9297875169613139968124),(1280,981897982156111924),(1283,1135026966690889852),(1284,9298172442926567202940),(1287,981897982156013608),(1288,314467903397401870129397424169),(1289,702640711069302809),(1291,6494042131301458346120),(1294,9334836215053907296401),(1296,17114833069),(1297,6678405983748827086872),(1300,8264965591174996852832),(1302,15101313231),(1303,106115624304826),(1304,824246153117728888),(1306,1044962122311000230),(1307,1013432525396369528),(1308,15101190303),(1312,125907840344228),(1315,8781695123062088728678),(1317,140204713132254),(1318,1148557007630278815),(1319,1148541615004549240),(1322,5866771765802279403640),(1323,1013428677441216632),(1324,6752310067929776644246),(1325,8560226109437797523465),(1326,986375740105851020),(1328,70125372315538792245166215),(1329,139104060465340),(1333,8560329705972452130982),(1334,837764099362381959),(1336,711634717661126679),(1339,8412724196295184293984),(1340,140204712976577),(1342,8412471985919958523928),(1349,1008892084880941081),(1350,8191178622027521245326),(1356,8523220018653901873302),(1357,5645361291824506896504),(1358,85772108308545),(1359,123709957988497),(1360,1013424279059161208),(1364,65894058146376852752597022),(1365,124809201172684),(1366,16980402364),(1367,15301804085),(1370,1044961022799708293),(1372,14496800915),(1382,8191286718314182787217),(1383,8301967182756440096913),(1384,127008962584740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733471,get4 s2733471 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733471 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251407ac9350669 0x4941a3867500f6 0x1440ac84010246 0xc430a83d10122) (w 0x1dc28d85d70aea 0x1440ac42538d6a 0x79c03f8a5c80a3 0x144046808f012e)) (q (w 0x280409387f30a4e 0xc430a83d104a6 0x1dc28d85d70aea 0xebc2f883ad0d6a) (w 0x1aa420186ad008e 0x185410e80b7080a 0x2dc20186ad0062 0x1ab4018861507be))) (q (q (w 0x2802023c0b70806 0x18dc03d8a5d068a 0x1a405c823f02f2 0x11c0b68653015e) (w 0x185405b84030d5a 0x69428d40518062 0x9b40708000834b 0x49411c88e88003)) (q (w 0x24400082cf02ba 0x18dc03d8a5d1402 0x17c4028868902f2 0x540d286a30306) (w 0x194c09780af0d42 0x1a9406f83f702da 0x2e4018861507a2 0x11c28d85d70b32)))) (q (q (q (w 0x1ad403b84030d5a 0x2442b54001816e 0x52a00ac15f02b6 0x5416f807f0576) (w 0x5e435186530c6e 0x60c2f8818502da 0x11c05c80310c2a 0x405b84030d5a)) (q (w 0x561e380a48003 0x4941558239011e 0x5140a586a30ca6 0x11e040818502da) (w 0x1ab401883df0c29 0x292028c0b70806 0x56409283c701ea 0x1de0408109011a))) (q (q (w 0x185403b8097008d 0x2dc20186ad0062 0x14400082350c6e 0x40c185f08003) (w 0x100c35680310c2a 0x5b430a4001816e 0xc405b84030d5a 0x1a8c3088636808f)) (q (w 0x143c0c281790d6e 0x100c35680310c2a 0x194c0d980b70d6a 0x1d92000c001008e) (w 0x1b9c2eb40098012 0x147452540318a36 0x14614e81f0808f 0x1de14a81ed03e1))))) (q (q (q (q (w 0x45204bc49f0a35 0x1f41c840af8256 0xd0c4f140b7864e 0x129422f895c81c3) (w 0x79c1ed87e281eb 0x4564c288ed140e 0x452095c2730ab9 0xc8c2dd82490986)) (q (w 0x3d4252845f01c2 0x1fa410d827481eb 0x21f41a64115836e 0x9d41d181050022) (w 0x149c0068487090a 0x9241ea850d053e 0x32409541a588be 0x117c1ea82a1034a))) (q (q (w 0x6dc4ae81e68257 0x25a20d2c12b08be 0x2b408a81e704be 0x45622f812b0492) (w 0x66423581fb04c5 0x4ac0d2811514d6 0x1bea08ac24908be 0x6962dd812b8a1e)) (q (w 0xf4c16385b5001d 0x10c13a829f0a1a 0x79c1248481069a 0x137422f88ed12ba) (w 0x6ec0cd81a48367 0x11b4417830e834b 0x6dc26081a4836f 0x4540d984870376)))) (q (q (q (w 0x6dc469846908be 0x117c0d984870376 0x66c0db41a5822a 0x121424181bb0622) (w 0x3d20d9c11508be 0xc7c23484c10256 0x6cc0d280e10646 0x113207ac11508be)) (q (w 0xdf44f5810b0b8e 0x1e9420285890706 0x384191833f063e 0x38607a811508be) (w 0x1bec24f805906c1 0x21c42ed81a100aa 0x168418885ad0ef2 0x6340c9819b11a6))) (q (q (w 0x117c07a8115036e 0xd2c4f1405981c2 0x16622f80f500b2 0x162070c3d70ffd) (w 0xb0c13140598946 0x5ac31840f58332 0x6961638468822b 0xdf20d9c5170e89)) (q (w 0xa220dbc0c301a2 0xc7c0d841bb8192 0x7b621989828363 0xb5410382030b0d) (w 0x6ee06981ba83e3 0x13920fdc40b0f51 0x12a4295420387ae 0x35e06b854c840f)))))) (q (q (q (q (q (w 0x2ba10ec499073d 0x36437c40af8226 0x28c107809c846b 0x125439d409d8152) (w 0x123c39942398e1e 0xa8c3a4423f8e76 0x9b618e841484a7 0x1a72144c5230f19)) (q (w 0x121214ac733093a 0xa7e28088070416 0xa86387849f0d39 0x115a151c4331335) (w 0xf3c49442bb886a 0xb9e00c869c8587 0x1f32188c3290bbd 0x66c2bb43159126))) (q (q (w 0xc7c25e85bb0ef6 0xcde1e9896a866b 0xcd419fc5130d6d 0x1d14205864f0072) (w 0x279a19ac7450f9a 0x1a1c18f83371412 0x182219ac40b066a 0x61437043458306)) (q (w 0xf6c078855c868f 0x79c50385bb024a 0x32c0478091011a 0x7c21a5c08100fe) (w 0x10fc38e8743065e 0xf341dd870f140e 0x1d4c2eb85990e82 0x173c2ee828d0446)))) (q (q (q (w 0x1d242a08845083a 0xb3c17c841d0606 0x4fc04081571002 0x173c2ee85d70b3a) (w 0x16ba0f8c08f054e 0x16ec38e89e9065a 0x1f4c091841d1186 0x884105815702be)) (q (w 0x23c0f880a1112a 0x175c2ce82a71032 0x7c633480cb13fe 0x88e1c4814b109a) (w 0x55a146c3bb140d 0xa34093814300ee 0xbfc34e828b0446 0x19a405180a104ca))) (q (q (w 0x32e065833e80ef 0x1de06580770a35 0xcfc065c8190295 0x18a111c669011e) (w 0x11042a4406380de 0x61c304406f8a46 0x19c02d85ba851b 0xf5406480ce865f)) (q (w 0x2b4403585bb033a 0xa5418f82070362 0x1a7424b873b0542 0xc7c3418958867f) (w 0x67401480ce86b7 0xcec50383d306b6 0x9b4103833f06da 0x1234568831f0362))))) (q (q (q (q (w 0xf3424b873b052a 0x23820d8c69d0542 0x281c2dd83d30052 0xdcc1b783b30686) (w 0x2b44207863300c6 0x1ca2014c26d063e 0x6c430483c90306 0x125c39d80290c5a)) (q (w 0x123414a82a10d3a 0x18b40d88344840f 0x1a7424b873b0052 0xa624682950542) (w 0xcdc20589b7140d 0x9b410380290e52 0xa8414a848d063e 0xa634e84970e76))) (q (q (w 0x6c601484510a35 0x1f32103c3d312f5 0x1d1420680d30aaa 0x9b42988a0684db) (w 0x9b6394840d040e 0x27940d886bd0e39 0xa1437082870226 0xcb44c842958e8a)) (q (w 0x141c1e983f1140e 0x2584404873b0f12 0xc9c19480270e66 0x1d240c3860907d2) (w 0x27fc07d871d13b6 0x34c06f80f7022e 0x1d4c08989e504f6 0x1a7404b85cf0b7a)))) (q (q (q (w 0x9b414286e1050e 0x1c3c14a86690e8a 0xc34197828c804f 0x1b840698027023e) (w 0x18a013c26d050a 0x9c069811f061a 0xcb4168836a80c7 0xf4c2e7875307e2)) (q (w 0xc842b4871d0a36 0x37c08b89ff01f6 0x1d14143802900c6 0xc5438e4063804e) (w 0x9c03186690362 0x279414286e10e8a 0x9e0698113050e 0x18e014822300ed))) (q (q (w 0x29c109839913d1 0x1440f38a070b76 0x57c14e81270246 0x1ec03f834b02b2) (w 0x182432580630102 0x464069818702fe 0x1b840d88669023a 0x101c38e811313ca)) (q (w 0x1d14143826d050a 0x5540a34051804e 0x79c224854e80ef 0x48c0928a070b76) (w 0x7c403b8157082e 0x20403d807f0696 0x5fc304864b00c6 0x46422780d3030e))))))) (q (q (q (q (q (q (w 0x1b840d88669023a 0x101c38e811313ca 0x1c3c1368285012e 0x1d14143869d081e) (w 0x1d32013c051004e 0x1463a486691132 0x1f52031c5110e35 0xc9c1f440778792)) (q (w 0x46611e85b2822f 0x1ad208fc07f1069 0x1444477415583a2 0x6000815482b3) (w 0x13a0aac3d5019d 0x292027c3cd00ea 0x154c0ac40758102 0x173a000c6b50002))) (q (q (w 0xe9449641598ace 0xbac45b865e8363 0x144c00041d1859e 0x117c251837083e3) (w 0x20a4450422389b6 0x2136c221048a 0x9dc0f8428d8552 0xe8424584b483e3)) (q (w 0x86c1db8a2d09fa 0x8c44068a2f0e32 0x26ec0d684c70a3e 0x15f43df87bb155a) (w 0x6b614182b90a6e 0x210dc2830001 0x10dc38c42838572 0x643e64295885a)))) (q (q (q (w 0xa8606488dc853b 0x216a154c2770d99 0x136400742b9886a 0x5e439442d18406) (w 0x9c0c1862c861b 0x77218ac6090e52 0x242418a41dd844e 0xb7c02842279182)) (q (w 0x128c4ae405185c2 0x275443a431588be 0x227c39d8051062a 0x175c2e785990bba) (w 0xb3c013862d0a36 0x1a741548729044e 0x5a430440518052 0xb84175807f0cd2))) (q (q (w 0x1cec18a82de844f 0x89c4eb83ef10aa 0x8342cb870f0ff2 0x52c16787cd04d2) (w 0xc1438e80e901b2 0x8ea113c0270c5a 0x9143044321824a 0xc1c190866902d2)) (q (w 0x9c31680d9028e 0x23043258051044e 0x12ca028c69d0552 0xcd418641698806) (w 0x89e38e89d70e1e 0x9c31681630cd1 0x16343b5432180a2 0x18b4113873b140e))))) (q (q (q (q (w 0x10e454f4227804e 0x5d430483210653 0xcbe013862d00a2 0xcbc113842f1305) (w 0x182434e82a90642 0x9c316805102ea 0x144013862d061a 0x9c186862c844f)) (q (w 0x16ec15083108553 0x1f3415c81030212 0x14419082270552 0x4fc49a40518e8a) (w 0x29a081c08f02ba 0x110c452413f879e 0x104406987b2844f 0xae619e83688553))) (q (q (w 0x39416d84230a7d 0x9de13b800081cb 0x414424853d0671 0x143c38742db8812) (w 0x8ec155885c861b 0x9c316423b8462 0xc4600c87168557 0x1c52190c0190e25)) (q (w 0x11427e432f8032 0xce62208872866b 0x19a219dc8750001 0x324131433f82da) (w 0x45c0054343849a 0xd2e2738988868b 0x14d20fcc03703f1 0x147c1e9897504b2)))) (q (q (q (w 0x23c17c815c84b3 0x50c03f885882bb 0x3a449c414382ba 0xec44e7805685f3) (w 0xf740264057877a 0x7bc045404d8a16 0x1c4a045c0a70146 0x5dc50941ef90ea)) (q (w 0xd7608c894486b7 0x14a21b0c2b70001 0x143c173429b8536 0x27021b4c69305cf) (w 0x1124566436b848a 0xc1c15b828e86e3 0x1a6c30d8696851f 0x18f215bc69b06d2))) (q (q (w 0xd3a1b9c1d305b2 0x1fc41980a10072 0xf1c05441b18362 0x103c18f80e2869f) (w 0xc16182800081c7 0x27e21c3c0d90001 0x221a1c4c4c1058e 0x9340004393888e)) (q (w 0x32e06c80ca849b 0x3660d381590a35 0x5661988495039d 0x20e7c2850001) (w 0x65c00042858582 0xad615a8000832f 0x2069c0d30001 0x1dc4000426384c6)))))) (q (q (q (q (q (w 0x37612a80dc8583 0x206ac0d50001 0x32400040c5818a 0x97612e80008193) (w 0x206dc0db0001 0xa1c000425f84be 0x9e613c8000850f 0x213dc27b0001)) (q (w 0x92c00042498492 0xabe15780008497 0x20c9c1930001 0x66c00041998332) (w 0xa4e12a82928337 0x672145c2550515 0x96c000419d84aa 0x986130800084b7))) (q (q (w 0x2162c2c50001 0x2064000439f8f12 0xec643180008747 0xb321dac7790001) (w 0x22ac00042cd84aa 0xf6e3378000877b 0x21eeca4d0001 0x22f400043df91c6)) (q (w 0xfc63bd800087df 0x21fbc8c10001 0x196400043fb924e 0x101e4d9800087ff) (w 0x220ac97b0001 0x272c000441b8d7a 0x114612a86e88847 0x2229c97d0001)))) (q (q (q (w 0x2714000446b8d0a 0xb601680008903 0x2243c6830001 0x1c0c000448f8cee) (w 0x127651180008937 0x2252c6f70001 0xc8c00044a990b2 0x7ce12a81f28647)) (q (w 0x217dc25505f5 0x12c0004235846a 0x24e12a80928097 0xb2a259c2551301) (w 0x12f400042cb84aa 0x16602c80008973 0x207ac0f50001 0x9540f541bb8376))) (q (q (w 0x81e103800083d7 0x2013c0270001 0xd0c00042ab8556 0x12f63f880008687) (w 0x2150c2a10001 0x14400042a98552 0x6b60d6800080a3 0x218ac3150001)) (q (w 0x50c000425984b2 0x13602680008287 0x38a0f7c1ef0001 0x32c00040e384aa) (w 0x32e11187168003 0x2aa20d6c1ad0f85 0x98a111c00f0016 0xa3212ac24b055e))))) (q (q (q (q (w 0x266c133401b8036 0xf442b883e3015a 0x100c157c4930866 0x50c0ae83a28927) (w 0xf4420287508287 0x346068883682bb 0xb6c0fdc3d103f5 0xf44204802a85b7)) (q (w 0x10241e888f704d6 0x14f42ac426b85b6 0x43e20482d1021e 0x1024277886d001d) (w 0xf4408742d18682 0x42087c1fb04d6 0x102405684ef0a7a 0x10d433e426b83f6))) (q (q (w 0xb42087c26b021e 0x30c1f0830f01fa 0x7ec1e8840909ae 0xf4420483e3021e) (w 0x148c21e85448187 0x15c44d087ee81fb 0x142087c0c30a6e 0x12b423440518a26)) (q (w 0x11c20fdc31d0986 0x4c2135c4b10326 0x32e34984970196 0x1c6a098c24d1075) (w 0x144c0e7424d8a1e 0x197a168c6d50e36 0x25fc38c816d0882 0x144c10d42db878e)))) (q (q (q (w 0xa3c320431d8daa 0x175c2cc81d102f2 0x123431086c30a36 0x131c3e6428f89fa) (w 0x13ec2a582950986 0x16640e8828f0e26 0x1884361851b0bae 0x17f20e8c4fd091a)) (q (w 0xa52147c2db0306 0x152c14787130786 0xbe40658030851f 0xa3c16782eb05d2) (w 0x9b2018c6210d86 0x21e4065871711be 0x9b634986c30462 0x1884136803103a1))) (q (q (w 0x144c14683068063 0x69c23c82f905d6 0x136c27187170196 0x1a4c136803109aa) (w 0x188436a86c3063a 0x7c436a403185a2 0x1c6a018c71b0062 0xa0c3e140cb91e6)) (q (w 0x69c409851a83a3 0xb7c18a8717092e 0x1c4c0f780e50cbe 0x9b616786930e3e) (w 0x9b40d6c1ad0e35 0x9b638d80b50d86 0x74418385730f85 0x1c6c13681ad03de)))))))) (q (q (q (q (q (q (q (w 0x103c34741ad816a 0x38a0e8c633045e 0xe641cb40e3895a 0x12c43d0836f0716) (w 0xf4c283840f063e 0x38c0e88633045e 0x372071c4a707fe 0xfa428383d5156a)) (q (w 0x12b4071831f07c2 0x1944d5800e83a3 0xf4c228831303f6 0xf843368ab90a0e) (w 0x7460e884ad063e 0x7be00783b30571 0xc7c0e884b9126d 0x7bc1df8190845f))) (q (q (w 0xc8c28383f08323 0xc7c0c8822e83df 0x64625681d103de 0x1c9a0e8c50f0d99) (w 0x7be324862b02f2 0x64618f82e30321 0x93c1e98387019d 0x1822117c0e30c52)) (q (w 0xe1c4ac424f8a1e 0x5e40c185e90c0a 0xecc289831f045e 0x9aa117c3cd077e) (w 0xf4c1cb426b8a26 0xc843d5426d87aa 0x8bc147c405051b 0xa3a117c1910816)))) (q (q (q (w 0x2982147c1910816 0xd413a406580ca 0x109215cc36d006e 0x66423842d18086) (w 0x6e451a42db898a 0x143c014820885c7 0xa3c279841f0982 0x1f0a014c0e30982)) (q (w 0x8260c884050982 0x64420280290f85 0x86c37040298982 0x144c252873b0b92) (w 0xa4104850f0c5a 0xa3c071831f0982 0x82618f826b0053 0x16f40e48a5b08f5))) (q (q (w 0x146c2eb85cf0b02 0x1a4c38b8497034e 0x36624b80d884d7 0xadc06c850f0e75) (w 0x9ac00c84f30032 0x27e4238818d0412 0x12b4071831f0052 0xa61178191080a)) (q (w 0x13cc2878051068d 0x14600c828f01c6 0xa438f878b0f85 0x14406cc191080a) (w 0x826287866880a3 0xdb2135c4e110c9 0x10144a6818903ae 0x12b411780650322))))) (q (q (q (q (w 0x2620c4c31f00a2 0x19402783ab0432 0xd940c4831f095a 0xbc4270822f0322) (w 0x13e18f80510e02 0x9ac027835106d9 0x8bc0c8840500ca 0xc7c22f850100a2)) (q (w 0x5b4279404f895a 0x19600c82f10412 0x36400c80e309e5 0x1bc104828f02da) (w 0x64520804f1556 0x14438080d900ca 0x13e18f80e3051e 0x13c032c5130325))) (q (q (w 0x64014825100a2 0x1943f0402981b2 0xa60148051095a 0x1014361801903a1) (w 0xae2014c1910052 0x1d940b8404f85a2 0xbb41b6805f0112 0x9b4189804f067a)) (q (w 0x25640fd832307aa 0xa3c1178805019e 0x92418f84ad05b6 0x13a028c0290a26) (w 0x12b416d822f05da 0x144c0148249063e 0x1d243e8804e80cb 0x1b8403286690aae)))) (q (q (q (w 0x38c316871d0542 0xb6c1178191080a 0x9240f8831f095a 0xa602880290a26) (w 0x27bc234826114c5 0x144c256831f0982 0x143c014405180a2 0x5b4333402980a2)) (q (w 0xdb401f80a680a3 0x60c303824500be 0x102c39383530f06 0xa40c884ad063e) (w 0x1c9c1a9878301ce 0x17e0c880290816 0x12f437d80c91009 0x141c18f802900be))) (q (q (w 0x181a02fc4ad0fc2 0x1c9c1a987830306 0x17c1e6840b0052 0xe1c0f7405f8322) (w 0xefc1d9826d019e 0x644014840b01c6 0x97c0aa86fa80cb 0x5cc33382ed009e)) (q (w 0x66c18f84ad05b6 0x102c01487270492 0x13e02f80650322 0x13c02fc2770dbd) (w 0x1f9436f404f8052 0x15bc3a382e105e2 0x1e0a032c783059e 0xa42058727030a)))))) (q (q (q (q (q (w 0x291a04cc3530322 0x181a064c1a1034e 0x19241b081831212 0x1e0c04c86df02f2) (w 0xb6c02786cb00ca 0x101438d831f095a 0x644014840b0e4e 0x1e0a027c35301c6)) (q (w 0x102c393835301ce 0xab2032c1910052 0xc7c03281b313ea 0xa60278029095a) (w 0x18f41b9858d141d 0x144c20d406583a6 0xf8c05682668133 0x14f4101842b0056))) (q (q (w 0x100c1e880c300ca 0x1962f680ae8057 0x144c06d40af832a 0x43408285a1022e) (w 0x1944507874d0d16 0x10cc21a84310d3e 0x173c2ee8403083a 0x192067c02b0a36)) (q (w 0x37c0ca84030186 0xac28d85d70aea 0x100c1e880990c26 0x10ac0574065819e) (w 0x100c1e880df00ca 0xac28d85d70aea 0x19606180990c26 0x2be1ac882b0bdd)))) (q (q (q (w 0xc5c057832d07f9 0x100c1e8806507c2 0xac28d85d50b56 0x30c34880990c26) (w 0x65c131402b86d2 0x114c03d88e880cb 0x143c016869c8133 0xa0c3dd40af8a26)) (q (w 0x36612c83d8819f 0x18d401581790d29 0x106c309402b815e 0x144c17386930056) (w 0x3540a5402b8d36 0x6431540af80f6 0x30c05d80db8c42 0x45c227884e822f))) (q (q (w 0x5c600c88f282ab 0x14ec18f80c302aa 0xbea0aac40b0506 0x2d20c4c40b066e) (w 0x2d60aa80c3017a 0x25444c9813301b9 0x62428183d500ae 0x2d44b58337041a)) (q (w 0x45c089840b02aa 0x58c51c866680af 0x199a05ac5130c92 0x1c6c3a38777099a) (w 0x100c05a89670a26 0x259438d40b58a62 0x100c22b40bd8e1a 0x18ac00c86210862))))) (q (q (q (q (w 0x7ca05ac93f016a 0x140c28f80c3858e 0x13043dd894f0a02 0x2d402b871b0042) (w 0x3743688aae81bb 0x11f414c40dd816a 0x26f4263859b09f6 0x8c435f81eb0966)) (q (w 0x218413e83e3057e 0x15c41e88403021e 0x37405d80b500ae 0x3760e780b58a26) (w 0x86c01081ad0c41 0x15c132810f0f76 0x2d4141878701ba 0x140c20a80da80af))) (q (q (w 0x5dc32440b58a66 0xb400c86df01b7 0x2d605a80570196 0x37632481770c55) (w 0x1b7c05a82c50032 0xa1c06580570032 0x45e2e586be816b 0x267435f41339266)) (q (w 0x1d1c3bb8667115e 0x4ce1a983850266 0x293c0b589770ccd 0x10744c141559266) (w 0x6041f986070313 0x1d1c4df85970ff2 0xcc432482b302aa 0x18ac39c80e902ee)))) (q (q (q (w 0x1c6c099840d0126 0x144c02b86df016a 0x8438d40b5816a 0x2d60b880b506a6) (w 0x8603880730041 0xac034805d0df5 0x1254027861e80bb 0x29f2027c6270dfe)) (q (w 0x13e027805904f2 0x2a72034c059120d 0x18940cd85db039a 0x18640b9860f0a22) (w 0x13d4310810f0c46 0x1ce0dd824904c6 0x188c099ca9d0c31 0x6ec03982c512da))) (q (q (w 0x4ca039c4f50c42 0x6d452c4133858a 0x119425a4155821a 0xf1c26384f9119e) (w 0x8840ea84bb0c52 0x71c0e48445087e 0x239416881a10802 0x634015810d07a2)) (q (w 0x3d4483415582aa 0x4cc131815505da 0x5cc2eb860f0b02 0x92430c84050a36) (w 0x25b43118069009e 0x13d4310807304f2 0x13d431083d107c6 0x43c54e8622809f))))))) (q (q (q (q (q (q (w 0x13c1c3861904ba 0xe9a027c4f50c42 0x143c31540698736 0x15c04d86c280e7) (w 0xa5433e870481eb 0x4ce3c58933016a 0x17742fe81890f59 0x188428d85cf0302)) (q (w 0xac382849f0176 0x1c7c47988e7051e 0x1b5422786c30266 0xca4061413381ea) (w 0x19042fe865f005a 0x147c0bb818102d6 0x253c31085010a06 0x3d436a88e70176))) (q (q (w 0x30e26085370982 0x1c7a07ac71b11e6 0x90401540318062 0x5c60c9802a82ab) (w 0x211422989570951 0x186030802a8313 0x202a0c8c1a70afd 0x27ac26d816710f2)) (q (w 0x29e43d541938946 0x144439341958e4e 0x56c0468a54835b 0x82c00a41b582be) (w 0x560408001011e 0x9d419c83710c52 0xd120ddc2f70492 0x284276806b0826)))) (q (q (q (w 0x23c090807b043e 0x1ac12d89cc8143 0x18a4209814b064e 0x48404c807b068a) (w 0x41c080849d0bb6 0x179c54e81bb0216 0x5fc0c3827b0fca 0x1cc155406b889e)) (q (w 0x1ae0358623107a 0x109a03ac3c500e9 0x1bcc0ef82110832 0xf1400081450eca) (w 0x27e1c3800d013e 0x28c04086f31305 0xd404fc13f013e 0x1cc2c140358076))) (q (q (w 0x183c0b285390077 0x1fc0a5406b80d6 0x9ec03540a3850a 0x9e404789f080d7) (w 0x25c421d82f702be 0x924132835b0c62 0x1ac0bb816b0a72 0x10dc03a8222827f)) (q (w 0x85410b854b085a 0xdd40df896f05ea 0xbd400040758492 0x61e087d100fe) (w 0xdd41e0807504ea 0x1ac0b58249027e 0x52409c898280eb 0x1f44177828500fe))))) (q (q (q (q (w 0x4e6006824906ea 0x9d401b803d013d 0xdd41e080750272 0x9e409f806b0492) (w 0xdc400a8724807b 0x198417b89790672 0x92401e86430bfe 0x5dc0b581850302)) (q (w 0x114c050401580d6 0xe8c032403d81aa 0x924139803d0952 0x19840858a2901aa) (w 0x17e201ec6430bfe 0x1bc005407592aa 0x1d421d898b0f96 0xf417b81070202))) (q (q (w 0x6140b58177002a 0x1d603581130302 0x24ec1118437153d 0xdfc05880b3130e) (w 0x7b401a88470cb6 0x5401e80750782 0x6040c2816b02ee 0x18c201ac06b0226)) (q (w 0xf401a835b12aa 0x6140b58177002a 0x5603581130302 0x1edc3794035938e) (w 0xbbc2a282851292 0x122c43385010fa2 0x9ec08880410086 0xd400a84db0512)))) (q (q (q (w 0xfb40b7860e807b 0x10b421b8011130e 0xfec1d184e90a96 0x3cc058827904e2) (w 0xbfc124803d015a 0xf601a801500b2 0x1060bb81650c1d 0x10e02081150c19)) (q (w 0xf601a803d04f6 0x2bc1d184e90a95 0x14e40b5803a80d7 0xd401e80ff0082) (w 0x28c3e8806a8083 0x183c32d83c101aa 0x41408680430082 0xd401e80ff0866))) (q (q (w 0x5ac3114035802a 0x1c9201ec7e50cc2 0x53c04c835d078e 0x54446c81430a4a) (w 0x28a403d80d50242 0xbdc0c081850bfe 0x10600a8035007a 0x104035c9070c55)) (q (w 0x10613d801500b2 0x1d654e8a8b0c45 0xd601a804104f6 0x5402189c700e9) (w 0x446b83a28083 0x9241e085fb046a 0xd44e3827900b2 0x4ec29c803b002a)))))) (q (q (q (q (q (w 0x1942ed40018082 0x61c2f3807f0582 0x12a409d8623093a 0x19201dc3a3007a) (w 0x1fc160861d01aa 0xec0c081850bfe 0x6a454c84a90746 0x104000803d05ee)) (q (w 0x9ec00a80350492 0x5627a86208003 0x17fa01ac0370155 0xb0a01dc5e7030a) (w 0x18aa020c08f00f6 0x1902032c66702d6 0x143c06e409f8032 0x10d44c140a184f6))) (q (q (w 0x284325809f0147 0x37403a817706b6 0x28c00a40a184f6 0x5ec2f3807501ba) (w 0x56050827b0c1a 0x1ca050c50f0555 0x13c15540a384f6 0x18ac17f80010146)) (q (w 0xb400a404f84f6 0x203c14280ae8147 0xd437d40ab836a 0x20449a83a3015e) (w 0x92413a80ab146e 0x54c0a44035879e 0xbb41d1807f023e 0xd2055c3cf05e6)))) (q (q (q (w 0xd605580af1462 0x23c1618081146d 0x2b61e783a30206 0x2c609180c5028d) (w 0x181c05580ad006a 0x2ae1c38146806b 0x1bb40838acf001d 0x49c1c3814b0102)) (q (w 0x2ae05880af0156 0xbb403f83870295 0xc4c28640ab8156 0x3c555829b0022) (w 0x10421c842f0102 0xbb4081808f0586 0xf3c12482850746 0x400a80a30156))) (q (q (w 0x60400a8035049e 0x6b401ac0a3009e 0x87a020c04f030a 0x9541d181191216) (w 0x20fc0c681a104c6 0x173c2c085dd0a5a 0xa3c38380970bae 0x9e40158249070e)) (q (w 0x5402087210e4e 0x1cac13d81810076 0x13c0c280350002 0x104180830a8083) (w 0xd439380010e56 0x2872000c04f030a 0x1fc11e81ff04be 0xc8425b81df0992))))) (q (q (q (q (w 0x10743d58727058a 0x60401d80150002 0x61401a872704f6 0x16434c4001809e) (w 0xd4393800114ee 0x613c804f030a 0x9ec000850f00c9 0x10c43e48222802b)) (q (w 0x6432f89830856 0xf0400a8669058a 0x10c032804f02d6 0x613d8001007a) (w 0x173200ac0190d85 0x187201ac09b00ae 0x4c2dd803502f2 0x4c289802c8027))) (q (q (w 0xe0c1be86bf0b76 0xfe40e7401386f2 0xe0c1be80130c52 0x6437d401386f2) (w 0xfe41da85c5006b 0x16ea01dc5bb061e 0x6142ed4035806a 0x16e43f7861d0076)) (q (w 0xd42e2830f0026 0xd60e789e08027 0x163201dc41100ed 0xf1c1b5403d86ee) (w 0x10e28e84ce8083 0xaa00dc3610035 0x12bc015404f846e 0x23e255802a80ef)))) (q (q (q (w 0xaa051c21b0055 0x8b401540ab8486 0x2be115802a815b 0xaa038c0710055) (w 0x9e4015406d80da 0x3160d7802a8167 0xaa079c2870055 0x7040de402b83b2)) (q (w 0x4060e081be81ff 0x672081c1c1033d 0x70412341058382 0x4360e08290820f) (w 0xa4a03cc1c100f1 0x70414541118382 0x49e0b8846c822b 0x49a09cc21301fd))) (q (q (w 0x4ac009412780ee 0x4ae055834e8027 0x13e02780ad03cd 0x4ee261832508e1) (w 0x13fa01ec37b0079 0xf0c261815500ee 0x4160828276827f 0xa945174143804a)) (q (w 0x8c0438141027a 0xb740a1846f100a 0x2140ba86488047 0x181c1e183910046) (w 0x18ac09f89d70d96 0x1ce4205870d081a 0x130c19287ef0e36 0x9d416681008047))))))))) (q (q (q (q (q (q (q (q (w 0x9dc259830703d6 0x11bc2848805048a 0xb74082809b081a 0x2dc1c880810106) (w 0x1b2c2618023078a 0x1fbc38d813f13ae 0x1c34206862b064a 0x372011c7390816)) (q (w 0x1b7c19283910102 0x130c1e2840d0046 0x21e0c08606810b 0x1b7c206862b010a) (w 0x37c40740238046 0x1d2c34086cb083a 0x292042c33112e6 0x8a019c0a90066))) (q (q (w 0x7403c4023807a 0xf600c862c803b 0x4a052c1950dad 0x1c9205bc0f701e2) (w 0x5741e889470f52 0x3c41a0846a81e3 0xf444cd40f187a2 0x3dc034844c81ef)) (q (w 0x1bea034c4c10ae6 0x57c091812514da 0xeec19a40f782b6 0xa32080c45f0946) (w 0x151a082c72707d6 0x144c01a412389e2 0x4dc01f8160827b 0x1bc084852511f2)))) (q (q (q (w 0x1e6c46182eb0aca 0x233a006c00d0cd2 0x53419f403f858e 0x141415a82628213) (w 0x5341c9879b0332 0x144c3e682a1067e 0xa411c4137827a 0x31451a413d847e)) (q (w 0x5c423840c5811e 0x4fe16384c300ee 0x1bba083c20f020d 0x200c14f41418946) (w 0x1b320a1c4db118a 0x11620a2c73b13ae 0x2c0094149885a 0xedc005c011001e))) (q (q (w 0x464ce800a801f 0x420a6c4030575 0x46201885102d2 0x186030806d07f1) (w 0x2a036c1050e25 0x1bc005414f9386 0x244005406f9316 0x54e21e800a82a3)) (q (w 0xaf449980fd0015 0x247402781e281fb 0x136c21d85b10f2e 0x1862027c289011e) (w 0x98a047c0bf02da 0x27205fc0d50b3e 0x92c408409d80f2 0xaf4499815281ab))))) (q (q (q (q (w 0x4e20aac7c502a7 0x189209cc88b05ae 0x53a0adc6d9039e 0x2a04cc09900ce) (w 0x50626d82890282 0x4aa0a7c0470f55 0x6c4097412b8102 0x11c1a382aa825f)) (q (w 0x3409b415d8a26 0xfac19d80430212 0x144c0ae8539006a 0x10e13b86cc801b) (w 0x360a7850f0019 0xa8c289848712d9 0x34184840307a2 0x1f32084c153001b))) (q (q (w 0x10f40058109027e 0x426289800d0886 0x282047c185011d 0x2c49980a18a26) (w 0x4de0068443087a 0xcc04e801d0011 0xf1c12280410102 0x5b404785eb0c62)) (q (w 0x60c089800b02f2 0x10f42218539026e 0x4241a9800d088e 0x2c49987aa8013) (w 0x10cc0048443087a 0x5e431f4009801a 0xfac19d82c707be 0x10f400481370a26)))) (q (q (q (w 0xf44487800d0886 0x34221843d0016 0x101428980f0803b 0x10cc004801d0e0e) (w 0x5440534009801a 0xeec005400d9386 0x2ac4e1800d003b 0x47c2228a8c8067)) (q (w 0x10608583bb0122 0x11e0238933044d 0x18aa040c029155d 0x1922047c9a9030a) (w 0x23e047809d82fe 0xf5c21f812f096d 0xee41e2800a81e3 0x4be00887268213))) (q (q (w 0x1f2c005408f811e 0x1c409541379146 0x9f4428800a8257 0x2bc50b413f9232) (w 0x1b7c15f87ba815f 0x1c9c140808f155e 0x11c3a3414f8c56 0x53e0a781b282a3)) (q (w 0x15e02b809b0d95 0x26e21584310631 0x54e36f80570365 0x53e0a7808f811e) (w 0x6ca0aec8e90d7d 0x181a023c747008e 0x13340284161830e 0x18ac39381ef0366)))))) (q (q (q (q (q (w 0x1c9c31581850dbe 0x100c04d813e82d3 0x44c00288428137 0x3ee0a780fb07d6) (w 0x14641f083250e61 0x3ee45680fa827f 0x1a426081b70ed1 0x1afc07d85190e62)) (q (w 0x14e436f8385027e 0x53c089800507a2 0x4402381b307d6 0x23c3934047813a) (w 0x53a023c081008e 0x72a023c0471352 0x203a034c1a3040a 0x23e21f80f1047a))) (q (q (w 0xac2078c0230aa9 0x1b7c3158057099a 0xedc55040fb8366 0x5b4315413f86ee) (w 0x1c9a07dc0fb0cce 0xe7207dc0fb02a6 0xe1427b84ff137a 0x17602e8032829f)) (q (w 0x21a0a9c9d10f0d 0x5a4043c41d1306 0x3ea0b7c0fb0c56 0x30435f417b81ba) (w 0x119c3a340c1946e 0x13543988933071a 0x166c1e184fb00ee 0x4fc05680c1098e)))) (q (q (q (w 0x5a4386817b0566 0x1c6c3a280930e72 0x3ec032816f008e 0x145c07d82ff0222) (w 0x2b609081368127 0x199a049c0810125 0x1c6c20e84211152 0x24404540c1808e)) (q (w 0x3ee3c880928117 0x130425187bd09ed 0x1ce455781118ae6 0x1c34023871b0eae) (w 0x1c6c20f809308ee 0x2f209bc081008e 0x1fe439880290182 0x1b2c1b385970a32))) (q (q (w 0x1d1c53c873904fe 0x11c3a280fb026e 0x2f628b86df0126 0x21fa060c44b1439) (w 0x3ee12289090896 0x3ee07d847505bd 0xcc446583170315 0x53c39c83e5091a)) (q (w 0x4c260811107aa 0x12408e811b0042 0x91407d805b00ce 0x1d1c20f817d0c0e) (w 0x113c38d870d0126 0x11c3a284cd0c92 0x3b433380df09a2 0x24c36f827f0d96))))) (q (q (q (q (w 0x11c38d8745017a 0x3da010c5170102 0x8ec459404985be 0x95c00b8356817b) (w 0xcc4465858b0b4a 0x12843aa8354802f 0x1ff40d585790b82 0x5c39c8489065a)) (q (w 0x118c03b802b031a 0xf4c1f383170656 0xbf4109807b075a 0x80405788450066) (w 0x4ac03880c103ca 0x61c30380ab143a 0x37c132841f0226 0x3342af80ef01d6))) (q (q (w 0x1c340bf86490e8a 0x1c6c22787770cce 0x1d1c01082ff008e 0xcc0b040178126) (w 0xa9c063884100c2 0x5fc32480cd002e 0x11c38d87770cce 0x45404987470042)) (q (w 0x204010826505fe 0x5fc01040178a2e 0x1860338a9a8057 0xb2c11e89c302b9) (w 0x20604980cd14ba 0x202055c2f30465 0x55a040c02105fe 0xbb40f3808d024a)))) (q (q (q (w 0x20403d807f0df6 0x73403080ab143a 0x199c30380f9019a 0x1b2c0498173030e) (w 0x842278047002e 0x2a200bc02b0c92 0x1fdc0f340478106 0x138c3c58a2108c2)) (q (w 0x11fc275882d04da 0x1d1419989330a3a 0x484038803280f7 0xac32480170126) (w 0x5cc33381870c0e 0x8417f81150042 0x5c0a981b28043 0x5e010802b0c92))) (q (q (w 0x862068a570fa9 0x5c39380bb0365 0xcc40c840178126 0x10b4084402b8932) (w 0x1f42019c45708ba 0x1c64c584e11006 0x1fe33487770d99 0x1cea00bc513002d)) (q (w 0x27c32540818622 0x24e17589948107 0x27e3a480090e39 0x2ae38980090e55) (w 0x1ca2007c3c3001d 0x5436640af8032 0x3061ca86e0802b 0x4e2063c2d90711))))))) (q (q (q (q (q (q (w 0x128c1db834b00e2 0x2438a407182ce 0x7c436040cd8e6a 0x6438240eb8da6) (w 0x2b621d80ac81df 0x3d603680f50e39 0xedc21b814310d1 0x8a41f140f78282)) (q (w 0x24c400540f987d2 0x52400540fb9082 0xca084c5cb133a 0x5c0794033881a) (w 0x45600b841a8223 0x2b3208dc49f1255 0x6940f3841d0426 0x147c29081fd0f5a))) (q (q (w 0x12c12d87730a6a 0x128c22f831507b2 0x197c2fe811b0102 0x5416a8173030e) (w 0x173c2ee84c101ea 0x73c1ca827b0a36 0x3cc07180ef093e 0x5c08a80270032)) (q (w 0x3ce3c5871e8097 0x45401380190096 0xb1429a404b802e 0xb140264125802e) (w 0x234a026c017024a 0x23ec05884df1136 0x27e404e8017058a 0x128c22f831507b2)))) (q (q (q (w 0x1ddc26087390cce 0x444071870d1422 0x5c13d40b1802e 0x2c413d86ca8257) (w 0x1e2c3a340b1802e 0x1ce2058c71b0162 0xb4c3a3826f1286 0x254333877701da)) (q (w 0x9ec386804d0d96 0xf8c3b380d107b6 0x1b420680f907d2 0x38c06981110162) (w 0x12c36f80170e36 0x5c0e78027022a 0x12e00b80d4804f 0x31409382c703ce))) (q (q (w 0x5c22f831505b2 0x104047803e809b 0x10600b810b00b2 0x16601381850c59) (w 0x1c3c09e849f0099 0xc140bb864a809b 0x1ca4013862d0e3a 0x120a047c01700b2)) (q (w 0x1fe426a8973065a 0x117c13485970006 0x1dc38781590102 0x3a416a83eb0052) (w 0xe013862d011e 0x1c3c07b81590101 0x164394802900ee 0x9c316808f07d6))))) (q (q (q (q (w 0x173a001c0030e92 0x51404b807104a6 0x16439480290e1e 0x9c316808f07d6) (w 0x52001c00304ca 0x400a40598166 0x5c04783eb0006 0x1c600b80a28007)) (q (w 0x772040c0030dc2 0x69c2cc87410306 0x7a42e785dd00d2 0x160402a88a1043a) (w 0x1ca202ac0970bae 0x15443348055029a 0x25c2eb8599034e 0x18241c380fa80ab))) (q (q (w 0x60c334864b07ee 0x1a600b80e502f2 0xb6403480110e51 0x1c3c02680550e76) (w 0xc370862d0052 0x204013809f0e3a 0x5c00186e10086 0xd8411d83068087)) (q (w 0x260c304404d802e 0x2e4026808302ea 0x124416f8729083a 0x15d403f83cb0fae) (w 0x64c2eb85cf0e92 0x1c3c0a28097062a 0x1b3407480a30052 0xc37083eb04ee)))) (q (q (q (w 0x5c013862d0086 0x1d405186188007 0x1dc40e8501024a 0x18840b8809b0982) (w 0x9c00180170032 0xd7c0bc86d68087 0xa0c092809b00ea 0x1dc40e85010a6a)) (q (w 0x9c00b81710982 0x2ca021c0430006 0xa4077404d802e 0xe5202ac0030086) (w 0xef429a828300ea 0x207420985010a0e 0x9c09984c100ee 0xc00c804302e2))) (q (q (w 0x5c02a835304ca 0x10e00b804300b2 0x5c26080d9018d 0x16617f810c80ab) (w 0x33c369406984ca 0x9c00b802900d2 0x3aa03ac0430006 0x1d401486c10002)) (q (w 0x33c30c4075802e 0x18bc02a86270236 0x123a02ac0170012 0x430c407f802e) (w 0x5c02a861700fe 0x9c02180750006 0x33c132810c80ab 0x61402a407f802e)))))) (q (q (q (q (q (w 0x5c1c380408103 0x17d40b686571046 0x1fc1a986bb0306 0x1fe00b80ce8083) (w 0x9c03f80810081 0xc03a804300aa 0x1a406786d68083 0x5c0004055802e)) (q (w 0x1d413b86d680eb 0x9c04d80550d8a 0x5c00180430082 0x1904266810c8083) (w 0x99407281790cbe 0xe5202ac0190c42 0x15400a818504ee 0xc00c86210086))) (q (q (w 0x3cc00b80270082 0x5600180190082 0x10400a80c30e25 0x372001c0030032) (w 0x1d1436f80270902 0x1d1403f80170006 0x5628780038006 0x9e001811100e5)) (q (w 0x932020c0150c55 0x1b7a021c003022a 0x5c09840558a1e 0x3ec1d4810080e7) (w 0xc5c48f848880ff 0x11b426f81b9108a 0x1c3403f825b0746 0x1cc030845f01c6)))) (q (q (q (w 0x1fe00b84a301a6 0x20600b819b01ad 0xea41a480c90fb9 0x2502041c26501f6) (w 0x70c18b8489075a 0x11b426f81b9108a 0xa9c12d83a30606 0x994251807f0106)) (q (w 0x117c071870d05aa 0x1cc03080810026 0x1ce4324801701a6 0x16642d38a1102fe) (w 0x199c30380df0b3a 0x14fc2f285e10e1a 0xb544d2850f030e 0xc0718777083e))) (q (q (w 0xfd2001c00300aa 0x115420e8a3714e2 0xcc40d38563081a 0xedc38682d50e72) (w 0x15600b82070016 0x1034336889b07b5 0x116a030c01708be 0x19240b28667146e)) (q (w 0x15426e84a300c2 0x2c1db80e3002a 0x10340698555040e 0xe00b8003020a) (w 0x10c00180150dbd 0x3ea001c041004e 0x102013c01706c2 0xe00b8003039e))))) (q (q (q (q (w 0x16c0c489c30039 0x26405b80730026 0x5c09080d308a6 0x5c20d871a803b) (w 0xfac0b9806c8087 0x81c078811680ab 0x1b7c0698055081a 0x16e00b8747039e)) (q (w 0xebc02982250055 0x181c00e809c8057 0x73c36f87470056 0x66c417402b802e) (w 0x207c0af4053802e 0x128c1d083a500a6 0x117c4f5813902ce 0x1c34132802b0e72))) (q (q (w 0x1b402d86670e8e 0x199c01080e307d6 0x543a3804300b6 0xe02080030222) (w 0x8600a8727030a 0x5401080a30dbd 0x36c0014021802e 0x8418280710dbe)) (q (w 0x10600b80150e36 0x199a021c0710dbd 0xb54169874700de 0x210402e405b859e) (w 0x17600b83870686 0xa1413487fb0109 0x44c03280dd00ba 0x3a438681810c0e)))) (q (q (q (w 0xc0148041002e 0x1dc0b8813b00b6 0x17600b80150042 0x3dc3a380870a7d) (w 0x4ec02d805d0e72 0x104074817100ee 0x5c0108003002a 0x4a010c0150086)) (q (w 0x12c09481e705c6 0xe1c1b0803f028e 0x117c2518053062a 0x8201fc01705b2) (w 0x106001811300d2 0x47c4a288b10091 0x9c45680910776 0x60c30382451262))) (q (q (w 0x1c9c1c389130cce 0x69c3248361060a 0x15940284027802e 0xc1439380270e8e) (w 0x1ce2013c0170c92 0x10436f8027007e 0x5400186490042 0x5438d800302f2)) (q (w 0x9e00a871b025e 0x1e401b83490911 0x9141dd800c806f 0x1b7c33381830c0e) (w 0x432006c8b50eee 0x3401fc7470326 0x128c26e8053006e 0x275c39c845f04ca)))))))) (q (q (q (q (q (q (w 0xb24005870d0042 0xfac22784130aaa 0xa40018113004e 0x3600b8387002a) (w 0xdc242884501fd 0x3ea01bc1351136 0xdc26f84dd0746 0x199c0c08607079e)) (q (w 0xe1c089826502d6 0xfac22f84a300a6 0x275c39c800d0e4e 0x1c340108003004e) (w 0xde00b80150052 0x13f420b84dd0015 0x22412283cf1306 0x1b7c1b084070296))) (q (q (w 0xc542518053006e 0x9c4eb873908be 0xa438680210006 0x54006872701e2) (w 0x2422006c017070e 0x5d430383cf0036 0x199c16f81790e4e 0x5dc36f83150eee)) (q (w 0x275c39c800d0c92 0x84014870d004e 0x6e00b80150006 0x1c9c00d80231339) (w 0xc006864902f2 0x44c132803f002a 0x9c4eb873907d6 0xa438680210006)))) (q (q (q (w 0x43654003802a 0x17c00b8003002a 0x5c00a80030d96 0xe4eb87228003) (w 0x9da006c017032d 0x5c1314015802e 0x8600b83868037 0xb12011c01704b9)) (q (w 0x5c1cf4027802e 0xde00b87b88053 0xf7201fc0170761 0x5c1f74041802e) (w 0x12e00b833a8093 0xb2029c0170845 0x5c01a402d802e 0x16e00b849a806b))) (q (q (w 0xaa202ec0170555 0x5c103405f802e 0x19600b80d280c3 0x73a034c01706c1) (w 0x5c0ad406d802e 0x5e00b80be80df 0x1c638d89d70e19 0x1ce08280ab0e4d)) (q (w 0x1de36c85110dbd 0x1e6000811500d5 0x32a03fc9850015 0x23d203cc00100f2) (w 0x20e00080818a1e 0x1e2042c00111e9 0x1de0008077030a 0x1e600080270091))))) (q (q (q (q (w 0x1de00080770f39 0x21e000812b120d 0x1ba044c04b0c55 0x1dc17f804b0a22) (w 0x1be000872f0002 0x1b403780890e4d 0x282037c00100ee 0x13d431540778032)) (q (w 0x302044c06f0222 0x39c28783eb116a 0x1b2a044c06f0112 0x414e408f8256) (w 0x64000876a812b 0x25c02686ca812f 0x143c044c06f0112 0x226000808911ea))) (q (q (w 0x1fa04bc4c90205 0xfa428383d30636 0x103c4d187390052 0x6c00b80968053) (w 0x1e4281850b024a 0xa404e8001004e 0x1bc00c8037083e 0x6436f862b011e)) (q (w 0x9e037808900ba 0x1b82014c0010d0d 0x61401bc6df0032 0x9e041806f004e) (w 0xa0201ec03d0c55 0xf40148019005a 0x204037802700da 0xcbc39940278002)))) (q (q (q (w 0x1c9a014c0010e62 0x1454013806f015e 0x9e00080270e42 0x1c544b68023021d) (w 0x43998001004e 0x8c1f580288047 0x8e00087310a1e 0x44013406f8a22)) (q (w 0x18aa008c06f0e36 0x15f438640798222 0x402686cb016a 0x1fe28a8022809b) (w 0x441f5804d0e8a 0x40a008c06f004e 0x52c00b801b03ea 0x9a00bc0010042))) (q (q (w 0x1fc02e401b8176 0x6e037862b0036 0x6c08980590021 0x12428580168023) (w 0x5e00080690afa 0x4436f80571209 0x460378023004e 0x4400a80750dbd)) (q (w 0xa74066401180de 0x6e00880010e62 0x8e00881510e35 0xf2013c01b0a22) (w 0x9e02e80270222 0x150c005805b01c1 0x3f40aa82bd1266 0x1d1c239846105fe)))))) (q (q (q (q (q (w 0x126288801a807b 0x4438d803d0e89 0x1d143a380410002 0xf600880490e36) (w 0x199c0b6804d0e4d 0x441f58747052e 0x1243a2803d004e 0x33200dc01b0a2a)) (q (w 0x9e00080110a22 0x61401ec04900f1 0x1ce402784288083 0x10439387470036) (w 0x6e008803d0092 0x4008867f0e8d 0x2414e8030807b 0x4008803d0036))) (q (q (w 0xa200dc01b0086 0xa600087310012 0x8e1f580090045 0x18c00c809d006d) (w 0x1740118073006a 0xa402e802d0022 0x2f2011c083007a 0x3d2014c0690042)) (q (w 0x24011844f0a1e 0x13ec08383aa805b 0x78401f84d306c6 0x262c27083810ec2) (w 0xf2403680330076 0x18402f800b086e 0x64019c0010036 0x8c2278799005a)))) (q (q (q (w 0x4ac000818f007a 0x1942658032805b 0x1e64016870d0256 0x1ac01e8023089e) (w 0xa74025402d8002 0x1cbc000802d0067 0x61401640358002 0x1b7c0ed8744805b)) (q (w 0xd4016803d010a 0x1ea016c0350e4e 0x5436f403591ea 0xb62be802c8077) (w 0x1c3400480ef0619 0x7e2016c02d007a 0xe63da83e30072 0x71440281230089))) (q (q (w 0xb94046838f014e 0xfe1e384db00ca 0xf9c08c838f0151 0x4c1ea8053025a) (w 0xf1c03280b7007e 0x4e26d88270016 0xfe11e83c7008d 0xfc19589590015)) (q (w 0x4032801305e2 0xddc1dd808a8027 0x47401c40138026 0x4e26d80650026) (w 0xbe193807d005d 0x2c220852310d1 0x2442d8835c8017 0xbc00583bb0892))))) (q (q (q (q (w 0x136c032801300ce 0x201c0918488805f 0xf1c42280a901fe 0x1c26d834d0016) (w 0x340fb801b05e2 0xbc009801f004a 0x1c6c00287c0800f 0x2e010866700aa)) (q (w 0x2c33381650c91 0x181c0c380728017 0x363158011003a 0x61c39c80070c0d) (w 0x1cc365871b0056 0x4400d83530ede 0xa5c02e800d0fb6 0xf401680490016))) (q (q (w 0x4ac31540078002 0x6a003c007010e 0x44c17f800b821a 0x5ac330400d800e) (w 0x1e00080070066 0xf400382970f99 0x401a40078002 0x601e800d000e)) (q (w 0x192a003c0290015 0x824003850f02f2 0x1e00c811302da 0x1c36280a50005) (w 0x4400480310036 0x1b7c01482808007 0xc393800300a2 0x401e802d0046)))) (q (q (q (w 0x5428780368007 0xec00880090062 0xf40008003000f 0x1c6c00282ae8003) (w 0x422001c077004e 0x18ac030840d001e 0xe000803d0006 0x12421480ad01b5)) (q (w 0x16000803d0006 0xd4c36580710e71 0x58c32440098036 0x1b7c04980170cce) (w 0xc404a800909b6 0xf4008801b0926 0x140018001005a 0x4003803c8003))) (w 0xa 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h58 h64 h81 h92 h106 h110 h120 h123 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733471 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1129,(R Z2222 u123 123),Z3910⟩,⟨Z288,(R u92 Z1428 92),Z2639,Z4006⟩,⟨Z550,(R u16 Z1614 16),(R u121 Z2939 121),Z4101⟩,⟨(R u16 Z794 16),(R u101 Z1896 101),Z3515,(R u16 Z794 16)⟩⟩,⟨⟨(R u65 Z65 65),Z1182,Z2389,Z3930⟩,⟨(R Z400 u80 80),(R u85 Z1490 85),(R Z2669 u56 56),Z4034⟩,⟨Z618,(R u106 Z1753 106),(R u121 Z3138 121),Z4133⟩,⟨Z936,(R u101 Z1995 101),Z3645,Z936⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1226 120),Z2424,Z3951⟩,⟨Z488,Z1543,(R u120 Z2790 120),Z4053⟩,⟨Z714,Z1800,(R (R Z3236 u59 59) u64 64),Z4158⟩,⟨Z989,Z2050,Z3800,Z989⟩⟩,⟨⟨Z175,Z1331,(R Z2537 u81 81),Z3972⟩,⟨Z515,Z1583,(R u120 Z2840 120),Z4077⟩,⟨Z776,Z1846,Z3335,Z776⟩,⟨(R u85 Z1062 85),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3883,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1142 21),Z2254,Z3916⟩,⟨(R Z296 u69 69),(R u92 Z1437 92),(R Z2645 u123 123),Z4017⟩,⟨Z556,Z1659,(R u121 Z2943 121),Z4106⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),Z3545,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1213,Z2401,Z3935⟩,⟨(R Z405 u80 80),Z1527,(R u120 Z2679 120),Z4038⟩,⟨Z651,(R u106 Z1758 106),Z3155,Z4139⟩,⟨Z946,(R u101 Z2000 101),Z3656,Z946⟩⟩,⟨⟨Z141,(R u121 Z1265 121),Z2428,(R Z3958 u124 124)⟩,⟨(R u106 Z495 106),Z1547,(R u120 Z2794 120),Z4058⟩,⟨(R (R Z721 u80 80) u110 110),Z1810,(R (R Z3260 u123 123) u128 128),Z4167⟩,⟨(R Z1013 u28 28),(R u120 Z2054 120),Z3825,(R Z1013 u28 28)⟩⟩,⟨⟨Z179,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2588 u122 122),Z3979⟩,⟨Z522,Z1588,Z2850,Z4083⟩,⟨(R u16 Z782 16),Z1865,Z3351,(R u16 Z782 16)⟩,⟨(R u21 Z1077 21),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3896,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1159 85),Z2267,Z3920⟩,⟨Z335,(R (R u92 Z1445 92) u124 124),Z2650,Z4022⟩,⟨Z560,(R u101 (R u65 Z1698 65) 101),(R u58 (R u57 Z2948 57) 58),Z4113⟩,⟨Z922,(R Z1957 u110 110),Z3572,Z922⟩⟩,⟨⟨Z88,(R u120 Z1217 120),Z2413,Z3940⟩,⟨(R u65 Z443 65),Z1533,Z2689,Z4043⟩,⟨Z660,Z1773,(R (R Z3206 u122 122) u128 128),(R Z4145 u124 124)⟩,⟨Z971,Z2042,Z3719,Z971⟩⟩,⟨⟨Z159,(R u121 Z1277 121),(R u16 Z2444 16),Z3963⟩,⟨(R u106 Z500 106),Z1557,Z2799,Z4066⟩,⟨Z763,Z1817,Z3318,Z763⟩,⟨(R u92 Z1020 92),(R u121 (R u106 Z2093 106) 121),Z3861,(R u92 Z1020 92)⟩⟩,⟨⟨Z184,(R u92 Z1373 92),(R Z2593 u122 122),Z3985⟩,⟨Z539,Z1595,(R u120 Z2892 120),Z4087⟩,⟨(R u16 Z786 16),Z1869,Z3417,(R u16 Z786 16)⟩,⟨(R u85 Z1106 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3901,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1169 85),(R u101 Z2322 101),Z3925⟩,⟨(R Z347 u69 69),(R u85 Z1481 85),Z2657,Z4027⟩,⟨(R u92 Z601 92),Z1728,(R u58 (R u57 Z2955 57) 58),Z4128⟩,⟨Z927,(R u101 Z1985 101),Z3579,Z927⟩⟩,⟨⟨(R u65 Z118 65),Z1222,Z2417,Z3945⟩,⟨Z459,Z1539,(R u101 (R u85 Z2736 85) 101),Z4049⟩,⟨(R Z670 u69 69),Z1796,Z3211,(R Z4151 u124 124)⟩,⟨Z981,Z2046,Z3756,Z981⟩⟩,⟨⟨Z163,Z1319,(R (R (R Z2485 u80 80) u110 110) u128 128),Z3967⟩,⟨(R u106 Z504 106),Z1566,(R Z2830 u56 56),Z4071⟩,⟨(R Z772 u80 80),(R Z1842 u44 44),Z3325,(R Z772 u80 80)⟩,⟨Z1038,(R u121 Z2106 121),Z3866,Z1038⟩⟩,⟨⟨Z191,(R u92 Z1422 92),(R (R Z2616 u49 49) u59 59),Z3997⟩,⟨Z544,Z1599,(R u120 Z2908 120),(R Z4097 u124 124)⟩,⟨(R u16 Z790 16),(R u101 Z1890 101),Z3506,(R u16 Z790 16)⟩,⟨(R u85 Z1110 85),(R Z2217 u123 123),Z3905,(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1130 21),(R u106 Z2250 106),Z3911⟩,⟨Z289,(R u92 Z1431 92),(R Z2641 u123 123),(R Z4011 u124 124)⟩,⟨Z551,(R (R Z1628 u28 28) u64 64),(R u121 Z2940 121),Z4102⟩,⟨(R u16 Z795 16),(R u101 Z1898 101),Z3517,(R u16 Z795 16)⟩⟩,⟨⟨(R u65 Z66 65),Z1193,Z2392,Z3931⟩,⟨(R Z401 u80 80),(R u85 Z1493 85),(R u120 Z2674 120),Z4035⟩,⟨Z645,Z1754,(R u121 Z3143 121),Z4134⟩,⟨Z943,(R u101 Z1996 101),Z3649,Z943⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1227 120),Z2425,Z3952⟩,⟨(R u106 Z489 106),Z1544,(R u120 Z2791 120),Z4055⟩,⟨(R Z718 u80 80),Z1801,Z3257,Z4159⟩,⟨Z1008,(R u120 Z2051 120),Z3818,Z1008⟩⟩,⟨⟨Z176,(R Z1339 u122 122),Z2541,Z3973⟩,⟨Z516,Z1584,(R u120 Z2841 120),Z4078⟩,⟨(R u16 Z778 16),Z1847,Z3337,(R u16 Z778 16)⟩,⟨(R u85 Z1064 85),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3884,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1156 85),(R u106 Z2260 106),Z3917⟩,⟨(R Z298 u69 69),(R (R u92 Z1442 92) u124 124),(R Z2646 u123 123),Z4018⟩,⟨Z557,(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),Z4107⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1934 101),Z3563,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1214,Z2409,(R Z3937 u124 124)⟩,⟨(R (R Z429 u25 25) u41 41),Z1529,(R u120 Z2680 120),Z4040⟩,⟨Z654,Z1761,Z3158,Z4140⟩,⟨Z959,Z2009,Z3658,Z959⟩⟩,⟨⟨Z150,(R u121 Z1268 121),Z2429,Z3959⟩,⟨Z497,Z1548,(R u120 Z2795 120),(R Z4062 u124 124)⟩,⟨(R (R Z723 u80 80) u110 110),Z1811,(R (R Z3262 u123 123) u128 128),(R (R Z723 u80 80) u110 110)⟩,⟨(R Z1014 u28 28),Z2055,Z3830,(R Z1014 u28 28)⟩⟩,⟨⟨Z180,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2589 u122 122),Z3980⟩,⟨Z528,Z1589,Z2851,Z4084⟩,⟨(R u16 Z783 16),Z1866,Z3352,(R u16 Z783 16)⟩,⟨(R u85 Z1103 85),Z2170,Z3897,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1166 85),(R Z2274 u124 124),Z3922⟩,⟨Z343,(R (R u92 Z1446 92) u124 124),Z2651,Z4024⟩,⟨Z565,(R u101 (R u65 Z1703 65) 101),(R u58 (R u57 Z2950 57) 58),Z4124⟩,⟨Z924,(R u37 Z1959 37),Z3575,Z924⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1218 120),Z2414,Z3941⟩,⟨(R u65 Z447 65),Z1536,(R u120 Z2692 120),Z4044⟩,⟨Z663,Z1785,(R (R (R Z3207 u110 110) u122 122) u128 128),Z4146⟩,⟨Z972,(R u120 Z2043 120),Z3721,Z972⟩⟩,⟨⟨Z160,(R u121 Z1280 121),(R (R Z2482 u110 110) u128 128),Z3964⟩,⟨(R u106 Z501 106),Z1559,Z2804,Z4067⟩,⟨Z764,Z1818,Z3319,Z764⟩,⟨(R u92 Z1026 92),(R u121 (R u106 Z2096 106) 121),Z3862,(R u92 Z1026 92)⟩⟩,⟨⟨Z185,(R u92 Z1375 92),Z2594,Z3987⟩,⟨Z541,Z1596,(R u120 Z2897 120),Z4088⟩,⟨(R u16 Z787 16),Z1870,Z3432,(R u16 Z787 16)⟩,⟨(R u85 Z1107 85),(R (R Z2195 u44 44) u59 59),Z3902,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1170 85),(R Z2325 u110 110),Z3926⟩,⟨(R Z349 u69 69),(R u85 Z1482 85),Z2661,(R Z4031 u124 124)⟩,⟨(R u92 Z605 92),(R u106 Z1749 106),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R Z4130 u124 124)⟩,⟨Z929,(R u101 Z1986 101),Z3613,Z929⟩⟩,⟨⟨(R u65 Z125 65),(R u120 Z1223 120),Z2418,Z3946⟩,⟨Z471,Z1540,(R u101 (R u85 Z2742 85) 101),Z4050⟩,⟨Z671,Z1797,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4152⟩,⟨Z982,(R u120 Z2047 120),Z3763,Z982⟩⟩,⟨⟨Z172,(R u92 Z1325 92),(R (R Z2486 u80 80) u128 128),Z3968⟩,⟨(R u106 Z505 106),Z1572,(R u120 Z2837 120),Z4072⟩,⟨(R Z773 u80 80),(R Z1843 u44 44),Z3327,(R Z773 u80 80)⟩,⟨(R u21 Z1049 21),(R u121 Z2109 121),Z3868,(R u21 Z1049 21)⟩⟩,⟨⟨Z284,(R u92 Z1423 92),(R (R Z2618 u49 49) u59 59),Z3999⟩,⟨Z545,Z1600,(R (R u120 Z2909 120) u128 128),(R Z4098 u124 124)⟩,⟨(R u16 Z791 16),(R u101 Z1891 101),Z3508,(R u16 Z791 16)⟩,⟨(R u85 Z1111 85),(R Z2219 u123 123),Z3906,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1131 21),(R u106 Z2251 106),Z3913⟩,⟨Z293,(R u92 Z1432 92),(R Z2642 u123 123),Z4013⟩,⟨Z554,(R u92 Z1643 92),(R u121 Z2941 121),Z4104⟩,⟨(R u16 Z796 16),(R u101 (R Z1904 u69 69) 101),Z3521,(R u16 Z796 16)⟩⟩,⟨⟨(R u65 Z67 65),Z1199,Z2394,Z3932⟩,⟨(R Z403 u80 80),Z1496,Z2676,Z4036⟩,⟨Z647,(R u106 Z1755 106),(R u121 Z3144 121),Z4136⟩,⟨Z944,(R u101 Z1997 101),Z3652,Z944⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1228 120),Z2426,Z3953⟩,⟨Z491,Z1545,(R u120 Z2792 120),Z4056⟩,⟨(R (R Z719 u80 80) u110 110),Z1808,(R (R Z3258 u123 123) u128 128),(R Z4165 u124 124)⟩,⟨(R Z1010 u28 28),Z2052,Z3823,(R Z1010 u28 28)⟩⟩,⟨⟨Z177,Z1341,Z2583,Z3974⟩,⟨Z518,Z1585,(R u120 Z2842 120),Z4079⟩,⟨(R u16 Z780 16),Z1853,Z3339,(R u16 Z780 16)⟩,⟨(R u85 Z1066 85),(R (R u106 Z2167 106) u122 122),Z3886,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),(R u106 Z2262 106),Z3918⟩,⟨Z331,(R (R u92 Z1443 92) u124 124),Z2647,Z4019⟩,⟨Z558,(R u37 (R u1 Z1672 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4111 u124 124)⟩,⟨Z883,(R u101 Z1937 101),Z3569,Z883⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1215 120),Z2411,Z3938⟩,⟨(R u65 Z434 65),Z1530,(R u120 Z2685 120),Z4041⟩,⟨Z656,Z1765,Z3193,Z4141⟩,⟨Z968,Z2011,Z3670,Z968⟩⟩,⟨⟨Z156,(R u121 Z1271 121),Z2432,Z3960⟩,⟨(R u106 Z498 106),Z1551,Z2796,Z4063⟩,⟨Z724,Z1813,(R Z3263 u123 123),Z724⟩,⟨(R Z1015 u28 28),(R u120 Z2056 120),Z3854,(R Z1015 u28 28)⟩⟩,⟨⟨Z181,(R (R Z1366 u28 28) u59 59),(R Z2591 u122 122),Z3981⟩,⟨Z531,Z1591,Z2852,Z4085⟩,⟨(R u16 Z784 16),Z1867,Z3408,(R u16 Z784 16)⟩,⟨(R u85 Z1104 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3898,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1167 85),(R u101 Z2316 101),Z3923⟩,⟨Z344,(R u85 Z1475 85),Z2655,Z4025⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),(R u58 (R u57 Z2951 57) 58),Z4125⟩,⟨Z925,(R u37 Z1961 37),Z3577,Z925⟩⟩,⟨⟨(R u65 Z116 65),Z1220,Z2415,Z3943⟩,⟨(R u65 Z449 65),Z1537,(R Z2697 u124 124),(R Z4047 u124 124)⟩,⟨(R Z665 u69 69),Z1788,(R (R Z3209 u110 110) u122 122),Z4147⟩,⟨Z979,Z2044,Z3722,Z979⟩⟩,⟨⟨Z161,Z1288,(R (R Z2483 u80 80) u110 110),Z3965⟩,⟨Z502,Z1560,Z2806,Z4069⟩,⟨Z766,(R Z1839 u44 44),Z3321,Z766⟩,⟨(R u92 Z1030 92),(R u121 (R u106 Z2100 106) 121),Z3863,(R u92 Z1030 92)⟩⟩,⟨⟨Z186,(R Z1393 u123 123),Z2613,Z3990⟩,⟨Z542,Z1597,(R (R u120 Z2906 120) u128 128),Z4090⟩,⟨(R u16 Z788 16),(R u37 (R Z1888 u5 5) 37),Z3439,(R u16 Z788 16)⟩,⟨(R u85 Z1108 85),(R (R Z2196 u41 41) u59 59),Z3903,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1171 85),Z2382,Z3927⟩,⟨(R Z352 u69 69),(R u85 Z1487 85),Z2662,Z4032⟩,⟨(R u92 Z611 92),Z1750,(R u121 Z3132 121),Z4131⟩,⟨(R Z930 u81 81),(R u101 Z1987 101),Z3619,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1224 120),Z2420,Z3948⟩,⟨(R Z481 u42 42),Z1541,(R u101 (R u85 Z2745 85) 101),Z4051⟩,⟨Z702,Z1798,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4153⟩,⟨(R Z983 u81 81),Z2048,Z3784,(R Z983 u81 81)⟩⟩,⟨⟨Z173,(R u92 Z1326 92),(R (R (R Z2487 u80 80) u110 110) u128 128),Z3969⟩,⟨Z506,Z1580,(R u120 Z2838 120),Z4074⟩,⟨(R Z774 u80 80),(R Z1844 u44 44),Z3328,(R Z774 u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 Z2152 106),Z3880,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z286,(R u92 Z1425 92),Z2626,Z4001⟩,⟨Z547,Z1601,(R (R u120 Z2910 120) u128 128),Z4099⟩,⟨(R u16 Z792 16),(R u101 Z1894 101),Z3512,(R u16 Z792 16)⟩,⟨(R u85 Z1112 85),(R Z2220 u123 123),Z3908,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1133 21),(R u106 Z2253 106),(R Z3915 u124 124)⟩,⟨(R Z294 u69 69),(R u92 Z1434 92),(R Z2644 u123 123),Z4015⟩,⟨Z555,(R (R Z1656 u80 80) u128 128),(R u121 Z2942 121),Z4105⟩,⟨(R u16 Z797 16),(R u37 Z1906 37),Z3525,(R u16 Z797 16)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1206 u56 56),Z2399,Z3933⟩,⟨(R Z404 u80 80),Z1500,Z2677,Z4037⟩,⟨Z648,(R u106 Z1756 106),(R u121 Z3150 121),(R Z4138 u124 124)⟩,⟨Z945,(R u101 Z1998 101),Z3654,Z945⟩⟩,⟨⟨Z139,Z1229,Z2427,Z3954⟩,⟨(R u106 Z492 106),Z1546,(R u120 Z2793 120),Z4057⟩,⟨(R (R Z720 u80 80) u110 110),Z1809,(R (R Z3259 u123 123) u128 128),(R Z4166 u124 124)⟩,⟨(R Z1011 u28 28),(R u120 Z2053 120),Z3824,(R Z1011 u28 28)⟩⟩,⟨⟨Z178,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2586,(R Z3978 u124 124)⟩,⟨Z519,Z1587,Z2849,Z4080⟩,⟨(R u16 Z781 16),Z1855,Z3341,(R u16 Z781 16)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3895,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1158 85),(R u106 Z2264 106),Z3919⟩,⟨Z334,(R (R u92 Z1444 92) u124 124),Z2649,Z4021⟩,⟨Z559,(R u101 (R u65 Z1692 65) 101),(R u58 (R u57 Z2947 57) 58),Z4112⟩,⟨Z896,(R u101 Z1938 101),Z3570,Z896⟩⟩,⟨⟨Z87,Z1216,Z2412,Z3939⟩,⟨(R u65 Z440 65),Z1532,(R u120 Z2686 120),Z4042⟩,⟨Z657,Z1770,(R (R (R Z3205 u110 110) u122 122) u128 128),Z4143⟩,⟨Z969,Z2029,Z3716,Z969⟩⟩,⟨⟨Z158,(R u121 Z1274 121),Z2435,Z3961⟩,⟨Z499,Z1553,Z2797,Z4065⟩,⟨Z761,Z1814,Z3317,Z761⟩,⟨Z1016,(R u120 Z2057 120),Z3858,Z1016⟩⟩,⟨⟨Z182,(R (R Z1367 u25 25) u59 59),(R Z2592 u122 122),Z3983⟩,⟨Z532,Z1592,Z2858,Z4086⟩,⟨(R u16 Z785 16),Z1868,Z3412,(R u16 Z785 16)⟩,⟨(R u85 Z1105 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3900,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1168 85),(R u101 Z2317 101),Z3924⟩,⟨Z346,(R u85 Z1478 85),Z2656,Z4026⟩,⟨(R u92 Z599 92),Z1712,(R u58 (R u57 Z2953 57) 58),Z4126⟩,⟨Z926,(R u37 Z1970 37),Z3578,Z926⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1221 120),Z2416,Z3944⟩,⟨Z455,Z1538,(R u37 (R u21 Z2716 21) 37),Z4048⟩,⟨(R Z669 u69 69),Z1791,(R (R (R Z3210 u110 110) u122 122) u128 128),Z4148⟩,⟨Z980,(R u120 Z2045 120),Z3724,Z980⟩⟩,⟨⟨Z162,(R (R Z1309 u25 25) u28 28),(R (R (R Z2484 u80 80) u110 110) u128 128),Z3966⟩,⟨(R u106 Z503 106),Z1563,(R Z2829 u56 56),Z4070⟩,⟨(R Z771 u80 80),(R Z1840 u44 44),Z3323,(R Z771 u80 80)⟩,⟨(R u92 Z1032 92),(R u121 Z2102 121),Z3864,(R u92 Z1032 92)⟩⟩,⟨⟨Z187,(R u92 Z1421 92),(R (R Z2615 u49 49) u59 59),Z3993⟩,⟨Z543,Z1598,(R (R u120 Z2907 120) u128 128),Z4092⟩,⟨(R u16 Z789 16),(R u101 Z1889 101),Z3505,(R u16 Z789 16)⟩,⟨(R u85 Z1109 85),Z2205,Z3904,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1180,Z2388,Z3928⟩,⟨Z395,(R u85 Z1488 85),Z2667,Z4033⟩,⟨(R Z613 u80 80),(R u106 Z1752 106),(R u121 Z3137 121),Z4132⟩,⟨(R Z932 u81 81),(R u101 Z1988 101),Z3620,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z127 65),Z1225,Z2421,Z3949⟩,⟨(R Z484 u42 42),Z1542,(R u101 (R u85 Z2746 85) 101),Z4052⟩,⟨Z705,Z1799,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4157 u124 124)⟩,⟨(R Z985 u81 81),(R u120 Z2049 120),Z3789,(R Z985 u81 81)⟩⟩,⟨⟨Z174,(R u92 Z1328 92),(R u121 Z2516 121),Z3971⟩,⟨Z512,Z1582,(R u120 Z2839 120),(R Z4076 u124 124)⟩,⟨(R Z775 u80 80),Z1845,Z3333,(R Z775 u80 80)⟩,⟨(R u85 Z1060 85),(R u106 Z2158 106),Z3881,(R u85 Z1060 85)⟩⟩,⟨⟨Z287,(R u92 Z1426 92),Z2627,Z4003⟩,⟨Z548,Z1606,(R (R u120 Z2911 120) u128 128),Z4100⟩,⟨(R u16 Z793 16),(R u101 Z1895 101),Z3514,(R u16 Z793 16)⟩,⟨Z1128,(R Z2221 u123 123),Z3909,Z1128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
