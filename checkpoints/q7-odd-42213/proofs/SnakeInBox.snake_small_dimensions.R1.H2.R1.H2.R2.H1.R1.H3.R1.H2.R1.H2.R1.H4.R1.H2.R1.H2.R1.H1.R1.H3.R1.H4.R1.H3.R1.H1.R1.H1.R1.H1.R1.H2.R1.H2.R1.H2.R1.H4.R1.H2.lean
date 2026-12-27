import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s2360885 : Store4 := (node (node (node (node (node (lf 548869) (lf 1026932878448541828) (lf 138548129792016) (lf 548869)) (node (lf 99516339626131) (lf 139103053717709) (lf 12214362166) (lf 99516339626131)) (node (lf 88859811120685952352403462) (lf 9298240007368015970476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 846777897163456660) (lf 3514795) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 13221601413) (lf 14027432133) (lf 10940022812) (lf 13221601413)) (node (lf 12282175639) (lf 131407277777123) (lf 16107044931) (lf 12282175639)) (node (lf 101716705222823) (lf 1859795) (lf 101716705222823) (lf 101716705222823)) (node (lf 136901614280857) (lf 3408193) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 2751668233) (lf 14295916691) (lf 12214255646) (lf 2751668233)) (node (lf 253981) (lf 7047258153) (lf 131956697071716) (lf 253981)) (node (lf 15906349229) (lf 68726792364093) (lf 15906349229) (lf 15906349229)) (node (lf 68723570810925) (lf 3440993) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 10134659219) (lf 14564253847) (lf 786467) (lf 10134659219)) (node (lf 1859747) (lf 893035) (lf 1859747) (lf 1859747)) (node (lf 1080961229026328744) (lf 2056431) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12819325111) (lf 3449251) (lf 12819325111) (lf 12819325111)))) (node (node (node (lf 1204357) (lf 12027736546106338197510) (lf 92369177608216) (lf 1204357)) (node (lf 99516339658901) (lf 193520556802128) (lf 125356540198966) (lf 99516339658901)) (node (lf 127005875314855) (lf 16175194287) (lf 127005875314855) (lf 127005875314855)) (node (lf 855785096552530070) (lf 3522841) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 7231862348606289805445) (lf 14832738501) (lf 10469531676) (lf 7231862348606289805445)) (node (lf 1261021641035644936) (lf 1071984270166999238) (lf 16913031292) (lf 1261021641035644936)) (node (lf 8560118009301034107016) (lf 991335) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12685107355) (lf 3162439) (lf 12685107355) (lf 12685107355))) (node (node (lf 84122371432581) (lf 186923151433796) (lf 15301640222) (lf 84122371432581)) (node (lf 6509813777) (lf 8121032745) (lf 138554572243056) (lf 6509813777)) (node (lf 12819243183) (lf 1711436585126035516) (lf 12819243183) (lf 12819243183)) (node (lf 139100906021021) (lf 3391845) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 29139004465171) (lf 14564368537) (lf 16644333688) (lf 29139004465171)) (node (lf 55528894308389) (lf 1941613) (lf 55528894308389) (lf 55528894308389)) (node (lf 12550856883) (lf 140754267521214) (lf 12550856883) (lf 12550856883)) (node (lf 1597507) (lf 3187075) (lf 1597507) (lf 1597507)))) (node (node (node (lf 1335431) (lf 1477237857080344584) (lf 116558433779736) (lf 1335431)) (node (lf 117110136316053) (lf 1603338648727093284) (lf 14227767363) (lf 117110136316053)) (node (lf 6715398561535624495238) (lf 13577312605488242360368) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 101717107974313) (lf 3522857) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 11208302727) (lf 7449731143) (lf 125354795368476) (lf 11208302727)) (node (lf 972878684850667668) (lf 1071983720075411622) (lf 15301640288) (lf 972878684850667668)) (node (lf 1532079) (lf 25233924200) (lf 1532079) (lf 1532079)) (node (lf 1548349) (lf 3539273) (lf 1548349) (lf 1548349))) (node (node (lf 756688309946753156) (lf 990910679573217476) (lf 16107044894) (lf 756688309946753156)) (node (lf 794653) (lf 136905372803303) (lf 794653) (lf 794653)) (node (lf 16040583343) (lf 1153060609606910140) (lf 16040583343) (lf 16040583343)) (node (lf 139100905906333) (lf 3178861) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 46732801155093) (lf 1810525) (lf 116559507521576) (lf 46732801155093)) (node (lf 99517145063557) (lf 110016824868412175078228012) (lf 99517145063557) (lf 99517145063557)) (node (lf 169328817643540) (lf 141304224751857) (lf 169328817643540) (lf 169328817643540)) (node (lf 1630403) (lf 3473789) (lf 1630403) (lf 1630403)))) (node (node (node (lf 873787397950718084) (lf 1679555) (lf 131951596797976) (lf 873787397950718084)) (node (lf 100615582834835) (lf 1044961022799544484) (lf 15302418532) (lf 100615582834835)) (node (lf 10920940892388331929608) (lf 9445818464107210014896) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 136901614297257) (lf 3391797) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1122313) (lf 6510223377) (lf 286750) (lf 1122313)) (node (lf 12483526811) (lf 7584161893) (lf 16107044960) (lf 12483526811)) (node (lf 12685025453) (lf 136904768684216) (lf 12685025453) (lf 12685025453)) (node (lf 4094074909) (lf 3424597) (lf 4094074909) (lf 4094074909))) (node (node (lf 792713258540826760) (lf 990910679573102740) (lf 12215148598) (lf 792713258540826760)) (node (lf 319523) (lf 136904835899561) (lf 319523) (lf 319523)) (node (lf 3288703017) (lf 17249034479) (lf 3288703017) (lf 3288703017)) (node (lf 4228341791) (lf 3457393) (lf 4228341791) (lf 4228341791))) (node (node (lf 83418980732527781374738436) (lf 68725987057749) (lf 138549740404776) (lf 83418980732527781374738436)) (node (lf 125906229436549) (lf 139104396091565) (lf 125906229436549) (lf 125906229436549)) (node (lf 846777897163571364) (lf 3293443) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 125908377247941) (lf 92368640737296) (lf 125908377247941) (lf 125908377247941))))) (node (node (node (node (lf 548883) (lf 1026937276495052932) (lf 85772107743256) (lf 548883)) (node (lf 117108525670547) (lf 121510330736797) (lf 13087719478) (lf 117108525670547)) (node (lf 100617059377319) (lf 1957999) (lf 100617059377319) (lf 100617059377319)) (node (lf 1499191) (lf 3547567) (lf 1499191) (lf 1499191))) (node (node (lf 11074183301) (lf 14832771277) (lf 92369446043676) (lf 11074183301)) (node (lf 12282159251) (lf 131407277777063) (lf 16643981379) (lf 12282159251)) (node (lf 8560118009301034123428) (lf 1859763) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 136901614182553) (lf 3473729) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 79790579942186610048679940) (lf 1728659) (lf 1597470) (lf 79790579942186610048679940)) (node (lf 253977) (lf 8121098345) (lf 138553766936676) (lf 253977)) (node (lf 15906218125) (lf 208915598770268) (lf 15906218125) (lf 15906218125)) (node (lf 68723570810909) (lf 3473761) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 14161191059) (lf 14161600663) (lf 1335392) (lf 14161191059)) (node (lf 1351717) (lf 1941739) (lf 1351717) (lf 1351717)) (node (lf 12282405043) (lf 16846282943) (lf 12282405043) (lf 12282405043)) (node (lf 12819292335) (lf 3473785) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 1335429) (lf 15503777927) (lf 100065759117336) (lf 1335429)) (node (lf 117108525703317) (lf 15504023779) (lf 126456051843126) (lf 117108525703317)) (node (lf 127005875364007) (lf 16040911023) (lf 127005875364007) (lf 127005875364007)) (node (lf 828762948696850582) (lf 3309863) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 2617319431) (lf 15906480325) (lf 13087506460) (lf 2617319431)) (node (lf 101715094462613) (lf 1071984270166999206) (lf 14227865684) (lf 101715094462613)) (node (lf 10994736881380318609442) (lf 991287) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 16845873339) (lf 3408201) (lf 16845873339) (lf 16845873339))) (node (node (lf 92918464454789) (lf 186923151433748) (lf 15435874334) (lf 92918464454789)) (node (lf 794655) (lf 132506789404901) (lf 138555109113976) (lf 794655)) (node (lf 11879702671) (lf 139105067180253) (lf 11879702671) (lf 11879702671)) (node (lf 103915996946589) (lf 3457381) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 46732801122323) (lf 16711884953) (lf 16912769148) (lf 46732801122323)) (node (lf 55528894275589) (lf 68727060930661) (lf 55528894275589) (lf 55528894275589)) (node (lf 12282388627) (lf 17249050873) (lf 12282388627) (lf 12282388627)) (node (lf 565315) (lf 3391869) (lf 565315) (lf 565315)))) (node (node (node (lf 1597575) (lf 1477237857751449608) (lf 10201333784) (lf 1597575)) (node (lf 99516339626117) (lf 13134568226422339960868) (lf 786499) (lf 99516339626117)) (node (lf 8486285992611741450374) (lf 13577312604388730732592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101717107974297) (lf 3162411) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 13355786375) (lf 1712209) (lf 131951865233436) (lf 13355786375)) (node (lf 7969822186296669536392) (lf 1908841) (lf 15435874400) (lf 7969822186296669536392)) (node (lf 1925295) (lf 140754200363224) (lf 1925295) (lf 1925295)) (node (lf 8389107771) (lf 3244363) (lf 8389107771) (lf 8389107771))) (node (node (lf 86321394720901) (lf 990910679573217428) (lf 16643981342) (lf 86321394720901)) (node (lf 204817) (lf 132506789404841) (lf 204817) (lf 204817)) (node (lf 16040452239) (lf 1153060609606779068) (lf 16040452239) (lf 16040452239)) (node (lf 1135011022429847708) (lf 3309933) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 29139004465157) (lf 53332555817045) (lf 11275075624) (lf 29139004465157)) (node (lf 125906229469349) (lf 139104396091621) (lf 125906229469349) (lf 125906229469349)) (node (lf 169328347742228) (lf 141304157634800) (lf 169328347742228) (lf 169328347742228)) (node (lf 1728707) (lf 3539325) (lf 1728707) (lf 1728707)))) (node (node (node (lf 10000343173) (lf 15705145538) (lf 136349643374616) (lf 10000343173)) (node (lf 10268893331) (lf 1062975421309026468) (lf 15435874371) (lf 10268893331)) (node (lf 10920940892388331913224) (lf 8892402629997261095088) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 136901614297241) (lf 3424565) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 2751537159) (lf 7583965201) (lf 1335326) (lf 2751537159)) (node (lf 12483518610) (lf 62129454227497) (lf 16643981408) (lf 12483518610)) (node (lf 15906250925) (lf 2072827) (lf 15906250925) (lf 15906250925)) (node (lf 8389107765) (lf 3490133) (lf 8389107765) (lf 8389107765))) (node (node (lf 936828446616682632) (lf 1777875) (lf 548899) (lf 936828446616682632)) (node (lf 1351843) (lf 136905372803241) (lf 1351843) (lf 1351843)) (node (lf 7583703081) (lf 2105583) (lf 7583703081) (lf 7583703081)) (node (lf 4228309039) (lf 3482023) (lf 4228309039) (lf 4228309039))) (node (node (lf 86321931657363) (lf 53332555767837) (lf 12080144436) (lf 86321931657363)) (node (lf 8412490009117514285188) (lf 139104127590605) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 846777897163571348) (lf 3416479) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 125907840311429) (lf 9664462864) (lf 125907840311429) (lf 125907840311429))))) (node (node (node (node (lf 9518817198302440767492) (lf 1630279) (lf 10200793112) (lf 9518817198302440767492)) (node (lf 117110136283283) (lf 139103053717661) (lf 116560447045686) (lf 117110136283283)) (node (lf 127005338443943) (lf 62129856897103) (lf 127005338443943) (lf 127005338443943)) (node (lf 101717107859607) (lf 3178761) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 13221666949) (lf 15906513101) (lf 98966515908636) (lf 13221666949)) (node (lf 12282159239) (lf 128108608413863) (lf 16644595832) (lf 12282159239)) (node (lf 8560118005452542083208) (lf 1728691) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 833265998702641304) (lf 3522881) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 84122371432583) (lf 1744981) (lf 14227767326) (lf 84122371432583)) (node (lf 6509813785) (lf 66528037642281) (lf 138553901154406) (lf 6509813785)) (node (lf 7449468967) (lf 208915598770236) (lf 7449468967) (lf 7449468967)) (node (lf 103916399665309) (lf 3490145) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 7748434236364146507923) (lf 118761350283414) (lf 15302156388) (lf 7748434236364146507923)) (node (lf 29140078370853) (lf 1958123) (lf 29140078370853) (lf 29140078370853)) (node (lf 12550840499) (lf 2056383) (lf 12550840499) (lf 12550840499)) (node (lf 499761) (lf 3506553) (lf 499761) (lf 499761)))) (node (node (node (lf 1597573) (lf 126457193447558) (lf 10201096216) (lf 1597573)) (node (lf 99516071190661) (lf 1876069) (lf 131953610063926) (lf 99516071190661)) (node (lf 127005338427527) (lf 1974385) (lf 127005338427527) (lf 127005338427527)) (node (lf 855785096552431766) (lf 3408169) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 4764803079) (lf 15906611405) (lf 116558702215196) (lf 4764803079)) (node (lf 828746454143238280) (lf 1044962122311188646) (lf 125358553464916) (lf 828746454143238280)) (node (lf 1433773) (lf 843831) (lf 1433773) (lf 1433773)) (node (lf 12550824091) (lf 3424585) (lf 12550824091) (lf 12550824091))) (node (node (lf 92919001325701) (lf 186922681532436) (lf 876574) (lf 92919001325701)) (node (lf 237593) (lf 136904835916005) (lf 237593) (lf 237593)) (node (lf 12819226791) (lf 139105067180221) (lf 12819226791) (lf 12819226791)) (node (lf 139100905971885) (lf 3506533) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 29139004497941) (lf 136903762026649) (lf 11274838056) (lf 29139004497941)) (node (lf 99517413531813) (lf 68727060930605) (lf 99517413531813) (lf 99517413531813)) (node (lf 12550824083) (lf 17249050865) (lf 12550824083) (lf 12550824083)) (node (lf 581699) (lf 3416479) (lf 581699) (lf 581699)))) (node (node (node (lf 1335443) (lf 1477237857751433224) (lf 125354526933016) (lf 1335443)) (node (lf 117110136283269) (lf 1062977070778040516) (lf 1597536) (lf 117110136283269)) (node (lf 26940786647049) (lf 141303419347121) (lf 26940786647049) (lf 26940786647049)) (node (lf 136901614297269) (lf 3244331) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 13355901063) (lf 7583965263) (lf 136349911810076) (lf 13355901063)) (node (lf 972878684850667656) (lf 8121032807) (lf 876640) (lf 972878684850667656)) (node (lf 1053944579064430754) (lf 140754200363192) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 68723570860085) (lf 3293515) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 112710479126669) (lf 972894631594852500) (lf 16912449566) (lf 112710479126669)) (node (lf 794649) (lf 136904835915945) (lf 794649) (lf 794649)) (node (lf 1450033) (lf 1139548160517701820) (lf 1450033) (lf 1450033)) (node (lf 1564735) (lf 3408241) (lf 1564735) (lf 1564735))) (node (node (lf 46732801187861) (lf 68725718605909) (lf 125355600674856) (lf 46732801187861)) (node (lf 125905424130181) (lf 132507057823949) (lf 125905424130181) (lf 125905424130181)) (node (lf 1387141674136010772) (lf 3227907) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1613893) (lf 83572547584016) (lf 1613893) (lf 1613893)))) (node (node (node (lf 11074084997) (lf 1679437) (lf 138548666662936) (lf 11074084997)) (node (lf 100615582834823) (lf 1062977070777794724) (lf 876611) (lf 100615582834823)) (node (lf 101716168335525) (lf 9445818464107209818288) (lf 101716168335525) (lf 101716168335525)) (node (lf 101716973658265) (lf 3506485) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 1677860873) (lf 16107839692) (lf 11274616862) (lf 1677860873)) (node (lf 990878240020267148) (lf 8121032805) (lf 16912449632) (lf 990878240020267148)) (node (lf 12684992677) (lf 2056379) (lf 12684992677) (lf 12684992677)) (node (lf 8389107757) (lf 3318163) (lf 8389107757) (lf 8389107757))) (node (node (lf 936845489248256136) (lf 14564352199) (lf 1335363) (lf 936845489248256136)) (node (lf 1368227) (lf 1117024664621465768) (lf 1368227) (lf 1368227)) (node (lf 62125695639569) (lf 17248936127) (lf 62125695639569) (lf 62125695639569)) (node (lf 4228309023) (lf 3539313) (lf 4228309023) (lf 4228309023))) (node (node (lf 99516071190675) (lf 68725718556749) (lf 116560312827956) (lf 99516071190675)) (node (lf 1368103) (lf 139104127590573) (lf 1368103) (lf 1368103)) (node (lf 828761849185206420) (lf 3449251) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 125908377182341) (lf 131951059927056) (lf 125908377182341) (lf 125908377182341))))) (node (node (node (node (lf 1106053) (lf 5302181895) (lf 10939990040) (lf 1106053)) (node (lf 86321931657349) (lf 139103053652125) (lf 12214599734) (lf 86321931657349)) (node (lf 100616656707719) (lf 16175194343) (lf 100616656707719) (lf 100616656707719)) (node (lf 855785096552530086) (lf 3178773) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 13221798021) (lf 14027432077) (lf 100066027552796) (lf 13221798021)) (node (lf 1253401) (lf 127008828350631) (lf 16912449603) (lf 1253401)) (node (lf 8560118009301034123400) (lf 137454121795762) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12819341499) (lf 3547567) (lf 12819341499) (lf 12819341499))) (node (node (lf 92919001325703) (lf 51132995510293) (lf 786462) (lf 92919001325703)) (node (lf 253969) (lf 7584161833) (lf 136355548954736) (lf 253969)) (node (lf 11879702695) (lf 208915598639164) (lf 11879702695) (lf 11879702695)) (node (lf 139100906021045) (lf 3514795) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1220629) (lf 16711885013) (lf 1925283) (lf 1220629)) (node (lf 55528357437477) (lf 2056427) (lf 55528357437477) (lf 55528357437477)) (node (lf 12148170899) (lf 1958079) (lf 12148170899) (lf 12148170899)) (node (lf 175926021685296) (lf 3539321) (lf 175926021685296) (lf 175926021685296)))) (node (node (node (lf 1204359) (lf 1477237857751449668) (lf 13087473688) (lf 1204359)) (node (lf 117108257235077) (lf 1603340847951945796) (lf 138550679928886) (lf 117108257235077)) (node (lf 127005875298439) (lf 13577312605488510992432) (lf 127005875298439) (lf 127005875298439)) (node (lf 855784546461073558) (lf 3506473) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 10134560903) (lf 15906480269) (lf 10469769244) (lf 10134560903)) (node (lf 972861642219094152) (lf 1071984270166769830) (lf 131955623329876) (lf 972861642219094152)) (node (lf 1532077) (lf 2039929) (lf 1532077) (lf 1532077)) (node (lf 16845856923) (lf 3490121) (lf 16845856923) (lf 16845856923))) (node (node (lf 756688309946753158) (lf 1531274456545656852) (lf 1925150) (lf 756688309946753158)) (node (lf 6509797393) (lf 128108608659625) (lf 6509797393) (lf 6509797393)) (node (lf 11745419407) (lf 1153060609606910172) (lf 11745419407) (lf 11745419407)) (node (lf 139100905971869) (lf 3539301) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 46731190542357) (lf 136354006204568) (lf 13087604776) (lf 46731190542357)) (node (lf 125905692598437) (lf 110016382146554406048989228) (lf 125905692598437) (lf 125905692598437)) (node (lf 169328817643556) (lf 17249018097) (lf 169328817643556) (lf 169328817643556)) (node (lf 1614019) (lf 3441021) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1597587) (lf 12175328519692063703106) (lf 15771828248) (lf 1597587)) (node (lf 1237015) (lf 1062977070778040484) (lf 15301640259) (lf 1237015)) (node (lf 10920940892388331929636) (lf 9445818464107210014928) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 101717107875993) (lf 3309867) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 13356032135) (lf 7584096337) (lf 138548935098396) (lf 13356032135)) (node (lf 972878684850651272) (lf 66528037642341) (lf 1925216) (lf 972878684850651272)) (node (lf 11879686309) (lf 140754200232120) (lf 11879686309) (lf 11879686309)) (node (lf 4094074925) (lf 3391829) (lf 4094074925) (lf 4094074925))) (node (node (lf 11678113926) (lf 990909030104334484) (lf 11275624488) (lf 11678113926)) (node (lf 794641) (lf 136905372803301) (lf 794641) (lf 794641)) (node (lf 3288719401) (lf 1153060608667254972) (lf 3288719401) (lf 3288719401)) (node (lf 4228341815) (lf 3441009) (lf 4228341815) (lf 4228341815))) (node (node (lf 46732801122309) (lf 53332555767885) (lf 131952670539816) (lf 46732801122309)) (node (lf 125906229502117) (lf 139104396091597) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916265447589) (lf 3252619) (lf 103916265447589) (lf 103916265447589)) (node (lf 6778691653) (lf 9663922192) (lf 6778691653) (lf 6778691653)))) (node (node (node (lf 13221568645) (lf 7315497029) (lf 10469228572) (lf 13221568645)) (node (lf 10268893319) (lf 1892455) (lf 1925187) (lf 10268893319)) (node (lf 128104447402149) (lf 9445818464106941382832) (lf 128104447402149) (lf 128104447402149)) (node (lf 136901614280873) (lf 3522869) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 2751602697) (lf 1745107) (lf 12080021534) (lf 2751602697)) (node (lf 990895282651824268) (lf 66527500738601) (lf 15772450916) (lf 990895282651824268)) (node (lf 15906218149) (lf 2072701) (lf 15906218149) (lf 15906218149)) (node (lf 8389107741) (lf 3408225) (lf 8389107741) (lf 8389107741))) (node (node (lf 936845489248239752) (lf 1777863) (lf 1597603) (lf 936845489248239752)) (node (lf 1466531) (lf 1117024664621449384) (lf 1466531) (lf 1466531)) (node (lf 132503030800529) (lf 2105535) (lf 132503030800529) (lf 132503030800529)) (node (lf 4228243487) (lf 3408249) (lf 4228243487) (lf 4228243487))) (node (node (lf 117108257235091) (lf 68725718556701) (lf 12080382004) (lf 117108257235091)) (node (lf 56627600613383) (lf 130307497500845) (lf 56627600613383) (lf 56627600613383)) (node (lf 846776247694688404) (lf 3482023) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 954875284410613892) (lf 136349106503696) (lf 954875284410613892) (lf 954875284410613892))))))
set_option maxRecDepth 65536 in
private def p2360885 : Prog := (q (q (q (q (q (q (q (q (q (w 0x602266c1630311 0xd0a267c09301e2 0xf22268c37d07de 0x1c40b843c987da) (w 0x13561f683ea89a7 0xc8c15543bf877e 0x2fc0d480ba89af 0x20c00c40bb817a)) (q (w 0x2f61288253004a 0xcca0d4c33b069d 0xf841cd44d986d6 0x13761f683b689b7) (w 0xf1226fc1090559 0xf841dc43c5878e 0x138e19d835089c3 0x139621280910859))) (q (q (w 0x85c1cb83bd0769 0x59c0bd44e78256 0x13ae11f825289d3 0x1394044808b08f9) (w 0x1396142825288fb 0x5ea276c2830435 0x4dc09a44ef82c6 0x13c61f68398826f)) (q (w 0x11a623484a50031 0x129614382f706ad 0x5cc1dd83c70739 0x42415744f3849a) (w 0x13d60e7817a855f 0x9320f0c1e10269 0xeea27bc37b076e 0xdac19a44f9878e)))) (q (q (q (w 0x13f6174835689f7 0x4aa27fc3250315 0x68c25d4397872e 0x8a410d450188e6) (w 0x10ec22180188a07 0x110e04f809b0877 0x37406f818b08b1 0x13d60b184f48a0b)) (q (w 0x5c426dc4db07dd 0x13b405e4507868e 0x5d426d8346817b 0x23c03f801889db) (w 0x142e1ea83128a13 0x142412a850304a5 0x3442014503847e 0x37420b80bd0a13))) (q (q (w 0xfb41c6450d847e 0x5bc08b83990a1f 0x1446074815b0576 0x5ba289c0670165) (w 0x8ac18044db89b6 0xe1c1f483928a2b 0x107203cc0790256 0x7c4286438786d6)) (q (w 0x32c202450d806e 0x14661b784188a2f 0x3740f8823f0179 0xfc1fa40bd806e) (w 0x147614a84148a37 0xa5414c813f0601 0x71c0e681348a3f 0xdec1f58346838f))))) (q (q (q (q (w 0xefe1df83468a43 0x5f2291c1fd0a3d 0x99c286452582c6 0x149e0dd83468a1b) (w 0x7d40fb82e90a39 0xedc1f683aa8a3b 0xc4a294c249041e 0xb1c0ad820f0a3a)) (q (w 0x74409a451d8812 0x3a4148452b8392 0x1960b380648a5b 0xa6409d83150a29) (w 0x67c07982970252 0x5b419e83268277 0x97600c825d02db 0xa6408e80f50672))) (q (q (w 0x86c17f822b026a 0xc5601b80dd03e2 0x3d419c825d0269 0xa5c08ec11d01de) (w 0xdc06e81f1062a 0xae428c425d882e 0x92212ec25d082a 0xa6218ac37b076e)) (q (w 0x7d40fb8415023a 0x105c01b80dd03e2 0x107413c82050a52 0x146208ec25d0822) (w 0xa94082811d046e 0xc9a08ec50d054e 0x204274425d82d2 0x133e267801909d3)))) (q (q (q (w 0xaec28ac0e9022d 0x14a604984f48a33 0xa94102811d0a39 0xeb42868411054e) (w 0xdfc1ec83c106fa 0x106411b82890786 0xe1a08ec36b06de 0x1434208811d04f2)) (q (w 0xdf41dc8248823b 0xa421bec34707de 0xcca1bfc0e90582 0xf06152838784be) (w 0x6ec269411d823a 0xeec1c0839d0787 0xeee03882790496 0x1232269c1bb02e1))) (q (q (w 0x472246c48905d6 0x99c199411d81aa 0x51c09081108a1b 0x147619e81348243) (w 0xe041c7815b0231 0xb1c11b8213075e 0xbb617683448703 0xe3c1d7c3c7075d)) (q (w 0xe261c18388871f 0xfba1e3c1f70491 0x93e1a1824f09c2 0xdd61bb83750009) (w 0xeda1bbc1bb0a0d 0x7dc24443b78a1e 0x14be0b181788a1f 0xe7a1c8c3830721)))))) (q (q (q (q (q (w 0x8ac0ff439f8706 0x4ec14b8299003e 0x654292413b81e6 0x38c0fa82988a63) (w 0x4d4121816c8a67 0x3d607a80ef0032 0x4aa0b6c237041d 0x13441dc4395872a)) (q (w 0xece1d982168773 0x13460e581c50269 0x83a1ecc3db07b1 0x130a29ac1f70572) (w 0xdbc264453786d6 0x13dc1d5453986d6 0x7dc12644f780e2 0xa64115821a8a77))) (q (q (w 0x56c28c453d852e 0xc4c1c183dc8a33 0x8c0bd4383874a 0x14fe09e817a87bb) (w 0xfe22a0c1950a5d 0xa5a2a1c041007a 0x7d4126454585fa 0x133e0cf84ce8a8f)) (q (w 0xda2173c2e70a39 0x374090451d8676 0xdec1cc81708243 0x1526133833886f7) (w 0xa622a5c2a5033e 0x6ac0e9454d83fa 0x134426741ab8282 0x2f2267c0dd020a)))) (q (q (q (w 0x5ac19340bd84ce 0x9ac19c454f8482 0x154e0cd82a50aa3 0xfc1c04555823a) (w 0x156613683388aaf 0x8f22adc0cb08a9 0x17602e8059044e 0x474152826b09b1)) (q (w 0xe402e8400844f 0x11e40a783810aae 0xce40d181210222 0x81406e80fd04d6) (w 0x4741b78539006e 0x1762aa8227054a 0xa9402e826b0665 0x68c2ac405d823a))) (q (q (w 0x89e0f885028243 0x6b60d781ad064d 0x11120d7c1bb0a21 0x32c220423d8196) (w 0x11e60cd83388703 0x8dc228450384d6 0x9e41df82890196 0x89a1dfc1bb06de)) (q (w 0x66c0d181110266 0xa9401b80dd0ab2 0x8f2099c11d04d6 0x17602e8133077e) (w 0x10fa099c1a10671 0x9ac09982278196 0xe1c02e811d054a 0x30c223405d854a))))) (q (q (q (q (w 0xcd21c3c413023b 0x8ac14b43bf832a 0x9ac099443f8532 0xd1417482968a23) (w 0xe641f5816f01c6 0x7740f383a107da 0x6ec0d784b1088e 0x56c25e80fd08fe)) (q (w 0x154c24385110972 0xdbc1b582a7054a 0x12aa0d7c3c100ba 0x1b4038842f017a) (w 0x1740d7838680db 0x17425b806c817b 0x6be02080a880db 0x9221ccc23f04a9))) (q (q (w 0x7dc12743b98772 0x12c4037827f05d6 0x133c09d84ab085e 0xa9401b81f10a96) (w 0x12dc1b784b9054e 0x2f4239836b097a 0xd12037c05d0782 0x3d429e413b85d6)) (q (w 0xdbc25c813b0962 0x3d61b584bd096e 0x3d2127c0cd085d 0xfbc01b81f101ba) (w 0x1b40b8839b07c2 0xa94037847f0376 0x4141b584bd054e 0x1741e080bd08e6)))) (q (q (q (w 0x104c280855080db 0x174152832f00da 0x89418c406d817a 0x10408c406f863e) (w 0x92a07ac2c7017b 0xa2c156410584fe 0x4d218fc2cd054f 0x69c0e9439b8616)) (q (w 0x74e01180930a5e 0xf060b183dd0a81 0xf76051824304c9 0xd601a80370315) (w 0xf5a1f5c28b0555 0x53408943d787c2 0x9940c58189006a 0x28428240358142))) (q (q (w 0x2740894035806a 0x61c0c480dd028e 0xc0c10282b087c3 0xa940c543ed81fa) (w 0x140605084cf84ca 0x2c21e5c3db0795 0xce21edc0b50036 0x2240c04505859a)) (q (w 0xeb61eb83ac8a7b 0x4da1ebc10b030d 0xa2c15841378292 0x152e01f82148a83) (w 0x7822a8c10f0315 0x3e40be41e183c6 0x13340a6818a8aa7 0x14fc0be414d82c6))))))) (q (q (q (q (q (q (w 0xe961d383a48a7f 0xaa21d3c1e10999 0x7dc26145558516 0x8360f8820c8aaf) (w 0x8020ffc1ef03fd 0x7bc101420183de 0x44606e81108407 0xc02089c0dd0225)) (q (w 0x36c07d42e385c6 0x6ae1a681aa81f7 0xbc209bc0db026d 0xb8417742f185c2) (w 0x36606c810085df 0xf02080c1ed0411 0x60c01a4209832a 0x161bc8004806b))) (q (q (w 0x85a095c3930255 0xfa41d44217876a 0x4ae1f4812a8603 0x85a002c3bd0009) (w 0x7cc00c4217877a 0x7be0f7801883e7 0x620f4c1e90031 0x86400c41f183e2)) (q (w 0xd3623780188433 0x621bcc4990031 0x120c00c43938952 0xed620780188753) (w 0x621dec4950031 0x5c10d40198856 0xf0622f821a802f 0x86a006c00d0435)))) (q (q (q (w 0x119c1e040138026 0x7a622e81e88437 0xde21a6c4570699 0x11ac1c9437988ca) (w 0xea622c83a88727 0xef21dac4070769 0x108400c43bd88c6 0xd24174829a8033)) (q (w 0xfa6074816e8783 0x264234440789e2 0x136c1a2440f813a 0x6221a2c0e905d6) (w 0xaf4244442183c2 0x6ec0df84248857 0x115e15e84c2884b 0x5e222cc4d50275))) (q (q (w 0x8dc10a41798046 0x85c1e982f088bf 0xbc61168352842f 0xd4e02081f70429) (w 0x125c25382eb051d 0xca426243d383d6 0x119e0f5824888cb 0xe4a234c1f70629)) (q (w 0xd1a237c0a50146 0x8fc12b44838366 0x126601381ee892b 0xde211cc2390429) (w 0xde600680170026 0xf92254c0410235 0x36c24c44db875e 0x73417c84e28933))))) (q (q (q (q (w 0x55c0ac83968abb 0x15761b6855c872f 0xefe168836f077d 0x94c12a82290401) (w 0x14361b7850c8abf 0x8022b0c33b064d 0x99c1294201801a 0xdac2714563847e)) (q (w 0x159e04a85308acb 0x9922b4c279091d 0x9e418a456b8416 0x15be196849a8adb) (w 0x15920bcc17902f5 0x15405f457185e2 0xbdc14081a88ae7 0x15d61b783328353))) (q (q (w 0x124201ec03d0471 0x7ac107423988ce 0x1b4155457783da 0x2da2bdc2a90af3) (w 0x13fc132457d8092 0x124059457f8142 0x2c401780b68b03 0x5f429f80fa805f)) (q (w 0x160e168833481f7 0x1616154805d0555 0xa522c3c28b052d 0xc7a2c4c2cd0516) (w 0xa2c2c2431f821e 0xa2c193458b859a 0xd160dd83448b1b 0x946128802504a5)))) (q (q (q (w 0xcda2c7c0d50925 0x354206459186d6 0x119e13c84668b27 0x7ac0f682c302d9) (w 0x165e19584a28b2b 0x8422ccc2bf0521 0x340f4459b89b6 0x1d40b8459d802e)) (q (w 0x7b416482108b3f 0x3a42cc45a183d6 0x136c198459983d6 0x168616485a10b47) (w 0xca424d45a58082 0x16a614285628b4f 0x164a296c1eb0a59 0xe7c1e745ab8342))) (q (q (w 0x16be0d0817a8b5b 0x9522d8c2810ac5 0x5ba129c2530452 0x9ac2c945ad8b5a) (w 0x16d606884288b67 0xcca2dbc2cd0add 0xb3419945b985a2 0x16f619684808b77)) (q (w 0x9ac2c9c5930925 0x7ac0f6816c8b7f 0xf0e1cf83c282db 0x142a2e0c1ff0531) (w 0x142e1e4815b046e 0x170e236834508f5 0x17160f580710499 0x168a2e3c06702e1)))))) (q (q (q (q (q (w 0x13922e4c5950586 0x172e11f82690116 0x70e04581c30851 0x167624f80130b39) (w 0xb8a18ec1490639 0x68419b41438286 0x6f60de82ec8b9b 0x15ba176c2d10add)) (q (w 0xb8a2b7c46d05aa 0x1fc0f442e38282 0x174616d84a08b9f 0x15da2e9c2d50671) (w 0x16ac24945d5875e 0x16ac2df83368b57 0xdfc2ea83cc8b57 0x16f424d82cd092e))) (q (q (w 0xacc0f585ab08f6 0x12042b78493046e 0x16ae0ad83108adf 0x124c2b785b30665) (w 0x15be0dd83488667 0xeac1e485b707a5 0x1e22dbc2b30aee 0x3440eb81db01ca)) (q (w 0x79c0b7817108ce 0xeac1d2839f09ba 0x56c16385770762 0x6ec19c81a308da) (w 0x163c206813308f6 0x424e845b0b66 0xcfc2db84930006 0x624982370902)))) (q (q (q (w 0xccc000836b094d 0xe04785ce8003 0x1e600085750941 0x425082ed0901) (w 0x62c9826b00f2 0x1e6023804d03d1 0x4ce048826909d5 0x624080010b2d)) (q (w 0x62c0c68169026d 0x4240cb8125024e 0xad4164849b08da 0xa520ebc001093e) (w 0x76e2e484a105ea 0x124a0f4c1630315 0xca424d828b03b6 0x423c84a30b3a))) (q (q (w 0x65c2d0846c83b7 0x168c10842ed8002 0x62a17ac1eb03da 0x11b4084807902d6) (w 0x415a82c90936 0x116e08481248667 0x83401b835f0319 0x120600080a104ca)) (q (w 0xc9424ec35f0311 0xcdc05084818902 0x124a275c0010a0a 0xe405a45758b92) (w 0x164e16585a68b1f 0x76c2cbc5750942 0x128a275c4eb0946 0x76c000819b0b2e))))) (q (q (q (q (w 0x7540f341db89d6 0x165e13581da89d7 0xaa22d0c5c90941 0x1724250830704be) (w 0x124c194849b0516 0x76e2cb84a303b6 0x124c0ed82cb0b41 0x165c25183290936)) (q (w 0x97e03380ac83b7 0x9320ebc33303ad 0xd3a12fc4dd04be 0xcce19d82f306da) (w 0x119c0b684a70942 0x126e08485a682db 0x165e168836f0669 0x16641e483df0661))) (q (q (w 0x128c23682bf857e 0x64c0cd819708f6 0xe622dbc0010b67 0xcc05a45bd84d2) (w 0x8fc13285bd0006 0x16dc00080a104d2 0x10a2019c1db092e 0x19c253847b09ea)) (q (w 0x934233859904f6 0xf7c26e83c90472 0x124400081eb0662 0x126c2364239857a) (w 0xf7a13dc0010472 0x1e4198825f84be 0x9ec236818b02d6 0x124400081eb0472)))) (q (q (q (w 0x40508033057a 0xce0ed84970b6e 0xa9403cc0370419 0x624192833904ca) (w 0x9ac00080a1031a 0x8361af83368313 0x76c24b85b70312 0x124c01984a304d6)) (q (w 0xf4c2e8846c8067 0x62615984970a5a 0x16b20edc58f05e9 0x11b40dd859901d2) (w 0x9ee084818a8473 0xd7e00f80250165 0xb0c251819b0ab1 0x632214c0010566))) (q (q (w 0x22c018842509d6 0x2c405a80910006 0x15dc1d883a50002 0x124c236823702b6) (w 0x10a4136855905b2 0x128c21481da8007 0x128a001c2690006 0x4001819b0aea)) (q (w 0xebc2ca84928007 0x125c15b83d3079a 0x158c0e1847a83b7 0x4ec1a182710266) (w 0xf4c1e583f105d6 0x76c25185590566 0x4ce0018497067e 0x4cc0c981970b85)))))))) (q (q (q (q (q (q (q (w 0xe0008003092e 0x65c23d82390945 0x4ce00081930336 0xe7c01c851302e9) (w 0x101c1e783ab0422 0x9b42ac82b30312 0x7b407482bf0946 0x4cc146833f03d6)) (q (w 0x70e16d85588313 0x20edc2d30b4d 0x5540f341ed8936 0x7b40c6812303aa) (w 0xe941e4829101c6 0x7ac19883e707be 0x128c0ed82bd0002 0x12840c4846d0386))) (q (q (w 0xe9a0aac1330006 0x11ec0b180910a7e 0x424f845d02aa 0x11f427741558266) (w 0x40dd81bf08f6 0x5540c4c1b1048a 0xb5c2ac41338266 0x5542c984a282ab)) (q (w 0xc2508133092e 0x2440b8847a837f 0xe41cf80b300ce 0x9a419882f507ce) (w 0x6240aa84a303ae 0xc2508133092e 0xacc0eb4003837e 0x11ec0dd85c68267)))) (q (q (q (w 0xcc41f3839f0326 0x128c0cb846d0592 0x2bc00080030336 0x66c25182ed0072) (w 0xe13480030002 0xcc1a7822b0b39 0xdb42d041558676 0x124c00184a702aa)) (q (w 0x55414285b482ab 0x55600184a70926 0x128c0cd826d0b21 0xc253800102aa) (w 0xcda001c0010142 0xd7c10185050902 0xc01980a104d6 0xe412f40338002))) (q (q (w 0x7ac09982f50662 0xc24880330946 0x16cc019c0010142 0xebc0b641338002) (w 0x7ac124827107ca 0x128c19883df09ba 0x124c01980010336 0x4cc24b80030922)) (q (w 0x65c251846d0592 0x600080330336 0xe00085a50819 0xfda019c28b09bd) (w 0x145a099c0d70196 0xb0c198415581aa 0x4c00b83b482db 0x1920c4c417001a))))) (q (q (q (q (w 0x1472032c241010a 0x23429f41bf83c2 0x75e17f829a8387 0x2c2019c2cf0065) (w 0x32c23041db80ce 0x137429d41eb8872 0x80e050826483db 0x62a01ac5010069)) (q (w 0x42c1f542398142 0xade183851c84bf 0x15ea15fc22b03fd 0x66419c42d7860e) (w 0xb5e16882d685b7 0x97a176c02703fd 0x4206425f8616 0x50e11781428003))) (q (q (w 0xada117c5c50001 0xcec2b842b786da 0xce6160835285eb 0x14210bc2e1042d) (w 0xbd2027c04f000e 0x10428d405186d6 0x3ae075817285eb 0xbb20b9c1990669)) (q (w 0x12fc1bc42298452 0xd4e046857c85db 0xde604d807d0161 0xaf616182bd0981) (w 0xb9615882e50735 0xdd2125c3410495 0x7ac002434183d6 0xdd60f58394800b)))) (q (q (q (w 0x139a095c1eb0255 0x7ac1cb439583d6 0xb6616c82da83d7 0xe5e13382690835) (w 0xc421cdc4d70315 0x4c1de4311846e 0xec625b8017001a 0x154a1e9c1930299)) (q (w 0x167a1f5c08d0326 0xb2c155440d8372 0x1096074811a882f 0x10a615580370551) (w 0x10e61f383890151 0x113e25b80cb089d 0x7aa22ec12b07a1 0x56408d41eb800a))) (q (q (w 0x56c18940e781ce 0x119e0ad81e688c3 0x2ca236c0530175 0x7dc1bf40b3811e) (w 0x11a613c846886ff 0xe9a1a0c0770681 0x64c0b1818b01ba 0x64c0c5447b889e)) (q (w 0x120608782ac88fb 0x124620e8193091d 0x5d223ec16308f9 0x15520bac0e5036e) (w 0x5ba0dbc2cb060e 0x77c1ba41b5836a 0x3740c3437583b2 0xc1c20b449781be)))))) (q (q (q (q (q (w 0xb2c14a44178516 0x113c09a42958516 0x126e2278522826b 0x134224fc44f0a55) (w 0x113c28f44a1889e 0x4de22781368947 0x71a0f0c44f03c1 0x113c1d341c7889e)) (q (w 0x10862278420874f 0x4a006c44f0019 0x113c00b4013889e 0x8062278200802f) (w 0x5f20dfc44f037d 0xf0206fc0df01b6 0x5c1a6417d83ea 0xbac149434d801a))) (q (q (w 0x1ec04383bc8783 0x5c0098018889f 0x24c1da44a7801a 0xd321dac4030102) (w 0x33421a434d8026 0xcd616a8334886b 0x14f221ac4350835 0x12840c044b7839e)) (q (w 0x9415f44bf8112 0x5fa15fc299052e 0xa2c16b44d18396 0x6341ae84d685af) (w 0xb5413dc10904f6 0x9f413a839489cf 0x117622e82ee84fb 0x79a19ac1990669)))) (q (q (q (w 0x30c22943838706 0x13be065844a89d7 0x13d607481f709e5 0x140617c81390631) (w 0x127c0e88309037d 0x144e1658586837f 0x58219bc19b066d 0x17e02f805b0296)) (q (w 0x79a0a5c3b70499 0x11420b0c4070742 0xba4230424d8186 0xe3e1c7845e876f) (w 0x462072c0e502dd 0x32c25d41198076 0x58c1f5445f88a6 0x12ee0cc84e687d7))) (q (q (w 0x13a20dfc36d037d 0x35428444e7839e 0x1426066841289d3 0x121a28dc24d0831) (w 0x344211451f81aa 0x68c0cc840a8847 0xbc617884e28a47 0x46a271c0d50815)) (q (w 0xdc42dc438f871e 0x15740f082b686e3 0xbe428083508a57 0xdb415b830703c2) (w 0x8840ff42f98676 0x88600b843a83ff 0x20e041824109c9 0x7f42a6802304b1))))) (q (q (q (q (w 0x1396085813486a3 0x7ba0a4c1490269 0x7e410d8013002e 0x12ec0b9421b83fa) (w 0x6fc25244bb85aa 0x8400f805a837f 0x16e0d185d28043 0xa6c14e828b05b9)) (q (w 0x46c0fa82e901c6 0x57401f854b0626 0x576060842e807f 0x7f414d41a3888e) (w 0xfb4188429d81f2 0xeac1ea8515041e 0x1132107c237071a 0x164216ec4b50196))) (q (q (w 0x77422343ab84d6 0x344065841e87db 0x12961638310889b 0xc3a177c21f05dd) (w 0x442280c2eb0576 0xde15582a9006e 0xfda088c2bb0525 0x1392149c0d30186)) (q (w 0x139614582b101ba 0xaa21aac33b06a9 0x39228ac28b059a 0x56c0b040e58382) (w 0xfe11d803e8383 0x12aa296c2cd0531 0x6ec0f3453d8196 0x14f629e84448a97)))) (q (q (q (w 0x116e0cc82d508b5 0x37606e80e10559 0x118a2aac2f30a25 0x54005843b0196) (w 0x32c21d40118022 0xbee17d829a8ab3 0x10fa1a0c06b0681 0x13d2070c0e101b6)) (q (w 0x5f418a443f80e2 0x8642ac83b082fb 0x9d41a345598022 0x956133825484eb) (w 0xb7a2aec2790511 0xb7e15882a90212 0x5de0bb81ab0535 0x6ae03282410359))) (q (q (w 0x2da0d6c1e1031d 0x56c2a5401d803a 0x90611f8254816f 0x8fc013802304a9) (w 0x9e145852c8047 0x95614585790a29 0x15a28ac09b04c9 0x89c23f405782a6)) (q (w 0x89e13581a482a7 0x118202dc26b00b5 0x28c0c543ad875a 0x7f424a446182d6) (w 0x6a61b681a888ff 0x11ec03e80f70a49 0x4e40a4447b8326 0x13540de4139834e))))))) (q (q (q (q (q (q (w 0xb24198414987be 0x2a62a180a8834f 0x1024164803f0831 0x5440c741bd8836) (w 0x90c173832682a3 0x4c400a828b02c6 0x21415f412f825e 0x3dc14b814102fe)) (q (w 0x58c145810b026a 0xc9a098c12f002a 0x184031818f06c6 0xa2c09882ab02c6) (w 0xa5c0a0817e80c3 0x97c09a406381ee 0x54097806100c6 0x7ba00ac1630516))) (q (q (w 0x1562030c2990a9a 0x54030806381f2 0x166c0d340618516 0x182097c0410592) (w 0x82c24040618022 0x69e0fd800c8263 0x18c14c41ef83de 0x4c400a80dd03de)) (q (w 0x69c14c40638516 0x4c400a81f101f2 0x170200ac0630516 0x5400580db01c2) (w 0x2e145813100c2 0x158200ac2ff03c1 0x3dc14d40618486 0x5c00a81e305ce)))) (q (q (q (w 0xc9c20c812f03ea 0x28c1218193031e 0x58c14581f108c2 0x82c15282050022) (w 0xb3426382cf08ee 0x146a031c00b0596 0x36e00582cb07d6 0x37600681fb05f5)) (q (w 0x372031c0db00c5 0xfc1fa40db81f2 0x1842ac403f8812 0x82c0b1828b01b6) (w 0x3762d1821280c3 0x372070c23b05ea 0x8ec07084090a86 0x374069841a81bb))) (q (q (w 0xa6049802881a7 0x15640518015031d 0x38c14d81430052 0xf9c0fa83910236) (w 0xbd40ad8331025e 0x34c1ff83f907ea 0xacc0b1828b009e 0x82c10282cf059a)) (q (w 0x2c1658011054a 0x78407b84d08053 0x58c0518081031e 0x8b405d404f8022) (w 0x3e40fd80930536 0xa402a804f03e2 0x2c15280110516 0x2a401f40298416))))) (q (q (q (q (w 0xe441d783d900be 0xf9c1f283e30712 0x19c00d84350662 0x50c17f822502fe) (w 0x3e40fd829b02ee 0x28c13181f1064e 0xa2c0c3818f012e 0xb3c16682b302c6)) (q (w 0x2c15282cb0022 0x18c03080290416 0xa60de83f48037 0x5600d80110029) (w 0xfe07c81fb0535 0x15641218365064d 0x58c1458015007e 0x7c200ac01b0416))) (q (q (w 0x4400a8017001a 0x11842ac40158416 0x541f581930037 0x5600582a50416) (w 0x7e412b82830171 0x1940d58017047e 0xb8a01fc28b0146 0xa740bf834b045a)) (q (w 0xac2027c47f01f2 0x13a02fc10f06c2 0x21401f404f812a 0xc9c02f804f0ab2) (w 0xb2c0b1828b047e 0x54201fc0150016 0x58c09a84e50216 0xa2027c0150022)))) (q (q (q (w 0x3dc0eb40298526 0x18604e855080bf 0xa6a031c0a10a35 0x3e401281790282) (w 0x1544266855903a6 0xb2c0b1828b00c6 0x2942a840258016 0x58c01285530ab2)) (q (w 0xb2c0c9851a804b 0x9ba012c0250016 0x18e05183dd08f6 0x5400582cd004a) (w 0xb340314025807e 0x18e01f80150016 0x64c032c0610ab1 0x1562042c16307d6))) (q (q (w 0x2560b18553014a 0xa6c02b80210051 0xba4052855901f2 0xc0c2d5830f0466) (w 0xa2c04a81850562 0xf9c1c8815b002a 0xf941d782b3059a 0xb2c0b683e307b2)) (q (w 0x21400582cf004a 0x9fc0be402180c6 0x3d4250841d0806 0x7540c780fd0216) (w 0xa2c0bf81b103ce 0x13540ad801102c6 0x45c07e81ac8053 0xacc0b180e301ee)))))) (q (q (q (q (q (w 0x13a02bc00b0022 0xa204ac1c50396 0x18c042802100ae 0xf9c1ef83a50722) (w 0x86012815b02da 0x1082014c09502fd 0xda202bc1630a7e 0xcf40c782a306e6)) (q (w 0xb340b1804f03c2 0x13e00582cb0022 0x25620480c30879 0xb3c0108063010a) (w 0x30c22240218016 0xfc04280a98822 0x38c01440b98146 0xe4406684a9085a))) (q (q (w 0x64c208816d07ce 0x11c40ad80b900ae 0x4415981630042 0x2c1678025007e) (w 0x79c12584548043 0x63c18181d5061e 0x3d407e80c30562 0xe441d2815b02c6)) (q (w 0xf641ef84dd07ce 0x79a014c33107c6 0xc0c0ea830f0496 0xed408782b1031e) (w 0x58c014841d020a 0xf9c1d2815b00ce 0xf8c1ec83df09ba 0x212014c0a90662)))) (q (q (q (w 0x151c02f40a980fa 0xf7c26e804f069a 0xa2c014847102da 0x9401f80150566) (w 0x2a4033800b059e 0x25c0d740298042 0x13e19883e70712 0x107405281050769)) (q (w 0xcc41ef84dd009e 0x10e40b6404f80ce 0x25402784110082 0x19c0548029012e) (w 0x2c16782b30042 0x1562010c025007e 0x212012c0810126 0xb341f5840f08f6))) (q (q (w 0x13ac20d40298016 0x2c16680210052 0x29406d85588017 0x86051800b0516) (w 0x43c1588367031d 0x5401080db0ab2 0x18c14581630016 0xfec06384468017)) (q (w 0x861058558802b 0x1552014c169026d 0xfe17982950452 0x16e2027c2cd04a9) (w 0x90c28a405f86de 0x15e06f805680c7 0x1312040c2bb041d 0x91c2904085856a))))) (q (q (q (q (w 0x51c01b40938376 0x78201bc31b0556 0xb0c26440958022 0x2a60068558812f) (w 0x7c40f982030751 0x34e05084208173 0x3e407981ff006d 0xb2c14a85130516)) (q (w 0x36e195848e806f 0x109206ec5cd02a5 0xeb419c40df8582 0x3de03a84f481c3) (w 0x3e6046807d0725 0xe4a082c0d50979 0x124208bc09f0136 0x1544232412f8656))) (q (q (w 0x15c0e1807d0726 0x58c050846b01a6 0x34e053812f01b6 0x11421b80cf0801) (w 0x2c405a808901f2 0x132c13581a1097a 0x324200404581a6 0x11408b845506a6)) (q (w 0x132c0d0826b097a 0xfc409d404581a6 0x9f412440b58796 0xf3405a84f90366) (w 0x39c2808145051e 0xaec1c683d5017a 0x2d6020815b05d6 0xce25d82610065)))) (q (q (q (w 0x63a05ec36f0669 0xb9c12e40c984c6 0x82c17240cf826a 0x39e0c9805681a7) (w 0x156207cc3bb02a5 0x27c2b541178ad6 0x3ec03e8558813f 0x2940518558825f)) (q (w 0x4de022841c8147 0x16ea09dc51f0815 0x50e027814186b6 0x50c0a3c26b09c5) (w 0x3e42914143890e 0x7f4116858881f3 0xb3414583510936 0x546145854f0ab2))) (q (q (w 0x141c1ea80930629 0x9e40ad81bb094a 0xc0c0a881698822 0x16141ac800b02a6) (w 0xb5c20c85bb0516 0x11e406a8409083a 0xc7a0a8c2d9059a 0x54400780070042)) (q (w 0x86281841c801f 0x5ac1218361064d 0xa2c2c281310ab2 0x96c0674151859a) (w 0x5de166828b04be 0x5f626483bb095d 0xbfc007801102ed 0x3e0a881fb0b12))))))))) (q (q (q (q (q (q (q (q (w 0x10220bec17d0831 0x5f406a802102d2 0x116c24d85850606 0x3c2518499003e) (w 0x2416b82cd0516 0x2c0a98151000e 0xb62003c2cd0a06 0x4f42b2400f8066)) (q (w 0x13640bb854505fa 0x1c00882cd0516 0x90c2c640078286 0xa2c098849902d6) (w 0xc94064401f859a 0x33c0f0806d0043 0x44166828b04be 0xce2c48027027e))) (q (q (w 0xb3415481770281 0x9c09f80330516 0x3d2013c0110b12 0x81415680fd0296) (w 0x10416384f70422 0x104c255815b00e2 0xa2c13384730972 0xd6400f4033859a)) (q (w 0x16ec166828b052e 0x7c11583b0803f 0x9c0fa804f0066 0x2c0a982cd0a06) (w 0x3c16b8143000e 0x98426f40078286 0x9ec1ae81870646 0x5cc16d81090332)))) (q (q (q (w 0x9841cd400f85aa 0x42416d800f055e 0x109a007c2d50332 0x484271401f81a2) (w 0x51c2434027890a 0x67c07c4033801e 0x121c019848f0ba6 0xcc16a84d9001e)) (q (w 0x3c24382d5004e 0x11040658486801f 0xce15d80e0804f 0x2e2020c34502a5) (w 0x1b611f855f00fe 0x1b41af808f0481 0x8fc13680070ad6 0x23403e806480db))) (q (q (w 0x38c298406582c6 0xf240f683c100ce 0x34421940b983ee 0x70c0f083d70942) (w 0x1064030812f0412 0x58c0ca84b90022 0x9e41e340c9849a 0x149a070c39d09f2)) (q (w 0x3240a9839f07e6 0x3d6003800f004e 0x1b207cc0a3022d 0x9c407a406d8142) (w 0x12bc13380f904a2 0xc940b583e901c2 0x3240a981bb0972 0x13040078477004e))))) (q (q (q (q (w 0xd40aa40e1800e 0x12e41338549047e 0x2840ed84ec806b 0x12bc0be827904d6) (w 0x130407480e1006a 0x13240dd84b908ee 0x3c01380c902a6 0x16041fe4035800e)) (q (w 0x7cc27980d700ce 0xf742bf8265021e 0x2840fb80e90022 0x1562070c43f0832) (w 0xa94105846107b6 0x9ac050850301c2 0x1b2070c43f0832 0x3e2036c0270022))) (q (q (w 0x20e142808304a2 0x1b420c80cd0866 0x3842578267047e 0x11dc25c84c1006a) (w 0x3c01380c902a6 0x5ac2674035800e 0x101a064c0a301f2 0x66c28d40cd8376)) (q (w 0x14f201ac027006a 0x1ac070c4030b52 0x382034c06700d2 0x1ce033807300ee) (w 0x7d412081f70a79 0x10740d8856481c3 0x105207ac415068a 0xac08d40e181c2)))) (q (q (q (w 0x3d4203838d0a32 0x56c20a82bb01d2 0x3640a284a48057 0xf241c883d50a32) (w 0x141c58291079e 0x414f80e10056 0x19c0ad82bb01d2 0xd1420e807300d2)) (q (w 0x102401a8007082a 0x66c0ca8153001e 0x142c0884001804e 0x19c00082e901c2) (w 0x1c20a82bb01d2 0x54c0078409006a 0x6013819b032a 0x1620a84f50a79))) (q (q (w 0xcbc1cb823f0105 0x107400084e9000a 0x1c2048415068a 0x54c0cd8035001e) (w 0x606a8027032a 0x1611f82670105 0xae031805d08c1 0x3e42ac810f09fd)) (q (w 0x284032805680bb 0xac1ed805c80c7 0x9c000826b0142 0x159a000c0d50a2e) (w 0x18409740238046 0x8c064402b82c6 0x8e133823f0a92 0x10bc0a680a10a11)))))) (q (q (q (q (q (w 0x441048529038e 0x104c012824e80bb 0x28c07d802b0aa2 0x2d2012c16300ba) (w 0xaec01980b9046a 0x104a015c2eb03ee 0x9425e802b00c6 0x124c25880230956)) (q (w 0x104011c473096a 0x104a012c4730962 0x9425e843f0756 0x8c0a984730962) (w 0x8c03684aa8047 0x1c0078027006a 0x9401a402b8002 0x4003800f004e))) (q (q (w 0x12f4002824e804b 0x12ac0158413004a 0x1c01a80270046 0xe1a002c00f0002) (w 0x9c00080050336 0x10fc28184128003 0x1434255400585a2 0x121c00384b1000a)) (q (w 0x2002c00105a2 0x142398487017a 0x141df8152800b 0x17a002c001090e) (w 0x1e0028001028e 0x1152007c1b503d5 0x3540024023818a 0x140cd8516804b)))) (q (q (q (w 0x9400080070b06 0x104a000c00106de 0x1e02d800582aa 0x961de8167025d) (w 0x572015c3ed0001 0xd4c012802f0112 0x54c22380c707f6 0x12f428284b1068a)) (q (w 0x11cc02f84b90b22 0x6c402883b0804b 0x12c41a284bd0382 0x54c239805f0972) (w 0xc3a019c0250342 0x38c14b82e9058e 0xe8c27883d902de 0x12f42a581bb0742))) (q (q (w 0xb3402784d90606 0x6840a980330516 0x17c25c815b004a 0xac209826b08e6) (w 0x10342184025800e 0x16bc0a9402b895a 0xd606580248067 0x2241a9802f0ab1)) (q (w 0xbe13581a106f2 0x1124020c1410b15 0x9ac0178153068a 0x114421e841f0266) (w 0x940688007080a 0x145a017c0250196 0x9401782d10a22 0x17c1138596809f))))) (q (q (q (q (w 0xbc00380010306 0xa04015402f809e 0xba4278834f050e 0x6c423383830742) (w 0xae0ad833b00a2 0xbb401581dd0891 0x136406e82b3046e 0x130c26084750a6e)) (q (w 0xbc0008007004a 0x9ac020826b00be 0x1440c4402b804a 0x13ec18581a5038e) (w 0x105420e82cd0b16 0x1c00081830056 0x60178011004a 0xae017855b0049))) (q (q (w 0x2c2020c36b01b9 0x434172404f8342 0x14424f81d10392 0x82c2b580130642) (w 0x12dc00e844280b7 0x7601581a1009e 0x26c027c2870175 0x2bc221800d00aa)) (q (w 0xe3c06b803907ee 0x10f400e815301d2 0x40038025006a 0x32c21e401d8056) (w 0x9400e815b0073 0x7dc222401d800e 0xae4000801d006a 0xd4228401d8002)))) (q (q (q (w 0x760158371003a 0x10cc07b853901b9 0xbc0038477095e 0xbe01583710002) (w 0x2040ea82a10a39 0x1440d8840702c2 0x7dc26c836b094e 0x56c02080d1085a)) (q (w 0x7401780250056 0x7400384230002 0x16c4100401d804a 0x4146801d0732) (w 0x16c2ac401d8056 0x2ac008807b010e 0x13d4216402f8b22 0xdac06e80d1005e))) (q (q (w 0x74033802b0002 0xbc2114001804a 0xac0008025000e 0x27c2ac4001803a) (w 0x411f808f00fe 0x92000c26b003a 0xfea000c0010a2e 0x4c0544007818e)) (q (w 0x35408e8000803b 0x5c00e40018002 0x54a00ec287002f 0xc741b4402582f2) (w 0x2240a9402b8612 0xd60768152805f 0x54a020c17b02a5 0x6040a940518122))))))) (q (q (q (q (q (q (w 0x17603e815280b7 0x54a02fc08d02a5 0x3c40a94063833a 0x1a60c8815280cb) (w 0x54a036c19302a5 0x5940a9407382c6 0x1fe079815280fb 0x54a040c1cf02a5)) (q (w 0x14bc0a94083839a 0x23625081528113 0x54a047c53f02a5 0xe9c0a94091838e) (w 0x27e1e981528137 0x54a054c47d02a5 0x12dc0a940ab897e 0x2c62738152815f))) (q (q (w 0x54a05ac52b02a5 0x2c0a9405780ae 0xde01b81528017 0x54a05cc1e902a5) (w 0x4dc0a94045808a 0x2f607381528177 0x3161ef807706f5 0x36009800d0441)) (q (w 0x862009c4f109a5 0x11b203dc08700f6 0xc62004c009010e 0x15b2043c51d0272) (w 0x31e13c83770126 0x326040802f0081 0x122a06cc3290965 0xe423940dd8652)))) (q (q (q (w 0xcc426d803c8073 0x5b41e183e6807b 0x38e11b855c81c3 0x46203bc07701d5) (w 0x6ec22c40e78592 0x3ae06383de81d3 0xe2076c5690909 0xc8c02040f18252)) (q (w 0x1fe03f80388083 0xe2079c32b090d 0x49401c4047808e 0x284036809a81eb) (w 0x61c081808c8137 0x3de0348073092e 0x10ec029804900b1 0x61c04e8099029e))) (q (q (w 0x2340f080f707c2 0x114c019808f00ae 0x107c1fb802f0652 0x112c008807300da) (w 0x34406580d702aa 0x111a024c4130067 0x2ac0d140538182 0x26c036812d006a)) (q (w 0x16602480330022 0x122029c03300a5 0xbc217408d8142 0x2a40898031015a) (w 0x164029808d013e 0xc6019804900da 0xc406180d5088d 0xce0aa83868063))))) (q (q (q (q (w 0xbc02b40498142 0x2f4019405380da 0x30421d40578092 0x15c02f805d0032) (w 0xcc036806100a6 0x6603980310092 0xbc200ac1330029 0xb8422e40498676)) (q (w 0x15e00082de80a7 0xe202cc36d010d 0xb3c01c4035806a 0x186169803880bb) (w 0xe2036c15f0071 0x12c01c404d809a 0x19603280388097 0xe2043c1970071))) (q (q (w 0x40c01c406980d2 0x23e0848038811b 0xe204cc0ef0071 0x41c01c409b823e) (w 0x18e0318038813b 0xe204fc1230071 0x3ac1984039824e 0x115c20b80848153)) (q (w 0x21c026801a810b 0x21604280968037 0x5c204bc0870471 0x404118831103ca) (w 0xb402183850602 0xeda016c237042a 0x15ba021c355046e 0xdb40df40ab84f2)))) (q (q (q (w 0x22c11f8252817b 0x3be047809681d7 0x12ac20980eb0761 0x1e4106818c81d7) (w 0x4050819b04ca 0x66c24e833680f3 0x7e412c40f78142 0x88c1ab40fb8506)) (q (w 0x2ce02680b28203 0x52078c06d01e1 0x19402d406d80da 0x23c00d405f80be) (w 0x62c01480388037 0x23c1cd4029831a 0x12c201cc061060e 0xa407a4103882e))) (q (q (w 0x61c09c809e8053 0x12e02580f0813f 0xbdc18b80590201 0x16623183070762) (w 0xca425980b501e5 0xaa05ac4bd08c6 0x1241a780910446 0x12c2015c33b05ee)) (q (w 0x12cc02c82cb09ea 0x6a425580750652 0x2f407940498762 0x2d41d88049085e) (w 0x162024c4bd08c6 0x12f402480d900c2 0x1d606a80ba80b3 0x26617e8099052d)))))) (q (q (q (q (q (w 0x11e023804d0ab1 0xca4026c4ef0965 0x3c601a8088816b 0x1a404e80a50171) (w 0x1a404180f0813b 0x113405e800c8107 0x3606580110882 0xcc41ef80c708a9)) (q (w 0x12f41b68058814b 0x2e619580dc80b3 0x24205ec0bd002d 0x28c0c38025011a) (w 0x1a40418421012a 0xcac013402580e6 0x21c00d80288107 0xa2c098808f0142))) (q (q (w 0xa628b801b80ba 0x2b429a80670059 0x112403b81f7046e 0xf941d780cb01ae) (w 0xf9c1cf83e307b2 0xb40658450805b 0x2840438461008e 0xa428b82bd0662)) (q (w 0xa605a808f053e 0x156411d800907f5 0x8141058535003a 0x23c04384610972) (w 0x241b380568013 0xebc06084bd085e 0xf7c1f2844701d2 0x5b40c683230962)))) (q (q (q (w 0x28404380970036 0x23c01484130972 0x33a004c083016a 0xa2c04c80950042) (w 0x23c02e82a704be 0x12e407084bc8037 0x2d4008801b01aa 0x35429d84b08037)) (q (w 0xaf419883df09ba 0x20c00480710036 0x6e01f83328013 0x13840b785330491) (w 0xd1c1f983ef073e 0xcac0dd848701da 0x23c145806101b6 0x2d4004801b082e))) (q (q (w 0x121c006848e8037 0x23c26b8096801b 0x5c036806e8043 0xcac006402986da) (w 0x2d403083070042 0x34014841c801b 0x3605a8061060e 0x121c28780ed06f9)) (q (w 0x840024029867e 0x340dd832b0052 0x2403083070036 0xbe4011400d816a) (w 0x29c030851f070e 0xeec1c3401b8656 0x4400680a70036 0x1562004c0b50012))))) (q (q (q (q (w 0x1f401a809b01a6 0x2c4057805f0082 0x18c040802f0192 0x9424380b5003e) (w 0x10a2006c0090022 0xd42ac81350616 0x2bc02f804100fa 0x20401780c90162)) (q (w 0x121c006801f00c6 0x2d40088045004a 0x41405d400d8012 0x44006813b004a) (w 0x3b41dc400d8012 0xcfc243848d0a1e 0x7e03980ee8037 0xafc11582e300b5))) (q (q (w 0x17403f82970532 0x18c00f801b0516 0x6409d401b867e 0x3400480b50036) (w 0xba40fa83b8801b 0xa2c03f82970532 0xdb401580168037 0x1940258400803f)) (q (w 0x2142ab846f007a 0x1a4047800b0072 0x18405d84bd091e 0xcc42b683de8043) (w 0x3b400d842b0a1e 0x27c044401b890e 0x118404e855900ca 0x6c0398069011e)))) (q (q (q (w 0x34030801f0042 0xcac00480b50022 0x24255823d0013 0x3607f80e68013) (w 0xdd400dc34102e1 0x8e06580d88043 0x85c1d9834102e9 0x9dc1bf800d060a)) (q (w 0xc4c144844b04e6 0xcfc0ad8237094a 0xe7c1c8800305ba 0xf141ef83c907ce) (w 0xcc41f183d907ca 0x8c22384510592 0xb1405240038012 0x2406584510196))) (q (q (w 0x1152001c0d90006 0x127c27e402381c6 0xc0c185835b061e 0x5c4033804e804b) (w 0x113c05f402982d6 0x63c085810f093e 0x10bc02a801d0052 0x119c060801503aa)) (q (w 0x43c2a084b0802b 0x19c22784f50416 0xac2b980068057 0x6e4217801d004a) (w 0x4406580150362 0xf9c1cf83a50006 0xb1419883e307b2 0x56c00b80270142)))))))) (q (q (q (q (q (w 0x1ec2b940078012 0x63c085810f093e 0x4cc0ea80550052 0xf64021401588ce) (w 0xb14198844707c6 0x107c00e80150362 0x440038447081a 0xf9c1cf83a50006)) (q (w 0x28400482c50662 0x12f2001c017004e 0x8a001c0030ab6 0xcc41f283c50196) (w 0x81c1094007858a 0xe5400d82350076 0x111c0ef81d906ea 0x52405b8275000e))) (q (q (w 0xf9c1cf83a50376 0x8bc1f283af09aa 0xb1419883df09ba 0x5c10e833f05ba) (w 0xcc19580090006 0xc06584b88007 0xe02001c00308a2 0xc19580078032)) (q (w 0x3cc0018018802b 0x12ca001c53d002a 0xca406584bd056e 0x107a00ac1d50006) (w 0x4422a8441017a 0x6c06880588037 0x40a00ac0150006 0xec07380df01fa)))) (q (q (q (w 0x394010800d0966 0xe7c26e822f0196 0xcc41f383df0722 0x540dd80090006) (w 0x3600482c905ba 0x5400482c90151 0x740068446803b 0x12241748036801b)) (q (w 0x2e418384690686 0xcc41ef84d50006 0x54006801904f2 0x121a00ac0090592) (w 0x3600680150032 0xd2200ac21f00a5 0x9e426a856d05de 0x36195800c803b))) (q (q (w 0x34400dc0cb0035 0x121a010c00300b2 0x840dd8019000e 0xcc41f383a503ce) (w 0x1132003c32b001a 0xdb425e400d817a 0x7c03a40218092 0x2416480068047)) (q (w 0x840068464800f 0xc00480b90022 0x15b42418014801b 0x36426a82790156) (w 0x5640ab828d061a 0xc006833107be 0x1192006c009000e 0xc0068011003e))))) (q (q (q (q (w 0xf440f2801c802b 0x135413c84830256 0x740188486803b 0xcc41ef800d002a) (w 0xc34004815702b2 0xa3416e80070006 0xe7c206801a801b 0x8c001833107ce)) (q (w 0xc00480110042 0xb74234801c8023 0xcc41ef815902ae 0xc406684b0802b) (w 0xf7c0088015090e 0xc18680090662 0x24164800d000e 0xcac008400d8656))) (q (q (w 0xc3400a80088023 0x5600880070006 0x84408a803b001d 0x314009806b0126) (w 0x6dc00582050376 0xe7c1ef84b50926 0x2e1f283af07ce 0x2c25880cd0031)) (q (w 0x4419883df000e 0x5400680030012 0x24164801501e6 0x3ec22440038a7a) (w 0x2610d8494800f 0x23c059846101f1 0x2d413480870142 0x20c001823f000a)))) (q (q (q (w 0x1408e80d5000b 0x9a40288252800b 0x36019800b847e 0x32c22a85cb0899) (w 0x22c003400f8006 0x32c228844d068a 0x5c0018269001e 0x552003c155000a)) (q (w 0x5c00180070016 0x1c0d4855a800f 0x1122003c003002e 0x101c141808b0012) (w 0x5c06581bb089a 0xcc41ef80070066 0x3400180050592 0x10ba002c0170006))) (q (q (w 0x104c13480c101d6 0x142238003048a 0xe00284470186 0x9ac07b832500f1) (w 0x4196804c800b 0x32c00284408003 0x1424340078002 0x117c0198001000e)) (w 0x6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2360885 : (runProg 5 (evenMask 217) (s2360885,get4 s2360885 0) p2360885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h59 h64 h100 h107 h111 h122 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2360885 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z1761 u100 100),Z3916,(R u1 Z7 1)⟩,⟨Z491,Z2372,Z4051,Z491⟩,⟨Z962,Z2803,Z962,Z962⟩,⟨(R Z1340 u122 122),Z3337,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R u65 Z68 65),(R u101 Z1932 101),Z3942,(R u65 Z68 65)⟩,⟨(R u107 Z548 107),Z2621,Z4095,(R u107 Z548 107)⟩,⟨Z1020,(R u121 Z2942 121),Z1020,Z1020⟩,⟨Z1436,Z3615,Z1436,Z1436⟩⟩,⟨⟨(R u36 Z161 36),(R u121 Z2100 121),(R Z3965 u79 79),(R u36 Z161 36)⟩,⟨(R u32 (R u16 Z780 16) 32),(R u36 Z2663 36),Z4144,(R u32 (R u16 Z780 16) 32)⟩,⟨(R u85 Z1111 85),Z3178,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1518,Z3760,Z1518,Z1518⟩⟩,⟨⟨(R u65 Z434 65),(R u107 Z2205 107),(R Z3999 u112 112),(R u65 Z434 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u21 Z2710 21) 37),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1230 u96 96),(R u127 (R u111 Z3251 111) 127),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u127 Z1592 127),Z3861,(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1791 u43 43),Z3922,(R u65 Z21 65)⟩,⟨Z497,(R (R (R Z2456 u44 44) u47 47) u64 64),Z4057,Z497⟩,⟨Z971,(R u127 Z2841 127),Z971,Z971⟩,⟨(R Z1390 u123 123),Z3439,(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩,⟨⟨Z87,(R u101 Z1936 101),Z3947,Z87⟩,⟨(R (R Z589 u28 28) u44 44),(R Z2641 u123 123),Z4100,(R (R Z589 u28 28) u44 44)⟩,⟨Z1041,(R u59 (R u57 Z3001 57) 59),Z1041,Z1041⟩,⟨(R u85 Z1481 85),Z3642,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z178,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3973 u79 79),Z178⟩,⟨(R u16 Z786 16),(R u36 Z2667 36),Z4163,(R u16 Z786 16)⟩,⟨(R u85 Z1157 85),(R (R Z3184 u58 58) u64 64),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1536,Z3776,Z1536,Z1536⟩⟩,⟨⟨Z465,(R u107 Z2253 107),Z4012,Z465⟩,⟨Z898,Z2753,Z898,Z898⟩,⟨(R u121 Z1274 121),(R u127 (R Z3259 u123 123) 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1659,Z3866,Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u36 Z1842 36) u44 44),Z3929,(R u65 Z26 65)⟩,⟨Z501,(R (R Z2565 u49 49) u58 58),Z4081,Z501⟩,⟨Z983,(R Z2884 u64 64),Z983,Z983⟩,⟨Z1422,Z3515,Z1422,Z1422⟩⟩,⟨⟨(R u65 Z117 65),(R u37 Z1970 37),Z3953,(R u65 Z117 65)⟩,⟨(R Z614 u80 80),(R Z2646 u123 123),(R Z4133 u112 112),(R Z614 u80 80)⟩,⟨(R u85 Z1066 85),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1500,Z3660,Z1500,Z1500⟩⟩,⟨⟨(R Z193 u100 100),(R Z2164 u122 122),(R Z3977 u79 79),(R Z193 u100 100)⟩,⟨(R u32 (R u16 Z793 16) 32),Z2678,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u85 Z1170 85),(R Z3206 u122 122),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1546,Z3810,Z1546,Z1546⟩⟩,⟨⟨Z475,Z2329,Z4023,Z475⟩,⟨Z923,Z2778,Z923,Z923⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z3301,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3877,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1890 101),Z3936,(R (R u65 Z34 65) u69 69)⟩,⟨Z541,(R Z2591 u122 122),Z4088,Z541⟩,⟨(R Z1014 u28 28),Z2907,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1429,Z3564,Z1429,Z1429⟩⟩,⟨⟨Z141,(R u36 Z2029 36),(R Z3961 u79 79),Z141⟩,⟨(R (R (R Z668 u69 69) u79 79) u109 109),(R u36 Z2659 36),(R Z4137 u112 112),(R (R (R Z668 u69 69) u79 79) u109 109)⟩,⟨(R u85 Z1104 85),(R (R Z3102 u122 122) u123 123),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u32 Z1512 32),Z3710,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨(R Z400 u80 80),(R Z2169 u122 122),Z3986,(R Z400 u80 80)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2688,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u32 Z1193 32),(R u127 Z3239 127),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u32 Z1556 32),Z3829,(R u32 Z1556 32),(R u32 Z1556 32)⟩⟩,⟨⟨Z481,Z2341,Z4032,Z481⟩,⟨Z929,Z2794,Z929,Z929⟩,⟨(R Z1336 u122 122),Z3325,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z1755,Z3900,Z1755,Z1755⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1762 u100 100),Z3918,(R u1 Z16 1)⟩,⟨Z492,Z2373,Z4052,Z492⟩,⟨Z967,Z2806,Z967,Z967⟩,⟨Z1341,Z3339,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z69 65),(R u101 Z1933 101),Z3943,(R u65 Z69 65)⟩,⟨(R u107 Z554 107),Z2627,Z4097,(R u107 Z554 107)⟩,⟨Z1037,(R u121 Z2943 121),Z1037,Z1037⟩,⟨Z1440,Z3617,Z1440,Z1440⟩⟩,⟨⟨Z162,(R u121 (R u107 Z2106 107) 121),(R Z3968 u79 79),Z162⟩,⟨(R u32 (R u16 Z783 16) 32),(R u36 Z2664 36),Z4146,(R u32 (R u16 Z783 16) 32)⟩,⟨(R u85 Z1112 85),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1519,Z3761,Z1519,Z1519⟩⟩,⟨⟨(R u65 Z441 65),(R u107 Z2211 107),(R Z4000 u112 112),(R u65 Z441 65)⟩,⟨Z883,(R u101 (R u85 Z2736 85) 101),Z883,Z883⟩,⟨(R u121 Z1265 121),(R u127 Z3252 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u127 Z1597 127),Z3862,(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u107 Z1811 107),Z3924,(R u65 Z22 65)⟩,⟨Z498,(R u121 Z2516 121),Z4058,Z498⟩,⟨Z980,(R u127 Z2850 127),Z980,Z980⟩,⟨(R Z1391 u123 123),Z3505,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u1 Z91 1),(R u101 Z1937 101),Z3948,(R u1 Z91 1)⟩,⟨Z594,(R Z2642 u123 123),(R Z4115 u112 112),Z594⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u59 (R u57 Z3003 57) 59),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1482 85),Z3653,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨Z179,(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z3974 u79 79),Z179⟩,⟨(R u32 (R u16 Z787 16) 32),Z2674,Z4165,(R u32 (R u16 Z787 16) 32)⟩,⟨(R u85 Z1158 85),Z3192,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1543,Z3780,Z1543,Z1543⟩⟩,⟨⟨Z469,(R u107 Z2259 107),Z4014,Z469⟩,⟨Z903,Z2764,Z903,Z903⟩,⟨(R u121 Z1277 121),(R u127 Z3291 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3874,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u36 Z1843 36) u44 44),(R Z3931 u112 112),(R u65 Z27 65)⟩,⟨Z502,(R Z2567 u58 58),(R Z4085 u112 112),Z502⟩,⟨Z985,(R Z2885 u64 64),Z985,Z985⟩,⟨Z1423,Z3517,Z1423,Z1423⟩⟩,⟨⟨(R u65 Z118 65),Z2011,Z3957,(R u65 Z118 65)⟩,⟨Z615,Z2647,(R Z4134 u112 112),Z615⟩,⟨(R u85 Z1068 85),(R (R Z3099 u122 122) u123 123),(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨(R u32 Z1504 32),Z3665,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨Z284,(R Z2166 u122 122),(R Z3978 u79 79),Z284⟩,⟨(R u32 (R u16 Z794 16) 32),Z2680,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u85 Z1171 85),(R Z3207 u122 122),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R Z1550 u96 96),Z3816,(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩,⟨⟨Z476,Z2330,(R Z4025 u112 112),Z476⟩,⟨Z924,Z2790,Z924,Z924⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z3316 u96 96) u112 112),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3879,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109),Z3937,(R u65 Z63 65)⟩,⟨(R u107 Z542 107),(R Z2592 u122 122),Z4089,(R u107 Z542 107)⟩,⟨(R Z1015 u28 28),Z2908,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1430,Z3566,Z1430,Z1430⟩⟩,⟨⟨(R u36 Z151 36),(R u36 Z2030 36),(R Z3962 u79 79),(R u36 Z151 36)⟩,⟨(R (R (R Z670 u69 69) u79 79) u109 109),Z2660,(R Z4138 u112 112),(R (R (R Z670 u69 69) u79 79) u109 109)⟩,⟨(R u85 Z1106 85),(R u127 (R u121 Z3132 121) 127),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u32 Z1513 32),Z3713,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨(R Z401 u80 80),(R u111 (R u107 Z2197 107) 111),Z3989,(R Z401 u80 80)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2691,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u32 Z1200 32),(R u127 (R u111 Z3245 111) 127),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u32 Z1558 32),Z3830,(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩,⟨⟨Z486,Z2342,Z4036,Z486⟩,⟨Z932,Z2796,Z932,Z932⟩,⟨(R Z1337 u122 122),Z3331,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z1757,(R Z3909 u112 112),Z1757,Z1757⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1765,(R Z3919 u79 79),(R (R u1 Z18 1) u5 5)⟩,⟨Z495,Z2374,Z4054,Z495⟩,⟨Z969,Z2812,Z969,Z969⟩,⟨Z1375,Z3351,Z1375,Z1375⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1934 101),Z3944,(R u65 Z70 65)⟩,⟨(R u107 Z558 107),Z2630,Z4098,(R u107 Z558 107)⟩,⟨Z1039,(R u121 Z2944 121),Z1039,Z1039⟩,⟨(R Z1441 u96 96),Z3619,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨Z172,Z2117,(R Z3970 u79 79),Z172⟩,⟨(R u16 Z784 16),Z2665,Z4152,(R u16 Z784 16)⟩,⟨(R u21 Z1142 21),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1532,Z3762,Z1532,Z1532⟩⟩,⟨⟨Z455,(R (R u107 Z2220 107) u123 123),Z4002,Z455⟩,⟨Z894,(R u101 (R u85 Z2742 85) 101),Z894,Z894⟩,⟨(R u121 Z1268 121),(R u127 (R u111 Z3253 111) 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z3863,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1814 u100 100) u103 103),Z3926,(R u65 Z23 65)⟩,⟨Z499,Z2541,Z4061,Z499⟩,⟨Z981,Z2859,Z981,Z981⟩,⟨(R Z1392 u123 123),Z3509,(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z1939 101),Z3950,(R u1 Z92 1)⟩,⟨(R Z612 u80 80),(R Z2644 u123 123),Z4116,(R Z612 u80 80)⟩,⟨(R u85 Z1060 85),(R u59 (R u57 Z3014 57) 59),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u85 Z1490 85),Z3654,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z181,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3975 u79 79),Z181⟩,⟨(R u32 (R u16 Z789 16) 32),Z2675,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R u85 Z1166 85),Z3193,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1544,Z3782,Z1544,Z1544⟩⟩,⟨⟨Z471,Z2265,Z4020,Z471⟩,⟨Z920,Z2768,Z920,Z920⟩,⟨(R u121 Z1280 121),(R u127 Z3292 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3875,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u36 Z1844 36) u44 44),Z3932,(R u65 Z31 65)⟩,⟨Z505,(R Z2588 u122 122),(R Z4086 u112 112),Z505⟩,⟨Z1001,Z2900,Z1001,Z1001⟩,⟨Z1424,Z3521,Z1424,Z1424⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z2017 36),Z3958,(R u65 Z129 65)⟩,⟨(R Z616 u80 80),(R u36 Z2655 36),(R Z4135 u112 112),(R Z616 u80 80)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z3100 u122 122) u123 123),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1507,Z3668,Z1507,Z1507⟩⟩,⟨⟨Z288,(R Z2167 u122 122),(R Z3979 u79 79),Z288⟩,⟨(R u32 (R u16 Z796 16) 32),Z2682,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1182,(R Z3209 u122 122),Z1182,Z1182⟩,⟨Z1553,Z3827,Z1553,Z1553⟩⟩,⟨⟨Z478,Z2335,Z4026,Z478⟩,⟨Z925,Z2791,Z925,Z925⟩,⟨(R (R Z1314 u28 28) u58 58),Z3321,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1712,Z3895,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1905,Z3938,(R u65 Z64 65)⟩,⟨Z546,(R Z2593 u122 122),Z4091,Z546⟩,⟨Z1017,Z2909,Z1017,Z1017⟩,⟨Z1434,Z3569,Z1434,Z1434⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z2058 u100 100) u103 103) u112 112),(R Z3963 u79 79),(R u36 Z159 36)⟩,⟨(R Z719 u80 80),(R u36 Z2661 36),(R Z4139 u112 112),(R Z719 u80 80)⟩,⟨(R u85 Z1107 85),(R u127 (R u121 Z3144 121) 127),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u32 Z1515 32),Z3756,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨(R Z404 u80 80),(R u107 Z2198 107),Z3991,(R Z404 u80 80)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2698 u100 100),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1201,(R u127 Z3246 127),Z1201,Z1201⟩,⟨(R u32 Z1559 32),Z3832,(R u32 Z1559 32),(R u32 Z1559 32)⟩⟩,⟨⟨Z488,Z2346,Z4039,Z488⟩,⟨Z936,Z2797,Z936,Z936⟩,⟨(R Z1338 u122 122),Z3333,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z1758,Z3914,Z1758,Z1758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u36 Z1772 36),Z3921,(R u65 Z19 65)⟩,⟨Z496,Z2375,(R Z4056 u112 112),Z496⟩,⟨Z970,(R u127 Z2837 127),Z970,Z970⟩,⟨(R Z1389 u123 123),Z3412,(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1935 101),Z3945,(R u65 Z71 65)⟩,⟨Z565,Z2636,Z4099,Z565⟩,⟨Z1040,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1040,Z1040⟩,⟨(R u85 Z1475 85),Z3620,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z175,Z2135,(R (R Z3972 u79 79) u112 112),Z175⟩,⟨(R u32 (R u16 Z785 16) 32),(R u36 Z2666 36),Z4162,(R u32 (R u16 Z785 16) 32)⟩,⟨(R u85 Z1156 85),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1533,Z3763,Z1533,Z1533⟩⟩,⟨⟨Z459,(R u107 Z2252 107),Z4008,Z459⟩,⟨Z896,(R u101 (R u85 Z2746 85) 101),Z896,Z896⟩,⟨(R u121 Z1271 121),(R u127 (R u111 Z3257 111) 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3864,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u36 Z1839 36) u44 44),Z3927,(R u65 Z25 65)⟩,⟨Z500,(R (R Z2562 u49 49) u58 58),Z4063,Z500⟩,⟨Z982,(R Z2881 u64 64),Z982,Z982⟩,⟨(R Z1393 u123 123),Z3514,(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1941 101),(R Z3952 u112 112),(R u65 Z116 65)⟩,⟨(R Z613 u80 80),(R Z2645 u123 123),Z4120,(R Z613 u80 80)⟩,⟨(R u85 Z1062 85),Z3052,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u85 Z1493 85),Z3658,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z2143 u44 44) u58 58),(R Z3976 u79 79),(R Z192 u100 100)⟩,⟨(R u16 Z792 16),Z2677,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u85 Z1167 85),(R Z3205 u122 122),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1545,Z3783,Z1545,Z1545⟩⟩,⟨⟨Z472,(R (R Z2275 u100 100) u112 112),Z4021,Z472⟩,⟨Z922,Z2776,Z922,Z922⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R u127 Z3295 127),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3876,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R Z1888 u5 5) 37),Z3935,(R u65 Z32 65)⟩,⟨Z512,(R Z2589 u122 122),Z4087,Z512⟩,⟨(R Z1011 u28 28),Z2906,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1428,Z3524,Z1428,Z1428⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z2028 36),Z3959,(R u65 Z130 65)⟩,⟨(R Z617 u80 80),Z2658,(R Z4136 u112 112),(R Z617 u80 80)⟩,⟨(R u85 Z1103 85),(R (R Z3101 u122 122) u123 123),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u32 Z1511 32),Z3708,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u103 103),(R Z2168 u122 122),Z3982,(R (R (R Z352 u69 69) u79 79) u103 103)⟩,⟨(R u32 (R u16 Z797 16) 32),Z2684,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 Z1187 32),(R Z3210 u122 122),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u32 Z1554 32),Z3828,(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩,⟨⟨Z479,Z2340,Z4030,Z479⟩,⟨Z927,Z2793,Z927,Z927⟩,⟨Z1325,Z3322,Z1325,Z1325⟩,⟨(R u36 Z1726 36),(R Z3897 u79 79),(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u37 Z1911 37),(R Z3940 u79 79),(R u65 Z65 65)⟩,⟨(R u107 Z547 107),Z2594,Z4092,(R u107 Z547 107)⟩,⟨Z1019,Z2910,Z1019,Z1019⟩,⟨Z1435,Z3570,Z1435,Z1435⟩⟩,⟨⟨(R u36 Z160 36),(R u121 (R u107 Z2093 107) 121),(R Z3964 u79 79),(R u36 Z160 36)⟩,⟨(R Z723 u80 80),Z2662,Z4143,(R Z723 u80 80)⟩,⟨(R u85 Z1109 85),Z3158,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u32 Z1516 32),Z3759,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨(R Z405 u80 80),(R u111 (R u107 Z2201 107) 111),Z3992,(R Z405 u80 80)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2699 u100 100),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1227,(R u127 (R u111 Z3247 111) 127),Z1227,Z1227⟩,⟨(R u32 Z1561 32),Z3859,(R u32 Z1561 32),(R u32 Z1561 32)⟩⟩,⟨⟨Z489,Z2348,(R Z4041 u112 112),Z489⟩,⟨Z946,Z2798,Z946,Z946⟩,⟨(R Z1339 u122 122),Z3335,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z1760 u100 100),Z3915,(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2360885 ok2360885)
