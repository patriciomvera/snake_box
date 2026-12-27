import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (lf 155653) (lf 11879702671) (lf 531476438915366934) (lf 3277149)) (node (lf 113261375783055) (lf 35738222026805) (lf 8523604059) (lf 1925283)) (node (lf 1269787) (lf 7121298999747529801888) (lf 68726792429645) (lf 17047249022)) (node (lf 95119098552453) (lf 7315529805) (lf 141304358887615) (lf 95119098552453))) (node (node (lf 4630585349) (lf 91882494582086001678942224) (lf 123159866671304) (lf 100065222246416)) (node (lf 1220629) (lf 106115557187741) (lf 53332488618016) (lf 126455112319016)) (node (lf 8117414157133615939732) (lf 125907840344261) (lf 140203773452463) (lf 138552693194836)) (node (lf 127004935774343) (lf 6376005711) (lf 3195139) (lf 127004935774343))) (node (node (lf 4764917767) (lf 29140413874196) (lf 68725987057693) (lf 109961632350236)) (node (lf 117110136348821) (lf 35738356211759) (lf 6778560549) (lf 139650057355316)) (node (lf 794657) (lf 127008023060679) (lf 2072789) (lf 15772450916)) (node (lf 483373) (lf 53331750395977) (lf 3326245) (lf 483373))) (node (node (lf 2751537157) (lf 104465954168982) (lf 121510330736797) (lf 12886237248)) (node (lf 5838659603) (lf 140200686117039) (lf 843817) (lf 117660629778496)) (node (lf 105563922071696) (lf 936859236700815496) (lf 8389615707) (lf 105563922071696)) (node (lf 11879686309) (lf 941365585509941392) (lf 3350935) (lf 11879686309)))) (node (node (node (lf 1204357) (lf 16040452263) (lf 119311441649815) (lf 3342701)) (node (lf 7674566190327676371080) (lf 35738221977629) (lf 123710025195735) (lf 16912769148)) (node (lf 120409073868947) (lf 9445602264933327044768) (lf 139104127393965) (lf 125357748158536)) (node (lf 99517413499013) (lf 14027432133) (lf 140754602934462) (lf 99517413499013))) (node (node (lf 9463472261) (lf 97318390276241) (lf 14967087323) (lf 117657408552976)) (node (lf 3557007381) (lf 106115557138605) (lf 123710025179297) (lf 139649252048936)) (node (lf 6375612439) (lf 125907571875973) (lf 1076488969238724782) (lf 126458199326806)) (node (lf 1384489) (lf 7449862223) (lf 3326211) (lf 1384489))) (node (node (lf 11208302727) (lf 846777897163456660) (lf 105181121531399715726917660) (lf 125354795368476)) (node (lf 954862087049461892) (lf 69823350956079) (lf 1892455) (lf 116560447045686)) (node (lf 2214830097) (lf 127008023044231) (lf 1745077) (lf 15772467302)) (node (lf 1532077) (lf 53331750363153) (lf 3309863) (lf 1532077))) (node (node (lf 4899282953) (lf 101717107974313) (lf 1826911) (lf 13423108168)) (node (lf 47832446984199) (lf 35738356260897) (lf 827433) (lf 15772155968)) (node (lf 319523) (lf 745549) (lf 2072701) (lf 319523)) (node (lf 15906349229) (lf 6107619411) (lf 3342661) (lf 15906349229)))) (node (node (node (lf 1335431) (lf 1450033) (lf 118761685827734) (lf 3309935)) (node (lf 1204243) (lf 33538661785629) (lf 140202833862863) (lf 100066832859176)) (node (lf 119859250946194) (lf 1613893) (lf 1957999) (lf 138551887888456)) (node (lf 30239321546759) (lf 14832738501) (lf 141304359002305) (lf 30239321546759))) (node (node (lf 11074117765) (lf 3691421747) (lf 1810525) (lf 138548129792016)) (node (lf 5704687637) (lf 139101174472877) (lf 9445746397716005191888) (lf 109963242962996)) (node (lf 423355958903881742) (lf 47834058006599) (lf 1007735) (lf 139652339056726)) (node (lf 101716705222793) (lf 16040714439) (lf 3293449) (lf 101716705222793))) (node (node (lf 13355901063) (lf 531458844581576726) (lf 123709890977949) (lf 139648446742556)) (node (lf 3691175955) (lf 4228309039) (lf 15973802150) (lf 126456051843126)) (node (lf 4362346513) (lf 40136939708425) (lf 974903) (lf 1925232)) (node (lf 1053944579064430754) (lf 123709085573321) (lf 3244331) (lf 1053944579064430754))) (node (node (lf 110510650499205) (lf 101717040857256) (lf 53332690001999) (lf 14362632278)) (node (lf 117657878806662) (lf 35738154827808) (lf 7583899689) (lf 13423370312)) (node (lf 1351717) (lf 1794253) (lf 68726725247036) (lf 1351717)) (node (lf 3288719399) (lf 50583239802948) (lf 3162443) (lf 3288719399)))) (node (node (node (lf 873787397950718084) (lf 35737416605737) (lf 123709622509769) (lf 3219847)) (node (lf 10134659219) (lf 95507501207548606221221916) (lf 53332690051105) (lf 116559507521576)) (node (lf 121506840682651) (lf 46734412128261) (lf 69826438291535) (lf 125358553464916)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 141304291885248) (lf 88859811084653856798556166))) (node (node (lf 2617319431) (lf 3691405331) (lf 53332555767885) (lf 92369446043676)) (node (lf 117108525670547) (lf 1564735) (lf 9445746397715736690848) (lf 125356405981236)) (node (lf 4362346525) (lf 56630687883271) (lf 1007667) (lf 15033303136)) (node (lf 828755251310133384) (lf 1712209) (lf 3178789) (lf 828755251310133384))) (node (node (lf 1140924423) (lf 105015777091735) (lf 123709890928797) (lf 12080930868)) (node (lf 712727) (lf 106115691405495) (lf 7584145509) (lf 139650191573046)) (node (lf 106113677893777) (lf 114912455614601) (lf 7986798679) (lf 139654889193596)) (node (lf 7315267629) (lf 114912724066449) (lf 3178801) (lf 7315267629))) (node (node (lf 95118293082253) (lf 12685107355) (lf 6510338127) (lf 15302156388)) (node (lf 2147663892) (lf 106115691323553) (lf 1941613) (lf 15302418532)) (node (lf 55528894341157) (lf 1053962173398220994) (lf 572024230805094462) (lf 55528894341157)) (node (lf 4228243495) (lf 990910679573102740) (lf 3293515) (lf 4228243495))))) (node (node (node (node (lf 155655) (lf 16040468655) (lf 531472590289027094) (lf 3318163)) (node (lf 113261375774854) (lf 68723839311931) (lf 6376054863) (lf 917539)) (node (lf 10404369013426366930962) (lf 9445602264933595545776) (lf 13429734148748914294828) (lf 116561655005256)) (node (lf 125905692598437) (lf 6241755205) (lf 140203773386943) (lf 125905692598437))) (node (node (lf 2483200005) (lf 106114751783081) (lf 1794139) (lf 13087408144)) (node (lf 1946329107) (lf 139101174472891) (lf 123710025212113) (lf 15771959336)) (node (lf 8117414155484147122316) (lf 112713432342661) (lf 131407143362735) (lf 139652204838996)) (node (lf 127005875364007) (lf 7449747535) (lf 3227907) (lf 127005875364007))) (node (node (lf 4765048839) (lf 32988905898004) (lf 68725718556749) (lf 116558702215196)) (node (lf 117110136283269) (lf 4362592311) (lf 59930162274341) (lf 105565330604086)) (node (lf 4362346513) (lf 118210990497927) (lf 2072757) (lf 15301738596)) (node (lf 1342104577880981538) (lf 62128917192781) (lf 3162407) (lf 1342104577880981538))) (node (node (lf 4899020805) (lf 101167352037526) (lf 139103053717661) (lf 1597475)) (node (lf 47832446984211) (lf 140200551866551) (lf 925797) (lf 123158187999296)) (node (lf 123156108116112) (lf 972888033719779464) (lf 8389615675) (lf 123156108116112)) (node (lf 12685025453) (lf 5839167571) (lf 3178821) (lf 12685025453)))) (node (node (node (lf 1335429) (lf 12819226767) (lf 122060287959238) (lf 3211631)) (node (lf 7674638256168252850316) (lf 68723839311925) (lf 140202833862875) (lf 17046683683)) (node (lf 102265051635858) (lf 9445602263833815416992) (lf 1135037413930598572) (lf 126457259802696)) (node (lf 8412526040113556504708) (lf 14832771277) (lf 1153061708313116862) (lf 8412526040113556504708))) (node (node (lf 10000343173) (lf 106114751766673) (lf 14832853147) (lf 123154966773776)) (node (lf 5704491029) (lf 106115557138589) (lf 123709890961617) (lf 100067638165556)) (node (lf 6375858209) (lf 117111747289221) (lf 1144045712696787118) (lf 15772336214)) (node (lf 22542605918217) (lf 14027448519) (lf 3350935) (lf 22542605918217))) (node (node (lf 13355786375) (lf 1499191) (lf 105181121517887267174711324) (lf 126454307012636)) (node (lf 954862087519248516) (lf 8523358271) (lf 7449927751) (lf 117659958689846)) (node (lf 4362346525) (lf 7896134315035445444742) (lf 1040503) (lf 15435956326)) (node (lf 1433763) (lf 62128917192721) (lf 3326247) (lf 1433763))) (node (node (lf 79791760605864921497911300) (lf 106115288719529) (lf 53332690034775) (lf 14227767331)) (node (lf 118209782145171) (lf 35738289143856) (lf 6778593321) (lf 12885819456)) (node (lf 417827) (lf 181425459019852) (lf 68727664902236) (lf 417827)) (node (lf 15906218125) (lf 5839151123) (lf 3227975) (lf 15906218125)))) (node (node (node (lf 1597575) (lf 35737416622121) (lf 122060220711062) (lf 3342703)) (node (lf 3422724115) (lf 68723570810925) (lf 140202699612375) (lf 105564391079976)) (node (lf 1286173) (lf 46734412161093) (lf 69826572574823) (lf 139651399532616)) (node (lf 56628540153895) (lf 15906480325) (lf 141304358772929) (lf 56628540153895))) (node (node (lf 7231862348606289805445) (lf 3959857203) (lf 53332555817045) (lf 139647641436176)) (node (lf 46732801187861) (lf 139101174472861) (lf 8302034753247350751392) (lf 116560312827956)) (node (lf 423372451980984342) (lf 56630687899719) (lf 974931) (lf 125359358771296)) (node (lf 6789194545579406164104) (lf 16040845519) (lf 3326217) (lf 6789194545579406164104))) (node (node (lf 13356032135) (lf 531454995955236886) (lf 121510733455517) (lf 11274616867)) (node (lf 5838659603) (lf 69823216672815) (lf 130857387475110) (lf 15772074038)) (node (lf 6509830161) (lf 4899528713) (lf 8523800679) (lf 17047576702)) (node (lf 1417261) (lf 114912858284177) (lf 3260715) (lf 1417261))) (node (node (lf 110512261111941) (lf 4228358203) (lf 69825498701911) (lf 15033172003)) (node (lf 2214780949) (lf 106115691421873) (lf 598057) (lf 14228676692)) (node (lf 29140078370853) (lf 1695939) (lf 1153060608667254972) (lf 29140078370853)) (node (lf 4228259887) (lf 50583239802900) (lf 3195211) (lf 4228259887)))) (node (node (node (lf 1089541) (lf 62126769446957) (lf 123709622493385) (lf 10939924496)) (node (lf 10403094675) (lf 95509714830349899919622172) (lf 53332622934096) (lf 117659019165736)) (node (lf 121506840682637) (lf 55531042021381) (lf 69826438291503) (lf 126458065109076)) (node (lf 100617059377319) (lf 8707854109071898083468) (lf 141304157438144) (lf 100617059377319))) (node (node (lf 4764803079) (lf 1482805) (lf 68725987057749) (lf 98966515908636)) (node (lf 117110136283283) (lf 35738356244535) (lf 9445746396616225063072) (lf 126455917625396)) (node (lf 6509830173) (lf 12027736546106405347334) (lf 811059) (lf 138553498501216)) (node (lf 828759099802173576) (lf 53331750412361) (lf 3195173) (lf 828759099802173576))) (node (node (lf 2751537159) (lf 105015642742935) (lf 139103322218701) (lf 12214255651)) (node (lf 3691175943) (lf 140200686117051) (lf 843877) (lf 13087801408)) (node (lf 123705863938193) (lf 114912455598217) (lf 7986798647) (lf 123705863938193)) (node (lf 4094009381) (lf 123709085556881) (lf 3211569) (lf 4094009381))) (node (node (lf 112710479126669) (lf 12819325083) (lf 8523620447) (lf 15435874339)) (node (lf 1476558856) (lf 141300197744817) (lf 68727060930661) (lf 15436636262)) (node (lf 55528894275589) (lf 1679437) (lf 572024230804963390) (lf 55528894275589)) (node (lf 7449468967) (lf 1761367) (lf 3342667) (lf 7449468967))))) (node (node (node (node (lf 1161947396767268868) (lf 12819226791) (lf 531476438915268630) (lf 3178861)) (node (lf 1187857) (lf 68723570860085) (lf 8523604055) (lf 1335408)) (node (lf 120407060603027) (lf 9445602264933595545760) (lf 139104127590605) (lf 117661166649416)) (node (lf 99517145063557) (lf 7315497029) (lf 140754603065566) (lf 99517145063557))) (node (node (lf 4630683653) (lf 106114751783057) (lf 6376104027) (lf 109960827043856)) (node (lf 3556941843) (lf 103916399665309) (lf 123710025212065) (lf 11275206696)) (node (lf 8117414157133615890572) (lf 125908377215173) (lf 140203773255855) (lf 123159664394326)) (node (lf 127005875298439) (lf 6375989319) (lf 3252619) (lf 127005875298439))) (node (node (lf 9597689991) (lf 12416622741) (lf 68725718556701) (lf 117658213859356)) (node (lf 810733704834072708) (lf 69823350956087) (lf 486444291670442020) (lf 13087719478)) (node (lf 6509830161) (lf 127007083520135) (lf 1876181) (lf 138553766936676)) (node (lf 1433773) (lf 53331750395921) (lf 3211559) (lf 1433773))) (node (node (lf 2751602697) (lf 104465886920854) (lf 139103053652125) (lf 1597603)) (node (lf 5838659591) (lf 140200551833775) (lf 7584129097) (lf 125357211287616)) (node (lf 1335331) (lf 972891882211819656) (lf 8523833435) (lf 1335331)) (node (lf 15906250925) (lf 6107603027) (lf 3227973) (lf 15906250925)))) (node (node (node (lf 1597573) (lf 16040583343) (lf 999917878962077846) (lf 3244399)) (node (lf 7674638256168252850312) (lf 68723839311917) (lf 123710025162959) (lf 17046986878)) (node (lf 119857237680274) (lf 1614019) (lf 1067481769849749676) (lf 15772221512)) (node (lf 1368103) (lf 15906513101) (lf 140203706269886) (lf 1368103))) (node (node (lf 11074084997) (lf 106114751733905) (lf 14967070875) (lf 126453501706256)) (node (lf 3556941829) (lf 139101174472885) (lf 123709890961569) (lf 105565196386356)) (node (lf 6375858199) (lf 8412634141899923931268) (lf 7584211053) (lf 14362214486)) (node (lf 2751782949) (lf 14966989007) (lf 3178761) (lf 2751782949))) (node (node (lf 11208351879) (lf 279253416822489110) (lf 123709890978005) (lf 10469900316)) (node (lf 1237015) (lf 69823216705591) (lf 6912794663) (lf 123157516910646)) (node (lf 6509830173) (lf 8486430125394151096454) (lf 974951) (lf 138553901154406)) (node (lf 1532079) (lf 101553310987325458780586000) (lf 3162411) (lf 1532079))) (node (node (lf 92918464454791) (lf 106115288703145) (lf 69825498701915) (lf 14228414548)) (node (lf 118209782145159) (lf 35738289143840) (lf 925769) (lf 138551351017536)) (node (lf 1351843) (lf 1695949) (lf 68727664902204) (lf 1351843)) (node (lf 8707709976289488437388) (lf 1744981) (lf 3293511) (lf 8707709976289488437388)))) (node (node (node (lf 1335443) (lf 35737416622097) (lf 123709622509781) (lf 3252619)) (node (lf 5570207763) (lf 68723570810909) (lf 140202699579599) (lf 13087604776)) (node (lf 88521223397525) (lf 55531042054213) (lf 69826572574799) (lf 117661971955796)) (node (lf 56628540203047) (lf 13758931085) (lf 141304224555201) (lf 56628540203047))) (node (node (lf 1105927) (lf 3557187603) (lf 68725987057755) (lf 10469269532)) (node (lf 46732801122309) (lf 103915996946589) (lf 9445746397716005191840) (lf 117659824472116)) (node (lf 1318945) (lf 47833655336967) (lf 974899) (lf 126458870415456)) (node (lf 828759099802173604) (lf 14966972559) (lf 3244303) (lf 828759099802173604))) (node (node (lf 7305658333200028598407) (lf 531458844581478422) (lf 123709890928845) (lf 11275624488)) (node (lf 188423) (lf 8523341879) (lf 15503769766) (lf 12214730806)) (node (lf 6510092321) (lf 4899512329) (lf 8523800663) (lf 16912449648)) (node (lf 3288703013) (lf 123709085573265) (lf 3309867) (lf 3288703013))) (node (node (lf 110512261177481) (lf 4094124083) (lf 6510338135) (lf 15033720928)) (node (lf 1543675913) (lf 106115691421857) (lf 1941739) (lf 14362894422)) (node (lf 29139809902597) (lf 1794255) (lf 2089087) (lf 29139809902597)) (node (lf 3288719375) (lf 46734747664404) (lf 3244363) (lf 3288719375)))) (node (node (node (lf 1409359877) (lf 62126769446953) (lf 123159866687700) (lf 92368640737296)) (node (lf 10403111059) (lf 95509714816837451367415836) (lf 53332622934048) (lf 123156577386536)) (node (lf 121508719763613) (lf 11953940561512800755716) (lf 13503521126143398363182) (lf 15772319828)) (node (lf 100616656707719) (lf 1695823) (lf 3162371) (lf 100616656707719))) (node (node (lf 4764852231) (lf 32988906012708) (lf 53332555767837) (lf 100066027552796)) (node (lf 99516339626117) (lf 4362592315) (lf 1876069) (lf 12080513076)) (node (lf 270353) (lf 118211393167559) (lf 679987) (lf 139653010145376)) (node (lf 828759099802157192) (lf 62128917192783) (lf 3227941) (lf 828759099802157192))) (node (node (lf 4899020807) (lf 855785096552431766) (lf 123709890863261) (lf 12215148598)) (node (lf 5838659591) (lf 106115691372719) (lf 925799) (lf 109964048269376)) (node (lf 123708011454621) (lf 972891882211819716) (lf 7986667575) (lf 123708011454621)) (node (lf 7315234853) (lf 123709085524113) (lf 3178813) (lf 7315234853))) (node (node (lf 112710479093893) (lf 104466222637210) (lf 69825364451415) (lf 15436374118)) (node (lf 2147663880) (lf 141300197728433) (lf 68727060930637) (lf 1597552)) (node (lf 88255274378863047984037892) (lf 5436448837) (lf 572024230268092478) (lf 88255274378863047984037892)) (node (lf 7449600047) (lf 531476438915366982) (lf 3211601) (lf 7449600047))))) (node (node (node (node (lf 1106053) (lf 11745419407) (lf 122610110881943) (lf 3309933)) (node (lf 6493974569610265067656) (lf 35738221977645) (lf 8523604047) (lf 16912449571)) (node (lf 120409073885339) (lf 9445602264933595480224) (lf 130307497500845) (lf 123158724870216)) (node (lf 125905424130181) (lf 7315628109) (lf 140754603065534) (lf 125905424130181))) (node (node (lf 4630814725) (lf 106114751766697) (lf 6376087635) (lf 116557896908816)) (node (lf 5704425491) (lf 139100906021021) (lf 123710025179345) (lf 138549740404776)) (node (lf 4228128791) (lf 117111478853765) (lf 1144045712696983758) (lf 125358687682646)) (node (lf 6715398561535624495238) (lf 7449731143) (lf 3293443) (lf 6715398561535624495238))) (node (node (lf 10134560903) (lf 12148056213) (lf 105180088500219139439820828) (lf 123155772080156)) (node (lf 954862087519248530) (lf 4362592303) (lf 129757741613220) (lf 109963377180726)) (node (lf 6510092321) (lf 127008023109831) (lf 1876149) (lf 139653278580836)) (node (lf 1417379) (lf 62128917192777) (lf 3227943) (lf 1417379))) (node (node (lf 4899086345) (lf 106115288719541) (lf 9298154428528259072156) (lf 13422362659)) (node (lf 5838921751) (lf 1581121) (lf 827465) (lf 126456722931776)) (node (lf 303139) (lf 972891882211803272) (lf 8523833403) (lf 303139)) (node (lf 15906218149) (lf 5704933395) (lf 3293509) (lf 15906218149)))) (node (node (node (lf 1204359) (lf 16040452239) (lf 122060287959190) (lf 3285391)) (node (lf 7674638256168252833928) (lf 68723839311901) (lf 140202833862871) (lf 98967321215016)) (node (lf 119859250954395) (lf 1630403) (lf 1135037413930401964) (lf 13422690376)) (node (lf 30239724216359) (lf 14027432077) (lf 141304359002337) (lf 30239724216359))) (node (node (lf 13221568645) (lf 797232803100295312) (lf 122060556427418) (lf 9664593936)) (node (lf 5704425477) (lf 106115557073053) (lf 141302345441489) (lf 13087703092)) (node (lf 279240770828025870) (lf 1630279) (lf 7584194641) (lf 138552827412566)) (node (lf 2751766537) (lf 16040730831) (lf 3211529) (lf 2751766537))) (node (node (lf 11208417415) (lf 531458844581576742) (lf 139103322218715) (lf 138548935098396)) (node (lf 188435) (lf 8523341883) (lf 15973802182) (lf 125356540198966)) (node (lf 35736342732817) (lf 1646665) (lf 974935) (lf 139653412798566)) (node (lf 1532067) (lf 101553901283135817486237712) (lf 3195179) (lf 1532067))) (node (node (lf 110512261111943) (lf 105565532897460) (lf 6510338139) (lf 14362001443)) (node (lf 100065692762246) (lf 35738289045536) (lf 925737) (lf 139650862661696)) (node (lf 1368227) (lf 1679555) (lf 68727664771132) (lf 1368227)) (node (lf 1433647) (lf 51132995510293) (lf 3342663) (lf 1433647)))) (node (node (node (lf 1597587) (lf 62126769446959) (lf 119311441764553) (lf 3187075)) (node (lf 5570224147) (lf 68723570745373) (lf 1843297) (lf 109962437656616)) (node (lf 103914654638235) (lf 55531042086981) (lf 69826572574767) (lf 123159530176596)) (node (lf 56628540137479) (lf 15906611405) (lf 141304291885280) (lf 56628540137479))) (node (node (lf 1543577607) (lf 3959873587) (lf 68725718605909) (lf 10940022812)) (node (lf 99516339626131) (lf 139100905906333) (lf 9445746397716005126304) (lf 123157382692916)) (node (lf 270365) (lf 56630687948871) (lf 1007699) (lf 15772418144)) (node (lf 792726454291169416) (lf 16040714383) (lf 3326235) (lf 792726454291169416))) (node (node (lf 1122313) (lf 105015777091751) (lf 139103322218709) (lf 12080021539)) (node (lf 450583) (lf 8523341871) (lf 130857387475110) (lf 138550679928886)) (node (lf 53330676293649) (lf 114912455614661) (lf 8523800631) (lf 17046683760)) (node (lf 4094042157) (lf 123709085556937) (lf 3326251) (lf 4094042157))) (node (node (lf 86321394720901) (lf 12819341499) (lf 69825498701903) (lf 15301640227)) (node (lf 17593662603272) (lf 141300197744829) (lf 1958123) (lf 15033983072)) (node (lf 55528894308389) (lf 1794243) (lf 572024230805094494) (lf 55528894308389)) (node (lf 7449485359) (lf 50583239688212) (lf 3260747) (lf 7449485359)))) (node (node (node (lf 2483101701) (lf 62126769446929) (lf 119311374647496) (lf 98965710602256)) (node (lf 84672462880915) (lf 106115557187765) (lf 53332622835744) (lf 125355600674856)) (node (lf 8117288054694580748428) (lf 117111747322053) (lf 140203773452495) (lf 14227996756)) (node (lf 127005875314855) (lf 5436465223) (lf 3187075) (lf 127005875314855))) (node (node (lf 2617434119) (lf 32988906012692) (lf 68725987057741) (lf 13087506460)) (node (lf 117108525670533) (lf 69823350956091) (lf 7315693637) (lf 138550545711156)) (node (lf 532513) (lf 127007486189767) (lf 2072805) (lf 126459138850916)) (node (lf 385069) (lf 53331750412305) (lf 3309861) (lf 385069))) (node (node (lf 1140924421) (lf 104465954168998) (lf 139103322218653) (lf 12885426211)) (node (lf 5838921751) (lf 140200686117047) (lf 843849) (lf 116561118134336)) (node (lf 123708011454609) (lf 7969930299079227113608) (lf 8523849851) (lf 123708011454609)) (node (lf 7315365933) (lf 1008921229322191048) (lf 3277117) (lf 7315365933))) (node (node (lf 9961593105863934074886) (lf 1548349) (lf 6376087639) (lf 1925155)) (node (lf 2147647496) (lf 141300197695665) (lf 68727060930605) (lf 16913031292)) (node (lf 99517413531813) (lf 6241787981) (lf 572022031244836926) (lf 99517413531813)) (node (lf 12819243183) (lf 423386199232135190) (lf 3178845) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4e609c82c305d9 0x1b523adc33307f9 0x3e23aec6d109ba 0xad4124475f8162) (w 0x15ea0c4c0bd0312 0x155c16a87618abe 0x1d961f184008ec7 0x1d9e2b5853707e1)) (q (w 0xb6e16d82e103a1 0x1da629985370af5 0xffa3b5c5930975 0x11d41ffc4050a66) (w 0x1db6058823e880b 0x1254205476f8462 0xe541c881228ee3 0xe5606f80f88247))) (q (q (w 0x26e08a809b0215 0x47c09282790221 0x47e29c8250822b 0x14f420047738af6) (w 0x8c412847758a6a 0xfca3bcc0e70eef 0x157c2b7477b87c6 0x157407384028efb)) (q (w 0x10323c0c3e30eff 0x8fa3c1c48d067a 0x36420247858152 0x1e1e30c85f2880b) (w 0xd043c4c19f09a9 0x1b7437386c30f17 0x13523c6c6e10d26 0xd04208478f8682)))) (q (q (q (w 0x1e4e2af85768f23 0x15da3cac2310481 0x1e661fe87978a6e 0x1cca3cdc43d07ed) (w 0x152c2bc479d89b6 0x1e8611381d08f3f 0x1e8e00f801d0f29 0x1aca3d2c31f07f1)) (q (w 0x1ea62a187a78a82 0x17e23d5c54b0af5 0x70c1b585d50c06 0x1ebe0ce82628f5b) (w 0x175a3d8c3430031 0xfd22ebc1c30b56 0xb6c18147b387c6 0xfe23dac2ad02fe))) (q (q (w 0x1ede18f84610172 0x7423dcc19b04b9 0xc3c3d847bb85c6 0x5b40b781b88f63) (w 0x1efe2b2857a8f7b 0x70a3e0c53d07e9 0x144c2bf45d58baa 0x1f1621584b48f87)) (q (w 0x98a3e3c1a10375 0x41421747c9833e 0x89c0bf81bc8f97 0x1f3e3b484008f9b) (w 0x1f460b782630cb9 0x1e923e9c4fb0ae1 0x15c1b347d588c2 0x155c162824e8faf))))) (q (q (q (q (w 0x1f6e10f82f08fb3 0x182a3eec53d047d 0x182e28e836b0f0e 0x168a3c3c2cb05dd) (w 0x142e887df8c2a 0x7940f381bc8fc3 0x1f7c2fa47e38a1e 0x8f23efc36b000a)) (q (w 0x18542fa47e58462 0x155423983fc8fcf 0x1fae118824e8fd3 0xadc0e847ed8aae) (w 0x16ac2d442a7854e 0x16a62af856a856f 0x1b522d5c2c50fd9 0x12823f6c6cf09f6))) (q (q (w 0x15743bc47ef878e 0x1fc614582f08ef3 0x18ea3f9c31507e1 0x14dc1f947f58156) (w 0x16942d180048fef 0x90429e83f28b47 0x1fe603280fc8b4b 0x3e23fdc28b0add)) (q (w 0xe142b547fd819a 0x200605887948fff 0x70a401c22d011d 0x14e411f47e18fc2) (w 0x1fec14580b1100b 0x2026349868f100f 0x1fee3fd828b1009 0x15aa2e8c5d10385)))) (q (q (q (w 0xdaa402c3f30a6e 0xa7c0e845f58bea 0xad415281d0853f 0xad629b856e854b) (w 0x1f04120480b87e2 0x203e0558640901b 0x902408c0ab0c99 0x35c3af48138162)) (q (w 0x1fd605887f4902b 0x205e1e383cb0c49 0x206603480670c39 0x206e2ab80d704a9) (w 0xfc240ec5390af5 0x1674002481f8872 0xb5440d459d8b3e 0x206e21e83f28b3f))) (q (q (w 0x204a410c43d0939 0x3f2411c16702d6 0x28407c482581b6 0x95429a824c904f) (w 0x94a12ac2b9049b 0x14f412948298462 0x15aa416c4031057 0x2b407f482f89f6)) (q (w 0x20ce29c856e9063 0x3341304835847e 0x20e6059823e906f 0xa4c2b6483b852a) (w 0xaa414f483d89fe 0x20fe222877a853f 0x81c04148418166 0x5400880f0840f)))))) (q (q (q (q (q (w 0xc14112829e9087 0x8ac16d48458612 0x15da423c3050616 0x11141f948498a26) (w 0x80c0f1822e9097 0x102a117c309060a 0x1224205484d891a 0x21460758410909f)) (q (w 0x214e16f848f0b11 0x12a620984a90821 0x215615082af03a1 0x12c242bc15d0615) (w 0xec4295446788ce 0x146428d87ac90b3 0x216e24287628a37 0xc2418582dd10a9))) (q (q (w 0x217e1eb84ba90bb 0x114425a486188b6 0x13ec2b648638912 0x1cbc242875890cb) (w 0x21a6066826290cf 0x742435c1a304bd 0x152c3b0486d85b2 0x97a438c48510df)) (q (w 0x1054207487385be 0x214e2c9885290eb 0x13523e1c54b0f85 0x153c3b248778096) (w 0x21ee289879290f3 0x12ea43ec48510f1 0xadc002438d871a 0x21fe247840c856f)))) (q (q (q (w 0x220613f82b90609 0x220e27784e90e85 0x98a3ddc2e50f75 0xff2102c261040a) (w 0xd141b24885865e 0x11a415c886e910f 0x222e3dd82609113 0x21a446c2df04c1)) (q (w 0x742447c049009a 0x161a448c2b10546 0x1902449c8910406 0x162244ac711051e) (w 0x14e412888978572 0xdac3f385e49133 0x13ec27e87e7863a 0x13cc277870e9137))) (q (q (w 0x19344258754913b 0x22861708588913f 0x149a026c04d040d 0x13dc294420789ee) (w 0xd36187834c8a4f 0xcb21a5c30f0695 0x10643c1432d861a 0x69e0b781a68a53)) (q (w 0x1432295c4f70a55 0x13d4287450d89ea 0x142e27a850a8a1f 0x22320c5c16d0315) (w 0x13dc42c478384ce 0x6660b4819890b3 0x1f1a0b3c16702f9 0x9b43e6417d80de))))) (q (q (q (q (w 0x13d627a87e28f8f 0x224a3e6c5570af5 0x14c444c42fd85fa 0x1ed60b687b48fc7) (w 0x122d3c5a70009 0x17340e140058b42 0x17362e781c28b43 0xdaa0e1c5d30385)) (q (w 0x17cc1b545cf8be2 0x17c62fb836a8ba7 0xdaa2f9c5f906d5 0x185c2e1436b8bf6) (w 0x168630b85a08b87 0x16ea2e7c6170b9d 0x186400245bb8c32 0x173630c85cc800b))) (q (q (w 0x16f22e9c6190ba5 0x18542e345bd8c2a 0x179630a85e48b8f 0x70a2f5c6150bd5) (w 0x183c2f841c38c1e 0x16c630185b08be3 0x17b22f3c6030bcd 0x180c2d345ed8c06)) (q (w 0x17ce30185f28b4f 0x16da2e0c5e10b81 0x17842e545b78bc2 0x16ce2f085b28b97) (w 0x621b9c3730031 0x198c00c430d861a 0xc3e18780188bc3 0x621b7c36f0031)))) (q (q (q (w 0x1a5400c437786ee 0x17e637c80188bef 0x622fdc6f10031 0x1b6c00c46038de6) (w 0x185637f80188c1f 0x6230bc7010031 0x1bd400c46198dfa 0x1a5636280188cc7)) (q (w 0x62362c6fb0031 0x1abc00c46db8dee 0x188e31180188d5f 0xde200cc63f0031) (w 0x19941bc4017802e 0x3600683788c7f 0x18fa009c01306f1 0x5942f043798d02))) (q (q (w 0x17de32a85f68bc3 0x17ea2fcc6790bf1 0x19b430145fb8cd2 0x183e330860e8c07) (w 0x185a30ac6890c29 0x1a1430c46178d1a 0x18fe33886628c33 0x1b12331c65d0d29)) (q (w 0x19d436d46658cfa 0x1a5632c86ae8d03 0x6230dc61b0c45 0xbcc17e40198c6e) (w 0xbf613687b485e7 0x188e11a82330fc1 0x1abe121823f02ea 0x5f40dc81e10315))))))) (q (q (q (q (q (q (w 0xb543bc417d8342 0x1b16118823e83c3 0x168a36dc2cb05d9 0x10041ff83eb066a) (w 0x1af428986ba8de3 0x1bd610f82ee8de7 0x1bde35e84e30d71 0x1be63a384e30ead)) (q (w 0x1bee36784e30da9 0x1bf627184ed0e11 0x1bfe3a284e30ea9 0x1c0638c84e30e3d) (w 0x1ed626d84e30e95 0x1f86145828f0c75 0x134209cc28f0271 0xb84184488d833e))) (q (q (w 0x21b2179c89105e6 0xc2c18282250456 0x224e16e830890db 0x22664368891044a) (w 0x98a179c2f30609 0x1fba447c0ed111e 0xf943ef48a382aa 0x2ac1fb47df87ce)) (q (w 0x229e1e184a0914b 0x742454c7c1047d 0x23a455c22b044a 0x3442d148ad80ae) (w 0x22c623d849c915f 0x3e2459c0d704a1 0x11b43df48b581ae 0xef41e1836a8f7f)))) (q (q (q (w 0x22de05b86028787 0x1dca45cc46f0939 0x22b407e477381ae 0x35c05580f8915b) (w 0x22f61f283f29177 0x34445fc23904a1 0x29c06780f89183 0x231621988b89187)) (q (w 0x4d43fe48c78786 0x232e21983f09193 0xa7614e81c30bbd 0x3f2466c439114d) (w 0x105c20548cf81ae 0x234e16182ee91a3 0x235616a847b0afd 0x128246bc33d0ee1))) (q (q (w 0x5c30748d9877a 0x185a46dc00d0026 0x23763a9800d0026 0x98246fc5910b11) (w 0xb3c2bd48e184ce 0x23962b3847b11c7 0x239e02d80d501f9 0x185a457c0db115d)) (q (w 0x10ec25048e981da 0xa662ee829891d7 0x127a2eec8c70941 0x23b61e188c788f2) (w 0xbba477c5cf0531 0x158c2b748f1858e 0x7cc0fb857891e7 0x7cc0fb857e91eb))))) (q (q (q (q (w 0xf3c2e985fc91ef 0x23e61a0840a879f 0x185247dc417081d 0x93247ec0ed01d6) (w 0x15c20f8c1f303e2 0xa0c47948ff83ae 0x24060a0849c91e7 0x240e03080af01fd)) (q (w 0x241615682ab0c9d 0x180405380a30895 0x28e2fa85f10b46 0x241e15f85670f55) (w 0x1d5c484c5910dd5 0x1524390490b8eaa 0x243e1a084ce921b 0x11dc24f83a30aed))) (q (q (w 0x244603480fe88ef 0x244e14182bd05d9 0x7d60f981f5025d 0x17e20d1c1a304c9) (w 0x245600680170026 0x1e4247fc1d911fd 0x6ac1294917882e 0x24362a1890c8357)) (q (w 0x1472374c6e911b5 0x159c2bc460d8c1a 0x246606b825291b7 0xc3a48dc065119d) (w 0xe043b3491d802e 0x184c28e491f86fa 0x248e21d849c9243 0x1752492c5610add)))) (q (q (q (w 0xbba493c2130432 0x4c31f49298592 0x24ae3958017001a 0x24b61a180ed0821) (w 0x15f2497c3e507e1 0x15aa2bec57f0a62 0x105c47c457f8a02 0x24ce1a083649263)) (q (w 0x239c46189030b45 0x232e1f288ca91cf 0x1d4e3a9801711b9 0x128246ec5110af9) (w 0xf2424f4935878a 0x24e621d86d6926f 0x30606080c30031 0x30e19e83431239))) (q (q (w 0x1d4400b80130c31 0x24ee2b0856a923b 0xd9249ec28d05e1 0x2ec060493f87a6) (w 0x133c10481a68183 0xbc1ae41a789aa 0x834293402f86ca 0xd7a4a0c5890b0a)) (q (w 0x250e038832307b2 0x25161a180ed0819 0x212a10ac21511e1 0x7c4177484b8156) (w 0x5a40b5825283e3 0xb0c128416981ae 0xeec463416b81ae 0xc742f3860691e3)))))) (q (q (q (q (q (w 0x77c01286078a06 0xc5c3b3494787e6 0x8440dd43178a02 0x66c172825e8a03) (w 0x25260cd825e85cb 0x15b24a5c4930815 0x11d424e494d8516 0x24de0a98936929f)) (q (w 0x21ea4a8c3d10971 0xb7c179487b8aa6 0x126024887685e7 0x21de34f84e30d49) (w 0x161a179c59105e5 0xf1c24f49538b22 0x255e1e584a092ab 0x21e24acc47510f1))) (q (q (w 0x11ec410495b81ce 0x257e2a7840092bb 0x178e2ce85e30639 0xc024b0c2b30c71) (w 0x13b43524963855e 0x259e2aa876092cb 0x15da452c3151149 0x37415b49698a2a)) (q (w 0x17d41b586f101a6 0x154e2a9884892d7 0x21f2424c7bb0b11 0x57c44c487d81b2) (w 0x25b622288a49133 0x25be21a846b0939 0x23fe14688ff05e1 0xfca3cfc55f0f3d)))) (q (q (q (w 0x3e2213c425084e 0x3e24b8c0ab029a 0x25d60a689738152 0xfe23cdc0ab0f35) (w 0x12ca4bbc0bf064e 0x1e1a4bcc48d07a2 0x12442c5497b8286 0x2cc144823e92fb)) (q (w 0xacc2b9497f8462 0x35c15c82509303 0x2a414a823e9307 0x5ae118816a930b) (w 0x22ca4c3c1550939 0x155c16a88b38462 0x262e0ae84b69313 0x26362058051081d))) (q (q (w 0x3f24c7c28b0edd 0x154408f499180ce 0xd140d084d4823f 0xe361c685729327) (w 0x234e0a1821f11a5 0xa3c4cac14b05d9 0x10b621687c4932f 0x12ca3e2c13701f1)) (q (w 0x144c3cf499987ae 0xb0c09f82ec9337 0x267e03280fe933b 0xbc2192c32507f1) (w 0x7ac287414f829e 0x2686244842e8a1f 0x10ba4d1c55102d5 0xebc2c549a58916))))) (q (q (q (q (w 0xb1412849a7875a 0xa2c11e49a98462 0x26b603d808e9357 0x1e12458c14d1161) (w 0x5c426347858462 0x26c621d83f0935f 0x9924d9c14705d9 0x67c0dc49b58572)) (q (w 0x26e616f825c936f 0xbb24ddc14705e1 0x1c41af49bd8516 0x27063ba8252937f) (w 0x4c00680170c05 0x80c295471d8e3a 0x1e8611187a08407 0x1eb24e1c3e30805))) (q (q (w 0x202a166c2cd05a6 0x113c4d042d38876 0xf441eb80129017 0x137c276874a9343) (w 0x15743ba8250938b 0x3448e49c781be 0x4dc4b9491d8ea2 0x1184229891c9393)) (q (w 0xc401481b29397 0xc6311823e8053 0x153c311c0d90801 0xedc29349cd87c6) (w 0xe7c19d420f841e 0x152c16587ce876f 0xb744a449cf890a 0x1ebe07687ae93a3)))) (q (q (q (w 0x199a4e9c19d0bc1 0x103c3398419114a 0x21c4234847b0cde 0x197c3c1868b10de) (w 0x19dc3438445132e 0x18d415c85470a86 0x2ec05b86678cd6 0x199a05dc26904c2)) (q (w 0x2ec2f08549017a 0x9a41318261033a 0x61401581b88177 0x11c12381b88ccf) (w 0x9a412d86670bc2 0x137434142478132 0x91c12f819f0cf6 0x6f205dc2690176))) (q (q (w 0x3644e7424780ae 0x19ce055883e8ccf 0x3e405585490cd5 0x19fc0b282a50c6a) (w 0x3c233dc13f01b2 0x97c13e819d013a 0x222c3dd81d10f07 0x59433d824902fe)) (q (w 0xfec05d82690cfe 0x1a2c17286670d16 0x6d2172c2690cce 0x3ac0ff85e1030a) (w 0x1ebc0cd820504be 0x2ac31a420584d2 0x19ac12482a501f2 0x178409f8549030a)))))))) (q (q (q (q (q (q (q (w 0x19fc0b280cd01d6 0x19bc10282690f5e 0x18d233dc0bb05ca 0x9243438997054a) (w 0x5940c282a58a86 0xae410280bb0cfe 0x19bc134867b04c2 0x5fc152463585ca)) (q (w 0x178404f827b03a2 0x19ec13082b90c6a 0xb9433787af040a 0x2ec134867f02ca) (w 0x97c04e89d2840b 0x74416c827d04c2 0xa7c124818502fe 0x2ec134867f02ca))) (q (q (w 0x197c4e882050cbe 0x1b6a05dc269040a 0x13bc3414165827e 0x22c205dc0bb0ca6) (w 0x50407c4205887a 0xa963cb840084f7 0x5a2172c0e704a5 0x2ee05d865b0aa2)) (q (w 0x11ec16a811f0f99 0x5fc0da411f81ae 0x157c239857682d3 0x18d621d877a8bc3) (w 0xd2a329c4e30ced 0x194a32dc4d10762 0x194e33586830a8a 0x253a32dc65b0f11)))) (q (q (q (w 0x6040de465f8282 0x195c41186528cd7 0x7ac28640bb8176 0x49429f86538732) (w 0xeb425d46578ae6 0x19be2398986875b 0x127a33bc141093d 0x94a33dc4690772)) (q (w 0x15443f5467f8aa2 0xe3622d838c8d07 0x9ac343c19f04bd 0xe661cc850e8d17) (w 0x2352287c41912f1 0x110c18b477b8aae 0x8560a18214862f 0x5f217ec59105f9))) (q (q (w 0xdfc2bf417d800e 0x1e5e2ca88988aff 0x24f23e6c54f1385 0x15744e047eb8436) (w 0xa962aa82a49047 0x2606380090195 0x5f2063c5550bc1 0x110c48f40cb80de)) (q (w 0x1384274873e82fb 0x226604c84108bc3 0x2296219843906d5 0x15cc458c6530249) (w 0x5ee0bd824091ab 0x16122f1c0bb0bc5 0x64c129491f8b1e 0xe4e1c98572929f))))) (q (q (q (q (w 0x24524bcc0df01f5 0x34c20047418e82 0xdac21b83f0922b 0x265e05d82b70bc6) (w 0x8e6071823904a5 0x1ffe22187ff07e1 0x1c3a4e0c0df1045 0x270e37e874309ce)) (q (w 0x273e2a785510d95 0x39c24282d50f9d 0x131627d84c48f9f 0xf261e583c90e1d) (w 0x25a21d6c3ad0969 0x1032299c5370a66 0x213a4b4c0470096 0xc9c4df49d38682))) (q (q (w 0x36424282a4937f 0x36423f840093ab 0x17be2f7833a88ff 0x3f23b6c2330ed9) (w 0x276606c89d7827e 0x276e24f837f0939 0x1aba28dc0bb0a35 0x2ec2ce46af8176)) (q (w 0x1605d80048b3b 0xada3efc0bb0fbd 0x2ec2d142b78176 0x169e05d85a68b47) (w 0x175a2eac0bb0ba9 0x2ec2e845d78176 0x168605d85a08ba3 0x70a2e6c0bb0b99)))) (q (q (q (w 0x2ec37841c38176 0x1eb605d87ac8de3 0xa72493c0bb124d 0x2ec473429d8176) (w 0x28e05d80a291cf 0x25aa457c0bb115d 0x2ec166496b8176 0xc605d8030859b)) (q (w 0x207205dc3bb0f59 0x14643a545358a6a 0x17240cc45198a2a 0x17c4300481d8b4e) (w 0x277e2a2872693bb 0x16b24f0c5a70ba9 0x1a024f1c06b0b3a 0x1cdc00b800d0026))) (q (q (w 0x1cde15b836a8d03 0x103a42bc85510ad 0xe441c949e581d6 0xe4e0bb82408723) (w 0xb60dd802d0369 0x7a60f481e5060d 0x279e09f80d901f1 0x17d24f4c0d50b45)) (q (w 0x20d24f5c47108d6 0x1632059c4450166 0x10ec4c348358f76 0xfe4015835e930f) (w 0x121431149ed864e 0x67c26b46238aaa 0x27be0c684d089af 0x1a8e35184ef0ea1)))))) (q (q (q (q (q (w 0x27c62fa85eb0675 0x22d24abc15312ad 0x4f407e49f3827a 0x27de05880fa93eb) (w 0x27e6263831107ed 0x270227fc4ff0f59 0x153c3e741938326 0x17be15b85ee8f9f)) (q (w 0x20a24fdc18d1231 0x37c41649fd81be 0x6340cf832f0da6 0x1cac2a784d1099e) (w 0x1d8a27bc4f7121e 0x38c20046d388d2 0x27fe09f87868e57 0x12da500c3a10e6d))) (q (q (w 0x14d41274a0388b2 0x281609f82ee849f 0x2812503c0b11151 0xa1c2eb4a058572) (w 0x10dc2b54a098502 0x14c1a64a0b8ac2 0x283621d880680a7 0x1742507c55f0ad9)) (q (w 0x8cc11e4a11915e 0x285614581649427 0x181250bc437125d 0x142ed46058b42) (w 0x2866110806300ba 0x17d250dc21d13fd 0xf742594a1d91ce 0x28862eb83c2943f)))) (q (q (q (w 0xfcc511c0af0fcd 0x6442d14a2587e2 0x50449141918ba2 0x127c21a83c2944f) (w 0x37415b4a29893a 0xa142b64a2b81a6 0x1f241a64a2d8ac6 0xa3410d82ea945f)) (q (w 0x28ce18887b29463 0x12824dec1551379 0xe44164a358872 0x107a416c0df0076) (w 0x28de25b84b507ba 0xdac2d9813d00d5 0x28e62e685c48b67 0x66251dc2b905d9))) (q (q (w 0xafc2ea4a399472 0x13dc3864a3d8592 0x1a8c26e84ed0e92 0xf8c3ff44f78ea2) (w 0x165422f89808d47 0x1d261d187ac8e1b 0x25623a8c43f1269 0x23343d6493581ce)) (q (w 0x8541df87ac92b3 0x26065178412877f 0x28be02d80dd01f5 0x100a51fc58f0b11) (w 0x290651582b70672 0x11262f886010891 0x27622f8c4371249 0x28ac45246018076))))) (q (q (q (q (w 0xfcc24c847101f2 0x20b42d9492587c6 0x109c1c183150636 0xfcc1fa839512f2) (w 0x1d941f1877f074a 0x235218ac54f01be 0x16ce0ae859508be 0x15b2521c4750d39)) (q (w 0xdf425045638ac6 0x1b5a452c8a507e2 0xd442f14a458a86 0xd443f34a478042) (w 0x100c07d83a50042 0x126401080fe86a3 0xf8c1fa83f3124a 0x1d942138350924b))) (q (q (w 0xf8c1f983f50706 0x2296452836a9493 0x70e14d81c30bbd 0x273214dc2b30b65) (w 0x5e412145b388ea 0x24944e645df850e 0x292e1eb891c924b 0x158a46ec8dd09a5)) (q (w 0xe9c4f845638506 0x293e0d284d4949b 0xb6416e816f03a1 0x294627b826104c6) (w 0x294e0b982870485 0x15ea471c56711c5 0x17d22b3c56704e6 0x284a52ac443086e)))) (q (q (q (w 0xb1c2e84a13850a 0xe0c2f14a57857a 0x237a2f1c3f307ea 0x5bc12f48df85be) (w 0x296e16f858894b3 0x16fa522ca450d55 0x148448f4a5d8bce 0x22fe07188be94bf)) (q (w 0x74216dc4f705b5 0x13dc17e41d189ee 0xa9e27b82a685fb 0x215214fc4f7053d) (w 0x13dc42e485589ee 0x1eee27b87ba90bb 0x2112448c4f71121 0x13dc445484589ee))) (q (q (w 0x3627b800c9117 0x211a436c4f710d9 0x13dc455484789ee 0x4e27b80129157) (w 0xbca00bc4f7002d 0x13dc06142f389ee 0x212627b88488187 0x1e823cbc4f70f2d)) (q (w 0x13dc4d047a189ee 0x215e27b88569343 0x1a5227bc4f71069 0x168414c4835801a) (w 0x298629c856c8533 0x3400b80130cc9 0x29962c9873894c7 0xc2c533c2a905b5))))))) (q (q (q (q (q (q (w 0xb6c1824a698612 0x29a41118227053e 0x20d60098834853f 0x89c16d4a69802e) (w 0x1fd2535c3050616 0x29b605086b70536 0x29be00680170bed 0xc2616d87a10611)) (q (w 0xc2c18282d90f41 0x22443d0889294e3 0x1aaa449ca710546 0x1e0c0e84a738162) (w 0xa2c2b847839116 0x29de29c823c94eb 0x29e614082870ba9 0x15ba53dc0b10d6d))) (q (q (w 0x2c435e4a7d94ee 0x1ae605886b894ff 0x9b42c9815d053d 0x2a0e2c9829e9503) (w 0x210e0b7884304c5 0x29ac15082af0611 0xa9c32b42a18b26 0x16407e42a78b1e)) (q (w 0x2bc05382b7055f 0x29ae13582a08613 0x153c18a80df1491 0x292606c89c8862b) (w 0xb7c1358a5914d5 0x29ae06c87c494b3 0x1a9c34888df0d25 0x222c1138962950b)))) (q (q (q (w 0x88c11387829117 0x623c1c2df0606 0x258e00680170026 0x1cd2543c0270bc5) (w 0x297c1534a898f12 0x4c53742a788be 0x29be16c81d094bf 0x2a2e160821705dd)) (q (w 0x22fc546c1f90331 0x1e243324a8f8472 0x2a4e2a186889523 0x6ca536c53f14d9) (w 0xb745374a9580ae 0x29c05782b694df 0x2a660ea82f0952f 0x223254dc5170af1))) (q (q (w 0x8f254ec78910b2 0x23d41754a9f83ba 0xb40c581b49543 0x2a962e385f49547) (w 0x8fc553c1db02cd 0xa6e29f829a9553 0x29c442e822310a9 0x216642c84d094e3)) (q (w 0x19421ccc3990065 0x2ac32346518156 0x7f40ef82989557 0x2abe1c18448955b) (w 0x17ba558c1590601 0x13f427f4ab38086 0x114422e801689ff 0x3ec01083f4956b))))) (q (q (q (q (w 0x2ae601c881c956f 0x29c255dc1511321 0x147c48f4abd82ba 0x114455a8834957f) (w 0x19c30f483588ba 0x2b0609a815b01fa 0x3ea550c2c91541 0x22141b14ac380ba)) (q (w 0x2b1e28884d2958b 0x131a107c20f0b19 0xe642c6c1870652 0x22a21ccc1870652) (w 0xe945594ac9804e 0xf8c201876504a6 0x110c21b87ac9567 0x26e613589b89597))) (q (q (w 0x97a302c6050a05 0x168c52b42fb85f6 0x1f6e0a887da959b 0xa8255ec26b1579) (w 0x171c4f542a182ba 0xce419b87368b8f 0x2b1e1978ac6866f 0x9042f1802707e9)) (q (w 0x9041438166959f 0x2abc1f94ad1847e 0x2a1c1214aaf87ea 0x7c1214a879152) (w 0x9cc0ed81c295a7 0x1e0e135878295ab 0x1d6a56bc0750379 0xecc2c4475b8aaa)))) (q (q (q (w 0x54c3fc4ad98b0e 0x2b6e06c827a8ff3 0x28a56ec153133d 0x4d41ca4adf877a) (w 0x1de413f82b9060a 0xe560588231047e 0x21da570c04f09a9 0x227434b48779106)) (q (w 0x1ef43d081ba95c7 0x195427786848f7b 0x2b9e29f887695cb 0x1cca4a9c52112a5) (w 0x1d2a574c73909c6 0x13bc3474aeb89de 0x2bac3504aed8d7a 0x2bbe42c84d495d7))) (q (q (w 0x254a19fc33f09a5 0x254e44882b105b6 0x2bc644988c90f71 0x15da579c2350bc5) (w 0x1fa418c8433149a 0x2b3c2f183f30a72 0xc662a783e30f66 0x13a42f1c53f0e85)) (q (w 0x4c2fd4a4d89de 0x1a7a57ac017001a 0x2a9c3b74af78a7e 0x14fc37d48019002) (w 0x2be629f86f8954f 0x1eca536c0b114d9 0xe5257dc7950982 0x1a3c54288df04e2)))))) (q (q (q (q (q (w 0x11a452685690d52 0xc521cac87d139a 0x2734526847514da 0x225e44b877894db) (w 0x2a72542c53f0ded 0x9ac3a783030446 0x1d5a57ecaa70f06 0x1d3a57fc6d50f06)) (q (w 0x2bf43c182dd153a 0x29b457f84dd154e 0xe561ca887d07f6 0x196446f88970cb9) (w 0x273423483950d1a 0x12f443b439590fa 0xe562a183948f07 0x21f6135819b1545))) (q (q (w 0x21f435e8afb0df5 0x12f427187830f42 0x21f436747838fea 0x9ac5378af090fb) (w 0x256c29f887c912f 0x1e0c57b87a1090a 0xacc15182b11122 0x29ac31b42a3855a)) (q (w 0xacc3fa8a4d0546 0x137435e42a3855a 0x1b044a986378d76 0x1aee13f82ad0ede) (w 0x225c36c89530eb9 0xac444886bb15ce 0xa8c15682b30fea 0x9ac43946bb872a)))) (q (q (q (w 0x19643b7865d8cba 0x1aec0b7868d0caa 0xe5413f82ad0546 0x34c18c42a3949a) (w 0x29fc2398879145e 0x13bc2708aed0e72 0x2bda1cac1a909d2 0xe54346c877097a)) (q (w 0x1ce453f8ada8d77 0x11cc53d478389c6 0x1ae243ec31512b6 0x2a2436646b98a7e) (w 0x14e42bb84cb0632 0x374069832f159e 0x153c1f1887907fa 0x3343e487348633))) (q (q (w 0x1ce41a8826b09ba 0xc64239847d0d9a 0xf8c3d983f30706 0x1aec35c8a850a9e) (w 0x16543c1839510fa 0x137439f43198546 0x150c18c43518e86 0xa8c2c88af88633)) (q (w 0x14fc4e142a38632 0xa8e151834f0633 0x1baa1cac4ed0dd5 0x1b9223ec2a309c6) (w 0xa8e151847d0a7e 0x3f223ec15101fd 0x85c53c44cb80b6 0xf6403d839a8d73))))) (q (q (q (q (w 0x1196282832108ca 0x274a0b9c1730479 0x9a43e4423d8832 0x8e62ae82388d77) (w 0x22fa3c1c54b0f25 0x57452c487d8aba 0x22fe2ab89a8912f 0x2a0a23fc3e908fd)) (q (w 0x9b414f49a984da 0x27361358a70853f 0x224a1ccc0730731 0x155c127489384d6) (w 0xbee17f82fa849f 0x2a3a17fc55d1059 0x156452040038006 0x15663ef89968aaf))) (q (q (w 0x2ca416c03b148d 0x157400140b3852a 0x265e2ae8ab28007 0x274e1eb83d10019) (w 0x18e2520c1750481 0x14240064a478156 0x86c10b85d694b3 0x1a7c26d86a094d7)) (q (w 0x138439a45e18bc2 0x137427086a494db 0x2a0e277873894e3 0x259644e896515c5) (w 0x1f32544c2cb0af9 0x1e7439a4a8f865e 0x2a8e15c857c8f3b 0x279c05885430ded)))) (q (q (q (w 0x1ed41a842a38546 0x1924271864c86a3 0x1a1427186788f6b 0x2b8e1068a9c9567) (w 0x2472151c53f0545 0x13743854af18916 0xb7c56c4af78e1e 0xfa415b83c295b3)) (q (w 0x127c1de85ef0fd2 0xa0449347e988e6 0x2bee109892895f3 0x1ae617686b905dd) (w 0x279c36f4afd947a 0x1dc05f812495ff 0x100c1d285ee9603 0x2c0e29e82350eea))) (q (q (w 0x2c16227845b0e39 0x18458181af0481 0x28bc06c80fb00d2 0x13242a786b30d32) (w 0x1b220d7c5410546 0x79c0c54a2f8a82 0x742581c1b5005a 0x67c32d41ff83fe)) (q (w 0x2c1e10d8a3c8cb7 0x115e22b845f0c85 0x2bfa571cae31119 0x3ea57fc2a30a82) (w 0x2c1c1784a95952a 0x5044aa4b0785da 0x3e406687c89613 0x2c2e449813504d6))))))))) (q (q (q (q (q (q (q (q (w 0x6ec02b886901f5 0x9ac0cf8b0b05f6 0xfec57f826b1086 0x6fc53c41af835e) (w 0x1b52421cafd160e 0x28ba57ec6c709da 0x8fa0d7c1af0546 0x2b1c1524a2f8466)) (q (w 0x2c1e2428aff87fe 0xbfc0ed82731471 0x94c4bc86c503f2 0x157411887950ef2) (w 0x6a43d48b0b81be 0x2c360d784c90546 0x8c43ca81ab1615 0x211a0d5c0df0aba))) (q (q (w 0x1f3c360859112a6 0x19430f89e70d5a 0x4d40d5868f0cb2 0x2c34138897901f2) (w 0x6bc06f824b0992 0xa1c54c82428357 0x94c02183fe835f 0xc92347c55d01d2)) (q (w 0x199c37243258836 0xcbc288879892f3 0x1e662aa8789111a 0x2a6636e84e50dc9) (w 0xa8c2a086670dbd 0x27c601d89f0961b 0xa9437883a70c19 0x1e62306c55507fe)))) (q (q (q (w 0x151443b4799890a 0x2c4601d85ee961f 0x3d41ff82a5074e 0x3d623980a5015a) (w 0x2c1a589c14101f9 0x3cc3f44b0781b2 0x2c4c05280ad01ba 0xa6c32140f581ea)) (q (w 0x11cc58480f48537 0x150414d87170e3e 0x2a405084c90546 0x132a07acb0d0356) (w 0x1e6457644cb81ba 0x1ada07ac0f50d56 0x7f43b447998282 0x155430682a50802))) (q (q (w 0x3d63e780f4854b 0xbc417682bf124d 0x183609f8a3a857f 0x12ec24583db0e39) (w 0x189c0ad82a7075a 0xa6c36f89d900ce 0x1c5c20f858f08ae 0x150433687230c86)) (q (w 0x28415183fb069e 0xa9e0d580a901ea 0x87c10a8a7905e1 0x295a3f4c5a713c6) (w 0x56c51b4a3b850e 0x1641ff862708d2 0xbba586c3fb0076 0x1fa410e82f11476))))) (q (q (q (q (w 0x4fc4ec8b0d0b46 0x115c14d86df01b2 0x190c38b871f0b1e 0xa8c15385410e46) (w 0x2b405480f50142 0x2c4207ac1ab014a 0xa6e200840308e2 0x127c4ed803b15bd)) (q (w 0x101423f865f01fa 0x153c06c814108ea 0xa8c2b485410e3e 0x3d607a81ab015a) (w 0x6ae07a82a30f51 0x1002153c0f104c9 0x394378445787d2 0xfac39540e58b46))) (q (q (w 0xe241d780128e57 0x1fa62eb89208f53 0x1a5a490ca490c99 0x39c1ff81930666) (w 0xb86170897c8327 0xb824bec1491321 0x5bc32e42e18a4a 0x19764e28af68a4b)) (q (w 0x3124c8c3d10961 0xf5c25840c58132 0x16d403f4a3b8836 0x16d62488abe80ff) (w 0x9c255fc21305dd 0x7a42864adf85be 0x154c29b875a83d3 0x1bc407080e48aa7)))) (q (q (q (w 0x3964ee844a81c3 0x20c2225c0611455 0x7f428e46f180c2 0x63412a451d8aee) (w 0x2b405282b684ab 0x17262f685c88eb7 0x17b603780730c31 0x27763ab84ed0e25)) (q (w 0x2bde32084ed0c99 0x2c3637584dd0dcd 0x97a569cad301fd 0x1b923dec7bd05b2) (w 0x2baa588c6eb09c6 0xa244ca4aeb94e2 0x24561f58914932b 0x1ce250fc15b143d))) (q (q (w 0x12445784b1389ba 0x2c5616c827c95e3 0x2c5e0cf826904bd 0x123c58cc4190815) (w 0x104c2c184d29637 0x1f763ee83f28b07 0x25320c7c18f0321 0x163c4a0419189f2)) (q (w 0x9e408b810a963b 0x26c0194b1f813a 0xc3c0e481eb03ce 0x2634286835706b2) (w 0x2c7c2b9853f0816 0xdd41f0409b813a 0x138c39641eb86e2 0x26c20743578e4e)))))) (q (q (q (q (q (w 0x14340e3835706b3 0xdc421781170ae6 0xf740b0853f0546 0x113c25a82e70962) (w 0x71e0e7810a822f 0x272204dc09d0136 0x22d436541cf906e 0x2c8e27187269643)) (q (w 0x2c96151872d0a7e 0x12c425a809b081d 0x57433083588137 0x45c592880b0136) (w 0x113c25884b506e2 0x26540d78a568137 0x45c2a186b4822f 0x230c031805d0b46))) (q (q (w 0x1c1432280ab01fe 0x143208bc2a30dc2 0x42c2b981c90a7e 0x202c207809d163e) (w 0xf840af815b022e 0x12c41b883750136 0x26e22784b5026a 0x1c0208bc15b07c1)) (q (w 0x26c2a083598a7e 0x33c06a82b68137 0x20c043466186d6 0x265626e871e810f) (w 0x106438184ed0e3d 0x265438d81ab0e2a 0x2c9e2a085430136 0x1c52594c26b0f71)))) (q (q (q (w 0x29243214b2b8a82 0x2cae59585410d66 0x2cb62b9853f03d1 0x8d629e8235150d) (w 0xbd44488b1f0f71 0x42c04e89808f73 0x14fc3d7850d0392 0x1ee613587b90ae6)) (q (w 0x7420e3c015038d 0x3fa0d1ca6f0346 0x267c34b49819032 0x2c9c3fa89810c4a) (w 0x57c0ae81c70f72 0x150c1b88375026a 0x26c20c880b089e 0x15ca312c5950912))) (q (q (w 0x13441a647b98562 0x42c183800f04ae 0x724158822b0a56 0x68c1a64257838a) (w 0x4261ba800f0212 0x68e08582791659 0x102412b8a6f0212 0x1e5c429837106ea)) (q (w 0x26c20c84b703d6 0x122422785951016 0x3ac12c81a28213 0x7ac3cb81090826) (w 0x26c20c880b06e2 0x1654244844f096e 0xb7400380868213 0x1e445580c90056))))) (q (q (q (q (w 0xf8445881e90a1a 0xacc38681070a7e 0xdc41ba81090f96 0x106420a880b0a86) (w 0x113c2ca84b70136 0xacc46a40878912 0x2c064853f038e 0x113c2a18087002a)) (q (w 0x122404d84151016 0x15ca043c6250b2a 0x97c17a82f91606 0x1ca2084c53f033e) (w 0x2caa0d1c72709b6 0x14fc0d181c78546 0x7a6274869a8347 0xa8c39381a30212))) (q (q (w 0x113c2a1853f1656 0x296a084c0870b2a 0x19c38141a38916 0xa8c30141eb8c4e) (w 0x267c34d42578a82 0x2cac0e387f50c52 0x4d40af810904d6 0x1cb2084c0870a86)) (q (w 0x19c4449869b09de 0x71c08480870b2a 0x7a2084c0870a86 0xa8c33887271126) (w 0x21c084815d0a7e 0x224c2f041c78b2a 0x71c38a866d0356 0x4240ae85410a7e)))) (q (q (q (w 0x21e2ca8543010e 0x42634c84e90e31 0x1c6c44984e10d31 0x16542a181ab0a82) (w 0x7a62a0866c838f 0x4d42a189730f4d 0x71c06c815d0c86 0x4220e3c54103d2)) (q (w 0xcf420541098a82 0x9e6246899083d3 0xdca084c53f0211 0xcf41af894500e6) (w 0xac624689e507a2 0x15ca1f0c4dd0e35 0x102638e8b050a0a 0x180a0f5c1eb01fd))) (q (q (w 0xac4194894513ca 0x102424681eb0832 0x4d43cb80870e02 0x1acc054826b1126) (w 0x16543368abd0c86 0xbd44a4889083d7 0x19b444981eb0563 0x29420f5c26b0b2a)) (q (w 0x150c0f5440981d6 0x71c08485410e2a 0x27c16c810e8213 0x15ca087c0eb04c2) (w 0x1044252830f14b2 0x71e20c8529081e 0x15cc07f81e7048d 0x14c246840f095a))))))) (q (q (q (q (q (q (w 0x9ac04381c70952 0x2af43fa8893026a 0x98c17a82f90b2a 0x1ebc3e4826114a2) (w 0x165455e810f1126 0x1e82029c08704d6 0x3da0e3c30304fa 0x3de0f381b300ae)) (q (w 0xc3c0c0802903d9 0x9ac07b40298816 0x2af43fa8893026a 0x12b401440f78b2a) (w 0x96c07b8573094a 0x224c0e38a6f05f2 0x2af4135810f021a 0x3b406680870b2a))) (q (q (w 0x150c00482b100a6 0xfb42ca8abd1126 0x2a52014c26b0212 0x3e2029c16f02da) (w 0x14c116861b027a 0x19643e880b1019a 0x5400580111526 0x42412585690052)) (q (w 0x1374394402984d6 0xa4592810880a7 0x123420c81e88053 0x3de16b8a9a810f) (w 0x42620c848d12a1 0x2b9a086c06513e9 0x4c1a640298052 0x156c4a7410f8756)))) (q (q (q (w 0x8c433f41c78462 0x7a6244809a83cf 0x198a0f5c2d50eed 0x1a520f6c0291312) (w 0x185c0f682478a86 0x96e3fa80f883db 0x4c246896906c9 0x7a406181ed1342)) (q (w 0x14a20f6c5950832 0x9f6008837901de 0xac63608a070e45 0x7a4014827d03d9) (w 0x96a0f6c5950832 0x1b2212dc15d026a 0xac412d86b31312 0xc441c8827f055a))) (q (q (w 0xa4066804706be 0x165443083d70a82 0xd0c20883430832 0x262434a425b8832) (w 0x96c33186170a86 0x5c006802903da 0x424464852883db 0x3b4075830c84b7)) (q (w 0xac614a878484fb 0xbd63c98ac707f9 0xe4607e801d01f1 0x129647f88f30ba1) (w 0x28fa040c3b50101 0xa4c0b943b5891e 0xdc01087de82e7 0x3e407f83f707e6))))) (q (q (q (q (w 0x12b6075809e8953 0x3f411b803913c1 0x7c4128824d0722 0x102a0f8c5511182) (w 0x1524301450d861e 0xa8c364455b8876 0x26407845e18d96 0x14e40c884c681e3)) (q (w 0xa2c121823f02e2 0xa8c2a087168323 0x19fe0b784d48c4b 0x247a38ec6710682) (w 0x11744cc4777891e 0x1e5e1f383f28f0b 0x113422a83d106f1 0x217a3d3c4b50972))) (q (q (w 0x122c1bc87af88aa 0xde62c987a70922 0x2c2215ac2b507e5 0xcc41ff47a788f6) (w 0xc4c27e87668fa3 0x12841d084a88ecf 0x19f412b871c8fbf 0x54276866909ba)) (q (w 0x24ea38ec0110016 0x1514301485f886a 0x4400580150162 0x22442a386589123) (w 0x27e2448c4e30cf2 0x10ec40284f902da 0x224433c85450cda 0x20120b6c71d0d12)))) (q (q (q (w 0x138c0b646798876 0xad605582b482db 0x19a238ec5471565 0x1374276867d0f1e) (w 0x2674331466982de 0x4412b86890516 0xa9a448c00b002a 0x183c14588910c1a)) (q (w 0x1c7434a82570d12 0xfec00a816f0016 0x216433f42578022 0x72c0b784dd0cfa) (w 0x72e20d837882df 0x72c153c4ed0bf5 0x5b433a825702ba 0x5bc00a80110016))) (q (q (w 0x5b4524801882db 0x54005871d0d2a 0x2c458540198022 0x13742778ae50a4a) (w 0x95c0b780190cda 0x2c008871d0d2a 0x19a431f4019802a 0x4400a800b0032)) (q (w 0xc3c58d82a68023 0x19ec1af40198022 0x1d7c123416d8816 0x1eb4140824682df) (w 0x127c24e83bd0866 0x5bc066841308d2 0x86c176830f119a 0x1a0409f82ef042e)))))) (q (q (q (q (q (w 0xddc1b783730032 0x1504301416f8022 0x25542fd416f82de 0x104c2088469082e) (w 0x180a0e5c011061e 0x104c0e584691246 0x1a0430a813f061e 0xddc1b783730032)) (q (w 0x156c24e42478022 0x26f430a4257827e 0xdcc00c868102de 0xa9e008837706de) (w 0xbbc489821712b1 0x2bd428684170c06 0x1fac234846f08f2 0x1a542ad82571146))) (q (q (w 0x64340813f054e 0x441bb836f06e6 0x17720b7c16f0c2a 0x1fac15e82c70bae) (w 0xdcc340816f0ab6 0x4fc00c837706de 0x18542a486030022 0x209c1fc42578a86)) (q (w 0x44186849d0862 0x11a40668a0d0c06 0x4fc187840b0822 0xdbc1b980190d02) (w 0x95c34a801106ee 0x91c2038588854f 0xb9c00c82a70b36 0x91e2b4816f0572)))) (q (q (q (w 0x4fc2a0875f0c05 0x95c34a82470c2a 0x137426a8664848f 0x91a153c011061e) (w 0x23145104247819a 0x180c05881af093e 0x64340813f0396 0x1a541bb836f06e6)) (q (w 0xb1c15e846904ae 0x4418782470826 0x35c0f8401982de 0x4fc16282ef0436) (w 0x91e00c861702df 0x15f4332851109ad 0x17dc008830f0f86 0x1d9a12bc2ef043a))) (q (q (w 0x150c1b586150886 0x2bc02e8695056e 0x3e407e80b1014e 0x106420a85fb0c06) (w 0x11ec24084870d02 0x11a4209850d019a 0xdbc1b9830f06ee 0x6430b813f0022)) (q (w 0xde4165825686f3 0x198c00c8617027e 0x2bc2d34019848e 0x151c34a4247814e) (w 0x151430180b104af 0x133c104852a86f3 0x138c2fc44cf89aa 0x10ec2af882e89af))))) (q (q (q (q (w 0x138c2a387408a1b 0x137426786648a4b 0x15d40088373061e 0x156e0a0875e899f) (w 0x15c0b645dd819a 0x105c0b6c0cd01fa 0x2bd4187830d0396 0x1a04234814112aa)) (q (w 0xddc2678617091e 0x72e008836f06e6 0x195a0b6c16d0821 0x186c15980c902b2) (w 0x10c44b185910a86 0x127441086150796 0x72c3018923093e 0x11a424786810282))) (q (q (w 0xddc1b980190dd2 0x133c30b801106de 0x180c3af82568397 0x72c20980cd0a8a) (w 0x95e0a08011061e 0x1a44b188970bed 0xde407c80fb026e 0x2c6c2fd80cd01de)) (q (w 0x6437482570d02 0x104c1b7837706e6 0x185c008830f0396 0x198a00cc4d7099e) (w 0xa9c548818d13fa 0x17dc187854f09ba 0xddc00c892b09de 0x66008837306de)))) (q (q (q (w 0xdbc1b983770a49 0x6600c86950022 0x1a61988aa50331 0x100a0e5c4891319) (w 0x26a12bc5310a6e 0xa5c2b6409b8b1e 0x1caa14bc5d709fe 0x1282001c0030b8e)) (q (w 0xc361e082a7887e 0x2192112c22510a9 0x29440e430f8a72 0xdce11889aa8663) (w 0x3f21bbc5450e45 0x23a201fc05d007e 0x2b840d3437981d6 0x1184229800c899f))) (q (q (w 0x14961a3884c89af 0xbc21bbc3770df1 0x2092298c1df03b2 0xa5412145c780ba) (w 0x4ac1ff45f98152 0x17ee17f804301fa 0xa140c74603903a 0x1f940b980a5015a)) (q (w 0x63e11882530f2a 0x176c06e82af0441 0x7cc2ea85cd0b4e 0x103a306c2f105da) (w 0xf5c27a460f8912 0x185e194858d06ce 0x186e0eb81d50485 0x128231fca5705dd)))))))) (q (q (q (q (q (q (q (w 0x320bec43b02fa 0x29a2061c0c3067a 0x161a19ec3db07aa 0x1454565422f845e) (w 0x195e094886e8b0f 0x1e4a331c855060d 0x89443646658a22 0x4b43c1422590ba)) (q (w 0x13b435e412d8f3e 0x54c07f46698d62 0x19d62a286f68cdb 0x19ee031805d0b45) (w 0xe241ad85450659 0x52407c432d87f2 0x53e3f0814e8293 0x29a21adc6730c75))) (q (q (w 0x1e7a339c3d1047a 0xeac3b8467f85aa 0x1a0610f897a8757 0x1ba616a854b0ee5) (w 0x1bca38ec47b1511 0x2402379c511121e 0x11ec33b474188f6 0xd0410484d48cef)) (q (w 0x2c72103c2070a56 0x1f41cd4209891e 0x238c28d407d8646 0xc4e189881e8ecf) (w 0x1e0a28ec51d0af5 0x1df4139856b155a 0x10423b8c55f10de 0x3ac13147738692)))) (q (q (q (w 0x1f0e23787ac8efb 0x12740aa814d0ee1 0x1f860af88028ee3 0x1aaa019c1810065) (w 0xcc0e847e581ae 0x74633d80fc8067 0x14aa3f5c1d703e1 0x9f448b420d841a)) (q (w 0x78c0ff452b864e 0x123c20541ff84ee 0x102e3d1883084ef 0x187a3d1c0a90c89) (w 0x200e05486b112fa 0x207e06780d51599 0x1682412c0cf13d1 0x293a413c2c7057a))) (q (q (w 0x13bc353482f868a 0x44342484d8eaa 0x1a1633386ec8023 0x293a30cc0190c31) (w 0x111415a48598692 0x2dc05e8618856b 0x1a64151869a90bb 0x21b60a1862a90cb)) (q (w 0x1ad4397883b0c89 0x20ec32048918e2a 0x1cb241dc7030e22 0x1c7c3aa864d1082) (w 0x18641a289649083 0x1afc1ad86b29163 0x20ec276884086b7 0x227a1adc89106b6))))) (q (q (q (q (w 0x1ac241dc71f0fea 0x1b7444a880f046a 0x14f441d84ed0e06 0x131c0f1812306b6) (w 0x4442838183036e 0x14fc13287bb05c6 0x22c44dc85450192 0xd241a2804b00a2)) (q (w 0xd40088547097a 0x12e30c8013034a 0x15c40f983810f59 0x23fc47982f105da) (w 0xcec2e48a8c8223 0x69628487b88247 0x2ea0f1c01105b5 0x276c24e849f086a))) (q (q (w 0x94454682528177 0xcee13589d085c7 0x18fa1a2c9d70d59 0x15b21a4c13f11ce) (w 0x76614682eb03b2 0xbae4b381fd0f25 0x2b62040c20b0101 0x164c170420b8b22)) (q (w 0x26e245809a85c3 0x28ea1adc2dd1651 0x1574395450788aa 0x9e620c82788a13) (w 0x48a2aec3d70ce5 0x1cc30b41238086 0x172603389f48ae3 0x20a30bc0b90f49)))) (q (q (q (w 0x20e04780890402 0xb6453787a102d1 0x226008819f162e 0x44540884b0f69) (w 0x5a442d86f882d3 0x1bfc1a880890df6 0x9b41f182a30a8e 0x80626e874c82d3)) (q (w 0x26417d802d0c31 0x1bec0cf87c9157a 0x1bdc26480cb1616 0x4405081a906a2) (w 0x28ac5478360805b 0xc7427a85e907ae 0xa8c00d80730b1a 0xb6625e8311069e))) (q (q (w 0xe0c07d882d0f99 0xbee3d983e307e6 0x32404884f581b2 0xf8c1f9838305b2) (w 0xb425e80a10f66 0x260b483ed0012 0x1f9c016c00109e9 0x1ecc1f98383069e)) (q (w 0xb2064c3e30142 0xb637d84bd0142 0x28ac3e683a510f1 0x324016831d0bd2) (w 0x1bec25e86d7086e 0x1ecc1f98383062a 0x2413583e30546 0x261a781a90142)))))) (q (q (q (q (q (w 0xb615183150dad 0x21e400083a50fcd 0x364064c7cd05f6 0xc5437d84bd05b3) (w 0x10dc1fa8383069e 0xf8c1f981a9005a 0x93409580fc805b 0xe942f780430076)) (q (w 0x29c06f895b0efe 0x29fc26e83e3015e 0x17a605886be89eb 0xd3c01684f514e5) (w 0x2b8c12f402d82d2 0x2c431b44f5833e 0x9ac3fa889709ea 0xe9421387e689eb))) (q (q (w 0x1f3417d88790002 0xfd41f9838301b2 0x13d41a784bd07c6 0x482000c169005a) (w 0x97c0ae8abd05ee 0x67c3da8619013a 0xd4441f80cb0f92 0x9ac00880010dfe)) (q (w 0xb427a83f30862 0xf8c15181690012 0x1a2c0c08a6e8003 0x1cc1cc8351136e) (w 0xa8c016826b0002 0x2c2a000c0090022 0x8c41298795035a 0x2606f854f0162)))) (q (q (q (w 0xb62016c54715d9 0x1ecc1f98383086e 0x151c57680b1013b 0x443b884d097a) (w 0x61a783e30546 0x32e37584ef0d25 0xb40588a330321 0x32c43b82a3109a)) (q (w 0x29f427c89ae805b 0xa2c18883ef14ea 0xb6000802c8197 0x1bfa090c2010ea9) (w 0x6b615181698a8e 0x1bb40d685e913cd 0xf8c04e41ad8546 0x6b41a780b1097a))) (q (q (w 0x374064409d8002 0x1ecc1c184c1046a 0x201c2f88243047e 0x274588828b0162) (w 0x27600081ad069e 0x33406f86bb0df5 0x27c407d40c986a2 0x1ecc1f98383086e)) (q (w 0x13240d6834f07c6 0x1f3443c83a506a2 0xb404e86f70192 0x18042f742018002) (w 0xe9410080af014e 0x132406487cd10f2 0xd3c58883510dee 0x32604e8001005a))))) (q (q (q (q (w 0x29c22186010ab1 0xf8c3d983f1015e 0x8063e68879074a 0x93407e82e90add) (w 0x265c021803b0a72 0x2bc05383ef0bde 0x8042a386ab062a 0x21e41d284bd0352)) (q (w 0x1f3419787890992 0x8042a386ac8403 0x27401681ad069e 0x18da000c0010192) (w 0x32404e80010a8e 0x251c497400181b2 0xda421b85f11416 0xa340f8402d87c6))) (q (q (w 0x443dd409d827e 0xb425f892e8193 0x12c2016c4371416 0x1c02541ad883e) (w 0xdb43c4865b001e 0x13b43aa400f86e2 0x24334404b8e22 0x3c57e84c90a8e)) (q (w 0xfec4b289c30cba 0x164c4c540098002 0x8062a38668801f 0x134211ac9c30166) (w 0x1e2212ac58b04aa 0x2bf216cc54f110a 0x259432e82d912b6 0x6b216cc00107c6)))) (q (q (q (w 0x9942c084b5022e 0xec4009841f08a2 0x67c446865b00a2 0xcbc3c041178f12) (w 0x8d457b811715fa 0x2416c84690096 0xfb415189650cba 0x18620d6c00107f6)) (q (w 0x8c410042f7801a 0x13540c682e51386 0x2bdc08b8afd035a 0x2416c8469046a) (w 0xfec4b2865d0096 0x415183ed0a9e 0x196c42d8afc8013 0x12c32e896507f6))) (q (q (w 0x121417a41178546 0x12c4ee81170342 0xa8c2a789650cba 0x4004811787c6) (w 0xa5c22385a88013 0x17fc1b5855f09fe 0x10942b741a18b9e 0xa8c38c41ad8ac2)) (q (w 0x8d61e08a348403 0x7240e6852709ed 0x19ec243807e8393 0x7d4099812f00ba) (w 0xb2c37a80fd1186 0x1b8202ec13f0f0e 0x94203fc6df0012 0x12d2097c27504e6))))))) (q (q (q (q (q (q (w 0x2632099c48f0b1e 0x13344cb41cd891e 0x9d61ed8a6283eb 0xa8c14bc5410e35) (w 0x174066860e85b3 0x16541ee86e70e16 0x202c43184b30202 0x4cc3a7874b0912)) (q (w 0x56c151872908be 0x4061ea827480bb 0x1cfc18885050735 0x146422487f307e2) (w 0x1eac2be87690aca 0x1c2c165837b0ad2 0x9d4232835084eb 0x298c03d85950dce))) (q (q (w 0x12cc25d8469091a 0x4cc3a7805d0202 0x56c22f8113092e 0x1c2a02ec2a30e52) (w 0x174080c419138a 0x17614b82a30e52 0x1b9a099c2d90e51 0xe340ae874b0d02)) (q (w 0x1b6a13ac05d0c5a 0x9fc15986e70286 0x18b4247874f04ea 0x1d3a0a1c13300ba) (w 0x1d2c104821f13fe 0x50c25a815d0dce 0x174316845f06da 0x33455d41438266)))) (q (q (q (w 0x43c0ae840d0dce 0x9e41d684b10e16 0x7a40a18a63091a 0x4cc02e862d08be) (w 0x18b4340874a821f 0x1d3c2ca86e700ba 0x4cc080810f0b1e 0xe941d3878280bb)) (q (w 0xdac21a83cc8203 0xe843c1410f86fe 0x8b456b41438746 0x77c27e88ee84eb) (w 0x9e62b7856b025e 0x8fa16cc5410d31 0xb9611882511102 0x19aa17ac45912ed))) (q (q (w 0x27ac56242fb80e6 0x8421c85a30e22 0x34c06e805706aa 0xc4407c80ff07e6) (w 0xfb420e83e30f66 0x2439d854f07f6 0xe7c21980a281a7 0x127c3b2849d0082)) (q (w 0x1cec1f183fd13b6 0xa6a020c0af0012 0x155c07e87cd06a6 0x22942a783e31456) (w 0x29c020847108d6 0x1cec1f180d3015e 0x1cec0a0854f0012 0xc4c00140418012))))) (q (q (q (q (w 0x21f43e684cd0246 0x153c1f180e30472 0x28e16f822e8007 0x3fa053c19f0f79) (w 0x24f2069c0f90896 0xf0c15340dd8432 0x11c4235836b01c7 0x11cc17541239452)) (q (w 0x29a41a6884e8433 0x8e60aa88ea845f 0xa6e1838adf108d 0xa9e27d885f0785) (w 0xfe2189c0d907fd 0x72c11743158656 0x72e19e83db07aa 0x283a117c3bb093d))) (q (q (w 0xf41db433d8a62 0x40c28e8131078e 0x17cc2db85eb0c22 0x11dc33b836b0bea) (w 0x3642398915080a 0x157c2a584c9059e 0x1afc220843f086a 0x157c2a5857b0356)) (q (w 0x1dc40d586bf08e6 0x50423981ab0d7e 0x19d4359403d8d82 0xf435b81038012) (w 0x4c63c586b4807b 0xf6576803d0cd2 0x1402164c2c90b41 0x4fc1a282ef00ae)))) (q (q (q (w 0x21cc34386ad0572 0x67c01e87c9019a 0x6dc0c186f6869b 0xd561a2805706a7) (w 0x187c52b80590b45 0xd54108822905de 0x33409f83450722 0xd3413586ad033e)) (q (w 0xd4a048c09103a6 0x3f417780570422 0x4fc15c86b501b2 0xd042c142298d5a) (w 0x2441328229068b 0xd34135819f007a 0x7942c686f68123 0x1a540c08073036e))) (q (q (w 0x2460cf80911326 0xcbc3e685450d65 0x67c13280cd0f12 0xf432c80910f76) (w 0xed201ec1310dee 0xf43344091940a 0x35454b403d95da 0x17d433d80ff01fa)) (q (w 0x8d446288c306d6 0x444250413191e2 0x7961c883368223 0x10fc24d83810ad5) (w 0x36448a81e48453 0x79623a8141080a 0x28a098c1410261 0x28e2c982a1044a)))))) (q (q (q (q (q (w 0x120409584871439 0xf601e8636844b 0x282c2b585371449 0x2a1451386be846b) (w 0x99635b86750d66 0x2a1435f852f11d5 0xa8635b86750d66 0xe8415084e30469)) (q (w 0x9940be88eb0fde 0x1acc54286bf0876 0x1adc0a086b70cea 0xdac18483ce846b) (w 0x12a4237813101ae 0x1e640be88eb0742 0x1acc35f843b046a 0xf43558675150a))) (q (q (w 0x27211ac2650d6e 0x2b0a04ec99d01ae 0x40c35a426581b6 0x234c3554103846a) (w 0xa8630f86bd007a 0x200c0af81390d59 0x4d456080f90c76 0xf435586b1046a)) (q (w 0x4fc51881f08273 0x19a20f8c6ad0586 0xc2611a81030aba 0x40c11a83dd0395) (w 0x164c1e889408397 0x234c2e486ad0d62 0xf435581cb0c3e 0x40c11a848f0d7a)))) (q (q (q (w 0x1ac20e5c6c10612 0x8d40e584190b92 0xf544a0432f8206 0x72c257832f0c3e) (w 0x40c11a848f0612 0xdd44a041cb8d82 0x12e40af81f08613 0x123c35e803d0d56)) (q (w 0x1b040e582350206 0x18ec3fa87c4865f 0x95628f8254866f 0x12dc12a8835066d) (w 0x105420c86b30272 0x123c01e86ab065e 0x72c3608103046a 0x164c0f8432f8c6e))) (q (q (w 0x1b0401e86ab065e 0x1ab20f8c6bd046a 0xf4355800f11a6 0x8d43608103091e) (w 0x7c430f81cb0d7a 0x12dc20c8138801f 0x40c24785930962 0x4e60e582350d82)) (q (w 0x4e4356821f029d 0x187c35e800f0c76 0x7c4150400f83e2 0x29a412a86368273) (w 0x164c247845d08a2 0x8d408181390d5a 0x3c01e86ab0d82 0x18ec3fa8148801f))))) (q (q (q (q (w 0x187c33a86b3001e 0x2a1435f400f83e2 0x1f92007c00f0273 0x19a2007c00f007a) (w 0x40e081800f0de6 0x40c09c867f001d 0x1d22007c03d0d56 0x238c4ed849f03ae)) (q (w 0x1b6c38e88f70f7e 0xf6165814705de 0x27ca029c5b500a5 0x150c314800f0162) (w 0x24ac245844f146e 0xa4365872d00a6 0x18a2029c5410e2a 0x6c43f080f9027a))) (q (q (w 0xc14183865304e2 0x19c44a9853f0ae6 0xa436580d70a86 0xc1c11686288207) (w 0x3e434d827f027a 0x40c39481c7047e 0x3c11880b101ae 0xf5c0d2854305b6)) (q (w 0x150438a805308b6 0x1c9401486cb0ce2 0x40e14a86c480a7 0xa409cc9890d95) (w 0x53e2a3800e8293 0x69624584911255 0x1f120b4c54102d1 0x50446741b1819a)))) (q (q (q (w 0x72e2a28882838f 0x8020f8c43d0e41 0x14cc16642018a82 0x14ac1b142358ed2) (w 0xb361688ab88543 0xc52197c7730c31 0x104390431588aa 0x254448e43378e5e)) (q (w 0x1174228834d95e2 0x12ec2448a4a86a7 0xc221aac109096a 0x2e430c43698926) (w 0xa4c28d4371817e 0xe06058863486ff 0x1d5a1ccc1770bf1 0x102c45743a59312))) (q (q (w 0x4241c6891c874f 0x1c7a1dac41903d2 0x8221dbc5410546 0x9ec39c43bb84b6) (w 0x35c17389090776 0x1c7a1ddc3b70e5a 0xff605883cd8a82 0x141c06143bb8776)) (q (w 0x29942478b1b06d2 0x5b220ac0110e72 0x185c30c83430282 0x235c4e58977063e) (w 0x1f2c3d8416d882e 0x24744a5841d8926 0x19344e5897702da 0x105c46b8415130a)))))))))) (q (q (q (q (q (w 0x1d0a20ac7550022 0xfdc18884c3098e 0x1e54402817109f2 0xd52213c7550876) (w 0xd4e20c815d06a6 0x29941a982b10c99 0x1c7c05884270e72 0xeec3aa8231082a)) (q (w 0x12d41eb8af0882b 0x19340ae84590976 0x438f841b0562 0x111e39c8a650003) (w 0x14dc1f4822903c9 0x11d42a880df0802 0x1d5420a872d088e 0x1c3c3a583a50776))) (q (q (w 0x207423a868e8777 0x7e458580a5015a 0x1de411880df04a6 0x15143a143e98aa2) (w 0x1c7c1f4818f02ee 0x1d5426480df0702 0x124c48e418f8aa2 0x109a1c0c93102da)) (q (w 0x147c1c0871f0162 0x1934129818d09a6 0x1d541188551130a 0x1cb406b870f0682) (w 0x35c13d418f831e 0xeec0c783fd0703 0xfa61a08b1a831f 0x105611d80f50e5a)))) (q (q (q (w 0x21fc32680cd1391 0xd4e1a083530832 0x109e0ae84590969 0x1d541a980010e59) (w 0x63c39c8a65082a 0x61d283bb0e1e 0x103a0c7c3850c0d 0x216c3ab43538926)) (q (w 0xd321c2c3b70eaa 0xd3639c8a650f5e 0x1c7a1d2c4550f49 0x103e00483bb8a92) (w 0x1d2a20ac001001e 0x6c404f444789b6 0x1144215864d1022 0x6c6043891c813f))) (q (q (w 0x27e2a4871f013e 0x14f454b87ff06d5 0x9440cb848701f2 0xb542cf8763027a) (w 0xf74317855f01ae 0x1d5c3aa874b0966 0x1654211823d0912 0x143c1aa891d0b26)) (q (w 0x152438f8551013e 0x1e14408889e813f 0x9442bd853d08d2 0x164c3ab82d50abe) (w 0x65e3aa80d70aa2 0xd5632681371175 0xf5c0cb84bb08ba 0xab42ca83b4832f))))) (q (q (q (q (w 0x27c42e8354855b 0x152438f82ad032e 0x218c084891c813f 0x14a4307800c876b) (w 0x152438f80ef032e 0x1cb4156809f0c32 0x4007824b082a 0x2adc15b409f8e1e)) (q (w 0x12043ff836b152e 0x9443b1853d090e 0x1d5c16a855f1182 0x1c7c0cb83b50b26) (w 0xab43aa85510a92 0xd541dd419781ae 0x65e01a800f032e 0xd34216844d1349))) (q (q (w 0xe14156c49714ca 0x65c39680090e3e 0x27e3878001013e 0x3e20cbc549001d) (w 0x35c0cb871f1022 0x404f813502ba 0x1cb4004871e813f 0x1c3c04f84190836)) (q (w 0xdf406d8a00813f 0x3fc1f383e50042 0x1e6c41080f90942 0x53421e80ab1036) (w 0xdac46182b6869b 0x1d4423c805900be 0x10ec24e80fd118a 0x51406b85430eaa)))) (q (q (w 0x220c35240598e3e 0x1662a4805880bf 0x40a741458e72 0x15bc220864c86ab) (w 0x246413f82ab0a72 0x6ec0f1818d0602 0x242c13685510f8e 0x47c3ab8011053e)) (w 0x1a94116807505ce 0x51431783551106 0x1ce4000800f0e1e 0x29f813e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,869256305565950005),(1,29319661241972435919896595),(2,216055242866692),(4,15100207189),(6,119860593524869),(7,1474612),(8,163),(9,119860593524871),(11,119860593524883),(12,80273342496881),(20,139103321989303),(22,4612190471619271630920),(23,972891882211819653),(24,18135842856281024290144260),(25,3975812848604850446953719545266309),(30,572022030372421697),(31,40134791921671),(32,138546787311701),(36,15503270023),(37,16913072252),(38,13825794191),(41,5192928284427317374889176582586454),(44,815213111715225617),(46,1139537164662710374),(47,15302197360),(52,16949482578546545149634956684547121158),(62,71334740861516989435453573),(63,1013427578131185728),(64,122608365469839),(65,62871743399174749788635270),(67,123709488226505),(68,8523265057949247512745),(72,9408979012007083122736),(77,1148557008301678808),(78,68723839320119),(79,1013416026547224631),(81,631417429234169238489140560029),(83,8523265057949247414408),(89,68725181423645),(93,309514329740787404001386004512),(96,959366236432547868),(97,8043748802220925706402),(98,810733704968315012),(99,572025879535558743),(100,140200551833772),(101,69215615241799853479993365),(105,1842020079102066708),(110,562985690569449504),(112,14647246270964299276292),(113,123315045795670693455175712),(114,37480131907821365579317276),(120,117657878831238),(122,1139537711398051893),(123,572024230805119023),(128,69827377619015),(129,562980193548083220),(132,9445746393866841956512),(134,2751643665),(135,1010260626437822830896550051856),(136,309514329667076999896604573728),(138,66498963579883003948712076),(139,139651399213141),(143,8523620407),(144,16913318012),(145,15053106176229332672544),(150,69827377872919),(151,531458295094239254),(152,6510256201),(153,139103657705574),(156,963870384338944053),(161,69827377635407),(162,1008905829849948177),(164,76472860089334896251289653),(167,1876020),(178,8523358268),(179,10773348923201055662084),(180,14295670908),(181,64875548565557),(182,631414407657584550352029352033),(183,69826572197943),(185,562979093835259945),(189,454892702778163205),(190,563003285440143392),(196,828761848849604741),(197,1026919682631049348),(199,33853944789817235360546820),(200,8449491560009778503700),(201,7379454290852376666167),(203,1744948),(204,10847144907794660253702),(208,21104030014089462360109902238228889646),(209,9445881507354026451127),(210,9408852910117939150934),(211,1040440377788924038),(213,139103724535895),(214,68725852823612),(215,292763115857379348),(216,8302016736099256836208),(225,37479061866046405432672284),(227,6510010376),(228,77077507502618895806029986),(229,1744937),(230,1148541614534877319),(231,855785096551505949),(232,1787969186388164626),(236,563017027993190445),(240,69824827285557),(241,140200686117036),(242,4353895525489427800140),(243,30240126844950),(244,9445872500154771898583),(245,572022027553513494),(246,5152358504997523792227912499404993),(248,9298113844446847803421),(250,14457078637262096629574906081605468164),(255,105016045478050),(256,139103522553943),(257,139654017433777),(258,69825498619933),(259,1144045711421718729),(260,9408979014756534509774),(261,1148557007093506231),(262,139654017433791),(263,1148544363716395151),(266,4362461201),(268,4686036009553343733807),(274,4685900883421171277865),(276,563017030140936269),(279,436900846203641888),(282,314470925601283958557255327788),(284,563003285440168001),(286,1040455223679312073),(291,222656809050118),(294,34088551759894),(295,572008833883758630),(298,77380661335267432657772566),(299,67625804152854),(301,9445746393866841956372),(306,40135865565191),(314,7416460413525734752401),(315,1148541614534877382),(316,1393962652311626442237045220369645328312533014),(317,6509740052),(318,7932987261437885997188),(331,139103656788052),(332,19345063877848428137775132),(333,42540468357467920428179198600027570321),(334,37478951172067865758367772),(335,869282696529510455),(336,4685771473528129174804678913048712),(337,16979255381),(338,314470623664994976676645617668),(339,15053106176229601189969),(342,631417430082850080166658703472),(343,17593662578695),(344,68723168157725),(346,68725181480989),(347,224851335888900),(351,14905541204448148529184),(356,14352138882237063446572),(358,252558810625198520023753236484),(361,563003285440069692),(364,139099495890984),(365,1148524020670759074),(368,1148541613930717359),(369,727944410174865749708068012038),(370,5192774759006482977148132640604180),(373,4686036009553142407215),(377,77078355922229802355146912),(378,8302007727800288780421),(379,981897982155833478),(381,7416419876731310383237),(382,77078355922228152618000549),(383,47832446869511),(388,1153061707776245979),(390,563003284903239712),(391,563012082606768179),(393,6308945990),(394,8302007727800557142149),(395,68726255427661),(396,2072776),(402,8449622216635707891860),(406,66498890031626076663390340),(407,8523368657780892385412),(408,252555787978608090124245843972),(411,138552828133500),(413,106115154436265),(414,4686035980413802225696),(415,1071983718800367782),(418,77077544364579097322766486),(420,382841705675980841),(421,963883583378350214),(422,53332018651165),(424,1884388),(425,1148538315999994006),(427,15302574166),(428,16980279380),(429,869295345141883030),(436,1153061707776221399),(437,224306412503116),(439,923326993851793540),(440,117108525670534),(441,562985691240636452),(443,17046683732),(444,9371914363979785339006),(447,2576175538225075417860921459425333),(448,6510010388),(454,77380587521266241387331744),(456,2147663877),(457,454892702778335252),(458,12885499968),(460,563005482315620381),(466,8302007727800557576340),(467,1787959292192882711),(469,1148536666665394383),(470,9445746396616225054880),(475,16979460183),(479,240187571441019951737509085201),(481,1837530776884428881),(484,109957673000977),(486,16979460180),(487,33853243727977340482420752),(496,126458065199188),(500,1148544913673740489),(510,139095737540629),(511,51682885550102),(514,6510272582),(516,7932969247590541787283),(517,30240126795781),(519,123707205746775),(526,5172559208745083154613084496306308),(531,77379554490087315307241629),(547,15435956325),(555,531476439183843350),(563,42540407589477549259031706479166587036),(571,4686022498754461556768),(574,35735470219272),(575,7919591511),(594,14610384306913283522592),(596,3394583758416938008596),(598,968374535534575763),(610,4612194980717195198500),(613,47831507533831),(615,1040440377788924055),(619,995412629462950021),(639,37783101318059662709833774),(644,51682885427219),(645,138554371768492),(646,4686036006804833181781),(653,38387490413869084560539692),(654,906210496653208166023113195598),(658,1040455223477985487),(660,1013428127551529110),(664,59927746158624),(665,572019281391935567),(666,69825297104947),(681,4685981958111276752969),(685,53332018634774),(689,68726725025851),(691,572022030170824763),(696,623990999105012317271488798853),(702,69826371108926),(703,563017030409265229),(707,2576175538829833489089161882615852),(718,213856219611140),(721,218254266122244),(722,414377898519330836),(723,222652312633348),(724,69827377856604),(725,571992890495377446),(728,3318025),(729,6510272597),(730,1148557008704381135),(733,3219749),(734,3252517),(736,3350821),(737,3186983),(739,40135865663495),(740,4899127313),(741,3350823),(742,216057927548972),(744,217707194990636),(745,216060075294796),(746,222105241501740),(747,224854020571180),(750,83019638153269),(751,454899300049461268),(752,1139528367697477686),(753,16979460196),(754,3252549),(755,3318085),(758,905316443633033328),(759,30830486416546749686530052),(761,222657145061452),(762,217709342736460),(763,756685010740740136),(765,3210017225841173512199),(769,16949421671890264452108659426204991492),(770,33853944789819433645621292),(773,33854018585810625662386222),(774,18610956671574681050394330355585925124),(775,1013430327178879126),(778,1134987379439861884),(779,66498890031623881197068435),(780,9798992004),(781,29140346839060),(785,8523538514),(786,139103254085719),(808,1144000075715485717),(811,572025876313808919),(814,1884360),(815,6510313559),(816,405366852517289988),(817,633883637795466583818462560413),(818,1076430138319487070),(819,8523538497),(822,53327656263688),(823,572010485164728385),(827,8523620432),(828,563009333559468052),(833,34088551882790),(834,1135012667737473111),(835,1040435979876753577),(838,16979918888),(839,423386197420032007),(849,563017029469773901),(855,18135842856281025699545094),(860,14905478154053499658272),(866,32989040254996),(873,122604070346807),(884,8523595831),(888,29139809861637),(892,17047519358),(893,15302311990),(894,15302459505),(895,16913301628),(896,15302557780),(902,1139540463197888669),(923,3320765255821304053764),(928,8523620444),(936,563003284902903825),(937,1144034165945630846),(941,224853684822022),(942,15436529718),(943,46732801212438),(944,572025880072405054),(947,314472437385806328193257930796),(949,77077323026176458423279776),(950,46733271195701),(951,46733271162933),(952,4686035998008270356532),(954,51682885394454),(955,1148557009174143191),(956,47832917008437),(957,69826371133495),(958,968375087236694163),(961,69827377872990),(962,68010268680581851062206621),(963,69823350833184),(966,58032202864642391802298408),(967,127008023060646),(968,1040450275608436886),(969,572025880072536158),(970,30240126828564),(971,50583239294995),(974,126459139850336),(975,69827377872958),(977,963856087936049173),(979,69826572460105),(980,1076480171736342663),(982,3320765255823988736044),(983,77379554463064067738771616),(984,7933005284632488460420),(986,15302098972),(987,7969952819276588228755),(989,1148522920622260386),(991,572022030372397118),(992,46733808001044),(993,29319956358351318570876972),(996,1040432681274646678),(997,999920078253432979),(998,47834460635158),(999,8523538487),(1000,423386199030833174),(1001,563012082607030332),(1002,7969952819276588228756),(1003,972891882211803145),(1004,571992890495352870),(1005,62126769537041),(1006,414377898989232148),(1007,29319956421406662364233748),(1009,9445881505698315427862),(1011,30226466255621554296102916),(1012,33854018585804027250196524),(1013,19647332239752681201336342),(1014,1026920778988101686),(1015,508960090381426720),(1016,562985691106377760),(1018,98966516178965),(1019,67626139820052),(1020,53329065590801),(1021,563000535318700052),(1022,10133700628),(1023,563017029335531597),(1024,88255274563518880117227524),(1026,563009333223923732),(1027,563000536660975669),(1028,58035080926042198874169384),(1030,382843355278901268),(1033,46732801359908),(1034,46732935602208),(1035,900799097895395409),(1036,92368641007625),(1038,30829305680793252013326340),(1039,292768613348335620),(1040,436900846605959197),(1041,423386197419933718),(1042,26642407428),(1043,213859374194732),(1044,531454996156563478),(1045,531470389453570070),(1047,127007083389063),(1048,29139205685253),(1049,68725651243059),(1051,104465954168855),(1052,382838957232504861),(1053,9298113875237132959826),(1054,563017031214342189),(1057,14905541230836763238432),(1058,633883637795502616463772221585),(1059,633902376256405123706014400657),(1060,9445881505702342918306),(1061,68725181661213),(1063,1013430327178879174),(1064,972895730301067411),(1065,1148541614467588279),(1066,869298643609600157),(1067,633893309312739995191453434013),(1068,127008022913159),(1070,99516339626118),(1072,77380587521266241387438240),(1074,1139528367697362984),(1075,1144052858179518559),(1076,101167352037399),(1077,1040435979876753583),(1078,1008885487811174433),(1079,69827377741886),(1080,69827377684542),(1081,1148524020201087142),(1082,1013431976379195542),(1083,1867944),(1084,51682885672982),(1085,572025879736934494),(1089,1867817),(1091,8523368653936024158343),(1092,122608365330557),(1093,42373057341170530489616977655539933334),(1095,532369834232716843631435153543),(1097,77380587377132908953485472),(1099,9408852893623184072861),(1100,972895730300788883),(1101,309519165997544756919897989124),(1102,1638441),(1104,1153061707239137455),(1105,508960090381426753),(1107,508960090381459488),(1108,382843355748802580),(1109,869296994543485073),(1110,62870636594530327214686230),(1113,64875347238965),(1114,3691249684),(1115,64079746868077093224218708),(1116,53332488708128),(1118,50583642480660),(1119,571992890495377430),(1120,64875347238931),(1121,5704515603),(1122,53332421550112),(1123,53331683303456),(1125,53332421550148),(1126,508960089911697440),(1128,999917329072070854),(1131,1148536666665377993),(1132,508960090381475872),(1133,572022031244574779),(1134,8523287566048020906046),(1135,1148557008100139191),(1136,869299193969549462),(1137,69826907979835),(1138,69826908004411),(1139,218258762702880),(1141,563003285440167968),(1142,15053052124237241376800),(1144,53331616145440),(1145,68725651284027),(1146,572024230804594735),(1147,572022030170726447),(1148,1040453574210543817),(1149,999917329072070806),(1150,9298127387684947132540),(1151,563000535318634528),(1153,46731995906053),(1154,869298644079050780),(1155,69825297129531),(1157,1157494381789184064),(1158,12147720276),(1159,130857387614409),(1160,40134926139412),(1161,68723839295520),(1162,64877494984723),(1163,1040449725718405270),(1164,64874877435942),(1165,30239321489425),(1166,119860593524848),(1168,85769423872053),(1169,563003286044188704),(1170,53332153114644),(1171,1819489987478298665),(1172,571992890025566240),(1174,972895730502393991),(1176,1040453574143418569),(1177,8523368657784785150088),(1178,53332153114679),(1179,53332622778385),(1180,9297978721614351212598),(1183,7969925795479599325320),(1184,1153061707776245966),(1185,7969916788280344584325),(1189,1148538315999994054),(1190,563017030878896181),(1194,508960090515644448),(1195,62128917282833),(1197,51682885673015),(1198,572010484694515741),(1199,51682885648406),(1200,9334921799940239065116),(1202,1638568),(1205,292182262348916477983153790980),(1206,563005484463366173),(1207,563003285842878496),(1208,53332018438166),(1210,53329870954518),(1211,8117540287063193264261),(1212,1026926276680384599),(1215,382841706145816605),(1217,105011279749170),(1218,68723033915421),(1219,563003286044188737),(1220,8523276341),(1222,122060287959175),(1223,562996687028019253),(1226,14227923028),(1229,572025879736934462),(1233,4362526773),(1235,1153061706366836926),(1236,77077322904560024413290656),(1237,562985691106394148),(1238,62871706577752443885592712),(1239,129757741613093),(1240,563003285440184388),(1241,53330676531260),(1242,100616455241791),(1245,53330676514864),(1246,563003284097843253),(1247,65289853509024612403519621),(1248,51682885427238),(1249,1867976),(1251,51682885484599),(1252,3557007382),(1253,995412629462950000),(1254,77378373722800370482413725),(1255,14362787959),(1257,1013429776953188485),(1258,8523726935),(1260,5839003656),(1261,53332622811168),(1262,17047289982),(1263,117662039179350),(1265,21762140573662811898560516),(1266,999917878961954963),(1267,5839003668),(1270,66498890031625530464845957),(1271,15973802023),(1273,3691151377),(1275,46732801130504),(1277,91817140215858),(1279,8523358256),(1281,77379554490085665703985309),(1283,46733808074805),(1284,1842007985816510510),(1285,68726725238869),(1286,563003285440045109),(1287,69827377856572),(1288,2140070035821533782020),(1289,68723436593188),(1290,69827377504309),(1291,68725584339012),(1292,2271810629665761341916591130017801),(1293,69826572197929),(1295,68010268698602296885616785),(1297,247615211824315199224088666133),(1298,247615816471723975772100722760),(1302,68726724976693),(1303,32989308690452),(1308,30829748429675369062522886),(1310,1819524072808636460),(1312,238718270792957957),(1313,1008898681883779112),(1314,100063880069172),(1315,756690505009790997),(1316,5838905373),(1318,2072617),(1320,869295895434592406),(1321,292763115857453076),(1322,1783494178157273166),(1323,217707664891948),(1325,1153061707239137463),(1326,2662693),(1327,981897982156013608),(1328,68726724984883),(1330,1157565304919687264),(1331,9408708777335999340706),(1333,1842034374364053553),(1334,126458870366249),(1335,869299743725289634),(1336,1376359),(1339,67623992074276),(1340,1819489987679658030),(1341,1008905279020638229),(1343,98963563388949),(1345,15033172009),(1349,508942495712141344),(1355,224855832305670),(1356,1026930679089078336),(1358,1144041311227461801),(1359,490925348289396781),(1360,4686022498752313917487),(1361,105011884179550),(1363,16980033590),(1364,722987208043732520057752944644),(1365,1008892084881104917),(1367,307038147283241843596432998420),(1368,58337681405931764137042065),(1370,1013431426018943123),(1375,292768063793995808),(1379,127004733988935),(1380,3136216737647807332357),(1383,2028451434957481429006239620284422),(1384,722987208486467894123423760388),(1385,270245116848013317),(1386,37479061875055253954797596),(1389,6510272532),(1390,53329065574417),(1395,2072744),(1396,15302656096),(1397,1884328),(1399,139653480300710),(1401,2028451434957481429006789376000004),(1403,13423050780),(1404,14905261979071758606377),(1405,571992889958408224),(1406,13423263798),(1407,8523143429417253658646),(1408,66498779238544706290983045),(1411,127004734120023),(1413,3763527634444456624148),(1414,15436611648),(1415,1745064),(1416,15302393920),(1417,15033229408),(1418,869298094726373530),(1420,1013431976379097286),(1424,963870381587038228),(1425,125358687789142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128429c857f079d 0x127423c846f1232 0xbf40c687550882 0x47c3ab82750376) (w 0x1d432685470e86 0x1544387808502b2 0xa7c09a809f0e72 0x9d6000800f04da)) (q (w 0x3c04f81450c5d 0x18ba0a2c2750002 0x3c0a2822d00b2 0x604f87390002) (w 0x4d40ac891b0c5d 0xd340e5871e80b3 0x1a9402c864d0d4a 0x27c39c829f0002))) (q (q (w 0x16604483508003 0x1b54007854704ce 0x3c2a388770002 0xa5422088328113) (w 0x2b74317409f930a 0x2c4059864d02b2 0x151438f41458d4a 0x21dc29f8755028a)) (q (w 0xd420a2c0890e72 0x1c3c48b81cb8a8a 0x9d609a80a90ffa 0x47419d8b150065) (w 0x25dc05f81190236 0x442f68619064e 0x1f5408280c28067 0xcc05c84ad10a2)))) (q (q (q (w 0x105c49682750c9a 0x436a870f0022 0x10e43b3857c8067 0x1d5c23d87bf093a) (w 0x74c15c82df0a9a 0x1f2452882610e96 0x104a05fc26b01d6 0xd0c02a825d0102)) (q (w 0xbea02ac619033a 0x9ac0088a6f05f2 0x17b4135805504c2 0x1560ac8135017e) (w 0x4d402a80cd0ebd 0x35400f89e280ab 0x16944e488c301fe 0x19340b1843d010a))) (q (q (w 0xcc38f80b100aa 0x2240a281a9026a 0x1ce438780010daa 0xec0f285ee8067) (w 0x15624f89db073e 0x3f41c883ff122a 0x11d406c875512de 0xcc396854f076e)) (q (w 0x1012019c739026a 0x153c23a896f00aa 0x1560a0839101fa 0x25dc1fc827d06a5) (w 0x105c46b89cb123a 0x29402a872d02da 0x1d7c07c871f0142 0x19340a0870f0022))))) (q (q (q (q (w 0x222a040c755013e 0x165c16f8081019a 0x1b54008826b139a 0x27c32680330002) (w 0x1f7a042c7390eaa 0x2c421d892302fa 0x245c57540bf8282 0x41606680d90e5a)) (q (w 0x1d0433b83a3021d 0x17f42a5847b0f26 0x16c00282b70eae 0x3f41c88081014a) (w 0x1c7c082810d01f2 0x1c3c04286a5017e 0x1d540a080010daa 0x9ac02f40818e72))) (q (q (w 0x17e00882f30a7e 0x14e429b8393159d 0x230c47385f508ee 0x354462847b13b6) (w 0xc02042c14101f2 0x74c113851b1546 0x9ac3e4874b14a2 0x231406680850d4a)) (q (w 0x11ec07c88e313b6 0xacc02f87570a96 0xff400086d50282 0x2164ae890a80bf) (w 0x1b54008889315cd 0xb9c02f864d010a 0xf342b481410002 0xce01987390102)))) (q (q (q (w 0x166133805910ed 0x162019c0330111 0x2924007405f8a8e 0x21626d87428103) (w 0x4040b985450fd2 0x238c1ff877505d6 0x1d5c06c848513aa 0x204326815d055a)) (q (w 0x1b540148755001e 0x2438f841b0a9e 0x15140424081881e 0x106407587910e96) (w 0xc540158366810b 0x226193841907ae 0x3c3aa83990e85 0x106417a864d0a92))) (q (q (w 0x24b404286190a8a 0xdfa042c4190052 0x1e4c5078a2d1416 0x117403e846909f2) (w 0x2cc326815d0f0a 0x1d5c2a683d706f6 0x10640ae845d0ed6 0x14f44c2407d87ae)) (q (w 0x3c03e864d1076 0xa43aa874b0a8e 0xd04017407d8e3e 0x1f620c83d700fa) (w 0x1c407e813d0c5d 0x14a41af80cd00ae 0x4448e80c307a2 0x20a082c3290832)))))) (q (q (q (q (q (w 0x193431783dd00ee 0x2724086813500ae 0x3c53f80f913ee 0xdd430780cd0a8e) (w 0x1c7c20c807d020a 0x111c3a14007800e 0x1e042800700ef 0x15c4708a7f01fd)) (q (w 0xd7c31782b9027a 0xf5c191894310de 0x14a4206891d08d2 0x214c3aa87570832) (w 0x250c0d8407d8052 0x1f4066810d0c5e 0x1064003823d0682 0x1862003c0850e3e))) (q (q (w 0x2baa03ec0ed01d6 0x1f420c81a90f22 0x1b54040872d000e 0x27944448260800f) (w 0x1d5c20883430c32 0x1d54429841900fa 0x1d5a040c26b0052 0x1d5415c82df10e2)) (q (w 0x9ac34381ca810b 0x1cb404280090e3e 0x20635280290102 0x9ac20c857100ed) (w 0x9ac05340778052 0x106c17a8920810b 0x2402f871f001e 0x1cc04280770e5a)))) (q (q (q (w 0x1b5400386a50102 0x638780010066 0x12ea003c295141d 0x1692019c4b90852) (w 0x2439140778162 0xc444d740818e62 0x24321408589f2 0x183c06140a78c8a)) (q (w 0x41620c80eb10a2 0x90a087c41b0749 0x2544af411983ba 0x3640a0805501f2) (w 0x46e0b48336812b 0x47621d84410c85 0x3920a2c0c30825 0x189439240e593b6))) (q (q (w 0x5a6100872682c7 0xafa0b6c2810ed9 0x1c7a0d8cafb14f2 0x25320f2c755141a) (w 0xf6c25d42018a72 0x9f614685d684eb 0x28a146c201047d 0x1f4197429f82ba)) (q (w 0x1c440d58704855b 0x190c05e88b6857f 0xbe606b85c885e7 0x25aa17dc46b08ad) (w 0xcd41ff42fd8fa2 0x1ea41b240e981d2 0x104a18ac36309a6 0x2112191c8bf019a))))) (q (q (q (q (w 0x221a197c84714ce 0x274c01740498092 0x83610684d2866b 0x13e023804f0629) (w 0x1144009c01305ed 0x4a17bc45d156a 0x56c13a4013802e 0x1b7c15186e0802f)) (q (w 0x9d61e4862e82b7 0x2bba18ac1411029 0x13240c68a3903de 0xd0e50687148677) (w 0xd5639384c50e59 0x4a1b2c3d70025 0x12d41d6837f8916 0x2a7c2b64017802e))) (q (q (w 0xebc23343858526 0xc244a0858506da 0x64618881908727 0x1a4a1ccc3e31361) (w 0x50409f869d0052 0xe8e155800e873f 0x25021d2c3ab05ed 0x15ca1d5c8d7091e)) (q (w 0xeb6218843d12c2 0x3c34f82950fa5 0x110435285490a8a 0x1a621dac5410d4e) (w 0x3a1dac3b5069a 0xae445943bb8a86 0x1514285839a8793 0x1cda1cdc461063e)))) (q (q (q (w 0x23144618391006a 0xdb40a080d70106 0x8ac1cd869906f6 0x18740ac807b011e) (w 0x1a941dc83cb077a 0xd61da86390d1a 0xe6c34c814111d5 0x56403d808f0456)) (q (w 0x105c1b3422b8d4e 0x255c21d8699063e 0x8ae353822b0c3a 0x25dc30b898d0bed) (w 0x127c34c8469082e 0x18744ab81530876 0xd4115838b07b2 0x18e434686a70d4a))) (q (q (w 0x105c30b4035876a 0x15c0e3422b88c2 0x10d439b4035806a 0x1fbc2e388f10722) (w 0x4920e3c14101ae 0x3c0ac807b0556 0x29421880a11032 0x71c3f7827b01fa)) (q (w 0xdec353814101ae 0x18e434680350d2e 0x246201ac3b50d4a 0x278c13c80390a72) (w 0x2fc46188c512ae 0x5041c880fd0876 0x1a6213dc0d70aa2 0x1a5c061827b11a2))))))) (q (q (q (q (q (q (w 0x297c1ce82e70caa 0x1a9452f849509da 0x232155c68d0d4e 0x22ac15c84c9041e) (w 0x41c04988c105c6 0xdac21781c70b96 0xf7c218843f02b2 0x1fbc2e3881911e2)) (q (w 0xdd424b8655069e 0x3f402b80f90846 0x1a3435385510282 0x2634077408d81ae) (w 0x114c20b88fb0f96 0x23ac1d0827a8127 0x1a5c04986991246 0x92c1738141011a))) (q (q (w 0x18e434686a70d4a 0xed401a82ab0926 0x64c03440358d52 0xd3c02a40698d2e) (w 0x14dc168822900d2 0xbec1ff882304a2 0x14243ba868f0802 0x1a9c2a8847501ce)) (q (w 0x12fc51240558d1a 0x2361f186a30ad6 0x23429c81f504a5 0x249400187cd004a) (w 0xe2a8843b0732 0xd601a80550d35 0x21da02ac54110c9 0x150434c83ad0a0a)))) (q (q (q (w 0x1542c8849314be 0x25202ac20b11be 0x259402a86a7069e 0x30a046c4750d22) (w 0x3ac428822b06a6 0x105c49689770bee 0x1a64046869b0127 0x1a9c220843b0c72)) (q (w 0x1954218896500aa 0x195404940558d22 0x2fc02f800e811b 0x1a44046869900bf) (w 0x114c46b8a5e811b 0x17c34c841708c2 0x1a9202fc691011a 0x1a5c02a81410fde))) (q (q (w 0xe7c24e405f80be 0x17c35388df08d2 0xb6202fc0550d22 0x237c234813b1042) (w 0x18e404f8196811b 0x24c4b886988127 0x27c00788e1019a 0x18e404686a705be)) (q (w 0x1a6a02fc69100be 0xd402a805f0cbe 0x129c45040358d52 0x49434c885507f2) (w 0x206407f80a10162 0xe3c30e8697027a 0x297c1ed83d70712 0x164c0d189a705ee))))) (q (q (q (q (w 0x28c133800f05be 0xd434e815d0d52 0x2b407d40558caa 0x11fc17e805f80c6) (w 0x36434c841b0d2e 0x1dac1bd80090a9e 0x123c17b8a5f0d36 0x57435484690922)) (q (w 0x1542c480350d3a 0x68c16f8267001e 0x1aa42c986550146 0x15601a869d02ba) (w 0xa6416881950499 0x95413886a10476 0x187409781df108e 0x1f8c2e4856f0ad6))) (q (q (w 0x215420c869701ae 0x2435382e10d36 0x1a64218845f05ee 0x195425c8a03096e) (w 0x44c354859305ce 0x154401a869d02ba 0x1a2046c0550d22 0xb4423f83ff01d2)) (q (w 0x106c34b89c71382 0xdec00480e70d32 0xbdc52f869b0ed6 0x11a42458491091e) (w 0x1a740ae86a9011a 0x1543488551006a 0x18742e4869680d3 0x1a6c00b83d701ce)))) (q (q (q (w 0x123c25384a314be 0x1aa42c9848b0922 0x5e01a869d02ba 0x164c213841b12c9) (w 0x5c01a869d0d52 0x23602a869100d2 0x1e409282450535 0xb6c455885510ae)) (q (w 0x16242c281070a42 0xf5452f842f06d2 0x35c2e4861d07b6 0x195425584190d2e) (w 0x1a6c00b815d0b26 0x1aa401a869d0012 0x24c1d284b48127 0x23434c80090d36))) (q (q (w 0x1aa42c98069002e 0x1a4401a869d02ba 0x296c348401780aa 0x18e42c98137116a) (w 0xd434e848f002e 0x2434d8a470d52 0x5e00b80350d3a 0x5e00b8b0f0d31)) (q (w 0x1a9427185450d3d 0x19542678144806b 0xdd41b683b30682 0x15d4575890f040e) (w 0x1f40a24055802e 0x2c433640698caa 0xd8402b80710c3a 0x1a404383290d3a)))))) (q (q (q (q (q (w 0xdd402a8547001e 0x81c1d983af06da 0x21dc5758341121e 0xd434c80170aea) (w 0x152c23d803c806b 0x15619e8a3c807b 0x272034c4750129 0x11c411740718586)) (q (w 0x24e21a849c811b 0x6ba04ac5430355 0x29da04ec14b0152 0x14c4178894d03aa) (w 0x5fc00740a3850e 0x3a60c4800e81cf 0x3a075c2a9001d 0x2f400740ef8492))) (q (q (w 0x2de05b800e817b 0x3a083c26d001d 0x9a4007412f830a 0x51611d82708277) (w 0x62a0bfc23b04dd 0x8ec40441858476 0x62e486800e8313 0x3a0c9c905001d)) (q (w 0x8ec53d40c18182 0x68e11d87f4832b 0x3a0d5c23b14fd 0x8ec07a41c79352) (w 0x31611d80c481eb 0x3a0efc85d001d 0x164007411b8236 0x7d6179800e80b3)))) (q (q (q (w 0x3a105c23b057d 0x1f040bd400f865e 0x7c406417b8636 0x8c441c40218042) (w 0x4dc0558b20841f 0x29c0148715026f 0x26242f0422b88be 0x14c040422f8052)) (q (w 0xeec2ca8497045e 0x6940a4808080a7 0x8ac1dd8595096a 0xe320a4c053083e) (w 0x14c2ca8149083e 0xacc10780a680a7 0x1c541dd805304fe 0x29a029c0290bc2))) (q (q (w 0xa4029815d026e 0x139c00040538e2a 0x20140a7872709f6 0x1c5405984450156) (w 0x14c19b815d014e 0x139c27180008157 0x8b44f98628826f 0x2042c98983060e)) (q (w 0x1dbc058827f0272 0x273c36580ab0462 0xfbc1aa41398e2a 0x66401c80fb029e) (w 0x1eb42e2856d03b6 0x12042e984ff04f2 0x212c3ff872d1336 0xea429d853d046e))))) (q (q (q (q (w 0x1d84128824d03f6 0x273c36582e70af2 0x2042af81a90e2a 0x19c40558139038e) (w 0x1b2c16a8053066e 0x2ac09c81c70102 0x2ae36580d70ce2 0x1cb405584ef0d35)) (q (w 0x2d456482428157 0x52627780008273 0x2ac44b869b09e6 0x14c19b80b3014e) (w 0x49c32b41998e2a 0x20c40cc8081024f 0x2d402983370042 0x209452a41a58e2a))) (q (q (w 0xfcc1f2889a838f 0x2c40e385a907ee 0xcdc28a812c838f 0x1c52096c72d00a6) (w 0x6940298337038e 0x664040812d0e5a 0x6ec02b89f6825b 0x88c1ad819b019a)) (q (w 0x266a0ccc7150156 0x3e4394887b0256 0x664040812d153a 0x13bc34d826b112e) (w 0x29c27680ab0162 0x14c19b87150166 0x138c0a7872680a7 0x4a029c72d00a6)))) (q (q (q (w 0x2902040c45308c2 0x138c4ef40a7815a 0xb3c16b81a0825b 0x9da0ccc481090e) (w 0x1ddc20c82090762 0x6961e883648343 0xc220e3c4191265 0x123c25c81a5047a)) (q (w 0x826141827c83f7 0xdba107c41711ad 0x72a111c9770172 0x43c20c88990682) (w 0x6417a87b48457 0x24b42a2834f0002 0xc3c4c2422f8832 0x65c14a88530e8e))) (q (q (w 0x8bc2a2834f0002 0x8dc4298758846f 0x213c0d242378052 0x1d3211dc41913da) (w 0x411d834109b2 0x15141a786150e8a 0x9160148419125a 0x1cfc43d81991335)) (q (w 0xd0400384fb09fa 0x400c823b032e 0x15141f6834f092e 0x8dc1178419125a) (w 0x8ac0824007848a 0x1e0038015802a 0x106449680890c31 0x166425a4019802a)))))))) (q (q (q (q (q (q (q (w 0xd9c1ee81c902c2 0x1224217802b0216 0xc9c2a0800d07f2 0x21c20c800b05ea) (w 0x186400c8015000e 0x1e00a8419125a 0x64003823d0025 0x8f40e54007810e)) (q (w 0x362a881ea8017 0x3406686d310e9 0x15043a680070da2 0xa3c373400d832e) (w 0x88c2c9864b0d8a 0x343a781cd0756 0x43c3a681970142 0x1c36884190a82))) (q (q (w 0x2c00940078cfa 0x1e003800b810e 0x2641af80470c31 0x1c48b83410476) (w 0x2c1eb831f021e 0x13241a840078832 0x72a003c0070a8a 0x4375400b8a4a)) (q (w 0x10640058012801b 0x1e0038455089a 0x1c6a005c7cf0e29 0x276c2fa4015812a) (w 0x6605680f30b46 0x220a015c2a30081 0x81c4874041829e 0x123437584ed0dba)))) (q (q (q (w 0xd0458c4047891e 0x11e02383950dba 0x140a044c54b01ed 0x14c3924095870e) (w 0xb4a04cc3ed0876 0x10ec3fd828b0196 0x28b40bb80948197 0x1d6a04ac1c11426)) (q (w 0x287a069c0d30996 0x15417640f38836 0x24e236809280ab 0x118c15981591601) (w 0x5860d284b08217 0xa2c0588191140d 0x2c3c4c386988323 0x2c3c01a88648333))) (q (q (w 0x152c332890e8383 0x7260e086a7002e 0x10ec2d4852d0aed 0x72434d80090d3a) (w 0x152c0e086a70abe 0x2c3c34c80170d4a 0x240cc869c802f 0x2c3c34c869b0056)) (q (w 0xc8408241c18d26 0x1241ae85f7034e 0x8f420c81a5066a 0x1a9a082c3410caa) (w 0x1a7434981990a7e 0x259400b81c1020a 0x53a00bca710d42 0x1a9c21d80350312))))) (q (q (q (q (w 0x1a64082869d0a7e 0xdaa01ac965161e 0x2baa082c481090e 0x245214035806a) (w 0x1a6401a869b002e 0xdf45114017961e 0x12a201ac3f107e6 0x21da0c4c3f706fa)) (q (w 0x2d40bd4017802e 0x21e42388002816b 0x582001c02b01be 0x1064247858f0136) (w 0x116c28f80128137 0x58604d87770342 0x7a408488610ea5 0x194407c417b8832))) (q (q (w 0x35c0bd813502ba 0x10640f481610e46 0x1c8a0b0c595000e 0xa8c029417b8a82) (w 0x1504055419987da 0x136c0b440ab8496 0x2ac2a080150a7e 0x1ba400ac1610332)) (q (w 0x106422d84b108d2 0x7b2055c59507ae 0x21c2ca841903d2 0x2ae00a85750156) (w 0x2ac00a87cf00a5 0x6c200ac3190a82 0x1fc2055c6f10b4e 0x1bac39c875502aa)))) (q (q (q (w 0x2ec47887c282c3 0x34406d859c8177 0x27dc01c82e281a3 0x16e42e180d11052) (w 0x1b22068c5511002 0x7c432740db9272 0x28c3064169823a 0x1c8c15187308333)) (q (w 0x1b2400486ca834f 0x8c406841b18d9a 0x5401486ca8383 0x82447a89288393) (w 0x24c2f9836b00aa 0x157c2a581570ea2 0x24e0de801680ab 0x5a0abc81704e9))) (q (q (w 0xaec50841b98372 0x9cc46d41bd8582 0x7a61d487e8839b 0xbb404e81f30061) (w 0x3fc07c82f1006e 0xbd20f5c0a90512 0x51c43641ed8836 0x8262a085e083e3)) (q (w 0xa1c50488ed0f59 0x4c4364422b828e 0x11fc1c8896a845f 0x8de0a080d908ea) (w 0x1eba060c0c103e9 0x116407941f58836 0x7ee20c81fa81e7 0x86211dc55505d5)))))) (q (q (q (q (q (w 0x143401542198aaa 0xb6016802a848b 0x2a82124c28b0519 0x2bc010424d8abe) (w 0x89e11380168043 0x5a0c0c181002d 0x8b400b40e781ce 0x9461358016845b)) (q (w 0x5a083c107002d 0x1b400b407580ea 0x1be037801680db 0x5a097c12f002d) (w 0x66c00b413b8276 0x67e0cf80168337 0x5a0c1c183002d 0x1cc00b4187830e))) (q (q (w 0x6760ce801680e7 0x5a0dac1b5002d 0x6ec00b41b38366 0x5e0db80168377) (w 0xbb20a2c1a90289 0x22e20d4c2ef0fd6 0x67c26a41b7886a 0x80610089aa84a7)) (q (w 0x9560cf825104b9 0x23c20cdc19b10a9 0x153c03482370282 0x2542524267887e) (w 0x2942d385a3124e 0x132c37886090d5e 0x44204ac28b01a6 0x34e25083a1035a)))) (q (q (q (w 0x10c199805f1039 0x3ec00f824080bf 0x14f4579401f815a 0xfd41c1831c8223) (w 0x1e3c2a28336835b 0x3fa025c04b0242 0x12c37f41f183e2 0x9640c081b88097)) (q (w 0x32603983450192 0x6e412f818114dd 0x1e3c19b418184a2 0x15f42438aae84b3) (w 0x3dc28b85370aca 0x67c0d940f78a96 0x5c44fb874d00ae 0x73440981290a26))) (q (q (w 0x3dc0e182330ace 0x29bc0e982b90162 0x1d5416f87590a96 0x8b418081410d12) (w 0x1bb4128813504fe 0x67403681ba81ef 0x2c0409280b90c32 0x1e407b872108b2)) (q (w 0xc040a0873b14de 0x193c09a827f045a 0x1b634486ed04a2 0x39c44781df01dd) (w 0x29bc03c806d0236 0x9fc344822d0602 0x1bb412881350c9e 0x1b409e863080db))))) (q (q (q (q (w 0xa2456981ea80db 0x67c02540798152 0x1e60a580788097 0x2a612387970b4d) (w 0x1aa05cc1070605 0xdac2d783c1078a 0x2bc01c8a97000a 0xe61288872800b)) (q (w 0x13b438240f7833e 0x94412f41258e5a 0xd2c02882608253 0x1461298a6f04a2) (w 0x11604780450115 0x23e24284f10549 0x219c39785530e99 0x1c220a5c7550e22))) (q (q (w 0x38427187030a8a 0x45c06c8775003e 0x157c41e823b0ba2 0x152c24288e30aea) (w 0xfec07a813281c3 0x23c0cf8b06822f 0x45c38886d70296 0x27543ba8513003e)) (q (w 0x12140f080e101b2 0x2bfa047c3fb0aea 0x59a070c19f10d2 0x284c11f80238046) (w 0x16ec2e682850466 0x61e0c381b48297 0x6ce0ce80ed04b9 0xebc024802f0c31)))) (q (q (q (w 0xbe1a0890f040e 0x1072024c4d712ed 0x83c024894b08a6 0x7362a28ae88387) (w 0x6120efc3410541 0x6ec0dc82270302 0x189439d4181833e 0x9c0128794830b)) (q (w 0x9e1428a2e804b 0x6d20f0c19f09a1 0x1cd20dac25f03fe 0x4f431541eb9626) (w 0x8ce07381e283ff 0x8ee16f82510365 0x41c05c823301dd 0x116c22780128173))) (q (q (w 0x91e01486d08467 0x1b7c00a80290d91 0x9ae275874284d3 0x192a007c15f001d) (w 0x198a0afc74d0562 0x11340d2426d82ba 0x9be20d84b9096a 0x9bc138c49106fd)) (q (w 0xe5c00941f583ea 0x106408480330976 0x1b3411786c68067 0x8be2ad86de8213) (w 0x4ec0ce80ed04c5 0x244c16380ba81db 0xdaa05dc9bd0146 0x35c0d4419d94d6))))))) (q (q (q (q (q (q (w 0xc7450b41a98586 0x2141fb40af815e 0x2c4042c0770cf2 0x1e4327426f8876) (w 0x1d3402e864a84e7 0x6a609f81a884eb 0x3e410d8063103d 0x4fc17682f101fe)) (q (w 0x207c0e885d08437 0xb1c05180a5015a 0x74609f821b057a 0xc12060c0c101dd) (w 0xa7a10dc22703c6 0x86c185427784a2 0x41c2c9815d0746 0x15441e485888437))) (q (q (w 0x9ee1de88c684f3 0xaf4115819d05e1 0x9ec2f986b9058e 0x1752115c8c5119a) (w 0x842d389e3042a 0x230c07f81af01aa 0x209213ec16d0ebe 0x233407f85f50042)) (q (w 0x8bc0a088c504f6 0x8542e8422f8162 0x230c06a882513c6 0xa16058827c842b) (w 0x8aa144c34f027e 0xe9c07c422b82aa 0xc7452e8166851b 0x22a422181dd0986)))) (q (q (q (w 0x201c12481390486 0x19720eec0b10516 0x1c6a144cb0d0512 0x168a144c289132a) (w 0x18141244295855e 0x59c1004299804e 0x244c52b86050b7a 0x1d4414c80ad0146)) (q (w 0x7cc0a585db0442 0x55405189bb05da 0x32c015414b8516 0x1cea0b3c7390e5a) (w 0x12a20b1c16303ba 0x9fc07380ef0142 0x11a406983a11092 0x10ec466849d0942))) (q (q (w 0x34e09f813b0022 0x191c100c28f0569 0xa3e1dd875484ff 0xa2414dc14f06a1) (w 0x1b5c1a6864e8513 0xb4001429f8e76 0xb603881b08007 0x14fc36b80db0109)) (q (w 0x231433040718162 0x2160a0875f04f6 0x1cd2150c3150eb9 0xa2400082a109ba) (w 0xe4a150c65d069e 0x123c20c81fb02ba 0x164c00480530342 0x686144865d0542))))) (q (q (q (q (w 0x212150c22d1561 0x233407f82a38042 0xaa60588141054b 0x20dc07c42ab8002) (w 0xa840cd81ba855f 0x66e128822d00ea 0xaac0ca82af03fe 0x94416f8011069e)) (q (w 0x53433c806c8377 0xc4426382af09f2 0x16940b887dd07ee 0x2cc39d406d82d2) (w 0x68c29f806d0c8e 0x94416f82e70376 0xd4432e82890342 0x684144885300db))) (q (q (w 0x14e0048052829b 0x1b6144814d00da 0x8b40a6c0750125 0x15342a886d08343) (w 0x39c0f182a08347 0xf84036829a8377 0x19741a782890002 0x17d4412829480db)) (q (w 0x229a0a9c15304f6 0x8ac36641ff887e 0x35c00f42898daa 0x59e1158166852b) (w 0x796115853f03c9 0x14fc0f281910e75 0x4c437141e59386 0x1ce20f2c1e50dba)))) (q (q (q (w 0x6443aa429b89da 0x774388419189da 0x6464e1853f0322 0x85607f821501f1) (w 0xa8605a85df027e 0x1b40f28191008d 0x4960f28009024a 0x64602b807503e1)) (q (w 0xb04174828d0ba1 0x6440dc818d0d06 0x1dbc3ca81db02e2 0x5fc058816d0512) (w 0x1b8a0c8c34104a6 0x4940c886eb045e 0x59c0b1419180da 0x58e0c88125069e))) (q (q (w 0x2ba4506802b06ad 0x1bb20b1c19102c6 0x1b8c0ad8b1104de 0xcda0adc19102c6) (w 0xfa41a7853f03ba 0x5b4150416380da 0xd3c05881630e4e 0x24036812507d2)) (q (w 0x56c1f4807f02b6 0x972092c06d024a 0xb7c128819f0bba 0x56e092806d0212) (w 0x56c0b1c0f70d99 0xc540adc12500da 0x139414a81c082cf 0x8c40b387390e0e)))))) (q (q (q (q (q (w 0x56e03684c902b6 0x1bec29f82530dad 0x4940ad834101ee 0x27ec3c7416780da) (w 0x59e18a81668323 0x2c433c80710fd9 0x1c6036812501ee 0xfdc27d802501a1)) (q (w 0x8c421d80b10cf2 0x13240b3807101a3 0x56c092834f0002 0x15440c8416780da) (w 0x59c07b86cd0462 0x56e092806d02b6 0x1c9407b83150d95 0x56c092806d0056))) (q (q (w 0x1b4038816282cf 0x1cb2038c167024a 0x1c92068c93501a2 0x1c406881951616) (w 0x1b4264815b02ce 0x5740fd8afc80e3 0x2a9c36b80b30c7a 0x1c402980f70b26)) (q (w 0x123c13c806d024a 0x49403880530b26 0x228c074816880e3 0x1bb439d87110f76) (w 0x1df41dd82ad04be 0x424210813b033e 0x1c4147806d0022 0x49603883ba81a3)))) (q (q (q (w 0x49436b819f04b1 0x2a62068c06d01a2 0x9fc37140d381a6 0x1bac100864c82b7) (w 0x1eec074815b01a6 0x1df4076825f0c32 0x42409d819f029e 0x166c038806d0022)) (q (w 0x1bea068c0d10ad2 0x32430c40d3829e 0x67c3be80ed04be 0x1b406880d30276) (w 0x12c36b40c980e2 0x1bc039861881a3 0x179415380ae81d3 0x12942eb81890f5a))) (q (q (w 0x2a2c0be88ff077a 0x10ec47981550472 0x4260a78b10815f 0x32606480710352) (w 0x32403883bb066d 0x59e0a789c282b7 0x6e4077806f01e1 0x97c3dd80e7036a)) (q (w 0x1be09d819f04c6 0xd3c05780030e59 0x59c03780d30212 0x1c4036801102b6) (w 0x6a436640038192 0x3260a78ae8815f 0x1c22001c0710006 0x138c38740d38262))))) (q (q (q (q (w 0x1c40a780d309ce 0x3c6038814e81a7 0x54c07781bb0c61 0x22d446183910142) (w 0x64c327814101ae 0x10cc21e84390776 0x6ec0d04109820e 0x41c14f86310746)) (q (w 0x291408489570776 0x4036807101ee 0x42600180d3069e 0x3f401a80051055) (w 0x230c46c84a101f2 0x138c0a088c501ae 0x10ec0a786fb0aa2 0x34c1a780010212))) (q (q (w 0x1b4038800301ee 0x270a001c0710192 0x1b400180f107d2 0x1c9c2728704800b) (w 0x1b4008814f00de 0xb4001800900e2 0x243968125066e 0x1403f8003092e)) (q (w 0xbe438840058006 0x1b3a016c6d70c62 0x22d4363863d12da 0xc2c0508135005a) (w 0x78c11380eb0172 0xfa41dd8589029e 0x86c029800f091e 0x1408380f70b26)))) (q (q (q (w 0x1b400880710006 0xc29f87208007 0x140018700800b 0x11e421f819c800b) (w 0x128417882bd084a 0x51c1e389b312aa 0x3c3c78702801f 0xc38f806d033e)) (q (w 0xa2c007871e805b 0xc38b80050dbe 0x8440a68626801f 0x1c0c0bf89bb0fb6) (w 0x1b241b98171001e 0x1c5c002828b005a 0x1600186df0e3e 0xc00280f50e29))) (q (q (w 0x13ec011400f80da 0x175c2b18a13004e 0x48c05182170b82 0xcdc14581551376) (w 0x1b7c0028715001e 0x16001871f0e2e 0xb32007c0f700d9 0x24641c880fd014a)) (q (w 0x5041c088b301ae 0x154403684c90047 0x1400786c90462 0x8a002c0030e2e) (w 0xd62007c2310aa2 0x74417640238006 0x1c0c016c28b027e 0x1407b83e9008e))))))))) (q (q (q (q (q (q (q (q (w 0x8c390806d0e3e 0x14f44d540358006 0xec00b840302e2 0xbc402b89e30422) (w 0xb44ec8391014a 0x1f6c06c89e7027e 0x67c38f854f0516 0x1c54011872100da)) (q (w 0x1b7a00bc003006a 0x1b40cf80170072 0x5ac13440178006 0x5c3648551000a) (w 0x148413640238006 0x189c15c822d0b16 0x1b400882f91166 0x142c985510006))) (q (q (w 0xfa4381816b0dbe 0x1544002806d091e 0x5c36482b10c86 0x1600180230e42) (w 0x2940f381f90c05 0x1de458580df015a 0x1b2400287150047 0xc03684c9002e)) (q (w 0x140a78700800b 0x2be417640038006 0x295c55f400585de 0x5b44738a530ba2) (w 0xc0a3822b0356 0xd65298348802f 0x5c39c821d032a 0x4fc3f840178006)))) (q (q (q (w 0x240c0424039843a 0x13bc001406d8282 0x3427585e280df 0x5e00b800300de) (w 0xc0a088cd00d9 0x5c05f875480db 0x29b4001401780da 0x2c401a4017802e)) (q (w 0x299452d4035843a 0x1384001406d8dd6 0x874048801680e3 0x1fe00180710e96) (w 0x1d2c03f80390e99 0x1b9a01cc0710006 0x1c400b803910a6 0x263c4bf82748073))) (q (q (w 0x57406b82e480ff 0x542c9815f0123 0x1b440a2807f0dce 0x1c405880390346) (w 0x1b8201cc0170006 0x243968053006a 0x5e0018039002e 0x169c0d78a570009)) (q (w 0x33c06a80610b46 0x340a080f901fe 0xc0d581411222 0x1c3a002c06f0e72) (w 0x8cc04d853f04d6 0x5dc0c740358b6a 0x4e412188a91222 0xa2c1248a53027e))))) (q (q (q (q (w 0x24201cc1ab00da 0x15444c786eb14ca 0x193401c86d5028a 0xd43aa81ab0166) (w 0x1424b848f00de 0x32002c0170006 0x1ce427988830196 0x1bc39680090056)) (q (w 0xc0208003000a 0x5e02d85a2800b 0x1400184ef0e3d 0xadc07185f48007) (w 0x3e402d80a50b46 0x6dc13d86f101fa 0x1bc413d81b70cc2 0x252002c14103fe))) (q (q (w 0x286201ac0dd0426 0x29e4018403980ce 0x35406780630b4e 0xc60d780f901fe) (w 0x1b8a020c1cb0005 0x15140014063815e 0xc02089311386 0x1ec43db80c280cf)) (q (w 0x83c20b80490386 0xe407e40498022 0x28c05680a5103e 0x1fc417681f30062) (w 0x1922018c13f0516 0x1b52036c09f09d2 0x11a4366814112aa 0x1b8a037c067091e)))) (q (q (q (w 0x10426489a3001e 0x1060378067091e 0x1cec0a089550ea9 0x123c23480030a82) (w 0x1504001407180ce 0x1ec0ac88ac80ff 0x18bc1dc80d7045a 0x50449b8955093e)) (q (w 0x10424a84930026 0x2bdc033846900de 0x1bc1188985069e 0x19c247829b00e2) (w 0x255405d86ea8083 0x4c1bd84690282 0x19c03884950926 0x454026877c80df))) (q (q (w 0x8b403d81590116 0x24dc24f862f0772 0x2554326808106e2 0x1254249801308d2) (w 0x8ec128800300ce 0x1c404f806f0282 0x101c130404d8082 0x1f4130406f87f2)) (q (w 0x2041b8806e8117 0x1bc0e7864680df 0x8ec16f808b0656 0x1ce401686e304a2) (w 0x4c2478003009a 0x1c403384950926 0x35400c402d8082 0x50407f80fd014a)))))) (q (q (q (q (q (w 0xc01681968033 0xf0c110402d89e6 0xb1c41385d70bb2 0x28c1df82f105da) (w 0x1060db828b1226 0x127c02085410e21 0x124c009837b08d2 0xb40338003092a)) (q (w 0x3fa020c02d0dba 0xee41fc80a10fae 0x11a424e849f0862 0x4c026c31f082e) (w 0xc03384950926 0xcb411180c480df 0xd7402780730716 0x105c1a0891706c6))) (q (q (w 0x102027c011063e 0x9cc376404180de 0x334208804900da 0x15141fc80a101f2) (w 0x105c234849d0862 0x10444e831f0a82 0x19c24a84930026 0x11404140418006)) (q (w 0x640ac807b00ae 0x1c4404f81b70c82 0x55c13d822d0a82 0x125424980130002) (w 0x127c1dc802d0082 0xb603384690006 0xc016804f0395 0x19c24a84930026)))) (q (q (q (w 0x124c009804d113a 0x65c0018067092a 0x123c0e680030282 0x1c8a016c00300ce) (w 0x1063d3802d0262 0x10602081310e3d 0x1c0c38780b10549 0x60c04940418082)) (q (w 0x1060a08040808b 0xb5428889ef049d 0x14d2024c47b0ef6 0x2b54120404d936a) (w 0x24fc009404f847e 0x17d2033c0110186 0x5e13d8019002e 0x1bb202ec05d0e69))) (q (q (w 0x1b636f86e30876 0xd1c30c8203030d 0x94c42c877d09a2 0x4413b406f833e) (w 0x1ee28b858680e3 0x15ac29e80a7031d 0x1fdc05883f307ee 0x4453740818162)) (q (w 0x14600880508107 0x77a045c0110335 0x440c040918022 0x71429180508023) (w 0x1460cf8aef09a2 0x67c57782dd10d5 0x9440748010812b 0x26e2c981f48023))))) (q (q (q (q (w 0x4a04fc51f067d 0x39424e40a787a6 0x2e61a18724815f 0x137c00789890e79) (w 0x144128806e8177 0x270c57e86eb00a3 0x1be1a784ed0cba 0xd3c4ee803d0176)) (q (w 0x8da05dc4f30536 0x1cb42a7830d011a 0x5043aa80bb005a 0xb4276872d022e) (w 0x4cc3a640bb8176 0x30e2a0864e817f 0x1cba05dc4df0175 0x2ec14d40c58a82))) (q (q (w 0x11e02386e68177 0x1c82064c1c90dc1 0x32439740cb84d2 0x33e058817a8193) (w 0x34e00a80290db1 0x1b5206eca61047d 0xcea071c0150052 0x1b1413282870502)) (q (w 0xe2072c2310fb2 0x27fc0d780ff1186 0x2bbc38f81ef027e 0x39436a819f0a82) (w 0x1d5407186eb07fa 0xb43ab874b0176 0xb4037403989da 0xb43ab898905ce)))) (q (q (q (w 0x1bc50a86ea80df 0x13b401687570072 0x1be09380fa8073 0x38201cc4f30071) (w 0x3dc1288757090a 0x1d2c58580bb8daa 0xffc095803e81c7 0x79c0fc805f103a)) (q (w 0x29405680df0ef2 0xfe3a580bb01c6 0x1d5401f80310dd5 0x13b401c872d076e) (w 0x1bc07f403189e6 0xc626f80308073 0x145403d88bd0f59 0x9c2eb81050f06))) (q (q (w 0x1b2c01686d8807f 0x1d3c016872880bf 0x1d64016872e80df 0x50c0fe860a80f7) (w 0x8a43c18761086a 0x152c23d87410cee 0x7a43b040bb8abe 0x1bbc01686e081c7)) (q (w 0x1c94016873c81cb 0x3ae143816481d3 0x1b5a067c02d019d 0x46406e40f18412) (w 0x76c3ca40dd8526 0xa43a240fb8d8a 0x17432541058e66 0x35407c405d8e9a))))))) (q (q (q (q (q (q (w 0x326064872481ab 0x42065c0cb0e2d 0xb439340118efa 0x437341098e8e) (w 0x46609f827c822b 0x48e396802d0ead 0x49638780070e3d 0xfdc21c84990469)) (q (w 0x9420588cb07ea 0x1c6a012c0b10382 0x91a093c5450552 0x49c1a84015802a) (w 0x45437380150e6a 0x172093c74d0062 0x49e0938079007a 0x1bf402880490d8d))) (q (q (w 0x1b22024c02d0dba 0x944008412b84a6 0x14fc58886fb033e 0x1c82008c0491312) (w 0x1b5c1d980251262 0xd044878253040e 0xb427180110e22 0xf40938031001a)) (q (w 0x9629f86fc8023 0x2c40b680b50429 0x943874049827e 0x214401740258e22) (w 0x1c20b86cd005f 0x1bea05ac341005a 0x96a082cb11020a 0x94c3c686cd0b2a)))) (q (q (q (w 0x32c058890f040e 0xd040168989016a 0x3343c84131804a 0x6940e3805713ee) (w 0x1064003823d0196 0x32e01281310e76 0xc8c0c6846911b9 0xbba098c2c50b56)) (q (w 0x2b4410f85b90592 0xdc010806b0222 0x210c07c80ff0b62 0x4ce09f816d0162) (w 0x4c427180b50256 0xff408c41458682 0x34405a80310e3e 0xd040658131028a))) (q (q (w 0xc40938011004a 0x150418a87228023 0x96008802d00f6 0x9405ac25300bd) (w 0xc401687130682 0x18ca012c01100de 0x71c02b807508fa 0x33c11e80e5034a)) (q (w 0x1c4c012873d01a6 0xb4008806f00f6 0x94404a40118062 0x47c37080258d96) (w 0xf42ba80110e52 0x12f4099872c812b 0x32c02487268197 0x32401885410e2a))))) (q (q (q (q (w 0x126008872f012a 0x12403fc07f0e61 0x382008c0110e5e 0x1f3c078825110ce) (w 0xfec05f85750dda 0x8c00840498cce 0x8c07b80f08047 0x2fc02487590dda)) (q (w 0x8e008811707f6 0x11a431880f30309 0x3f41ff815102aa 0xb0440e82ff0086) (w 0x1de405680a503ce 0x1e40618b0b01be 0x2ba021c3fb066e 0x1d5423f847504f6))) (q (q (w 0x5542a780790056 0x1f2c4178618812b 0x43c04f80130916 0x11640f689e70142) (w 0x3c40cf8095030a 0x8c03c80c30086 0x82c19b80490eb2 0x441fd8117017e)) (q (w 0x2c414b40118062 0x50446680848027 0x186400d85410e36 0x94439a81b30812) (w 0x1b9c08a80150106 0x17200ac6d10e9a 0x54143809d1376 0x1d3400980fb0c36)))) (q (q (q (w 0x2624389401383a6 0x190200ac031005a 0x19dc4ba88170216 0x95402080cd00fa) (w 0xa404180010e0e 0xb438986c70dba 0xb438981d301d6 0xc40088013002a)) (q (w 0x2c44c4817a802b 0x6e008802d01f6 0x4ac102853f0209 0x8e148824302f2) (w 0x32014c0830251 0x276c07f86c90546 0x15f2020c47b0282 0x134c0268511009e))) (q (q (w 0x3e40668041033e 0x8c0df814108f6 0xca020c0130682 0x1c342ca815d034a) (w 0x1b34361863d047a 0xd04011804104a6 0x2c409540238026 0x3ac00983410046)) (q (w 0xc400880150a82 0x1cc1bc40238036 0xce48b84170122 0xd0400d80230169) (w 0x4400983fb002a 0x262403d40158062 0x54068801b87f6 0x4e00880310026)))))) (q (q (q (q (q (w 0x3ec05880c50e29 0x4c05f80f50022 0x67c01486e0802b 0x3d40e980eb0d96) (w 0x4407a801500fe 0x79a00ac013017e 0x1de405680a50c06 0x1cbc0df8b0b01be)) (q (w 0x8c02580f08047 0x4400980bf002a 0x230c06a80aa8023 0xf640534013827e) (w 0x8e5268010802b 0x19dc31883b9137d 0x33447e873b0ff2 0xd0448b8007082e))) (q (q (w 0x6c36b83fb00f6 0x4401881488037 0x4c014c0230dda 0x1ec00d87210162) (w 0xfec01187110e9a 0x1cba009c0110062 0x199c014401b95b6 0x10600980230e5e)) (q (w 0x11fc23a89db002d 0x6c05680a50282 0x8c397854f0022 0x5e01187550026) (w 0x18c4087827101e5 0x3644f3810d0142 0x1e40618017030a 0xcdc02087590052)))) (q (q (q (w 0x2fc10580230e5e 0x4601880110026 0x42009c4dd0019 0x5e018800d09ba) (w 0xa14391401b807a 0xc4016801b0a82 0x69a00bc01702aa 0x5c00d85410006)) (q (w 0x204a00bc01109c2 0x6e05881111552 0x179c05480970359 0x6c2dc85bf0b3a) (w 0x4940f5401b8162 0x137401880170992 0xdc00d40178022 0x2c407c80ff0042))) (q (q (w 0x4c00b813f0037 0x5e00884db0062 0x137400b83b70e59 0x5e00884e10022) (w 0x1c4c39e80070e45 0x13240904021805a 0x1eb2008c0170022 0x22441e81ff036e)) (q (w 0x2ec0a088e504f6 0x5e008855f0a96 0x8e382802d0e25 0x1cc2014c19f0f1d) (w 0xde02f802901ee 0x8c03780e5001e 0x3f2007c0170062 0x15c4de840b037a))))) (q (q (q (q (w 0x5c410881d50126 0x92c1b9817f1376 0x554008828b05ce 0xb401987228083) (w 0x1cb42718108805b 0xb405c80338a8a 0x3c506804100be 0x125c018806f0046)) (q (w 0x26b2007c0170022 0x561168075002a 0x1a200bc0030e45 0x3e00780110062) (w 0xb600780310025 0xb426e84db0295 0x7a007c00f0022 0x58c39e402d8eea))) (q (q (w 0x1b72020c7350dc6 0x1c432040438002 0x12636e87130d8e 0x1c1c39280290d99) (w 0x14437e40298e6a 0x15d438586dd0d8e 0x9601287288097 0x1c38d83410255)) (q (w 0x13401286e0809b 0x54033404d8aea 0x18f4310823d00ea 0x20a00ac4190da2) (w 0x8b403a808b008a 0x944325873f0c5a 0xcd442882ac808b 0x54022823d0682)))) (q (q (q (w 0x1b8200ac0250832 0x4d409e8015008e 0x13405984e30036 0x444c480290096) (w 0x340188575001e 0x1c36f40158062 0x5200dc0010dc2 0x40a00ac0310026)) (q (w 0x26c0ae86450f46 0x8c01080170e62 0x71a012c0e90062 0x4f40d2863300ea) (w 0xc02980f9047a 0x35c01283ed0162 0x8c00780e90022 0xc401180370062))) (q (q (w 0x4c037402581ca 0x4e0188015004a 0x560d885450d9d 0x9612880e10089) (w 0x5401281e10dcd 0x3f4271808f027a 0x169c19c803b0a3a 0x175c2ea81010c26)) (q (w 0xc4c0168511070a 0x14f41f582cf05ae 0x21c424287cf13aa 0x3641fd855f0c46) (w 0x26a00ac54f1492 0x9636c863d02ba 0x192a014c0f706ed 0x94014874f00e2)))))))) (q (q (q (q (q (q (w 0x15145884025802e 0x1240048017004a 0x5452484dd0082 0x9606c85fa802b) (w 0x9426e83311615 0x1de448c801f05a2 0x153c06c80150462 0x440188013001a)) (q (w 0x13fc4a64013801e 0xec1ff82570906 0x85c41385ad00d6 0x743f880a305da) (w 0x244c4f380d908fe 0x153c3ed89d9027e 0x244c0cc40158516 0x294056828b027e))) (q (q (w 0xc40088013002a 0x4200ac01313ce 0x5a00ec013142a 0xc400e8021025a) (w 0x7e0588015001e 0x4400f8a150245 0xca00fc0150026 0x207c1764021800e)) (q (w 0xa2c07c80dd0272 0x840018723027e 0x7c00e802301d2 0xc40078013002a) (w 0x13a44ef400f8022 0x3c44e800f000e 0x5dc2778298800f 0x110c06e8243049a)))) (q (q (q (w 0xa2c2a580b10ff6 0x561a0802e8027 0x6e50a84ef0035 0x18402d84430151) (w 0x22401c85d5007e 0x374013800d003b 0xc450a801b0162 0x6e008855f001e)) (q (w 0x374013801d0085 0x6c38180b10026 0x157c0078031000e 0x5439a40078022) (w 0x1b3420b800d09ba 0x262450a85750e4a 0xf3c03280188027 0x1d0421f843508f6))) (q (q (w 0x1600286770286 0x243c39a40138026 0x1e0a00ac5110a36 0x110c00a879f044a) (w 0x121c2994015886e 0x13f40ba83e50fce 0x1dc1f983f70102 0x37401380150b52)) (q (w 0x1c9438b80b109d2 0x3c01880050026 0x1c1a009c011000e 0xc40038013000a) (w 0x1472002c00f0022 0x169c309833909de 0x5cc2ea85d70202 0xfac16782d70626))))) (q (q (q (q (w 0x21c4242802d0eea 0x157c2a580d90c46 0x16002800f0022 0x1e00784ef0246) (w 0x279c22c80a10649 0x29243a1800d0c9a 0x1c3c2748009002e 0x14003800f0062)) (q (w 0xd2002c00f09de 0xb9c39c816102aa 0x1c00780110ad2 0x13bc018800d000a) (w 0x1e0a78005801e 0x182a007c005032d 0x23410c843509be 0x11cc0638229093a))) (q (q (w 0x4623989550abe 0x47422083a30181 0x140774013800a 0x5e00283ba802b) (w 0xa7200cc0050315 0x143b8401b800a 0x7e002811a803b 0x2da010c00500b1)) (q (w 0x141d14023800a 0x9e00280bc804b 0x4ba014c005020d 0x1409d402d800a) (w 0xc600280e6805f 0x1862002c00501d9 0x199c38a4027804e 0xf408f86c28067)))) (q (q (q (w 0x3c38b403580c6 0x3c36f4037807a 0x23dc00d4037806e 0x75c2a589070ec2) (w 0xc5c47a87ac8037 0x5c39d855f0506 0x75c00d84870902 0x44c16589ff02ca)) (q (w 0x6e00387330a96 0x334131819f0f39 0xbc00d8aab01f2 0xf45418007027e) (w 0x1d0200dc037006a 0x1b8c1f6801700da 0x186200dc0370036 0xa4018802d0812))) (q (q (w 0x4c3a0402d800a 0x47c3648005005a 0x6c00c800f0052 0x4c0038ae88027) (w 0x1d02009c0071106 0x5a43a0401981b6 0x5401180268063 0x9400c8005005a)) (q (w 0x5c1f680310052 0x1600d8013023e 0x6c00281370e65 0x1c4414005800e) (w 0x2643a04005800a 0x1c940078715066e 0x1600b80050036 0x150434240138f9e)))))) (q (q (q (q (w 0x5401986de802b 0x56002802b07f6 0x4402a8435079d 0x8a423b866f093e) (w 0x14239855502aa 0x4600a86eb0abe 0x5623982670039 0x141fd8541003d)) (q (w 0x1c6200ac005002a 0x427380070b66 0x60088005002a 0x14271800712f1) (w 0x256c38c40118002 0x9140054015800e 0x2e23983fb002a 0x138c00380210d9d))) (q (q (w 0x4008800f0016 0x2b1c3cf4001800a 0x98c15c80cd0f9a 0x1e74017819f04be) (w 0x3c38b802b1506 0x400986cd000a 0x1c3a14001800e 0x2e23486e8800b)) (q (w 0x7dc48981d901c5 0x4fc16587870f3e 0x1bfa008c55f0a96 0x3426d8011002e) (w 0x270c0038005069e 0x5bc3674005800e 0x12006c007000a 0x36006801189c6)))) (q (q (q (w 0x67c1a0820d04bd 0x42ba8351010e 0x360068007005e 0x3400386fd0009) (w 0x1c9a006c0051436 0x36003800d0022 0x23e2009c4dd0009 0x1b3c00084190016)) (q (w 0x1439f86fd000e 0x2e00880070026 0x2c00680210dc9 0x2c8c00284e3000e) (w 0x1c62002c007000a 0x140008009001e 0xa000c011000e 0x437c4003801e))) (w 0x3000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h33 h44 h52 h53 h60 h64 h76 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1158 85),(R (R Z2193 u44 44) u171 171),Z3746⟩,⟨(R (R Z350 u69 69) u79 79),Z1501,(R u15 Z2398 15),Z4008⟩,⟨Z618,Z1653,Z2770,Z4102⟩,⟨Z921,(R u37 Z1908 37),Z3246,Z921⟩⟩,⟨⟨(R u1 Z39 1),Z1205,(R (R Z2275 u76 76) u124 124),Z3902⟩,⟨Z459,Z1529,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4027⟩,⟨Z720,Z1750,Z2850,Z4122⟩,⟨Z972,(R u37 Z1960 37),Z3319,Z972⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2345,Z3949⟩,⟨Z504,Z1558,(R u52 Z2557 52),Z4049⟩,⟨(R u15 (R u12 Z784 12) 15),Z1799,(R u122 (R u121 Z2978 121) 122),Z4143⟩,⟨(R u21 Z1046 21),Z2022,Z3496,(R u21 Z1046 21)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1390 u89 89) u123 123),Z2373,Z3988⟩,⟨(R u15 Z525 15),Z1588,(R u60 (R u52 Z2656 52) 60),Z4069⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1867 u116 116),(R u57 Z3111 57),(R (R Z824 u76 76) u79 79)⟩,⟨(R u85 Z1103 85),(R Z2060 u120 120),Z3613,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1168 85),Z2205,Z3817⟩,⟨Z401,Z1512,Z2409,Z4014⟩,⟨Z663,Z1657,Z2799,Z4106⟩,⟨Z926,(R u101 Z1932 101),(R (R Z3260 u123 123) u125 125),Z926⟩⟩,⟨⟨(R u65 Z62 65),Z1220,(R u101 Z2304 101),Z3908⟩,⟨(R u12 Z471 12),Z1537,Z2468,Z4033⟩,⟨(R u15 Z731 15),Z1754,(R Z2855 u120 120),Z4126⟩,⟨Z989,(R u37 Z1972 37),Z3327,Z989⟩⟩,⟨⟨(R u65 Z117 65),(R Z1335 u89 89),Z2353,Z3953⟩,⟨(R Z509 u76 76),Z1562,Z2594,Z4054⟩,⟨(R u12 Z788 12),Z1811,(R u122 (R u121 Z2982 121) 122),Z4149⟩,⟨(R u85 Z1062 85),Z2029,Z3505,(R u85 Z1062 85)⟩⟩,⟨⟨(R u12 Z161 12),Z1422,Z2382,Z3994⟩,⟨Z532,Z1609,(R u60 (R u52 Z2662 52) 60),Z4074⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1875 37),Z3158,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1111 85),(R u57 Z2076 57),Z3641,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1182,(R (R Z2220 u105 105) u123 123),Z3824⟩,⟨Z406,Z1517,Z2416,Z4018⟩,⟨(R (R Z670 u69 69) u79 79),Z1712,Z2806,Z4112⟩,⟨Z944,(R u101 Z1936 101),Z3294,Z944⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1239 57),Z2329,Z3916⟩,⟨(R u12 Z475 12),Z1541,Z2482,Z4038⟩,⟨(R (R u15 Z746 15) u143 143),Z1770,(R u57 Z2919 57),Z4132⟩,⟨Z1032,(R u101 Z1996 101),Z3357,Z1032⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1364 u28 28) u155 155),Z2359,Z3960⟩,⟨(R u12 Z515 12),(R u15 Z1570 15),(R (R (R Z2642 u113 113) u116 116) u123 123),Z4058⟩,⟨(R u12 Z794 12),Z1822,(R u60 (R u57 Z3003 57) 60),(R Z4155 u120 120)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2042,Z3521,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z180,(R (R Z1444 u76 76) u124 124),Z2387,Z3998⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u52 Z2666 52),Z4080⟩,⟨Z883,(R u101 Z1891 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z883⟩,⟨(R u21 Z1130 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3661,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1193,Z2254,Z3868⟩,⟨(R u65 Z434 65),Z1521,Z2439,Z4023⟩,⟨Z701,Z1730,Z2823,Z4116⟩,⟨Z959,(R u101 Z1941 101),(R (R Z3312 u120 120) u124 124),Z959⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1251 57),Z2340,Z3943⟩,⟨Z492,Z1553,Z2486,Z4042⟩,⟨(R u15 Z780 15),Z1785,(R u57 Z2925 57),(R Z4137 u120 120)⟩,⟨(R Z1039 u116 116),Z2011,Z3488,(R Z1039 u116 116)⟩⟩,⟨⟨(R u12 Z146 12),Z1373,Z2368,Z3984⟩,⟨(R u15 (R u12 Z519 12) 15),Z1580,(R u52 Z2648 52),Z4064⟩,⟨Z817,Z1851,(R u57 Z3013 57),Z4167⟩,⟨(R u21 Z1080 21),Z2050,Z3545,(R u21 Z1080 21)⟩⟩,⟨⟨Z287,(R u85 Z1481 85),(R u15 Z2391 15),Z4002⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1640,Z2753,Z4088⟩,⟨Z901,(R u101 (R Z1904 u69 69) 101),(R (R Z3233 u64 64) u191 191),Z901⟩,⟨(R u21 Z1140 21),(R Z2165 u105 105),Z3668,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1159 85),(R (R Z2194 u44 44) u171 171),Z3756⟩,⟨(R (R Z352 u69 69) u79 79),Z1504,(R u15 Z2400 15),(R Z4009 u120 120)⟩,⟨(R Z643 u5 5),Z1654,(R Z2776 u53 53),Z4103⟩,⟨Z922,(R u37 Z1910 37),Z3257,Z922⟩⟩,⟨⟨(R u1 Z43 1),Z1213,Z2276,Z3905⟩,⟨(R u12 Z460 12),Z1530,Z2463,Z4029⟩,⟨Z722,Z1751,Z2851,Z4123⟩,⟨Z980,(R u37 Z1961 37),Z3321,Z980⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2346,Z3950⟩,⟨Z505,(R u15 Z1559 15),Z2560,Z4050⟩,⟨(R u15 Z785 15),Z1800,(R u122 (R u121 Z2979 121) 122),(R Z4144 u120 120)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2025,Z3498,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u12 Z156 12),(R (R Z1391 u89 89) u123 123),Z2374,Z3990⟩,⟨Z528,Z1592,(R u60 (R u52 Z2658 52) 60),Z4070⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1868 u116 116),(R u57 Z3112 57),(R (R Z825 u76 76) u79 79)⟩,⟨(R u85 Z1104 85),(R u57 Z2067 57),Z3632,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1169 85),(R (R Z2217 u105 105) u123 123),Z3820⟩,⟨Z403,Z1513,Z2411,Z4015⟩,⟨(R (R Z665 u69 69) u79 79),Z1658,(R Z2801 u120 120),Z4107⟩,⟨Z934,(R u101 Z1933 101),(R Z3261 u125 125),Z934⟩⟩,⟨⟨(R u65 Z63 65),Z1222,(R u101 Z2311 101),Z3909⟩,⟨(R u12 Z472 12),Z1538,Z2472,Z4034⟩,⟨(R u15 Z734 15),Z1756,(R Z2856 u120 120),Z4128⟩,⟨Z992,(R u101 Z1985 101),Z3328,Z992⟩⟩,⟨⟨(R u65 Z118 65),Z1341,Z2354,Z3954⟩,⟨(R Z511 u76 76),(R u15 Z1563 15),(R u52 Z2600 52),Z4055⟩,⟨(R u12 Z789 12),Z1813,(R u60 (R u57 Z3000 57) 60),(R Z4150 u120 120)⟩,⟨(R u85 Z1065 85),Z2031,Z3506,(R u85 Z1065 85)⟩⟩,⟨⟨Z164,Z1425,Z2383,Z3995⟩,⟨Z554,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u52 Z2663 52),(R Z4075 u120 120)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1112 85),(R u57 Z2080 57),Z3645,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1187,(R (R Z2222 u105 105) u123 123),Z3825⟩,⟨(R u1 Z414 1),Z1518,Z2420,Z4019⟩,⟨Z671,Z1723,Z2811,Z4113⟩,⟨Z945,(R u101 Z1937 101),Z3300,Z945⟩⟩,⟨⟨Z87,(R u57 Z1242 57),Z2330,Z3917⟩,⟨Z478,Z1542,Z2483,Z4039⟩,⟨(R (R u15 Z747 15) u143 143),Z1773,(R u57 Z2921 57),Z4133⟩,⟨Z1036,(R u101 Z1998 101),Z3359,Z1036⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1365 u28 28) u155 155),Z2362,Z3981⟩,⟨(R u12 Z516 12),Z1571,(R (R Z2643 u113 113) u116 116),Z4060⟩,⟨(R u12 Z795 12),(R u52 Z1828 52),(R u57 Z3010 57),Z4161⟩,⟨Z1076,Z2044,Z3522,Z1076⟩⟩,⟨⟨Z183,(R u21 Z1449 21),Z2388,Z3999⟩,⟨(R u12 Z566 12),Z1634,(R u60 (R u52 Z2667 52) 60),Z4082⟩,⟨Z894,(R u101 Z1894 101),(R Z3208 u125 125),Z894⟩,⟨(R u21 Z1131 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3663,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨Z35,Z1197,Z2260,Z3899⟩,⟨(R u65 Z437 65),Z1524,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4024⟩,⟨Z712,Z1732,Z2824,Z4117⟩,⟨Z967,Z1957,(R (R Z3316 u120 120) u124 124),Z967⟩⟩,⟨⟨(R u1 Z92 1),Z1288,Z2341,Z3944⟩,⟨Z495,Z1554,Z2487,Z4043⟩,⟨(R u15 Z781 15),(R Z1788 u33 33),(R u57 Z2927 57),Z4139⟩,⟨(R Z1040 u116 116),Z2016,Z3489,(R Z1040 u116 116)⟩⟩,⟨⟨(R u12 Z149 12),Z1384,Z2369,Z3985⟩,⟨(R u12 Z520 12),Z1583,(R u60 (R u52 Z2649 52) 60),Z4066⟩,⟨Z818,Z1857,(R u57 Z3014 57),Z818⟩,⟨(R u21 Z1081 21),Z2052,Z3546,(R u21 Z1081 21)⟩⟩,⟨⟨Z288,(R u85 Z1487 85),(R u15 Z2392 15),Z4003⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1641,Z2764,Z4090⟩,⟨Z903,Z1905,(R (R Z3234 u64 64) u191 191),Z903⟩,⟨(R u21 Z1142 21),Z2170,Z3670,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1166 85),(R (R Z2195 u44 44) u171 171),Z3810⟩,⟨Z353,Z1507,(R u15 Z2401 15),(R Z4010 u120 120)⟩,⟨Z651,Z1655,Z2796,Z4104⟩,⟨Z923,(R u37 Z1911 37),(R (R Z3258 u123 123) u125 125),Z923⟩⟩,⟨⟨(R u1 Z44 1),Z1216,(R u37 Z2278 37),Z3906⟩,⟨(R u12 Z462 12),Z1532,Z2465,(R Z4030 u120 120)⟩,⟨Z723,Z1752,Z2852,Z4124⟩,⟨Z982,(R u37 Z1969 37),Z3322,Z982⟩⟩,⟨⟨(R u65 Z115 65),(R u122 Z1330 122),Z2348,Z3951⟩,⟨(R Z506 u76 76),Z1560,(R (R Z2566 u58 58) u178 178),Z4052⟩,⟨(R u15 Z786 15),Z1801,(R u122 (R u121 Z2980 121) 122),Z4146⟩,⟨(R u85 Z1060 85),Z2026,Z3500,(R u85 Z1060 85)⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1393 u89 89) u123 123),Z2375,Z3992⟩,⟨(R u15 Z530 15),Z1597,(R u52 Z2659 52),Z4071⟩,⟨Z830,(R Z1869 u116 116),(R u57 Z3117 57),Z830⟩,⟨(R u85 Z1106 85),(R u57 Z2070 57),Z3635,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1170 85),(R Z2218 u105 105),Z3821⟩,⟨Z404,Z1515,Z2413,Z4016⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 (R u65 Z1692 65) 101),(R Z2802 u120 120),Z4109⟩,⟨Z936,(R u101 Z1934 101),(R (R Z3263 u123 123) u125 125),Z936⟩⟩,⟨⟨(R u65 Z64 65),Z1225,(R u101 Z2317 101),Z3911⟩,⟨(R u12 Z473 12),Z1539,Z2474,Z4035⟩,⟨(R u15 Z743 15),Z1761,(R u52 Z2860 52),(R Z4129 u120 120)⟩,⟨(R u52 Z993 52),(R u101 Z1986 101),Z3351,(R u52 Z993 52)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1362 u28 28) u155 155),Z2356,(R Z3957 u120 120)⟩,⟨Z512,Z1566,(R u52 Z2604 52),Z4056⟩,⟨(R u12 Z790 12),Z1814,(R u60 (R u57 Z3001 57) 60),Z4152⟩,⟨(R u85 Z1066 85),Z2033,Z3517,(R u85 Z1066 85)⟩⟩,⟨⟨Z173,Z1431,Z2385,Z3996⟩,⟨Z558,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 (R u52 Z2664 52) 60),Z4077⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1128,Z2117,Z3649,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1190,Z2250,Z3854⟩,⟨(R u1 Z415 1),Z1519,Z2425,Z4021⟩,⟨Z698,Z1726,Z2814,Z4114⟩,⟨Z954,(R u101 Z1938 101),Z3306,Z954⟩⟩,⟨⟨Z88,(R u57 Z1245 57),Z2332,Z3941⟩,⟨Z479,Z1543,Z2484,Z4040⟩,⟨Z777,Z1774,(R u57 Z2922 57),Z4134⟩,⟨(R Z1037 u116 116),(R u101 Z1999 101),Z3385,(R Z1037 u116 116)⟩⟩,⟨⟨Z139,(R (R Z1366 u28 28) u155 155),Z2366,Z3982⟩,⟨(R u15 (R u12 Z517 12) 15),(R u15 Z1572 15),(R (R (R Z2644 u113 113) u116 116) u123 123),(R Z4061 u120 120)⟩,⟨(R u12 Z796 12),(R u52 Z1834 52),(R u57 Z3011 57),(R Z4163 u120 120)⟩,⟨(R u21 Z1077 21),Z2046,Z3524,(R u21 Z1077 21)⟩⟩,⟨⟨Z186,(R u21 Z1452 21),(R u15 Z2389 15),Z4000⟩,⟨(R u12 Z567 12),Z1635,(R u101 (R u85 Z2736 85) 101),Z4084⟩,⟨Z897,(R u101 Z1895 101),Z3211,Z897⟩,⟨(R u21 Z1132 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3665,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1200,(R (R Z2272 u76 76) u124 124),Z3900⟩,⟨(R u65 Z443 65),Z1525,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4025⟩,⟨Z713,(R Z1735 u33 33),(R Z2829 u53 53),Z4119⟩,⟨Z970,Z1958,Z3317,Z970⟩⟩,⟨⟨(R u1 Z101 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2342,Z3945⟩,⟨Z502,(R u15 Z1556 15),Z2541,(R Z4046 u120 120)⟩,⟨(R u15 (R u12 Z782 12) 15),Z1796,(R u57 Z2928 57),Z4140⟩,⟨(R Z1041 u116 116),Z2019,Z3491,(R Z1041 u116 116)⟩⟩,⟨⟨(R u12 Z150 12),(R Z1388 u89 89),Z2370,Z3986⟩,⟨(R u12 Z521 12),Z1584,(R u60 (R u52 Z2652 52) 60),Z4067⟩,⟨Z819,(R Z1865 u116 116),(R u57 Z3015 57),Z819⟩,⟨(R u21 Z1083 21),Z2055,Z3598,(R u21 Z1083 21)⟩⟩,⟨⟨Z291,(R (R Z1496 u89 89) u125 125),Z2394,Z4004⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1647,Z2767,(R Z4096 u120 120)⟩,⟨Z906,(R u37 Z1906 37),(R (R Z3235 u64 64) u191 191),Z906⟩,⟨(R u21 Z1144 21),(R (R Z2191 u44 44) u171 171),Z3690,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1167 85),Z2203,Z3816⟩,⟨Z400,Z1511,(R u15 Z2402 15),Z4013⟩,⟨Z654,Z1656,Z2798,Z4105⟩,⟨Z925,(R u37 Z1913 37),(R (R Z3259 u123 123) u125 125),Z925⟩⟩,⟨⟨(R u1 Z45 1),Z1219,(R u37 Z2287 37),Z3907⟩,⟨(R u12 Z463 12),Z1536,Z2466,Z4032⟩,⟨(R u15 Z730 15),Z1753,(R Z2853 u120 120),Z4125⟩,⟨Z983,(R u37 Z1970 37),Z3325,Z983⟩⟩,⟨⟨(R u65 Z116 65),(R u122 Z1334 122),Z2351,Z3952⟩,⟨(R Z508 u76 76),(R u15 Z1561 15),(R (R Z2590 u113 113) u116 116),Z4053⟩,⟨(R u15 Z787 15),Z1808,(R u122 (R u121 Z2981 121) 122),Z4147⟩,⟨(R u85 Z1061 85),Z2028,Z3501,(R u85 Z1061 85)⟩⟩,⟨⟨(R u12 Z159 12),Z1421,Z2380,Z3993⟩,⟨(R u15 Z531 15),Z1606,(R u60 (R u52 Z2661 52) 60),Z4072⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1870 u116 116),(R u57 Z3118 57),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1109 85),(R u57 Z2074 57),Z3639,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1171 85),(R (R Z2219 u105 105) u123 123),Z3823⟩,⟨Z405,Z1516,Z2414,Z4017⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 (R u65 Z1698 65) 101),(R Z2803 u120 120),(R Z4110 u120 120)⟩,⟨Z941,(R u101 Z1935 101),Z3293,Z941⟩⟩,⟨⟨(R u65 Z65 65),(R Z1231 u120 120),(R (R Z2325 u105 105) u125 125),(R Z3914 u120 120)⟩,⟨(R u12 Z474 12),Z1540,Z2478,Z4037⟩,⟨(R (R u15 Z745 15) u143 143),Z1765,(R u52 Z2871 52),Z4131⟩,⟨(R u52 Z1005 52),(R u101 Z1987 101),Z3352,(R u52 Z1005 52)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1363 u28 28) u155 155),Z2358,Z3959⟩,⟨(R u15 (R u12 Z513 12) 15),(R u15 Z1569 15),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4057⟩,⟨Z791,Z1818,(R u60 (R u57 Z3002 57) 60),Z4153⟩,⟨(R u85 Z1069 85),Z2034,Z3519,(R u85 Z1069 85)⟩⟩,⟨⟨Z177,(R (R Z1443 u76 76) u124 124),(R u15 Z2386 15),Z3997⟩,⟨(R (R Z559 u76 76) u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 (R u52 Z2665 52) 60),Z4078⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1129,Z2135,Z3651,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1191,Z2251,Z3866⟩,⟨(R u1 Z421 1),Z1520,Z2435,Z4022⟩,⟨Z700,Z1729,Z2815,Z4115⟩,⟨Z956,(R u101 Z1939 101),(R (R Z3311 u120 120) u124 124),Z956⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1248 57),Z2335,Z3942⟩,⟨Z491,Z1546,Z2485,Z4041⟩,⟨(R u15 (R u12 Z778 12) 15),Z1782,(R u57 Z2924 57),Z4136⟩,⟨(R Z1038 u116 116),(R u101 Z2000 101),Z3449,(R Z1038 u116 116)⟩⟩,⟨⟨Z141,Z1372,Z2367,Z3983⟩,⟨(R u15 (R u12 Z518 12) 15),(R u15 Z1573 15),(R (R Z2646 u113 113) u123 123),Z4063⟩,⟨Z797,Z1845,(R u57 Z3012 57),(R Z4164 u120 120)⟩,⟨(R u21 Z1078 21),Z2048,Z3525,(R u21 Z1078 21)⟩⟩,⟨⟨Z284,(R u85 Z1475 85),Z2390,Z4001⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1636,(R u101 (R u85 Z2742 85) 101),Z4086⟩,⟨Z898,(R u101 Z1898 101),(R (R Z3232 u64 64) u191 191),Z898⟩,⟨(R u21 Z1133 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3666,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1202,(R (R Z2273 u76 76) u124 124),Z3901⟩,⟨(R (R Z455 u89 89) u105 105),Z1527,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4026⟩,⟨Z719,Z1749,Z2849,(R Z4120 u120 120)⟩,⟨Z971,(R u37 Z1959 37),Z3318,Z971⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2343,Z3948⟩,⟨Z503,Z1557,(R u52 Z2553 52),Z4048⟩,⟨(R u15 (R u12 Z783 12) 15),Z1797,(R u122 (R u121 Z2977 121) 122),Z4141⟩,⟨(R u21 Z1044 21),Z2020,Z3495,(R u21 Z1044 21)⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1389 u89 89) u123 123),Z2371,Z3987⟩,⟨(R u12 Z522 12),Z1586,(R u60 (R u52 Z2655 52) 60),Z4068⟩,⟨Z823,Z1866,(R u57 Z3106 57),Z823⟩,⟨(R u21 Z1085 21),(R Z2058 u120 120),Z3602,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z323 u5 5),Z1500,(R u15 Z2395 15),Z4006⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1650,Z2768,Z4100⟩,⟨Z920,(R u37 Z1907 37),(R (R Z3236 u64 64) u191 191),Z920⟩,⟨(R u85 Z1157 85),(R (R Z2192 u44 44) u171 171),Z3742,(R u85 Z1157 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
