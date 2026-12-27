import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s1562890 : Store4 := (node (node (node (node (node (lf 57349) (lf 10920940888539839889416) (lf 5704818709) (lf 3440993)) (node (lf 110511187370117) (lf 417811) (lf 13134568226422340206660) (lf 10201333784)) (node (lf 117108257235077) (lf 565315) (lf 1859763) (lf 116559507521576)) (node (lf 52228882915351) (lf 1925325) (lf 3260715) (lf 1925232))) (node (node (lf 2483200005) (lf 1053944579064430754) (lf 12618104422856248573974) (lf 3342703)) (node (lf 927837190414786694) (lf 1396149972701069334) (lf 130857051930790) (lf 10469769244)) (node (lf 5838659603) (lf 97926681079912863791333380) (lf 1958079) (lf 12080513076)) (node (lf 8191210140627843072142) (lf 1695823) (lf 3522871) (lf 8191210140627843072142))) (node (node (lf 2617368583) (lf 4228243495) (lf 8389353501) (lf 3391869)) (node (lf 10134659219) (lf 9224227824150620029082) (lf 62129722662957) (lf 125354929586206)) (node (lf 13745439023113) (lf 47833655336967) (lf 3514795) (lf 1015875)) (node (lf 1351717) (lf 8781650092566125265038) (lf 3342663) (lf 1351717))) (node (node (lf 22541666164743) (lf 3288719377) (lf 12913153249393756520478) (lf 117657408552976)) (node (lf 29138736029701) (lf 103916332548268) (lf 13577312605488510795824) (lf 14362632278)) (node (lf 120407060603027) (lf 12101532530700077023300) (lf 3293467) (lf 14362083414)) (node (lf 1368103) (lf 114912791199888) (lf 3391829) (lf 1368103)))) (node (node (node (lf 1204357) (lf 11879653543) (lf 14295908500) (lf 3539297)) (node (lf 110512261243017) (lf 837768498751226002) (lf 13134568226422339960868) (lf 10201464856)) (node (lf 117110136348821) (lf 1614019) (lf 2056315) (lf 11275165736)) (node (lf 10551960982613777399830) (lf 1794243) (lf 3211569) (lf 10551960982613777399830))) (node (node (lf 13221568645) (lf 4094009381) (lf 118211594469526) (lf 3482023)) (node (lf 10035389090457605750792) (lf 1396180759831953430) (lf 62129453998121) (lf 10469900316)) (node (lf 84023517438318590189256710) (lf 125908377215173) (lf 3162371) (lf 14227767363)) (node (lf 88521357598865) (lf 6375989319) (lf 3375425) (lf 88521357598865))) (node (node (lf 9597689991) (lf 91277957943850287122137102) (lf 8389402701) (lf 3506557)) (node (lf 12013723795) (lf 8389107771) (lf 68726792429613) (lf 11274616867)) (node (lf 153933305790472) (lf 13893181639) (lf 3358995) (lf 13422559304)) (node (lf 55528894308389) (lf 62128917192783) (lf 3457353) (lf 55528894308389))) (node (node (lf 40133852209157) (lf 7583703085) (lf 122610245099679) (lf 9664692240)) (node (lf 46732801187861) (lf 516143) (lf 974931) (lf 15302156388)) (node (lf 4093878299) (lf 12101532530700077006856) (lf 3211559) (lf 14362214486)) (node (lf 10846892702916925472774) (lf 5839167571) (lf 3359063) (lf 10846892702916925472774)))) (node (node (node (lf 1335431) (lf 876591) (lf 1761367) (lf 3391845)) (node (lf 95118293082253) (lf 1387141674136125476) (lf 1062975421309026468) (lf 10940022812)) (node (lf 1677910035) (lf 1613893) (lf 2056411) (lf 13087703092)) (node (lf 88521357582479) (lf 630853) (lf 3473717) (lf 88521357582479))) (node (node (lf 13221666949) (lf 12684992677) (lf 1007707) (lf 3391859)) (node (lf 6493974569610265067656) (lf 12080971928) (lf 1007723) (lf 92369580261406)) (node (lf 118208171548823) (lf 117111747289221) (lf 3252619) (lf 786499)) (node (lf 303139) (lf 14966989007) (lf 3506497) (lf 303139))) (node (node (lf 11208351879) (lf 12819226791) (lf 8389304349) (lf 86871082516496)) (node (lf 1220629) (lf 8389107765) (lf 1648378493627121710) (lf 1597475)) (node (lf 10268893321) (lf 14430101703) (lf 3326229) (lf 13422788680)) (node (lf 88255274378863047984037892) (lf 62128917192777) (lf 3195211) (lf 88255274378863047984037892))) (node (node (lf 40134926082057) (lf 7583703057) (lf 14966972575) (lf 10939990040)) (node (lf 86321931657363) (lf 12819226783) (lf 1007667) (lf 917539)) (node (lf 6936696433977169445004) (lf 936859236700815496) (lf 3375401) (lf 1925216)) (node (lf 783718705347707014) (lf 14430150867) (lf 3490135) (lf 783718705347707014)))) (node (node (node (lf 873787397950718084) (lf 1532077) (lf 12618104422856248672326) (lf 3539301)) (node (lf 43433863667727) (lf 12148056213) (lf 15973761222) (lf 13087506460)) (node (lf 1677910023) (lf 55530236715013) (lf 1711436586065690684) (lf 12080382004)) (node (lf 7010483411371519295630) (lf 14027432077) (lf 3408183) (lf 7010483411371519295630))) (node (node (lf 1543577607) (lf 15906218125) (lf 1126021967331868826) (lf 3219847)) (node (lf 7674638256168252833928) (lf 12685107379) (lf 2056427) (lf 109961766567966)) (node (lf 711652314142883974) (lf 8412634141899923931268) (lf 3350935) (lf 1925187)) (node (lf 1351843) (lf 16040714439) (lf 3227973) (lf 1351843))) (node (node (lf 13356032135) (lf 8781505959783715618958) (lf 53332690034775) (lf 9664225296)) (node (lf 29139004465171) (lf 68723570810925) (lf 62129856946281) (lf 13423108168)) (node (lf 10404369013426501156891) (lf 1646665) (lf 3424537) (lf 14227955796)) (node (lf 125906229502117) (lf 101553310987325458780586000) (lf 3342667) (lf 125906229502117))) (node (node (lf 110512261111943) (lf 434227) (lf 13060772240729089523746) (lf 13087473688)) (node (lf 117110136283283) (lf 21475344444) (lf 13651140118577370775602) (lf 98967321215016)) (node (lf 846763051944411276) (lf 12175328519692063703106) (lf 3506473) (lf 15772450916)) (node (lf 57727112241161) (lf 14430134419) (lf 3211615) (lf 57727112241161))))) (node (node (node (node (lf 155655) (lf 10920940892388331929608) (lf 1531270608053633044) (lf 3473761)) (node (lf 110512261111941) (lf 12550840499) (lf 13134568226422340206628) (lf 125354526933016)) (node (lf 117110136316053) (lf 581699) (lf 1728691) (lf 117659019165736)) (node (lf 52231030431771) (lf 1695939) (lf 3309867) (lf 1015915))) (node (node (lf 4630683653) (lf 1417261) (lf 118211661586583) (lf 3408241)) (node (lf 927837191354310790) (lf 1396180759832051750) (lf 62129454227529) (lf 125354795368476)) (node (lf 2080563207) (lf 117111747322053) (lf 16846282975) (lf 12080611380)) (node (lf 8191210140077751713934) (lf 5436465223) (lf 3359035) (lf 8191210140077751713934))) (node (node (lf 2617434119) (lf 3154436111) (lf 6510256205) (lf 3416479)) (node (lf 10403094675) (lf 1548349) (lf 68727060930637) (lf 10604077086)) (node (lf 1261021641035644936) (lf 12027628456416746422278) (lf 3547567) (lf 1597564)) (node (lf 29140078370853) (lf 1712209) (lf 3375433) (lf 29140078370853))) (node (node (lf 40133852209159) (lf 7583703087) (lf 12913153249393756454942) (lf 9664462864)) (node (lf 46730922074117) (lf 103916332482716) (lf 13577312605488242360368) (lf 786467)) (node (lf 120407194820755) (lf 12101424440460528091144) (lf 3359007) (lf 125358687682646)) (node (lf 3154452519) (lf 114912791167120) (lf 3473749) (lf 3154452519)))) (node (node (node (lf 1335429) (lf 11342766217) (lf 117112082825364) (lf 3309923)) (node (lf 6198790635083801870468) (lf 1482805) (lf 129757741859012) (lf 10201563160)) (node (lf 117110136283269) (lf 1630403) (lf 8389615707) (lf 11275206696)) (node (lf 10551960982613777399822) (lf 1053962173398220994) (lf 3375413) (lf 10551960982613777399822))) (node (node (lf 11074117765) (lf 11879686309) (lf 122060220711062) (lf 3506545)) (node (lf 114910844559503) (lf 1482921) (lf 893035) (lf 10469998620)) (node (lf 87421443301523) (lf 117111478853765) (lf 3187075) (lf 14228676692)) (node (lf 88521223381137) (lf 7449862223) (lf 3408193) (lf 88521223381137))) (node (node (lf 10134560903) (lf 11879702695) (lf 6510190621) (lf 3539325)) (node (lf 12013756563) (lf 68723570860085) (lf 130307497500845) (lf 11275624488)) (node (lf 153933305774088) (lf 14430052551) (lf 3178773) (lf 125357748158536)) (node (lf 55528088969221) (lf 62127843434513) (lf 3490121) (lf 55528088969221))) (node (node (lf 22541666230281) (lf 3288670225) (lf 14967070879) (lf 85772107743256)) (node (lf 46732801122309) (lf 516127) (lf 974899) (lf 1925155)) (node (lf 86322065875085) (lf 114912455614661) (lf 3227943) (lf 14362312790)) (node (lf 11745435815) (lf 5704933395) (lf 3408215) (lf 11745435815)))) (node (node (node (lf 1597575) (lf 10994736881380318609442) (lf 52232641470535) (lf 3424613)) (node (lf 112710479126669) (lf 1387141674136125460) (lf 129757741613220) (lf 92369446043676)) (node (lf 47830433718291) (lf 55530505183301) (lf 2056379) (lf 109963242962996)) (node (lf 87421577519247) (lf 893005) (lf 3506485) (lf 87421577519247))) (node (node (lf 13221798021) (lf 11611185293) (lf 6376087579) (lf 3252619)) (node (lf 7674566190327676371080) (lf 1531963) (lf 1941739) (lf 98966650126366)) (node (lf 118207768879239) (lf 125907840311429) (lf 3260675) (lf 1597536)) (node (lf 319523) (lf 16040730831) (lf 3522881) (lf 319523))) (node (node (lf 13355835527) (lf 11745419407) (lf 12839366270349736509468) (lf 10939924496)) (node (lf 15944596496403) (lf 4094009373) (lf 1958095) (lf 1335363)) (node (lf 10805780629) (lf 13893165191) (lf 3211543) (lf 117661971955796)) (node (lf 125905692598437) (lf 53331750363153) (lf 3244363) (lf 125905692598437))) (node (node (lf 84122371432583) (lf 91882494582086001678942224) (lf 6510338129) (lf 92369177608216)) (node (lf 117108257235091) (lf 4228358193) (lf 811091) (lf 1335408)) (node (lf 720662262378037388) (lf 110514207752328) (lf 3408169) (lf 917600)) (node (lf 1384489) (lf 14698586323) (lf 3539287) (lf 1384489)))) (node (node (node (lf 1089541) (lf 1532079) (lf 12617996332616565440534) (lf 3244399)) (node (lf 87420906365063) (lf 846776247694688404) (lf 15973761190) (lf 109961632350236)) (node (lf 47830433718279) (lf 55531042086981) (lf 2056431) (lf 125356405981236)) (node (lf 8191075032088930599054) (lf 15906480325) (lf 3424567) (lf 8191075032088930599054))) (node (node (lf 2617319431) (lf 1433647) (lf 6510305365) (lf 3309947)) (node (lf 1543675923) (lf 12685107355) (lf 1941613) (lf 116558836432926)) (node (lf 963857191877664914) (lf 8412670172895966150788) (lf 3416479) (lf 1597547)) (node (lf 1368227) (lf 13893165199) (lf 3211591) (lf 1368227))) (node (node (lf 7305658333200028598407) (lf 1450033) (lf 53332690001999) (lf 13087408144)) (node (lf 46732801122323) (lf 68723570810909) (lf 62129722695761) (lf 14227767331)) (node (lf 87421711769747) (lf 44535120453701) (lf 3473689) (lf 15772319828)) (node (lf 125906229436549) (lf 114912858284177) (lf 3359055) (lf 125906229436549))) (node (node (lf 84122371432581) (lf 3959857203) (lf 1876195) (lf 109961363914776)) (node (lf 86321931657349) (lf 21475344432) (lf 2056419) (lf 11274838056)) (node (lf 846764701413179532) (lf 1695949) (lf 3522857) (lf 15301738596)) (node (lf 26940786647049) (lf 14698569875) (lf 3318163) (lf 26940786647049))))) (node (node (node (node (lf 9518817198302440767492) (lf 10920940892388331913224) (lf 117112149942421) (lf 3490145)) (node (lf 110511187435657) (lf 12148170899) (lf 13134550210374361710628) (lf 10201423896)) (node (lf 99516339626117) (lf 680003) (lf 137454121795762) (lf 11275075624)) (node (lf 34636696838159) (lf 1794255) (lf 3326251) (lf 1925244))) (node (node (lf 4630814725) (lf 3288703013) (lf 122060220809414) (lf 3441009)) (node (lf 1187857) (lf 1396180759832051734) (lf 62129454227497) (lf 10469859356)) (node (lf 5838725143) (lf 125907840344261) (lf 16846282943) (lf 13422362691)) (node (lf 88521357631641) (lf 6376005711) (lf 3391803) (lf 88521357631641))) (node (node (lf 4764917767) (lf 7449468967) (lf 8389402709) (lf 3441021)) (node (lf 12013707411) (lf 4094124085) (lf 68727060930605) (lf 10604118046)) (node (lf 153933305790484) (lf 12027664488512300269574) (lf 3383707) (lf 116561655005256)) (node (lf 55528357437477) (lf 53331750412361) (lf 3408201) (lf 55528357437477))) (node (node (lf 40134925950983) (lf 3288703017) (lf 12913148743045081579550) (lf 125353990062096)) (node (lf 46732801155093) (lf 1564735) (lf 13577312604388730732592) (lf 1335392)) (node (lf 981886983818403986) (lf 12101532526851584983048) (lf 3227941) (lf 14362173526)) (node (lf 2751782919) (lf 114912656949392) (lf 3490133) (lf 2751782919)))) (node (node (node (lf 1597573) (lf 11342749833) (lf 117112082825364) (lf 3342691)) (node (lf 7379454317793297612932) (lf 33538661720085) (lf 129757741858980) (lf 86871887822876)) (node (lf 6641530511650192507012) (lf 1728707) (lf 8389615675) (lf 11275305000)) (node (lf 10551960982613777367054) (lf 1679437) (lf 3391797) (lf 10551960982613777367054))) (node (node (lf 13221601413) (lf 12685025453) (lf 1794139) (lf 3539313)) (node (lf 114908697043081) (lf 1482905) (lf 909419) (lf 10603487262)) (node (lf 118207768879251) (lf 125907571875973) (lf 3195139) (lf 14362001475)) (node (lf 88521156264080) (lf 100949364644900102929432590) (lf 3440961) (lf 88521156264080))) (node (node (lf 11208302727) (lf 12819243183) (lf 8389402653) (lf 3383707)) (node (lf 14161240211) (lf 4094074925) (lf 130307833036972) (lf 12080021539)) (node (lf 10268893333) (lf 118210990497927) (lf 3227925) (lf 13422649416)) (node (lf 55528894341157) (lf 62127843418185) (lf 3539273) (lf 55528894341157))) (node (node (lf 40133852274697) (lf 7583703081) (lf 14967038159) (lf 86871619387416)) (node (lf 83418980732527781374738436) (lf 4228341791) (lf 1007715) (lf 1335403)) (node (lf 103914386186381) (lf 110514274869385) (lf 3309863) (lf 15301640288)) (node (lf 11342766215) (lf 6107619411) (lf 3424599) (lf 11342766215)))) (node (node (node (lf 1335443) (lf 1433773) (lf 65427317907527) (lf 3457381)) (node (lf 112711552966797) (lf 1387137825643986964) (lf 15235342503) (lf 98966515908636)) (node (lf 2080579607) (lf 55531042054213) (lf 68727732019261) (lf 116560312827956)) (node (lf 105014032031895) (lf 14027432133) (lf 3522869) (lf 105014032031895))) (node (node (lf 7231862348606289805445) (lf 15906218149) (lf 16846151899) (lf 3449251)) (node (lf 7674638247921714299016) (lf 8254890043) (lf 1958123) (lf 10603749406)) (node (lf 118208171532435) (lf 125908377182341) (lf 3293443) (lf 15301640259)) (node (lf 417827) (lf 14027448463) (lf 3547567) (lf 417827))) (node (node (lf 11208417415) (lf 16040583343) (lf 12839492371139302883356) (lf 92368640737296)) (node (lf 29138736029715) (lf 8389107757) (lf 1958063) (lf 1597603)) (node (lf 720660063086346376) (lf 14430036103) (lf 3375385) (lf 14227865684)) (node (lf 125906229469349) (lf 62127843385361) (lf 3260747) (lf 125906229469349))) (node (node (lf 110510650499207) (lf 97318457409704) (lf 193520556818512) (lf 98966247473176)) (node (lf 99516339626131) (lf 175926021685296) (lf 811059) (lf 1015843)) (node (lf 846764701413228692) (lf 114362699792520) (lf 3424553) (lf 1015904)) (node (lf 22542605918217) (lf 14295916691) (lf 3244381) (lf 22542605918217)))) (node (node (node (lf 1409359877) (lf 1925295) (lf 12618104422856248672278) (lf 3285391)) (node (lf 96217938927759) (lf 4228177943) (lf 15168225446) (lf 116558702215196)) (node (lf 5838675991) (lf 55531042021381) (lf 2056415) (lf 12080472116)) (node (lf 8191210140627843104918) (lf 13758931085) (lf 3473719) (lf 8191210140627843104918))) (node (node (lf 4764803079) (lf 3288719399) (lf 8389402715) (lf 3342715)) (node (lf 1812111379) (lf 16845873339) (lf 68727060930661) (lf 117658348077086)) (node (lf 963857191877664902) (lf 1630279) (lf 3449251) (lf 917571)) (node (lf 1466531) (lf 16040845519) (lf 3227975) (lf 1466531))) (node (node (lf 1122313) (lf 3288719401) (lf 53332690001951) (lf 109960827043856)) (node (lf 29139004497941) (lf 103916399665309) (lf 13577312605488510992464) (lf 14228414548)) (node (lf 102815008792731) (lf 40136939708425) (lf 3490073) (lf 14227996756)) (node (lf 6641602578041397330052) (lf 114912724066449) (lf 3244369) (lf 6641602578041397330052))) (node (node (lf 92918464454789) (lf 3557187603) (lf 1876069) (lf 116558433779736)) (node (lf 99516339658901) (lf 21475328048) (lf 2056403) (lf 13087604776)) (node (lf 1302559) (lf 1679555) (lf 3195179) (lf 15301836900)) (node (lf 10920688686960707141640) (lf 8043744303020015894674) (lf 3375457) (lf 10920688686960707141640))))) (node (node (node (node (lf 1106053) (lf 11342766245) (lf 14295908548) (lf 3514795)) (node (lf 110512261177481) (lf 12550824083) (lf 13134568224772871192612) (lf 15771828248)) (node (lf 117108525670533) (lf 811075) (lf 974935) (lf 125355600674856)) (node (lf 52228882882575) (lf 1925327) (lf 3457327) (lf 1015920))) (node (node (lf 11074084997) (lf 4094042157) (lf 122060220809366) (lf 3457393)) (node (lf 44533509398537) (lf 1396180759026647062) (lf 57731139051561) (lf 15771861020)) (node (lf 5838659591) (lf 112713432342661) (lf 137454927200446) (lf 13423370312)) (node (lf 88521357631633) (lf 5436465167) (lf 3350935) (lf 88521357631633))) (node (node (lf 4765048839) (lf 7449600047) (lf 6510256157) (lf 3473789)) (node (lf 14161191059) (lf 4094124061) (lf 68726792429645) (lf 10604216350)) (node (lf 1261021641035644936) (lf 118211393167559) (lf 3457297) (lf 117661166649416)) (node (lf 29139809902597) (lf 62127843434569) (lf 3424585) (lf 29139809902597))) (node (node (lf 22541666164741) (lf 62125695672361) (lf 14967070935) (lf 9664593936)) (node (lf 29139004465157) (lf 516155) (lf 1007735) (lf 15301640227)) (node (lf 1946378261) (lf 12101532530700077023240) (lf 3309861) (lf 15772336214)) (node (lf 3154436103) (lf 1728595) (lf 3539285) (lf 3154436103)))) (node (node (node (lf 1204359) (lf 792726454291169416) (lf 14295793812) (lf 3375461)) (node (lf 86321394720901) (lf 11363464594523139899412) (lf 125909249589412) (lf 10469269532)) (node (lf 1237015) (lf 1859779) (lf 13946297033705294348346) (lf 12080144436)) (node (lf 105014166282395) (lf 663629) (lf 3424565) (lf 105014166282395))) (node (node (lf 11074183301) (lf 15906250925) (lf 778331) (lf 3359091)) (node (lf 114910844559501) (lf 1384601) (lf 876643) (lf 10940039198)) (node (lf 87421443301511) (lf 125908377247941) (lf 3227907) (lf 14362894422)) (node (lf 1335331) (lf 14027448519) (lf 3473729) (lf 1335331))) (node (node (lf 13355786375) (lf 11879702671) (lf 8389304397) (lf 83572547584016)) (node (lf 7748434236364146507923) (lf 4094074909) (lf 1957999) (lf 12080930868)) (node (lf 10805780631) (lf 13490512007) (lf 3277077) (lf 13422690376)) (node (lf 55528894275589) (lf 62128917192781) (lf 3162443) (lf 55528894275589))) (node (node (lf 40134926016521) (lf 62125695639569) (lf 14967038111) (lf 10200834072)) (node (lf 83418980840616371454885892) (lf 12819325087) (lf 1007699) (lf 1925283)) (node (lf 103914386137229) (lf 114362699792580) (lf 3326247) (lf 876640)) (node (lf 11745419399) (lf 5839151123) (lf 3473751) (lf 11745419399)))) (node (node (node (lf 1597587) (lf 1417379) (lf 52232641372183) (lf 3506533)) (node (lf 918828892453707908) (lf 12148170901) (lf 16040648871) (lf 10469531676)) (node (lf 47830836387863) (lf 46734143692805) (lf 8389615677) (lf 117659824472116)) (node (lf 122606218043535) (lf 15906513101) (lf 3359031) (lf 122606218043535))) (node (node (lf 1105927) (lf 15906349229) (lf 14698569883) (lf 3187075)) (node (lf 7674638256168252850312) (lf 94905178124558541550665754) (lf 1925347) (lf 13087522846)) (node (lf 118208171532423) (lf 7822338331541218279556) (lf 3326211) (lf 15302418532)) (node (lf 811043) (lf 14966972615) (lf 3178821) (lf 811043))) (node (node (lf 13355901063) (lf 16040452239) (lf 1826911) (lf 98965710602256)) (node (lf 46730922074131) (lf 8389107741) (lf 16040714415) (lf 13422362659)) (node (lf 32437673631771) (lf 7896134315035445444742) (lf 3408153) (lf 125358553464916)) (node (lf 125905424130181) (lf 62128917192721) (lf 3293515) (lf 125905424130181))) (node (node (lf 110511187370119) (lf 1466419) (lf 1859683) (lf 10201096216)) (node (lf 117108525670547) (lf 175926021685296) (lf 679987) (lf 1335420)) (node (lf 846764701413228684) (lf 114362699776136) (lf 3457321) (lf 15301697636)) (node (lf 26940786663433) (lf 14698602707) (lf 3277149) (lf 26940786663433)))) (node (node (node (lf 4630585349) (lf 1925307) (lf 12618104419007622332438) (lf 3309935)) (node (lf 113810124972175) (lf 7986470935) (lf 15973531814) (lf 117658213859356)) (node (lf 2080563219) (lf 97926090784102505085681668) (lf 1958111) (lf 15772057652)) (node (lf 8191210140627843104910) (lf 15906480269) (lf 3506487) (lf 8191210140627843104910))) (node (node (lf 1543626759) (lf 4228259887) (lf 8389353557) (lf 3375485)) (node (lf 82814444134824463330082835) (lf 12550824091) (lf 62129722662989) (lf 10603986974)) (node (lf 1253401) (lf 47834058006599) (lf 3482023) (lf 1597552)) (node (lf 1859747) (lf 16040714383) (lf 3293511) (lf 1859747))) (node (node (lf 13745036271623) (lf 62125695688745) (lf 52232909938719) (lf 116557896908816)) (node (lf 46731190542357) (lf 103915996946589) (lf 13577312605488510992432) (lf 14362001443)) (node (lf 120407194837147) (lf 44535120437257) (lf 3522841) (lf 14228095060)) (node (lf 8412490009117514285188) (lf 114912791199944) (lf 3375445) (lf 8412490009117514285188))) (node (node (lf 110510650499205) (lf 483379) (lf 59930162274341) (lf 117657945423896)) (node (lf 117108525703317) (lf 1597507) (lf 1859795) (lf 109962437656616)) (node (lf 17044242358287) (lf 1794253) (lf 3244331) (lf 917611)) (node (lf 10920940892388331929636) (lf 1744981) (lf 3408225) (lf 10920940892388331929636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe2287c4b10a1d 0x18d4300478985d6 0x10723c6c5590f17 0x20400c478f87d2) (w 0x190c308479180ee 0x106a3c9c6230c23 0x17a420dc42109d2 0x524210c5550a8a)) (q (w 0x1e5e07282928f2b 0x11b4212479984f2 0x1e7632685e88f37 0x19342cb479f8b86) (w 0xa943d1c5550f43 0x3943d2c279028a 0x1ea632186408f4f 0x1eae03080670009))) (q (q (w 0x512050c2570141 0x1e742aa47ad823a 0x13ac27b841c8f5f 0xc407b80188f63) (w 0xa923d9c4070812 0x109a3dac12504f2 0x4bc00c47b78262 0xcac20547b98256)) (q (w 0x37414947bb8216 0x1efe27b82cf0f7b 0x17f23e0c6430b55 0x18bc27c47c38c9a) (w 0x18d42c7462f8a8a 0x1f1e31c857c8f8b 0x17823e4c46f084d 0x1f0c2f447cb8c86)))) (q (q (q (w 0x1f361a5849c8f87 0x16c43e7c6070c09 0x16323e9c4750fa3 0xd2c21447d58f82) (w 0x1f6632185fe8faf 0xab43edc2af0df1 0x11bc1a6842a8fbb 0x1f7e32685a8869b)) (q (w 0x1a723f0c7a10b51 0x4a2081c6950206 0xc8c20741298aa6 0xa3e13c828e8aa7) (w 0x175a3f1c7e105f5 0x84c1bc85830bf6 0x1f9e07c80188fcb 0x161610985390b09))) (q (q (w 0x5523dbc46f0f6d 0x3fc38a47e9834a 0xbea07ec10301fa 0x61c0c284750fa2) (w 0xdcc1ca83748207 0x1f46321858c830b 0x17943f5c6070b25 0x1fbe20182950fdb)) (q (w 0x100c30a86290bc5 0x1f5417e47f1890a 0x1fd630385e48fe7 0x1afa3fbc39b0715) (w 0x13dc20147f9834a 0x160e2c182128ff7 0x10e23fec2af0e09 0x620b0c3fb02c2))))) (q (q (q (q (w 0x4b4357c6af0d6e 0x1af235bc1310266 0x1adc370872f0f72 0x1ee63f082f88d6f) (w 0xa4c3e2c7c50c89 0x1f9e08587e68fff 0x103a400c44d0ed5 0x154c1c54803805e)) (q (w 0x201e204880587e6 0x41c20748098fce 0xfd41c580190646 0x1eca405c7b307e6) (w 0x201a402c0ff100a 0x3cc00c48078616 0xc2c403880d8202 0x203e3ea8292900f))) (q (q (w 0x2140aa48118f12 0x205624687629027 0x68240bc05d06ed 0x203420448198352) (w 0x206e2468756901b 0x149a406c3f11019 0x11bc3db881d89fa 0x20860a68408903f)) (q (w 0x208e07d80f10031 0x1a0a412c7b90545 0x209e25d84bd091a 0x1902414c44d0d15) (w 0x190c2b947c18f82 0x129414881ff0b1a 0xbf2415c1c904da 0x1f14148482d84e2)))) (q (q (q (w 0x15d431a85ac8f8b 0x9e43f98290905f 0x6ec1a488068fe7 0x203c17e480780b2) (w 0x20ce13880d11063 0x1a2241ac329091d 0xf74327840f1066 0xac2419c32306ee)) (q (w 0x82c419483783e6 0x9e416d88370ce6 0x2022419c68b0cea 0xfcc20448098376) (w 0x6419584069073 0x14442828839018a 0x2024419838b07e6 0xc2c1a4880b0cd6))) (q (q (w 0x1a1c24a80590376 0x20ee17285269067 0x163c41ec2790525 0x209a41fc6450a7a) (w 0x12a40ff84e50382 0x1eca420c3d104da 0x6ec185884389fa 0x2116414866b00b2)) (q (w 0xc2c1ab83f10f65 0x2092423c0590376 0x149c34582e505a2 0xedc33f82790a0e) (w 0x19ac422884706a2 0x125c0f086751052 0x189c42048259066 0x16bc29e853f0aea)))))) (q (q (q (q (q (w 0xc4420348298b5a 0x189429e85c706c2 0x210625483d11082 0x209c18882990815) (w 0x18942e584e506c2 0x15d42bc853d0a82 0xedc29384fd1082 0x9b41e8868b067a)) (q (w 0xbf2413c6890952 0x211c335884185ae 0x1a241368829104e 0x19cc33d81e10d16) (w 0x6ec15581f104a2 0x18d42f6482780b2 0x125c41388248bdb 0x171a412c833092a))) (q (q (w 0x18d42cd48278c6a 0x20a6037864e8b37 0x122c24782350999 0x211631a85749067) (w 0x113433548498c4a 0x15142cb82a69097 0x213e19a8832909b 0x174a428c2790521)) (q (w 0x13b424148538c66 0x215e13c82a290ab 0x141229bc5390a6d 0x86414485398a22) (w 0xfdc19b8009099a 0x2166155838b1066 0x216e14385130a09 0x7c242ec4f30901)))) (q (q (q (w 0x218602c885f8376 0x167c431c6070be1 0x219e283841890cb 0x21a625281c903fd) (w 0x19f4435c4450d15 0x1f642c64825904a 0x21b6222867c8fb3 0x15042c982d10f31)) (q (w 0xb44149486f8bca 0x1f64149487184f2 0x219e1f488668fb3 0xa4c439c7d505f1) (w 0x12ec25e881490eb 0x21de432841a902b 0x7c23dac5070f69 0x882104c24b0412))) (q (q (w 0x1f0428c45138a26 0x21ee16882fd10f3 0x15042bc826d0405 0x12a41e883670b96) (w 0xa9a43fc07110fb 0x131428c488190ca 0x172a442c2d11107 0x22262bc88878c0e)) (q (w 0xa440e081c91035 0x12ec2d5853b0b1a 0x222e168887b05fa 0x122afc5430abd) (w 0xd92446c5310a5e 0xcc0ee488f894e 0x223e038888e9123 0xb24449c5850c41))))) (q (q (q (q (w 0x1e2c2ba489585aa 0x15ee2a1857a8aeb 0x8822d0c5430b41 0x12a41b3478b83d6) (w 0x2266038889787a2 0x226e07282790529 0x1c8244ec5430b29 0x123a44fc07110fa)) (q (w 0x216a450c1c10622 0x74c00c822107f2 0x15fc109485b83ae 0x229627684809147) (w 0xde2453c4a70ef5 0xb7411045d38ba6 0x18a431342dd85be 0xd82313c60305bf))) (q (q (w 0x100a454c3150946 0x165c2f082a309d2 0x170c2e285450a76 0x17860af84388b87) (w 0x170a455c51108d6 0xaac39180e504f2 0x6ec172825103e2 0xaac38645c383c2)) (q (w 0x52407280710e46 0x170c29348ad828a 0x22b4087842709fa 0x14fe2e4853f0ab6) (w 0x14fa2e1c05d0295 0x115c18a849700b2 0x171c29e860108ea 0xcf43c383d11152)))) (q (q (q (w 0x14f61a5877d0ea2 0x1234247839b10b1 0x21660dd82070a7f 0x1e143c3887f0e1a) (w 0x78419e830b0ea2 0x22a61a8834b092a 0x22b62c686430aad 0x22a429e48af8296)) (q (w 0x9b4434453d87fe 0x22a6308857290d3 0x16cc27285430c59 0x236013808c8a87) (w 0x156c2e4c6290b91 0x32e06582889163 0x1972459c8b10295 0xbea45ac3d107ae))) (q (q (w 0x1b432a48b78b5a 0x22cc44b48b980e2 0x94c0f848b380e2 0x2094222853c9177) (w 0x22f63e585568a7b 0x14a400248bf8806 0x57c0d145298a56 0x15142aa81488a57)) (q (w 0x141c08e841f0bd2 0xfa4412833d1183 0xbf2461c53d0ed6 0x14c42bf82130452) (w 0x9fc14087ab0a5e 0x15042d4859f054e 0x107c2f485f10a8a 0x7c4283811d0476))))))) (q (q (q (q (q (q (w 0x1640f081bb067a 0xfa43a086f50f06 0x1aaa0fdc70d03f6 0xaac0fd4229888e) (w 0x14f43b588251186 0x20cc252877c83f7 0xdac1ee81ff0f0e 0x69c10980b704ca)) (q (w 0x37c29886ab0afe 0x1b1c3a886690a5e 0x1eac129824b028a 0xba4175807100d6) (w 0xa04155870d03e2 0x167c15482a704fe 0x15142a085550ae2 0x47420f85e90be2))) (q (q (w 0x7840dd833d0a0e 0x1e143c1849500b2 0x1741f487410dea 0x209419e81fb1182) (w 0x7ee29e876b07d2 0x156c11dc6290aed 0x1eb43d7841e8a5f 0x14c61f48507023a)) (q (w 0x7ec39180e5067a 0x7ee412853d0ed6 0x9e429ec881083d 0x144a2a0c507023a) (w 0x11140fd45138972 0x15fe0af838a83f7 0x16b42acc6350ab1 0xa9a3d5c1450be3)))) (q (q (q (w 0x6ec10448c189ee 0xaa427582a08413 0xaa645682948543 0xbf43efc7df0bd1) (w 0x231602e81489187 0x15540a280d10811 0x23261f88426918f 0x9e41e887d908e9)) (q (w 0x20223ecc0dd059e 0x202602c830b0692 0x1022465c8c1083d 0x1022466c52709fa) (w 0xcd424748cf87e2 0x1f9c24b88cc91a3 0xd5c1db82510376 0x16410e88090616))) (q (q (w 0x234e27b841e919b 0x141c2cb85e91195 0xfc43d982e28bd3 0x1640dd830b119a) (w 0x62171c21b042a 0x140c1fa829b0066 0x1643f38409081e 0xb8e171830b0376)) (q (w 0xbf4465c5f10291 0x23560388148919b 0x6ec15582e303e1 0x4742f442e380b2) (w 0xb8c226875e91af 0x24c2bf48d983f6 0x197c0d3817b02ea 0x34417582c30d76))))) (q (q (q (q (w 0x51417d82fd00d6 0x15142aa85a90292 0xd243a9811d0bd2 0x21fc13687450696) (w 0x1a7415587010eba 0x78419e830b11b2 0x7ec171875b104a 0x12f40e0881a85c7)) (q (w 0x1d7428c82910976 0x1514168858b0c7e 0x150408e84ef0bd2 0xfec29c457f84f2) (w 0x197e16885188a73 0x15fa40dc0e10295 0x209424a81e1067a 0x7ec3af82e30e2a))) (q (q (w 0x1d1419e887e8aff 0x724253820090ff 0x78443f875c91b3 0x15fc3a9834b104a) (w 0xc2c42c487f83f6 0x45442648598eb6 0x11bc23a86bb0bfa 0x1ee442b48db88ae)) (q (w 0x142446d852705ca 0x17e246dc27909ce 0xeac23282130f8e 0x137417582e7085e) (w 0x17fc31182f908ea 0x98c320853b0b56 0x236c43d851904d2 0x1d4c3ac86db05a2)))) (q (q (q (w 0x1d5c25e84a30eba 0x1c043ae83d110b2 0xd2c1a8874510fe 0x1d7c38a857f0ea6) (w 0x209424a849703c2 0x109a0fdc2e303f6 0xd5a232c10f08ae 0x1640dd830b1016)) (q (w 0x20523e3c7670aff 0x202e14885190382 0x211a40ac15b02e9 0x102a2bfc57f0696) (w 0x123400480f70672 0xfc428282070512 0x1640dd830b06ae 0x15041f387b2840f))) (q (q (w 0x7c4103834b0f8e 0x87c1c084b30972 0xcf4185857f043a 0x125402c81e10376) (w 0x141c4058768840f 0x1634320885709ce 0x16ac2a2853b0b2e 0xb4413c82f90b52)) (q (w 0xb944218526843f 0x7840dd830b043e 0x7ec24a849700b2 0xb8c10383b706a2) (w 0x231a103c82503f6 0x4741f385e90a8a 0xd4434f83818a82 0x20940fd81e1067a)))))) (q (q (q (q (q (w 0x14ee19e83808973 0x17f4463846508e9 0x11bc346446587e2 0x1ece0878115084e) (w 0x641c58331080d 0x109c29381350a22 0xb94175868d08de 0x15142cb87b30542)) (q (w 0xfc434d83d108ca 0x12e429d869f0696 0x6ec18586a70d52 0x7ec24b805903c2) (w 0x81e2268207104a 0x5142ae87eb0525 0x115c213810f08cb 0x1aac16780dd0fb2))) (q (q (w 0xd441f887510afe 0x209413c81fb0696 0xe043b544b98f0a 0xcf410387870972) (w 0x81e0fd882503c2 0xe0620d87c308e9 0x1be225cc8b10291 0x7841038713113e)) (q (w 0xd241718825067a 0x88417785268a77 0x69c05980910a26 0x117422686b30d2a) (w 0x195c39083d10702 0x15540a4805d00da 0x1c4c08e85e90c9a 0x7ac10387170e46)))) (q (q (q (w 0xcf40dd81e10a76 0xe1c1718825092e 0xd441dd83af076e 0x113439143878692) (w 0x81c38f857f0d2a 0x7ee0fd838705c6 0x81e0fd82ad0e45 0x2c405b809307bd)) (q (w 0x1ec05942e38356 0xeee037887c870f 0x2dc058839907bd 0x165c32685708733) (w 0x15160af81748a77 0x1d4403782af0e19 0x40c3b580a90696 0x151c42b82a10a0e))) (q (q (w 0x16bc32686290b2e 0xf5c17582fb0b52 0x69433486c704e2 0xb8c33441038356) (w 0x94c43e805d00de 0xabc10481f10e1a 0x7841a583510ea2 0x1e1c02c833d0376)) (q (w 0x141c29e42e383f6 0x1e440ad81988a7b 0x43c09281550d8e 0x20143af83e90a7a) (w 0x1e1419e81e10692 0x6ec18580591046 0x17405b86688d4f 0xd5c43e83bb075e))))) (q (q (q (q (w 0x94c12886a70ea2 0xabc10481f10e1a 0xc2c19e81bb03c2 0x7ec3c3827900b2) (w 0x40c171876b040e 0x7ec103878703c2 0x1024128881c8207 0x1d7c157815303e2)) (q (w 0x6ec1ab83b7088e 0xb8e35580590616 0x201c353c4470ebd 0x1aac3c2849705c6) (w 0x203a171c1fb0206 0x9b43af82fd01d2 0xb8c157870d101a 0x9e402c830b0376))) (q (q (w 0x40c35582cf0f0e 0x19a2171c1fb040e 0x21f41dd805d0732 0x8240f8870d04a6) (w 0xd2c1a88751055e 0x16419e81bb03c2 0xe6617181fb0f0e 0x32c0b280cd0a09)) (q (w 0x6840cc851d08d6 0x17a408781250d8e 0x9b417e85a90c9a 0x1c3410d825304a2) (w 0xcf40dd81e103e2 0xe64157876b00b2 0x40c35582cf05c6 0xa2c0fd84950f0e)))) (q (q (q (w 0x4943634103840e 0x66e061819a840f 0x203210dc8730521 0x111408142e38616) (w 0xe1e04783868733 0xbf215dc2bb05c1 0x219420f42e184d6 0x6ac42780968a3b)) (q (w 0x194402e80b7016a 0xdec1d783bb10fa 0xc2c19e835906ae 0x201c35c46518d8a) (w 0x1ac441586c10ca2 0x8240f88215043a 0x1640dd81e1055e 0x40c16881fb092a))) (q (q (w 0xe6435d86c504f2 0x1640dd82af1176 0x9b4445465183f6 0x9e43ae87858e02) (w 0x6840a984088f23 0x87e175821e8f67 0x19443c888210f65 0x149c27e8509043e)) (q (w 0xabc0f8825304a2 0x125402c81bb03c2 0x40c1cc81fb092e 0x12343fb848e8f23) (w 0x19443ab81c108d6 0x87c136882b0fe6 0x201c3ae870104f2 0x78415781f1043a)))))))) (q (q (q (q (q (q (q (w 0xb441cc84950376 0x1e441db83570206 0x8760fd80590616 0x15dc28c86290c8d) (w 0xb44415886909e2 0x16c43c4421f897a 0x1aec23a86050c0e 0x1e121ccc45708de)) (q (w 0x9e42938509055e 0x94415781f08aef 0xf441cc81bb0aee 0xb4402c875d0e8a) (w 0x1640dd82e28733 0x11141cc42e383f6 0x125410e834b05c6 0x87608181fb092e))) (q (q (w 0xab422282e30e29 0xb8e10e810303f6 0x6ac04b802d0815 0x13f405b80b502a6) (w 0x21f4293865700ba 0xdec1db83af0776 0x78440383570e26 0x125c02c830b067a)) (q (w 0x111438a40978e3e 0x94c1288721012e 0x1f7410481f1042a 0x1640dd82ad055e) (w 0xb8c10e810303f6 0x120420087ac812f 0x1db2081c4a5097a 0x146425d84bd091a)))) (q (q (q (w 0xb442f4864d0c7e 0x1a043b08719023a 0xbec3f082a082a7 0x8263ff851883f7) (w 0x100a0fec81703f9 0x123210ec51909de 0x1232171c48f0736 0xe6626688331122)) (q (w 0x4742b8864d0bd1 0x2041bb43b78406 0x122c0ee83970777 0x12322bbc325091e) (w 0x139c0e085190976 0x163432088570522 0x16ac32686430b2e 0x1afc17582f70b52))) (q (q (w 0xdec2bb8357103e 0x87c13c876d0732 0x6ec0f0871905a2 0x1dd43b880590616) (w 0x87e3b9826d03e6 0x87a1ccc57b03fd 0x7c410a8251055a 0x125c24a80590376)) (q (w 0xeda10fc09703e6 0x1d843a480710952 0xcf40f083510692 0x87c340877304da) (w 0x15fc3aa43b7812e 0x1dc406e80e50d42 0x1eac17e4577812e 0x9e42bb88308aff))))) (q (q (q (q (w 0x87c340826d05a2 0x25c3b98775076e 0x2341cf80b48b2f 0x7041cb81fc811b) (w 0x7f6419848f0916 0xcb41c585390031 0x40c3b681fd064a 0xfa429e827709ea)) (q (w 0x1d542aa85710c1e 0x47446b88090c9a 0xcf40dd876106ae 0x1dc424a80590616) (w 0xedc10f868104da 0x1c640f087730eea 0x122a081c0970b2e 0x236419848f011a))) (q (q (w 0x1d543f383f10815 0x198c046876d062a 0xd9c18883c307aa 0x15e430385cb06ca) (w 0x1d2403884a90406 0xc2c19e81030696 0x1a041368771092a 0x7c4129824b043e)) (q (w 0x6ec0f981e10ee6 0x25c2cb871900b2 0x40e1558718811b 0x1ff20f8c7fd0d01) (w 0x54a0fec097011a 0x150414884ef0382 0x162c38c82d104f2 0x1a0408e85e90c9a)))) (q (q (q (w 0x7840fe82ab0ec2 0x1dd43b98495067a 0x54e04b808d0e0a 0x25c04682ab0e09) (w 0x12f418a821c83fb 0x1db442d853e843b 0x1dc43b98755043a 0x1f2210ec7490eea)) (q (w 0x1e240a286bf021e 0xc2c0dd821d07e2 0x155c32285e500b2 0x190c31a86070b56) (w 0xa4c2c6858f0b26 0x1c6416882790aee 0x7ac3ba849503fa 0xd2c1a8808d0e0a))) (q (q (w 0x25c0f8809702a6 0x13d4241408d811a 0x184c0f5c29502a7 0x19142da86350b2a) (w 0x1c410141f18c96 0x127210ec4a903fb 0x1354110421f88f6 0x1c4035865c8497)) (q (w 0x9de3cf836484a7 0x184a1dbc6350c49 0x12f428c44958c6a 0x12261af84888a73) (w 0x102229fc6290c29 0xedc2e345778202 0xf541b484e5076f 0xcf424e457980de)))))) (q (q (q (q (q (w 0x574160458d83c2 0x163e027849c8583 0xda229bc5370009 0x494362459580de) (w 0x171e1a783748b2f 0x172e136826b0ccd 0xf022d9c5b50b65 0x9bc3c345b5813e)) (q (w 0x14405845e58cd2 0x3c09d45e9809a 0x11ec24c413b827a 0x181626784a0827b) (w 0x16e2307c22f0919 0x16e6190837910a6 0x184e3a883150ef9 0xae015823303bd))) (q (q (w 0xaa050c3bf0141 0x6f4144402b8372 0xd5e18583568513 0xcea1fec30d07f9) (w 0xc2419b433b8612 0xce61848338866f 0x77a259c4b30999 0x6e40ee41df8372)) (q (w 0x32e15f80ca83bb 0xc820f4c1b303d1 0xc0c1a242bf8602 0xd0e18183428643) (w 0x134218fc301063d 0x12bc23c4345895a 0x7460d881d088f3 0xe1a1a6c1370699)))) (q (q (q (w 0x9bc2bc43878356 0x133629a800484df 0x12268c52d0009 0x152405f40058a66) (w 0x14b62be8212817f 0x922109c5810425 0x168c15b42498b0e 0xade2d282b68a67)) (q (w 0xde229ac5cf06f1 0x17541bc45498ba2 0x15f62eb83788af3 0xeb21bcc5d906f1) (w 0x183423c43ad8bb6 0x11e630584788b03 0x143a27cc63109f1 0x18ec28745878c7a))) (q (q (w 0x158e32685628a1f 0x14ca05fc64d017d 0x19341d645338c9a 0xade32182b6875b) (w 0x151a27cc64309f1 0x18a412445478c52 0x1576303855c8493 0x134229ac6370a69)) (q (w 0x18e429644d18c72 0x152631c85488a5b 0x15922a6c6330a99 0x18cc2b545658c66) (w 0x168e31985bc8ad7 0x84a002c61d0009 0x18742bc42138c3a 0x15862fd85608af3))))) (q (q (q (q (w 0x13322d2c5fb0b7d 0x17ec2be44cd8bf6 0x15be2d3856e8afb 0x622a8c5a70aa1) (w 0xc3400c43838706 0xc261848018861b 0x622d3c6d10031 0xbfc00c45bd8e76)) (q (w 0xc2e185801885ff 0x62187c30f0031 0xe2400c437d86fa 0x16fe37e80188713) (w 0x622e7c7370031 0x1cac00c45d18e4e 0x175e3a180188bab 0x622ecc73f0031))) (q (q (w 0x19e400c45db8e5e 0x181e39980188bf7 0x62305c7110031 0x1a6400c460d8cb6) (w 0x5e00b838a8033 0xe2a30ac6d50715 0x4c1c5400d801a 0xe2e37786148027)) (q (w 0x169a065c1bd0195 0x1bb42de41af835e 0xbfe36982fe8b4f 0x1602187c1bf061d) (w 0x6dc23c4581836e 0x16f636585be88f3 0x17422dfc6e90b9d 0x1b742ea45cf8db2)))) (q (q (q (w 0x175637b85d68ba3 0x176a2ebc6f30bb1 0x19c42fd45d98dc2 0x17ee37286068bb7) (w 0x1832303c6cf0c15 0x1a4400c460b8ca6 0x9be254826e8033 0xbd20f5c1c903d5)) (q (w 0xbd617587b50fc2 0x183616782d10d55 0x227424a81530521 0x12f428c864b0c8a) (w 0xa9224ac1c9094a 0xa9230ac2eb024a 0xd04446461d8b42 0x18a620e841b07de))) (q (q (w 0x18c616882d70d29 0xbd2319c2eb0d71 0x14fc24142f5859e 0xa4431ac4ed0b22) (w 0x12f40e484a5092a 0xc7a24ac49509e2 0x120429a81cb0b6e 0x11241e883c90906)) (q (w 0x1394276850b088a 0x18443d482df0a72 0x129417e85ab0b5e 0xda218fc26d097a) (w 0x1fec149453587a2 0x223231bc7d10f96 0xf3c1bc46398222 0xa0c16043cf8792))))))) (q (q (q (q (q (q (w 0x52414e82028583 0x18f613682fc8c77 0x18fe25584ad09bd 0x7fe0d981b103fd) (w 0xa141fc8135019d 0x18ea320c0f502b6 0x14da31dc57b0abe 0x52407180d70232)) (q (w 0x35c0a246438296 0x18429b46458222 0x190e322864300ce 0x444322c2810549) (w 0x16002854e8c9b 0x1e6a328c46f0849 0x42c2044347868e 0x81423f84e48ca7))) (q (q (w 0x1c41e8836908ff 0x1c418a83688cb7 0x19e60f282a68cbb 0x1b9a348c0910161) (w 0x1a660d881b70906 0x18e2368c3ab09b9 0xd2c21246398232 0x1202377c3f10dab)) (q (w 0xc1c39a8741097a 0x14643c146fd8602 0x11d2388c4ab0962 0xf3c1bc84e30756) (w 0x424204471f8c7e 0x1cae25784828e4f 0x1b1a002c00501dd 0x34c22a472f88de)))) (q (q (q (w 0x15e444685f701ae 0xd2c24c40d38ba6 0x1cae255872a8e67 0x1cde26482270a31) (w 0x1462393c3f10e4d 0x2ec002473b914a 0x1d0e01983088e7f 0x1cda3c2c7270d19)) (q (w 0xa6a39bc4c910aa 0x4c2df479181a2 0x8123cdc00d002e 0x10323cfc14b0a5e) (w 0x1d0a3d5c3f10212 0x12bc24047438372 0x9942c147b38956 0x4c2ec47b584ba))) (q (q (w 0x17663b38017001a 0xba417d882f0405 0x16b417c476783c6 0x17c40a547c38ab2) (w 0x1f262af81488f8f 0x1f662ad85c906d1 0x64605c81910169 0x4e23f3c0f90811)) (q (w 0x1f9c213842500ae 0xc441b247eb87e2 0x42c2e4840b06cb 0xcf40a4830b0ab6) (w 0x109c212810f026e 0x1d0a3f9c3f10fce 0x21e417c47f78026 0x97612e87668ff7))))) (q (q (q (q (w 0x12123b3c7f30fd5 0x11bc35d47fd9152 0x201623786328fff 0x1b12403c46f0d71) (w 0x172444c86f30fe6 0xcf408781490ab6 0x1fce1f88425084e 0x522404c4a9114d)) (q (w 0x202e101852f8a5e 0x15c2e7810b119d 0x1c4406c425084e 0x201a407c3f10fce) (w 0x2f4002481780e2 0x15640c4814502ce 0xbec2d485ad0ac6 0x115c40b82eb022a))) (q (q (w 0x19c1458745101e 0x9b439286d700c2 0x1d42407c0710e9e 0x10ec38f4817888a) (w 0x156416f87cf0c86 0x190e2d685af0b62 0x205c407471f85f6 0x1f9c406480f80e2)) (q (w 0x205c3a2480d87e2 0x454465480d901a 0x2034402880705f6 0x2016407874f04da) (w 0x1e1a3b3c13f0ecd 0x20363ae8807888a 0x1d9e40486f30ece 0x4fc3f5817d0fe5)))) (q (q (q (w 0x12f427247eb9012 0x1fce31d862d0ebe 0x211441382df0cb5 0xbea32dc5ad0b5e) (w 0x9b43ab865b0fe6 0x18ec17d47f387a2 0x197432d85cd102f 0x1df240ec3d104da)) (q (w 0x1fcc40e881f888a 0x203c3f588090ece 0x5a417c4767900a 0x15642b185ad0312) (w 0x4240a486a90aaa 0x1b1420482eb022a 0x1d741f8845708de 0x5a63b3880f100e))) (q (q (w 0x11d430485b3102d 0x115c0b483d104da 0x203c40288090ece 0x5243c6847482d3) (w 0x1e361aa84288ecf 0x1fae084810b0031 0x4243f581370d19 0x201630884808fe7)) (q (w 0x1b1c3c284450d75 0x1e1616b831e8d77 0x1b0c35d86c50d8e 0x175a35ac6c10d6a) (w 0x1aee3c080170026 0x78c1e488930689 0xb7c15084e509be 0xbec2d485af0f42)))))) (q (q (q (q (q (w 0x9b425e82c905aa 0x1a3c354831f094a 0xbac39386a50d2e 0x1c9c355468f822a) (w 0x1a3c39386a28d87 0x22541a2468f8d86 0x137c0f1831f0792 0x1bf434c863f09ca)) (q (w 0x1e8430882df0542 0xbec2d485ab0b5e 0xf26252826d097a 0xf2434cc4450eb9) (w 0x190a361c11505d6 0x129413682fb0886 0x1e1c37a874105d6 0x1d5a321c6c30ebe))) (q (q (w 0x1a3c32186c3903e 0x1e8415246438d6a 0x11343c3468f8b52 0x201e28f849e8e4f) (w 0xa840f0834b0dde 0x9b417d85a90f42 0x1ad408a82eb0e4e 0x1b0c1e486a68ddf)) (q (w 0x1bbc08a82eb0e4e 0x190e0b486b50c86 0xdda35ac3f10f75 0xa6a193c3dd064e) (w 0x6f40dc82c30fe6 0xc2c2eb831f0f0a 0xbfc2d385d50b7e 0x232435a8425026a)))) (q (q (q (w 0x3235ac17d07e2 0xdd40c283f707b6 0x175c03f834b084a 0x1e0435486670c82) (w 0x19060b4834d08de 0x217a36ac46f0da9 0xd2c24e86ef89aa 0x1c9e0f982e50a4e)) (q (w 0xf24087834b0855 0x1c9c38f47f38e4e 0x1d7c37a87410886 0x1b5427e84ff0fe6) (w 0x9b41a6846f094a 0xd3435a86410d86 0x19060b4864308de 0x1904353c44d0d4d))) (q (q (w 0x5a4237834d0d6a 0x1d41ba46418c86 0x61419d83728d6b 0x3e607c87ea8d87) (w 0x1b5624e86ef0931 0x156445b46ef89fe 0x1fe03f83268e3f 0xc9e1ba818507c1)) (q (w 0x1fae1ba802906dd 0xbea3f9c33b06dd 0x5242ac85ad0e4e 0x109413584ff09fa) (w 0xd2c035842b021e 0x1904321846f069a 0xbac1e4416982d2 0xfe4186434d822a))))) (q (q (q (q (w 0x1906049817a8793 0xbec272863b0c59 0xf44136865b097a 0x129c03887690ed6) (w 0x190e0b487630e8e 0xa6a32dc4450ea5 0x5ec204802b0a06 0x1ac33081a70212)) (q (w 0xe842ec402b83e6 0x103c1bc83f30646 0x1cb4224843d0812 0xac12e85850eca) (w 0x129432186df0212 0xb2416187850d3e 0x1d8c3b4831f05aa 0x196c0b4872d0eca))) (q (q (w 0x1dac3b4834d0d7a 0x1af2015c1690ec6 0xea423a425d822a 0x5221a6c3c506c2) (w 0xb0c3c843a180c6 0x1c9e16a82fc8c87 0x1e4608a82eb0319 0xc0c18083610e49)) (q (w 0x205e2338424901f 0x207608a82eb0541 0x1264046c08d0935 0x208e19481de9043) (w 0x163a412c4bd0e75 0x1134386458f809a 0x209616888249057 0x208a03bc0770619)))) (q (q (q (w 0x16dc15f48238656 0x25c24d42bf8a52 0x117423a45b78932 0x211e23d848a9087) (w 0x208c207484f8976 0x214e23d85b69047 0x21660d981b50545 0x141242dc11d083d)) (q (w 0x15740a2486588f6 0x37423248738b26 0xb4424a4465859e 0x101c018840890f3) (w 0x52403886fa90fb 0xc0c42d487f8556 0x103a445c507060a 0x1262448c1070656))) (q (q (w 0x1eda449c4d30692 0x3417f489587e2 0x3a4149489f802e 0x229e11a81dc914b) (w 0x102a454c4d30941 0xd2c1b948b78652 0x1fce3f587f29177 0x186230ec61d0be5)) (q (w 0x16cc17e43998732 0x235e44e8618918f 0x1bea409c1a91025 0x96c10748db8556) (w 0xbf40f088dd8382 0x9e416885410522 0x1bec43f870f0a83 0x17444e85b300e2))))))))) (q (q (q (q (q (q (q (q (w 0x216c2f9855f0292 0x47418183050a0e 0x22742d9854090ff 0x17cc2af814900ba) (w 0x141c181830510b6 0xbe22a0c70f023a 0xd2c0c2468f8d1e 0x238615786fa91bf)) (q (w 0x238e2128057084d 0x21bc20148e587e2 0x21be180830501ca 0x87a28ac5150901) (w 0xfdc00948e783da 0x614214842b0762 0x23a6026805506ea 0x1c3a475c0550851))) (q (q (w 0xabc15686fb10f2 0x1bec155854091db 0x17ac30886fd094a 0x1cd4476867710b6) (w 0x1d0428383050606 0x23be22287288dfb 0x2082478c4cb03b9 0x1b40a448f389f6)) (q (w 0xaac2a0867691eb 0xd3c4734541855e 0x13e613c84f891cf 0x227a47bc3f50811) (w 0x12ca44fc7390026 0x11ec24748f98472 0x220e16a888291f7 0xf5613883d509c5)))) (q (q (q (w 0x138a47ec3f711c5 0x9b437d48ff84da 0x31c2c782fe9203 0x208c2038377005e) (w 0x211c4198235072e 0x15043948329106a 0x11ec3a08739088a 0xa422a0c7310dfa)) (q (w 0x12a447046fd85a2 0xf4443f880f0cee 0x17bc2e485410e4a 0x173239cc7310e82) (w 0x203e254880f118e 0xabc38786fb05a2 0xabc4808725055a 0xf443a0888b0cee))) (q (q (w 0x1ce42a087310e4a 0x21f406082fe8a83 0x115c21388e3119e 0x237239cc3f108ea) (w 0x109417e8291012e 0x1c3c28f827905a2 0x1bec39a82ab10a6 0xd8c44c84a300ba)) (q (w 0x16cc44e882706c2 0xfc439c86090c02 0xc0418184450e52 0x1cc42a0872d0e4a) (w 0x1bec136880e812f 0xab438782d1055e 0x25e39280970cee 0x23bc1f88329080d))))) (q (q (q (q (w 0x25c2a0872d0e62 0xbfc23388fc8e73 0x1a5c19180f7113e 0x1134467840710fa) (w 0x21bc39483f1068e 0x1ce439a88ed0cee 0x25c2a0872d0e62 0x1c3c0b488da812f)) (q (w 0x1cd44768677012e 0x150439687310e72 0x1b5423d8168812f 0x1d437d86770562) (w 0xd2c1ba8087010a 0xf5c1e886590e4a 0x1cb439880970786 0x23a424e40758a82))) (q (q (w 0x1d0204bc34b0daa 0x11ec04b407580ea 0x1d603a873c82d3 0xdd217fc32906dd) (w 0xfdc21345418692 0x123c453848a8cb3 0x123a37dc4ff0cef 0xbe2394c47b03ae)) (q (w 0x3943d6472d85a2 0x1ce63d882a68e6b 0x4c00680170ba1 0xbbc160473d8eb6) (w 0x109c1aa83c88583 0x10bc1bc43c98856 0xcc0ee43938726 0x16d61ed85b48067)))) (q (q (q (w 0x1d6e06d80eb0a6d 0x3400980170bb5 0x3040cd46878d0e 0x141c3d882a48337) (w 0x203e3ce87a1023a 0x1aee3c0800d0d75 0x146401085370725 0x205a3c0c2910526)) (q (w 0x4bc3f443f787ee 0x12462658490902f 0x1594093867903a1 0x15962c188a3099a) (w 0x19bc283802b0dc5 0x208e15586c9055a 0x1bc425e84a50905 0xa9c2cc86110dea))) (q (q (w 0x6cc371802b023a 0x11f40db81b1036a 0xaac36482ad0cde 0x1bf20dbc47d1046) (w 0x1e3a0d8c1b1036a 0x1b6a37ec59f10c6 0xcac1b94823888a 0x1f0e3e1814490df)) (q (w 0xa9a0ffc26d03fd 0x11ec399487f823a 0xbec3f088588e67 0x87442484e290b3) (w 0x133c36b84a907a2 0x6cc015885302d2 0x1b8c28386df0dd6 0xaac36486f104da)))))) (q (q (q (q (q (w 0x227e156866e9117 0x18b4271488b9116 0xf4425488590c76 0x1b5c03886f104da) (w 0xac4298169099e 0xab4364866f0dc6 0x104444586eb0556 0x21661cd83368dd7)) (q (w 0x6ce0da81b310fd 0x7fc2b887a1113e 0x1b7c15586c91116 0xa6420741b58dd6) (w 0x7fe194847b106a 0x1b220dbc1b70dce 0x6d60da84a90556 0x6d436b81b71045))) (q (q (w 0x6d637886e30dea 0x126c0dbc3b906ad 0x1b343e881b08daf 0x16640d941b1836a) (w 0x18f437841b38362 0x1b3416882af0d92 0x6cc33785ab036a 0xe5c1bb41b38362)) (q (w 0x1b2622286e28cdf 0x11520d9c1b30de9 0x141c0d94455871e 0x4d443e81ae8367) (w 0x1ab423788e5084e 0xb440d885ab0f12 0xfc40da86cd0dea 0x1bd20d7c1b30dbe)))) (q (q (q (w 0x6be0d786db0d92 0x16020d8c30708f1 0xe7c47c41b3860e 0xc1e2558392836b) (w 0x216a1c9c5070c29 0x129c32e44798a0e 0x185611287368b03 0xf8a32ec5070e71)) (q (w 0xde21f1c3e506f6 0x1ab621d83e58886 0x19ea364c0170fed 0xa52366c2531052) (w 0x6bc15f46db839e 0x1e843ce865c857f 0x1b7e3d784788cbb 0x121614a88d70909))) (q (q (w 0x1b8e0a287af0f1d 0x1e6a373c11d028d 0x44c20e46eb8ef2 0x15242fc84628de3) (w 0xc4c25f848088c7 0x6940b244bf89e6 0xa9a0b2c1a10346 0x141237ac1210502)) (q (w 0xf4c33347378a36 0x1354293473987a2 0x92e25a824a8ef3 0x8f611e824509c5) (w 0x10720f5c61103d5 0xd0a22fc11708be 0x9ec3cb479b8b82 0x1ebe08b81488f2f))))) (q (q (q (q (w 0x1342294c1af0a51 0x6bc29b44d1835e 0x1fde0d7888c8a6f 0x160a266c1af0999) (w 0x6bc2c24583835e 0x208e0d788a28b0b 0x84a296c1af0a59 0x6bc3144213835e)) (q (w 0x1f960d787e48c53 0x34a3dac1af0f69 0x6bc00240d3835e 0x1cfe0d7873e800b) (w 0x1e0231cc1af0c71 0x6bc3ad4781835e 0x6be0d785648eb7 0x1596266856d03d1))) (q (q (w 0x115622a85790bed 0x6222bcc4cd0b05 0x159a05ec0bb017a 0x138a0c4c1d1099a) (w 0x47437141d187a2 0x17de06f85678a0e 0x5c00680130bf5 0x14dc1bc47718ee2)) (q (w 0xbf417387b49053 0xcfc1b0485b85f2 0x72414a4361878a 0x8e411b817a90ff) (w 0x8e60dd878a846f 0xa4414980210311 0x7b41aa849c8313 0x116c22c85d28f17)))) (q (q (q (w 0xa943f087889117 0xb3c45247e185d6 0xcac080840e911b 0x141c08e82a4913f) (w 0x13c1ab48a384f2 0x174c2d18342914b 0x231e0728146914f 0x120a262c4c50fc9)) (q (w 0x47432e43998732 0x197629b879a8907 0x11e23cdc1c10919 0x122a46bc2a709ee) (w 0x1072019c48d0066 0x14c0b248db8242 0x59246ec00f00ae 0x596007805500a2))) (q (q (w 0xc2a470c05510bd 0x6ac0aa80fb01e2 0x23a617487e491c7 0x4a2476c7d505ed) (w 0x1c4102412989a2 0x23ae02c88ea91df 0xbf2310c5850c41 0x1ee445148f9851a)) (q (w 0x12dc25a88208f73 0xd6e1ad84dc896b 0x12de17d85f10f5d 0xa422f8c7c705f9) (w 0x20bc10247af8392 0xc5420147c785fa 0x9ee13d8290905f 0x18da011c0230e7d))))))) (q (q (q (q (q (q (w 0x15e231bc0e5062a 0x81239fc0210176 0xda247ec1c504ca 0x7943fb490180e2) (w 0x10f41e749039046 0xb2c28c490588ea 0x9a417b49078a1a 0xec46b490985aa)) (q (w 0x15a246bc11d007a 0xe4a485c1e90a5a 0x243622e81250f62 0x1332487c1270fed) (w 0x46c0a3491183ca 0x11c101491380c2 0x138a48ac343007a 0x14da1d2c3ab074a))) (q (q (w 0x11c1004917824e 0x246e28685189233 0x18ba48ec4dd0efd 0xd742dc450f8a1e) (w 0x107c0a383a9003e 0x100c1c8878f085e 0x734147401f87d2 0xb2448d435d859a)) (q (w 0x12c4257862e923f 0xcfc2be81b0895f 0x24842be850e9243 0x97c411450f867e) (w 0x10fc2e9425f84ce 0xb2c13d4921889e 0x10c415a858684f7 0x10c614e82f6856b)))) (q (q (q (w 0x8022c3c03d1231 0x161c20f80430072 0x161e090841e8403 0x882322c1210c89) (w 0x12d416e4221896a 0x20ce25a883285bb 0x4a006c4b50019 0x12d400b4013896a)) (q (w 0x25e25a8096802f 0x1b220b4c4b502d1 0x12d411c46c9896a 0x12d613f862e8473) (w 0x12d2317c12b0ba9 0x3430344b58a1a 0x248e13684e49233 0x118a492c2e90b05))) (q (q (w 0x1752176c7e505da 0x4c48c4927802e 0xbc41104919802e 0x13c627882909253) (w 0x249e0068013124d 0x24ae16282cd0b05 0x24b634080e50e31 0x16e2497c341083d)) (q (w 0xbc43bc450f8a1e 0x1de6093892e8b73 0x51202fc05f0291 0x11142178463022e) (w 0x3ec2fd4117889e 0x4c00c40f181e2 0xdc2497c00d002e 0x11c43b84371872e))))) (q (q (q (q (w 0x734148493188d6 0x9040f44933859a 0x24de37a8645126b 0x24e606b80e30a6d) (w 0x127249dc7f71241 0x189c27146d78dae 0x88428982c08c4f 0x100c45e87ac8583)) (q (w 0x218c00f451387d2 0x16642cf87cb0aba 0x24fe2228748927b 0x25062df812b0d81) (w 0x123c246839b0965 0xebc19d83769287 0x18b2361c6c306f6 0x24e41bc49458b66))) (q (q (w 0x37e06f8512928f 0x123c246803110b1 0x123e26184c48063 0xbea262c4450e31) (w 0x24e41e74859928a 0x1c7e38f81489293 0xbea4a5c06d04e2 0x135c293494d84c6)) (q (w 0x9de13b8478929f 0x20ca3ecc7d90291 0x11143914951866e 0x882081c2ab0206) (w 0x4bc31742838506 0x74c307820e8c5f 0x254e1a088288c1f 0x1e742ae87f5003d)))) (q (q (q (w 0x1dca00fc58b0b26 0xa4c44e864b0a72 0x45a275c4eb09ce 0x15743c784790752) (w 0x1e642c585930f3a 0x1db434084eb023a 0xa2c1f4892d0e62 0x1114157810305a2)) (q (w 0x1f441ae87e4822f 0xe441d482e705d2 0x14c42b387a70aae 0x1d0408e87350a26) (w 0x40c072843b0efa 0x45c3ba82af0d16 0x47400f41178a0e 0xabc49686810526))) (q (q (w 0x11f4145850704f2 0x1d408182d1022e 0x13ae0f082a686bb 0x143a1aec44506b9) (w 0x226c1738443004a 0x7c3d3845b0aaa 0x1cd428985310876 0x1a2c072811d0dc6)) (q (w 0x1d042838279055e 0x45c23e835d0eea 0x1f9200fc10307d2 0x213a012c44f087e) (w 0x17c2081c4dd0622 0xd76036811784e2 0x1e9a287c2790725 0x15ac445451385d6)))))) (q (q (q (q (q (w 0x117437e83928a63 0x150c17b45f1824a 0x1b8e1e784748a87 0x1bf62c1826309c9) (w 0x15e617382e90af1 0x2492398c75b0d59 0xb0c0bd473585ce 0x1e9e17287a6909f)) (q (w 0x812440c8810839 0xd0429e45758aea 0xf4c2ca492583ca 0x24b603788968b2b) (w 0x22020dbc1b70da9 0x12724aac12703ca 0x135424d495780aa 0x1ca6196872892b3))) (q (q (w 0x5c00680130b9d 0x88411c89588b9f 0x256609f82b08473 0x12324adc00703b9) (w 0x24a24aec0330456 0x93c13a42ef85de 0x215a494c0b90166 0xba40f188690a76)) (q (w 0x15cc2f5820092bf 0x258603081488403 0x5624b1c007036d 0x222429a41598866) (w 0x1f4e3e982fc8867 0xff2444c1c30521 0x2492066c0cd086e 0x145c15a4437824e)))) (q (q (q (w 0x12fe25184be856b 0x191228bc5070de9 0xfb422f46458a0e 0xafe18082be88bf) (w 0xb02180c3030cb9 0x141c3bc42c185ba 0x1bd618188a68cbb 0x144a247c4ab091d)) (q (w 0x141c46b4513822a 0x229e00189368ef3 0x2552440c5071101 0x141c0d748d78a0e) (w 0x229e28388a6835f 0x1b522f8c5070be1 0x1c437349258616 0x11c426985b48dcf))) (q (q (w 0x188631083448b6b 0x67249bc2e90b09 0x24e41f2495582be 0x1c7e035871e87cb) (w 0x257c43489111255 0x10ce21982049223 0x253e23882f1129d 0x4943d887df05f5)) (q (w 0x17c62f8845d05d6 0x20823d8c07b02a9 0x16723efc47b09a6 0x203c2d4496585be) (w 0x1de40a4496785f6 0x25a63d0879d0ab2 0xc3a4b5c5a90b5a 0x25b60098017001a))))) (q (q (q (q (w 0x9f408988730529 0x9f621081448227 0x1a1a0f5c7d103d5 0xd92210c3490646) (w 0x189c23a4365867a 0xcd440188d08c4f 0x23c083817a9007 0x20d623d883490e7)) (q (w 0x234623d81d711a1 0xb1e16382d30b05 0x18a41f684bf0ba5 0x3dc40a496f883a) (w 0xa3c11282fc902b 0xbac3dc4971859a 0x25d62e586b092e7 0xe2c00980170611))) (q (q (w 0x254a4bbc335065e 0xda61b483670626 0x2582180c03d0601 0x70c0d749538236) (w 0x23e410249618392 0x157411d85b111f3 0x25e613681490ab6 0x20243a784a50e95)) (q (w 0xfcc1c5830a9013 0xd3c195832307ea 0xdd41bb84090692 0x163c0dd830c8717) (w 0xdb427f83f5093a 0xe2c204840f0052 0x1d413c89608717 0x5860b0801692c3)))) (q (q (q (w 0x25e603884a912f1 0x107420f845b0601 0x16cc2bd88f88603 0x226420b847491f3) (w 0x25e447c85cd0c12 0x12a403883d104da 0x6ec0df86d69133 0x152c07649798022)) (q (w 0x236a294c0750a52 0x25dc341454b87de 0x9b4138865491b7 0x25f604d80b292f7) (w 0x25fe1ca83b30025 0x1eba093c1270cf1 0x9e43d7467991da 0x26061f9840691db))) (q (q (w 0x9e409288770725 0x1e843ce890c90ef 0x260e1f98504921b 0x11921b3c4b906cd) (w 0x13ac24e446584f2 0xaa615486e68973 0x1da17ac26d05e9 0x227c204815507ea)) (q (w 0x4bc095830880ef 0x1de44f8077081e 0x10624c2c1090cd5 0x9d2181c303060a) (w 0x9a439a4275845a 0x245a182c2fd05f2 0xbf248bc3030a96 0x2532169c2d304ca)))))))) (q (q (q (q (q (q (q (w 0x15f418282c705d2 0x253619f896e858f 0x2472090c121121d 0x12e2256c4ab095a) (w 0x150225cc33d082e 0x24ac18243db87b6 0x112c16345418afa 0x112e2d2856c858f)) (q (w 0xf7c1cb83950915 0x83c09084ea87bf 0x40437d44eb9046 0x22ae1f988aa921f) (w 0x18a2378c3ef0de1 0x253420d491d8242 0x226644c88b2929b 0xf4c037857508e9))) (q (q (w 0x11fc29a457584d6 0x172411d83d104da 0x1f543d7447f85be 0xa42167c2cf05fa) (w 0x15a40e7852d058a 0x7a649981e90aca 0x12b63bf83d10959 0xc5424284f70fe1)) (q (w 0x1eca3eac1c9094e 0x184439547b3862a 0x1dac17a86c68e57 0xbd638686ab0f0e) (w 0x1a54391844d0e31 0x78c48148b3855a 0x136426d83ac9207 0xfc02284610406)))) (q (q (q (w 0x123c3fb85f90072 0x922022c8230a5a 0xe401f820309b2 0xa8428380450252) (w 0x59c29989030546 0x16bc03a865f0882 0x21143d485a90f42 0xa440e381c30b5a)) (q (w 0x1f4413c829301b2 0xe613682f70b56 0x139c286890310ad 0x1d406c8039007f) (w 0x70c14985a90f42 0x1f4413c8291038e 0x1a8413682f70b56 0xbdc2d587a90e22))) (q (q (w 0x4fc3ba860d04da 0x92441140399166 0x1e0429983ab1206 0xa440e387f70386) (w 0x48c0c3818104f2 0x70c0e3811f007e 0x1163d082790522 0x174c49084410a51)) (q (w 0x160a094c0750fee 0x26604c817f0a66 0x4a404c81670315 0xfc32f84c3008a) (w 0x1d4091811f099a 0x16a43d085630b5e 0x71c0e182930f52 0x16ac3e882790522))))) (q (q (q (q (w 0xada022c26d05ee 0xa8401f890302ae 0x71c350804501b2 0xa4414987110386) (w 0x1f443d480390eea 0xbdc2d485ab0f42 0x183409f807504da 0x1c143b988b304f2)) (q (w 0x16ac1694039855e 0xa4426687d10e6a 0x141c13c8961024e 0xba417380d901ce) (w 0x1e842d482fc807f 0x1d5444a8761007e 0x1afc3b7807501d2 0x9b4418826d05d6))) (q (q (w 0x22cc13c860d0ee6 0xabc01c87050d42 0x103c48784068073 0x233c1c9869e807f) (w 0x21d42d480d10f42 0x113434682eb0f12 0x266306804584f2 0x1d4406cc4a903a1)) (q (w 0xb7c4298169099e 0xbd413687890b5e 0x26438687870d8e 0xe415788b30c1a) (w 0x39e13682ce8133 0x1c343be86ab0f0e 0x9e43068099008a 0x11601c88b3055e)))) (q (q (q (w 0x26622684450d39 0x21d208fc0450072 0x1b1c3af82eb01d2 0x1834022811f0d56) (w 0x12da022c8b304f2 0x129426f411f85d6 0x18e41534129897a 0x9e406a80e11206)) (q (w 0x22140e687c482af 0x218424c416785b2 0xc5c3f7417f8936 0x25142704181838e) (w 0x6f40df8504830f 0x123411980328317 0x52400e81448467 0x99416a87c6803b))) (q (q (w 0x193400e85368493 0x16a42d687a10ab2 0x524053847484cb 0x47440785550bfa) (w 0xa8e2248378814f 0x9842c280a708b6 0xbe417d82d50592 0xec41440a7887a)) (q (w 0x116c00e81490892 0x203c2ac864d0542 0x29c2d485ad0f42 0x29e08e8507087a) (w 0x2222130c63f0efd 0xc3421242b785b2 0x1eac00c42cf8616 0xb4e222844d0ba2)))))) (q (q (q (q (q (w 0x20ba17ac02b0e05 0x127218bc7d509e6 0xd2c1c9c1bb037e 0x119c48c43ad8dc2) (w 0x250c374444188da 0x6fc0dc821710f2 0xabc2de86f70de6 0xbda230c2ad0c0e)) (q (w 0x1184338446d85a2 0x1186008800b002a 0x123e0df81b90919 0xb8a25bc311081d) (w 0x74226cc1bf0372 0x136425944db90b2 0x1b443f244d9891a 0x6fc0dd849a8a67))) (q (q (w 0x25e41f887368bf3 0x1bdc22285d10bf2 0x4400581bd002a 0x13622fcc359037e) (w 0x85e0df81b9042e 0x1e7a26cc0e5062d 0x72c136831f0c86 0x1b4c0dc81bd00ce)) (q (w 0x5410b85bf0dda 0x1b2a0e5c0110016 0x14620e5c1cb0556 0x73c0f8828f0c6a) (w 0x72c30380e105a2 0x2c00a82170b7e 0x54c36d41cb8022 0x54e0e787d10c22)))) (q (q (q (w 0x1bda0e5c1cb0ded 0x5424785bf097a 0x73e25d80110016 0x231410741cb8396) (w 0x208c12d855f0c72 0x21ec17482e70c96 0x6e43fd851902ce 0x9e437686d30376)) (q (w 0x83c043860a82cf 0x2c00a825b04e2 0x7c60dd81b90022 0xa9c0a4803b03d1) (w 0x16b43d087d10ab2 0xbf406a85a90b56 0x1ee417481f10afe 0x62c1f886e1023a))) (q (q (w 0x17440b3850909ce 0xaac3038279088a 0x1bb4369831f0d96 0x16fc0e786f70396) (w 0x2c2fc86d9042e 0x1b720b3c0150022 0x1b3c14d80f9088a 0x59c16182d105ae)) (q (w 0x440dc81bd0dee 0x9b40f886ca81f3 0x11820b3c5f90db2 0x230c20f40f981f2) (w 0x141c19e82d107ce 0x127437b8737023a 0x6ec0de85b7075a 0x181c0b38461037e))))) (q (q (q (q (w 0x442fc86d90556 0x1ba20b3c0150016 0x59c2de84a5042e 0x3e4008800b002a) (w 0x13643f6889a8017 0x2c37240158392 0x3e601d81468017 0xc140b3c2d50e69)) (q (w 0x9e4168868e8317 0x113422285288373 0x10401080bd0377 0xa84428813f10ea) (w 0x1f443d0813904f2 0x16a42b1818d0b56 0x43c35782d105f2 0x63641986ea817b))) (q (q (w 0x17543b8830905a5 0x2c1be83890706 0x115c23780bc837b 0x6f430384250852) (w 0x17543b8830d0616 0x2c1be83890706 0x1abc23782ce817b 0x2f605e800b05d6)) (q (w 0x6f606b80e30999 0x20ca0e5c071118d 0x16fa0e7c309061e 0xc3c2ea883310f2) (w 0x7a6005837d0612 0x112421e845b0fc9 0xb640e684f083e3 0xc242034217910a)))) (q (q (q (w 0x45a169c00b061a 0x176c30580e505a2 0xdcc02e8089010e 0x16f416985d10baa) (w 0x173c185830903d2 0x2c1be83830712 0x22415586068113 0x226005830f124a)) (q (w 0xc2c08bc30f0da9 0x20ba0f4c00b0556 0xfa437382d3917a 0x21e400f85bc875b) (w 0x2f42ec85d50b4e 0x2c1c4837d0706 0x2c1be81ce891f 0x73c24785be839f))) (q (q (w 0x20920e7c1e90c0e 0x18443d482df06b6 0xa9c29e85990b3a 0x133c15785db023a) (w 0x78424c850704f2 0x2f42ec830b0dae 0x181c1ac83890706 0x12f404484a303d2)) (q (w 0xc241be88330b7e 0xd6e2ea830f0016 0xf44153896509b9 0x133c2ed8771023a) (w 0x1b5c0f08499055e 0x20cc2df84a3097a 0xc2c184830f0baa 0xdf41c180bd0bb2))))))) (q (q (q (q (q (q (w 0x2241ac800b0712 0xd6e1ad84e909ee 0x7ac2ed85570dcd 0x73c2e880d101fe) (w 0xe0c05e85d90952 0x224005838906fa 0xd6c2de81e90c0e 0x125416d892f081a)) (q (w 0x73c2e8830d0612 0x2c1c4837d0706 0xd6c2de81e90c0e 0xc24187818d097a) (w 0x2c1c4838306fa 0x13bc20f40898baa 0x8c0a5418d89ce 0x14444c140238292))) (q (q (w 0x7a61f684b4839f 0x120f5c0d509a1 0xd6e03a86451146 0xdf635d800d0111) (w 0x11d411f82e703e1 0x152a0f8c2fd05f2 0x44a1c1c8a70a62 0x812089c0d50392)) (q (w 0x1c43b343898a5e 0xaa613c82a887db 0xac2206c3290df5 0x22b40a4448f8516) (w 0x22da25ac11d10a2 0xb4410d440d881a 0x1366136846c89a3 0xf1622d83c50701)))) (q (q (q (w 0x1092278c0d50ac9 0x5221dec499077a 0x1b52294c0630086 0x14bc46c453192ae) (w 0xea437a452f80e2 0x15fe1f9840a8a7b 0x138c261888b07b1 0x187c2ee834509be)) (q (w 0xea448a85a50b46 0x145c120841f03ee 0x141ad86f107de 0x7de0338061023a) (w 0x107420f83a51229 0x46c02f827286b7 0x160c29684cd0b12 0x17e17e82f9047e))) (q (q (w 0x46e0b982bb02f5 0x1f9a11fc4ed0a29 0x894147427387ea 0x23409e4227844e) (w 0x163420d408d88f6 0xa3e08e879d0906 0xffc22680fd0811 0x12cc10a817e8577)) (q (w 0x1d0c1ab848d0772 0x14c402b8833065a 0x5521d2c00908f6 0x95c05143d981f6) (w 0x4cc096860684af 0x14c402b86068837 0xabc20484ff07ea 0x1456269849e8907))))) (q (q (q (q (w 0xd5a2c4c87d0905 0x14c42db83b9113e 0x1c642c484ff07e2 0x120e2418007055e) (w 0xf2409b8135059d 0x4de1e888fe826b 0x7f420085290045 0x19d403889010296)) (q (w 0x9b41e884a90e1e 0x18b42bd855f0df2 0x248a200c625104e 0x48444543b7876e) (w 0x163613f89028b13 0x1696254826709c9 0x31421384350a09 0x11ec1f884090182))) (q (q (w 0xd5420d8428886b 0x95a20dc607021a 0x18c3fb4257877e 0xd2c1fb43bf80d2) (w 0x169e09886588853 0x10922e7c48302a9 0x8c48045dd87e2 0x248a011c07112a6)) (q (w 0x25f22fcc4a5097a 0x11ec3c5460b80e6 0x1a5407e87e88c1b 0x3fc079841a8c3f) (w 0x4061f884090202 0x239446480c10615 0xe9c3f240c18bba 0x1e4440e84750486)))) (q (q (q (w 0x157c2b187a10c12 0x51416a82c90aaa 0x233c21e80d10f86 0x115c38e870f0e46) (w 0x45438c8441071a 0x1acc17581010cea 0x98c299410188de 0x30606088ce8487)) (q (w 0x4041d3c3f110fa 0x1ea439d41018d9e 0x1374311841b8c22 0xf52220c4bd0946) (w 0xe7419b43d58946 0x21744174533805a 0x18443e58315097a 0x9141e387e48ac7))) (q (q (w 0x9b410e890109be 0x1c34157868a8c6b 0x12741b688fa8c7f 0xdb623d820b041a) (w 0xafa0f5c0e103d5 0x121215fc4030722 0x2242eb439189e6 0x2e00586f2890b)) (q (w 0x12422ebc8cb0c79 0x73c009449183b2 0x41424241cf89a6 0x172c10140f581ea) (w 0x4dc3ba41058d9a 0x4de3c3870d0ea2 0x23ea245c9770915 0x11ec4bb848b11e2)))))) (q (q (q (q (q (w 0xe7c1ce88468c87 0xc941b88846873f 0xdc623d858f069e 0xdca326c3bb03b9) (w 0x24d2338c30b0612 0xa82225c3430896 0x18e43fb80ef01f2 0x24d415340f98a9a)) (q (w 0x38c3fb454d854a 0xa8234ec92101ae 0x14761f4811d0a3a 0x152a234c4690b4d) (w 0xfcc2f0454b8a0e 0x49e28381268b4f 0x112a1dec3510779 0x141c48b444b808e))) (q (q (w 0xf1619f83c48bc3 0x1c7a314c3030c51 0xe3c22a46af84d6 0x6060758180871f) (w 0x11fa20ac4150971 0xc0c4a64455894e 0x2cc12780a28607 0x1ca433840a38172)) (q (w 0x8dc08d40b391ce 0x46449c4237836a 0x5120a5c14b0292 0x1a4031863901a6) (w 0x11142e983790296 0xd2069c4430876 0xe5408d817b0462 0x52e25e8486806b)))) (q (q (q (w 0x23da118c2db0f79 0x904176424f81ee 0x228c153841d0752 0x9e43d0879d08f2) (w 0x14f223fc11d0a0e 0x11e420e844f087e 0x15543d0879d024e 0x9e408e850707d2)) (q (w 0xd0c2d18920890f 0x1e7423c841d0752 0x244c28383e90e4a 0x4743a68751090e) (w 0x24f428b434381ca 0x226c43f82bf03ea 0x19c1a1858b0bbe 0x3942438913028e))) (q (q (w 0xfa4392874d04f2 0xafe3a8811d0a0e 0x141c23c853d0839 0x13541604343823a) (w 0x107422d844a890f 0x107608e850708f2 0x1ed442d816705f5 0x16cc4a987ad037a)) (q (w 0x38c0a341678abe 0x13a416941bd80ce 0x11ac0d289548897 0xa3c20a84788973) (w 0xedc2c0428f8f3a 0x14f62f28204876f 0xa821ecc08107b1 0xa3a10ec21d0a76))))) (q (q (q (w 0x1df449e855508f6 0x9e400a80e50396 0x47428387410f06 0x13d43f8428f87d2) (w 0x56c2ea44f58fde 0x14ee0d283d9033a 0x1a2c08785210452 0x1dd41f48479083e)) (q (w 0x148429d45df8a0e 0x1796087811d0d16 0xcb41dd839f0069 0x5443178035874a) (w 0x694156853b029a 0x5144a983e4874b 0xe921f2c45908b6 0x17941f2868b0a42))) (q (q (w 0x16cc2af82c70d56 0x1b5419e85df0be6 0x11ec20887410f06 0x214c22c845b0f0e) (w 0x206229dc70d0eea 0x14aa2f2c3270a42 0x111c0fd86ab05ca 0x1442f2868b023a)) (w 0x249c298849d03c2 0x14ec2c78371069e 0x11ec3ef870d04da 0x111e3ba88530f0e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,207993875794555023565875363844),(5,163),(6,119860593524869),(9,119860593524871),(10,3726625148993387438105),(11,119860593524883),(12,702641815212294172),(14,153933305790469),(15,92915846799445),(17,3657703346091702369128468629209109755485978649),(18,309517049491862665987245850668),(21,8412530502476195242009),(24,8449626715836416032917),(25,8707894651362471149736),(26,2553726640338345316851449023905792324740907141),(28,10470236256),(31,8449568160243825049753),(34,10604478617),(47,29233155003409967067571155160699942528771351003140),(58,67),(59,64382716215267746028658836),(63,112713431916677),(68,80273342496881),(70,1949925),(75,124259243991208),(76,116558702551137),(80,131401304367238),(81,515045321926098099812703469702),(83,309517049934625056153189687313),(89,8449514102203681489032),(94,968354193227153521),(95,124824616366432827151122451),(96,999917329071751300),(101,12081062043),(102,117661972979867),(105,693278462113083940770471755801),(108,111225344864155832655675433),(111,391859901389053977),(115,4169419053361137000477),(120,707149264137011296),(122,99516339626118),(124,540419911934569628368545215825744027074564),(126,689132662241525788),(128,118211795648564),(129,111229624522298881059979333),(130,89467890033738357926076454),(137,3726634145196720463891),(139,891805094995083396),(141,6641602573642813833356),(143,391839557940879368),(144,1787976885251268612),(147,1396163716596441095),(148,111225787599531549271654441),(154,999917325649174660),(155,13577704450543003222120),(157,117658348617879),(158,15973785798),(165,107599010140682713744048164),(169,126034501659974902866935813),(171,540419908648873741938555594438191997984789),(172,10404391531424638009371),(176,9224371949235441213587),(178,549711270910478348705445650567),(179,8782592875430738974736639282454553),(180,125908511432872),(191,130857051734184),(192,25692699261630871540932613),(194,112713432350856),(195,11843318662559812943920),(196,51177306242105847302383458256748167174),(197,14906410432165137170495),(198,1540298698364862486),(200,62870636590030026458628232),(205,8191075032088595030158),(215,3456759802112935745219127364654724322785640452),(216,27112800355),(217,27381235811),(218,1941645),(219,8818561598410118725766),(220,563014828768534550),(221,37782510639405398499573764),(222,10330559509787341668357),(229,84627943648308485461057558),(231,8818561597860631429255),(232,111225344864159682557190192),(238,810742502202318980),(239,1026915284316102788),(244,124826203092707527883415611),(245,14499438108649850052614),(248,58492522495126516876928237622786490412),(251,83235006773143131919107075359772131980030263201624211031635304854471040958473),(253,34088081997846),(254,89464347903039054343880729),(255,125908377215157),(256,1030001779834429645858621652999),(259,86869740806167),(260,37783433354932895502188564),(265,1806001728584532012),(267,114859316620751259287593005),(269,279256165802983460),(270,279796514062316369574277357590),(271,15369552038),(272,102266259734690),(275,1387137825576951828),(276,85770229260373),(280,11363757328498918924313),(281,8707894651362471116941),(283,1067452078472011924),(284,1017915781911224482),(285,3481897),(286,13577312602188096593959),(287,107599010185720359486521405),(289,33615797797734080989287648863071428972138501382188),(292,4612154417530397818888),(293,131404123177122),(295,14295474323),(297,900799093062967305),(299,131402243891334),(302,963857187447447575),(303,14610330271413866733609),(304,202317321011248),(306,1012731972786194011916152782854),(311,4169450589554852831249),(313,14295670931),(314,103915728519336),(315,257517825333530544712202788872),(317,1387177408666705956),(318,3468379737509561810964),(321,815249950523097250),(324,102266662445202),(327,37479910524368433935884313),(336,170428463366166),(337,123315045764145496063590466),(340,26296830039966268799524884),(346,27381424189),(347,11363757328498919055401),(349,7859258815443045720116),(351,60449501097045838499487769),(352,6678505075586893078685),(355,792315781208194131483163115549),(359,8191322731717166416004),(361,10367525079721880133652),(366,851279847053607069),(367,3481969),(368,175925887311889),(369,125909249663140),(374,17614218290707897049534109230584676396),(375,105014904504479),(378,68916667739741308687400985),(383,1031441426616492230),(384,56826890384325049247278468474989518852),(385,484618917385840316845448570179328858570756),(386,1819630178902294588),(387,1837528577726857282),(388,887298196832829572),(389,896305396087570564),(390,950348591616016516),(391,124804368744580),(395,102762421292392473237463060),(399,309519165886913842518499491881),(400,1468220762757849094),(403,927852037445648520),(411,954875284611965060),(412,1026932878649892996),(413,1026937276964839556),(417,6936846554941240829743176165302278),(418,201218077605934),(419,118211594543305),(422,106397573658627413702680644),(427,963883583378350214),(429,33618351529817106149593891118894080026002034335766),(430,4169292956418183430161),(432,99135754568063921825587268),(434,12101960436988187844616),(435,31435023117833409453539336),(436,29961965646353279914391515904291907012083186728964),(438,125907571646601),(440,125907840344199),(444,15053020595190753755202),(446,981897982155833478),(448,3579091736498750930966),(449,56830784658968174969098913277312040979),(451,7674552683927042113669),(452,31433842382078812268707848),(453,117111948648596),(455,307041169597786376019986890780),(456,257522056610770156716539805716),(457,1622179),(460,267426484283635801780595769380),(463,15369609357),(464,1261048029516054535),(466,311735538517396028455349668510958575730812),(467,122060220833954),(470,30528587061584315375886356),(475,2292179711696922335178619168825369),(477,936859236566245509),(478,124259244064975),(479,14647043593583743614985),(482,436896997912944662),(484,999917325649100932),(487,123314603042287727034376258),(490,13577312605488040976401),(492,7416311779893550694533),(493,113812943544456),(495,1031448573509222600),(497,14027391120),(498,46525130028079125448394117372201607190),(502,29319919473868719998050326),(507,14698602694),(510,981902380739747986),(512,7484654852942101866308421556797468),(518,69218862391235412944388228),(522,11437999191448349106226),(525,126035128867289459990233148),(526,6936824271113654815703373757866009),(528,65894316387305630020599832),(532,14698602697),(536,1441184869328936983),(537,2292169806059954773563903186337800),(538,1031444725621235859),(539,3210102804130436554759),(544,309519166034487785762796896316),(547,4645221505368396493710375042867285),(549,10367606153311467151380),(554,128452537753131901748846600),(559,12618104421206980812825),(560,1335320),(561,262472306053458110236139733022),(562,29139004497942),(564,120410952949913),(566,1441220604396478512),(572,1540278906820018201),(575,562164084371668669231604741025379803037721),(577,7859123707455969853492),(578,9798992004),(579,8818358913334592659613),(580,881445952805698026144964837385),(581,8707894651365021622478),(583,11275534389),(584,8449626711987857039533),(586,4612194980714644938793),(598,1657383493724545097),(599,1860051524471373874),(601,15906472108),(602,3210003713942578470920),(603,14295400517),(604,8080529675635695755414),(607,13134590742770001485897),(610,98964435804212),(614,1823994134176776196),(616,562984041838952484),(620,11806479219254102499369),(621,34156213156237182746738736),(629,231985618279807768217196403420074124557703878189350916),(632,1338770269389297339037920937426948),(634,257522056684620191652699734036),(636,15385134061506068627509),(647,170430141210655),(649,531471488830922777),(650,13893157030),(651,170430141087763),(654,35666521794944841510338585),(660,1261048030455603207),(662,1769972931565568044),(663,30528070408617471045214230),(664,124258102870167),(665,116561655931021),(666,99136086640987943144554504),(667,1842008532686258180),(668,14020088513050473963580),(670,89465823872279318429466632),(671,3481957),(672,6490650879657268016648745268977710),(673,34156139369251541321482288),(674,8080520668986331078804),(675,3481873),(676,14499618272979467206722),(677,188022797295635),(678,93702598237101348761026566),(680,3350805),(681,117111747322004),(684,3449113),(686,3514649),(687,3547417),(688,3318043),(689,1032479775865302696978226421780),(690,19948973304261589440970756),(691,423386199433093140),(693,3252519),(695,3350823),(698,31435650401709158094372881),(699,117112082473093),(700,32038969473756369778688004),(701,3547433),(702,14942340130748496445506),(703,120410819035284),(704,99135643833552435346219033),(705,1819512527466643500),(706,1842030525603495980),(707,12618104419007622332435),(708,262472608284899501994368229380),(710,262463237486290336104581316612),(711,15167725703),(714,99135754568056224505733137),(715,86868935499799),(717,3449143),(720,3547447),(721,3252551),(722,111225344855139287552073769),(723,9224371956382870790301),(729,3547457),(730,932355637073141905),(731,15973761121),(732,137453853073567),(734,756685010740740136),(735,1026900988382969956),(737,153940822007828),(739,114362699284615),(740,3481929),(741,9664077865),(743,64381941443005601943715892),(744,954843394345042004),(745,14610298737421724516418),(746,80273342496892),(747,4169234399177667166216),(748,981902380337037398),(749,684627416702812184),(750,122060220833990),(751,56829344865406558147681718356547379270),(752,15090976935049859096580),(754,39715189579098424387474470242570322056),(756,6494006103054195196039),(758,3449175),(760,436896998315393055),(763,423386199433125913),(764,13577366650332836921385),(765,80273342496864),(770,124258102853743),(771,810728206269186100),(773,62870046294220767264604295),(774,125908511170695),(775,8449626694393858932872),(776,3416421),(777,1026930674525446213),(778,114861087508177387602190381),(782,1544799547535278102),(783,445706474589445881745035919388),(784,4095654608808867905580),(787,34156213156237184156172336),(788,983027758704023976658423955460),(791,716156463525953660),(792,98966516506685),(793,109961766567999),(794,18481798364631823415385916500705326235227057442394514374598681),(795,126034243319974085320417305),(796,1787965337627713540),(797,130870057179804107303755784),(798,175929444237353),(799,8321826840),(800,7564011834922329342097),(801,567042432309113992829350510724),(802,170430141284371),(806,515043812097088248870411215001),(808,118211594469535),(809,117112082702469),(812,122060489285782),(813,963886876879233110),(814,1540278906820042759),(815,1711436586065690677),(823,1067465825119142024),(824,7416320781044350500996),(827,8449626707038980866180),(828,30527664611779644701933609),(835,981897982155882520),(839,531458844917121046),(840,53199119357155448965939336),(844,116556622069857),(846,309517049491862665985031053318),(851,14227873821),(854,15053020599039514230850),(855,279245718563242001),(858,936859236700397703),(859,689133764974657566),(865,8412670174545501552772),(868,981897982156251301),(874,124258102870150),(875,1017931176953036934),(877,11363649242107861958661),(879,1265559329550417945),(881,1010265461698437987236542365762),(883,10330568534579856220180),(885,1026940575633997924),(887,116011765661830),(890,32039854985043498058178566),(894,8195004637900328269428951198679084),(904,25502244924),(915,175930249445421),(917,1878059875465732132),(918,175930249560117),(919,122609975918622),(920,262472607915924082625100292102),(921,130857253396681),(922,222108462866476),(923,131406807842994),(924,79171347423305),(925,940942028867007175288410374204),(926,981901280825409620),(927,2150098843603384418180325745795078),(941,15089819494550180372486),(952,119860593524832),(956,12618969110132251762695),(962,309519165886913842518499336221),(964,21475328031),(965,124259243729031),(966,118211594076295),(967,12618104422856248696854),(969,3023205),(970,3468379737509561810952),(971,11363577188362718978073),(972,1387155418501259289),(973,129757741858853),(974,3383639),(976,3383607),(977,2547993),(978,4353710853711087190036),(979,7047187707645879590934),(980,3416445),(983,11363649245956354228265),(984,5903647236803349586053),(985,13134563722822712729673),(987,118211594150041),(988,391847256468660249),(989,959382182841196677),(991,1387154318519672857),(992,3121473),(994,1715904446934171684),(996,238045945315336),(997,3416405),(998,124259243991206),(999,3514721),(1000,3416373),(1001,436900846270644272),(1002,30528992889953937791459348),(1003,118211594494102),(1004,31435023117832309941911560),(1005,98966314582056),(1006,10268082216),(1007,1876175),(1008,531457744734248982),(1009,20871364656),(1010,262470492037476332793191841836),(1013,114362699792517),(1015,25692699239112873404039188),(1017,8412670175095459225798),(1018,3514709),(1019,1787965337157812228),(1020,725165861937872926),(1021,563017030878871612),(1022,10957834409676634619940),(1023,1004420928631373854),(1024,117654254436381),(1025,125909249728645),(1026,15385071003414905503812),(1027,14966898854),(1028,125357748199465),(1029,31433842382079911780335624),(1030,14227996769),(1032,270245118056062996),(1033,7416307274094698725521),(1034,7859159740101816459411),(1035,5866771764703707332743),(1037,1261037034399662085),(1039,125351037247573),(1040,1949922),(1041,1783483730447679532),(1043,3449161),(1045,92365486620701),(1046,175929444237329),(1047,12544240880419607224340),(1049,125909249654980),(1050,125908377215140),(1051,12080840745),(1052,14698586260),(1053,137454927200319),(1054,169328817643540),(1055,209460992057364),(1056,175930249445405),(1057,1585320400987488287),(1058,3449129),(1059,15839568068),(1060,3023145),(1061,702645113142911000),(1062,1860051520645808150),(1063,720662261975318589),(1064,169328817643556),(1065,15973785697),(1066,13134635782615975370788),(1067,1396180759832076326),(1071,95668787273862),(1073,3514711),(1074,137454323122354),(1075,1540282755446382662),(1076,10920981453922841731110),(1077,83569393967128),(1078,954846692275658776),(1079,959377234837176453),(1080,169333179719700),(1081,7859159740101682143365),(1082,279256165802983444),(1083,423386198426689567),(1084,563012082606710825),(1085,563017030878797872),(1086,14295908485),(1087,11363649242107862130708),(1088,3468379744108309430294),(1089,1711436586065731629),(1090,14020088513050473570349),(1091,3514697),(1093,119687567288493311217205314),(1094,1387155418031472669),(1095,99135643779503741924089881),(1096,117111478526085),(1097,15168299209),(1098,118211795476633),(1099,99136086609449551411879944),(1100,279803768539683866969412804633),(1101,1387155418031357977),(1102,3547445),(1103,117111478493317),(1104,125909248548901),(1105,1396163717401845785),(1106,963883583378350217),(1107,1396277518532935699),(1108,124258707095718),(1109,120410818732189),(1110,2531609),(1111,169876224376840),(1112,2695449),(1114,900799097895395409),(1116,756683907134595081),(1117,118210990473352),(1119,1265558230038773780),(1120,1396180761241239574),(1124,122060220833942),(1126,270242367599198216),(1127,14430150804),(1128,125908376952965),(1129,12618104419006816870422),(1130,1261048030589820950),(1131,3468379744108309454855),(1133,65894316409822525625499672),(1134,549711271242537766876087525511),(1135,118211258949768),(1136,95668787273879),(1137,492749102924242514252317917318),(1138,122060220833927),(1140,262470492037476332793527484460),(1141,118211594215559),(1142,1387164214594281513),(1143,89464347903039054343864345),(1145,2056430),(1146,1261048029516054545),(1148,130870057134768111030018056),(1149,15369535652),(1150,10920940921525658525704),(1151,13577312605488242360361),(1153,262463237744544753136515039236),(1154,1010265462141191375150966882370),(1155,1711436585125765173),(1156,1441220607819104301),(1157,32038674249289998237229062),(1158,227055661408287),(1160,402913930839503727278540315113504108593156),(1162,807226369961993509482862608425),(1165,1711436585125773371),(1166,983027758704023976658424315908),(1167,208915598770235),(1169,13577312604388730732585),(1171,119860593524860),(1172,62870489056614781230874760),(1173,1819512527668027438),(1174,99136086609449551411879953),(1176,122609238007904),(1179,1842030525939138604),(1180,15089819494548301324294),(1181,309517049491862665984561168388),(1183,109959552081992),(1184,68914417101837637952241694),(1185,125909249392804),(1187,2150158272886700134584116373004294),(1188,18777495616067495370447636007959568390),(1189,4169292957517695074321),(1191,137452846440607),(1192,8449626715836684763268),(1193,1261055727171215367),(1196,12080971801),(1197,810742502202318983),(1198,8707894651362471190696),(1199,4353940563682241404969),(1200,51509734987502575367690101888523583492),(1201,8818561598410118725765),(1203,423386197889777689),(1204,15534018544539980185607),(1205,1445703310819639303),(1206,124809201172684),(1208,1441321209106374676),(1209,391846156487090201),(1210,756691608480915486),(1211,1031444175731146949),(1213,92368641335345),(1215,1076480171736342663),(1216,14698586308),(1218,7859128210505706209304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562890,get4 s1562890 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562890 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2c0af85f70d55 0x127402885e50346 0xdc41a789270a62 0x1f7c3ba88530b1e) (w 0x10ec4a4452b88f6 0x4742b389530702 0x1a2c1d282288703 0x177c2f9855f0702)) (q (w 0x1e0c29586d5067a 0x1e1c23d84110e82 0x1c34223877510a6 0x1d443ba88530a42) (w 0x8a63ba88530a3e 0x1dd43c3826d0be1 0x12a41c0c2290d8e 0x1e1a1d2c70d0f0e))) (q (q (w 0x1c341d2877d094a 0x51c0fa889a874b 0x22042f9855f113a 0xfa408e80e50f1e) (w 0xcda0fac2790a0e 0x1b54114800706b2 0x219c3c7833d040e 0x111e23d850707fe)) (q (w 0x100c3ad83cf09b9 0x17ac2f787cb05be 0xe6c493842d088e 0x123426783110976) (w 0x1f7c429847b11f6 0x1e0c0e081c90efa 0xfa446b83a50e82 0x100e3ba870d04f2)))) (q (q (q (w 0x24440d982b509f1 0xa543ad80eb01b6 0x17ac2bd889d0522 0x141c3a087830be6) (w 0x1c3413c83e911ae 0x1e0c48841b38806 0x10c443442b58e82 0x21443e885ab04da)) (q (w 0x257c4954431856a 0x10c42b987d10522 0x1d043c180eb099a 0x21429e443184f2) (w 0x16441b9823b00ba 0x1fbc14a83110c26 0x10c613c847d0862 0x60419f85e10d59))) (q (q (w 0x81c218877d0452 0x219c3c7854b067a 0x7d434584030366 0xfa43a0878311ae) (w 0x141c1d2870d0eea 0x14cc0b841b384f2 0x694493883302be 0x3a41bc86ab071a)) (q (w 0xa5416180d10eb6 0xffc3a087830522 0x110c2c4841e81d3 0x162c3d0879d082a) (w 0x1b520b8c50707d2 0xcdc00381f586ae 0x70447d848d0736 0x604345817101d2))))) (q (q (q (q (w 0x8a41ac828f086e 0x1d043c187df08f6 0x1c341f483ff0822 0x1b1c22c845b04f2) (w 0x1cc2074c77508ba 0xad42b887a1024e 0x1ebc43f80eb01b6 0x9e428387410f06)) (q (w 0x3a43be877508b6 0xc5a0b8c70d0366 0x1bd42c341818e62 0x1fbc18e831b0a6e) (w 0x9e428383e90eb6 0x1fd410081810d5a 0x162c2c987d10f3a 0x3a43be81c902e2))) (q (q (w 0x1e0c0d9845b08b2 0x1c343ba83e90e82 0x1e1c3918507074a 0x18429b86e281d3) (w 0x18ec07180d70bfa 0x159c2f9879d0876 0x9b4283878f12ce 0x157c1f24171823a)) (q (w 0xc020c0c11d0be6 0x5140a488d501ae 0x47428383e9037a 0x5c4156868a81af) (w 0x3a41d287410f06 0x5c63ba870d0f0e 0x8ec2e485811229 0x60423c80d70ab6)))) (q (q (q (w 0x222c2d182ad0d16 0x110c0b8845b08e6 0xe941f487410f06 0x1e1c136877d01d2) (w 0x3a206bc7750e1a 0xd641c040e9855a 0x18b20b8c0d70e1a 0x1d4403881370f92)) (q (w 0x3a4345811d02e2 0x1dd406b8853099e 0x7a06bc3a50e1a 0x46a00fc0d70f06) (w 0x211c246853303a6 0x1752074c47b046e 0x22a209bc133025a 0xfcc20f8927067a))) (q (q (w 0x15220b8c3e709fe 0x10c19085bb087e 0x51c44783cd078e 0x171431184e503fa) (w 0x12f413685570ae6 0x1c418a84a70ac6 0x113c48d86348303 0x221c18a84a7097a)) (q (w 0x14fc32386110c46 0xa8a0d9c617087e 0x806482845b08b2 0x140c27f81cf0b6d) (w 0x113407e82bb0aa6 0x224412786070562 0x113434a871503e6 0x17429a42078e46)))))) (q (q (q (q (q (w 0x103c35983110c3e 0x1f3c07e84831086 0x18943158401104e 0x81c38983d109ca) (w 0x12f425281f3089a 0x40438b826d0e46 0x1ad2103c7190e2a 0x13143914229869e)) (q (w 0x6cc1648024851f 0x91425084770902 0x4a40f0833d099e 0x188c0fe88fd111e) (w 0x12f425285730b8a 0x81a012c07104da 0x40438a4129851e 0x4fc41b4101888a))) (q (q (w 0xb2413f868e8367 0x1f3c1328200840f 0x7ec2d881e7048b 0x141c08e826305f6) (w 0x47412285b083cf 0x111407c42458a0e 0x16842af8645003a 0x161416b82010c12)) (q (w 0x81c48482f91046 0x1c8c0f3811d0a0e 0x91207cc71d0e1e 0x3e42d485ad12d2) (w 0x474391870f0e3a 0x9fe08e896a81f3 0xec01e851d01dd 0x141c08e8149028a)))) (q (q (q (w 0x234a000c0010006 0x1e7415082a5008e 0x153c00085550f42 0xbe413182d70426) (w 0x81c13f890905f6 0xa92000c11d0a0e 0x141c3d0879d11a6 0x3be198840e807b)) (q (w 0x70410f836511f5 0x211410188ef03c2 0x124a101c071104e 0x6141b7820d072e) (w 0xc8c203420d864a 0x1c6408087228427 0x161413487268203 0x11141c180048547))) (q (q (w 0x740318449089a 0x15642cd81450292 0x474387871d0bda 0xad638c87230a0e) (w 0x16b40c584490af9 0xf1421e82b50577 0x1c740d980f9023a 0x1c5c38c87230e1e)) (q (w 0xc0215ac7210202 0x166c2f685651182 0x107428b42c98a0e 0x743bc82c907de) (w 0x3e408e82e90292 0x1c5c38c870f0366 0x17b415a87210202 0xa8a00ec59b0ab2))))) (q (q (q (q (w 0x80407c82e705d2 0x1c8400e85ad0c02 0x1c5c391870f0e3a 0xfa00ec7190202) (w 0x7433a8329055e 0x1c6c0948720807f 0x7433a87db007e 0x3e61478714807f)) (q (w 0x1f6c33a403f807e 0x6ac2e74101803a 0x195c226869501fa 0xa3c38a810100de) (w 0x1c8c02e803f0e26 0xfe00e86750e32 0x3f6452858f0da9 0x209c10288a10a69))) (q (q (w 0x36431686250af6 0x12a423d8853099e 0x1c6c136803f0e32 0x7433a87dd0252) (w 0x1c6c19480f8807f 0x7433a87dd0252 0x8d41cb864c81f3 0x40647d88471066)) (q (w 0x1c6c157847b01f2 0x7433a87dd0252 0x76390803f0e26 0xfe06680cb0a09) (w 0x133c47f82030c49 0x12a413683d110a6 0x3e626780d8819b 0x34a094c0fb0f61)))) (q (q (q (w 0x56c0b940d3869a 0x80e31c88d48367 0x2c411682ad0235 0x23c43981730326) (w 0x5f40aa88171282 0x2502058c1a501fe 0x1baa08dc17d025e 0xae4067419388e2)) (q (w 0x1bac11085bf07e6 0x66404f809d0136 0xaf411040cf8dd2 0x65c04e86eb0b4e) (w 0x24c04886e9013e 0x64e4558192832f 0x33c0cb8199833e 0x69c048808f02de))) (q (q (w 0x1ba4177809302da 0x2b41e040cf8122 0x96405783c0815b 0x65402b805509ae) (w 0x27440a85bf0026 0x24c04780cf034e 0x1cc058405582be 0x2b602780ac80af)) (q (w 0x2b402d83af016d 0x6841288255049a 0x16fc0af801300aa 0x24c0d3881502ea) (w 0x64c04e80cf011e 0x11c40cf40558126 0x154110815d05de 0x1bac04f80910dd2))))))) (q (q (q (q (q (q (w 0x24c0d380cf0a8a 0x24c0d3819880ab 0x3dc2df809b02d6 0x1ba4177808f00aa) (w 0x207c3b640558122 0x15602a809b8eae 0x69c0b980f70135 0x1e3204dc15b00aa)) (q (w 0xa042c640ad8266 0x1dac00f875e815f 0x33e2338658816f 0x12ca0adc9070fc9) (w 0x11ec47d848d065e 0x14c43c6415d83ba 0x1f0432f416b86aa 0x76c019416d88da))) (q (q (w 0x20cc2598337091a 0x8540f7835706f6 0x11ec0bf849b0932 0x5ce0c382fc82df) (w 0xf4425481030a69 0x40e23d85b7099e 0xca0bac47b1005 0xb7c08140338966)) (q (w 0xccc00641038b92 0x21cc40a808882ff 0x54c2e28534830f 0x128c034831901c2) (w 0x17fc23b880482a7 0x101c23a88210622 0xe9c1f884570a3e 0x189441380228327)))) (q (q (q (w 0x113422a89230ab6 0x12f4252802b07a2 0x222011c28b00e2 0x1732044c891049e) (w 0x1be037859511f2 0x1cea0cac4a5076d 0x178c3fa853f0c92 0x13dc2778208832f)) (q (w 0x65c417419985a2 0x65e25e84a3062a 0x1f3c23a84170bad 0x16c41e880711132) (w 0xb4431e874b0ec6 0x180c23a419f90f2 0x226422a8389082e 0x1d440e483d100e2))) (q (q (w 0x67c136877d0ed6 0xefc1e285d2833f 0x1a4a0a0c0d50282 0x22bc43f4205889a) (w 0x1f5427984f48413 0x8b622686a2842b 0x113434d86970045 0x1f5a011c22d1096)) (q (w 0x72410a424d89fe 0x170a10ac315094e 0x1de40a3425181a2 0x1e843ce855d0686) (w 0x162c2c9844f087e 0xfa408e80e50f32 0x251a0a3c01f05a2 0x65413b83c70682))))) (q (q (q (q (w 0x113c25e807500e2 0x7e00f83e9087e 0x65a12ac3370ced 0x39425e82d10332) (w 0x209c3e780d2832f 0x18b4312862b0abe 0x128c26e819980ea 0x87212cc3d1062a)) (q (w 0x42c158421d8e6a 0x39a140c89f081e 0x1cc186428f84f2 0x101a039c1550252) (w 0x1c42eb42a387e2 0xe0c1b442b585ae 0xc4c3d0879d0b92 0x5243ec85550ab6))) (q (q (w 0x141c03a83c5087a 0x23cc29342b9823a 0x5143d1854c857b 0x1d42be81410ada) (w 0x4741e282790a0e 0x3bc00642c980c6 0x1614100805e81df 0xa4438882fd044a)) (q (w 0x1ea42ae87cf0b52 0x16642cf87a10fa2 0x17e16880e101aa 0x6342c283070cbd) (w 0x116c3d4879d0e22 0x1e542ab8555044a 0x11c0a484b5119a 0x17c15385650076)))) (q (q (q (w 0xb443dc82e905ce 0x9e408e850700ea 0x1d4202fc0e101aa 0x83c0438479097e) (w 0x18443d0879d035e 0x116c22c86690afa 0x15540e0822504b6 0x1e5441683050aae)) (q (w 0x9fc0a484b5119a 0x7842b2803b008e 0x35413c811d00ea 0x7cc02f878301c2) (w 0xee3dc82e705d2 0x18c0d7c0890ea1 0x52418284cd006e 0x167c3d0855d0b52))) (q (q (w 0x141c03a803b054e 0x38406a8279023a 0x2dc06e86ab0f06 0x1e1c20881f300be) (w 0x2a201dc1f300be 0x1e842a382a70082 0x1cd42aa855b099a 0x1d4036894b11ea)) (q (w 0xdc0c3404187a2 0x1cd436384cd034e 0x1b63c1807505d6 0x6ba054c7e31145) (w 0xdc03686690082 0x1d43c18735099a 0x134c23882bc8083 0x2a4020878680db)))))) (q (q (q (q (q (w 0x2dc13c811d0a0e 0x69c32040418822 0x1e1c49382710cd2 0x5e2054c8ab00da) (w 0x25604a817b031e 0x19a40d3809f0d21 0x254493878704e2 0x2c45580a905de)) (q (w 0xe8c1c7409584b6 0x117443b884308be 0x52402e80950d8e 0x167c2ae88630f9e) (w 0xb3402082f31146 0x141c03a803b0586 0x35407280d1023a 0x104405b878301c2))) (q (q (w 0x3740f9805f0d56 0xe3445589268077 0x11643df857d0d56 0x11c13e847908b6) (w 0x14b403685690a9a 0x1e0c05b86c70e6a 0x1f4420881f300ea 0xa9c486879d0aae)) (q (w 0xba417282790a0e 0x15543d088a305ce 0x25c4438811d028a 0x155c2ae87d10b62) (w 0xee08e803b028a 0x8042c282e903cd 0x1f3c173804180ea 0x1d42d8827f048a)))) (q (q (q (w 0x256173820680bf 0x27e48685fd1085 0x2a601d82ab0039 0x1f4a06ec2af0d11) (w 0x2474411417984e2 0xba417382690042 0xbe417e82930522 0x17f42d9889d0f3a)) (q (w 0x141c03a84750c12 0x4820c3c3d104f2 0x134434788750042 0xb4413c850700ea) (w 0x1124445857d0e6a 0x116422d807504d2 0x154445380ec8243 0x15f418240ed8ade))) (q (q (w 0x1d422d84590892 0x3b20c7c2d10b66 0xa4401085a1089a 0xb4413c889d0526) (w 0x9a404384ea81db 0x19ec17482e704b6 0x1d40c382f905fa 0x16842d986850a0e)) (q (w 0xa4c14880210382 0x5e43278279113a 0xb4406e8685031e 0x10841ba41798152) (w 0x193c216808706ee 0xf441eb83cf0cf6 0x1d407681790786 0x19f434280dd03e6))))) (q (q (q (q (w 0x11cc20c40ed8152 0xcf4341853909de 0x21c1bb83750652 0xf441eb867b0c9e) (w 0x10e20bcc67d0786 0xfcc43280cb8196 0x122c28f851b03aa 0x11ec04687df091a)) (q (w 0x37425d84bd0d06 0x19b20c3c0a90cfa 0x25fc1ba418f9086 0x1e40f68373093e) (w 0x236a0d7c089069e 0xc4426784d30882 0x1a0c251848083ab 0x75618881d510a6))) (q (q (w 0x138419e81210831 0x16dc0f684cf093a 0x101c08384ff0bb6 0x6bc33d81d5081e) (w 0x61c32f84ed09de 0x1864316864b02f2 0x7416880ed0be6 0x1a1428382ab049e)) (q (w 0x37433e844d0cd6 0x22ac0c740dd8152 0x5e422680dd0cd6 0x3b42f986090c96) (w 0x141c155801d05a2 0x34446740dd8cfa 0xb4413c80ed90ea 0x4862378134820f)))) (q (q (q (w 0x48433682eb020d 0x19fc33e83f110fa 0x74157863f08c2 0x18fc06e81f30556) (w 0x1a0415781f30d12 0xfc0d140dd855e 0x4d6442815a820f 0x3720adc1250fc1)) (q (w 0x376157868110d6 0x16aa099c1330909 0xa820bcc63d0836 0x2be03a82a5015e) (w 0x59646e8165043d 0x4bc07f803f0339 0x3f607e81f5102e 0x68400381290141))) (q (q (w 0xfa094c1310242 0x61e1ec819d081a 0x54409580350ce1 0x11ec07e80f1030e) (w 0x4bc25c8770806b 0x4a407e803506e2 0xe428f851b0ff2 0x1db423d87df011a)) (q (w 0x1c1414582d1092a 0xd63b987750d7e 0xd401cc2ad0039 0x118406e82e505d6) (w 0x21e43ba40f18d02 0x7438287730eda 0x12a426f40fd855a 0x5a424687490976)))))))) (q (q (q (q (q (q (q (w 0x143c14887610382 0x16bc3d087d105be 0x11b416885a90b56 0x133c2908775006a) (w 0x9e407e847b011a 0x1dcc13682ad003a 0xc5420d40358e0a 0x118401a408d897a)) (q (w 0xd606e80f10d02 0x3c63ab888d0d45 0x1cfa07ec1330791 0xa4414982630086) (w 0xbdc4848857054a 0x1d42d985a1113a 0x240a021c2d104f2 0x143442b82a50176))) (q (q (w 0x4ce13c807509ce 0x21f407980ad0611 0x2b61f888cf0546 0x3ce23d82ad0201) (w 0x86414441018652 0xab4265895a830f 0x211c47d883303ea 0xf220c7c47b0fbe)) (q (w 0x257207ec0fd025a 0x4b649480b90996 0x6760e7837f0c85 0x10220d7c2190512) (w 0x19fc1f8844d130a 0x79e06e848e83ab 0x132c19b88ab0d0d 0xb040ec88fb091a)))) (q (q (q (w 0x19ac33684d309aa 0xf44003844d013e 0x19fc230867b036e 0xd4429847b01ba) (w 0x21b2103c1e7003a 0x79c00e820703fe 0x7041cc41e7806a 0x140423b81e10536)) (q (w 0xd2444984d3093e 0x7fc161831e83ff 0x4242a988390d0e 0x129413686850cfa) (w 0x7fe43c801d097a 0x7fa103c3490b69 0x1a0c01a8075088a 0x19aa0ffc0dd0ce6))) (q (q (w 0x1a0c0ff86850f0a 0x1d401a80dd0ce6 0x12f425b841a83ff 0x80416a8936844b) (w 0x9b403a831f05f6 0x16cc3d487cf123e 0x248c31686230c56 0x12f40ff867b07a2)) (q (w 0xd40f38683094a 0x19fc06e86730d0a 0x7fe222803483cf 0x182a0f3c1e70d11) (w 0x26c24242458352 0x27413a817a8137 0x3ec03d83870172 0x8b412281a90136))))) (q (q (q (q (w 0x3ee117895c813b 0x21415680b91252 0x37423d8853036e 0xd406e809d006a) (w 0x2160f382450352 0x11ec15681b50465 0x8b20bdc0dd013b 0xd4042817b00aa)) (q (w 0x61c0e7405583ce 0xcdc156815d010b 0x214c23d80dd11f6 0x9520bdc00f006a) (w 0x8640ec8289039e 0xd4429847b01ba 0xab40ee4187801e 0x3740bd8187045b))) (q (q (w 0x1354141873682f7 0x8b606e822c830f 0x2194292852302c9 0x764144848b07fa) (w 0x11ec11682190996 0xdec007803510a6 0x6dc0bd82e306fe 0x214c23d81e701ba)) (q (w 0x163c2e34165806a 0xc2409581a2845b 0x147c28d8521007e 0x11ec23088fb106a) (w 0x8ce156803510a6 0x58c23585210345 0x8d442383250d92 0xd2418581dd0256)))) (q (q (q (w 0x8b436a80a10466 0x118406e8165055a 0xd4429847b03ce 0x6dc19683ba8143) (w 0x11ec42980a1000e 0x2860f3803501ba 0xcac0b1c4450ead 0x20601a808106ee)) (q (w 0x62a0b2c1b71041 0x112422d85b30afa 0x136c313862d087a 0x5920d1c07501b2) (w 0x15405081e70102 0x1d5a040c00701ba 0x20427f84450aee 0xd402a80a103ce))) (q (q (w 0x11141c587568103 0x16ac3e8829301a2 0x7413c82d105c2 0xd406e8707055a) (w 0x13430281a283bb 0x12143bd8809009e 0x1024127815509fe 0x1ddc222875701fe)) (q (w 0x1c1c3a5844d0d46 0x1a8c0d2803501ba 0x7743a583d3089a 0x199413580810236) (w 0x37402a80a10e0e 0x1da02ac1e7006a 0x11143518757034a 0x1f4414980d1089a)))))) (q (q (q (q (q (w 0x9e416882e10b56 0x2941f182ad003a 0x374383803508c2 0x2c403d809a8103) (w 0x1134351816300ae 0x1540408665006a 0x144083405783ce 0x14c428f851b0a42)) (q (w 0xca41b5821f0daa 0xecc1ef80f3055a 0x15402b847b10a6 0x1560f3803501ba) (w 0x87c19381ab0bd1 0x15e23d858f069e 0x168417e850f12e9 0x584242407b8b66))) (q (q (w 0xcb401980fb00ae 0x147c28d80f3064a 0x27415680450fbe 0x214c23d81e701ba) (w 0x7044284033806a 0x12ec2d5848d0fa2 0x25ec45a84e105fa 0x1b142e585f080af)) (q (w 0x18b402b870b0eba 0x6ac04c407b80f6 0x190c168807b025a 0x214c26780dd003a) (w 0xdec1ef839f06fe 0x5ec156847b006a 0xcc0db80070b1e 0x214c23d81e701ba)))) (q (q (q (w 0x6e401c4033806a 0xcc36082eb024a 0xce0f3850700aa 0x18f202ac2ad03cd) (w 0x1d1c06c862d0b66 0xd43b18853099e 0x9b402a801d05a2 0x37401987030ed2)) (q (w 0x12e4228869e80f7 0xc9419685d90d6e 0x40429080f30ea6 0x3740f3807b0fbe) (w 0x1af401a876310a6 0x12ec0b6407b8066 0x70c3d0848d0266 0x21d42d481c1038e))) (q (q (w 0x9b417584d909a2 0x9e4168876900f6 0x1d8c23d8055003a 0x37401987030eca) (w 0x9e40e484d08067 0x1da443c803880ab 0xcc0f380dd0e06 0x208427f840880f7)) (q (w 0x9c41eb8173099e 0x32040c2d1006a 0x16f403f832b0afe 0x81c409812f0256) (w 0x7406e80810caa 0x3fc102407f855a 0x139413481f08103 0x8942d585ff0c46))))) (q (q (q (q (w 0x1fc37f83d10946 0x1c240ff87010102 0x37403a84bd10f2 0xb4403d8033006a) (w 0x1fe0f382ad003a 0xa92040c8550cbd 0xd84087857d0e6a 0x103c127831100e6)) (q (w 0x1134354843d0812 0x202404084c70992 0x141c23e80750e9e 0x1e840e4877f04f2) (w 0x164429f85c90b16 0x199c0d4889d0c96 0x23b43e885ab05c2 0x199c0d4807705a2))) (q (q (w 0x23b43e885ab05c2 0x1aa203bc75d05a2 0x1dc07f809b889a 0xcc03d84610eba) (w 0x7401a80dd0e16 0x11140f3807f055a 0xbac0dc4077806a 0x141c362859700ff)) (q (w 0x21e40ad86b0813b 0x141c13c82d1013a 0x27e1e8809e813b 0x1ec03b809d0071) (w 0xce01981e701ba 0x1de01984610241 0x25c1a584ff0ca1 0x19f203dc03301ba)))) (q (q (q (w 0x225434c409d83aa 0x3c2050c033006a 0x5cc2d584bd0fa2 0x6944bd88b505fa) (w 0x262052c2d10352 0x133c29080a50252 0xd406e84611042 0x13fc237889504f2)) (q (w 0x26600e80330f6e 0x16440d482df00ad 0xbc013829102aa 0x5fc26788fb0382) (w 0x10ac1a8809910a6 0x3743db846f09fe 0xcc0988469006a 0x1dc00e82d104f2))) (q (q (w 0x9e03d82ad0142 0xb7c26780d90d71 0x1b042d7885302d2 0xd416888790c7a) (w 0x374358826d0066 0x9e01386c50072 0x1044017c4450139 0x1de01380350066)) (q (w 0x16bc42982df01f1 0xb4443c863d0d06 0x1ec33d8077003a 0x19cc344866d04da) (w 0x9e01a80dd004e 0x95a03bc0dd0561 0x15c07e8387000e 0x133c28f804507be))))))) (q (q (q (q (q (q (w 0x11ec42981690fbe 0x16bc16f817d08c2 0x7403b82d105f2 0x9c175803501ba) (w 0x48c0dd40578066 0x21d426880210176 0x8613c82d105d6 0x14e422280ad0ead)) (q (w 0x15c01081b909ce 0xbe42d587a900ee 0xcc230801d05a2 0x8601a802705d6) (w 0xcc20882ad005d 0x1092010c021006a 0x25a017c4ff100e 0x5d434c4057849a))) (q (q (w 0x1184429851f01fa 0xcc0108689006a 0x1dec02a80388067 0x84344870b0066) (w 0x8606e802705d6 0x4c405140278efa 0x1aac04788e30356 0x24b4446805d0cd2)) (q (w 0xcf444e8827112e 0x1b543af862d0c4a 0x9e4003817509c6 0x3f41e884a904da) (w 0xf7c31f8787003a 0xab4267851f0ea2 0x11ec42981690fbe 0x118401a80dd004e)))) (q (q (q (w 0x3c04240278042 0x63c0b2815d065e 0xab405b810102ea 0x214c23d802101ba) (w 0x84013877d006a 0x1d7a013c0210d16 0x1d4406880ff042a 0x116c22c85408067)) (q (w 0x10cc2ba85af0626 0x1cc02e866908aa 0x129c3c1807502aa 0x141c4af826d0392) (w 0x1aac04f86c7034a 0x5c201cc27901ce 0x149c47082e50c3a 0xdec2698471129e))) (q (q (w 0xe4087862f01de 0x9e438684fd07ea 0x102404f86c70a0e 0x118405b876b1072) (w 0x39c35580330ea2 0xab400e82790f0e 0x37401080270e1a 0xcc4674039806a)) (q (w 0x9e43c380e70d56 0x9c38682ad003a 0x1ce01c80dd0042 0x19e40fd81e31255) (w 0x43c09886c705d6 0x133433481ab02aa 0x3ac037805d00ca 0xc5410a843301b6))))) (q (q (q (q (w 0xcc01c80730ebe 0x1e1c13680e70d56 0x7425382790392 0x1c3415687830ea2) (w 0x8406e803500ea 0xce010868b004e 0x21a201ac3dd06ed 0x102c0f083110ffa)) (q (w 0x134c27f8477093e 0x154c49388930692 0xa3c35580ff1072 0x740e48787094a) (w 0x374345870d055a 0xe601980270042 0xbac016884f0435 0x54436380451176))) (q (q (w 0x4dc098814f029a 0x7402b82790392 0x1a2c38682ad016e 0xcc013802101ba) (w 0xbc442f40218072 0xd24269806d093e 0x127a013c485001a 0x1f7c36184d3009a)) (q (w 0xb6003834f0026 0x5c04587df0d85 0x4fc01680270012 0x1e741a140098042) (w 0x18f41f785a90892 0x10410082d50a6e 0x141c21e809500ea 0x9e0308067023a)))) (q (q (q (w 0x140fb81f90a2d 0x1e7416f8841028a 0x16cc2d0855f0af6 0x9c30485fd0c06) (w 0x1d4033806100d6 0x16136811d0a0e 0x157c16a86090081 0x25400281490bae)) (q (w 0x111438087590eba 0xaac0108507023a 0x2dc32d801d06b2 0x3d404981b2800b) (w 0x1afc35087f3034e 0x1b5408f80df08f6 0x8a42fd805d0622 0x1d543f5837506de))) (q (q (w 0x1c143b9826d0042 0x2440bb40278556 0x57c2dc82dd0582 0x14440058931034e) (w 0xb7c2e0835a805b 0x16bc132879d108a 0x40fc85a90b5a 0x1d408f81fb05f6)) (q (w 0x6136811d0a0e 0xf74016c02d0ee1 0xb2019c207004e 0xe14004402d840e) (w 0x26155802d07c2 0x241c6842f08c5 0x260be876f00ea 0x10fc22782e905d9)))))) (q (q (q (q (q (w 0x198c2eb86af05aa 0x1dcc1ba802700ba 0x2540b385f30f1e 0x1d43b782ab0e0a) (w 0x1d540108507023a 0x61758000804f 0x168448481bd015d 0xf42f985a90aaa)) (q (w 0x198c019833d08f2 0x1c143b785070d5e 0x1a841f487730556 0x8408e875508a2) (w 0x1d40b385f2805b 0x1d5415587050ede 0xb601682e70042 0xea419e8009004d))) (q (q (w 0x1afc016878f08f2 0xfa422886a10002 0x1d543b787050ee6 0x143b08507023a) (w 0xd641558021016e 0x7840fd4001803a 0x147c3b9849f04da 0x1c1423786bf05d6)) (q (w 0x13fc2128057021e 0x1c02002c34b012e 0x26015870d088a 0xaac0b484110042) (w 0x741558001000a 0x1608e825c8003 0x9e1a7858f06e5 0x1d82016c00b0615)))) (q (q (q (w 0xce087811d00ae 0xe63c1844d0d49 0x5e201ec83b03f5 0xb5c3b984a5097a) (w 0x1db435087750e0a 0x102418883290212 0x10615583f31302 0x4a019c0330041)) (q (w 0x13fc203832309a6 0x116020849d093e 0x12642e584fb0079 0x4c4bf83b107b6) (w 0x1341ba818506e6 0xcc382804503c2 0x1eea019c0410556 0xcc36a85fb09fe))) (q (q (w 0xa02019c2730556 0xd3c019403d8656 0xaac01e82730bf6 0x113416387868067) (w 0x17e4351404180ea 0xe402086ab0d52 0x182423a845b08b2 0x15742af82df0b62)) (q (w 0x34408481450ab6 0x126201cc021023a 0x103c27f83f312fe 0xe401540418812) (w 0x20ac34940398042 0x42441a8039008b 0xaac1e180410532 0x1a3416b86c68073))))) (q (q (q (q (w 0x24342e581a1119a 0x50c2aa851f0a42 0x84022802b023a 0x42424f81ad0556) (w 0x12c024804d01a2 0x8a41ba838b00ba 0x8409f803905fe 0xf413981170066)) (q (w 0xd3c01640338556 0x4139803d0066 0x9da000c01d0556 0x1d843b68071094e) (w 0x16dc019c7050e92 0xd5c18883350772 0xf9c27f83f1081e 0xcf424286530216))) (q (q (w 0xe613982ab0042 0xe415586ef0ca5 0x9cc1558039022e 0x8e011809a8073) (w 0x1f6201ec205027e 0x1152024c3d100e2 0x1e1c3a8855b00e2 0x47401e81450efa)) (q (w 0x1243a8403d8056 0x103c18880230f0e 0xac01e811d01a2 0x8e1ff813f008a) (w 0x13fc24e81e11015 0xad435081090812 0x129c038877304da 0x4743ba87490eda)))) (q (q (q (w 0xaac01087050ec2 0xaac40480228057 0x8e15580450042 0xf1421e88e9014d) (w 0x1bfc3868655012a 0x47428380750e12 0x202411d8104807b 0xf412981490ab6)) (q (w 0x77c1158223016a 0x7bc02882dd0536 0x12742c7838d03c2 0x140c27f8339073a) (w 0x424204840f0082 0xac17a811d0046 0x441558021027e 0x201a015c039000e))) (q (q (w 0xac1f885dd11d6 0xa5c39b402b8072 0x23ea020c47b0812 0x73a022c40f0532) (w 0x1042818045065e 0xe4015847b027a 0x1164bb80448057 0x2d40a482530079)) (q (w 0xa6c0ef822b0446 0x135416e403d823a 0x4424d8023007a 0x13fc02c804f00a6) (w 0x4c1ce8395071a 0x157c0038503080a 0xcc17a84790be6 0xd4c1f980450622))))))))) (q (q (q (q (q (q (q (q (w 0xac19e803906aa 0x4601082ab07ce 0x1d243b086df0dcd 0x34408480230e0a) (w 0xfcc0228011081e 0xcf4155802107ce 0xe4015835506a6 0x1b9c458888e8023)) (q (w 0x1c143a487610eda 0xcf415580210046 0xc4401c802b06aa 0x102408480d1080e) (w 0x10424d40238022 0x164008802308f6 0x127a008c0390056 0x4008402386aa))) (q (q (w 0x4c1be4011803a 0xae17a87608027 0x1afc038826d023d 0xce38287490ee6) (w 0x35a004c4110011 0x11542ad4039888a 0xe43ae87570292 0x98201cc11d00e2)) (q (w 0x9b400f87b30f26 0x1b9a00fc315075a 0xcfc1a0869d117e 0xfa4038807504ee) (w 0x4e00b8012807b 0x11ec0b7896312a1 0x35c22287048083 0x121a022c7010e06)))) (q (q (q (w 0x11ec0b780410922 0x11143b680330d42 0x2c00e803d0622 0x12a400f811d056a) (w 0x3343bb4033816e 0x8400f80330ede 0x400880450952 0xe200fc01d0556)) (q (w 0x8400f8755019a 0x741558011008a 0xac0668760803f 0x440228021003e) (w 0x1dca00fc01d0556 0x4405b801f0d32 0x1d242228744803f 0x400880b7003e))) (q (q (w 0xae298842a803f 0xf240ed817f11f5 0x1d42019c7df019e 0xd8a01cc745127e) (w 0x5242ad85c90e72 0x1dcc1378662807b 0x64445c803d0e0a 0x6d411783110052)) (q (w 0x23ec16781390976 0x1cdc0ec8285091a 0xd540878423030e 0x147c0158033067a) (w 0x4fc3ef882107be 0xe415580210016 0x220c10e402b88f6 0x1ea404681e5047e))))) (q (q (q (q (w 0x15f401289390c22 0x10fc1e683c706f2 0x12f40c0826d032a 0x1c143b98315094a) (w 0x1d43b687550ede 0x38c1e3893a804b 0x104403a8181032a 0x46408884bd0ede)) (q (w 0x1d543b980250e0a 0xac00487750eda 0x8400880010072 0x7c208801d0556) (w 0x2623d82e28003 0x4613381c511dd 0x12a400888490b49 0x7605480208023))) (q (q (w 0x16dc18781ed0045 0x8e226869e803f 0x7d2012c2b30495 0xae23d800711a2) (w 0x1a440d88ad0db5 0xe61c887ee8067 0xa9442b81190ac9 0x1fd441784e907d6)) (q (w 0x18dc3cc85990b26 0x9e403a82c505ce 0x82201ec01501ca 0x384019404180e2) (w 0x4640f2852e8067 0x41458958808b 0xfdc00940498042 0x8341b683750766)))) (q (q (q (w 0x12e1a581690e66 0xca41fd803f0871 0x224c02588330026 0x11ec410851f0a36) (w 0xa2c158836d0166 0x2c010813f0002 0xc9433788468027 0x4fc158836d0026)) (q (w 0x4e000828b0042 0x1d8435f863112e5 0x414580210eea 0x1cdc28f80ca807f) (w 0x414588210a36 0x3dc41c404b87f6 0x5e0258016809b 0x1d543b0876f028d))) (q (q (w 0x2dc01d865a8097 0x22ea027c0010042 0x12a028c7cd0416 0xac4028804f809e) (w 0x41458021027e 0xfcc43e405186b2 0x4027802080a7 0x341ac8429009f)) (q (w 0xac400980510676 0x8409f80010516 0xb4029800c80a3 0x360288017069e) (w 0x7b4105886f0ce1 0x1440068393093a 0x8409f80170562 0x3644980010516)))))) (q (q (q (q (q (w 0x1d8200bc359009d 0xac2027c0b70cb6 0xa2c09f804b0152 0xd6402780210002) (w 0x1461fb8770809f 0x249a029c3f70e79 0x144029844507ee 0xd2c21287f30762)) (q (w 0x3427f8013009e 0xd1c1fb896c80a3 0x127a029c4ff0696 0x4fc28f82b103da) (w 0xd3c000828b0042 0x1d8c0a5876880af 0x1db40a5877280b3 0x164429f80590152))) (q (q (w 0x70420480d1052a 0x16c19380ab041e 0xac40f6807906ea 0x14c23b84ff04f2) (w 0x2604188834f0026 0x25b40288021027e 0x16600680010516 0x4ec2d3810d0811)) (q (w 0x3c003805700b2 0x84000828b027e 0x14402984ff09f6 0xc2202bc00d12da) (w 0x102443e84390186 0x8a02cc46b080e 0x134011c03f0076 0x164203887d0612)))) (q (q (q (w 0xa2c010813f0562 0x13ec4b680570002 0x14402984ff037e 0x224028403f801a) (w 0xac40f68514809b 0xa2c010813f009a 0x13601f83490002 0xac43b980a90ed1)) (q (w 0x41458021027e 0x8a02bc00d00a6 0xec41da81ad0336 0x127c105837507b6) (w 0xd2402982b109a6 0x8409f8409021a 0xfc02b804d10fa 0xa2c028800d09fe))) (q (q (w 0xec15840238002 0x14c01187750ed6 0xa2c010813f001a 0xec3b5400d8002) (w 0xfe109800c8047 0x8401f83f10045 0x1f32011c7750002 0xd2c46f820b005e)) (q (w 0xac40068023016e 0x41458021027e 0x1f3410588de8047 0x1360628736805f) (w 0x127401683f50812 0x9c2db820b0106 0x3401780170646 0x9c425e8172804f))))) (q (q (q (q (w 0xec330876905a2 0x9c1bb83c307ba 0x133c01780170646 0x3401080010b6e) (w 0x82c40340178046 0x13c1a588df084a 0x34013c4ff007e 0x5c01d8762805b)) (q (w 0x4010802d005e 0xd200bc00d0026 0x85c3f2402d810e 0x142c1e587d10f52) (w 0x20b443d81730b56 0x1d43b984bd04e2 0xd600082d10ede 0xba401a84cf1041))) (q (q (w 0xb4331868f012a 0x9e4025832305a2 0x341c683590002 0x141c009876d0046) (w 0x8400b8761023a 0x34013800d005e 0x342478000801b 0x1d52006c021027e)) (q (w 0x4e353877508a2 0x128c39d83110545 0x164429f82db097a 0x1dd4118889d0c96) (w 0x1d24010800104f2 0x1e2435f4017801a 0x5c3b681750242 0x1f442d582db0ee6)))) (q (q (q (w 0x413c87750462 0x4c3b086e50042 0x2f2011c801002f 0x147c47288c90192) (w 0x11ec0ba88530e6e 0x1cbc464402787e2 0x4232810f022a 0x5c0118021089a)) (q (w 0x3dc00f40138026 0x21f200bc3f10812 0x147c00b401f87e2 0x30406880410e1a) (w 0x413c877d0812 0x8400687510dee 0x1e1a00bc01f07e2 0x1cda00bc017004e))) (q (q (w 0x214c23d8023850e 0x74c0048950804f 0x175426a80270442 0x3437b80490f16) (w 0x122013c85308f6 0x9c1fc830d0c1a 0x134c0bf40278dee 0x12cc307849707ee)) (q (w 0x23ec004848d0052 0x9c024802983ae 0xb4a013c47b10a6 0x18e4212814507ce) (w 0xf41078823092e 0x19a412d826300fa 0x6640e083d503a2 0x96428f80390982))))))) (q (q (q (q (q (q (w 0x9e403a87870946 0x5438680e50f06 0x343a8801b099e 0x51200ac0210002) (w 0x1b1c08a85130896 0x343a886f70242 0x54000802101ca 0x56006877d0c26)) (q (w 0x109c293810f0f4d 0x34a00dc5130e5e 0x1f2c2af85c90bfe 0x13a441785e70bc6) (w 0x13fc3c384a30036 0x184c00a85b709f6 0x1e0c03a80270efa 0x84072800d0ea2))) (q (q (w 0x1aac00b80010ebe 0x121200bc445002b 0x25dc151401b849e 0xef400d8019086a) (w 0x183423d83f111a2 0x1cdc14382388033 0x9e23d89510996 0x12340e980230441)) (q (w 0x342e883f9004e 0x11ec26a86dd0c1a 0x5c00c847b0052 0xa2c09f82b110a6) (w 0x8e00980210002 0x11406a82490af1 0x129c02081c900aa 0x9e4019807500e2)))) (q (q (q (w 0x14fc3258080804f 0xb441488591113a 0x157c1d0854c8053 0x133c26e862d0b42) (w 0xb628484e70a4e 0x5140a480d5077d 0xb429c864b0abe 0x734411856b0c72)) (q (w 0xf4425184bd0052 0xba417587ff0eba 0xb4403a82e505ce 0x1d1401382790066) (w 0x84000800d0eb2 0x241c21e8242805b 0x12f4224854308ea 0x16ac3d482d107a2))) (q (q (w 0x16c43e785af05be 0x1d6403a880d0e5a 0x13440e6800d0e8a 0x2032017c00104f2) (w 0x343a2802f0946 0x482016c757005a 0x2c362802f803e 0x128c25e8192806b)) (q (w 0x1b0201cc3d10016 0x18ca01ec00b005e 0xd401e8039005e 0x5400682eb0016) (w 0xb44011802d01da 0x4c00a8279002e 0x65c3b940158002 0x1db400687490042))))) (q (q (q (q (w 0x1afa00bc7750002 0x102409080d11022 0x5c3aa83f1003e 0x1dd413c86e505a2) (w 0x5ac00d40178002 0x11ec1f8801f0032 0x3a40eb80308033 0x11ec00680010516)) (q (w 0x12a414e81fc8037 0x8ec26c826d0396 0x16ac2c9855d0b22 0x7e16887990fa2) (w 0x6c24280c70099 0x7c382860d01d2 0x198c3c486bf034e 0x1e643e8835d0b56))) (q (q (w 0x1dcc00c875501ca 0x11ec010828b1042 0x1a840068749002e 0x543ba800105a2) (w 0x12ec3cd40158026 0x5e16887fb09a2 0x12ec0e087c50cbd 0x22ac2ec848b0012)) (q (w 0x9e400b82eb0d7a 0xb4423d80130d3e 0x1d843ef84450ea6 0x5e00080150ed6) (w 0x69c05c8251046d 0x9c42c986610aba 0x7040b9829104b6 0x122c004839f0976)))) (q (q (q (w 0x9e414588ab0bb2 0x1d4c16880130d3e 0x11ec3ef83df088a 0x214c267876907a2) (w 0x1d1c01080010ed6 0x2600a8761001a 0x24002807f0d79 0x84000801709ce)) (q (w 0x1462002c0150ed6 0x11c4264009907e 0x18c0a483670aaa 0xeac15d40138232) (w 0x10f426e84750e5a 0x166c16f87cf0b52 0xa9c2ce859f0f42 0x1d94000827900ea))) (q (q (w 0x1da425e84a307a2 0x143b1876b0ec2 0x5e00a800d0e8e 0xb7c10b89070df9) (w 0x16642ce87d10f52 0x16cc0c54019897a 0xeac23a86090037 0x186c1e88247068a)) (q (w 0x12f40a980750c72 0x137400d862c803f 0x133400c8857003e 0x1d9403a80170222) (w 0x4c3b584bd02a6 0xf4400287630946 0x543a387610ed2 0x840008279001a)))))) (q (q (q (q (q (w 0x1d941208042802f 0x1ea4483862d002e 0x1d8c3b484bd0c46 0x543b58001000a) (w 0x208c101890a8037 0x1ea410b89070036 0x18b4311855f113a 0x12f40a9876500ea)) (q (w 0x1d8c25180130ed6 0x1d843b483d1000a 0x9e400680150e8e 0x6e00b80210002) (w 0x104008815704bd 0x89a00fc27900ea 0x7c485856501aa 0x9e4251801300ea))) (q (q (w 0x23b4278883c8047 0x12f403a80230596 0x8e13c84a30026 0x241c30a801f1215) (w 0x164444e853f0c96 0x128c00984bd0046 0xeac310401f84f2 0x1f3c483861508ea)) (q (w 0x16642cf86110f52 0x1374272823d003e 0xf443b280170036 0x1dac25e81530946) (w 0x43b480050ec6 0x543a380210ec2 0xefc0a44017801a 0xa7c06a855f1046)))) (q (q (q (w 0x73432582e905ce 0xa432f87fb0012 0x12f400b84e705a2 0x143b187690946) (w 0x543a3876b0eca 0x84000827900ea 0xb2415c4005801a 0x5621e82790066)) (q (w 0x1401080a90e11 0x128c0028001002a 0x56010844907a2 0x15544818413095d) (w 0xfb408983670596 0x1254008852f11aa 0x1d41e8801500e2 0x128c25e811d0a0e))) (q (q (w 0x413c80050066 0x1cac2ab40118042 0x52416c82cb1206 0x72424a852f0226) (w 0x128c08e807500e2 0x200ac2790066 0x14a42b2401785a2 0x3542d0855f054e)) (q (w 0x5c38880090c96 0x9e403a84b10422 0x14000811d0a0e 0xd7c20d401b8042) (w 0x15a42a685990032 0x51403181eb099a 0x128c25e80750292 0x11fa00fc2790066))))) (q (q (q (q (w 0x14e418984ef0a16 0x1f443d4841b042e 0x12f403a85570aaa 0x35400f40238946) (w 0x4742838023028a 0x904485401f802a 0x5142aa87a1054e 0x9e400180d50f4a)) (q (w 0x12fc1e381348007 0xd0432e8013031a 0xc0c120842f0aca 0x1e843ce88a3054e) (w 0x155c2aa86110f52 0x12f408e850700ea 0x5413c80330946 0x6430884888027))) (q (q (w 0x13342b4854d0b32 0x514031828d03d6 0xb2c00180130292 0x5400d801f05b2) (w 0x1d425180330022 0x1408e850704f2 0xe25e80010042 0x343a480a90009)) (q (w 0x1bfa008c0030042 0x4001801110f2 0x17c31e4003801a 0xee40ce401185a2) (w 0x57410c8289043e 0x3c000828b000e 0x14208800d036e 0x88c008401388f6)))) (q (q (q (w 0x214c0db800702ba 0x7cc15f87450e92 0x1420880010516 0x1d2c23d874d0042) (w 0x1d22003c003001a 0x3400386ff0152 0x12003c021000a 0x11240a04011803a)) (q (w 0x167c2ae8149028a 0x214c00981e1054e 0x4438387090e02 0x9e403a843d088a) (w 0xc08e85070002 0x460108005000e 0x20f401282d90a59 0x7ac0a285570fa2))) (q (q (w 0x163c2a6860f0ad2 0x90436b849b006e 0x1d445182a703c2 0x1044006800104f2) (w 0x84002811d0a0e 0x7044a1401588f6 0x5c0c488510446 0x5240a2806301aa)) (q (w 0x16642cf87d10aba 0x47413c8075002a 0x8400280070016 0x400180110e0a) (w 0x384004400b88f6 0x12ac258801b002e 0x20f2004c0210002 0x1db200ac145115a)))))))) (q (q (q (w 0xc00880090016 0x60c0ac4009800e 0x258431483ef017e 0x55c2b082a9038e) (w 0x1e7403a88230b06 0x1e8415381e31146 0x2e13c811d0a0e 0x114a008c4ad0edd)) (q (w 0x17d40d8820103d2 0x3543fb84cd0a6e 0x241c00a81c70986 0x2c165827b0f2e) (w 0x8c415b81270022 0x1ea43d082df0c12 0x15542ad855f0fa2 0x1c425481490aae))) (w 0x1d400180070012 0x1408e850704f2 0x1c0010042 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,52),(1,1024113),(2,86),(6,201),(9,1076486219318493350),(14,11342192727),(16,24),(19,37782843027604486230450201),(21,8449572673191046348933),(29,761161669178466329),(84,92915242819609),(91,14363033724),(129,128456817451800197893267464),(174,8449568151447195156612),(207,4624919288419855412737438329937945),(215,325347996512148509436182401226098999353476),(250,8338892204900095426694),(1007,1876175),(1065,15973785697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562890 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x7d40ae800f035d 0x1672003c7df0056 0x4c0f082a70206 0x413c81f300e2) (w 0x1d44010811d0a0e 0x1420880b7001a 0x26001877510a6 0x4004803b0e19)) (q (w 0xc3ba8021000a 0xc00e87748013 0x67c386400b800a 0x243be84a30016) (w 0x400187750ea2 0x840028411001a 0x9a004c7870007 0x4054870b0efe))) (q (q (w 0xc00480050042 0x11ec00388528017 0xa2c3ae800b0ef6 0x11140018411001a) (w 0x8405480090002 0x1d3c0018773000a 0xd0006 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h27 h28 h32 h44 h46 h58 h64 h108 h115 h116 h122 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u124 (R u121 Z3026 121) 124) 127)
  have u128 := (R u124 (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) 124)
  have u92 := (R u124 (R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123) 124)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562890 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1013 u28 28),(R u46 Z2135 46),Z3760⟩,⟨Z182,(R u57 (R u27 Z1251 27) 57),(R Z2562 u58 58),(R Z3931 u112 112)⟩,⟨Z500,(R u37 (R u1 Z1666 1) 37),(R u121 Z2943 121),Z4023⟩,⟨Z737,(R u101 Z1892 101),Z3522,(R Z4155 u120 120)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 (R Z1075 u69 69) 85),(R Z2195 u44 44),Z3825⟩,⟨(R Z349 u69 69),(R (R u27 Z1362 27) u28 28),(R (R u115 Z2646 115) u123 123),(R Z3952 u112 112)⟩,⟨(R u27 Z528 27),Z1735,(R u128 (R u127 Z3246 127) 128),(R Z4046 u120 120)⟩,⟨Z775,Z1958,Z3579,Z775⟩⟩,⟨⟨(R u1 Z100 1),(R u21 Z1140 21),(R u46 Z2339 46),Z3874⟩,⟨(R u65 Z434 65),Z1496,Z2766,Z3973⟩,⟨Z567,Z1774,Z3337,(R Z4099 u126 126)⟩,⟨Z883,Z2009,Z3651,Z883⟩⟩,⟨⟨Z149,(R u32 Z1190 32),(R Z2405 u63 63),Z3908⟩,⟨Z473,(R (R Z1548 u96 96) u126 126),(R Z2883 u64 64),Z3998⟩,⟨Z651,(R Z1839 u44 44),Z3447,(R Z4124 u112 112)⟩,⟨Z936,(R (R Z2061 u112 112) u120 120),Z3708,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u92 Z1020 92),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3764⟩,⟨Z187,(R Z1282 u91 91),(R Z2567 u58 58),(R Z3936 u120 120)⟩,⟨Z504,(R u101 (R u65 Z1692 65) 101),Z3105,Z4028⟩,⟨(R Z747 u16 16),(R u101 Z1898 101),Z3546,(R Z747 u16 16)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1081 21),(R (R Z2220 u108 108) u123 123),Z3830⟩,⟨(R Z378 u16 16),(R (R u27 Z1366 27) u28 28),Z2666,(R Z3957 u120 120)⟩,⟨Z534,Z1752,Z3317,Z4081⟩,⟨Z808,(R u37 Z1969 37),Z3614,Z808⟩⟩,⟨⟨(R u65 Z115 65),Z1154,(R u46 Z2343 46),Z3878⟩,⟨(R u65 Z446 65),(R u32 Z1504 32),Z2771,Z3981⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u115 Z1797 115),Z3401,(R Z4105 u112 112)⟩,⟨Z898,Z2019,Z3656,Z898⟩⟩,⟨⟨Z156,(R u32 Z1197 32),Z2421,(R Z3916 u126 126)⟩,⟨Z478,(R u32 (R u27 Z1558 27) 32),(R u57 Z2921 57),Z4002⟩,⟨(R u46 Z681 46),(R Z1844 u44 44),Z3500,(R Z4129 u120 120)⟩,⟨(R Z959 u51 51),(R u57 Z2067 57),Z3716,(R Z959 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1052 21),Z2170,Z3776⟩,⟨Z287,(R (R Z1310 u28 28) u58 58),(R Z2592 u122 122),Z3942⟩,⟨(R u27 Z515 27),Z1712,(R u127 (R u121 Z3143 121) 127),Z4037⟩,⟨Z755,(R u46 (R u37 Z1910 37) 46),Z3568,Z755⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1107 85),(R u46 (R u37 Z2284 37) 46),Z3835⟩,⟨Z400,(R (R u92 (R Z1441 u91 91) 92) u96 96),(R u37 (R u21 Z2720 21) 37),Z3963⟩,⟨Z545,Z1756,Z3322,(R Z4085 u112 112)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),Z3618,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1166 85),(R u46 Z2348 46),Z3897⟩,⟨Z459,(R u32 Z1513 32),(R (R Z2832 u51 51) u63 63),Z3990⟩,⟨(R u92 Z599 92),(R u115 Z1808 115),Z3420,(R Z4112 u126 126)⟩,⟨Z906,Z2028,Z3663,Z906⟩⟩,⟨⟨Z161,(R u32 Z1202 32),(R u127 Z2428 127),Z3921⟩,⟨Z486,(R u127 Z1599 127),(R u57 Z2925 57),(R Z4009 u120 120)⟩,⟨Z718,(R Z1867 u116 116),Z3508,(R Z4136 u112 112)⟩,⟨(R Z983 u91 91),(R u121 Z2093 121),Z3722,(R Z983 u91 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1062 85),(R Z2191 u44 44),Z3783⟩,⟨Z320,(R u92 Z1328 92),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3948⟩,⟨(R u27 Z520 27),Z1728,(R (R Z3180 u58 58) u64 64),(R Z4041 u112 112)⟩,⟨Z771,(R u101 Z1935 101),Z3574,Z771⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1112 85),(R Z2325 u110 110),Z3868⟩,⟨Z405,(R u85 Z1478 85),(R u101 (R u85 Z2746 85) 101),Z3969⟩,⟨(R Z559 u91 91),Z1761,Z3328,Z4092⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1996 101),Z3635,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1180,Z2383,Z3904⟩,⟨Z465,Z1518,Z2860,Z3994⟩,⟨(R Z642 u5 5),Z1818,Z3434,Z4118⟩,⟨Z927,Z2033,Z3670,Z927⟩⟩,⟨⟨Z177,(R u57 (R u27 Z1239 27) 57),(R Z2511 u51 51),Z3927⟩,⟨Z495,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u57 Z2929 57) u58 58),Z4017⟩,⟨(R Z722 u110 110),(R u37 (R Z1888 u5 5) 37),Z3514,Z4143⟩,⟨Z999,(R u121 Z2106 121),Z3752,Z999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1014 u28 28),(R (R Z2141 u44 44) u58 58),Z3761⟩,⟨Z183,(R u121 Z1268 121),(R Z2563 u58 58),Z3932⟩,⟨Z501,(R u37 (R u1 Z1672 1) 37),(R u121 Z2944 121),Z4024⟩,⟨Z740,(R u101 Z1894 101),Z3524,(R Z4158 u126 126)⟩⟩,⟨⟨(R u1 Z44 1),Z1076,Z2211,Z3827⟩,⟨(R Z352 u69 69),(R (R u27 Z1363 27) u28 28),Z2659,Z3953⟩,⟨(R u27 Z529 27),Z1749,(R u127 Z3251 127),(R Z4048 u126 126)⟩,⟨Z776,(R u37 Z1959 37),Z3589,Z776⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1141 21),(R u46 Z2340 46),Z3875⟩,⟨(R u65 Z437 65),Z1500,Z2767,Z3975⟩,⟨(R (R Z586 u16 16) u28 28),(R Z1788 u51 51),Z3339,(R Z4100 u126 126)⟩,⟨Z894,Z2011,Z3652,Z894⟩⟩,⟨⟨Z150,(R u32 Z1191 32),(R Z2406 u63 63),(R Z3909 u112 112)⟩,⟨Z474,(R (R Z1550 u96 96) u126 126),(R Z2884 u64 64),(R Z3999 u112 112)⟩,⟨Z657,(R Z1840 u44 44),Z3460,Z4125⟩,⟨(R u27 Z941 27),(R (R Z2062 u112 112) u120 120),Z3712,(R u27 Z941 27)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 Z1023 92),(R (R Z2167 u108 108) u122 122),Z3773⟩,⟨Z188,Z1288,(R (R Z2588 u116 116) u122 122),(R Z3938 u126 126)⟩,⟨Z505,(R u101 (R u65 Z1698 65) 101),(R u57 Z3111 57),(R Z4030 u120 120)⟩,⟨(R Z748 u16 16),(R u101 (R Z1904 u69 69) 101),Z3563,(R Z748 u16 16)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1103 85),(R (R Z2221 u108 108) u123 123),Z3831⟩,⟨Z389,(R u124 (R u92 Z1435 92) 124),(R u37 (R u21 Z2710 21) 37),(R Z3959 u126 126)⟩,⟨Z539,Z1753,Z3318,Z4082⟩,⟨Z814,(R u37 Z1972 37),Z3615,Z814⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1156 85),(R u46 Z2344 46),Z3879⟩,⟨(R u65 Z449 65),Z1507,Z2798,Z3982⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u115 Z1799 115),Z3412,Z4106⟩,⟨Z899,Z2021,Z3658,Z899⟩⟩,⟨⟨Z158,(R u32 Z1199 32),(R u127 Z2424 127),Z3918⟩,⟨Z479,(R u32 (R u27 Z1559 27) 32),(R u57 Z2922 57),Z4006⟩,⟨Z702,Z1845,Z3501,(R Z4131 u126 126)⟩,⟨(R u115 Z969 115),(R u57 Z2074 57),Z3718,(R u115 Z969 115)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 (R Z1059 u5 5) 21),Z2181,Z3778⟩,⟨Z288,(R (R Z1311 u28 28) u58 58),(R (R Z2593 u116 116) u122 122),Z3943⟩,⟨Z516,Z1724,(R u127 (R u121 Z3144 121) 127),Z4038⟩,⟨Z761,(R u46 (R u37 Z1913 37) 46),Z3569,Z761⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1108 85),(R u37 Z2291 37),Z3854⟩,⟨Z401,Z1447,(R u101 (R u85 Z2736 85) 101),Z3964⟩,⟨Z547,Z1757,Z3323,(R Z4086 u112 112)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),Z3619,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),(R u46 Z2351 46),Z3899⟩,⟨Z460,(R u32 Z1514 32),(R u127 (R u115 Z2849 115) 127),Z3991⟩,⟨(R u92 Z603 92),(R u115 Z1810 115),Z3424,Z4114⟩,⟨Z922,Z2029,Z3665,Z922⟩⟩,⟨⟨Z172,Z1205,(R u46 Z2437 46),Z3922⟩,⟨Z489,(R u32 Z1608 32),(R u57 Z2926 57),(R Z4010 u120 120)⟩,⟨(R Z719 u110 110),(R (R Z1868 u108 108) u116 116),Z3509,(R (R Z4137 u112 112) u120 120)⟩,⟨Z989,(R u121 Z2096 121),Z3724,Z989⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1066 85),(R Z2192 u44 44),Z3821⟩,⟨Z331,(R Z1339 u122 122),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3949⟩,⟨Z521,Z1729,(R u128 (R u127 Z3239 127) 128),Z4042⟩,⟨Z772,(R u101 Z1937 101),Z3575,Z772⟩⟩,⟨⟨(R u1 Z91 1),Z1129,(R u46 Z2330 46),Z3871⟩,⟨(R u1 Z408 1),(R u85 Z1481 85),Z2753,Z3970⟩,⟨(R Z561 u91 91),Z1763,Z3331,Z4093⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1997 101),Z3644,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z139,Z1182,Z2387,Z3905⟩,⟨Z469,Z1519,Z2871,Z3995⟩,⟨Z645,Z1819,Z3436,Z4119⟩,⟨Z929,Z2044,Z3680,Z929⟩⟩,⟨⟨Z178,(R u57 Z1242 57),(R u121 (R u115 Z2516 115) 121),Z3928⟩,⟨Z496,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u121 Z2939 121),Z4020⟩,⟨(R Z723 u110 110),(R u101 Z1889 101),Z3515,(R Z4144 u120 120)⟩,⟨Z1001,(R u121 Z2109 121),Z3756,Z1001⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1015 u28 28),Z2152,Z3762⟩,⟨Z185,(R u121 Z1271 121),(R Z2565 u58 58),Z3934⟩,⟨Z502,(R u37 (R u1 Z1677 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4025 u112 112)⟩,⟨Z741,(R u101 Z1895 101),Z3525,(R Z4159 u126 126)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1077 21),(R (R Z2217 u108 108) u123 123),Z3828⟩,⟨Z353,(R (R u27 Z1364 27) u28 28),Z2660,Z3955⟩,⟨(R u27 Z531 27),Z1750,(R u127 Z3252 127),Z4079⟩,⟨Z804,(R u37 Z1960 37),Z3591,Z804⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1142 21),(R u46 Z2341 46),Z3876⟩,⟨(R u65 Z440 65),(R u32 Z1501 32),Z2768,(R Z3977 u120 120)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z1791 u51 51),Z3341,Z4103⟩,⟨Z896,Z2016,Z3653,Z896⟩⟩,⟨⟨Z151,(R u32 Z1193 32),(R Z2408 u63 63),Z3910⟩,⟨Z475,Z1553,(R Z2885 u64 64),(R Z4000 u112 112)⟩,⟨(R Z669 u69 69),(R Z1842 u44 44),Z3491,Z4127⟩,⟨(R u27 Z944 27),(R (R Z2063 u112 112) u120 120),Z3713,(R u27 Z944 27)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 Z1029 92),(R (R Z2168 u110 110) u122 122),Z3774⟩,⟨Z191,Z1305,(R (R Z2589 u116 116) u122 122),Z3940⟩,⟨Z506,(R u101 (R u65 Z1703 65) 101),(R u57 Z3112 57),(R Z4032 u126 126)⟩,⟨(R Z749 u16 16),Z1905,Z3564,(R Z749 u16 16)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1104 85),Z2276,Z3832⟩,⟨Z392,(R u124 (R u92 Z1436 92) 124),(R u37 (R u21 Z2716 21) 37),Z3961⟩,⟨Z542,Z1754,Z3319,Z4083⟩,⟨(R (R Z829 u96 96) u112 112),Z1983,Z3616,(R (R Z829 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1157 85),(R u46 Z2345 46),Z3881⟩,⟨(R u65 Z450 65),(R u32 Z1511 32),(R (R Z2803 u120 120) u126 126),Z3983⟩,⟨(R u92 Z594 92),Z1800,Z3415,Z4108⟩,⟨Z901,Z2023,Z3660,Z901⟩⟩,⟨⟨Z159,(R u32 Z1200 32),(R u127 Z2425 127),Z3919⟩,⟨Z481,(R u27 Z1565 27),(R u57 Z2923 57),Z4007⟩,⟨Z705,Z1848,Z3505,(R Z4133 u112 112)⟩,⟨(R u115 Z972 115),(R u57 Z2076 57),Z3719,(R u115 Z972 115)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1060 85),Z2187,Z3780⟩,⟨Z293,(R (R Z1312 u28 28) u58 58),(R u115 Z2636 115),Z3944⟩,⟨(R u27 Z518 27),Z1726,Z3167,Z4039⟩,⟨Z762,(R u101 Z1932 101),Z3570,Z762⟩⟩,⟨⟨Z87,(R u85 Z1109 85),(R u101 Z2316 101),Z3861⟩,⟨Z402,(R u21 Z1456 21),(R u101 (R u85 Z2742 85) 101),Z3967⟩,⟨Z551,Z1758,Z3325,Z4087⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1988 101),Z3620,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1170 85),(R u46 Z2354 46),Z3900⟩,⟨Z462,(R u32 Z1515 32),(R u127 (R u115 Z2850 115) 127),Z3992⟩,⟨(R Z613 u108 108),(R u115 Z1811 115),Z3432,(R Z4115 u112 112)⟩,⟨Z924,Z2030,Z3666,Z924⟩⟩,⟨⟨Z174,(R (R Z1230 u96 96) u120 120),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3923⟩,⟨Z491,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u57 Z2927 57),(R Z4013 u126 126)⟩,⟨(R Z720 u110 110),(R (R Z1869 u108 108) u116 116),Z3510,(R (R Z4139 u112 112) u126 126)⟩,⟨Z992,(R u121 Z2100 121),Z3745,Z992⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1068 85),(R Z2193 u44 44),Z3823⟩,⟨Z334,(R u27 Z1358 27),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3950⟩,⟨(R u27 Z522 27),Z1732,(R u128 (R u127 Z3240 127) 128),Z4044⟩,⟨Z773,(R u101 Z1938 101),Z3577,Z773⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1130 21),(R u46 Z2332 46),Z3872⟩,⟨(R u1 Z411 1),(R u85 Z1482 85),Z2764,Z3971⟩,⟨(R Z563 u91 91),Z1765,Z3333,(R Z4095 u120 120)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1998 101),Z3645,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨Z141,(R u32 Z1187 32),Z2389,Z3906⟩,⟨Z471,Z1532,(R Z2880 u64 64),Z3996⟩,⟨Z647,Z1822,Z3437,(R Z4120 u120 120)⟩,⟨Z930,Z2050,Z3691,Z930⟩⟩,⟨⟨Z179,(R u57 Z1245 57),Z2541,Z3929⟩,⟨Z497,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u121 Z2940 121),Z4021⟩,⟨Z724,(R u101 Z1890 101),Z3519,(R Z4146 u126 126)⟩,⟨(R Z1010 u28 28),Z2112,Z3758,(R Z1010 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 Z1017 92),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3763⟩,⟨Z186,(R u121 Z1280 121),(R Z2566 u58 58),Z3935⟩,⟨Z503,(R u37 (R u1 Z1678 1) 37),(R u57 (R u27 Z3015 27) 57),Z4026⟩,⟨Z742,(R u101 Z1896 101),Z3540,(R (R Z4163 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1078 21),(R (R Z2219 u108 108) u123 123),Z3829⟩,⟨Z372,(R (R u27 Z1365 27) u28 28),Z2663,Z3956⟩,⟨(R u27 Z532 27),Z1751,(R u127 (R Z3263 u123 123) 127),Z4080⟩,⟨Z805,(R u37 Z1962 37),Z3613,Z805⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1144 21),(R u46 Z2342 46),Z3877⟩,⟨(R u65 Z441 65),(R u32 Z1503 32),Z2770,(R Z3979 u126 126)⟩,⟨(R (R Z589 u28 28) u44 44),Z1796,Z3395,Z4104⟩,⟨Z897,Z2017,Z3654,Z897⟩⟩,⟨⟨Z155,Z1195,(R u127 Z2420 127),(R Z3914 u120 120)⟩,⟨Z476,(R u32 (R u27 Z1554 27) 32),(R u57 Z2919 57),Z4001⟩,⟨(R u46 Z678 46),(R Z1843 u44 44),Z3495,Z4128⟩,⟨(R u27 Z953 27),Z2064,Z3715,(R u27 Z953 27)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1038 u116 116),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3775⟩,⟨Z284,(R Z1309 u28 28),(R (R Z2591 u116 116) u122 122),Z3941⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),(R Z3129 u63 63),Z4036⟩,⟨Z753,(R u46 (R u37 Z1907 37) 46),Z3566,Z753⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1106 85),(R u46 (R u37 Z2278 37) 46),Z3833⟩,⟨Z395,(R u124 (R u92 Z1440 92) 124),(R u37 (R u21 Z2719 21) 37),Z3962⟩,⟨Z543,Z1755,Z3321,Z4084⟩,⟨Z830,(R u101 Z1985 101),Z3617,Z830⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1158 85),(R u46 Z2346 46),Z3895⟩,⟨Z455,(R u32 Z1512 32),Z2806,Z3984⟩,⟨(R u92 Z597 92),(R u115 Z1801 115),Z3417,(R Z4110 u120 120)⟩,⟨Z903,Z2025,Z3661,Z903⟩⟩,⟨⟨Z160,Z1201,(R u127 Z2427 127),Z3920⟩,⟨Z484,(R u127 Z1595 127),(R u57 Z2924 57),Z4008⟩,⟨Z714,(R (R Z1865 u108 108) u116 116),Z3506,(R Z4135 u112 112)⟩,⟨(R u115 Z981 115),(R u57 Z2080 57),Z3721,(R u115 Z981 115)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1061 85),Z2188,Z3782⟩,⟨(R Z298 u69 69),(R u92 Z1317 92),(R u115 Z2639 115),Z3947⟩,⟨Z519,Z1727,(R u46 Z3168 46),Z4040⟩,⟨Z768,(R u101 Z1934 101),Z3572,Z768⟩⟩,⟨⟨Z88,(R u85 Z1111 85),(R u101 Z2320 101),Z3866⟩,⟨Z404,Z1470,(R u101 (R u85 Z2745 85) 101),Z3968⟩,⟨Z556,Z1760,Z3327,Z4088⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1995 101),Z3632,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1171 85),Z2382,Z3901⟩,⟨Z463,(R u32 Z1516 32),(R u127 Z2852 127),Z3993⟩,⟨Z621,Z1813,Z3433,Z4116⟩,⟨Z925,Z2031,Z3668,Z925⟩⟩,⟨⟨Z176,Z1235,Z2488,Z3926⟩,⟨Z492,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u57 Z2928 57),(R Z4014 u126 126)⟩,⟨(R Z721 u110 110),(R (R Z1870 u108 108) u116 116),Z3512,Z4142⟩,⟨Z995,(R u121 Z2102 121),Z3746,Z995⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1073 85),(R Z2194 u44 44),Z3824⟩,⟨Z335,(R u27 Z1360 27),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3951⟩,⟨(R u27 Z524 27),Z1734,(R u128 (R u127 Z3245 127) 128),Z4045⟩,⟨Z774,(R u101 Z1941 101),Z3578,Z774⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1131 21),(R u46 Z2335 46),Z3873⟩,⟨Z429,(R u85 Z1490 85),Z2765,(R Z3972 u112 112)⟩,⟨Z565,Z1770,Z3335,(R Z4096 u120 120)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2000 101),Z3649,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨Z146,Z1189,Z2395,Z3907⟩,⟨Z472,Z1543,(R Z2881 u64 64),Z3997⟩,⟨Z648,Z1831,Z3439,(R Z4122 u126 126)⟩,⟨Z932,(R (R Z2058 u112 112) u120 120),Z3707,Z932⟩⟩,⟨⟨Z180,(R u57 (R u27 Z1248 27) 57),Z2560,Z3930⟩,⟨Z498,Z1659,(R u121 Z2942 121),Z4022⟩,⟨Z735,(R u101 Z1891 101),Z3521,(R Z4154 u120 120)⟩,⟨(R Z1011 u28 28),Z2117,Z3759,(R Z1011 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
