import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s1561419 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (lf 123708011454609) (lf 14430101703) (lf 8389501005)) (node (node (lf 112161729912964) (lf 1925155) (lf 112161729912964) (lf 112161729912964)) (lf 15906218125) (lf 6510223377) (lf 16980599003)) (node (node (lf 47830836387863) (lf 138553498501216) (lf 47830836387863) (lf 47830836387863)) (lf 11437512784544503578646) (lf 15101272217) (lf 3244303)) (node (lf 102265185853586) (lf 96114251527134608856825886) (lf 140202833862815) (lf 3424585))) (node (node (node (lf 1089541) (lf 15771762704) (lf 1089541) (lf 1089541)) (lf 434213) (lf 1794253) (lf 7449747505)) (node (node (lf 7674566190327676371080) (lf 138550545711156) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226767) (lf 14698602707) (lf 1153060609606910172)) (node (lf 87421443301511) (lf 12685107355) (lf 68725987057755) (lf 3522845)) (node (lf 86441664369572614550798350) (lf 140200551768223) (lf 12986944728738600452128) (lf 3408215))) (node (node (node (lf 1543577607) (lf 138548666662936) (lf 1543577607) (lf 1543577607)) (lf 3288653833) (lf 14832738501) (lf 1007715)) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105564995961004) (lf 121510599237829) (lf 140203773386943)) (node (lf 7896026205551422750854) (lf 68723839311925) (lf 139103322218715) (lf 3244331)) (node (lf 8191210140627843104910) (lf 106115557105825) (lf 9445746397716005191840) (lf 3391845))) (node (node (node (lf 7305658333200028598407) (lf 12080021539) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 16040730831) (lf 8389566517)) (node (node (lf 99516071190675) (lf 16913031292) (lf 99516071190675) (lf 99516071190675)) (lf 11363464594523139899412) (lf 103367511432038389123694614) (lf 1157564759124213952)) (node (lf 119307817394325) (lf 1135012671898730668) (lf 69825498701903) (lf 3522871)) (node (lf 4362346513) (lf 1859779) (lf 1958055) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (lf 1335331) (lf 963883583311200390) (lf 8389500973)) (node (node (lf 9961593105864873598982) (lf 16912769148) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449485359) (lf 123709085556881) (lf 9372081034554964132026)) (node (node (lf 30238650327059) (lf 17046683755) (lf 30238650327059) (lf 30238650327059)) (lf 105015642742935) (lf 104576584825608357357961242) (lf 3358995)) (node (lf 981886983952621714) (lf 106115691372719) (lf 122609976598687) (lf 3195211))) (node (node (node (lf 4630683653) (lf 10200834072) (lf 4630683653) (lf 4630683653)) (lf 810742502000967812) (lf 1925327) (lf 1657385143260282928)) (node (node (lf 7674638256168252833928) (lf 13087719478) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4362477615) (lf 1744981) (lf 1153060608667254972)) (node (lf 118207768879239) (lf 16845889723) (lf 8389369947) (lf 3522847)) (node (lf 122606352326811) (lf 1581121) (lf 1585320401323032608) (lf 3539287))) (node (node (node (lf 2617368583) (lf 98966650126366) (lf 2617368583) (lf 2617368583)) (lf 1333091880531165192) (lf 14832738445) (lf 811059)) (node (node (lf 3556941843) (lf 139650862661696) (lf 3556941843) (lf 3556941843)) (lf 3959857203) (lf 990910679573217428) (lf 1153061708313116862)) (node (lf 10330320810210796666888) (lf 4094074925) (lf 139103322218701) (lf 3457325)) (node (lf 2214846481) (lf 1153027620231151792) (lf 1859683) (lf 3539301))) (node (node (node (lf 73735) (lf 12885426211) (lf 73735) (lf 73735)) (lf 4094009381) (lf 16040845519) (lf 8523800663)) (node (node (lf 117108257235077) (lf 123159530176596) (lf 117108257235077) (lf 117108257235077)) (lf 93091568025196665124454420) (lf 999917878962176150) (lf 3260675)) (node (lf 972865490711134356) (lf 69823350956091) (lf 69825364451359) (lf 3375425)) (node (lf 53328528744465) (lf 696389) (lf 893035) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 10939924496) (lf 1335429) (lf 1335429)) (lf 811043) (lf 1477224662940811272) (lf 8523735087)) (node (node (lf 113810124972175) (lf 105565196386356) (lf 113810124972175) (lf 113810124972175)) (lf 4228243471) (lf 5839167571) (lf 14020088513050675347548)) (node (lf 47832447049751) (lf 104465886920854) (lf 14832853147) (lf 3326231)) (node (lf 6241394709) (lf 140200686117039) (lf 8265145767599913156766) (lf 3359055))) (node (node (node (lf 13221568645) (lf 105563317338136) (lf 13221568645) (lf 13221568645)) (lf 3691372583) (lf 1679437) (lf 1007733)) (node (node (lf 82814444134824463330082835) (lf 12214689846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 401453) (lf 12544200348022960848916) (lf 14093884496544902529118)) (node (lf 118209782145171) (lf 35738222026805) (lf 68725987057741) (lf 3326247)) (node (lf 105014032031895) (lf 1441187619047702560) (lf 123709890961617) (lf 3375457))) (node (node (node (lf 10134560903) (lf 13087522846) (lf 10134560903) (lf 10134560903)) (lf 385069) (lf 7449731143) (lf 2056403)) (node (node (lf 3556974613) (lf 14362894422) (lf 3556974613) (lf 3556974613)) (lf 12282405043) (lf 1761367) (lf 141304359002305)) (node (lf 1261025489527685128) (lf 106115557187765) (lf 1135030266232520908) (lf 3473717)) (node (lf 35736342749209) (lf 1597507) (lf 7315431461) (lf 3342703))) (node (node (node (lf 1677860873) (lf 1335363) (lf 1677860873) (lf 1677860873)) (lf 12685025453) (lf 1712209) (lf 2097368)) (node (node (lf 954846693886673028) (lf 139652204838996) (lf 954846693886673028) (lf 954846693886673028)) (lf 103366241173652) (lf 123709622509781) (lf 3350935)) (node (lf 1269787) (lf 35738356146207) (lf 123710025195735) (lf 3506497)) (node (lf 106113677910169) (lf 5704818693) (lf 1941739) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 13087408144) (lf 1597575) (lf 1597575)) (lf 1859747) (lf 180325276221448) (lf 16040714415)) (node (node (lf 26939175854089) (lf 117659824472116) (lf 26939175854089) (lf 26939175854089)) (lf 16040468655) (lf 5839151123) (lf 114852565098911132447113276)) (node (lf 84023517546408279781031942) (lf 4094124083) (lf 16846119067) (lf 3473689)) (node (lf 1302559) (lf 140200551866527) (lf 53332690051153) (lf 3473749))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 11745419399) (lf 14027432133) (lf 1007735)) (node (node (lf 12013723795) (lf 12885450816) (lf 12013723795) (lf 12013723795)) (lf 401425) (lf 12544308438262509764628) (lf 14093884494345342271550)) (node (lf 118209782145159) (lf 68723570860085) (lf 6241820749) (lf 3457321)) (node (lf 122606218043535) (lf 106115691421873) (lf 141302345474209) (lf 3490145))) (node (node (node (lf 13355835527) (lf 10604077086) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 7449731087) (lf 1728691)) (node (node (lf 3556941829) (lf 1925187) (lf 3556941829) (lf 3556941829)) (lf 12282388627) (lf 12617996332616565440534) (lf 17249050849)) (node (lf 88520954929289) (lf 139101174472885) (lf 53332690034719) (lf 3408183)) (node (lf 53330676293663) (lf 811075) (lf 13134604257418180853796) (lf 3457393))) (node (node (node (lf 84122371432581) (lf 14362632278) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 6510223437) (lf 8389615675)) (node (node (lf 30238247673875) (lf 138552827412566) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 123709622509721) (lf 3514795)) (node (lf 3959644179) (lf 69823216705567) (lf 140202833862871) (lf 3227975)) (node (lf 123708011454623) (lf 1630279) (lf 1941613) (lf 3473789))))) (node (node (node (node (node (lf 286727) (lf 3408255) (lf 286727) (lf 286727)) (lf 864779649745617040) (lf 118211393151111) (lf 8389500973)) (node (node (lf 17043571204103) (lf 1335403) (lf 17043571204103) (lf 17043571204103)) (lf 1433647) (lf 663569) (lf 16980598971)) (node (node (lf 30238247673863) (lf 139653010145376) (lf 30238247673863) (lf 30238247673863)) (lf 11437512780695877238806) (lf 1008925627905638552) (lf 3293455)) (node (lf 119857371898002) (lf 106115691405495) (lf 140202699612375) (lf 3457353))) (node (node (node (lf 1409359877) (lf 138548129792016) (lf 1409359877) (lf 1409359877)) (lf 303109) (lf 1925325) (lf 7315529777)) (node (node (lf 7674638247921714299016) (lf 139650057355316) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040583343) (lf 14430134419) (lf 1153060609606910140)) (node (lf 100615985504407) (lf 16845873339) (lf 6510321755) (lf 3359007)) (node (lf 86441664369572614550765582) (lf 7084410014100092207262) (lf 1585320401457348640) (lf 3424599))) (node (node (node (lf 2617319431) (lf 139648178307096) (lf 2617319431) (lf 2617319431)) (lf 3288637449) (lf 15906480325) (lf 1007699)) (node (node (lf 1220629) (lf 12885778496) (lf 1220629) (lf 1220629)) (lf 97318457409680) (lf 121510599237781) (lf 1153061709118554334)) (node (lf 1253401) (lf 4362575917) (lf 139103053766869) (lf 3260715)) (node (lf 8191210140627843072142) (lf 141300197728433) (lf 9445746397716005126304) (lf 3424613))) (node (node (node (lf 1122313) (lf 12080930868) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 14027448463) (lf 958549)) (node (node (lf 117108257235091) (lf 17046683715) (lf 117108257235091) (lf 117108257235091)) (lf 11363716799950764785700) (lf 122610110881943) (lf 3195139)) (node (lf 119307280490633) (lf 1564735) (lf 53332689936415) (lf 3391803)) (node (lf 6509830161) (lf 1613893) (lf 1630375) (lf 3391859)))) (node (node (node (node (lf 9518817198302440767492) (lf 83572547584016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 303139) (lf 5436399625) (lf 130307833036972)) (node (node (lf 87420906365063) (lf 17046683683) (lf 87420906365063) (lf 87420906365063)) (lf 4228243495) (lf 123159329751244) (lf 2072701)) (node (node (lf 47830836371475) (lf 17047576702) (lf 47830836371475) (lf 47830836371475)) (lf 104465887019174) (lf 14967087323) (lf 3211543)) (node (lf 6241345557) (lf 106115691372703) (lf 140202699579551) (lf 3244363))) (node (node (node (lf 9463472261) (lf 10939990040) (lf 9463472261) (lf 9463472261)) (lf 94569074278532) (lf 1794243) (lf 202317522141232)) (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (lf 401455) (lf 51132995510293) (lf 2089087)) (node (lf 118209782161559) (lf 12550824091) (lf 53332555767885) (lf 3211559)) (node (lf 105014166282391) (lf 35738356260897) (lf 141302345490653) (lf 3359067))) (node (node (node (lf 2617434119) (lf 100066161770526) (lf 2617434119) (lf 2617434119)) (lf 162730271342600) (lf 1695823) (lf 679987)) (node (node (lf 5704425491) (lf 14227767363) (lf 5704425491) (lf 5704425491)) (lf 3557187603) (lf 972894631594852500) (lf 1148555359906676926)) (node (lf 10330320810210796666888) (lf 68723570810925) (lf 139103053717709) (lf 3375413)) (node (lf 4362346527) (lf 1153027620231151776) (lf 7315677253) (lf 3211631))) (node (node (node (lf 1677795333) (lf 12886237248) (lf 1677795333) (lf 1677795333)) (lf 7315365933) (lf 14966972559) (lf 8523800631)) (node (node (lf 117110136316053) (lf 14227955796) (lf 117110136316053) (lf 117110136316053)) (lf 11363716799950764670996) (lf 972895731106496662) (lf 3293443)) (node (lf 972861642219094152) (lf 35738356211759) (lf 69825364418639) (lf 3408193)) (node (lf 53330676293657) (lf 5704818693) (lf 909419) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 98965710602256) (lf 1597573) (lf 1597573)) (lf 1351843) (lf 1477224662940811272) (lf 13503584176538449985582)) (node (node (lf 113811198713999) (lf 12080144436) (lf 113811198713999) (lf 113811198713999)) (lf 11879702695) (lf 6107603027) (lf 14020088513050675347516)) (node (lf 47832446984199) (lf 855784546461073558) (lf 14967070931) (lf 3375385)) (node (lf 6241624097) (lf 140200686117023) (lf 9371954918371161129118) (lf 3375445))) (node (node (node (lf 10000375941) (lf 10201096216) (lf 10000375941) (lf 10000375941)) (lf 3691307015) (lf 6241787981) (lf 958563)) (node (node (lf 10134659219) (lf 15772074038) (lf 10134659219) (lf 10134659219)) (lf 4362477613) (lf 12544308438262509879316) (lf 14093884496544902529086)) (node (lf 100615985488007) (lf 4362575931) (lf 6510321741) (lf 3375401)) (node (lf 122606218076311) (lf 11806208975238779502624) (lf 123709890961569) (lf 3408225))) (node (node (node (lf 11208302727) (lf 116558836432926) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 5302181903) (lf 2056371)) (node (node (lf 5704458261) (lf 15033172035) (lf 5704458261) (lf 5704458261)) (lf 12550840499) (lf 52232641372183) (lf 17249067233)) (node (lf 1261025489527668744) (lf 139101174472891) (lf 1826911) (lf 3506485)) (node (lf 53328528793625) (lf 565315) (lf 1603345246266867780) (lf 3375473))) (node (node (node (lf 139273) (lf 14227767331) (lf 139273) (lf 139273)) (lf 11879686285) (lf 6510223439) (lf 2056315)) (node (node (lf 954862087049461892) (lf 123159664394326) (lf 954862087049461892) (lf 954862087049461892)) (lf 99517749035156) (lf 14564384981) (lf 3416479)) (node (lf 2080595987) (lf 69823350956079) (lf 140202833862875) (lf 3522881)) (node (lf 123705863954585) (lf 117111747289221) (lf 1958123) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 116557896908816) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 12175328519692063703106) (lf 1144045712696787118)) (node (node (lf 82209907429036952849072136) (lf 123157382692916) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819226791) (lf 14430150867) (lf 14020088509751603462204)) (node (lf 87421443301523) (lf 94905178124558541550665754) (lf 9224371956933029675162) (lf 3490073)) (node (lf 34636831121431) (lf 105015642808479) (lf 53332690051105) (lf 3490133))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (lf 12282290311) (lf 14832771277) (lf 974947)) (node (node (lf 14161207443) (lf 13087801408) (lf 14161207443) (lf 14161207443)) (lf 4362477585) (lf 121510330785989) (lf 141304358985951)) (node (lf 6715326495144419672198) (lf 8389107771) (lf 8389369941) (lf 3506473)) (node (lf 7010483411371519295630) (lf 141300197744829) (lf 141302345441489) (lf 3514795))) (node (node (node (lf 11208417415) (lf 15771877406) (lf 11208417415) (lf 11208417415)) (lf 1925293) (lf 100949364644900102929432590) (lf 137454121795762)) (node (node (lf 5704425477) (lf 1597547) (lf 5704425477) (lf 5704425477)) (lf 6863008549520194945170) (lf 12618104422856248672278) (lf 17249050817)) (node (lf 119307817394327) (lf 139101174472877) (lf 53332690001999) (lf 3424567)) (node (lf 2214797329) (lf 1614019) (lf 1603345246266621988) (lf 3482023))) (node (node (node (lf 79174032212100) (lf 15033172003) (lf 79174032212100) (lf 79174032212100)) (lf 15906218149) (lf 663629) (lf 8523833435)) (node (node (lf 47830433718291) (lf 139652339056726) (lf 47830433718291) (lf 47830433718291)) (lf 34638307581975) (lf 14564384921) (lf 3547567)) (node (lf 6107127827) (lf 69823216672815) (lf 123710025162911) (lf 3342663)) (node (lf 106113677861009) (lf 5839118407) (lf 1024109) (lf 3506557))))) (node (node (node (node (node (lf 548871) (lf 3441023) (lf 548871) (lf 548871)) (lf 1008911880453079192) (lf 13893165191) (lf 7315497005)) (node (node (lf 25840603766799) (lf 1925283) (lf 25840603766799) (lf 25840603766799)) (lf 3288719399) (lf 6510223377) (lf 17114816731)) (node (node (lf 47830433718279) (lf 16912449643) (lf 47830433718279) (lf 47830433718279)) (lf 11437512784544503480342) (lf 6376087635) (lf 3457297)) (node (lf 119859250970779) (lf 106115691405471) (lf 122610245099679) (lf 3490121))) (node (node (node (lf 4630585349) (lf 139647641436176) (lf 4630585349) (lf 4630585349)) (lf 3557138469) (lf 1695939) (lf 202317522370640)) (node (node (lf 7674638256168252850316) (lf 105565330604086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 14698569875) (lf 1153060609606779068)) (node (lf 118208171548823) (lf 12819325107) (lf 68725718605909) (lf 3440927)) (node (lf 88521357615255) (lf 9371810785588751548590) (lf 12986944728738600452128) (lf 3473751))) (node (node (node (lf 4764803079) (lf 10603487262) (lf 4764803079) (lf 4764803079)) (lf 1333091880531165192) (lf 13758931085) (lf 1007667)) (node (node (lf 1677893651) (lf 15772155968) (lf 1677893651) (lf 1677893651)) (lf 1466419) (lf 121510330671253) (lf 1153061709118554302)) (node (lf 18143619768341) (lf 68723839311917) (lf 123709890928845) (lf 3309867)) (node (lf 1318945) (lf 141300197728417) (lf 9445746397715736690848) (lf 3457381))) (node (node (node (lf 1677795335) (lf 12214255651) (lf 1677795335) (lf 1677795335)) (lf 1053944579064430754) (lf 14966972615) (lf 958517)) (node (node (lf 117110136283283) (lf 17047249022) (lf 117110136283283) (lf 117110136283283)) (lf 11363716799950764785684) (lf 122609976533143) (lf 3227907)) (node (lf 720660063086346376) (lf 35738356244535) (lf 69825498701855) (lf 3277119)) (node (lf 6510092321) (lf 5704884293) (lf 130857051930790) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 86871082516496) (lf 1106053) (lf 1106053)) (lf 319523) (lf 5436383241) (lf 1957999)) (node (node (lf 113809185431687) (lf 17046986878) (lf 113809185431687) (lf 113809185431687)) (lf 3154436111) (lf 114912791199888) (lf 68727732019261)) (node (node (lf 47832446984211) (lf 139654889193596) (lf 47832446984211) (lf 47832446984211)) (lf 104465887019158) (lf 14832853203) (lf 3277079)) (node (lf 6241624091) (lf 140200686117047) (lf 140202699514015) (lf 3293515))) (node (node (node (lf 10000343173) (lf 98966247473176) (lf 10000343173) (lf 10000343173)) (lf 98967120789636) (lf 1925339) (lf 202317387923504)) (node (node (lf 1812111379) (lf 117659958689846) (lf 1812111379) (lf 1812111379)) (lf 4362477615) (lf 64327672045589) (lf 69827243663423)) (node (lf 100615985488019) (lf 16845856923) (lf 68725987057749) (lf 3227943)) (node (lf 122606352326807) (lf 11806208975238779502624) (lf 123710025179297) (lf 3211615))) (node (node (node (lf 4765048839) (lf 105563719991326) (lf 4765048839) (lf 4765048839)) (lf 162730942447624) (lf 5436465223) (lf 111830139851395718072385586)) (node (node (lf 46732801122323) (lf 14228676692) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 990909030104334484) (lf 17249067261)) (node (lf 1261025489527685140) (lf 8389107765) (lf 9298167940976811344076) (lf 3391797)) (node (lf 6509830175) (lf 1153027620231053472) (lf 6644342821) (lf 3285391))) (node (node (node (lf 73733) (lf 548899) (lf 73733) (lf 73733)) (lf 90673421238059478307602444) (lf 16040714383) (lf 7986667575)) (node (node (lf 117110136283269) (lf 15772319828) (lf 117110136283269) (lf 117110136283269)) (lf 103915996995749) (lf 999917878962077846) (lf 3318163)) (node (lf 972865490711134344) (lf 35738356211743) (lf 69825364418591) (lf 3440961)) (node (lf 53330676293649) (lf 565253) (lf 876643) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 180324605132808) (lf 17114718415)) (node (node (lf 113810124955783) (lf 13087703092) (lf 113810124955783) (lf 113810124955783)) (lf 12819243183) (lf 5704933395) (lf 14020088513050675216444)) (node (lf 84022336846697872777953286) (lf 1531963) (lf 14967070875) (lf 3408153)) (node (lf 6241624085) (lf 105015911309471) (lf 9371950412022486253726) (lf 3391829))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 11074117765) (lf 11074117765)) (lf 10846928735012479320070) (lf 6241755205) (lf 958547)) (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (lf 4362477585) (lf 12544308434414017740820) (lf 14093884496544902398014)) (node (lf 118208171532423) (lf 68723839311931) (lf 8389402717) (lf 3408169)) (node (lf 105014032031887) (lf 1441187619047604256) (lf 141302345474257) (lf 3440993))) (node (node (node (lf 13355786375) (lf 117658348077086) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 7449862223) (lf 1859795)) (node (node (lf 46730922074117) (lf 15033983072) (lf 46730922074117) (lf 46730922074117)) (lf 12148170899) (lf 65426780905495) (lf 17249067201)) (node (lf 88520954929301) (lf 139100906021045) (lf 53332690034775) (lf 3522869)) (node (lf 35736342749201) (lf 581699) (lf 1603345246266867748) (lf 3408241))) (node (node (node (lf 204809) (lf 14228414548) (lf 204809) (lf 204809)) (lf 15906250925) (lf 663631) (lf 8523849851)) (node (node (lf 1237015) (lf 14362173526) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 119311441764505) (lf 3449251)) (node (lf 3959676955) (lf 69823350956063) (lf 123710025195679) (lf 3547567)) (node (lf 106113677910161) (lf 112163408068740) (lf 1925347) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 117657408552976) (lf 1597587) (lf 1597587)) (lf 368677) (lf 1695949) (lf 7449976913)) (node (node (lf 97317584773257) (lf 12080472116) (lf 97317584773257) (lf 97317584773257)) (lf 11745419407) (lf 14698586323) (lf 141304224768189)) (node (lf 100615582834835) (lf 12819341499) (lf 1810525) (lf 3522841)) (node (lf 52231030431767) (lf 140200551833775) (lf 53332555735073) (lf 3539285))) (node (node (node (lf 13221798021) (lf 10201423896) (lf 13221798021) (lf 13221798021)) (lf 819750800901554310) (lf 15906513101) (lf 974931)) (node (node (lf 12013756563) (lf 116561118134336) (lf 12013756563) (lf 12013756563)) (lf 106114751783057) (lf 121510330785941) (lf 141304358887647)) (node (lf 7895918115861830975622) (lf 35738221977645) (lf 8389369933) (lf 3522857)) (node (lf 8191075032088930599054) (lf 141300197744817) (lf 9445746397716005191888) (lf 3539297))) (node (node (node (lf 13355901063) (lf 138549069316126) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 14027448519) (lf 1024117)) (node (node (lf 5704687637) (lf 1925315) (lf 5704687637) (lf 5704687637)) (lf 1482805) (lf 12618104419007622332438) (lf 141304224555201)) (node (lf 119307280507017) (lf 139100905971885) (lf 69825498701911) (lf 3473719)) (node (lf 4362346521) (lf 1630403) (lf 1859783) (lf 3506545))) (node (node (node (lf 83572078723204) (lf 15033720928) (lf 83572078723204) (lf 83572078723204)) (lf 12684992653) (lf 6510223437) (lf 8523833403)) (node (node (lf 17044108140551) (lf 15033262176) (lf 17044108140551) (lf 17044108140551)) (lf 11437260579116744491030) (lf 15101272277) (lf 3383707)) (node (lf 102815008776339) (lf 69823216672799) (lf 140202833862863) (lf 3375433)) (node (lf 123705863905425) (lf 5839052807) (lf 893005) (lf 3539325))))) (node (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (lf 1008911880453079184) (lf 14430036103) (lf 8389501005)) (node (node (lf 9961593105863934074886) (lf 16912449571) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228259887) (lf 123709085573265) (lf 17114816699)) (node (node (lf 47832447000599) (lf 16913358972) (lf 47832447000599) (lf 47832447000599)) (lf 105015642841255) (lf 6376087579) (lf 3522833)) (node (lf 119859250946194) (lf 140200686117051) (lf 140202699579599) (lf 3539273))) (node (node (node (lf 2483200005) (lf 86871619387416) (lf 2483200005) (lf 2483200005)) (lf 3557072901) (lf 1794255) (lf 202317522370608)) (node (node (lf 7674638256168252850312) (lf 12214362166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 8043744303020015894674) (lf 1139548160517701820)) (node (lf 100615582834823) (lf 12819325083) (lf 6241869909) (lf 3490079)) (node (lf 105014166282395) (lf 9371810785588751483038) (lf 1585320401457250336) (lf 3490135))) (node (node (node (lf 1543626759) (lf 10940039198) (lf 1543626759) (lf 1543626759)) (lf 162730942447652) (lf 15906611405) (lf 811091)) (node (node (lf 46730922074131) (lf 138551351017536) (lf 46730922074131) (lf 46730922074131)) (lf 3691421747) (lf 990910679573217476) (lf 1153061709118423230)) (node (lf 13745439023113) (lf 8389140541) (lf 139103322218709) (lf 3326251)) (node (lf 2214846489) (lf 869299194305052832) (lf 9445746396616225063072) (lf 3506533))) (node (node (node (lf 1677795335) (lf 12215148598) (lf 1677795335) (lf 1677795335)) (lf 1417261) (lf 13893165199) (lf 7852433461)) (node (node (lf 99516071190661) (lf 117661971955796) (lf 99516071190661) (lf 99516071190661)) (lf 11363716796102272647188) (lf 999917878962176198) (lf 3252619)) (node (lf 7969714099905612644488) (lf 35738356244511) (lf 69825364451415) (lf 3350935)) (node (lf 35736342700049) (lf 630853) (lf 1925227) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 9663963152) (lf 1204357) (lf 1204357)) (lf 417827) (lf 180325276237892) (lf 8523735119)) (node (node (lf 96217938927759) (lf 100067638165556) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 1728595) (lf 68726792364093)) (node (lf 47830836371463) (lf 100617260679318) (lf 16846135515) (lf 3293463)) (node (lf 4093911061) (lf 106115691307167) (lf 9371954918371161194702) (lf 3342667))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 1053962173398220994) (lf 974965)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 4362477613) (lf 12544308438262509879364) (lf 69826438225983)) (node (lf 118208171532435) (lf 1548349) (lf 6510321749) (lf 3309863)) (node (lf 122608365609119) (lf 1441187619047702576) (lf 141302345490593) (lf 3318163))) (node (node (node (lf 9597689991) (lf 10603749406) (lf 9597689991) (lf 9597689991)) (lf 162730942431240) (lf 7449747535) (lf 2056419)) (node (node (lf 1677893637) (lf 14362001475) (lf 1677893637) (lf 1677893637)) (lf 3691405331) (lf 990910679573102740) (lf 141304359002337)) (node (lf 1261021641035644936) (lf 8389107757) (lf 1008927827197329612) (lf 3424565)) (node (lf 18144022437905) (lf 1153027620096835744) (lf 7852630085) (lf 3309935))) (node (node (node (lf 1677860873) (lf 1597475) (lf 1677860873) (lf 1677860873)) (lf 11879686309) (lf 8781650092566125265038) (lf 2105561)) (node (node (lf 810731505810817156) (lf 138552693194836) (lf 810731505810817156) (lf 810731505810817156)) (lf 103366241173668) (lf 999917328870719638) (lf 3326211)) (node (lf 972865490711117960) (lf 69823350956087) (lf 105784551419033653416149022) (lf 3473729)) (node (lf 88521357598865) (lf 5704884293) (lf 1007723) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 9664225296) (lf 1335431) (lf 1335431)) (lf 1466531) (lf 180325276237832) (lf 17114718383)) (node (node (lf 927837191354310790) (lf 116560312827956) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702671) (lf 6107619411) (lf 14020088513050138345532)) (node (lf 84023517438318590189256710) (lf 4228358203) (lf 14698569883) (lf 3424537)) (node (lf 10478164998020239933460) (lf 140200551866551) (lf 1843297) (lf 3424597))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (lf 12282355879) (lf 7315497029) (lf 958515)) (node (node (lf 10403111059) (lf 139650191573046) (lf 10403111059) (lf 10403111059)) (lf 532529) (lf 102762974726246480931749908) (lf 14093884496544365527102)) (node (lf 118209782210711) (lf 4094124085) (lf 68725718556749) (lf 3424553)) (node (lf 105014031999119) (lf 1441187618913386528) (lf 123709890896033) (lf 3473761))) (node (node (node (lf 10134610055) (lf 123155906297886) (lf 10134610055) (lf 10134610055)) (lf 1417379) (lf 6375989263) (lf 1859763)) (node (node (lf 46732801155093) (lf 876611) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 12618104422856248672326) (lf 141304358772929)) (node (lf 119307280507029) (lf 106115557138605) (lf 69825498701915) (lf 3359031)) (node (lf 53328528793617) (lf 680003) (lf 1603345245595533348) (lf 3441009))) (node (node (node (lf 84122371432583) (lf 14362001443) (lf 84122371432583) (lf 84122371432583)) (lf 12684992677) (lf 6510223439) (lf 8389615707)) (node (node (lf 17044108140563) (lf 15772336214) (lf 17044108140563) (lf 17044108140563)) (lf 103366241058964) (lf 15101272279) (lf 3482023)) (node (lf 6107160603) (lf 69823216705591) (lf 123710025162959) (lf 3211591)) (node (lf 123705863954577) (lf 116561454579844) (lf 2056427) (lf 3441021)))) (node (node (node (node (lf 873787397950718084) (lf 123154966773776) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557072901) (lf 1679555) (lf 7449976881)) (node (node (lf 6493974569610265067656) (lf 15772057652) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452263) (lf 14295916691) (lf 141304224522429)) (node (lf 118207768879251) (lf 12685107379) (lf 53332555817045) (lf 3440925)) (node (lf 86441664369572614550798358) (lf 140200551833759) (lf 1585320401457348688) (lf 3359063))) (node (node (node (lf 1105927) (lf 15771828248) (lf 1105927) (lf 1105927)) (lf 2617548809) (lf 14027432077) (lf 974899)) (node (node (lf 14161240211) (lf 117660629778496) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 117112149942421) (lf 141304358756543)) (node (lf 7896026202252887867526) (lf 4362575925) (lf 123709890978005) (lf 3195179)) (node (lf 8191210140627843104918) (lf 141300197744801) (lf 8302034753247350751392) (lf 3375461))) (node (node (node (lf 13356032135) (lf 139648580960286) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 14966989007) (lf 8389566549)) (node (node (lf 46732801122309) (lf 16912449603) (lf 46732801122309) (lf 46732801122309)) (lf 33538661720085) (lf 12618104422856248573974) (lf 17248821441)) (node (lf 88520954912905) (lf 864795044787683500) (lf 53332690001951) (lf 3506487)) (node (lf 6509830169) (lf 1728707) (lf 1958087) (lf 3539313))) (node (node (node (lf 3020038157) (lf 876579) (lf 3020038157) (lf 3020038157)) (lf 15906349229) (lf 794705) (lf 17114833147)) (node (node (lf 30238650343447) (lf 15772418144) (lf 30238650343447) (lf 30238650343447)) (lf 11437512784544503578662) (lf 14564368537) (lf 3211535)) (node (lf 120407194820755) (lf 69823216607263) (lf 123710025097375) (lf 3408201)) (node (lf 123708011454617) (lf 12027664488512300269574) (lf 892973) (lf 3359103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243e0e5836d0761 0x1c5c488c7ed0f69 0x24560a685a31227 0x1ad248bc2d10619) (w 0x19ac1be89198cea 0x247624884da9237 0x247e3488643095d 0x1bd437b87f70f32)) (q (w 0xfa42ed87c30f8a 0xe4413246f78bf6 0x190c35a4387870e 0x1fd43e049218c7a) (w 0x1362492c7d51247 0x1e7c26cc4df0c7a 0x137e0a887130dfa 0xb92493c55f09b1))) (q (q (w 0x24a6163866701ae 0x1e7a495c58709cd 0x24be3be892d9002 0x1c4c498c8010ead) (w 0xb1c0a683011267 0x159448d493581ae 0x24e63fa87f2926f 0x24f6348893b8f66)) (q (w 0x181c298893f8b46 0x250e083814c9283 0x6224a2c6510d85 0x24b438949478642) (w 0x1c40a884db1293 0x1ad432283009297 0x1be4402875f129b 0x253e3d187a70dea)))) (q (q (q (w 0x254631f864b09b5 0x254e35086510991 0x4444aac2c70601 0x256633f86a092af) (w 0x13a24adc4910965 0x20043ff495d824a 0x1ad44b0c7f112bf 0x19d4334856d0d2a)) (q (w 0x46c090801e92c7 0x259e08884dc92cb 0x4442b6894f09b5 0x1f524b4c66b0922) (w 0x1894348896b9272 0x25be06882e492db 0x2562493c101124d 0x228445189718d9a))) (q (q (w 0x1b6c36c88c092e7 0x240436f88c692eb 0x7cc0b6497792ea 0xe141c7826492f3) (w 0xe3e0f8816c870b 0x25ee33f86d10d49 0x1e4a4bec0eb0991 0x1c7a4bfc79f1002)) (q (w 0x1daa38fc74f0fda 0x1b3446349818fea 0x1b6c46449838daa 0x1e224c2c983121a) (w 0x19fc35249878fde 0x262e1ac897a9313 0x1ffc4c6c8010f61 0x19324c8c5a7131f))))) (q (q (q (q (w 0x1d3a3f0c6fd0fc2 0x24c43a549938fda 0x265e1cf8310932b 0xc324ccc6470bad) (w 0x1fd43ca499b873e 0x1e7a4cfc7b3133b 0x268e26b89a1931a 0x1dc43dcc7bb0f71)) (q (w 0xecc4d3c5a7134b 0x26ae4c0874c9353 0x26b6464899b1149 0x13a24d7c7ed0f2d) (w 0x190c35849b18af6 0x1a8a4dac4d71367 0xdbc35a49b78cfe 0x26ee40087689373))) (q (q (w 0x4524dec6cf1311 0x24c43b449bf8e16 0x14742fc86a69383 0xbac31b82e09387) (w 0xbae40087d285c3 0x271644780eb1155 0xed2376c6ed0e1d 0x3ac450470f9382)) (q (w 0x3ac47849c791de 0x1ebc3c649c99146 0x272e129841b0e8a 0x273607282d505e1) (w 0x116622984591369 0x12e24dac3590d49 0x1d1a258c4b10c6a 0x13223a3c2530de2)))) (q (q (q (w 0x19242eb49cf8936 0x274e341826493a3 0x25724eac3630769 0x263c48d495d8b16) (w 0x26941da49d78b4a 0x1c424edc5a713b3 0x9bc13247118de2 0x277e3fa874c93bb)) (q (w 0x1e6c4f0c7bb0ea5 0x279625a82e713c7 0x1e624f3c667058e 0x12d44f4c7c50fb6) (w 0x267c2d449eb8bae 0xe5e1cb826493db 0xed44f7c9bb0ffd 0x27ce4d583b693e3))) (q (q (w 0x27d6174864b096d 0x1e6a25cc9ed0971 0x199c4f249f78f76 0x226c0ff889093f3) (w 0x27f62fc86a893f7 0x13b24ffc27504c9 0x19ec35a4a018af6 0x281632c830e9407)) (q (w 0x94a503c64b0969 0xbac3ff47458e8a 0x10ba504c6b305d7 0x171c232850b0882) (w 0x248426d4a0b8b8a 0x211c428801e941b 0x494094811f10a3 0x23444b28854941f)))))) (q (q (q (q (q (w 0x219a4b2ca0f10f2 0x283e10a8217061e 0x22dc093811d003d 0x264c3fb4a1191ca) (w 0x284e3f687f69327 0xb8250ac9930d29 0x27ce11082b713e6 0x18b250bc5350d29)) (q (w 0x270417e4a198faa 0xbfa50dc36d121e 0x17ec3494a1d86de 0x22f436a88f0943f) (w 0x288e4c087f29443 0x1fd439a4a258762 0x91c514c74d144f 0x28ae11082b705c6))) (q (q (w 0x28b639b87ed0ed9 0xd3429a8a1505c5 0x14742634a158cc2 0x28c61a383b6945f) (w 0xed2519c7ed0f45 0x28de0ec8a3586ea 0x1ed451cc7ed0f01 0x169c51ec4171477)) (q (w 0x290633f86c2947f 0xbfc40287ed0eb5 0x1e0420b475b8d6a 0x1cc4054a438dea) (w 0x291e3f586e4948b 0x992524c00b0e82 0x1fb439b4a4b86ba 0x91c527c7d7149b)))) (q (q (q (w 0xd545254a518c5a 0x1e2a529c2f11497 0x291e20d800b148e 0x14c449ec93d0b3d) (w 0x295e32986ca94ab 0x1fce37987f30d29 0x1d5a52cc93b0d29 0x1d5c181498d931a)) (q (w 0xb1c17146fd8dfa 0x297632085d494b7 0x135a52fc2d105e5 0x298e3348a618aba) (w 0x29963ca87f50efd 0xed2533c66b1439 0xcbc1784a6986de 0x29b616382fe94d7))) (q (q (w 0x8842eb4a6f8cd6 0x263e4c786b494e3 0x29ce1ba85650b4e 0x70c0de83270749) (w 0x1bbe37886ee874b 0x174a060c2d50181 0x1f0425786f18c8e 0x992379c6f30f2a)) (q (w 0xbcc178839504ee 0x167a3e0c2d1122e 0x24dc2b288070f72 0x1e9e3dd87a694eb) (w 0x8841234a778ebe 0x29ee16b826494f3 0x168c34a83ab1231 0x29f63d887f1100a))))) (q (q (q (q (w 0x12ca537c36f14dd 0x29fe333852f01ba 0x1d6a540c6750d29 0x19d4335856506fa) (w 0x2a1623f85a69507 0x1a4449dc93b0b51 0x168c4d283b0950f 0x268e4d185a29513)) (q (w 0x1e5c37a87f70d21 0x1a52546c4b31517 0x26ac1d84a8f944a 0x16a2549c2e51523) (w 0x29642d14a9588fe 0x2a664d085a2952f 0xed24abc66d12ad 0x1a1c1324a9b856e))) (q (q (w 0x2a7e5118692953b 0x2a861a08661076e 0x1a4a53bca770605 0x24e438a4aa38c06) (w 0x1e163dd8784954b 0x93420b8aa78e76 0x1a4a554c2b708fe 0x1bec38e4aab8c3e)) (q (w 0x2a82556c1530e3b 0x542550c2b70bf6 0x12142d34aaf81ea 0x2ace1f484ae9563) (w 0x12c455ac9af0fed 0x190c2594ab78d22 0x1fdc3cd8ab98d2a 0x1d3c3a986f50df2)))) (q (q (q (w 0x1b9c372800a8df3 0x1b9e32f86f88dcb 0x192c37a87970965 0x1b9c34a82e50fee) (w 0x299420846f58cbe 0x1c540a946f98962 0x12cc4bf8a608e9f 0x1e523cbc4910cd2)) (q (w 0xa4c1e44a27944e 0x1bc0a84a618536 0x2aee03a841480df 0x1bd606b83410de9) (w 0x29aa55ec4370d21 0x29ec1864abf8186 0xbba53dc215046e 0x244439b4ac185a2))) (q (q (w 0x2446168889e8e6f 0x1d8239ec6fb0e79 0x11fc20b47618df6 0xb9a562c0751587) (w 0x1d52563c0d7058e 0x292412947558df6 0x2b2651d85a89493 0xd0432286e705c9)) (q (w 0x1bd606b865f0dea 0x94a565c47f081d 0x2ad425947418e82 0x2b3e32085d2959b) (w 0x9923c5c78b0835 0x288c34d4ad186a2 0x1f663ed87d895a7 0x16a43168ad58f6e))))))) (q (q (q (q (q (q (w 0x16a451d840e95af 0x103a56cc47f07d2 0x14bc25c4adb87d2 0x1d343fa871495bb) (w 0x1dfa56fc1530e9b 0xadc53c4ae19246 0x2b96491873495c7 0x1dcc31686fb0fbd)) (q (w 0x2ba601c82f095cf 0xbc203ec02f00f9 0x35c1734aeb84ee 0x1f6c3c14aed8cce) (w 0x54c577c7190f07 0x2bce53284b495e3 0x2a257ac76d0769 0x2bc45614af78916))) (q (q (w 0x244c2d44af180ea 0x34c37c4af982a6 0x2bee32286b48df3 0x267438a4a1d943a) (w 0x2bfe3b583b695fb 0x1ce2580c52f0965 0x2c1638c8b038fb6 0x2c1e4a1894909b9)) (q (w 0x1244584c66d020e 0x2c3653b84dc9617 0x2a72587c75515d9 0x2bf40a64a9d8bee) (w 0x83c5764b118966 0x40c0a84aed8416 0x1c5e3f687169627 0x2c5e0a68b158eda)))) (q (q (q (w 0x2c66336836d0609 0x2a662ae8a9914c5 0x1dcc25986fb0f39 0x2c6e33f86c48df7) (w 0x1e5258ec49114c5 0x18fc17e47959302 0x40442542fd860a 0x54c3a682e6860b)) (q (w 0x26ee4dd879e9303 0x294a58fc49b09d1 0x294e10a823d05a2 0xedc590cb1502a1) (w 0x2c9603a81509647 0x92a543c535150d 0x18c0534b278442 0xb9432286949653))) (q (q (w 0x1c6c4f082e49657 0x13644d085a693c3 0x2bbe5778150965b 0x1ef2597c7b30b4d) (w 0x2cc60618aad955a 0x1d4c5954b338b46 0x16a2595c6610ff6 0x2cde1da8b35934a)) (q (w 0x1e5e333852f0f2d 0x28259cc77d15b5 0x3743cb4b3b80f2 0x1d5c40087328f2f) (w 0x2cf61ba89a88eaf 0x2c324b4c37d12d1 0x2a441714b0d8cda 0x1b9e37382e89523))))) (q (q (q (q (w 0x19841a681cd152d 0x2cfe2fd8690952f 0x23b447b84ff163d 0x106c4c387ac9683) (w 0x261e15a83b68f5b 0x1ce434987db0ff1 0x19845158ae30c8a 0x2cfa39cc5fb0682)) (q (w 0xd5c5684b438ff6 0x2d1613b836095a3 0x24f205dc0bb094d 0x17ec33a84a78a6a) (w 0x23c42ae847f168f 0xbac3134b4991ce 0x2d2e30882ab0d62 0x2c2a5a6c3e3099d))) (q (q (w 0xeda585c0d303ba 0x126c2654b17962e 0xd1c0ee83b6969f 0x2d4e40087be96a3) (w 0x2d562b683750d69 0x17525abc1230619 0x2d6e1738b598c92 0x9345aecb0502a5)) (q (w 0x10042814b5f80ea 0x2d8e03a824c96c3 0x2262504ca090c4d 0x2ec32d4b6589ce) (w 0x17dc21685f511ba 0x6c00b813c8177 0xf2c15e8ad096cf 0x2cc0784b69879a)))) (q (q (q (w 0xf3c15f838696d7 0x13dc3384b6d8796 0x2dc613782ee96df 0x2dce13a86a30ca6) (w 0x12ca5bac08f014d 0x5dc4e54b778a76 0x2d4c3ff4b7982ea 0xbae175862a8fff)) (q (w 0x19c25a9cafd0295 0x2df636f8b7b89fa 0x2dfe12a8259074d 0x2e06007800d0279) (w 0x10625c1c61704c9 0x2d4c25a4a6594ca 0x2dba5a9c1c701a6 0x284c3e14b858dbe))) (q (q (w 0x2e1e2ed86931427 0x139a5c4c31d06c1 0x1cf41244b8b8aee 0xb445748ac0971b) (w 0x4c425184ea95d3 0xfa44cc84b4971f 0x25fc2594b918cc6 0x241c568497f923a)) (q (w 0x16043634b9386b2 0x2e5e38e814a972b 0x2e661f486630969 0x9924d6c9ad1099) (w 0x2e6e1aa835d046e 0x19d429d8acd0d29 0x4044d64acd8cbe 0x34c56649ad81ea)))))) (q (q (q (q (q (w 0xb4c11582ee959b 0x17c1874b9d84b2 0x86c17b4b9f80ba 0x2e8e49784149743) (w 0x18aa5d2c7ed0fad 0x14c0b64ba78fa6 0x5bc01782f29753 0x15b448d4bab81ce)) (q (w 0xd3429d89f4975b 0x2ad434c49f581ba 0x1fb43e14baf896e 0x2ec63dd87c68f87) (w 0x1a8a5d9c9e90ba5 0x1e9426b4bb58bf2 0x2ee61f484b4976f 0x15ec2e24bbb8922))) (q (q (w 0x20c0428a48977b 0x67c0d1817502e6 0xfe42f240858392 0x8bc524c60d0393) (w 0x1b142f0830a977f 0x17ec5c34bc1871a 0x15b442e4b8787d2 0x27d25e1c8f9121a)) (q (w 0x12da4fac7990ea2 0x178c1874bc593c6 0x1b7c3384bc789d6 0x2f2e28086709793) (w 0x5a25e6c7db0f89 0x2d125e7c16d005a 0x2d1617982f1063a 0x18b43c0cba50f01)))) (q (q (q (w 0x2e9603984830832 0xe145e8c2930799 0xe125e9c35715a2 0x2f561e583cf057e) (w 0xe1415e808f0549 0x2f541ab8ad117a6 0x2b4415f83ce854b 0x8045b48391070e)) (q (w 0x2f5e32982f097a7 0x12d428e80c30d4a 0x2ed42ed4bd9895e 0xbdc178821b0ca6) (w 0x182c13a83ce976b 0x1a8c35284470b66 0x19243a982e897b7 0x1f143cd8a710f76))) (q (q (w 0x14ec06e87db095e 0x1e6e11083e913ea 0x9923e2c2370615 0xe341854bdd8706) (w 0x2f862788b1e97bf 0xb6016802f05ed 0xa6c184805b0479 0x17c435189068613)) (q (w 0xf3c13782650bee 0x27725f1cb931582 0xbdc16989dd852a 0x132a5f2c3cf05e2) (w 0x25ac3164be781d6 0xf0c5ba496b8d22 0x2a2e54584ae96eb 0x2fa62f2864f0d89))))) (q (q (q (q (w 0x2f9a5f5c4830831 0x1bbc0054bed8936 0x2fbe33a896a8ddf 0xc3a5f8c0730831) (w 0x14045e44bf38476 0x2fde15c882497eb 0xe9a5fcc66916a9 0x20c04d4bfb863a)) (q (w 0x258e1ba89628107 0xd821cbc39d072d 0x62c0cf4bfd84ba 0x1e4c39284b5095e) (w 0x1e7c3d188010fda 0x198c24883e909b6 0xa7e14f830a8e4b 0x1e7e33f839d0d8a))) (q (q (w 0xb4448b829b061d 0x2fea5ffc2650f47 0xbca5fdc9170f46 0x340a04aeb95d6) (w 0x1e9c2704c01801e 0x2bcc20a4c03900e 0x301e3c0862a980b 0x5b2604c3630621)) (q (w 0xcbc5d04c0b8b5e 0x14ec32f89629743 0x17ec54f4c0d868e 0xd1c4b14c0f8cba) (w 0x16e40b74c118a76 0x1dce3ba87729827 0x120c3164c158766 0x30661cb8916982f)))) (q (q (q (w 0xb0260dc1cb0e49 0x1f045fd4c1d84de 0x307e16882f10f46 0x245a610c2b91015) (w 0x1e7c5254c23871a 0x2a74362479f85a2 0x309e2f086c8984b 0x206a614c2b91045)) (q (w 0x8dc5684c2b8572 0x30be5d8871a985b 0x175a566c4911599 0x52c323871b1762) (w 0x2ec60e3866316a6 0x30c600a800d01e1 0xc2a619c39d0f89 0xe6c3e24c3580b6))) (q (q (w 0x2e1e32f8b86986f 0xeca61cc21b14bd 0x120c4054c3b8396 0x30fe2f184ec987b) (w 0x2a72620c5470991 0xd4c1324c438532 0x9d43514c4586b6 0x312632986c4988f)) (q (w 0x132a4bfc49112fd 0x17843624c4b8062 0x17ec56983b2989b 0x314615c8814989f) (w 0x1ca25c3c675170d 0x19d45aa47298eea 0x314e1a388b496ab 0x3156361864f0bc9)))))))) (q (q (q (q (q (q (q (w 0x315e5aa837513e1 0xb4462cc1231335 0x9941cc86c698b7 0x17c43514399953a) (w 0xf2c1788be50ca6 0x15b448c4be586b2 0xd413c822a98bb 0xc2610a830884f3)) (q (w 0xb6a13cc21304f1 0x17dc34442db842e 0x10261ee84088d13 0xfda1fac3db07e9) (w 0x85411e43f787b6 0x186e2f9861a847b 0x8aa305c5f10c15 0x84c114422b8426))) (q (q (w 0x8b6109822c8453 0x27725f6c4f517d9 0x83411a49dd8426 0xffe1ea83fe846b) (w 0x2842309c5eb0c25 0x199c5634a11911a 0x26e633589b8958f 0x2c6262fc66514e1)) (q (w 0x197c5bb4b198222 0x2d563348b5496ef 0x2dca4fac65f13e9 0x19a462e4b7386ba) (w 0x253e335894e98bb 0x26b2505c3db1415 0x9845ce49ad820e 0x1b5e36b8bd2973b)))) (q (q (q (w 0x25025e9c1f517a9 0x197437b49418cba 0x11662b584588def 0x2a5a3adc66b0eb5) (w 0x197c5464a978a6a 0x2e9615c8ba4951b 0x315a5eac65d189d 0x7d41524c4f8cd2)) (q (w 0x1f063d187c0854b 0x2f6a3cdc6610f35 0x34c5d84bdb8dba 0x1bae375800a9763) (w 0x2a371c6e30015 0x1c24058400b8dd2 0x1ba639f82528163 0x9b2129c74304a5))) (q (q (w 0x1d8c18d426d8e92 0x1c263c4841a8637 0x106a39fc78d0835 0x1e4422d441b8f1e) (w 0x14263d5850888b7 0x19323a1c7e30c99 0x1fa432647498fca 0x19363f3864c8ec7)) (q (w 0x2c2391c8010e45 0x200422d40b19002 0x1426400850888b7 0x1d0a18dc7f50635) (w 0x1f6c38247438fea 0x9b63ed826c8e0b 0x1c6a3a4c7ed0e91 0x1eec393471b8f76))))) (q (q (q (q (w 0x1c863ba87208e4f 0x1b8a383c7750e0d 0x1fbc37446e38fde 0x1c263f787088dd3) (w 0x1de2396c7eb0e59 0x1f3400547758fd6 0x94e3e682528017 0x1baa381c7af0e05)) (q (w 0x1ebc39f46eb8f5e 0x1cc63b387308e7f 0x7a3b3c8dd003d 0xf7c00f4425884a) (w 0xf6e1ed801e87bf 0x7a3bcc86f003d 0xf4400f478991b6 0xf761ee801e87a3))) (q (q (w 0x7a1f0c3e1003d 0x10ac00f441f883e 0x1e36466801e8857 0x7a3c7c8bb003d) (w 0x239400f479191c2 0x1ebe468801e8f57 0x7a3ddc8a9003d 0x235400f47cd906a)) (q (w 0x1f8e44a801e8fb7 0x10ba00fc819003d 0x4c217401d803a 0x6600c842e8027) (w 0x1de2217c8850ecd 0x220c3c447678412 0xf4643883d08ef3 0x1e321f0c21907c1)))) (q (q (q (w 0x21ac3c7478990ea 0x1e3e44487908f1b 0x1eba3c8c88d0f55 0x219c3dd47ab90f2) (w 0x1eee41587cc8f5f 0x1f8a3e6c87d0fb5 0x204400f47db90c6 0x1f8e53d8310803f)) (q (w 0x28aa22cc66908b1 0x76453947e58cca 0x1e6e1a6879a8fcf 0x1e323f4c22116b5) (w 0x176a3f5c127023a 0x274417147ed8442 0xbc11547ef8442 0x1fba3fac2f315d6))) (q (q (w 0x1fbe33289df1246 0x19043b589230ba9 0x8842fd8aa1076e 0x4741ed48018cca) (w 0x2d641714811824e 0x1ff43fb87550f86 0x198411085fb0d26 0xdb408883009033)) (q (w 0x21be32e8a1e906b 0x202444ac7610601 0x15cc2be80189153 0x233613f86a49177) (w 0x110c32888d18c16 0x151c4a984c9099e 0x21bc0c6869091ab 0x200c3948939033e)))))) (q (q (q (q (q (w 0x15b41be8bad1012 0xbc20c6c5fb0cea 0x194c3438aeb06c2 0x23761cb830c91b7) (w 0x238615d85fb182d 0x290436382a30745 0xff437248e58cfe 0x254e26d84d90932)) (q (w 0x28ae1ba836d116d 0xf6a468c8d10d41 0x29ce267897d093e 0x632058c1730161) (w 0x253c48e418d8cba 0x49c08e87da94f7 0x93c527862c9543 0x1b241388c42949f))) (q (q (w 0xe4c1e683cb0d8e 0x2d6e5e685d496b3 0x206417186410ea2 0x310e2fd82210cca) (w 0xf2c15e82bf17b9 0xe241e64bdd879e 0x315e5ee8c45057a 0x200615b83411001)) (q (w 0x206640c86451885 0x13aa621c1eb1529 0xcbc1db4c6181ea 0xa54150809e98c7) (w 0x319e01c82ee98cb 0x9945cecb9d05a6 0xf3c1e58b73052a 0x11fc3164c6997ca)))) (q (q (q (w 0x17ec1db876f0fb2 0x19043484c6b856e 0x197449189390baa 0x12542498a4698db) (w 0x31c606984b098df 0x1d4639c47f0831 0x14bc06984b898eb 0x31e657e84b098ef)) (q (w 0x14bc0698c7b82a6 0x2b26564841898fb 0x1ef42e8873d049d 0x7ac6218ac915ae) (w 0x31fe23f8075056e 0x191c17b821b0bad 0x198c25884af0186 0x320e13d860a9903))) (q (q (w 0x32064ce89231901 0x320a642c1eb18d5 0x154c2774c87888e 0x267450382e49913) (w 0x9d44e94c8b93be 0x19c24e9c6a90d4a 0x19fc3634c8d89e6 0x31a61ac8c68991f)) (q (w 0xbc401c827b0455 0x1aa4352865305de 0xb4c5ce82f09923 0xafc15e8264973b) (w 0x93c03180a8857f 0x32562ab8a029927 0x54a64bc65109d5 0x270c3164c99819e))))) (q (q (q (q (w 0xbec12649c38b52 0x1abc2d34c9b82a2 0xadc1db4c9d8c56 0x8341058246993f) (w 0x1cf438e8c9a9943 0x1ef43ef8c9c9937 0x464005870c993b 0x31c08cc04b0017)) (q (w 0x54c0a8824d01aa 0x328e39e8ca10e3a 0x291e11185fd148d 0xc02652c1030ddd) (w 0x32a607c8ca7859e 0x4dc655c38b0619 0x168a657c2d1195b 0x162c6474cb18aae))) (q (q (w 0x31c07b814c9967 0x257c49084b2996b 0x168c3d987b1133a 0xc0265cc51d196f) (w 0x24c4259864b0c7a 0x53438a8713133a 0x86c17a4cbb81fe 0x12d42eb82d10186)) (q (w 0xf5c1e983d9114e 0x32fe34186a4997b 0x1b442c58393191d 0x32c62918cb09983) (w 0x93406280cf0231 0x1cf438e815302a2 0x330e01e83f48233 0x3e607c80c50299)))) (q (q (q (w 0x331607280ed07a1 0x1062663c4470d49 0x3b42644cc98f02 0x31606286ea9997) (w 0x4c00c801d0f19 0x93c2e8862c999b 0x333e03a847f0832 0x1062668c64505fd)) (q (w 0x335603a8cd387d2 0x1e4266bc2330605 0x336648580130032 0xf1a66dc6d1191d) (w 0xde435a4cdd8716 0x82c10885d486f3 0x338610d8ac099bf 0x3292671c1371099))) (q (q (w 0x54c07c8151019e 0x32964af871281f3 0x1ec43b0895f1299 0x17ec2e9494d8f7a) (w 0x33961e983d911be 0x2412673c52d0b51 0x33a62f485ef0d26 0x23bc675c67510dd)) (q (w 0xe04129876499db 0x30c2644381862e 0x33be2c484ec8ecb 0x2b5a678c6790d29) (w 0xa243594cf388fe 0xf4c2574289850e 0x1b444db4cf587ae 0x33e6061815299ef))))))) (q (q (q (q (q (q (w 0xa1c1428cd10511 0x334601485da8513 0x323a67dc2d105e1 0xf4c55d4cfd873e) (w 0x1c4420d4cff87aa 0x340e2f685d49a03 0x2e6e10a890b1735 0x341609c81310f1d)) (q (w 0x92a143c28705fd 0x33c2683c20d0416 0x2b3c3484cf1866a 0x1ac06a81529a13) (w 0x34361ac8cfa9a17 0x1b1a687c0390455 0x19241804d118b16 0x345603a824a9a27))) (q (q (w 0x2b02668c22319a1 0xffc20b4d1786b2 0x346e32986a49a33 0x17ac3584d1d85ea) (w 0xcbc1d84d1f8bde 0x348e2fc86a09a43 0x340a692c075082d 0x2b3c3494d038bd2)) (q (w 0x349e2398416959f 0x2c4a694c03d07b5 0x1ac1274b1380ca 0x3b43c74d2b8446) (w 0x54c582824e9a5b 0xd644448b929a5f 0x34c61b186b49727 0xc4a694c2131a51)))) (q (q (q (w 0x154c2764d33826e 0x33364628ccc9a6b 0x34d269bc21b0bb5 0x17b42e94d3587f2) (w 0x19f43594d398bd2 0x132c22085509a77 0x34fe5ce82649a7b 0x35061ff87750f15)) (q (w 0x350e2d1891302a1 0x351615482af0e89 0x7400980190f55 0xe2c1e44d4791ee) (w 0x35245b98d0e9a93 0x343e1ac8d0d1a2e 0x28ee2d38a3b0831 0xed46a4ca2d0499))) (q (q (w 0x3536118836b1a97 0x92a51eca3d0b51 0x124c2574d4f845e 0x34fe5258d3e9aa3) (w 0x354e38b876d0761 0x1ada6aacb1502a5 0x27bc35bc6b90c72 0x19144dc46b9876a)) (q (w 0x355e498895f0602 0x10626acc7b90b51 0xffa6adc7190f06 0x1e2c38e87751626) (w 0x2b242d483e70f7a 0x155c2b08075147a 0x357e4af86b49abb 0xf226b0c3e918f9))))) (q (q (q (q (w 0x1aa26b1c32f06c6 0x8ac13d80c31972 0xb445608ae905e2 0x1a241918b9c9973) (w 0x132c22083f48647 0x3c0728d658992 0x28965128a809acf 0x15944864d6986de)) (q (w 0x1db46904d6b90ba 0x5443c4871715d2 0x348607a81390262 0x35b65608ae90455) (w 0x35be0a98b050495 0x245c5fd8b7f1ad9 0x35c600983f497f7 0x35ce26484cb0882))) (q (q (w 0x2a3e29a8347151d 0x1cfa6baca9f0761 0x35326bbc5610aae 0x24cc17e42a98552) (w 0x155c3c5493382a2 0x34c65b4d4d8ac2 0x28b41d64d798a5e 0x35f63bd83fe9af7)) (q (w 0x8446838ae50bad 0x7466c4d7f8416 0x1e0c55d4cd99216 0x19ac3594d818f32) (w 0x132c28e8b329b07 0x2cce24d84f3098e 0x3616478858b10a5 0x19ac498895f1439)))) (q (q (q (w 0x126c27984c8943b 0x31861fc8c609b0f 0x3626471858b109d 0x26da6c5c1371335) (w 0x1e0c5624d8d8d9a 0xfe407a81510e32 0x126c27984e709d2 0x2c1658281509b1f)) (q (w 0x8bc07a8d91849a 0xb446c9c30b122e 0x352c117830e9b2b 0xb446ca83631a42) (w 0x363c690c8ab056e 0x1c5c557830e9b2f 0xed46a5876d045e 0xedc1978cbc9b33))) (q (q (w 0x1dcc651899d1246 0x198c66a87870efe 0x352a651c2b708fe 0x6740a84cbd845e) (w 0x1e1c3b9871d076a 0xadc1f48cd51476 0x1d46cb8ca308fe 0x328e6b088bc833b)) (q (w 0x67603a819d1b1e 0x2cce59983e31475 0x3b452f4d9788fe 0x34866cb8d209b37) (w 0x1d46908d971179 0xfa423f8a3a9a43 0x154c03a8d211b3b 0x1b34647419d833a)))))) (q (q (q (q (q (w 0x17e428e86f29a43 0x367e33f8d8d0d4a 0x1f7c47785fb0c59 0x36861b18c9b1a42) (w 0x293451c87d9199d 0x23c26d1c76d0ede 0x368c1da836f1b42 0xed26d0c47f056e)) (q (w 0x368c3c38da59936 0x368423f82b719aa 0x1d46c78ca31b1e 0x1dcc6d24ca3833a) (w 0x368615b85a70f7a 0x369623f85531665 0x22f46d3c3e91475 0x154c23f8da11b4a))) (q (q (w 0x6760ce80751946 0x282651c45d0915 0x2b420dbc1b70356 0x2f4c1528b690546) (w 0x14d42d142a583ea 0x369603a8d609b43 0x242a6a7cd4f061d 0xbba6d4c5f70d86)) (q (w 0x36a26d5c2170426 0xfa45644da98be6 0x1d46c78a210a5a 0x36b61d4898508fe) (w 0xb441c68c2717bd 0x1b22613c8ab11e2 0xd5c56883870c2e 0x309e6d28c269b5f)))) (q (q (q (w 0x185c3298b7104c9 0x36bc36486c70792 0x262c29a88ee96e3 0x158c6a04db18a3a) (w 0xf9c6d885a10ab2 0x1e0c3da8ac50832 0x24cc38c87170466 0xe4c42980ff02a2)) (q (w 0x36bc5ce8b7106c6 0x23ac46588f108fe 0x358403a8da910ea 0x36b46468c2700ea) (w 0x1d46c74559833a 0x309e48985a696e3 0x30c2b28d4182a6 0x35866578cfb10a6))) (q (q (w 0x197433a8d5d1279 0x35844558d5d8a6a 0x11fc46588eb00ea 0x363e36d88ef0bf6) (w 0x35663fd85351ab1 0x19746c7832f143e 0x1b6c477847f0cea 0x6742ac8b711b4a)) (q (w 0x363e2b28d7896e3 0x232c47585fb1ab9 0xa944294d5d88fe 0x54466780ff1856) (w 0x1c7439e8a390fb2 0x16a43de87b50f6e 0x35744778c910a3a 0x21d403a8d611156))))) (q (q (q (q (w 0x333e646847f11da 0xd646768d5911dd 0x323423f8ccf065e 0x356632c82f0999f) (w 0x15645b88da5199d 0xfa45104559833a 0x11fc03a8b331476 0x309c0a84b338752)) (q (w 0x308c45580ff16e3 0x154c6c288f108fe 0x11fc2a98da69abb 0x19c427180751aba) (w 0x2cce2a98b33191a 0x4d46aec40709d5 0x154c03a8d969ac3 0x287c0ca893c9b0b))) (q (q (w 0x19d432e85fb02a6 0x1ecc477871d1272 0x28ec2d383e90f7a 0x361403a86db08fe) (w 0x1a8a50fcb330aa6 0x16826c2c653190e 0x367466745a18f66 0x154c5998a1f00ea)) (q (w 0x1bca0cec19d0ab2 0x1566331852d0bf6 0x174a50fc6751279 0x198c6cf4b339246) (w 0x214c152881a999f 0x6726cbc87511da 0x164c273419d83be 0x367e1a38c849b3b)))) (q (q (q (w 0x36963b489310601 0x355a6d6c6450c72 0x19ac4a64d578cd6 0x36be33b8690929b) (w 0x180c569cad3076d 0xd1c5694db1868a 0x2b4e32e85fb0a6a 0x2bd26d9c36f1aad)) (q (w 0x267c2584af58e2e 0x36cc3b483b49b6b 0x1aec32d4db786de 0x1aee5c784e707c2) (w 0x12ca6dcc32f18d5 0x36f62d18dbb933e 0x3632633cc6705e1 0x1ee42d14cc7998e))) (q (q (w 0x370625183de9b7f 0x22b26e1c6750d61 0xd8c3ef8d951936 0x368c2fd83b50c5a) (w 0x1b3447c847f056e 0x65a64dc07503d6 0x1e7c6b647218e42 0x367c4c488f89b2b)) (q (w 0x368c28e83b7065e 0x7ac64d82b718fe 0x32724c4c19d117e 0xed41b783750232) (w 0x23ec23f82b71b46 0x233c43b80751312 0x4660ce88bf03d6 0x3654351827b1581))))))))) (q (q (q (q (q (q (q (q (w 0x1e7e366867f0f3e 0x20724c4c0ff10a9 0x11fc5434c7f854a 0x1fec3dc8a94950f) (w 0x23ec33a81df0d22 0x14d42fd865d0daa 0x23ea64dc19d0232 0x2a1c33986751782)) (q (w 0x6742fd865d05a2 0x2152543c1191936 0x31fe0e981e918fe 0x21e447b8c9b150e) (w 0x32e2543c119033a 0x239c1e4866306c6 0x23ec2618b730aca 0x32446b681c510aa))) (q (q (w 0x343c686879f0ce2 0x23e436d835918d2 0x46443c88f7150e 0x14b437b4a87833a) (w 0xa944c481509973 0xae43de881d0e3a 0x1d429a8cf3152a 0x22b408c887911ee)) (q (w 0x326c0ce85fb150e 0x21e447b8c7e99e7 0x67464d8cf318ff 0x2c4c6be4c9b8232) (w 0x351c38e80f90896 0x152c2a18a3d0f7a 0x140c03a847f152a 0x233c43b85970286)))) (q (q (q (w 0x31fc64886710a3a 0x326c47c86db06b2 0x67408c8a87115a 0x2a1e0698b7681f3) (w 0x19741f386070ba5 0x31fe67a88ca96ef 0x247a64dc3f909cd 0x103a48fc60707de)) (q (w 0x292679c3d507a6 0x1a4a687c0a70056 0x4c1ee4d958682 0x132c2a2853f0166) (w 0x10226cfc05d098e 0x368e02e846509ca 0x2026e2c4fb0ce1 0xae05280a70056))) (q (q (w 0x19c26e3c6d90ce1 0x4440c64dc98da6 0xcc2248080831b 0xce05080a704e6) (w 0x9ce2fd86751411 0x1a0c3d183a70619 0x19a43924a0985a2 0xb441874dcb8ada)) (q (w 0xdd42b687249b9b 0x14046e34dcf8396 0x374e2a989b89ba3 0x26bc3e186f1096d) (w 0x33244704dd58fee 0x191c5d74cc98906 0x190c34c4baf8c82 0x2f344fb87f9096e))))) (q (q (q (q (w 0x375e5d785d30f8e 0x26c26ecc9f7096d 0x12326edc4f9024a 0x14046e44ddd80f2) (w 0x37860188be69bbf 0x19c26f1c75505d1 0x1b6c3384de58daa 0xc3c029816a9bcf)) (q (w 0x37ae32184da9bd3 0x26862d189a109b5 0xa546f6cca30145 0x81c1d384210102) (w 0x1afc0d7859316fe 0x17c02c82d70622 0x13ac2748b9f0806 0x37be11d8a048807))) (q (q (w 0x200a201c49b0805 0x24643f9c6750fe6 0x2c6a6f8c535069a 0x1e40b74df38da2) (w 0x4ac50284ea9beb 0x37e6242862c9bef 0x37ee15d848515ad 0x1dc0f7812102d9)) (q (w 0x18ac56a85a89bfb 0x380601e822a9bff 0x380e0b4805102dd 0xf40b783c505ed) (w 0x24ec34d4e058062 0x381e575822a9277 0x1b6c1e54e0985e6 0x383631886b49c17)))) (q (q (q (w 0x167a707c5fb17dd 0x123c6444e118f62 0x7642af85a69913 0x2ace3318ab29c27) (w 0x1b1270ac3a10d8d 0x24b426d4e178c2e 0x386e33489189c33 0x13aa14fc2a3053d)) (q (w 0x1a7c6c34e1d8936 0x30d448b4e1f991a 0x190c70c4c3585a2 0x19a42d387e70f62) (w 0x31c61f48c709c33 0x8dc30b8c4917bd 0x263e4c785a29893 0x1ac2710c6db1919))) (q (q (w 0x4143774e238c1e 0x1e2c20d895301f6 0x389e13a83c89c4b 0x183c1fd845908b5) (w 0x2a7222cc95f125a 0xe5c36486c7053e 0x7d415f83c6853f 0x2c7e2798b1e88b7)) (q (w 0x13ba714c6d50d8d 0xc3418886590bc6 0x1c45f54e2b826e 0x1a0c13d8bfe9c5b) (w 0x1a0e56086a50d52 0x2776560838313b9 0x12d25ffc77d082d 0x80462b4e2f9766)))))) (q (q (q (q (q (w 0x38c649684dc98af 0x3872670c32f19c1 0x15ec5fd4e1d8272 0x2e7c27b813909da) (w 0x1bc425a4b9f85a2 0x38d61f484b09c67 0x14842aa84971341 0x83410782fe9c6f)) (q (w 0x38ee08384dc9c73 0x38f63a9871b0299 0x33fa71fc3411031 0x1b7c2e04cff8f06) (w 0x131c01d84c89c83 0x1d40ef8c7c9c87 0x234c63ec8331196 0xf4c27b84fb09e6))) (q (q (w 0x31e663c814c9c8b 0x391e06981df0a5e 0xd1c29d81dd1ad1 0x22e44718d698cbe) (w 0x170472086d311be 0x69472388d31b8e 0x229c1e981430276 0xf4472188cb01ea)) (q (w 0x144428a84e9016e 0x28944714e498a2e 0x392a726c6d31c97 0xdb41a38e4d0d8e) (w 0x39060ff8e409c97 0x60419381cb1c95 0x213c28a85190a76 0x37742df4e4b8cbe)))) (q (q (q (w 0x392c45c4ddd82de 0x14546e388df1c82 0x145c2888e431196 0x238c2b28db69c97) (w 0x76433886cd056e 0x2a3c6d6890e9c9b 0x393446f865f068e 0x67a487c36d03b2)) (q (w 0x1594404872906fa 0x379447181cd126e 0x243c45c8de711be 0x4944278e4b11a6) (w 0x390c4658e491066 0x13a407a80b707a2 0x145c0b888a71c8a 0x2eaa487c5110a2a))) (q (q (w 0x197c67a4a8f858a 0xb546944dad8a5a 0x532722c2f705e2 0x7ac0a64e4981a2) (w 0x13f466284c89c97 0x38ec67f87a49c9b 0x233c33683d507ae 0x15b44a784e099ff)) (q (w 0x34c29784b09c9f 0x394e05a83d09ca3 0x39562ae836f129d 0x1b6c36688b911c6) (w 0xf541eb8e3b020e 0xf545654e578cda 0x39663c18acb87a6 0x38544274e5b8f4a))))) (q (q (q (q (w 0x1374531811111c6 0x9fc19082651cb6 0x21c41ea86a10d4a 0x145428c83d711b2) (w 0x36b270ac66d0a22 0x13fc72c88cb0f32 0x385446f8e5d8ce2 0x243c4678cff1066)) (q (w 0x79454a4e5f914e 0x298c47186d51172 0x1e4c4ce892d0f66 0xf5c1ea8dad0a5a) (w 0x13247218e529cc3 0x398e288851709fe 0x398447186cd11bd 0x398c46583d50f2e))) (q (q (w 0x14ec6ec8b2a8f2f 0x1b6445c88df068e 0xf5c3cb88d31c82 0x199c288851507a6) (w 0x19c473188cb1126 0x20cc46780c301ce 0x1e5e453890f19fe 0x1fc41d78aab0d65)) (q (w 0x1d0c3f0876b1006 0xf641eb82c70682 0x213a555c36f0cea 0x37740f98c119822) (w 0x22e447188df0cbe 0x376672086d30db2 0x26e4318852f095d 0x1e843d3899d100e)))) (q (q (q (w 0x22e44718a630aba 0x398446f86db0d9a 0x1e5c3388dd911a6 0x109c1e983d707aa) (w 0x233c28885150842 0x33fc4198e631196 0x2b6a3cbc8a7121e 0x11fc53187a50f06)) (q (w 0x398446f86cd11c6 0x14044698ddd9cbe 0x232c46783d707aa 0x243c67f88331cc6) (w 0xf546ee4e5f914e 0x398c46588cf07ae 0x229c4878cff1066 0x237c606884e9bbb))) (q (q (w 0x1b4c36c817f11c6 0x233c3cb867107a2 0x390445c8e631196 0x33fc4198ddd11a6) (w 0x144472f88a7121e 0x37642e0417f8a2a 0x2d542b68c028f2f 0x19b41eb83d50222)) (q (w 0xf5c1ea8e3a921f 0x7942d14c038cda 0x33d2606c55d0a5e 0x26d267ac65f0a76) (w 0x14047204dd98db6 0x39060748e529bbb 0x2682729c0e707a1 0x44472fc55f039a))))))) (q (q (q (q (q (q (w 0xf5c1ea89669cc3 0x126c27a895c92cf 0xf5c1ea8e4e92bb 0x15f43644e4f8222) (w 0x7400983d09cc7 0x399e06e82e49ccb 0x60a734c321030d 0x12045644e6b83e2)) (q (w 0x394e05a8e529cdb 0x2c6a737c8950f51 0x39ce1d08e718c2e 0xe64663858d0025) (w 0x60c12c825d0642 0x1b3446c8871030e 0x39de1e88e758cfe 0x41c531855d129d))) (q (q (w 0x139a73cc3d707aa 0x60c00985890802 0x13cc24d8e430a96 0xf4446c8e79119e) (w 0x39de73b88e306de 0x390c3288e690d49 0xf4436c84fd0a8e 0x1dac4918c5e9cf3)) (q (w 0xbd4449833f0762 0x3a41ec83d31a52 0x2a644674e7b87a2 0x132c267849b0a3a) (w 0xc84471836f1cf6 0x13fc0c38e7503ca 0x234c73b883301d2 0xf441eb83d51cf2)))) (q (q (q (w 0x12dc3ca83b09cef 0xf5c06e833f0cce 0x319c449479587a6 0xc84471836f0f2a) (w 0x61c73a852f03ca 0x8fc63d47959172 0x1c3408b80d7158e 0xcf4144856504a6)) (q (w 0x29b4180867d0b46 0x1f843d983b1076a 0x1dcc3b0875512be 0x12bc3ce8793133a) (w 0x21b41eb83d51532 0xf4c004800511ae 0xb1c1b7866b07b2 0x24b458e40058cce))) (q (q (w 0x13ec25788cf0f26 0x261e983d707aa 0x94e1ec83d314e1 0xf5c2578799179a) (w 0x238a144c66707a6 0x19cc33f87e10cd6 0x29ba386c3d907ae 0x1a9436688e3047e)) (q (w 0x54c494832f0e1a 0x1e4c3b0871d0eaa 0x35c25a89e70f3a 0xb1c1e983d703d6) (w 0x1f64316423f8cce 0x188631086b691af 0x1ec440383b50b4e 0x1ea449687a70ee6))))) (q (q (q (q (w 0xeda494cb1d0aba 0x29be3c389e78ee6 0x39dc465879507a1 0x1e56453817f1172) (w 0x1b6433f83a11729 0x7740698c7894e3 0x14044678833020e 0x205a58ec3d309ee)) (q (w 0xf4c2e28487174a 0x39d628e8b1d0afe 0x205c069807118f5 0x7140f981f71066) (w 0x15242fc80131cea 0xcb435286a30a3a 0x1b6473481870306 0x39dc465879511a6))) (q (q (w 0x5fc45383d311b2 0x1b0a3cac8b907a2 0xcac0c34e758c2a 0x12d23cac17f0f2a) (w 0x199c06b870d0f26 0x1c3616383d307ae 0x121c2e24e779196 0xb9c3aa87c89cf3)) (q (w 0xf4c11085d91cf7 0x1a8c2fc866507b2 0x25240a64e7d8db6 0xb1c0688e7c9293) (w 0x20cc73583ca9cfb 0xc9c63388931cfa 0x61c1958321065a 0x229c1e887950db6)))) (q (q (q (w 0x27403d432b82fe 0x13fc1e483cb02d6 0x3444a48926813b 0xbc46468893119e) (w 0x1e5607f81cd07aa 0x249e274846509d5 0x234c04e87951065 0x31e204ec6db0a8e)) (q (w 0xbc4449479587a6 0x3fc0e387949293 0x7fc1e5479581a6 0x232c2a787951066) (w 0xc9c0be884f013a 0x2f405b80b5001e 0x276223851d0db6 0x5f628081ff02d1))) (q (q (w 0xf2c1e7829513fd 0x6123cac8d910e2 0x233a4ffc79503e2 0x7e42a78c8d1612) (w 0x224c0e2818501a2 0xf5c1ea82f10f2a 0x1e564ff8833088e 0xf5c1ea866d09b9)) (q (w 0x2c2627984e893ff 0x1a94351809d0f29 0x27605e80b50db6 0xdb407f894d0b45) (w 0x234c42788e303d6 0x154c2bb85890b0e 0x2c2427b8b608f2b 0x50c3ca84e909de)))))) (q (q (q (q (q (w 0x232c11f88d296c3 0x14743528d870db2 0x320c353423f96c2 0x13dc08c88d296c3) (w 0x2d8428e879509d2 0x134411f889305ea 0x2dc05f80b51172 0x8fe46c801d017a)) (q (w 0x8fc41984fb124d 0x2dc05f88d9003a 0x14bc0f28ad8847f 0x361c36c88cb11a6) (w 0x1e5605a83d50d4a 0x164c5b0c1a902d1 0x1e542a484471b1a 0x2fc05a84fb09d2))) (q (q (w 0x252263cc41d016e 0x36340f588e3000a 0x152c22388d31196 0x20cc3ca851d0a92) (w 0x2f405a823f18f2 0x2a6447140059172 0x111c4698d8d03ca 0xf5c1ea851d0a92)) (q (w 0x24a42ce8ada847f 0x20cc3d280090f06 0xdbc53188cb0cc6 0x234c47184cd1cae) (w 0x1a9c36c86cd0886 0xf5c1ea823f0d4a 0x198c59987a08013 0x232c46988e314c6)))) (q (q (q (w 0x132436c86cd0bf2 0xf5c1ea86a50d4e 0x2411f83d907a6 0x1b342c686c68013) (w 0xdbc1b688e3109e 0x1b3473a423f86c6 0x268c54c855311c6 0x19b40f283d707aa)) (q (w 0x15fc73c44438a3a 0x72c0f0884f102e 0x1c7c0cb459d838a 0x199c06e819785ca) (w 0xbc444982c7067e 0x1b642a388cb0b3a 0x5c428e844311a6 0x24a2221c0b5017a))) (q (q (w 0x232c46988e303ca 0x1a9426486d90d9a 0x2d405f83d50886 0xb1c4a44443847e) (w 0x224a2cec7610602 0x13fc17888cb14fe 0x26742ce81071066 0x19b41eb87a90f42)) (q (w 0x153c352459d91a6 0x20cc47184ff0d9a 0x234c2ce8e3b14c6 0x8fc33683d707aa) (w 0x2f4004801d0886 0x8fe46c80b5017e 0x1a94465851d1639 0x110c11f86d909fa))))) (q (q (q (q (w 0x144678009003a 0x2d446c809d1172 0x2c2c4654005817e 0xf5428084fd1066) (w 0x1f843a582e48013 0xb1c19f866701ba 0x2764a483d907ae 0x2404e8c411195)) (q (w 0x2d405e866b017e 0x198c3ff85d2813b 0x1aa446585f90d6a 0x15dc00e85491b0e) (w 0x233c27b84e90aa6 0xf4c46c86d9013a 0x2dc05f80b507b2 0x20ca04ec36f0cd6))) (q (q (w 0xcfc4a4419d833a 0x1ad440487730762 0x13ec63e423f8aa6 0x233c11f84e91612) (w 0x8fe1b7866b07a6 0x1ad44028a3309ad 0x234c0f2823f0aba 0xf5c1ea836f013a)) (q (w 0x2f405b80bf016a 0x298a04ec8e30cd6 0xf5c1ea823f9cb6 0x167627e8e768887) (w 0x20cc2ce8c411ced 0x238c22188d302fa 0x5f617888930cfe 0x361a221c4f71361)))) (q (q (q (w 0x1c34419459d8a96 0x379c27984fb1196 0x2dc05f817d119e 0x27445c82f11126) (w 0x2d405e86730cfe 0xafc03d4005800a 0xe140f883cd02ca 0x21c436d835b030a)) (q (w 0x104204ec32111b2 0x120415a807314de 0x2f619783d307aa 0x154c47183a10385) (w 0xf5404789a31532 0xa24449417d87ae 0x205c0f7817d1496 0x19b446c8871017a))) (q (q (w 0xf5454c40bd8a5e 0x79405e417d87ae 0x140427f88d31196 0x14bc0be40bd816e) (w 0x132428e817c8513 0x348447182891196 0x7cc0d481a711a6 0x2d405e8169038a)) (q (w 0xb9205ec0b7017e 0xf5c33380dd178a 0x2f445c417d87a6 0x61205ec321030a) (w 0x13ec27480b516c2 0x2f446780b7017e 0x2dc05a800f013a 0x394204ec0050642)))))))) (q (q (q (q (q (q (q (w 0xdbc1d8876b133a 0x6642218d8911a6 0x232c1e9818503ba 0x13ac232801d0b3a) (w 0x2fc05a88d909d2 0x2f6190832f016e 0x394429787210f39 0x234c46581e501a6)) (q (w 0xf4c05e84f709e6 0x2c2a05ec32f02e2 0x39c447141a987aa 0x395c1d8836306de) (w 0x260048c408513 0x3441448a4b1125 0x21c43b9871d1c96 0x774083832f11b2))) (q (q (w 0x244698e3b0f52 0x232c33683d707aa 0x2d405e88cf0352 0x77c5834009817e) (w 0x41c33683d707aa 0x6a627e8c40817b 0x300c3338c8b0f41 0x2f446981a91196)) (q (w 0x5f205ec0d107a6 0x162400e417d8a5e 0x5f44658b090b3a 0x2f4467844311a6) (w 0xd640c28893058e 0x27441980091172 0x2dc002832f0642 0x236419580b5017e)))) (q (q (q (w 0x65a002c17f114e 0xb1c330834d01a2 0x27622084ca8013 0x126c6c384f31a79) (w 0x27604e84c8816b 0x38ea05bcd3d0991 0x19b41ea83d71cb6 0x224c66280b5119e)) (q (w 0x237c29a81710012 0x5ba004c8d303be 0x39b205ac16b034a 0x18c03c881703c6) (w 0x60c27f83d3016a 0x13fc05b80bf07be 0x14d400488331c82 0x2646988df10e2))) (q (q (w 0x2d63a88bcd0bad 0x229a05ec4011255 0x26002817f0012 0x339205fcda50761) (w 0x36b43cc8bcd0cbe 0x5c646588df11a6 0x5c20bec2b50769 0x1b1a004c0050012)) (q (w 0x26e20b8c32d064e 0x1984555417f8cea 0x377c00441858cd6 0xebc1628a6a832f) (w 0x1f243df87730fc2 0x394c32e8ce5056e 0x19d41b781851126 0xf5c0cb88e30cd6))))) (q (q (q (q (w 0x229c00288df07b2 0x65e32e8ce4830b 0x6a649181a591be 0x2fd445c42899006) (w 0x2aea004c009030a 0xf540d287c70f0a 0x14742df418587a6 0x18b434881c508e2)) (q (w 0x1dcc3ea87f9076a 0x33943e48923179a 0xcae46f865d0bf6 0x1400481851065) (w 0x2608384e0800b 0x61646f828902fd 0x261eb83d50011 0xf5c16386610c99))) (q (q (w 0xa2633a866b07b2 0x38ec3d0892319c9 0x94c1108e7a865b 0xf5c1ea832c88cb) (w 0xcb633688df0cba 0x13a2270c1f70b89 0x60a386c4e700ba 0x145420384eb0366)) (q (w 0x5424d84f30e1a 0xbd444941b3800a 0x248c0a782530186 0x10543c3877f0e3a) (w 0x3d4094883300ea 0x1c7e33183d307aa 0x1c8600280150305 0x1e643cac52f1565)))) (q (q (q (w 0x1c842bd88d31cb2 0x1c860d988cb07ae 0x13dc27d819d11a5 0x964115419d89a2) (w 0x196409a871f0312 0x3400a870d09da 0xb1c06b84648313 0x13ec0ce88331126)) (q (w 0x4d44a3419d8cc6 0x5439084ed0312 0x232c0ce8005080e 0x1c320c4c8a70366) (w 0x6740c485170a2a 0x6cc4658005114e 0x126c279870c8313 0x119602d84ea8367))) (q (q (w 0x676279819d1195 0x61a28bc075147d 0x1c7e3698171002a 0x144436381a70b81) (w 0x604369871f0a32 0x1b4c002801502e2 0x14542c08182834f 0x34841964183802a)) (q (w 0x6c609081b11066 0x60e0028183034d 0x11fc2e989250c49 0x237c30685fb0cba) (w 0xf641e98d210d92 0xadc23f8a18834f 0xf641e985d31246 0x1052196c65d0bf6)))))) (q (q (q (q (q (w 0x18c15b847f180e 0x18342f085df00c2 0x1861e983d51482 0x184288c32d11bd) (w 0x69c0da83931172 0x144445c40618362 0x234c36a86cd034f 0x1840c041b18306)) (q (w 0x5445381b102e2 0x234c0c488cf000a 0x39645db40618306 0x60633683d707aa) (w 0x60c46980610aa6 0x1860c488cf114e 0x6020c1c2891125 0x374c19541b18aba))) (q (q (w 0x6943df82b712be 0x237c45c867506de 0x6c446986d90dbe 0x229c030867111c6) (w 0x233a030c189119e 0x34c25a41b58362 0x1e844ce83d307ae 0x140441982899806)) (q (w 0x6d4288c66311a6 0x234a0dac8cf1196 0x233c0da84fd0362 0x199c06b84b48363) (w 0x61a0dac3d307ae 0x237c2a98e1502e2 0x14044698e5d0302 0x233c00a8cff1066)))) (q (q (q (w 0x33920b8c1b111c6 0xf4c1ea840f15c2 0x18433781708363 0x164538189000a) (w 0xec2030c76114cd 0x233a0b8c34703ba 0x62607a812913fe 0x14561b681d10761)) (q (w 0x259c41981f3109d 0x14661eb83d51c76 0x1c7e46c80191cc9 0x1c7a0b3c0c302cd) (w 0x146a390c5710aee 0x1c7a492c5730d0a 0x2e2a494c57f0aea 0x171a4a3c4010936))) (q (q (w 0x194435049498872 0x268e21c843d098e 0xd1c1d981a90ed5 0x237c40b836f0576) (w 0x7140fe88b911c6 0x16fc6ee86d30db2 0x1f0c67249b18b7a 0x22e41a38a810fee)) (q (w 0x372447188df0dbe 0x233c60888b893ff 0x17145b781ff03e6 0x14746e488e313fe) (w 0x232c46f865f1362 0x26c64d885450a92 0x27fe4d885ab0ce1 0x171c5b781f30b29))))) (q (q (q (q (w 0x28666e48421083a 0x1b7c45c85530309 0x238c4d889ff1432 0x26c450c86d91b92) (w 0x41c737418593fe 0x2dbc46749b18012 0x2dbc6e4859493ff 0xadc6db459583f2)) (q (w 0x233c2bd884f01fe 0x154c335836f1362 0x19b41b689b09433 0x15e42c088cf109e) (w 0x165445c8a1911c6 0x27fa4d8c553038a 0x12dc3c9892d1806 0x232c46f865f01a6))) (q (q (w 0x27fe28e85450a92 0xf4c1eb89b10b8e 0x6144198421083a 0x151414488ca9363) (w 0x16545b785c7119e 0x6144198421083a 0x14742a28c7e8513 0x171c0e28b248b2b)) (q (w 0x1e8438e899d0b2a 0x20cc00481070f52 0x1c4c5924595830a 0x3fc0e8836d1aae) (w 0x15ec2bc884f11c6 0xa2445c8595119e 0x20cc4d886370c7e 0x1452144c553030a)))) (q (q (q (w 0x233c2bd884f068e 0x20143b98a330012 0x22e4335817f1012 0x1b6436f88e311be) (w 0x20cc2a982890da6 0xd145514009830a 0x77460783b08513 0x22e41b78675068e)) (q (w 0x1b6436f88e311be 0x229c0c288330da6 0x14544ff85bc8a2b 0xf5c0c288330012) (w 0x2c92004c8a707a6 0xdbc180418581ea 0x13862c084e08a2b 0x233c4878929109d))) (q (q (w 0xadc19545958e42 0x19d41b785950657 0x1b7c47188df1172 0x2433886d30db2) (w 0x1be44654009914e 0xf4c1ea851d0a7e 0x1be615b83ae8b2b 0x267467a490f865e)) (q (w 0x2423884110efe 0x24a603a83d507a6 0x2494726818311c5 0x1e1449488cb093a) (w 0x229c1e983d50822 0x11c403a8595000a 0x128438641838012 0x38ec49784108b2b))))))) (q (q (q (q (q (q (w 0x60c2ca88cf0cda 0xf4c1eb83d500ea 0x60e0048471114e 0x213c0de808b0919) (w 0x24b428c818912ce 0x626453866d000a 0x11c40c4877d19e5 0x109c0048595119e)) (q (w 0x104607183d08313 0x14fc24e8e430992 0x16562da8670891b 0x238c339836f0655) (w 0x1445389250a36 0xcae6ee88b90d16 0x12d428c80c30f2d 0x1dfc3be899d125a))) (q (q (w 0x10ac467866d19e6 0x165419584a50942 0x62424688cb0cbe 0xf5c43881831066) (w 0x2423888a707a6 0x8bc2f24183884e 0x1e1c39e824d0313 0x205c15c80730826)) (q (w 0x1c7c243846108ba 0x11c41e983d50306 0x248c0cb41838012 0x205c03984130efe) (w 0xf4c1ea871f090e 0x146a0cbc68b08e2 0x60c32786550b2a 0x160048197000a)))) (q (q (q (w 0x1dfc0c1c99d1565 0x121c40b80730826 0x151c2a088cb0e3e 0xf4c1eb83d50a3a) (w 0x193c468419788e2 0x1cf4126822f0bca 0xae403984130f0e 0x121c230845d102e)) (q (w 0x11c41e983d50e3e 0x1a04468432b8db2 0x240cb832b091b 0x1600288df0db2) (w 0x238c427837d1c9d 0x1c7c33685730aea 0x14390845f119e 0x692002c009114e))) (q (q (w 0x104c3bf89231b8e 0x11c41e983d500e6 0x240028489102e 0x260d4877e800b) (w 0x13f446785111195 0x229c2cb800509ee 0x65e56588d2800b 0x333a0d4c783000a)) (q (w 0x290430b88cb1496 0x20cc47181a509fe 0x300c53189230aa6 0x33cc467877f0302) (w 0x21c41ea8671033a 0x229c1e983d711b2 0x234c23f81a90f4a 0x1e146794181800a))))) (q (q (q (q (w 0x6044498c5f0f8e 0x234c23f83d907a6 0xadc3154181800a 0x6a61a082e2833b) (w 0x11fc345800919e5 0xed2004c00511a6 0x1dcc1b7832b83ca 0x11fc6798787056e)) (q (w 0x238c453800511a6 0x237c36d88b90d9a 0x1ada002c1810012 0x3a420840099322) (w 0x104657e814e8303 0x129607584f5139d 0x213a288c4a109d1 0x37a228cc8d30abe))) (q (q (w 0xefc201451b824e 0x17c2d5816d0622 0x49c70e81b300aa 0x1c364ea83128b2b) (w 0x14660fe81ef0a31 0x238a38fc363075d 0x298c28e85f912e2 0x248c4968ab30ba6)) (q (w 0x1dfc3be81b1133a 0xf5c1ea8acb08fe 0x1c8633183d907a6 0x69a3cbc6cd0ce1) (w 0x69e33887970daa 0x13fc0d3823f11c5 0xf5c1ea87211196 0x8fe27f8670834f)))) (q (q (q (w 0x1c862e9851d1a45 0x232c4ce852f18fd 0x19642f184ea914f 0x1dfa494c30d124b) (w 0x232c3318acb114e 0x3a42ca8180914f 0x323424d84cb098e 0x69c46784fb000a)) (q (w 0xd1c4374595914e 0x19d40d28bcd0ff2 0x372436f88e31172 0x374446f85010ce2) (w 0xc322cac59511a6 0x151c26348a78cb2 0x259e07582f2925f 0x25c6018803b02d5))) (q (q (w 0x264602980551bed 0xfda4d8c4210b25 0x8ec1e843f792e2 0x12941a68892939f) (w 0x22e419688d293ff 0x19a44718de51b92 0x1a4428e89ff119e 0x17ec32e863910de)) (q (w 0x60424f809c865b 0x1411d83f507a2 0x157c26b49ff8b2a 0x233a50cc3d707aa) (w 0x286435f8a6b89d2 0x37241cf88d3109e 0xb143f0867511c6 0x27fc5028311061e)))))) (q (q (q (q (q (w 0x2f3449687f9065a 0x25c411f81a50f7e 0x141ec83d709fe 0xcb632e868b0b2a) (w 0x273a1ecce27136d 0x142ca897105b2 0x157453549cf89fe 0xaec24289a90aa6)) (q (w 0xd8c5bf8dfd102e 0xcfc0f289cf0622 0xb4416c889307a2 0x234c2ca89710cb2) (w 0x22e43cb88e31ba2 0x237c00284ff1bce 0x13fc4ff49cf865a 0x27fe27f859512e2))) (q (q (w 0x100e4c8840302d9 0x201c1d986211c25 0x24b43d387730f62 0x100c4678a630f52) (w 0x7941cd884f0aca 0x224c1e88265067e 0xb4416b82d9139e 0x27fc188830f06c6)) (q (w 0x25c446988e31172 0x37443cb8de7047e 0x236443883d509fe 0x237c2ca800507ae) (w 0x1cc40b432d865a 0x1e1426c84150a32 0x94c3df87c7125a 0x297c0b788930cca)))) (q (q (q (w 0x34a40c0803109fe 0x49c08e8811119e 0xf5419680f50256 0x165400283d310e2) (w 0x1b4c28085bc8303 0x238c28e859911a6 0x18bc3348553095e 0xf5c1ea84dd09b2)) (q (w 0x11c40c088cb07a6 0x6041fb859484a7 0xcb42808196865b 0x27dc679825301ea) (w 0x37440d242538f0a 0x1f1c0d388d3034b 0x6940cb41a784a6 0x1e943c187a11246))) (q (q (w 0x13ec1fb4197834e 0x16540cb88cf0256 0x164a0c0c0050302 0x1cb411a41978d7e) (w 0x69e4a88302834b 0x64009801d0f11 0x39c3c4425391da 0x101c6e0432d81c2)) (q (w 0x186a1fbc4ed09d2 0xdec4e544038532 0x18bc180451986ee 0x37c37745958c6e) (w 0x1b346884599819a 0x1eea310c67f0742 0x20fc0098019003a 0x61e19381869023))))) (q (q (q (q (w 0x41c33689510601 0x992193c92d1262 0x1a94350827f063a 0x205e0e38e4884ff) (w 0x213e18087610f39 0x285a471c1870379 0x2baa4e7c675069a 0x1d5c65049ff81ce)) (q (w 0x285e44582b714ce 0x298e107820d0da6 0x29ae1b7855d1419 0x211406181ef02c9) (w 0xc0c41a84b501ea 0x1f1c407876113ee 0x175c03180730f92 0x8341f486631afe))) (q (q (w 0x1244108820b041e 0x13ec27f887710e6 0x82c10781a894df 0x2a8e3d3891c8353) (w 0x197c29687e11c21 0x11fc24886690aba 0x13ec27f887710e6 0x2aae33a8211041e)) (q (w 0x19a42ae8aa30c99 0x1936108820f0922 0x2114551ca8310c9 0x83c10681250256) (w 0x2c0c15c82449597 0xc0c03c875d101e 0x5bc432876700c6 0x7c4091811b0242)))) (q (q (q (w 0x3d4105820f041a 0x1d9c1e28baa960f 0x49c08e8cfb05a2 0x2c1c4228a8310ca) (w 0x83456588770cd2 0x83c33a8a1510c2 0x245c5514acb8416 0x5a40f883bf108a)) (q (w 0x2aac50a88611596 0x222c43d88870cea 0x83436a86df0db6 0x307a551c20b041e) (w 0x2182555c8810412 0x82c1078aab142a 0x1d0c32f88729597 0x21dc274848f0936))) (q (q (w 0x1d643ad85530aba 0x21943358a6706de 0x844107820d1596 0x1d0e33a86ab10d2) (w 0x12443f0874914f9 0x19a42ae865f0a5a 0x13ec27f887710e6 0x84410786750e86)) (w 0x74390d2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,38387453493361538668937248),(5,1744450650320982405170890815881220),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(21,62871669684270893737582734),(22,103366240837765),(25,66800826099900788803485832),(48,15975452360722967052326),(55,1261025489527685137),(62,90719910961286),(65,673463561658670725436381659143),(66,389300641935207681905832887037489739603972),(78,972894631594926228),(88,124824616366435575930191891),(90,1391676063109120036),(91,76170591758970140204089492),(93,1058463574404776087),(94,1148536666665402575),(95,292173496603584993957834391574),(96,7748447747163028619411),(98,122406174359335066235092996),(124,99512312578073),(140,864790640767713305),(179,7969714099905612546069),(184,1441220604597878809),(190,1441187619047473169),(191,14093884498192558989367),(192,1253443),(193,229254349103186),(194,153941761589273),(195,119859586490514),(196,130857051930663),(198,4686035992508094480415),(203,77681749056007523851034782),(206,202317522141249),(210,1787958741967364102),(211,846844682976075229384914812950),(212,11363757363134542028835),(216,138546250383427),(217,122060220833927),(218,1531270607046877209),(219,62871189992352237745176712),(228,130857051668551),(276,98967590576260),(277,11544076420),(278,12080947332),(282,1324087980348203014),(286,100067236438150),(287,17181614233),(297,981901280825409620),(310,128452353101016640017170444),(313,4686036009554215944240),(316,1351821),(319,633901773896631326170330546338),(323,93696104699460627078701094),(324,14020088513050674995245),(335,633902377769191259588846256290),(338,77379886400857008009109649),(340,292764215503224840),(351,8633945523490613641361),(365,837769598330101906),(368,1387141674136010772),(373,210563859349552),(382,1396149973036613654),(386,6715326459403781218327),(388,12819161239),(397,126035017979635242799349786),(401,1144052860663316661),(403,15237433991081979469849),(405,1441205211435089968),(406,7822234722908043788372),(444,115457101795695840444506143),(448,2555846072693576652367855465283614),(450,8633945526239057166495),(451,9408893426020367302818),(455,7969862721992052097160),(459,9408893424920318804130),(460,633902377769191254640641196191),(466,5152281742740121736583994464714894),(488,80273342496835),(492,77380661434330680401559725),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(506,13691822212),(507,8191327264454925795460),(511,1468220762757849094),(513,139654017433777),(516,117661570228358),(520,1535741218305245192),(525,15053020595190753755202),(527,923326993851793540),(530,932334193106534532),(533,986377388634980484),(535,129202415255684),(545,1013428127752511638),(556,15237582613719651319887),(557,579414276066963901515499298961),(562,7969961829224420794503),(582,1153060607593504972),(594,990910129817165977),(595,37783433390988083753369680),(600,1531274456545656852),(604,287231408959917638049996210196),(620,1540282755446259734),(623,28412966809682178847457288),(624,77380661308242536426627217),(644,124826092304153396034289690),(648,999919528296767638),(650,93696437024588977114857494),(651,3579091732649788833817),(652,21103644591356310488466181658901839906),(653,7969817696441138839687),(684,1878069770600489028),(714,1396180210076278806),(716,123615801299355078483943430),(718,1139528917520588948),(720,15348127970173423058976),(773,15906472108),(777,1648386740299874350),(781,139654017433774),(784,1148557007630229663),(806,314473646496066358113137352726),(833,5192923326924983892575181616726166),(836,1144052860663316666),(859,1720444884026638398),(860,38387453479834795660148768),(861,42706621913894438075605797736637579396),(875,77077655090075137136148625),(881,14499438098204019703812),(882,14647012050793696116740),(883,2535588430354003079091302705692692),(884,14499618255385133416482),(885,14942159955973048942596),(886,3318039),(887,15089733908562725355524),(888,1603345246266744900),(889,15385107034410343637060),(890,4612100396326712680473),(891,68725651447844),(892,175926223028284),(893,11843332163461546917908),(894,15237542059880044871702),(897,3318031),(898,3481873),(899,3547409),(900,14499618272979467206722),(902,792336940066679315466660741152),(903,1400655222401269792),(904,3350807),(907,3449113),(909,3514649),(910,3547417),(911,1441256888481579056),(912,881490688558824556977485226052),(913,3383583),(914,292182262238226997542595584022),(915,3514655),(916,3547423),(918,3252519),(920,3350823),(923,2892073),(924,68723839246374),(926,3547433),(927,14942340130748496445506),(928,14610298719827390726178),(929,475415222032876109812290297891),(930,14905446625006743552034),(931,15089914065743839068194),(932,127243944051482240049889330),(934,2531609),(935,1873515038850056200),(938,3547445),(939,2548009),(941,38387896201690914952200230),(944,3547447),(945,130568490055422470280331314),(946,990910679573217301),(947,80273342496803),(953,3547457),(954,3252551),(956,80273342496875),(960,3023177),(961,3481929),(962,3514697),(964,954843394345042004),(965,14610298737421724516418),(966,864771401797632064),(967,1134987379439861884),(968,1143994578694602878),(970,186923486978130),(971,17114833112),(973,68725181661237),(975,9408979016952738914466),(977,100617462079638),(979,3514711),(981,963850593599782998),(982,12950091770787864870978),(983,819735405523927094),(988,3514721),(989,684627416702812184),(992,70728912771027388083650708),(993,3449189),(994,104465887019183),(998,1008886589873487968),(1004,3481969),(1005,810728206269186100),(1008,124826092412252981700476978),(1009,1053946778691666070),(1010,292766964685094950),(1011,38387896309796549140422687),(1012,13135468952945353465876),(1013,7084373967159050666048),(1014,1603345246266622005),(1015,229252738285621),(1017,14130777986341454708796),(1018,99517748904073),(1023,3137893),(1024,68723839246368),(1032,981897982155882520),(1035,1261037034802454550),(1036,8389099573),(1050,93696104843584061894443039),(1063,12581210917114495778838),(1064,711649014467035166),(1079,208915598884924),(1098,15975411826677053276182),(1107,116011228913814),(1108,14130737419306098114582),(1117,9408893443614701092999),(1126,9445872513899875238061),(1128,1153060609606779084),(1130,9445872500154570547348),(1131,233653469315120),(1133,9408974522699564359828),(1134,77077654900915705845399702),(1136,202318528651281),(1137,549711270947254738863902572686),(1138,633902378470167539338148495518),(1159,175934544551998),(1160,129204898652212),(1161,2892057),(1162,29319919527889374464360468),(1163,104465887043734),(1164,14093884498194169839678),(1165,14093884498192558907423),(1166,12618104422856248696854),(1167,114860497212373625362620493),(1168,1720444882952806462),(1169,3416421),(1170,972895729025867926),(1171,972895731106570390),(1172,7969961818228297883798),(1173,9408812373322977894598),(1174,3383639),(1175,9335065929974743187652),(1176,3383607),(1177,18740379517029239962648584),(1178,292179541232660548004851425302),(1179,14093884498192760234015),(1180,3416445),(1181,309520072655047512638869700640),(1182,309521886338974382107604516944),(1183,309521886338974382107604516896),(1184,4612235510914549915680),(1185,10330568524683647590420),(1186,1153061708313116883),(1187,1013428677844312271),(1188,77379554481080115515662496),(1189,292182262238213470250569220113),(1190,13023973324872827199510),(1191,12655038443398636167190),(1192,1540282755446104086),(1193,8052963399303364416781961557884932),(1194,11437512784544503603222),(1195,11437373172956055117855),(1196,1153061709319864540),(1197,12544308438262644121620),(1198,1148536116774953113),(1199,3383679),(1200,3137917),(1201,314474553190408551085539557407),(1202,689133764974657566),(1203,959366238378950809),(1204,572004987136565279),(1205,37783433390988083417710640),(1206,37783433390989184003178576),(1207,11363716799950764785689),(1208,972885831676248197),(1209,8707854093673433104436),(1210,141304223498304),(1211,141295566454848),(1212,8302007698110253547656),(1213,1148557007965921468),(1214,8117540287063797440665),(1215,292188911588520833979833827348),(1216,287218109226154672164566106120),(1217,141304357945408),(1218,141295700901952),(1219,1441187618913255441),(1220,7895918079571503816727),(1221,1148557007965921461),(1222,2892087),(1223,314473646569853338256736239648),(1224,7969961814377993674887),(1225,3121461),(1226,2548021),(1227,1148518521434792086),(1228,1603345244588900388),(1229,1148518522240098454),(1230,3416405),(1231,2892117),(1232,292183169190877664491052728342),(1233,77380587498748243787522253),(1234,2892097),(1235,1445708813008764960),(1236,240188780329896536974230421536),(1237,2629941),(1238,58035006949893827085934615),(1239,3449173),(1240,9371954918370355814558),(1241,14093884494345342271571),(1242,9445872513898734166197),(1243,1153061709319864508),(1244,14093884496543291547703),(1245,2810177),(1246,1148557008301686972),(1247,118476722705714804257079302),(1248,2629943),(1249,7464798320405253933118329161383968),(1250,6715303975492518330420),(1251,9297848145814540156980),(1252,9371635122109512581172),(1253,2150158270771006118241827568320546),(1254,117110606307475),(1255,14020097521899197440053),(1256,1603345243582128164),(1257,633901773306272447823716139170),(1258,1441256888481480736),(1259,2576175533993503016825790451154975),(1260,1589806406750830624),(1261,29319919473864323361013792),(1262,70729281750959153810415793),(1263,3416373),(1264,10367592619970448998420),(1265,2793781),(1266,287227781813447336650000859156),(1267,1950094376806252576),(1268,2924885),(1269,35062464713513746005524500),(1270,1535780805421957152),(1271,3137857),(1272,1724914395571945504),(1273,292766964684947476),(1274,15643401971192929099812),(1275,3514709),(1276,25692699239112873404039188),(1277,6641553030194527731764),(1278,1153060607593250925),(1279,815249400700018821),(1280,8302007728899599098006),(1281,14093884494344268505150),(1282,116010759012502),(1283,12544308434413078077460),(1284,628950013776194121692167258262),(1285,633896030576569881606447734944),(1286,945889557857612051978509598742),(1287,10939973686),(1288,9371635123209427206198),(1289,3121509),(1290,4612235510911798231076),(1291,9371238753660156821539),(1292,12618104424505515991071),(1293,19647258425752039081631766),(1294,124826276771579287776452646),(1295,314474553190480614179082043472),(1296,1157541660923166784),(1297,3121473),(1298,314474553190408538990710325280),(1299,2793769),(1300,2531625),(1301,1144014365272825887),(1302,2629929),(1303,972894631594852445),(1304,1441220604597764128),(1305,3449175),(1306,11806488200064138477599),(1307,11806488217657465503775),(1308,3449161),(1309,3579091732649654616072),(1310,3579082725450534092808),(1311,3579091732649788833800),(1312,1153061709319880926),(1313,231452566929416),(1314,83572547584009),(1315,2211045117290069507491102778867718),(1316,124255954919495),(1317,9335106447525834768546),(1318,3449129),(1319,486432743442645000),(1320,486432743442661412),(1321,76473191982098992644391046),(1322,309521886338974382107604418637),(1323,1148548761762906291),(1324,13023964333070359429180),(1325,11363716799950899028004),(1326,1603349095094517796),(1327,100617461989524),(1328,1153027620096827559),(1329,1157548803654869027),(1330,187472101801992),(1331,11437553318590417354790),(1332,11806488200064608370720),(1333,7748727257969557943318749716602902),(1334,11437512784544503603238),(1335,8006576043608481652771),(1336,1148557008301318303),(1337,4462664967282317123048100322132100),(1338,38388006895682650443800607),(1339,12654997889560707645462),(1340,162731278073894),(1341,314472436758544967143413702678),(1343,1531277205324841013),(1344,14020097521899197399100),(1345,38388006895662307465281567),(1346,193520556818464),(1347,1531292598487629849),(1348,29319919527907518889558048),(1349,309521886338974379358221385796),(1350,37783433354950489835978772),(1351,7969808679346279325747),(1352,287221736446443471758726299680),(1353,287221736446443471758726266900),(1354,193520556802080),(1355,4612235510914549719071),(1356,38386973855493775927328800),(1357,175926223028256),(1358,1148555905367113890),(1359,11843372712352948256828),(1360,6752319063033396625460),(1361,1157531217375166499),(1362,3121433),(1363,2695465),(1364,436887651124297736),(1365,76773873919511504740319267),(1366,1589788262325714952),(1367,1261090910939324424),(1368,1585320401456857105),(1369,186923151433810),(1370,3121493),(1371,309521886338974379358221271060),(1372,940937193163764738970586939412),(1373,180324605132825),(1374,114852565098911131373248581),(1375,99517748191253),(1376,103366375415972),(1377,180326417088520),(1378,180326417088537),(1379,11363577185613537116185),(1380,3579082725450399875080),(1382,4686035992510107975705),(1383,114861087508183985141874748),(1384,8633945525140149616802),(1385,563003284097728544),(1386,3023201),(1387,3984933619668022067232),(1388,436899747094642720),(1389,180325611864134),(1390,35062427820024499074760724),(1391,1391629878721413128),(1392,2924873),(1393,162732083421222),(1394,2924841),(1395,176478864670768),(1396,103366375415941),(1397,99517749108884),(1398,1387155418031349785),(1399,1481701871268839432),(1400,436887648909598740),(1401,12138480064792407605268),(1402,1265547233580154912),(1403,554659404806624820135881441416),(1404,29319845686869884097691656),(1405,14093884494344268267571),(1406,2793753),(1407,1873533183140954144),(1408,12544308441011288948756),(1409,3481897),(1410,1337586683192983560),(1414,26297162157928486757777430),(1415,15975263202941212065817),(1416,287229897544375165541547163668),(1417,1261038134381191175),(1418,2629913),(1419,19647258394216945212899348),(1420,11437373174605322436639),(1421,1153061709319880894),(1423,122060220833942),(1424,1445673074249875464),(1425,19647258394216945212899336),(1426,153933775577110),(1427,162731277991944),(1428,7674638256168252850185),(1429,15790975927630359339028),(1430,29319919505397767626555414),(1431,1873550777608962080),(1432,1589852584225742856),(1433,1878064823536468036),(1434,1445708812874547232),(1435,29319845686888028522807328),(1436,226505100230726),(1437,62870046267194771252543621),(1438,2576106208444092040377174826680351),(1439,1711436586065756252),(1440,8670969597883472068692),(1441,1927609368179540060),(1442,9298023809293577765012),(1443,4686036008453832163408),(1444,76774685706824348546637908),(1445,4686022498755199877167),(1446,990910679572709445),(1447,972895731307806868),(1448,1441220604597764121),(1449,287227781813447324553695117320),(1450,14093884498192089227295),(1451,855784546461016217),(1452,77380661294719090073796767),(1453,1914093620555431972),(1454,1337586683192967176),(1455,216193674982400020),(1457,162730942447641),(1458,67103352927916547201744948),(1459,963859941059395735),(1460,633896029395861152452834492561),(1461,954846694020915332),(1462,633902377769060657947357741201),(1463,17181712599),(1464,29319919473846178935914504),(1465,1153060604975915181),(1466,5213094309532466471032427897823368),(1467,195721459155021),(1468,2150128559605231334346751276736539),(1469,17181712597),(1470,15101239489),(1471,1144019871287582878),(1472,963857191877664901),(1473,9408915966558156980386),(1474,15101255873),(1475,572025877857533988),(1476,1135012672032972972),(1477,8302007728900404797638),(1478,1950085029480923144),(1479,972895730301067411),(1480,1603468390025166868),(1481,869298644079460476),(1482,9445881521098324426911),(1483,15975024496765919461384),(1484,186922681647124),(1485,76776124449311196661997694),(1486,12617998517),(1487,76775091548741607175397511),(1488,99515734925349),(1489,188570942341128),(1490,7248314385),(1491,226506777952304),(1492,7969745628951496278151),(1493,7969808689242353901701),(1494,14093884498192089145375),(1495,2535588435190223010516664742019092),(1496,25692182586151525154996232),(1497,1535791251856310340),(1498,881490688558545369538071789636),(1500,1531287650685304852),(1501,1531287650819547156),(1502,77379554463065167451390111),(1503,124252263604263),(1504,9445881521096176885938),(1505,9372081014208897974367),(1507,7969961829223414251670),(1508,15101264065),(1509,17181712537),(1510,3481957),(1511,972865490711134341),(1512,9445602264932722991264),(1513,77379886400860856299806865),(1514,37782326356634788933533728),(1515,138001327235220),(1516,6896653167013176940455133813817412),(1517,76473782516628172502999228),(1518,633896029395852146353091379345),(1519,1148524020133937318),(1520,1013431976379195542),(1521,5192774759611794720975042649522300),(1522,77380587377131808972079252),(1523,7969952822025031950489),(1524,9445881514499442720934),(1525,180324470497288),(1526,968391031027835033),(1527,38388006981259840262373424),(1528,180325276221457),(1529,100617260548231),(1530,15101075609),(1531,139647641436209),(1532,14093884496542821785631),(1533,9371810781190369296534),(1534,1135012671898640556),(1535,226504764604424),(1536,963870386419851397),(1538,35061985084650433605173256),(1540,100616455241791),(1541,77681785949494568201404552),(1542,12987079838376353505345),(1543,176480005865532),(1545,77681785940487368946647176),(1546,15975173135897138167840),(1547,202317387661329),(1548,77077654900917355112841366),(1549,292182262238226999193876291606),(1550,105564995960997),(1551,628944269201794618008427217044),(1552,83572547788824),(1553,1148524020133961878),(1554,77380661366775035649687714),(1555,1265564827913945120),(1556,138548129792049),(1557,116557896908849),(1558,70729281741949205642272930),(1559,2924825),(1560,116558434312327),(1561,140200014921903),(1562,104465887043719),(1563,100617260753055),(1564,100617461858341),(1565,11806208975238779502623),(1566,83572548050968),(1567,999917878961823894),(1569,1585320401322909721),(1570,9335106449725394895010),(1571,9445872513896586551469),(1572,9445881489759894167727),(1573,7969952822021810364549),(1574,1153061709118161063),(1575,38388006850631808615448607),(1576,105562780467249),(1577,1135007166018068534),(1578,9445881514501053399206),(1579,633901773306294968571034615953),(1580,1148518522240098457),(1581,1148518522441425049),(1582,14093884498192089202719),(1584,972895731105456151),(1585,1441255788969852960),(1586,7047444454062500708488),(1587,103366241173637),(1588,77380587561785992039121056),(1589,563003284097826848),(1590,1878069771338743844),(1591,2150145892881844370974053398265860),(1592,186923151433753),(1593,180326417072136),(1594,180326417072153),(1595,35062427820024499074760729),(1597,27808430103891370167140360),(1600,15385431333715688726596),(1601,15906472101),(1602,563003284097826841),(1603,15906611365),(1604,968382781602914387),(1606,17181630677),(1607,1153061709319749822),(1608,1153060607593250997),(1609,732923373893539653067496357924),(1610,14093884494344469831742),(1611,1130522268155822230),(1612,1261025489527570437),(1613,999917878962176071),(1614,130568674428267821642678304),(1615,175926223011872),(1616,19864616995),(1617,123159329734855),(1618,3137817),(1619,11437512784544503349267),(1620,11437512784544503373843),(1621,869295345343127702),(1622,968380035039117471),(1623,968380035039142047),(1624,1585336894333083680),(1625,9445881522746920779935),(1626,10330559504839942021139),(1627,2576153251072795879983591515750420),(1628,68725986992164),(1629,2352987320682783589940046306942996),(1630,6161505288682851270664),(1631,1153060607593251003),(1632,1148557007630377119),(1633,13691822245),(1635,9445881522749269713084),(1636,562987341178871816),(1637,8117540287063797440645),(1638,981897982156210240),(1639,126039962576347836571099204),(1640,1603345246266236933),(1641,180325611864072),(1642,180325611864089),(1643,11437512780695877107719),(1644,1144034165945630846),(1645,1148557008100139198),(1646,7121289989798958989471),(1647,195720855257123),(1648,100617461145637),(1649,7932964743439010234398),(1651,12987070831176964505632),(1652,1711506404651393084),(1653,208915733127228),(1654,14020660519682112651324),(1655,7969961827575153287318),(1656,14020088509750529499195),(1659,1148557009039663292),(1660,1261089811427696648),(1661,103366375415956),(1662,9445881522747390484639),(1664,10293760624173689438274),(1665,195720855248932),(1666,9298127387684947132540),(1667,19864510472),(1668,114861087508183985142071364),(1669,1261054627055607813),(1670,1139516820879220884),(1671,7674638256168252850309),(1673,11437512804885938495510),(1674,162730271342617),(1675,1139516820879220900),(1676,99143944872889204607090694),(1677,1153060607593250995),(1678,77380587498732848476881044),(1679,1720444884563615838),(1680,140204712902846),(1682,180325276237849),(1683,1477234009393643528),(1684,108312969494662),(1685,162730942341125),(1686,76170185763930494244798588),(1687,1771049578256566222856),(1688,14094172729670101811294),(1689,7932955736241568268447),(1690,972895727079120967),(1691,1603372184838701124),(1692,195720855248964),(1693,14093884494345342009403),(1695,9335106443127318479010),(1696,29319919473846178935898120),(1697,29319919527889374464360456),(1698,14905446628855839596578),(1699,981902380337037398),(1700,176474837794824),(1701,2398355979149968146440),(1702,119688342092277903713206338),(1703,10921296748234464854024),(1704,12544308438262912557124),(1705,1265547233580253216),(1706,1445673074249859080),(1708,116011094679700),(1709,154486752968712),(1710,972895731106103431),(1711,15237582629114894598206),(1712,972895731106177159),(1713,1153027619290603581),(1714,972894631594459268),(1715,972894631594729619),(1716,4686035991409254129689),(1717,9372080983420290474079),(1718,103366375415980),(1719,1402114696782375190536),(1720,1053962173398220997),(1721,70730204200766575679750292),(1722,309521886338974364513270726688),(1723,122408425186410819356295234),(1724,314471832406347149468475064345),(1725,10957658747848140128288),(1726,1837515932202229766),(1727,63776238100488),(1728,187471430713369),(1729,14093884496544365264951),(1730,9445872497953667965093),(1731,120960709206164),(1733,1148536114761842847),(1734,140204713017532),(1735,314471832406306604425431736345),(1736,1771058585455820980232),(1737,470472529963214895553366401032),(1738,114852565098911132446892085),(1739,77379074744117759553290256),(1740,453139853975778010760919326728),(1741,959367338091905157),(1742,5152286702359551268872271613706398),(1743,38884482953724090928020864300525830295),(1744,1585335794821480480),(1745,14966907031),(1746,11843341154166113714198),(1747,3579091735399238991880),(1748,140753260757118),(1749,12617949347),(1750,1531292599292960835),(1751,14020088509751603462235),(1752,37783211921949165393125408),(1753,15237582613718174720022),(1754,1589821251701473300),(1755,38386863053414549262958614),(1756,851249055559852064),(1757,13023923784178958221332),(1758,287231409033736142291944603668),(1759,1932097572764876832),(1761,14093884498194169970782),(1762,17181630617),(1763,16980386008),(1764,17114603736),(1765,38386604889073357093593110),(1766,100617462005910),(1767,38387748596225772938846230),(1768,16980385945),(1770,115154464449357872502439956),(1771,309520072655024990791636844564),(1772,1139548159443738805),(1773,1013428127752511641),(1775,17114603673),(1776,65289853518020813522018437),(1777,130870499888153826834022420),(1778,17114529985),(1779,16980312257),(1781,12618126954048994861078),(1782,554658800159247563837660037256),(1783,116010758881415),(1784,314474553264303619270938968117),(1785,1148557009173881022),(1786,7969714099905478402181),(1787,7969961822626344386713),(1788,1657384043010195473),(1789,3984933619667015303185),(1790,972864940955279495),(1791,4058720595962860273696),(1792,13221855397),(1793,972865490711117959),(1794,636366469455831110559301009541),(1795,815249400163106948),(1796,99517748904068),(1797,1139516821349040288),(1798,14093884494345812033598),(1799,4686036008453496504368),(1801,12986944724889504325663),(1803,1153061709118161071),(1804,2576106208444350362350948876279830),(1805,14093884498192559169598),(1806,7969961830873688367239),(1807,1139528917520457876),(1808,139102651064513),(1809,14093884496544902398031),(1810,3813588059840100953665745196412325225381961732),(1812,1148555358832697534),(1813,999917327528419487),(1814,180324470562833),(1815,35062833706943665559601172),(1816,15237542077474378661910),(1817,107606942254149055151636500),(1818,186923151433748),(1819,37783285731457754636484630),(1820,1396180759832092707),(1821,103367511400510442147602457),(1822,1391629878721429524),(1823,8389140533),(1825,990910679573217413),(1826,887312492832915590),(1827,436895897662726166),(1829,10330613566177009647636),(1834,103670074941846170930438166),(1839,35666890761360860283920406),(1840,35666890761360860284117023),(1841,9445881514501254799550),(1843,11363716813695129919538),(1844,119859452272786),(1847,12654997893409333985302),(1849,1153061709319364767),(1852,77379554490087314904318097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1561419,get4 s1561419 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1561419 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147c08a860f1a01 0x167c4dc86b10a56 0x1d2432687b1100a 0x1c001820f0fc2) (w 0x157443f886d0422 0xe33487e70922 0x307c3de806110c9 0x199c25688610b3e)) (q (w 0x2204104820f041a 0x1e35588690186 0x12ac35385f90bb1 0xb8c1978ab30a3a) (w 0x299c4328aab10c2 0x1d843aa899d1246 0x83c10687bd0f66 0x1aac06182110416))) (q (q (w 0x11fc00186730922 0x2a9c20c400390d2 0x7140b280631a0e 0xc2cf85a70956) (w 0x21cc23f855d000e 0x50c27d84ff10ee 0x30c5518743110e 0x219448b88608007)) (q (w 0xed4533833f06c6 0x8343b98761076e 0xdd46a54007841e 0x71410681ef108a) (w 0x1cf464e406180c6 0x82c10682451a96 0x714030880f090a 0x5ac15b806302d2)))) (q (q (q (w 0x2a8c43480030186 0x71456940038186 0xadc44380c302d2 0x45665c887280c3) (w 0x82c03084ab89fe 0x221c0618aa310d2 0xe001888b0d9a 0x21ba030c20b0955)) (q (w 0x7141a380070ffa 0x222c33a8169056e 0x140436c86d3110e 0x2a8c434800310f6) (w 0x1e440740038186 0x21143b38c4f03aa 0x4ac091811d10ee 0x1b4c4458a6310ca))) (q (q (w 0x2c0c122400780a2 0x21dc33683030eba 0x834091812510ca 0x18c07a820b041e) (w 0x2c641b6870e8957 0x91439b8e12895b 0x1d9c03c880f090a 0x8342568865023a)) (q (w 0x76402880630416 0x352a122c4ab108a 0x21dc095886506da 0x1c43d81d9048a) (w 0x12ac4228063041a 0x21dc0958864800f 0x7641228db7095b 0x1b64445887b0aca))))) (q (q (q (q (w 0x211400388870d9a 0x21a415b80f50956 0x19b453540079546 0x6a633081a8848b) (w 0x7bc40782bb1461 0x221c337816f038a 0x21a4122888b0d9a 0x1da43af87a71546)) (q (w 0xc0c3b088091262 0x916107820d0cda 0x21ec28081f302dd 0x4944328877048a) (w 0x91600380f50246 0x24c43b4833f0761 0x714106836d05fa 0xed45168ca08957))) (q (q (w 0x1b344458375056e 0x1a6c31185a48bb3 0x1b4c43d855f0a6a 0x1ff45aa83b71116) (w 0x1d544af87b90ed6 0xd043a5875313be 0x176444381a90cc2 0x12ac432812b10ee)) (q (w 0x2114003816f038a 0x2a8c43480f5048a 0x14b46df87528957 0x11fc70c41a98352) (w 0x221c366888b0c47 0x21cc0ec855f0352 0x140427f887710f6 0x2a8c43484ab09f6)))) (q (q (q (w 0x6a6122884501ea 0x159427d862310ed 0x7642ec44ab83b2 0x2a8c43486d910f6) (w 0x2a6a2ecc245108a 0xbf449886238ed2 0x834095886506da 0x211407a8aa310d2)) (q (w 0xd1c1d8464d848a 0xdb458c89310ed2 0xbc2387c1c5041a 0x1c3c43282d11b72) (w 0x21a43268877038a 0x218412288451546 0x7142ec88870352 0x286c62784ac8353))) (q (q (w 0x222c40783470576 0x6a443d86d303fa 0x21a4107820d038a 0x91442280f51546) (w 0x1eca0d4c5d9110e 0x14b42d184ad8306 0x21cc2af81d90922 0x140427f887710f6)) (q (w 0x221c0d4816f09f6 0x1c12288450bb2 0x30c55188690006 0x379c2618c908007) (w 0x1e68686db06b2 0x54406180f51555 0x92c39d871b02a6 0x6a6105820d00ea)))))) (q (q (q (q (q (w 0x9160f583a90d56 0x2ba417880b30ecd 0x21cc6e588768bb3 0x1b646e384fd16de) (w 0x28c240880e8c9b 0x11c452f87f5006a 0x21dc3b38e1901ce 0x20a40958127023a)) (q (w 0x193443d8565048a 0x3d4422888b0396 0xa8414a839d10d2 0xb441c487a30736) (w 0x2e741d3464d86c6 0x2cc3b381330752 0x292c57482d105e2 0x1aac10488810c9a))) (q (q (w 0x21a400380f08e1f 0x2cc3b381270e1e 0x292c57482d105e2 0x1e10488810c9a) (w 0x1c3e10488810f3d 0x1a0c2d98d8f10f5 0x282436d8de7079e 0x9bc1b18199038e)) (q (w 0x1c3c44580071a7e 0x198c070882905de 0x2ba43b380e510e6 0x22043268a4b05e2) (w 0x2d7a341c2d10412 0x1d0e10681dd056e 0xe2c35186831089 0x20a43a188690db6)))) (q (q (q (w 0x9ec061876701c2 0xbbc57482f11a7e 0x824440864d1496 0x1c187823b05a2) (w 0x1e38782d11116 0x28a326c23714a5 0xa74149803508e2 0x297c3fa8e19040e)) (q (w 0x2ba40738bab1496 0x1d9c0ec85650956 0x4ac08e884510ee 0x21a412288290246) (w 0x30d436c86db10f6 0x245c07a82d10616 0x2204104879f1116 0x1e7c0d44035800e))) (q (q (w 0x6a60ee88810412 0xb441858c350c99 0x21a2122c0071102 0x20a457483590352) (w 0x91405981570ece 0x245c61a80350ce2 0x354c0a64007800e 0xd1c0ee80c301ea)) (q (w 0x30d41b18007110e 0x267449c8ab8806b 0x197c1a3814d0e2a 0x1d9c07688730a76) (w 0x30c05981dd006a 0xd607a8007110e 0x17ec4378a1319bd 0x1b4c44586750cba))))) (q (q (q (q (w 0xbc41978007110e 0xfa46bf41a985a2 0x21cc122c65f00ea 0x1c44381a916f6) (w 0x6a4642887a8353 0x221c16882f1065e 0x28f201ac035000e 0x82461641a988fe)) (q (w 0x176401a88691102 0x3682149c2d100b6 0x74c70d88070f72 0x2df4078429d8ada) (w 0x4e443b829d10f6 0x2ba417880b30ece 0xe2c4458ad1108a 0xc2c5ef83630712))) (q (q (w 0xb4444082090526 0x21a40a18007110e 0x9144434035806a 0x8ec3b34245800e) (w 0x91443980e501da 0x22041048ad1168a 0xb4418787a3000e 0x341a122c035122e)) (q (w 0x774061807516ba 0x916168824505e2 0x2f343fc85350d21 0x21ec149c5fb19be) (w 0x308c44586750dbe 0xd412288690cba 0x21ca14ec007110e 0x2e14646887b0a5a)))) (q (q (q (w 0x1fe462e869110ee 0x337c3df8bcd12be 0x19d41c5884506c6 0x21a432e8c231116) (w 0x221c01a8917048a 0x221c2fd829d000e 0x8fc08a4035800e 0x20a400388870416)) (q (w 0x1844434115806a 0x18601a8829000e 0x248c32e85fb0ba9 0x82c70987b3048b) (w 0xfda14ec47f0422 0x245c60c86bf13fe 0xb4444082090256 0x18408a80351052))) (q (q (w 0x18414e887680c3 0x221c08a86d510d2 0x20a462d8845000e 0x377c43d4061806a) (w 0x18601a882900c2 0x17ec6508ae519bd 0x21a408ac2b70cba 0x20a42808bc9053b)) (q (w 0xd60038887006a 0xa4a255c4ff17cd 0x19d401a887b0cba 0x1c44380611116) (w 0x337c5098690800f 0x4ac27540358bf6 0xa4e1f485d680c3 0x337a2ecc2110416))))))) (q (q (q (q (q (q (w 0x136a326c9230bf2 0xadc65046839366 0x1d0e32c82f28e1f 0x21dc33681070605) (w 0x92c399893116de 0x82c107820d00ea 0x3744414800710ca 0x2c0c68a47498db2)) (q (w 0x83408383030eba 0x2194336820b041e 0x2640d14767800e 0x211440781110abe) (w 0xd8c0e281f103f6 0x21941ac83c9079e 0xa9c3a4887b000e 0x26415b88688133))) (q (q (w 0x2c0c393824b1942 0x82c106875d0ebe 0x19c204cc7671052 0x7c41e541a394de) (w 0x21140d1886906b2 0xc0c71c811106c6 0x19b4107820d0132 0x1d9c414800710ca)) (q (w 0x371407c88288133 0x21dc3a4887b0347 0x285c43440998132 0x83c10686db0d9a) (w 0x26604c800710ca 0x1b4c43d866d0231 0x2194335888b0daa 0x12944394119800e)))) (q (q (q (w 0x20a401a851d0a5a 0x221c369887b0232 0x21dc31c862f0132 0x2194335888b0cda) (w 0x21dc0d18119800e 0x1c9e00388650cda 0x4643938b6f10f5 0x1c432866d10ee)) (q (w 0x45608a88868233 0x1d2643487278132 0x68a3b3c4f71b91 0x1c9c43484d10daa) (w 0xd632e80348347 0xd404c8535110d 0x221c0d1888b0cea 0x2e1443d41a38132))) (q (q (w 0x68e39388690346 0x1f842488b7b10e5 0x1752393c211041e 0x19742fd87270f7e) (w 0x334a393c2110416 0x21cc414848300e2 0x1b5c5bd8501101e 0x1f1c44587851b92)) (q (w 0x17ec39385d50cea 0x82c44082090cba 0x46404c88870422 0xa7436f81a310ee) (w 0x341a14ec099110e 0x19bc0b646d780ea 0xc0c1b180f5079a 0x1c9e107820d1c72))))) (q (q (q (q (w 0x84410582450eb1 0x1cd44ce895a8f4f 0x21cc650865f0a5a 0x1c9c27f80c3054e) (w 0x264443838f02ca 0x7c407a829d10f6 0x44442281071052 0x83c10681190606)) (q (w 0x68c43b800710ca 0x92c1228734800f 0x8343d3800700c6 0x26444382110416) (w 0x13fc075816e800f 0x1e00387488133 0x337a08cc52d12b5 0x76c0a941a38bf6))) (q (q (w 0x30c1a682e8848b 0x2184330820b041e 0x1834312429d800e 0xd43478cde8e4f) (w 0xb8c00388610cc2 0x198449189df0416 0x1d26107800710c2 0x1c43086610345)) (q (w 0xb8c3468cde8347 0x2184330820b041e 0x1d244ef8923000e 0x147424784c88d1b) (w 0x222c33a80350fc2 0x21a43aa86d5053a 0x68c57187c90f7e 0x844107820d047e)))) (q (q (q (w 0x1cd400388610cc2 0xd643984ff0d1a 0xd4108c6d71051 0x1b9a01ac68d0e6a) (w 0x83c1a680dd0a76 0x1c43086610416 0xcbc4fe4035806a 0x27dc06e84b48d1b)) (q (w 0x199c2ec83e90f8e 0x1766248800710c2 0x20a2373cb030e1d 0x83c57682e70006) (w 0x1c43086670416 0x277c33282e68e1f 0xc15b8ca10e6a 0x13fc6f3867110d2))) (q (q (w 0x1c430820b041e 0xd444385d910e6 0x199406882e68007 0x83c36b873513be) (w 0xd600388610416 0x171a001c0031052 0x312462245d988be 0x824368838d19ee)) (q (w 0x9d430547499102 0x1d241e48cc70f4f 0x2204104867f188a 0x219436a838d1892) (w 0xc334888b0cda 0x21cc65c887a8413 0x1b5c41484ff0a02 0x37940d187c90e7a)))))) (q (q (q (q (q (w 0xc334888b0416 0x3632104c209110e 0xcbc44387350c9a 0x8343f2873915c6) (w 0x18bc0038861041e 0x19a4445820910d2 0x2bb443040038006 0x32741da4209800e)) (q (w 0x21a419f87e48417 0x2184107820d1bce 0xc43b84f3000e 0x68a08ac115000f) (w 0x2a8a0d1c751179a 0x21a46e281a3053a 0x21dc0038887022a 0x1e01a88290006))) (q (q (w 0x84201ac6e70ea1 0x2c0c00188771b8a 0x68c44341158ea2 0xd443481150db6) (w 0x1c3878872806b 0x371443b4115806a 0x20a2001c1150006 0x1c43980030412)) (q (w 0x6044194003806a 0xcb201ac1b5000f 0x10ec4d1411581d6 0x68e33688348303) (w 0x236a0dac6650fd9 0x19fc66342098cfe 0x83e3368e3a841b 0x29ca108c661139d)))) (q (q (q (w 0xdbc50e429d81d6 0x193633186f2865b 0x3812319c633175d 0x1b7462b46d78076) (w 0x1bce33287e88dcf 0x2b3a387c1df18ed 0xacc6d847498cba 0x11662b584588f7f)) (q (w 0x1a0a0d3c66d034d 0x77c6bc46838cd2 0x1f962ae8e188fc3 0x333a3f4cb85173d) (w 0x127c6b347ed8d9a 0x836366820c901f 0x37c2414c39d1891 0x11d422c48338cc2))) (q (q (w 0x147c295841a88b3 0xc06780c4906b 0x211603a8a44818b 0x2d0a430cce31149) (w 0x197c1f484af13ee 0xb9a434c49110cb 0x2994257486d844e 0x21de24883e910e7)) (q (w 0x190432385cd1515 0x1b3c52045cd8cbe 0x152c2a18ccc90f7 0x24c449681a690ff) (w 0x199405a82e6834f 0x1fae07387ea816b 0xc5e18b831905fd 0x5a45d5805107bd))))) (q (q (q (q (w 0x24ea440c65902de 0x53a443c47f0bf6 0x19fc32d488b820e 0x243462d885c91b7) (w 0x256e4508841116a 0x17ec54a8c6d0f65 0x4a408f87909347 0xf9c2fe85d29367)) (q (w 0x13ba4e7c6470c6a 0x303c1db49fd8942 0x14dc55e84ae9413 0x37d2509c939133a) (w 0x3840b44a1781ce 0x381c4b34a1b823e 0x157c47d4a1d81d6 0x157442f4a2d8aca))) (q (q (w 0x1b2a516ca2d10aa 0xdf45064a318c2e 0x21ba51ec1110ada 0x78c4064a4594ba) (w 0x17cc5c14a5d839a 0x17642e04a638bca 0x29963668a408bb3 0x29ae142828f0c55)) (q (w 0x29be321863d1c45 0xeba539c9230de5 0xdbc33582c71b4a 0x2a2e370823e94fb) (w 0xc0417f804b022d 0x16c02f84ec822f 0x14402a84ec9547 0xbae17586b69557)))) (q (q (q (w 0x175421b85ff1395 0x1ac221bc0030bae 0x272a358c67b0ace 0x2ae600185670ad6) (w 0x1ff455ec773075d 0x122424380129597 0x2b4e3678cfc959f 0x2b9608081d102a1)) (q (w 0x2bb62d384330b45 0x2de2042c0030109 0xc5234b078006 0x1b8e00186e2948f) (w 0x1bba584c00318dd 0xc37246ef8006 0x1bae00186ea8dcb 0x1d1a3a2c0030e89))) (q (q (w 0xc3a047478006 0x1ba600186e88e83 0x2a4a9c00312a5 0xc4e5400b8006) (w 0x2c2e0018d449397 0x38921c0c0030701 0xc28c4b198006 0xe00185988a33)) (q (w 0x2bea2ccc50b0b21 0x13fc41c4afb8c7e 0xf9c2e94b1d89e6 0x13ec41b4b5d9396) (w 0x7645494b6191ce 0x159435a863115f6 0x11c3774b7986ea 0x62c064819f0342)))))))) (q (q (q (q (q (q (q (w 0x11c0d0418b81b2 0x62c20d4047833e 0x168c2d38aed089e 0x1ee43b487230bd6) (w 0x1bac3a2418b8ee2 0x2ac056819e889f 0x2d8658e8b60815b 0x233c465851d1b0d)) (q (w 0x1ee450c80350b46 0x1dc40c5892d133a 0x30c1d887690ed6 0x1adc0ec8c9516f2) (w 0x2a4201ac56506ea 0xdd457d81d90442 0xd601a862f0aca 0xec20c5c4811045))) (q (q (w 0xd4317c8090ee6 0x22d201ac1d906ea 0x371a50cc8b714ca 0x11fc1754a9189ee) (w 0x2de623f862a85d7 0x7400980190f99 0x1bbc20d4b8391fe 0xedc1b28b0a973f)) (q (w 0xfec2074baf8762 0x7946d04bb788e6 0x18542858810978b 0x111c3688df3191e) (w 0x300e1ac8cf71316 0x16b4603c4c30a9d 0x19c428583cf05ee 0x262c22386d114ca)))) (q (q (q (w 0x300c1c3827b04ea 0xd6467b883f1056 0xbdc5ed8c06981f 0x20425edc3590ce2) (w 0x33dc4c584470c2a 0xbda603cc0f06b2 0x157c331897f0186 0x15042a1883b106e)) (q (w 0x14743368111180e 0x9ec1c6882f1316 0xe4c413835919ee 0x20fc4158c03070e) (w 0x4ec2ef89fc92ff 0xbbc17b82d51862 0x19fc3688bdb191a 0xd6467b898b088e))) (q (q (w 0x303c360897f1072 0xe341c3839304f6 0x20fc1ac8cf71806 0x255c41344479056) (w 0xd8c1c68393105e 0x128c09884e892af 0x1aa4340854e92ff 0x88417349fd8d46)) (q (w 0x26fe37189be97b7 0xd7e12a825d06bd 0x399a601c6691929 0x2e7a603c667067e) (w 0x88465c43e587ca 0x72611781c8981f 0x19741f4853b156d 0x14d44a6859e956f))))) (q (q (q (q (w 0x3046083855d08fe 0x32345bd88f71706 0x10a42118ab711da 0x17ec1de8363085a) (w 0x96c6b688b30cea 0x17c42fb86a3120e 0xee417b80c3077a 0x13fc55b88ec985b)) (q (w 0x30b44084ab78186 0x17ec33882f7156e 0x19d42148423085a 0x17dc1dc86a3120e) (w 0x2e0a55bc3bd0be2 0x13cc27b88ed1972 0x3411e85e50812 0x17cc12d821b0456))) (q (q (w 0x108c21685f504be 0x213c25a4c2d8852 0x23dc248866d0222 0x3e45c1484f90b6) (w 0x13ec27b88111883 0x10b4214842309a2 0x23b41f4884e9893 0xe4c624859109fa)) (q (w 0xb14061890b1b52 0x30b417782f7156e 0x241c6b6865d1166 0x17dc12d86a30ce2) (w 0xd8c2f8842d0852 0xc02427c3b9077a 0x2ade163866d020e 0x19a42b6810109b5)))) (q (q (q (w 0xe341c5890b10b6 0x1d844968ab71166 0x2ee41b1879d0f26 0x108c280881101ae) (w 0x1244333842d0852 0x1a8c6078906985b 0x23da62bc5f10bee 0x315c47f84f7185a)) (q (w 0x293e1108a4e985b 0x241c23f85fb00ea 0x2dec35188111706 0xa9c61688ed047e) (w 0x10b421484230bee 0x227c1dc83bd0be2 0x213e1de8671109e 0x2d8a616c23d0bc9))) (q (q (w 0x17d42f98d250392 0x315e110824e8393 0xbc4722865917cd 0x21a262fc0eb1c06) (w 0xe4c2c848698cea 0x10b4214890b1b52 0xbc405c842e98df 0x5ba63bce0302d2)) (q (w 0x1a8a63cc16d0166 0x10ba63ec5f10bee 0x31e663c816d0252 0x272a63fc71d029d) (w 0x1b5436246038c06 0x322e36d8c7c990b 0x97c4838b9318f9 0x2e360398b8c9943)))))) (q (q (q (q (q (w 0x1f5c39e8a390391 0x11fc0e4c62d0fbe 0x17ec33886df1706 0x10b41538de7120e) (w 0xc2a662c4290846 0x93c11782211222 0x80447f4911849a 0x18b4197847f0796)) (q (w 0xa9c33a85fb10de 0x1f7c39a8939109e 0x3441704cc78e7a 0x322c44f832f0442) (w 0x277c66389071942 0x242c15389110e6a 0x17dc2f9884f190a 0x1d412f825b0586))) (q (q (w 0xb8a667ccc50cde 0xb1c66fc24f1452 0x227c19786650442 0x322e4838ca11916) (w 0x216c496895f1479 0x39a443781bb0fe2 0x213c216832f0782 0x2e0a1e0c6750cd6)) (q (w 0x71410084df0aba 0x17402c83c10796 0x23dc2048107002a 0x179444f83f91892) (w 0x934127822f0442 0x333c4598c8b198e 0xb0c03a8cc50cde 0x108c12f825b054e)))) (q (q (q (w 0x242c2fa842d0852 0x17dc2f9884f190a 0xb0e08384d880b3 0x10a421180591021) (w 0x17dc3504059885a 0x19745a343c18be2 0xf0427f854e8beb 0x17d44838de70db6)) (q (w 0x2fd45c1847f0aba 0x17cc2fb8c851216 0x213c21684290846 0x4945a04b4780b2) (w 0x154c2b2852d10b6 0x2e0c23f85f512d6 0x2fd432e85fb0cea 0x13ec4858de7120e))) (q (q (w 0x17cc2fb82a7190a 0x10b46a38059109e 0x1665a384230852 0x10ba214c10d09b5) (w 0x5a2427c0e101ce 0x2ea24b5c0e10236 0x41c6db4b4780b6 0x31262ae81eb1753)) (q (w 0x1b12645c2d11439 0x96c1604ca186c6 0x2b6a02cc05904be 0x126c721425f87f2) (w 0x331e50284e8998b 0x216c485858b0d95 0x17dc1b1836d06de 0x9ac2ea4ccf8be6))))) (q (q (q (q (w 0x26ac1d7426b84d2 0xf061e089069357 0x352a671c36105dd 0x272a672c1eb00ea) (w 0x14b41e04cf3868a 0x7ac4ed43c18a3a 0x33f60f583b499eb 0x33fe33b85250d21)) (q (w 0x32862f985f71941 0x1192680c075049d 0xb7c1db405f80be 0x119629686f485bf) (w 0x17cc2fb85810d85 0x8fc0ef883e8deb 0x165c23f854f0b52 0x341e28e842d0846))) (q (q (w 0x13f441f8c7111d9 0x1ee468388ff0a02 0x20fa683c51d13ee 0x37406888ed047e) (w 0x8fc280854e9a23 0x23fa216c42d0846 0x54c47681df16f6 0x10b441f807518e2)) (q (w 0xb843a9871b13ee 0x147433882211a22 0x1a841ac832f113e 0x17c42fb86db18fa) (w 0x2acc2e68bb2885b 0xf042488cb907d2 0x371411f88f711da 0x1b121e0c5fb0cba)))) (q (q (q (w 0x17cc2fb890b18de 0x19d42ae84a68b9b 0x3e426885cd18df 0x241c2fd85970cba) (w 0x173641f847f085a 0x227c688c34d1031 0x241c1e085cd1a47 0x15742fa43c1885a)) (q (w 0x1dc63c45cd88fe 0x7ec50d8a17085e 0x14b425288ec98f3 0x208415c8bef0a3a) (w 0x173447b8d2318f2 0x10b448385fb0cba 0xfe45624c7988fe 0x154c3bf84e71a47))) (q (q (w 0x17ec32e893d18da 0xfd42634d2588fe 0x349428e8e431a7b 0x88460788ed0936) (w 0x173447b80f9113e 0x242c33a8c79107e 0x108c1e0866f0daa 0x2d4a1e0c42d120e)) (q (w 0xe3442d88b30222 0x17dc4858c850dea 0x2dec47684910be6 0x140441f80750dbe) (w 0xf3c1978acc8847 0x108c5d288210402 0x23dc32e80590bf6 0xfa4280883f16de))))))) (q (q (q (q (q (q (w 0x1b7c5bd88ed0ce2 0xf0447f842d120e 0xe2c2f1831080b3 0x108e2ae859e8783) (w 0x2b84207442d88fe 0x154426345cd8ba6 0xd046b6889e959b 0x164462825b065e)) (q (w 0xd8c2a98cf495c3 0x31e63668b1b14ca 0x241c0e4c5fb0391 0x11fc15b85f318f2) (w 0x244263cc059118a 0x33d41b18c9d0e7a 0xadc624855d1166 0x33d60f5807508fe))) (q (q (w 0x2c0c39e876f0415 0x227c67a80f88417 0x7ac105824f0442 0x242c15b807508fe) (w 0x31e602c88c518f2 0x29941b1855313b5 0x31aa67ac6cd1636 0x33d44838d25868e)) (q (w 0x16446282b70be6 0x79446245f388fe 0x227a2f9c5f300b2 0xc4448b822f15c6) (w 0xdd4459885b0246 0x164462836306de 0x17cc4858c79107e 0x2d0412f84ec99eb)))) (q (q (q (w 0x216c51c84fb024a 0x15742b2876d11ee 0x33d44ed83b50aa6 0x242c1058c79107e) (w 0x231415b847f0be6 0x17f44e5420b80b2 0x794105425f8bfe 0x23fa105c059118a)) (q (w 0x22ca2f9c20b1b92 0x227c1978d6d1752 0x241c33a88011412 0x96c2f98dc71216) (w 0x23fc02c88c5056e 0x2c5457249db8416 0x1bd4650885b076a 0x23fc02c88c5056e))) (q (q (w 0x341c3b846f58416 0x31f4350832f076e 0x231415b85f10bee 0x35b22f8c66f00b2) (w 0x2004504889f065e 0x22cc2f889070cea 0x19bc37a890b1752 0x231415b825b13b6)) (q (w 0x26e22fbc07500b2 0x35b44598ccf13e2 0x227c33a8a09065e 0x241c2f988011216) (w 0x17dc47b8a9109ee 0x16446282b704b6 0x22ca2fbc20b11fe 0xd146b68ab90552))))) (q (q (q (q (w 0x11ec504832f066a 0x20040e48675113e 0x371c48380750393 0xadc46c85e704b6) (w 0x82c47f8059118a 0xaa62f9890b0bee 0x32a46958b130dd5 0x24c452687170e8a)) (q (w 0x9cc3b4876d0c22 0x22cc3358ccf076a 0xcbc19a83451ada 0x200433a889f1412) (w 0xaa447b8a91120e 0x179c12d85f31216 0x16446282b711b2 0x241a154c20b11fe))) (q (q (w 0x23dc03a85f10392 0xaa433784f71b52 0xadc46c85e704b6 0x82c47f8059118a) (w 0xeda0e4c5f70aa6 0x254445442a99aaa 0x41c0bf894f0be3 0x24422f9c66906de)) (q (w 0x1dcc39e83af06c6 0xadc570886f0ffa 0x2aca2fbc059118a 0x72237ac691156a) (w 0x72602c88c503ba 0x23fc0e48ddf107d 0x64c34848a98416 0x1dcc49c83b5075e)))) (q (q (q (w 0xdbc0bf88091006 0x2ea488c6750cba 0x5bc0b682d101d6 0x2824031889f038a) (w 0xadc57085f71032 0x241c33a8059118a 0x72441f85011b8e 0x22a4485820b11fe)) (q (w 0x22046f0842e8177 0x3ac4078e0302de 0x213c63b442f910a 0x20846fe8a1706c2) (w 0x10bc47683e9174a 0x241c2fd826304b6 0x24442b6885b03e6 0x242c15b80bb1166))) (q (q (w 0x38fc44f85fb1152 0x20fc2808dc7120e 0x231410588ff0392 0x2fea05dc4d100b2) (w 0x17dc095806312f2 0x19d40e4883f0a02 0x38fc44f88a91216 0x164462820b11fe)) (q (w 0x98e5e783f684b7 0x18b2217c1f3024a 0x1f644e585f788f6 0x28243b78335068a) (w 0x17ec46c85e7076a 0x10bc42d85690396 0x9cc2a986110c1e 0x22cc335836f1222)))))) (q (q (q (q (q (w 0x140415b888504b6 0x19d42fd81c9107e 0x82c47f88a91216 0x2ec47b8059118a) (w 0x20fc2808dc7120e 0x16610588ff0392 0x2ee110866505c5 0xebc0e4c76b13be)) (q (w 0x96e565886e8417 0xb1c2b4c2b70415 0xb0e2ae82c28bcf 0x20861f485251aa1) (w 0x20fe10e82af049d 0x213e07d80c7029d 0x216e11183f10bad 0x11e420c84350b51))) (q (q (w 0x11e61b48d3a886b 0x1062440c22f0615 0x8cc372488580ea 0x414377489f8e82) (w 0x1ac37248a981f6 0x231630887409167 0x1d1246cc3fd0dc9 0x5ba476c37306d2)) (q (w 0x25440d148f78062 0x241e2af88ff8222 0x3202485c2330dd5 0xfa44cc491187d2) (w 0x276e0f6817c9333 0x1d124f8c1f10281 0x2b8639f8a09843a 0x2c560328105029d)))) (q (q (q (w 0xeba569c58115a5 0x44c3774b41831e 0x31de3678c8e9753 0x231c42e838b122d) (w 0xa1411a4c79916a 0x92a63ec24b049e 0x1b746484ca1809a 0xe4c66d4ccf86b2)) (q (w 0x341e33c869299eb 0x228444d8ad31145 0xcfc1704d3b9092 0x8941704d3f8442) (w 0x85460c4d45867a 0x354602c82d1061e 0x354e11d80e10f99 0x354418789ff15d6))) (q (q (w 0x1d026a8c90305a2 0x111c4214d55834a 0xc32223c82d1082 0x34c41864d57871a) (w 0x8541324d318ce6 0xc3418783830712 0x17e469b4d6780b2 0x2e7a68ec6a91a3a)) (q (w 0x36e06d85270a72 0x9e0118027049d 0x34de22684510c49 0x106a1bcc67d06f1) (w 0x1adc35a84510cf6 0x35fe1c583ca9af3 0xe5a0cdc19b0b4d 0x362602c838d10d6))))) (q (q (q (q (w 0x363e15882ab0e81 0x368629b85250f15 0x36961b383710e81 0x19e633c833b0d31) (w 0xfec20d87310469 0xa4614880888e63 0x32826d4c6450d21 0x1041254045808a)) (q (w 0x10602284dd0096 0x1c7a022c55f10b9 0xe3466d471f865e 0x85c10a830a9943) (w 0x36c61c686c699b7 0x36de1fe80690829 0x36c26dcc1270f1d 0x228c44788910cfe))) (q (q (w 0x32e06580da9b63 0x228c44886d11b61 0x36c630b887a81b7 0xe1a653c10d194d) (w 0x164132438780b2 0x282e02c8a0a84cb 0x1f8a1c2c0590709 0x1643e047e380b2)) (q (w 0x2b4602c8ad08f83 0xe5a529c05914a5 0x1645e9439780b2 0x311602c8c4497a7) (w 0xe62525c0591495 0x16460f439980b2 0x306602c8c18983f 0x23725b4c05916d1)))) (q (q (q (w 0x16400948dd80b2 0x31a602c8c688027 0x2db25eec05917b9 0x1644e94b6d80b2) (w 0xafe02c82be93a7 0x7200cc0590031 0x16445d401d80b2 0x35ce02c8d729177)) (q (w 0xa926b8c0591ae1 0x1646cf42a580b2 0x1e7e02c879e9b3f 0x116a14fc059053d) (w 0x164373445b80b2 0x277602c89dc8dcf 0x2b3a13fc05904fd 0x33d4451405980b2))) (q (q (w 0x26fa567c8491122 0x18b267ac0070156 0x36fe31286130556 0xc426e0c0130fb5) (w 0xadc3164dcb8266 0x37761b587449ba7 0x31a26f0cacf1141 0x36c4504de99b56)) (q (w 0xb1410d82ee81b7 0x4c00e87ae9be3 0x381600e878e9beb 0xe1a504c6eb1411) (w 0x646e04e0786ae 0x10f43504dc1803a 0x25447181c2887b 0xd0434d48e38242))))))))) (q (q (q (q (q (q (q (q (w 0xb8e32282e29c23 0x381600980191c09 0x3856198833d0e89 0x2042171c2e30d29) (w 0x185c30a827f0a92 0x19fc415887b191e 0xff426e487b8d9e 0x85c10982f29c33)) (q (w 0x34c06e882c9c47 0x28c61d08a309c4b 0x176a70cc1131c31 0x2d9c1874e278bf6) (w 0xe541324b67842a 0x111c41843958736 0x111e61189ac8737 0x111a4d6c0d3105d))) (q (q (w 0x308c41880f505a2 0x292c352444781ea 0x36e66dc88b49c73 0x9926fac0191be9) (w 0x195c1854e3b8706 0x84c68b88888caf 0xd645eb89b49a2f 0x2f5e1c48e3a936b)) (q (w 0x1f321f2c3eb07c9 0x1bba71dc12d0266 0x1aca720c0c701aa 0x15fc6e04e498c22) (w 0x31141e54e4d8aea 0x33406f844e9c9f 0x39460ed8814889f 0x394e09181f302d1)))) (q (q (q (w 0x395e1098a5f10c5 0x210a72ccad50c55 0x37443c74e5b81a6 0x20ea72ec127023a) (w 0x34c4134e6581a6 0x2bac6b38c1e9ccf 0x14bc6dd4d6785a2 0x3c2606c491181a)) (q (w 0x36ee059800d024e 0x39ae1788a4b1689 0x250a736c4110969 0x250e24884b515fa) (w 0x27b257ec1dd1621 0x24724f6cab308fe 0x2ffa588c55d1caa 0x21a25ffc45907f6))) (q (q (w 0xa9442e4e558a5a 0x7944f64e719046 0x22bc45289ed8a5e 0x39de3b987de9ceb) (w 0x198c5da89e917b1 0x8343058d8c93d3 0x39863368e6097b3 0x2acc4cfc99f0859)) (q (w 0x38be3318e2e9cf7 0x225273ece410835 0x1ea244ac79d0c92 0x7744a14c7f98fe) (w 0x1804301494381a6 0x39fe08d87da8c07 0x2d0a5d9cbb3095d 0x12bc5d989f70c82))))) (q (q (q (q (w 0xed25a1c5fb0cbe 0xe4c7144e819cee 0x10da742c8491d07 0x1c842574e878c82) (w 0x22542eb47218cc6 0x54244ac663095e 0xab41da4e8995ea 0x38641fe8ba29d17)) (q (w 0x2e8c1074e8d8cda 0x2e8e6ad8150841f 0x348453282a304fd 0x30044b84d5b8cfe) (w 0x3a461f48bb29d1f 0x3a12749c5030ce1 0x3702742c5530abe 0x2e7a74ac5410a92))) (q (q (w 0x1c540a74e9787fa 0x3a6e3bf8ada9d33 0x272a6fdc1ed1bf5 0x2d0a74ec5370a4a) (w 0x12142d44b4387d2 0x7440a64e9f83d2 0x3a8e031816a9d43 0xeba579caf318e5)) (q (w 0x39bc48e4ae795ce 0x145616385149cdf 0x2ac2001c0031069 0xd946ee4ab183ae) (w 0x46c090878c9bbb 0x26364c6859e9d4b 0x3a9e22c87d30c49 0x1c864ce89230e41)))) (q (q (q (w 0x9fc2a085491be9 0x19fc64786151b62 0x22dc43388af1432 0x4047504ea98d16) (w 0x36c42a0827e9d43 0x20ac33f8c8f10f6 0x163430a8a6490f7 0x29de53b84da9b63)) (q (w 0x199c11083e913c9 0xb1c756c4911d57 0xff45864eaf81ba 0x11b41d24b0d8466) (w 0x167a758c61908d2 0x1cc5f544ad895a 0x2fc62408bf097d7 0x385e62283871c2d))) (q (q (w 0x3aaa759c0731585 0xfa411089eb0c92 0x3ad62488eab8cce 0x11a46474eb781ba) (w 0x140a75cc67f0d8a 0x2f944da8de70b66 0x39ea5f2c82b105a 0x3aee2978e7b8922)) (q (w 0x36141784ebd9136 0x26d675e89b505ee 0x26d24f4c3e913d1 0x27a445149b59ba2) (w 0x226a4dac491136a 0x3af44514d859cf6 0x37444da8ebd86b2 0x26d626884a917ca)))))) (q (q (q (q (q (w 0xd6463485b31921 0x31a65b9838497cb 0x13446f38be50a05 0x274a75fc82d1056) (w 0x228c4318d850a3a 0xf3c1e582951bd2 0x379c6e881611d7a 0x3adc25489b51d7e)) (q (w 0x157c0888724936b 0x36c6f0889b0cda 0x5841b1850b05ee 0xf3c1e4854f038a) (w 0x25ec5ec827504f6 0x1aac34589b7041a 0x36e2548de70a02 0xd6c1ac88631c2d))) (q (q (w 0x1aac33f839b01b6 0x36e75b868b136a 0x1c966e88ebb1181 0x9d4140842715ed) (w 0x27a45ec854f02c2 0x12a44db820d0d4a 0x44426d42758cfe 0x39cc520884d0aa6)) (q (w 0x205413a8a4b0c2e 0x1e4c0318073125a 0x19b429784af10e6 0xfa43cf8663114a) (w 0x11fc338886b0922 0x1c944648dd11182 0x3adc06d88311122 0x261475d897481b7)))) (q (q (q (w 0x36e06d82818d16 0x379a392c1e900dd 0x35c75a48738a06 0x27a663f891c936b) (w 0x31f4127872d1b1d 0xf341a982be8e5b 0xd4e1c581f517ba 0xf925ecccdb1c9d)) (q (w 0x10445dd43d387a6 0x198c447810700ea 0x31fe5f2867087cb 0x1b6c1f283591b56) (w 0x1344254887301a6 0x2faa6c2c9b50286 0x12d440987990f06 0x218c1f486e70cc6))) (q (q (w 0xd646d58be49bc3 0x1b6c33880d31bc2 0x26d46c288730922 0x36c0a184d10952) (w 0x1d545e686f29b0b 0x3a4a6f0c79d0f32 0x37026f4c4d10952 0x26d406d4e178a16)) (q (w 0x240c63f88a2936b 0x1bca727c6db111a 0x36a346c2e10d1a 0x1d420846f381a6) (w 0x36c37984911732 0x1e7439e8d148823 0x1aa428e86630966 0x292c560821b04f6))))) (q (q (q (q (w 0x1e8c1ca80c3045e 0xb4448b87c1061e 0x41c08088a5109a 0x36c248841101ea) (w 0x36144da889110d6 0xfa471740db8502 0x10462808de68503 0x1bce089823314ed)) (q (w 0x3a1a4dac1f11afd 0x1adc35a86110c1e 0x12142d04a7786f2 0x37ca2d0c55f133a) (w 0x1ecc2cf4d158c2e 0xd6c1c38d149aff 0xe2c66d4387988a 0x36163a682e09a2b))) (q (q (w 0x248c559851d1a39 0x34761f48663133a 0x37ce2a085491999 0xb024f7c9ef15f5) (w 0xa5e05480a1052e 0x340a1cac3950fc5 0x37f23ffcd1f0ffe 0x48c0b64e2f8cde)) (q (w 0x34ac51384b49d0f 0x1d5c53643f187e2 0x3ad61b5823115c6 0x3ae41068e170d49) (w 0xedc1b1832f1a42 0x385e0f5867f19fa 0x3af60f580751a81 0x18346c6871f1635)))) (q (q (q (w 0x7ac578471f8bf2 0x1d40ee82a895e3 0x11d422c8b388553 0x183c5d34b3987f6) (w 0x38525d3c47508b2 0x1c7c6e942ad855a 0x1e643b987d9033a 0x1c7e36682b70f3a)) (q (w 0x1c7c5ddc6631775 0x228c75fc0db08fe 0xf947508d3a9d83 0x20b21f2c0db0d16) (w 0x1e7438e83e51bbe 0x3b0444d88a31776 0x1c7c3ca43e59d6e 0x36c23f88a30e3f))) (q (q (w 0x17844cb47958922 0x34ee1cf81231636 0x39bc3d086490e41 0x19b41f48491123a) (w 0x226c6ef8e248e43 0x3adc45183e50f2a 0x28dc4d28e1287cb 0x26965538c728f2b)) (q (w 0x35e2011c023004e 0x134c454847b11da 0x2aec41f884f0dd6 0x1d41f88e6d19aa) (w 0x198c33482b70922 0x20b21f8c3e91b6e 0x1e0c1f8884f9ba2 0x1e6438e873d12be))))))) (q (q (q (q (q (q (w 0x22745dd879d0f26 0x3aec44d80db1126 0x34c42748a99d6e 0x3adc4548ebb1136) (w 0x6946d243e587ca 0x93c19e804306e2 0x1cf41db83b515c6 0x69611082b70ee6)) (q (w 0x27ca427c9a7076d 0x27bc54948a983ba 0x3af42698b1693df 0x11fc15b81eb15e2) (w 0x369630a8944954f 0x2af2737c7d91ba5 0x2bec1724abd86c6 0x1da43b5895f13be))) (q (q (w 0x26ac1724ea1875e 0x2c324d5c2c706de 0x19a43584b0d8226 0x329e3368ca68d63) (w 0x2c2228ac66b0a29 0xee44ee4b0987ae 0x21b6332886c8773 0x216a4dfc007137d)) (q (w 0x198c410485b8cc6 0x277610b8b669043 0x36525b3c65d1c4d 0x19847084d958cc2) (w 0x2cfe32e8b3e9c23 0x2ac270cc66d1c31 0x388c3e04ab18aca 0x1f960ec87e48f83)))) (q (q (q (w 0x284a43bc66310ed 0x19a451e4a138cbe 0x10be2bd842e947b 0x111a471c01511c5) (w 0x185475844478d56 0x180e2f486029c4f 0x2f8a12fc5e904bd 0x388c60f4be39a2e)) (q (w 0x27ae33189ea983f 0x39aa68bc6531a61 0x198c5d94d319c46 0x2f9636e8be49767) (w 0x1bca5ffc47517fd 0x17a452346f38cda 0x1cc61fe8730948f 0x29ea6bcc3d51af1))) (q (q (w 0x340c21b4a7b8cd2 0x39ae36c8b7a886f 0x238a217c4f9085d 0x19a458848e3884e) (w 0x1b3e367887a9623 0x1cc243dc65d110d 0x347c6bc473187aa 0x35e603a8d2e910f)) (q (w 0x27b46a84eb183ba 0x3ac44218dd11422 0x36ac10d879f056e 0xb4417c8c671582) (w 0x217c3b98c3a9d63 0x12d461b83630f3a 0xfa43318a4b0616 0xcbc168888d1736))))) (q (q (q (q (w 0x283c0ab80f09737 0x1e7c00d80111cae 0x3ac415b8b9b0f2e 0x124417c82dd0952) (w 0xed25cdc3e501b6 0x12440f286630df6 0x198c57e46fb856e 0x1bec457883b020e)) (q (w 0x153c2858c8f06c6 0x12a410686a50a3a 0x1b3433f80db0922 0x219c7398a4a8df7) (w 0x2c5c08081071096 0x209a433c32f03d6 0x14bc7308a4b1ce6 0x1244433882f1056))) (q (q (w 0x1dcc4ea486781b6 0x222e03a888a95fb 0x210c6e889ed1205 0x12d43ce871d1116) (w 0x22dc24883e90cc6 0x58c13a4b1781b6 0xfa4331894282c7 0x219c457883b04eb)) (q (w 0x36c15b86cd0df6 0x16041828e6c8df7 0x20bc754866300ea 0x165c366849107d2) (w 0xd8c2ca8bb8860b 0x154c4ce8931191e 0x222c4f487150e26 0x1b342488075020e)))) (q (q (q (w 0x44439048678cda 0x154c2c0882706da 0x1bec18288670d9e 0xc16366867f01b6) (w 0x2ed237dc3a91ce9 0x377c3cb86cd02c6 0x23fa0b1c66307d2 0x39cc47288570aa6)) (q (w 0x207c0b183551496 0x24b43c18bcd17d6 0x1e743c987990ec2 0x3afc43e83e91732) (w 0x12441828ddf0df6 0x2c5c36680db0752 0x30320b1c3e51736 0x26745cc43058cc6))) (q (q (w 0x347c1f847218e2a 0x1c7439e895f0f06 0x1e4c3cc83d509a6 0x2e647368c050f3a) (w 0x19a424883e90cc6 0x222a1f8c0db00ea 0x27fc6a947218e42 0x48c1ca8c1f061e)) (q (w 0x20ea433c87d05a2 0x12444f64305860a 0x373a4a1c0db11ff 0x2fec42b89e981ea) (w 0x19a41d4894310ce 0x36c1f883050d56 0x219e57e87bc860b 0x36c24883050df5)))))) (q (q (q (q (q (w 0x30742d88c92860b 0x2b04648821b04f2 0xb4461b81f71496 0x2fec4f488268df7) (w 0x1e0c5f5880b0df6 0x2e643ce87990e7a 0x1aac1d4849107d2 0xadc41586710cd2)) (q (w 0xc146e883f10db2 0x374441746fb81b6 0xc161f883050df6 0x2bcc41a806d0ddd) (w 0x12441f486631cf6 0xbac089810d0bd6 0x2e9c1b7855d1622 0x97c14042eb856e))) (q (q (w 0x1844320867b0503 0x1e4c4af86b70d6a 0x1b45cf46fb9732 0xfa456d8c0508f6) (w 0x2e643cc87830cc6 0x22546f8830093d3 0x1bec2b389e909a6 0x386419783330326)) (q (w 0x2f341d783b5194e 0x1e643b98761125a 0xfa45cc879d0f26 0xadc5d382eb11fa) (w 0xdbc00386690922 0xbae06d83f1060a 0x216c4f582311411 0x1914320867d14ce)))) (q (q (q (w 0x192416682808df7 0x159c4f484d30602 0x1bec35989b90c22 0x257c5e68ca71c32) (w 0x1e4c3cc8761125a 0x2e9c1f48b990f3a 0x19a4248883d056e 0x36c6e8836f000e)) (q (w 0xa06175830507e2 0x58a175c2d116ad 0xf3a0b1c3e50502 0xc4a140c6a30f4e) (w 0x8bc38643058ca6 0xfc60ee814c8627 0xec237dc6fd0e25 0x250c73246fd93de))) (q (q (w 0x242c70a470d82c6 0x373a3c9ceb515c6 0x250c48188570cd2 0xea460f80f50246) (w 0x58c06180db07ca 0x2d041da47a78e1a 0x38640658ab2912b 0x1da43b5892d133a)) (q (w 0x50c0038491112a 0xadc5d380db11fa 0x250c48188af06de 0x58c38680db0f4e) (w 0x1e9e069882a8e1b 0xbda485c3551739 0x292c13289b704f6 0x11fc38f49439c46))))) (q (q (q (q (w 0x1c7e38680db0922 0x306a4d2c9a5049d 0x154c1b189b78222 0x39cc53286c510ae) (w 0x19b448589430c2e 0x58c061879f115e 0x1c7c366887d0cfe 0x1c3606d870d07ca)) (q (w 0x8ac1328c371701 0x395c6b3890b15d6 0x30c26882d114be 0x26b41f282dd02c6) (w 0x344c5d9422b82c6 0x347428e85f90eb2 0x1c7e1f486a50d46 0x1daa4a1c0691d19))) (q (q (w 0x225406581838306 0xfa415b89431672 0x1424880d3107a 0x374406d836f05f2) (w 0x58c6e8822b1cb6 0x154c53240cb8e1a 0xd8c525871e8457 0x19fc36c8b9514e2)) (q (w 0xcbc3b883ac912b 0x744572871f0e36 0xadc44a8e6706da 0x30c248810700ea) (w 0x19fc3d380db0db2 0xdb44db471f8cda 0x1b3c2a985811cce 0x26b433680db0e3e)))) (q (q (q (w 0x32c6e887a70f3e 0x32e386816307ca 0xe8a06dc0dd1145 0x184435c4163863a) (w 0x1b3e3fa816a87cb 0x1732386c25f0ba5 0x1d8428a471f87d2 0x15d42e047a78f52)) (q (w 0x32fc13248958a82 0x48473f49439496 0x26b607a85148243 0x226c03a82211301) (w 0x277c491868c9303 0xf943a2468d8442 0x277c53943e591da 0x1d41108d2e936f))) (q (q (w 0x392455c49e9856e 0x7ac4f449ef8d6a 0x228c33f89c29413 0x1c742ae87d90f7a) (w 0x54c75e832f0e32 0xadc03a847f154e 0x27a2504c1eb1412 0x318c4de49e983ba)) (q (w 0x4b43ed49bd8ee2 0x19441828e430266 0xdd419788490d4a 0x1dc41da83b706c6) (w 0x2d7c0a9822f0e36 0x3932096c075056e 0x171c2e088490302 0x29c62a381c503a2)))))))) (q (q (q (q (q (q (q (w 0x4b438d89bd1145 0x151c03a8a7102a6 0x226c15b84fd0db2 0x32c50489e9112e) (w 0x1cac0218234825b 0xcfc4f940438dd2 0x10a4dec1e50dd3 0x10e198833d0516)) (q (w 0xa2e15b89f3076a 0x17640c0848d1021 0x93c14581c50b8e 0x1a343b5873515c6) (w 0x20ec27e86d90a8e 0x20dc11082b7137a 0x32c096882d107a 0x22bc0f58d78825b))) (q (q (w 0x22ac11082b71cd6 0x32c096888f105e 0xa2e72c85a6825b 0x1cc24dec9b7165d) (w 0x2c9c56285a70aaa 0x2c0c3c187bd0bfa 0x1c6438e82ab136e 0x8840a98d2f0e2a)) (q (w 0x1cc6461807508fe 0x1a343de851d1529 0x1d40a987150e3a 0x28261c68eb893d3) (w 0x77c39886db13d1 0x15742af8ace8e63 0xd4c40949e98aa6 0x35040e981e91092)))) (q (q (q (w 0x1b6c03a847f13d2 0x1cc4431888f1122 0xfb44424731825a 0x1cac2e386e308e2) (w 0x53c63e81c501f6 0x1cd43bf8b1502a6 0x1d4110868d0e2a 0x22e446084fd0a8e)) (q (w 0x1a2c4bb80cb117a 0x30ac43a86e681f7 0x23a411080751a5e 0x2c0c020872c94e3) (w 0xb243898719125a 0x26040a9863f0c96 0x23f4332822100ea 0x26060658a711cd6))) (q (q (w 0x151c03a868d0e9d 0x32c4c088ab115e 0x214c68a86e68e9f 0x23a40ed81c71036) (w 0x207c1a988569303 0x39ac43e81db038e 0x12346fa49819302 0x151c2e385d90302)) (q (w 0x260445588af09fa 0x25dc07d874f038a 0x226a07dc0cb0d16 0x1cc407d88971cd6) (w 0x210a07dc12d0196 0x33dc35180f51a2e 0x17e4197863f12a2 0x24b44af82e105ce))))) (q (q (q (q (w 0x1ecc3d88755136e 0x88433285a70f7a 0x15746508842891b 0x78c40547318aa6) (w 0x209a3a7c82b06a6 0x1cba3a7c74f039a 0x114c11a80890e06 0x3acc1248049051a)) (q (w 0x202c4228c210136 0x11fc415882706a6 0x25ea024c82f0e9e 0x1d3c246428d870e) (w 0x39ac41d847f0e62 0x20bc41b88310db6 0x4b406580fb105a 0x1d423f8d4081f7))) (q (q (w 0x114e01c84ce825b 0x2562246c0751559 0xc3a397c67f119a 0x2042398c217042a) (w 0x25662a188cd8a96 0xab41da497b9412 0xe52156c8ed0762 0xa5413243958e62)) (q (w 0x1ef42ae8a84852b 0x282623d86249303 0x1d12538c2b311d9 0xeda539c3330686) (w 0x2822538c3b114e2 0x1ac6358841b0bfa 0xcde19b83490e89 0x89c43683ed13a1)))) (q (q (q (w 0x125c4e7878a844f 0x11641a4c4db12a6 0xfd24e7c92d0aba 0x34544ee49d18872) (w 0x29c41288e1493bb 0x15b46f54251855a 0x195c2f242ad97f2 0x24841fc860d06c6)) (q (w 0x257c26d84d90d06 0x19945ed4657925a 0x282638a89df0d07 0x2a9e07d82c71116) (w 0x1c6c36687711c2d 0x226c6248e4b1146 0x41c4488e6b056e 0x3ec55380cb112e))) (q (q (w 0x17640c08dc0959f 0x21240fc88950b8e 0x151c1468e4f147a 0x32c44b859709fa) (w 0x4b20c0c6db10c6 0x60444d89e903be 0x222c389892d12be 0x3ec5538acf0752)) (q (w 0x22563aa86828303 0x255c1468eb912b1 0x27a6735883692af 0x22544044aa78196) (w 0x135c3778886912b 0x2d449683e707da 0x1bcc11082e70e96 0x248465386310c82)))))) (q (q (q (q (q (w 0xbe4002866d0d6a 0x2d2567c55d058e 0x136c4e7864707da 0x2f343a5892d0aba) (w 0x1b43724af38ea2 0xbec53c8b271b1e 0x19b45798113021a 0x2c0c16382f9000a)) (q (w 0x20f411083770ea2 0x24c456782c70d06 0x20ec16386830e96 0x60441680fb154e) (w 0x3ec41682c7112a 0x256413f48958302 0x299441383a10c2a 0x20ac2a9855f1a42))) (q (q (w 0x1b3433f80cb106e 0x1ee40f28a848743 0x199417249598ea6 0xb1c418833f12b2) (w 0x225442183a1105a 0x60407d8aa71076 0x167c4db87b281f7 0x147435185f908fe)) (q (w 0xe8407d828d070e 0x2254421867f0d9a 0x20b44158aa71076 0x2d3420c40fb8302) (w 0x3a5a0c0c4710b76 0x16ee20c841707ce 0x54444ac0670dd5 0x24b4491834892b3)))) (q (q (q (w 0x2d8a553c7690ed6 0x13f446a4acf845e 0xb7c12748d58db2 0x1c6c581877105bf) (w 0x2bce15b81510e32 0x283257ec71d1649 0x2c0c62b4a0d8cd2 0x1e4a588c2b70eba)) (q (w 0x34407d4b159606 0x227433489ce962f 0xccc1f24b2f9126 0xf9653882b70686) (w 0x204c11782b916c5 0x1b6c1c583530622 0x212406283e51122 0x2cbc07a8101020a))) (q (q (w 0x1ec43b9873d1246 0x11fc2d387bd0f66 0x15744318893113a 0x235444d81df019e) (w 0x41606180cb112e 0x1ecc3d88923165d 0x77c2ae847f0b4e 0x4144478107019e)) (q (w 0x32c44b88d51136 0x41658b80fb0186 0xb7a1f2c07515e5 0x169a16fc7730e7a) (w 0x1e1c3de8ac509a6 0x7ac15b83e505be 0x1ef21f2c07508fe 0x2bf62d38af395fa))))) (q (q (q (q (w 0x157c03a847f16e1 0x1642597c10103a6 0x37022c8c41d0842 0x1f643124b398a96) (w 0x154c30685a70f6e 0x9fc2fc83991636 0x218c34589730e5e 0x25ce23f88a30cfe)) (q (w 0x25cc59cc5431671 0x1b346d88e7303be 0x2cbc42449739146 0x235444d810512e6) (w 0x3ec06180cb112e 0xc40504105962e 0x2cbe1fa8973806e 0x18b431586051189))) (q (q (w 0x18163c58d8f08f6 0x18ae372810f12a5 0x169c65884770e7d 0x9460f2825115da) (w 0x2aa2214c4990851 0xff403484d90096 0x8e0148022918b 0xcfc0f289e71939)) (q (w 0x257c4628cf5141a 0x11fc3ca855d125a 0x942011c2b70046 0x1c01187690f62) (w 0x8d2011c55d107a 0xa2c53c872b0c22 0x18ac0878d8f0dc6 0xde406c80c9139e)))) (q (q (q (w 0x24b44af8a390092 0x88439e87071246 0x1ef43d987b10f6a 0x20c436d874f0b4e) (w 0x19a441e80070046 0x235441d847f0aba 0xbe406180cb106e 0x41407d8843105a)) (q (w 0x1ef43aa80ba8047 0xb1c0c78191085a 0x2ec30883368053 0x1edc3aa87d90d62) (w 0x1bac01485a70f7a 0x157441e80070dde 0xa606c82c708fe 0xa40898233034d))) (q (q (w 0x24b44af84590852 0x235441d855d0cd2 0xa606580c3106e 0x1ec421681910b4d) (w 0x11fc421855d0052 0x32c41b88d51076 0x3ec011882f0186 0x29b2011c105105a)) (q (w 0xa32014c37b0462 0x12641586d112f6 0x20dc41586d112ad 0xadc427410f8196) (w 0xcfc0f2818f88fe 0x2392024c0491062 0x44c4a941a78b22 0xdac15987410dca))))))) (q (w 0x24b41d883b706ca 0x169c3de87b10ee6 0xcfc06c80c903ca 0x20bc336883d000e) (w 0x11fc41683a10092 0x3ec06188d51076 0x41406588370046 0x93)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150175606465360032561456377667590),(2,1491011),(3,548888),(4,38387453493361538668937248),(5,212945636025492529259076435972),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,1144053405653860439),(19,162730942308357),(20,11437553347727475515439),(21,62871669684270893737582734),(22,103366240837765),(25,66800826099900788803485832),(26,4685909879624235917343),(32,103374078581015020780683271),(33,262462935697633858557747453961),(34,9297870650066969813079),(35,86441664369572614550798343),(36,1139509671972495425),(44,1013429776952729733),(47,972895731106242695),(48,7969961829224420925593),(55,1261025489527685137),(62,90719910961286),(65,673463561658670725436381659143),(66,47522051017481406482645614443572109316),(76,959366237170901128),(78,972894631594926228),(86,86441664369572614550757395),(88,124824616366435575930191891),(90,3615868112362147184660),(91,76170591758970140204089492),(93,169328817643570),(94,1148536666665402575),(95,292173496603584993957834391574),(96,7748447747163028619411),(98,1823994134646661126),(101,16979255381),(109,1144013269855019029),(124,99512312578073),(125,1139509671972495380),(130,1139509671972495385),(135,767599902712857982641182777368),(138,815235655193903188),(139,51513223638715148703515830934464299026),(140,102763306875732796166021140),(144,6641544022998964535348),(150,436900843049132052),(177,7084410015749359648926),(179,7969714099905612546069),(184,1441220604597878809),(190,1441187619047473169),(191,14093884498192558989367),(192,812166347557145442457635422216),(193,176477790969938),(194,153941761589273),(195,119859586490514),(196,130857051930663),(197,1134986279256858705),(198,4686035992508094480415),(199,436900845264011296),(203,77681749056007523851034782),(205,106389051217820016693207063),(206,202317522141249),(209,11437373174605322534943),(210,130870130975790900736950303),(211,42540468506031606729310577847688413342),(212,436899746087698440),(216,138546250383427),(217,122060220833927),(218,195720318058549),(219,62871189992352237745176712),(228,176475643224114),(260,1148555906575147156),(261,2398355985748044693552),(262,140204712763580),(263,26297162157935633918795784),(264,1711437685778554933),(275,13135468952941662208005),(276,98967590576260),(277,140204713033823),(278,12080947332),(286,100067236438150),(287,17181614233),(290,1261021640901402632),(297,981901280825409620),(301,4612235493320216248368),(303,4021795574920528740398),(305,67103352950414752787669142),(306,102266259734690),(309,1603345245595476013),(310,128452353101016640017170444),(313,4686036009554215944240),(314,391859901187940377),(316,1351821),(319,77380587633858430155210914),(320,77380587633849634196521120),(323,93696104699460627078701094),(324,14020088513050674995245),(325,4058720597062371901472),(326,1148557007965921442),(328,9961593115210722435078),(329,1603345245595672612),(330,860289795288826018),(331,62871226944392128122421384),(334,544758907138954726934582444164),(335,77380661294713593589498018),(338,9445602259984048185489),(340,292766964349345812),(342,945889557857612048128742252566),(351,869296994543485073),(353,103367843486942513972305945),(365,837769598330101906),(367,130868618288730361081012232),(368,1387141674136010772),(369,940927521757207821935511511076),(373,855784546662342809),(382,1396149973036613654),(386,1130507972356915350),(388,12819161239),(393,792336940066607211142237708320),(395,11437512783995016241190),(397,126035017979635242799349786),(401,1144052860663316661),(403,15237433991081979469849),(405,1441205211435089968),(406,15237582613718174720038),(411,1819512527668027438),(420,59157582688699094489453678602097967108),(425,77380587377132908483698833),(431,105565801316527),(444,14093884494344268242975),(448,311992928795602618697247981598),(450,869299742987010207),(451,1148557006153949346),(455,7969862721992052097160),(458,100616857968790),(459,1148522920622260386),(460,77380661294708645384437919),(461,5608377720134768689176),(464,77078355737534382970953752),(466,5152281742740121736583994464714894),(476,869299743725363377),(480,896322441001033878),(488,80273342496835),(489,32039855016569794759639046),(492,77380661434330680401559725),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(498,3579060199204919123989),(504,1261043631469543444),(506,13691822212),(507,8191327264454925795460),(511,1468220762757849094),(513,139654017433777),(516,117661570228358),(520,139103321989273),(525,15053020595190753755202),(527,923326993851793540),(529,12987079838376689066064),(530,932334193106534532),(532,12618104422856248451091),(533,986377388634980484),(534,1585336894333091927),(535,1013428124531286169),(538,12987985061900783452168),(539,7220825050611112224957739265540132),(542,9445872513898734297293),(545,1013428127752511638),(547,77075773323998688860176407),(551,2150145887743171664255145149112326),(553,8117540287062857785477),(556,227057674674255),(557,58337681405932862709162129),(562,4612122914324849532953),(572,14093884494345342033979),(582,194065949990932),(594,990910129817165977),(595,37783433390988083753369680),(597,959382182505652377),(598,3579091739247865643088),(600,1531274456545656852),(604,287231408959917638049996210196),(620,1540282755446259734),(623,28412966809682178847457288),(624,77380661308242536426627217),(644,124826092304153396034289690),(648,999919528296767638),(650,11437553318590417379350),(651,3579091732649788833817),(652,2576128490155799620174094440783916),(653,7969817696441138839687),(684,1878069770600489028),(692,292768064666509362),(712,1008928926440464542),(714,1396180210076278806),(716,8265145769249180598430),(718,1139528917520588948),(720,103064505204876433418346513),(733,54500497985455042025896464396077563908),(742,4280131067741811032132),(748,9445746396616225054880),(755,292768064666525749),(760,948365437604033328960510550038),(761,38388006882169101775986713),(762,572025878663118928),(763,202317387898928),(769,37782953658532082238308398),(770,980559736975376149370165018682),(773,15906472108),(777,1648386740299874350),(781,139654017433774),(784,1148557007630229663),(785,226503757905952),(789,8052963399303364416781961356525572),(791,1724914395572043808),(793,309517654471344368206515503124),(806,1878060424416108612),(811,1022593786930862530853161590806),(828,14020088509751603462203),(833,169328347856916),(836,1144052860663316666),(838,15385737618081358192660),(859,1720444884026638398),(860,38387453479834795660148768),(861,42706621913894438075605797736637579396),(871,7969808689241884115092),(875,77681453790995008613195909),(881,1769950938648330244),(882,1787965337157812228),(883,9335065917328345809041),(884,35737684934676),(885,1823994134176776196),(886,3318039),(887,1842008532686258180),(888,1603345246266744900),(889,3468379744108645072903),(890,37783433390988083417751634),(891,68725651447844),(892,175926223028284),(893,10367601624420723245078),(894,2576153250165031468994611160285204),(897,3318031),(898,3481873),(899,3547409),(900,14499618272979467206722),(902,7220825050611112224958839314137134),(903,4280081520999084359705),(904,3350807),(907,3449113),(909,3514649),(910,3547417),(911,4280131067742146658374),(912,3210116319877456404500),(913,3383583),(914,1261061223655587857),(915,202326179414096),(916,3547423),(918,89464421622464652970622982),(919,1153061709319733421),(920,12282257558),(923,2892073),(924,68723839246374),(926,3547433),(927,14942340130748496445506),(928,1783483730447679532),(929,116010624778388),(930,1819512527466643500),(931,1842030525603495980),(932,14021128846213328175164),(934,2531609),(935,633901771793472780796741034008),(938,3547445),(939,2548009),(941,38387896201690914952200230),(944,3547447),(945,130568490055422470280331314),(946,990910679573217301),(947,17114603735),(953,3547457),(954,3252551),(956,80273342496875),(960,3023177),(961,3481929),(962,3514697),(964,954843394345042004),(965,14610298737421724516418),(966,864771401797632064),(967,1134987379439861884),(968,1143994578694602878),(969,49183829430838356197426626065659478020),(971,17114833112),(973,68725181661237),(975,1148557005482795170),(977,100617462079638),(979,12655038427455247786006),(981,963850593599782998),(982,12950091770787864870978),(983,819735405523927094),(988,3514721),(989,684627416702812184),(991,4612208486566060204064),(992,824258248282652820),(993,3449189),(994,104465887019183),(998,1008886589873487968),(1004,3481969),(1005,810728206269186100),(1008,38387674854290423519100953),(1009,104465886970006),(1010,38386973832971928358608918),(1011,38387896309796549140422687),(1012,9371959417570392973447),(1013,58035191665068833410031680),(1014,15385733114479583600708),(1015,229252738285621),(1017,14130777986341454708796),(1018,99517748904073),(1023,4686004483257111658532),(1024,68723839246368),(1031,118761551470739),(1032,981897982155882520),(1035,1261037034802454550),(1036,8389099573),(1040,186925366075477),(1044,1153061705292898479),(1049,38388006990260992337231925),(1050,123314344747336099095494722),(1055,162732083355656),(1058,10201726985),(1064,711649014467035166),(1069,195719647109125),(1072,7932964725840985636894),(1074,563017029805318226),(1075,1589875676184707104),(1076,572025878327517269),(1078,1387137825643855877),(1079,208915598884924),(1081,9335061425275536941208),(1083,414379000178802696),(1085,563003285909766176),(1087,9335047913926496354368),(1088,104465887019047),(1090,180325276221465),(1091,1010274529158647972564272996414),(1093,1261055728110739476),(1098,14942159951025246642180),(1103,2150098843603716468584701136879620),(1107,116011228913814),(1108,292766964684890132),(1113,14647012045845893816326),(1117,1148541615004549255),(1122,12618009847264073752583),(1126,76472712533407705502777368),(1128,1153060609606779084),(1130,139103322153108),(1131,233653469315120),(1132,14647106646730057334788),(1133,1148557008368713906),(1134,9408663734191759048854),(1136,202318528651281),(1137,8191286701821508395143),(1138,633902378470167539338148495518),(1142,14905541226988472623148),(1147,7969880736940317376645),(1151,53332153114689),(1155,103374594995273491332653087),(1157,16980074677),(1159,175934544551998),(1160,1878104410853965909),(1161,2892057),(1162,29319919527889374464360468),(1163,104465887043734),(1164,14093884498194169839678),(1165,14093884498192558907423),(1166,12618104422856248696854),(1167,114860497212373625362620493),(1168,1720444882952806462),(1169,3416421),(1170,972895729025867926),(1171,972895731106570390),(1172,7969961818228297883798),(1173,9408812373322977894598),(1174,3383639),(1175,9335065929974743187652),(1176,3383607),(1177,18740379517029239962648584),(1178,292179541232660548004851425302),(1179,14093884498192760234015),(1180,3416445),(1181,309520072655047512638869700640),(1182,309521886338974382107604516944),(1183,309521886338974382107604516896),(1184,4612235510914549915680),(1185,77380587498728999716487330),(1186,1153061708313116883),(1187,1013428677844312271),(1188,77379554481080115515662496),(1189,292182262238213470250569220113),(1190,13023973324872827199510),(1191,12655038443398636167190),(1192,1540282755446104086),(1193,983027758704023976657954193412),(1194,11437512784544503603222),(1196,1002816059063645393373628612612),(1197,76166975773704256911294488),(1198,1148536116774953113),(1199,3383679),(1200,3137917),(1201,314474553190408551085539557407),(1202,689133764974657566),(1203,959366238378950809),(1204,572004987136565279),(1205,7969808679346682142867),(1206,37783433390989184003178576),(1207,11363716799950764785689),(1208,972885831676248197),(1209,7674732831760427630725),(1210,141304223498304),(1211,141295566454848),(1212,8302007698110253547656),(1214,8117540287063797440665),(1215,999917878961954963),(1216,1945624864522690592),(1217,141304357945408),(1218,141295700901952),(1219,1441187618913255441),(1220,7895918079571503816727),(1221,1148557007965921461),(1222,1400672816735158352),(1223,314473646569853338256736239648),(1224,7969961814377993674887),(1225,3121461),(1226,2548021),(1227,1148518521434792086),(1228,1603345244723240996),(1229,1148518522240098454),(1230,3416405),(1231,1535797298432016471),(1232,292183169190877664491052728342),(1233,563003285909569568),(1234,436886550471802888),(1235,1445708813008764960),(1236,240188780329896536974230421536),(1237,314471831225602389870454898708),(1238,11437661439067005837365),(1239,3449173),(1240,9371954918370355814558),(1241,9371914347487110922366),(1242,9445602263833748168857),(1243,229255422582804),(1244,14093884496543291547703),(1245,2810177),(1246,32644576221327636365049876),(1247,16321605477540953080250372),(1248,2629943),(1249,7464798320405253933118329161383968),(1250,6715303975492518330420),(1251,9297848145814540156980),(1252,9371635122109512581172),(1253,262470492037476332793191841836),(1254,117110606307475),(1255,68628616134687619134641826716927049732),(1256,14027366532),(1257,77380587498732848208527522),(1258,1441256888481480736),(1259,2576175533993503016825790451154975),(1260,1589806406750830624),(1261,1441205211435089937),(1262,963876435411624088),(1263,3416373),(1264,10367592619970448998420),(1265,2793781),(1266,287227781813447336650000859156),(1268,1139534410984095768),(1269,3615944689499939045396),(1270,53332018872385),(1271,519972560624373215246038185125622944579628),(1272,529896674200279170007562338438),(1273,292766964684947476),(1274,15643401971192929099812),(1275,3514709),(1276,25692699239112873404039188),(1277,6641553030194527731764),(1278,77380587570810235804811452),(1279,815249400700018821),(1280,8302007728899599098006),(1281,14093884494344268505150),(1282,116010759012502),(1283,12544308434413078077460),(1284,154484940881940),(1285,77379554463061318557016224),(1286,115465033918152339079282710),(1287,10939973686),(1288,9371635123209427206198),(1289,15385147574503101579341),(1290,4612235510911798231076),(1291,7969808679346279424133),(1292,8781650078267037679670),(1293,7969961813278951940243),(1294,959366238378860676),(1295,314474553190480614179082043472),(1296,1157541660923166784),(1297,3121473),(1298,314474553190408538990710325280),(1299,2793769),(1300,2531625),(1301,1144014365272825887),(1302,1144031963700273247),(1303,972894631594852445),(1304,1148555358832550047),(1305,3449175),(1306,11806488200064138477599),(1307,11806488217657465503775),(1308,3449161),(1309,3579091732649654616072),(1310,14094852773211485429791),(1311,3579091732649788833800),(1312,1153061709319880926),(1313,231452566929416),(1314,114861087508183985141809188),(1315,32946549349748970031824902),(1316,124255954919495),(1317,1139514621721690274),(1318,3449129),(1319,486432743778287624),(1320,486432743442661412),(1321,9334867748498307186822),(1322,309521886338974382107604418637),(1323,1148548761762906291),(1324,13023964333070359429180),(1325,11363716799950899028004),(1326,86871083065377),(1327,100617461989524),(1328,1153027620096827559),(1329,77077359820568918949675170),(1330,140204713033950),(1331,11437553318590417354790),(1332,11806488200064608370720),(1333,202315508604967),(1335,1720444882952806479),(1336,122113314269300151913250848),(1337,1819512527936528430),(1338,38388006895682650443800607),(1339,4259926916113732481058193531796040304807936031),(1340,162731278073894),(1341,38386863152510234679238678),(1342,38385793119740276307787798),(1343,1531277205324841013),(1344,14020097521899197399100),(1345,38388006895662307465281567),(1346,193520556818464),(1347,1531292598487629849),(1348,29319919527907518889558048),(1349,9372081019710147657881),(1350,37783433354950489835978772),(1351,7969808679346279325747),(1352,16980386007),(1353,287221736446443471758726266900),(1354,193520556802080),(1355,4612235510914549719071),(1356,38386973855493775927328800),(1357,175926223028256),(1358,1148555905367113890),(1359,11843372712352948256828),(1360,6752319063033396625460),(1361,999917878961823879),(1362,3121433),(1363,6510945668661460155361527345627140),(1365,999917878961578119),(1366,1589788262325714952),(1367,1261090910939324424),(1368,1585336894332592145),(1369,186923151433810),(1370,3121493),(1371,11437373172956055117849),(1372,2576128491667288936085707345477676),(1373,180324605132825),(1374,1950163646374445104),(1375,99517748191253),(1376,103366375415972),(1377,180326417088520),(1378,180326417088537),(1379,11363577185613537116185),(1380,3579082725450399875080),(1381,1715907196317302832),(1382,623989487689483388551901577412),(1383,162738928484377),(1384,869298644079460514),(1385,1148557008301383839),(1386,3023201),(1387,3984933619668022067232),(1388,436899747094642720),(1389,180325611864134),(1390,35062427820024499074760724),(1391,1391629878721413128),(1392,262470492037476332793191841829),(1393,162732083421222),(1394,10330568530181138620424),(1395,3984857043629741932592),(1396,103366375415941),(1397,99517749108884),(1399,1481701871268839432),(1400,436887651124191252),(1401,194065949990934),(1402,1265547233580154912),(1403,554659404806624820135881441416),(1404,29319845686869884097691656),(1405,1720444882952634419),(1406,3579091732647238639638),(1407,1873533183140954144),(1408,12544308441011288948756),(1409,3481897),(1410,1337586683192983560),(1411,262466865186185465618499887131),(1412,32039670540121858879045636),(1413,1819512527936503857),(1414,391858251249369095),(1415,15975263202941212065817),(1416,170978420629512),(1417,1261038134381191175),(1418,70617630862870124648000514912680034308),(1419,9334863232798682423321),(1420,465525886210949823445525536671426419040260),(1421,1153061709319880894),(1422,119311306506264),(1423,122060220833942),(1424,1445673074249875464),(1425,19647258394216945212899336),(1426,153933775577110),(1427,162731277991944),(1428,7674638256168252850185),(1429,15790975927630359339028),(1430,29319919505397767626555414),(1431,7674764377299790995598),(1432,1589852584225742856),(1433,1878064823536468036),(1434,1445708812874547232),(1435,29319845686888028522807328),(1436,9335047913926496256052),(1437,62870046267194771252543621),(1438,2576106208444092040377174826680351),(1439,208915598884956),(1441,68725651447890),(1442,9298023809293577765012),(1443,972869339471618183),(1444,76774685706824348546637908),(1445,4686022498755199877167),(1447,972895731307806868),(1448,1441220604597764121),(1449,287227781813447324553695117320),(1450,14093884498192089227295),(1451,855784546461016217),(1452,77380661294719090073796767),(1453,1914093620555431972),(1454,484581366492117963356714798398534962233388),(1456,119302783664152),(1457,162730942447641),(1458,67103352927916547201744948),(1459,195721458909220),(1460,77378373754332164943773841),(1461,954846694020915332),(1462,77380661164111952100982929),(1463,17181712599),(1465,1153060604975915181),(1466,5213094309532466471032427897823368),(1467,195721459155021),(1468,202317522280496),(1469,17181712597),(1470,15101239489),(1471,1144019871287582878),(1472,963857191877664901),(1473,1008926177124515936),(1474,15101255873),(1475,572025877857533988),(1476,1135012672032972972),(1477,8302007728900404797638),(1478,1950085029480923153),(1479,972895730301067411),(1480,1603468390025166868),(1481,869298644079460476),(1482,9445881521098324426911),(1483,15975024496765919461384),(1484,186922681647124),(1486,12617998517),(1488,99515734925349),(1489,2951785314162053398536),(1490,7248314385),(1491,69824827482160),(1492,123615875086332472095555588),(1493,7969808689242353901701),(1494,14093884498192089145375),(1495,122113314174702019414515744),(1496,25692182586151525154996232),(1499,1477234009930588228),(1501,186922815889428),(1502,77379554463065167451390111),(1503,124252263604263),(1504,9445881521096176885938),(1505,9372081014208897974367),(1506,1585335794821480513),(1507,7969961829223414251670),(1508,15101264065),(1509,17181712537),(1510,3481957),(1511,972865490711134341),(1512,9445602264932722991264),(1513,9445602263832338882705),(1514,37782326356634788933533728),(1515,869299743725289634),(1516,77380587377136758183805088),(1518,77378373745326065200660625),(1519,1148524020133937318),(1520,1013431976379195542),(1521,633883637647924160275273744508),(1522,9335065930523156586658),(1523,7969952822025031950489),(1524,9445881514499442720934),(1525,22012264465),(1526,968391031027835033),(1527,38388006981259840262373424),(1528,180326417072145),(1529,100617260548231),(1530,15101075609),(1531,139647641436209),(1533,9371810781190369296534),(1534,1135012671898640556),(1535,69824827482120),(1536,963870386419851397),(1537,14093884482799195054142),(1539,1387155418836803634),(1540,100616455241791),(1541,77681785949494568201404552),(1543,68725986992181),(1544,38388006895679900456771609),(1545,77681785940487368946647176),(1546,15975173135897138167840),(1547,202317387661329),(1548,9408663735841026490518),(1550,105564995960997),(1551,9371810781190369230996),(1552,83572547788824),(1553,1148524020133961878),(1554,77380661366775035649687714),(1555,1265564827913945120),(1556,138548129792049),(1557,116557896908849),(1558,8781668101465398689926),(1559,2924825),(1560,116558434312327),(1561,140200014921903),(1562,104465887043719),(1563,100617260753055),(1564,100617461858341),(1566,83572548050968),(1567,999917878961823894),(1568,67707889606689056719814681),(1569,1585320401322909721),(1570,1139516821281816738),(1571,9445872513896586551469),(1572,38386973832963681350451225),(1573,7969952822021810364549),(1574,1153061709118161063),(1575,38388006850631808615448607),(1576,105562780467249),(1577,1135007166018068534),(1578,9445881514501053399206),(1579,162731278073864),(1580,1148518522240098457),(1581,1148518522441425049),(1582,14093884498192089202719),(1583,7969952809929397239961),(1584,972895731105456151),(1586,7047444454062500708488),(1587,103366241173637),(1588,633901771793508825542048366751),(1589,563003284097826848),(1590,1878069771338743844),(1591,38388006981259840597975120),(1592,186923151433753),(1593,180326417072136),(1594,180326417072153),(1595,1148557008301703358),(1596,76169005032684438986080286),(1597,27808430103891370167140360),(1599,9445872500153026781346),(1600,15385431333715688726596),(1601,15906472101),(1602,1148555359906439358),(1603,15906611365),(1604,968382781602914387),(1605,959367338091815044),(1606,17181630677),(1607,1153061709319749822),(1608,1153060607593250997),(1610,14093884494344469831742),(1611,1130522268155822230),(1612,1261025489527570437),(1613,999917878962176071),(1614,130568674428267821642678304),(1615,175926223011872),(1616,1148557008100139191),(1617,123159329734855),(1618,3137817),(1619,1396163717401862163),(1620,11437512784544503373843),(1621,869295345343127702),(1622,968380035039117471),(1623,968380035039142047),(1625,9445881522746920779935),(1626,10330559504839942021139),(1627,2576153251072795879983591515750420),(1628,68725986992164),(1629,2352987320682783589940046306942996),(1630,6161505288682851270664),(1632,1148557007630377119),(1633,13691822245),(1634,990910679707459717),(1635,8191327264456335212694),(1636,562987341178871816),(1637,8117540287063797440645),(1638,981897982156210240),(1639,1139534415548391605),(1640,1603345246266236933),(1641,180325611864072),(1642,180325611864089),(1643,11437512780695877107719),(1644,1144034165945630846),(1645,12752183459),(1646,7121289989798958989471),(1647,35061062616831362475524104),(1648,100617461145637),(1649,76169411023214990914322596),(1650,3578961118363514093593),(1651,12987070831176964505632),(1652,1711506404651393084),(1653,208915733127228),(1654,14020660519682112651324),(1655,7969961827575153287318),(1656,14020088509750529499195),(1657,20771337592410081520240230993746149422),(1658,16321605477540953281576964),(1659,1148557009039663292),(1660,1261089811427696648),(1661,103366375415956),(1662,11806353092076257017881),(1663,14020088509751603454037),(1664,162730942431257),(1665,195720855248932),(1666,9298127387684947132540),(1667,14020088509751603200059),(1668,114861087508183985142071364),(1669,1261054627055607813),(1670,1139516820879220884),(1671,7674638256168252850309),(1672,1024053),(1676,99143944872889204607090694),(1677,1153060607593250995),(1679,1720444884563615838),(1680,140204712902846),(1681,180333262413849),(1682,68725986828320),(1683,1477234009393643528),(1684,108312969494662),(1685,162730942341125),(1686,76170185763930494244798588),(1687,1771049578256566222856),(1688,7084410011351044702356),(1689,7932955736241568268447),(1690,972895727079120967),(1691,202317387915335),(1692,195720855248964),(1693,9445881522744773042329),(1694,8117540287063797629060),(1695,169329153187860),(1696,29319919473846178935898120),(1697,29319919527889374464360456),(1698,1387144422915153940),(1699,981902380337037398),(1700,176474837794824),(1701,2398355979149968146440),(1702,119688342092277903713206338),(1703,10921296748234464854024),(1704,67706598221985866740383840),(1706,32038674285319895036256262),(1707,1148524020133937302),(1708,116011094679700),(1709,9445881522747390787746),(1710,972895731106103431),(1711,15237582629114894598206),(1712,972895731106177159),(1713,1153027619290603581),(1714,972894631594459268),(1715,9371770247692936200340),(1716,4686035991409254129689),(1717,9372080983420290474079),(1718,103366375415980),(1719,1402114696782375190536),(1720,119860593524933),(1721,8043753310768959438996),(1722,309521886338974364513270726688),(1723,122408425186410819356295234),(1725,10957658747848140128288),(1726,1837515932202229766),(1727,1873550777609060432),(1728,187471430713369),(1729,14093884496544365264951),(1730,1265544484197007380),(1731,120960709206164),(1732,1148522920622260288),(1733,1148536114761842847),(1734,140204713017532),(1735,217710416314417),(1736,1771058585455820980232),(1737,470472529963214895553366401032),(1738,14020088513050138124341),(1739,77379074744117759553290256),(1740,453139853975778010760919326728),(1741,959367338091905157),(1742,5152286702359551268872271613706398),(1743,4564077015301645584507787325751447),(1744,119688268305299409180672066),(1745,14966907031),(1746,1153061707239284943),(1747,3579091735399238991880),(1748,14020088509751603462195),(1749,12617949347),(1750,1531292599292960835),(1751,14020088509751603462235),(1753,15237582613718174720022),(1754,1589821251701473300),(1755,180325745983495),(1756,76167972019532010070442038),(1757,954863736451145863),(1758,287231409033736142291944603668),(1759,13578452024990328553550),(1760,981897982156111924),(1761,14093884498194169970782),(1762,17181630617),(1763,16980386008),(1764,17114603736),(1765,855784545655709831),(1766,100617462005910),(1768,16980385945),(1769,202317387923521),(1770,115154464449357872502439956),(1771,309520072655024990791636844564),(1772,1139548159443738805),(1773,1013428127752511641),(1774,14905446628856175190060),(1775,17114603673),(1776,187473980727316),(1777,130870499888153826834022420),(1778,17114529985),(1779,16980312257),(1780,1153044660110418005),(1782,554658800159247563837660037256),(1783,116010758881415),(1785,9335065932723052347456),(1787,7969961822626344386713),(1788,1657384043010195473),(1789,486442092244508689),(1790,972864940955279495),(1791,4058720595962860273696),(1792,13221855397),(1793,972865490711117959),(1794,1135026966690889852),(1795,9408708777335999340706),(1796,99517748904068),(1797,1139516821349040288),(1798,14093884494345812033598),(1799,4686036008453496504368),(1800,14020088505352482988085),(1801,12986944724889504325663),(1802,14905446628856040955950),(1805,14093884498192559169598),(1806,7969961830873688367239),(1807,1139528917520457876),(1808,139102651064513),(1809,12148039828),(1810,98966247743509),(1811,72240955538811803695046806),(1812,1148555358832697534),(1813,999917327528419487),(1814,180324470562833),(1815,1157512525677469831),(1816,15237542077474378661910),(1817,107606942254149055151636500),(1818,186923151433748),(1819,37783285731457754636484630),(1820,77380587633858429484122274),(1821,8264965591174996852832),(1822,1391629878721429524),(1823,8389140533),(1824,15089819494548301324294),(1825,990910679573217413),(1826,887312492832915590),(1827,436895897662726166),(1828,14093884496544902135855),(1829,10330613566177009647636),(1832,864770297587572761),(1833,8302007711304795758740),(1834,572025878663061589),(1837,1143997876692230165),(1838,8301859076023881072764),(1839,35666890761360860283920406),(1841,9445881514501254799550),(1842,1008889885857849365),(1844,119859452272786),(1845,16980386005),(1847,233653469315137),(1848,633901469562008875439562670096),(1849,1153061709319364767),(1851,3023169),(1852,77379554490087314904318097),(1853,572010485164728405),(1854,2150158272886700134584116373004294),(1856,1661864000788758560),(1857,1148555358832697503),(1858,631424985020523768239476105268),(1859,7969817686545936883848),(1860,19647332181193240051105800),(1861,1441187619047596064),(1863,65289890352962715876794501),(1864,4280131067742616461394),(1865,1153044664272191640),(1866,9335065932723052249140),(1868,1873511190358032392),(1869,228704123486278),(1870,2535563671855448907461402672087084),(1871,1585320401322582033),(1872,2576153250165031468994611160416276),(1873,972861642219094025),(1874,7084265880767993774144),(1875,4685968450060703891535),(1877,46734747541524),(1878,391859900382593044),(1879,47834460512309),(1882,531460493849042991),(1884,1153061709319626942),(1886,3579091732649453232148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1561419 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa34087851d1319 0x20b423f80491062 0x235441d83a11056 0x20dc01180fb0186) (w 0x215a011c1050196 0x12607a8123055a 0x335a07dc56d1099 0x2f5c3f141058226)) (q (w 0x32406c86ea821f 0x93c51482e0846b 0x5b40b480630186 0x8455383ae84a3) (w 0x215c3e683750ada 0x3d40938123023a 0x8845d3833f04a2 0x23f40a18007056e))) (q (q (w 0x19a427f8de71182 0x379c19f88c0855b 0xdbc10542b389fe 0xacc15688af058e) (w 0x13fc6f388c1056e 0x1247518c56855b 0x30c496895f149a 0xedc4f987690eda)) (q (w 0x230415b8669067e 0xab40e284ff1bce 0x277c19f80ba8093 0xb1c1b783b50ed6) (w 0xab40e28049115e 0x226c48188c1056e 0x8c27f8de71cd6 0x8d611a83368093)))) (q (q (q (w 0x131a156c2c70175 0x196418542b3893a 0xb942478764866f 0x1c921b2c95109b6) (w 0x24b448346b1820e 0x13fc6f346d19262 0x95412c83a28e57 0x34450488168ecb)) (q (w 0x77c71e86828f2b 0x36140a947e381a2 0x213e19f80d1102f 0x1a8a46acaef082d) (w 0xbc417b86531906 0x130e648854b0986 0x1b22483c67106b2 0xf8c0da45ad8b5a))) (q (q (w 0x255e082823492a3 0x175e11183ed0bad 0x25ee2a1854b1705 0x1792037c1db00dd) (w 0x8e630c8239080a 0x2636193871315c9 0x213a4f3c5190601 0xc9a427c1dd0442)) (q (w 0x54438986150456 0x226c3cf88af020e 0x77443e8075109e 0x25ec4608eb906c6) (w 0x21e38080868457 0x2eba380c55309b1 0xdac745497b94e6 0xd64648436b92f6))))) (q (q (q (q (w 0x253c2f88a0c92f7 0xaa2f8c37d0222 0x135a015c0a504fa 0xb02052c3d507ae) (w 0x36ac431427d84e2 0x3ac0918d6687ab 0x254c085862a87af 0x64c0c882e08217)) (q (w 0x18ae16480ba8323 0x253e03683ed18e5 0x27ce15582b11395 0x273c05284291751) (w 0x253c29985230836 0x24b4052842d08b2 0x3262504c95f1a3e 0x3854315406b80d6))) (q (q (w 0x374c5718a6b04be 0xde408586048c57 0x89e06c8226941b 0xd22514c73f06d5) (w 0x17ac3124a6b87f6 0x21fc3974a6d8bd2 0x28c452083990c2a 0x1bac53943998cfe)) (q (w 0x28c6061868290ff 0x210a062c0c514e5 0x4446d94a419392 0x3b43dd4aa98ada) (w 0x4040e3815095cb 0x29ae53584d895db 0x2ea577c0e30f19 0x18aa11ac683046a)))) (q (q (q (w 0x1cfc4ef8a4d0fb2 0x15543b5876d0ede 0x11fc0c783b70ab6 0xf94578462b856e) (w 0x1c745578d6687cb 0x169c6a087bd0186 0x54438e8980955f 0x5ec29185089303)) (q (w 0x1b94356825f0932 0xed4462894f1ba6 0x24b451c87d90e82 0x18441a183330ee6) (w 0x1ef43d887b50f6e 0x7942d3828b031e 0xadc5d3855d08fe 0x1dcc4ea86c48687))) (q (q (w 0x384c14587bd0c1a 0x154c14544998abe 0x19fc3628c8f0c1a 0x10b40c885a68d5b) (w 0x26fa0c8c55d08fe 0x2a640bb817b07fa 0x125c33d85230a12 0x1ee450441778aba)) (q (w 0x1d443a98783179a 0x5ee2ae86690e96 0x1ef43b0802912ad 0x5ec0c880bb0d06) (w 0x6943de40bb858e 0x93a0bdc1d91c26 0xadc6398dd30ba2 0x1f643c18b0308fe)))))) (q (q (q (q (q (w 0x6960a887190323 0x14746484509820e 0x1edc1db8a95065e 0xadc0c881eb0ede) (w 0x219c35648c580ea 0xadc1d081e50b4e 0x8c462884308fe 0x69c73989428743)) (q (w 0x1cbc46886a506aa 0x240c3cf822b0cfe 0x8c1d0887d1076 0xeda0d3c3a909a2) (w 0x7260f2833f0392 0x93a0d3c23f034d 0x22741a1422b80da 0xe8611f802286ab))) (q (q (w 0xcbc0f2855d031d 0xd0a352c6710986 0x22c41a146ad907a 0x1cbe00282b71892) (w 0x1ab2433c0751301 0xe82397c0050e5e 0x3a221d0c1a70d4a 0x2a9a352c36f020e)) (q (w 0x33c42b80f50ada 0xedc1548c370f46 0xb44261832f1496 0x2e9c35288af0ce2) (w 0x8c41d81dd00ea 0x21f447e88d30cd2 0x69c1d0823f056e 0xe865018a76834f)))) (q (q (q (w 0x19645f3809d1985 0x13fc462c2f705e2 0x259a4abc0eb1287 0x25f426786591c02) (w 0x3ac4ab835d0d3e 0x1b34024835d89fe 0x7743524049834e 0x2ba2352c075056e)) (q (w 0x215c71d82371496 0xd8c1ba830d0616 0x22bc16881dd1b32 0x8c41d80750d4a) (w 0x21f448182b70092 0x1eea024c1a70d9a 0x2ba4072879110ce 0x79411b8a4b14a6))) (q (q (w 0x30d466d830b01ea 0x1a9601182d1061a 0x14263978509116d 0x1a94397884300ea) (w 0x1422352c1e506c6 0x1ab4421450983ca 0x1d4284472f800a 0x1c35645098e5e)) (q (w 0x1cbe15b8d988d5b 0x794356886780ea 0x1ab443388428d5b 0x1a9428482d103ca) (w 0xeca284c6cd0046 0x5dc39f8a7311da 0x374c4e785ff0bfa 0x248c51c87d9129e))))) (q (q (q (q (w 0x1ec43da87b70ee6 0x7942d387bd0f66 0x11fc2ae8669000e 0x2de21d9c2b7174e) (w 0x1f5453c840f177e 0x1a9623f87350efe 0xcfc356c7ef15fd 0x219c1f3862a90cf)) (q (w 0xadc0f288a3067e 0x1ffc1a1462b9212 0x50c00382210cca 0x18ac1aa855d0cd2) (w 0xd740a180070d9a 0x1260d380490a12 0x1a0c593806919e9 0xc4450682c5045e))) (q (q (w 0xd2407a8177061a 0x257c22c87d9044e 0x1cf43aa8923125a 0x1ef43d987b10f6e) (w 0x11fc2ae86690b4e 0xb643c641778cca 0x2d5c7438dfd00f2 0x7340f1884d102a)) (q (w 0x230c45c8177038a 0x5a20bbc8a50286 0x3a1c6fe807915de 0x78c42688150246) (w 0x69e27f81c5039a 0x2484341804119e9 0x89c1a48afb0742 0x248c496895f08b2)))) (q (q (q (w 0x1ecc3d8873d0eaa 0xd8c0d385a70f7a 0x230c45c88a502ee 0x50c23f855d0cd2) (w 0x2ec332822109fe 0x88433488c31172 0x1a2c4c2835d1122 0x2292020c0490db6)) (q (w 0x3d40838363122e 0x257c58c89cf1806 0xf9c1f68923125a 0x2ffc51d87b30f62) (w 0x20c40ef80750b4e 0x157423f80410046 0x261445c88c30cd2 0x106024868b0db6))) (q (q (w 0x169c07a86570f61 0x19a42ae87a3046e 0x1e7c26188c91496 0x2ee483886b0ce2) (w 0x157c46483991099 0x24b41a489cf0aa6 0xfec38a87131246 0x2e8c46a815107da)) (q (w 0x2ec452866d020e 0x20c423f81df00ea 0x241c45c886b1186 0x8fc02080490046) (w 0x1cac01140418082 0x1044ba88c1120e 0x12673580418092 0x2d8a05dc56d0be1))))))) (q (q (q (q (q (q (w 0x1c6c58187710626 0x1ad20bbc2b70e32 0x272a0d3c67d06ee 0x10dc2e9822507ce) (w 0x1ad4308864104be 0x89633286b7192a 0x29b2113c3e90ab1 0x3e441e431388fe)) (q (w 0x220c5758c190256 0x23d43b388fd05a2 0x38fc6f288c286ab 0x20f427d8797120a) (w 0x30c1aa889d01a2 0xd5648488b111ea 0x26dc3ea82b70c4d 0x379446185eb0bd2))) (q (q (w 0x2d432589ea8733 0x23ac05ac22107d2 0x24242f6839909e6 0x10de29a896c8733) (w 0x17ac2f785e90cba 0x130c3cf89048987 0x1d9c47e847f1106 0x22c41aa8399113a)) (q (w 0x1de21aac90911ea 0xe6600c8013003a 0x130e24d84f109cd 0x13a2278c4fb0f2d) (w 0x154c35b4509914e 0x15661888cc706c6 0x1adc2f8c553187d 0xd8c494462b8bd6)))) (q (q (q (w 0x1f4c4af85590c56 0x17ac6e888fd0626 0x24a2315c4fb0256 0x23aa3ffc4fb0256) (w 0x126c32e8d3907d2 0x1adc4018923178e 0xd8c27d812b0bd6 0x18ac48287ff060e)) (q (w 0x17c627d812b0be2 0x200c49c834d19d1 0xb4444e86610ab2 0x18ac48285f1061e) (w 0x22c409585eb09f6 0x17c654888f48ab3 0x2272315c3e91a71 0x1a4c6ca832f15d2))) (q (q (w 0xdd435988031272 0x4dc09c88590ef2 0x17bc2f4840109da 0x241427b897f0bd6) (w 0x1bd23ffcb851186 0x14ec31e85ef0bd2 0x1ffc20084c311d6 0x17c4482865d120a)) (q (w 0x17c645888f506aa 0x390c1f9853f1ae1 0x130c0d98d9f0ef2 0x13dc441849b17c2) (w 0x1fdc3e1862a8987 0x197c2f785e90d22 0x130c47589050a76 0x22c447a84f712fe))))) (q (q (q (q (w 0x15241cc44c38be2 0x10f41cc45ef8a82 0x13a428886510733 0x19442508398887b) (w 0xfe403a88d48733 0x10f407a839909ce 0x16f42e08471038a 0x130c2f784f70db2)) (q (w 0xd542ac883d0be2 0xadc35c439991ea 0x1b7c46181d106ea 0x13dc41e86710bd6) (w 0xe642a9857b10b2 0xe6647a83550ab2 0x10f641e80f911f9 0x216428e81d31a85))) (q (q (w 0x3d409b85531c86 0x387427584e70ef2 0x130e24d84f3171e 0x130c47580d70169) (w 0x130e44e85ed00ea 0x11fc2f685e90e3d 0x4dc58f88eb0cce 0x22742a9856510b2)) (q (w 0x2b5418945e987f2 0x17a62f4847f0b4e 0x216446181370781 0x130c2f481d303d6) (w 0x20f41cc88fd087a 0x22c447a83550ab2 0xb34301869286ab 0x10f6118889e8783)))) (q (q (q (w 0x1ff4359861f1b29 0x26ac3a5875512be 0x19d433082c705ca 0xadc0e444c38cd6) (w 0x17a606e8a928ab3 0x34dc34986390691 0x248c49c892d0fb2 0x1ecc3d887b7165a)) (q (w 0x1e24709855f0042 0x48c093811d10a6 0x197446588eb01ea 0x33b21a4c47f0bf6) (w 0x17b63458b5512c2 0x27922f7c5fb0c4d 0x2f4210fc21f07d6 0x1084468429b8536))) (q (q (w 0x53a1f5c5410d02 0x86432d45f181ea 0x744406461f842e 0x73c40a462b83ce) (w 0xfaa0e7c62b109a 0x32c44c462b8dba 0xb144f04681912e 0x8dc07a830b0292)) (q (w 0x39ac43a471f821e 0x1ffc36e8c7e8fff 0x1b745b747ff8046 0x227c73588e6913f) (w 0x177432d47ff8ffe 0x199c38f490789ce 0x2f5c44c80d303b6 0xcbc1ad8359188a)))))) (q (q (q (q (q (w 0x346a38fc0cb10f2 0x29841e5830b0b66 0x274a494c6dd0712 0x1b741e48bd90b66) (w 0x120c04149579252 0x124c22582a707a6 0x12cc6a383cf092a 0x14742a485b30962)) (q (w 0xbe41cc862b0dba 0x32c43c86e7103a 0x1a3466788988107 0x199c44c43998dba) (w 0xe642d9808317c6 0x1c5438c899d0e0a 0xe0c494868b02a6 0x1c7c4ab838b10aa))) (q (q (w 0x20e403a86e7103a 0x32c43c86dd0ce2 0x343444c40838ffe 0x20c06580c301ae) (w 0x20e3ff80cb1072 0x20c37381db1039 0x1ffc06588791072 0x1bc21c1c89f0107)) (q (w 0x1aa41ccc4b50bf2 0xe0a315c99d1246 0x32c43a43839ba2 0x94a354c8790d1b) (w 0x1792373cd470196 0x1c7e27386f18caa 0x37123ffc5771cf1 0x18dc6d446dd8dba)))) (q (q (q (w 0xd1c1a78380913f 0x1a5c318869a8703 0x13ac28985928d2f 0x183c35b451389da) (w 0x94258469b8ac2 0x1ef438e80d502a6 0x1652012c7b3133a 0xdbc51283b11382)) (q (w 0x255e2bc8c769253 0x133c265850d0aa1 0x10cc13489ca8a1b 0x272a219c62d048e) (w 0x10ce21982b10a7a 0x139a4bec65909cd 0x1e1a4bfc3dd07be 0x19d412d49818eaa))) (q (q (w 0x177c27349ab86de 0x26fe36386c90ca2 0x270645680cb1155 0x214c3fe8abd05d5) (w 0x23c415b85ed19da 0x2f2445e83471bbe 0xbae6e888ef0a02 0x45455185af168d)) (q (w 0x239c0958c1f061e 0x377c5e4867105d6 0x2fea175c2d10a02 0x2d1c35f83bf035e) (w 0x245c6e281151546 0x17b6168812b061e 0x17b457583971acd 0x239c5b0812b122e))))) (q (q (q (q (w 0x17b6168814310ea 0x214c47781d90691 0x31643668c191442 0xbac47488750d56) (w 0xcbc57586710bda 0xeca1a4c2d105e2 0x22f43708a4b0506 0x4743c48bab078a)) (q (w 0x146c1a488f11ace 0xbe443a88eb05e2 0xbac47482d10286 0x2fca141c6710bda) (w 0xb4414181151b76 0xe5c0ab8aea8507 0xd26168830b061e 0x1f641d9c5fb1ba5))) (q (q (w 0x11fc2d387b7139f 0x1b3451088ef03b2 0x30924e9c55f0d56 0x178408a8aeb072e) (w 0x274c168823b046e 0x21d462c88530692 0x17b417588e905a2 0x8ec08a43498506)) (q (w 0xb44091830f0f82 0x2f5c3e28ad093a7 0x359c07a87e5117a 0xb4443a8aeb05e2) (w 0x214c1a488f10bda 0xbac474847f13a6 0x55c5f9811485d7 0xa0e168828305d6)))) (q (q (q (w 0x257c22c83790449 0x169c3d987b11246 0x23ac465866908fe 0x26a2112c1cd0abe) (w 0x22f423f833f056e 0x73411288f11aae 0xd8c14188970abe 0x23a40a18b61061a)) (q (w 0x357c3b442eb8a02 0x19a437e83b10c62 0x23c419f81e50aba 0x214c6558c59117a) (w 0x14045b088e905d6 0xd8c14188970286 0x2c0c57142eb861a 0x32ac45e8d3f0ea2))) (q (q (w 0xc3c1178283112e 0x17b619f80348693 0x20cc3fe863f1bc5 0x379c477834d0422) (w 0x8462b285ed117a 0x23bc37ece3f1179 0xa0c44b87971bca 0x374468888ee9067)) (q (w 0x20cc478821111d2 0x1994110834910a6 0x225c186836305d6 0x33b2108c0c30506) (w 0x1a2c1a682e91326 0x1ba445e42eb8cca 0x88417588ef1bce 0xa0c44b8bcf038a)))))))) (q (q (q (q (q (q (q (w 0x22f436d83528693 0x7340f2881b10a6 0x225a1a9c87503c6 0x1ef43aa82830d06) (w 0x11fc2ae83530b4e 0x23a43328b4911de 0xd2427d850116c2 0xa0c44b814301e6)) (q (w 0x84416c82c50186 0xc1c62640f38d56 0xadc24c43078ca6 0xe3442988bd03b2) (w 0x19bc1838311132e 0x23a44198b6108fe 0x194c07988f11bbe 0x19c2079c1430422))) (q (q (w 0x1e5c4778e3f1442 0x846141889711e2 0x1fdc32487c30ba9 0x17ec1a6886f05d6) (w 0x22f2175c6650cea 0x37446f388e90bda 0x88410882eb11de 0x214c0618283112e)) (q (w 0x3ce07981570246 0x99454e831f1781 0x20a41e683cb04e2 0x5ec45e4157871a) (w 0x48c0ad885302ae 0x5ee17c887511d6 0x34ec42981d90931 0x38fc15b88ef0cfe)))) (q (q (q (w 0xe34183831085d7 0xbac45e83079aae 0x23a423f866f02f6 0x23c4108850116c2) (w 0x5ee14188970286 0x75c0b280791035 0xdfc3a04165838a 0x257c08583790742)) (q (w 0x1ecc3d88923125a 0x23ac46581650b4e 0x8423f855d0cd2 0x26d413883cc82cb) (w 0x1e240b2885303e2 0x43c13383110476 0x894429416590ea 0x5941b1838b0423))) (q (q (w 0x88433280f305b2 0x2d840bd8283112e 0x59628088e90286 0xc3465583630421) (w 0xa0c44b817b02ca 0x1404474814316c2 0x846558881a82cb 0xa0c44b83630449)) (q (w 0x2d840bd850111d2 0x59409188530286 0x1ec415f8210844b 0x21d4185865705ae) (w 0x23ba108c55d0cd2 0x84411b8bd91692 0x56c4298225079a 0x23a40b280f50246))))) (q (q (q (q (w 0x50c27d850116c2 0x225c332817b0d56 0x59645e86710506 0x846355812b1691) (w 0x30ac112c53517dd 0x11fc108816903f6 0x1b7c47788e90bf6 0x22f40b2866f0db6)) (q (w 0x225c332817b01e6 0xcfc1db41658506 0x7141278b030ede 0x8460b5816900c6) (w 0x232c108834316c1 0x884079814311d6 0x374447482b702f6 0x225c0b28e3f11de))) (q (q (w 0x1f9442940f38506 0x3d4095812311ce 0x3744474847f01e6 0x225c0b28e3f11de) (w 0x1e2a079c17b0506 0x116426d8953092e 0x24f43d88601125a 0x11fc33a8669085a)) (q (w 0x1cc6bd824e82cb 0x1ce445e417b856a 0x194c11788971956 0x2e54182891711de) (w 0x404429839f15a6 0x1b4c079883701ea 0x22f40fc81568423 0xa0e36988751c7e)))) (q (q (q (w 0x19c42f085ad02ad 0x21d471f88bd17be 0xb7401188ef0da6 0xe3437e42eb81e6) (w 0xbac1628794860b 0x23bc1418853060a 0x3cc41b82dd0046 0x2cc09e42118422)) (q (w 0x2a742c08aeb0507 0x8dc2f086c50d92 0xb4448b8c350616 0x74439742eb8da6) (w 0xe341cf88bd10a6 0x225c16882eb06c6 0x20dc26888750422 0x3cc41b807501e6))) (q (q (w 0x3cc2688e928423 0xb4467c82f085d7 0x64444b832f0e32 0x7ac03a8e3f18d6) (w 0xc1647780f3106e 0x1aac17586cd1442 0xc12108c21111d2 0xbae07982dd0046)) (q (w 0xbac44b847f155d 0x1d42ae887503d6 0xbae079883711e2 0x21cc477865d1691) (w 0x13442cb82eb117a 0x2bb2175c21101e6 0x214c182cc5d194a 0xf2218fc3630716)))))) (q (q (q (q (q (w 0x2b046b6834384de 0xc7c185823715a2 0x23bc688889705a2 0x20dc43a80830dbe) (w 0x364a041c4d101e6 0xb4415b8d9906c6 0x1d40ee884f112e 0x23ba18fc0f3106e)) (q (w 0xc7c45e43499c7e 0x1d410888f10106 0xbac47480f3106e 0x3d406187c08107) (w 0x225a108c15102a6 0x191c5cc42eb99aa 0x160c6e0431f816a 0x32c43c43538b0e))) (q (q (w 0x39ac54886a88933 0x86410a85e48b07 0x85c12b8ce28b5b 0x2222300c2610426) (w 0x1f6c27d87971c7e 0x13ec3c687970c02 0x1aa600d80170022 0x6c3d7812b141d)) (q (w 0x218a362c0170022 0x1a2c374ce3f0c02 0x5c008801b0f1a 0x1cbe24789ec8dfb) (w 0x1a7408a887d0c3e 0x371417782f31522 0x1a761098017042e 0xb1c1b7833f0415)))) (q (q (q (w 0xadc362869d0fb6 0x223400d80170022 0x1e3435486fd1112 0x1a7600b80110036) (w 0xbcc30080cb0229 0x21e41098017042e 0xd041d741158d3a 0x32c02487888c03)) (q (w 0x4543ed8e3f1112 0x1e34415869d10f2 0x45600b80110036 0x1a7633f849b0c3d) (w 0x2c222b7c7ad0add 0x12242df46a980d2 0x1ce615b89aa8dfb 0x1744267851d0d2d))) (q (q (w 0x2741fa479587c6 0x1f0623381c28f5b 0xf523f2c5531935 0x2a419c86306b2) (w 0x3a045bc400b809a 0x2aca4c9c2b710e7 0x34cc42349978a3a 0x6c1b783750f5e)) (q (w 0x85400b8011042e 0x65454a49b586c6 0x1c643db83b702a6 0x1d415b81910ede) (w 0x6561d4811503d6 0x1adc3068d230b59 0x1ec43da895f1472 0x1b143dd81d30b4e))))) (q (q (q (q (w 0x22342b2836308fe 0xe2c42882571b12 0x1ebc0ca886b19b6 0x16b600d80170022) (w 0x1ec4362c1cd0b4d 0x16b443c86690cae 0x21442b2873101ea 0x336c6c4838b111a)) (q (w 0x4400d82570f5e 0x21ac23f8215002e 0x1c9c2f24257832a 0x11fc10c82150b5b) (w 0x1f543c585fd0e4f 0x248c24b83f907f6 0x29ac26d84d912a6 0x95c336888310e2))) (q (q (w 0x1a36024868c892f 0x117456184671651 0x1c9c00f83f90812 0x17ec31682a70572) (w 0x4400d868d1112 0x1e0c268847f002e 0x169c0e287a50fb2 0x1cc649687b108fe)) (q (w 0x174c49187d50e4d 0xfb402488890bf6 0x18d4323878907f2 0x136c48e84d9092e) (w 0x5c008801b0e62 0x1f6a24bc2570cda 0x85c4b386359a22 0x6c00b80110426)))) (q (q (q (w 0x14b41138d7e8e4f 0x11fc39388750e63 0x41c34688891056 0x1a5a24bc257092e) (w 0x167c3d989390bf6 0xf54444832f0a6a 0x654435847f1066 0x1c9e23f873087ab)) (q (w 0x1c3a398cdb50b3d 0x11fc43a870f87d2 0x2212419c3d50cca 0xf8c06186831302) (w 0x126c27984c71b0e 0xfd407784ca90e3 0x24e459f88890a96 0x21c428e859f0f66))) (q (q (w 0x13cc24d861f0ce6 0x1eac23f81431066 0xf5416382dd092e 0x5c008801b04ae) (w 0x10842878d3c87ab 0x187c6f288338d12 0x222439387890936 0xf5441584fb1bce)) (q (w 0x4400d84970f56 0x6544358261002e 0x126c419861e87ab 0x6c446855d0f56) (w 0x379413080170022 0x9860ca886b07aa 0x38a43068673086d 0x211c36a83930d92))))))) (q (q (q (q (q (q (w 0x21e42ae855f111a 0x21ac23f826109e6 0x19741ea8553032a 0x21e2130c8890bf6) (w 0x1eaa21bc69d0d1a 0x10dc446855d1c42 0x5c008801b04c2 0x9861ea819510d6)) (q (w 0x267421bc0d7063d 0x335407c877f0fb6 0x1eec00b80110036 0x21d443586db1b8a) (w 0x5c00d80110f56 0x25b45248ada892f 0x89c2fd86750efe 0x157424b88890a5a))) (q (q (w 0x65423f8219042a 0x98443a866307aa 0x18b41218418842b 0x32e42fd877f0faa) (w 0x8661f4847f044e 0x391a121c26110ea 0x371442887bb01fe 0x5c008801b1982)) (q (w 0x90c44484990daa 0x6544358215111a 0x98443a83e904ae 0x8562908dae832b) (w 0x34ba121c64116b5 0x218a12bc1eb056e 0x53c0da80c305e6 0x19343cc8715179a)))) (q (q (q (w 0xfa410982171566 0x1ebc083853b00ea 0x1eec43c89dd0922 0x22242fd850109ee) (w 0x1b7c5bd88750b06 0x5c008819510fa 0x21f436f86710036 0x278c5634213832a)) (q (w 0x170210bc221086e 0xd1c3c642618876 0x96c00b80110036 0x1d9c44689b50cea) (w 0x1e3415b819510fa 0x5c008801b0426 0x96c2c1888884b7 0x22220cac19510fa))) (q (q (w 0x65443c868d0dd2 0x5c00882130f1a 0x11d458440118036 0x6e27b84e6802f) (w 0x49450041958af6 0xf7400d421389f2 0x214212dc01107be 0x96e12d857b0396)) (q (w 0xf7c1ee84fb09d5 0x76440889650022 0x10ac12d8b8303d6 0x1344008841f084a) (w 0xf5627d881084b7 0xf7424bc5790035 0x2a6a24cc01107be 0x1474468458384b6))))) (q (q (q (q (w 0x2e0c27d87bb1886 0x10ac20f84250932 0x1ee433f80110d9a 0x160e2c187970ee2) (w 0x187e33882d10d75 0x139c2a983471511 0x19363c78b830a6a 0x1a3654a82270f65)) (q (w 0x14d412d84f30f12 0xf7c1ee864d0f1e 0x160c24c8b8304b6 0x4420f842b084a) (w 0x1eec23287888b07 0x2252326c4fb09e6 0x37747258151018e 0x943de87bf0e3a))) (q (q (w 0x13cc3c48a950cbe 0x2e0c12d83d10ef2 0x10ac20f84250932 0x4943dd897f01ea) (w 0xf7c1ee858b09de 0x160c1b688510022 0x109424c8b830a6a 0x1a76008842b083e)) (q (w 0x162c34e8d210f1d 0x160c1b1836d10a2 0x1aee16888da8d3b 0x1c743a28cb512b1) (w 0x943df836706e2 0x2a5432f88510f7a 0x1e246c580f50f76 0x1de4279891709f6)))) (q (q (q (w 0x160c1b1825b07a2 0x1aec3c7853505a2 0xf841ef869d0f5e 0x107c21284991706) (w 0x1ebc30f80110856 0x441ef83dd0d3a 0x24e42fd8e10804b 0xf6c51785a30f66)) (q (w 0x11943c4801107be 0x13ac2a9812b0f76 0x96c1ef83dd09ce 0x107c21284991706) (w 0x943ed80110856 0x109424c8b830c9a 0x1f6c008842b083e 0x19344bf4367804a))) (q (q (w 0x1ebc1b688510b16 0x109424c8b8306ce 0x160c008842b083e 0x34821b3c0250fb6) (w 0xd9c3c7858306c6 0x1194271879688cb 0x3af2232c3670f1e 0x13cc3c4847f01ae)) (q (w 0x119427784eb0aa6 0x12645c183df07ba 0x44215841f084a 0x1e3a012c0250fb6) (w 0x1eea1b3c36709e2 0x3352012c367004a 0x11fc2d387b51472 0x25fc279878906cf)))))) (q (q (q (q (q (w 0x165c2b2859308cb 0x96c00884250856 0x1266012879110a2 0x18345268acf0bc9) (w 0xadc1da86b90eda 0x154c00883dd07c2 0xdd424c8b830036 0x10941ee842b10a2)) (q (w 0x96c00883df083e 0x2a24cc0250f22 0x2b145b18151018e 0xadc6858075025a) (w 0x1ed438e873d1472 0x1e2423f85a70f7a 0x110c2a984f31706 0x66409b84ef09d6))) (q (q (w 0x10ac1e882f90932 0xf7c20f842507ba 0x2e12d84d10022 0xcb4096c60d0311) (w 0x441ee83e10d72 0x6261b783b50ed2 0x6242a9818509dd 0xadc1da876d0e2e)) (q (w 0x96c00883df07ba 0x1ebc012879106de 0x14dc48f400b8016 0x107c00583d4830b) (w 0x626008842b084a 0x4ac3d78db30c45 0xf7c1ee84eb01ea 0x2044012879104b6)))) (q (q (q (w 0x10ac212841f0016 0x96e2a981890022 0xf7c1ee818909cd 0x2e0a12dc25b0022) (w 0x25fc4b284f90aca 0x10941ee842b09de 0xcb626883df083e 0xdd44b2818909d5)) (q (w 0x1e44005881104b6 0x10941ee842b004a 0x134400883df083e 0x25941be87ae8017) (w 0x13aa012c4d10256 0x9400883df07ba 0x277c518402589f6 0x1e2439a84f30996))) (q (q (w 0xb1c03a8217164e 0x3e43ed81898f5e 0xdf442881951706 0xf6c21582370f5e) (w 0x1eec26883df083e 0x441ee8425004a 0x96e11e8217845e 0xb246c780651165)) (q (w 0x1a0c53c824b0596 0x13cc26540658442 0xb4456882f08597 0x1e2406b87db07ab) (w 0xf7c1ed80c30596 0x2c9c51384368933 0x1b6c1e444f980ea 0x2e74177826f0d12))))) (q (q (q (q (w 0xb445688d6d0cb6 0x187e6f3878e8b07 0x1e244db84f30bf6 0x1f6c59384f90e6a) (w 0x96c03a84990b06 0x33341ef822f042e 0xd8c20f842b0016 0x109435580250f76)) (q (w 0x367210bc3e10022 0x350212dc6df0cde 0x71423f856501ae 0x32341e68b830f12) (w 0x4dc428825b16de 0x33341ef831100ea 0xd8c20f842b0016 0xf7410b85e50806))) (q (q (w 0x4421286ab07c2 0x2e0a10bc0250f76 0x6240ca82fb0fc6 0x1ebc1be82c710a2) (w 0x107c1ed842b042e 0xf7401287bb07be 0x31020c4c011084a 0x6243ed84d1170a)) (q (w 0x10ac212800b199a 0x943dd8011083e 0x15940e98464804b 0x4dc3dd88510b26) (w 0x44212842b0256 0x1f820c4c5970d56 0x32bc0cac7db0cce 0x154c2c987bb0f12)))) (q (q (q (w 0x13ac27784fb09e6 0xf7c1ee85970312 0x2c66680250d56 0x4420f842b084a) (w 0x6245c28b828313 0x10ac212800b199a 0x4ea0c4c011083e 0x13dc2bd84eb1b8a)) (q (w 0xf7c1ee801b0dbe 0x10ac212800b199a 0x85e0c48011083e 0x2cfa12dc9190c3d) (w 0x379c3c786750a6a 0x333412d88031272 0x1ebc33580250016 0x109410b8b830312))) (q (q (w 0x96e008842b083e 0x1eec17dc4d101f1 0x85c5c1825b09f6 0x44215841f084a) (w 0x13cc3dd8789032a 0x2e0c012825b09f6 0x10ac20f8425042e 0x19c1e941958022)) (q (w 0x12cc258814f092a 0x1d7c2cd899d0e36 0x35c4aa89350eb2 0xd4434440678cce) (w 0x3c4178425b86b2 0xf7c1f0865b04b6 0x10940058ccd09e6 0x96e008841f0856))))))))) (q (q (q (q (q (q (q (q (w 0x1ef21a8c54f1bb1 0x3a7c03880d3172e 0x19bc152801f03d2 0x3d41a8878f0a5a) (w 0x107c2128b830f12 0x96c32980110856 0x1eec3c480670fb6 0xcb442880f509e6)) (q (w 0x155c2b084ef12fe 0x2e0c0ca85530aca 0x6243d7866b042e 0x33341ef83dd0ef2) (w 0x107c21584250016 0x7e01286ab0022 0x1c3a012c6d51919 0x1e24033c47f0cc6))) (q (q (w 0x10940058ccd004a 0x1e44008841f0856 0x37144084071803e 0x1b5424b8b8300e2) (w 0x2c66683df07ba 0x4420f842b084a 0x1e6200fc01f0f22 0x1c62598a8d0486)) (q (w 0xb446e483230cb5 0x8c405883808313 0x19d41818301087a 0x19e410e82230c86) (w 0x31b459f8697113e 0x24e449885fb0cba 0x41c44587150e26 0x30c0c487af0cda)))) (q (q (q (w 0x24bc265851d0f1e 0x1de41f084fd098e 0xf7c25587bb07a2 0x109400f8d4707b6) (w 0x2c6008842b083e 0x154454a8b310999 0x1e3c0ef868b0a6a 0x12ac3dd80750092)) (q (w 0x7c6a383db07be 0x107c21280b11706 0x4f2058c0110856 0xb4460c829f0b02) (w 0x65624887208313 0x14ec10bc65f0de9 0x17ec12dc4910487 0x1e24373878f053f))) (q (q (w 0x109400f8d470162 0xc0e008842b083e 0x1f1c4fb853b095d 0xfa418186410ba6) (w 0x197c6a384910bf6 0x10ac00f86e70f1e 0x1e240088425083e 0x89c74d40b18162)) (q (w 0x1e6c3c7430388fe 0x7c6a384910196 0x44215841f084a 0x18d2196c0b10fb6) (w 0x13fc56643518162 0xd44024878e8703 0x7c6a3832d0f12 0x44215841f084a))))) (q (q (q (q (w 0x19043188e90803f 0x16c5ef432d8c86 0x1a421a8c2d11846 0x39c3d543d1865a) (w 0x49c3d543d381c2 0x3ac17843e1823a 0x1e403b87aa8807 0x301c06e8a06883f)) (q (w 0x7a212c99d13be 0x24e434b442b8026 0x327a24bc76b08cb 0x77424cc6971446) (w 0x330c26544b1868e 0x133617b84b3813a 0xb8a27cc1ed130d 0xeda171c9df1272))) (q (q (w 0x21da2c1c2b503aa 0x2664257459b80e6 0x187e331899d1246 0x1b821aec35d047d) (w 0x38245d583c50b72 0xbb411f835d09fe 0x380426742ed9286 0x13fc4a1827705da)) (q (w 0x13fc3d684aa84ef 0x23c44e4827685db 0x14d44d142779146 0x23221aec041121a) (w 0x188e5bd86df03ba 0x137a31acb05049d 0xdaa26fc55b07f6 0xd74478464d8dd6)))) (q (q (q (w 0x210c10d80f90b2e 0x210c0ef88a304ee 0x1dbc64f435d84ee 0x1d41278b03068e) (w 0x2324735890d056e 0x240c5be86230436 0x23c413b884306ba 0x19841a08cde84ef)) (q (w 0x1b64464890d056e 0xe4116435d8dbe 0x154c1b2462385ba 0x6040e288fb0b7e) (w 0x147464f81451b0e 0x24b43c2876f05c2 0x1cec58189df05c6 0xd0412787350e66))) (q (q (w 0x243431b863f056e 0x1b7c36c835d1192 0x8b20a2c07509fa 0x5143384181807a) (w 0x210c27e821b0c46 0x3440ef8af8828b 0x210c23f80750a3a 0x114a171c1451206)) (q (w 0xb8c116835d807a 0x38fc48642e385ba 0x205a229c04106cb 0x243406881df069a) (w 0x514481821b0082 0x210c03a84f311f6 0xb74116404185c6 0x16945c687bc828b)))))) (q (q (q (q (q (w 0x2fdc1858485045e 0x28b46008825077e 0x7140f881fb047e 0x5ac28e86590936) (w 0xf41ae84cb02de 0x240c0a280e9005e 0x8b627f821b16fa 0x13e2171c5850a21)) (q (w 0x114a240c481166a 0x132c24d88fb0b2e 0xf446480e909fe 0x512229c22d028a) (w 0x240c27f854706ba 0xbc0b744f988a6 0x217c0f9814501d2 0x296c3a589310346))) (q (q (w 0x13e448686610682 0x232427f821b058e 0x5162298903045a 0x3a40178c1306b9) (w 0x131c5bf88a68c47 0x284412885b903e6 0xd0415b86230452 0x374411f890d0302)) (q (w 0x13fc16e821b116e 0x114c481822d1192 0x1dac15b86008303 0x296c42f89df1456) (w 0x19841a0849b1bb6 0x13e40a2890d11f6 0x114c481818105f2 0x86c020822d1192)))) (q (q (q (w 0x156c2398b2c8083 0x60624d82ca828b 0x8a609781350f21 0x126c01e80390595) (w 0x23c402082768073 0x71415383ce8083 0x1c7439e8153049e 0x103c69a859e845b)) (q (w 0x1d45828b2684ef 0x114e2008b8a8597 0xd742a2853f0025 0xd1c0f083b688e7) (w 0x156e2b8851089f3 0x5a228bc1df0a2d 0x394264460189fe 0x3445494679893e))) (q (q (w 0x23c2344c2c703ba 0x240234ec8e91bbe 0x243235dc7971b92 0x1aec48186e99cd6) (w 0xed234ec69d09fe 0xadc6d987690396 0x1bd62b683750222 0x390c26585b911ed)) (q (w 0x75419f817a8e1f 0x219a390c0791046 0x16e4267875f87c6 0x884390816f038a) (w 0x14043118a5f1142 0x146c1ef47219cd6 0x1c846b28659093e 0x19c41d48143022a))))) (q (q (q (q (w 0xcfc750451b8a02 0x146c06189c70cca 0x22d47358375056e 0x39ac34e856d0dea) (w 0x2c7c4c88c0a8a37 0xd8c2b446f58a02 0x2d1c1878311058a 0x271c2cb8977067e)) (q (w 0x14043388e5d0952 0x39ac07480e30f1e 0x7cc28d885c8e43 0x25dc37a88f90e42) (w 0x14042cb86711cba 0x3a4071878f0952 0x25dc33846f59cd6 0xdbc19f85e68e43))) (q (q (w 0x179e2cb84a90d3a 0x13246a5822f1409 0x18040b585b900c6 0x23e2300c5010ce2) (w 0xadc300812b0a36 0x165c254869d06ea 0x1bd4729885d0396 0x39ac28085e7116a)) (q (w 0x2e425989668a37 0x16e40b48e0307b6 0x133a05cc4c917ce 0x259c7018e010b72) (w 0x196424f83df15d6 0x1d0c38740b98172 0x8fc05cc0b90c46 0x140428d88a1138e)))) (q (q (q (w 0x1c8473588890952 0x3a8228dc5010b2e 0x179e333833f01ba 0x1262300c1d502f9) (w 0x47c2754623868e 0x107421385508d3b 0x1f743dc8bc48deb 0x228a387c5fb1ba6)) (q (w 0x14d46f2893d0cea 0x197423f870f1122 0x2df4448470f8bf6 0x24e41a386928ef3) (w 0x1e262fd865d1006 0x223c1b18b571091 0x19d44dc86b516aa 0x228c33a87890cd2))) (q (q (w 0x226432c85531bbe 0x5fa3cdc7790936 0x21923d6c3470fe6 0x21a445047bb8cea) (w 0x371444c80cb0f7f 0x1fce6ef88a28fc3 0x8fc44b47e18fc2 0x11943ea47e18fc2)) (q (w 0x12242438dc0902f 0x371428d8680904b 0x12434048339142 0x20ca432c899108f) (w 0x1802419c8a10db2 0x375a434c8e11cee 0x3a444b834707d2 0x1fca435c65d0186))))))) (q (q (q (q (q (q (w 0x1e4409848317de 0xadc32e850102de 0x20cc28e85fb10d6 0xd1c40b88e08fe7) (w 0x17ec3f981fd1026 0x13e23f9c51d1066 0x2fd44484817892e 0x258459f47f38fe6)) (q (w 0x27ea435c6751236 0x165c29d81c50c46 0x21f63698da490e3 0x223c5aa8e531091) (w 0x228c33a89ab0f12 0xfcc44c8dc110fa 0xd1c24d849d0f36 0x390c07484cf056e))) (q (q (w 0x1fcc41985010ef2 0x174c32382168f37 0x19d459f87f70f86 0x17ec1f488838cba) (w 0x1e6c44b88958a76 0x166c409489f9066 0x15e423880591132 0x1b4c2e085c70ae6)) (q (w 0x21c429d889f1146 0x1fcc280879b112e 0x332202cc8330bf6 0x228444b83e900e6) (w 0x1b4c2808dc716f6 0x20942e3459b9146 0x3794448479b83fa 0x204c2cd85010fe7)))) (q (q (q (w 0x228c36985010f36 0x124419682168b37 0x225c44c879b8bf6 0x147474a85451142) (w 0x15e42be8dc10b36 0x1efa2cdc8a30ae6 0x1efe26888970d02 0x128c412c2d9178d)) (q (w 0x21c655089910fb6 0x21c40b685af1795 0x21c602c8aa10a02 0x2384409489f911e) (w 0x1fe43ed8dfd0fb2 0x258c54080e31092 0x1de42d7834702d2 0x227c44c87bf047e))) (q (q (w 0x164280888f1542 0x1f823dfc65d0b36 0x1efc3d688910dbe 0x1eb632e859b0aa6) (w 0x257c5a38c091c35 0x21bc07187f10fb6 0x16bc1a3889902d2 0x225c11f877910e2)) (q (w 0x14044478aa10a76 0x1eb433a855300b2 0x1e240bf47bf8b36 0x14ec44b87790cea) (w 0x1efc3d6859b0aa6 0x47c3ed459b9066 0x218c1fb87798252 0x21243c48bac8f5b))))) (q (q (q (q (w 0x19d45508121111e 0x1b6445087ad1132 0x1b4c45186df1122 0x140402c859b1796) (w 0xdd43c48c5c8f7f 0x22843d688990cea 0x228c36f88910db2 0x1642cd8bcb0da6)) (q (w 0x1f6460b47898a02 0x1dc3fc82b71026 0x38c1a387db10de 0x1b7c4488059112e) (w 0x1b6445086750bf6 0x96c5e586d31146 0x21240f9897902d2 0x226433a85fb0f12))) (q (q (w 0x228c36c88a10f5a 0x1642cd8bcb0da6 0x16b202cc7bf0a02 0x1e9402e805b0fb2) (w 0x127c26d85fb0fb6 0x11fc450848f0caa 0x13fc07a80491aca 0x157c550888f0cda)) (q (w 0x48442487791132 0x102202ec0591136 0x48602c800d0dea 0x204a0b2c55d02c9) (w 0x16437a425b9bf6 0x6b459d825a8813 0x32142c881b91122 0x226c2f283090d96)))) (q (q (q (w 0x3a1444841b980b2 0x24b434b84db068e 0x1f543e986391272 0x6e4306862512da) (w 0x10246e084490876 0x17ec09081651146 0x127402488a10cba 0x2264328848f0caa)) (q (w 0x227444981810996 0x17401084ff01ea 0x147402c889b08fe 0x1f543208b328243) (w 0x17ec32e862512da 0x21242af870e8373 0x143c28586cb036e 0xc41f98d730916))) (q (q (w 0x59445184bb006e 0x3d402e80210cba 0x2e944098893113a 0x22840dc860d0bf6) (w 0x4841f184ff0092 0x16444d847f0a3a 0x16444c80490dea 0x228c2b2886a836f)) (q (w 0x196c16d83250d96 0x35cc2a1850f1142 0x177420085df1b46 0x169212dc88f0a3a) (w 0x22440f282db929a 0x21ac1be88a10e56 0x142c6b9892b1146 0x212412d84e70aa6)))))) (q (q (q (q (q (w 0x6dc0958125111e 0x3d428e81210976 0x11fc02e800f09fe 0x592090c0591136) (w 0x8444e88930a6a 0x2b546e941658cba 0x163444888491c26 0x38c20dbc6cb190a)) (q (w 0x103c2e6877d0c76 0x6dc18485e507f2 0x17ec0b288a30c2a 0xfcc4508dc10cba) (w 0x195424e889907c6 0x133c4328651091e 0x11fc09084c91b0e 0x3d402c889b00ba))) (q (q (w 0x13fc3f9405d89fe 0x59602488a08243 0x6de45086cd1919 0x5960db81651131) (w 0x299458d858b02c5 0x2a4434041638d9a 0x37fa0dbc8a102ca 0x2284532860d08fe)) (q (w 0x1ef41978c1484b7 0x154c1a985a3041a 0x22840b2868104b6 0x21240ec82b706c6) (w 0x6dc44d8891073e 0x1b040b1820c84b7 0x1e5c450416386a6 0x20b40f588728613)))) (q (q (q (w 0x2994306830909f6 0x1a0415b825b02c6 0x226c448836302ca 0x19fc13f851d036e) (w 0x58e45086cd10c6 0x23941a9835f0419 0x58c12e8621073a 0x22840b286810d9a)) (q (w 0x198c7128cba82c7 0x225c41681d30a3a 0x33044248dc506c6 0xe4413f838d111e) (w 0x218c0b286810cfe 0x58e45086cd02c6 0x1a040b18a911135 0xe1a0b1c8a102ca))) (q (q (w 0x34841a9820d10c6 0x22840b2868102c6 0x154c0c78890836f 0x34841a9820d065e) (w 0x21240db889103b2 0x255c44d86cd1966 0x22840b2868102c6 0x59673b862682c7)) (q (w 0x6de45084d1108d 0x25fa12dc0f51745 0x4be1fb8135025e 0x38942978aad1529) (w 0x4d60ef80750286 0x139c07a83f911a9 0x9fe24d84f3163e 0x154c57e8c61147d))))) (q (q (q (q (w 0x126c03a847f04fe 0x225c0db889909e6 0x17209ac1df026a 0x20b402ec77901d2) (w 0xc260db8899026a 0x390c07184070fb5 0x13ac4938b391b0e 0x20b427d849b0612)) (q (w 0x6dc44c88a1026a 0xc9623f819c8613 0x253c2fe86a918e5 0x183c51c83e913da) (w 0x16a46ff8ad70f6a 0x225c297847f056e 0x379c44881e50612 0x227409a882d09f6))) (q (q (w 0x22640b188a31142 0x2a4444c4135836e 0x4d444d80590046 0x14ec25841359142) (w 0xd1c54f8b5082c7 0x13ac203801e836f 0xe1e3c08dd28613 0x2f821cec1d11469)) (q (w 0x1c9c09a4409826e 0x1ecc49c8b3e8893 0x14d409a8675085a 0x38aa287c13509b7) (w 0x29642cf458d8716 0x309a2c8c65f0a5a 0x12160f48725090a 0x10f22cdc8d91b41)))) (q (q (q (w 0x28e417545ad859a 0x9fc673889685d7 0x2bf438e85530f7a 0x9fe09a8075164a) (w 0x38940ef848d1529 0x14d436a8dc5105a 0x225c09a8b851136 0x8cc37d448d804a)) (q (w 0x18f43258b130206 0x188629d8b428bbb 0x226444b8491026a 0x19dc58c4639891a) (w 0xf9c26983fb09aa 0x2c945628885167e 0x226444e889300d6 0x24b43de871d08fe))) (q (q (w 0x24e43da8a390f62 0x20b40ef8a950f66 0x123409a889b0a6a 0xea431c812109fa) (w 0x11fc49e406b9bca 0x4d432e86750bf6 0x123629a81348243 0x24e424d8a2f167d)) (q (w 0xbfc2ae87591132 0x14644e582cd0eb6 0xf8c1f4821d112e 0x224c2fd85d30baa) (w 0x19743358675113a 0x10ca26ac13516ee 0x1fe459f886f062e 0x2f343b0873d0faa)))))))) (q (q (q (q (q (w 0x224c26a87c91246 0x17ec3358675113a 0x294218bc60f026a 0x1462219c21d0562) (w 0x135633a86af14aa 0x2cfc44b851d1989 0x226449c8227025e 0xbfc2a9855d0eb2)) (q (w 0x2a0c42484d50eb6 0x227444983170c92 0x1974335867510c6 0x11fc21986110c1e) (w 0x24f2097c1350bf6 0x19d409785210aae 0x11fc09a85fb0cba 0x290a097c06b1146))) (q (q (w 0x1a445f787f70482 0x1ac45185350cea 0x4bc09a85fb0cba 0x2d92120c3f908fe) (w 0x195425385530aba 0x11fc11782410bca 0x19d430685fb025e 0x4d432e806b1146)) (q (w 0x9062fd8134825f 0x904246847f12d9 0x228c33a865d025e 0x1422097c13500d6) (w 0x1594424838b026e 0x11fc13f42418aa6 0x4dc416884903a6 0xaca13fc0f50256)))) (q (q (q (w 0x10842858e4307ea 0x126c58f89270b26 0x112444b42b38b2e 0x9fc0cc82b3062f) (w 0x223c03588a30482 0x24941884241825e 0x10861c58cab0567 0x223c13f82411092)) (q (w 0x143c44c412f825e 0x1ac451812f0483 0x9fe33a8b3e825f 0x1fda219c1350a5a) (w 0x11fc254843305d6 0x13cc26d889885d7 0x1ac4518135025e 0x14b4357896c8867))) (q (q (w 0x10cc44b83170cbe 0x224c301867508fe 0x228c1bb813506f6 0x155c090437b80d6) (w 0xb0a090c1350a42 0x13fc44c882d07f6 0x167c296889709e6 0x20144038a330f72)) (q (w 0x183c23b85611b86 0xdea161c66b026a 0x228c09782c30242 0x3044416412180d6) (w 0x4d427984ff1132 0x13ec175882c8587 0xb0c44b8e551132 0x228c0908135025e))))) (q (q (q (w 0x904451412180d6 0x1634424424180d6 0x13cc18b85530aca 0x223c097806b1146) (w 0x226a090c2410242 0x90a097c121170a 0x2dec44b84910cea 0x228c2fd812f1132)) (q (w 0x48444d86df00d6 0xae45f7406b826a 0x101c3bc84ea8243 0x13a2077c7db01de) (w 0x15944eb412f86a6 0x90e4a2892a8483 0x1442161c36f1b05 0x139a175c4fb024a))) (q (q (w 0x153418bc4f30936 0xd4e21d8ca3084e 0xaf40fa808f0055 0x15940e985a68057) (w 0xdee20e89b0857b 0xc3a219c56d10d5 0x312a224c2d90262 0x38c077447781d2)) (q (w 0x228c097809d01d2 0x17624d84f500ba 0x1ac02c868b1515 0x17609a805d0d56) (w 0x197433a82b7036d 0x17441681350bf6 0x2ec06b1122 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2150175606465360032561456377667590),(2,1491011),(3,548888),(4,38387453493361538668937248),(5,968354193227153473),(8,163),(9,119860593524869),(11,32039670540123508146487300),(12,119860593524871),(13,1013431976379171014),(14,119860593524883),(15,9798992004),(17,139100301754455),(18,140202162692289),(19,162730942308357),(20,11437553347727475515439),(21,62871669760841434258464913),(22,103366240837765),(25,66800826099900788803485832),(26,4685909879624235917343),(28,118211795525765),(32,139649050722388),(33,262462935697633858557747453961),(34,9297870650066969813079),(35,86441664369572614550798343),(36,16980287575),(44,123707138973748),(46,968391029953650740),(47,972895731106242695),(48,7969961829224420925593),(50,762660528621452742238228652052),(51,6510256153),(53,12953485364),(55,153933305790481),(56,309520072655024990792576172052),(62,90719910961286),(65,116560514179156),(66,47522051017481406482645614443572109316),(67,14610172612438741082118),(76,959366237170901128),(78,972894631594926228),(82,1540295950055694403),(86,86441664369572614550757395),(88,99515601305732),(90,53881774448660),(91,76170591758970140204089492),(92,636369190239991590269058490516),(93,572022029701013535),(94,1148536666665402575),(95,292173496603584993957834391574),(96,7748447747163028619411),(98,262463238002875734109953630214),(101,16979255381),(109,1144013269855019029),(121,116560514719828),(124,99512312578073),(125,7084261362870956777536),(130,11437512798288398925831),(133,983027758704023976657954267140),(135,869295344940499094),(138,12886237208),(139,51513223638715148703515830934464299026),(140,102763306875732796166021140),(144,38388006981259840262373393),(150,124258102403111),(154,12080611380),(162,3579060206902641426454),(171,9445881489759424233632),(177,563009332753997849),(178,176478999117872),(179,7969714099905612546069),(184,1441220604597878809),(187,84933791137981878625370137),(189,2398355985746903695377),(190,1441187619047473169),(191,14093884498192558989367),(192,118211795779732),(193,176477790969938),(194,14021056788619827257421),(195,119859586490514),(196,348491517433478685253419138438139600846982),(197,1134986279256858705),(198,4686035992508094480415),(199,436900845264011296),(200,233652730994696),(202,391859900516605972),(203,77681749056007523851034782),(205,106389051217820016693207063),(206,202317522141249),(209,11437373174605322534943),(210,3578961101869296041992),(211,14093884494344268242999),(212,436899746087698440),(216,138546250383427),(217,122060220833927),(218,195720318058549),(219,37783433390988081605509145),(220,563010432735510596),(228,436884901540020272),(231,864777999537676313),(260,1148555906575147156),(261,2398355985748044693552),(262,140204712763580),(263,26297162157935633918795784),(264,84631559696593965801480200),(265,1013428126947205273),(266,14020088509751603503195),(267,4612235516961729716306),(268,8389402709),(271,35061985084641086548377605),(274,38388006981259840597917744),(275,229256563794005),(276,9371914350785645805694),(277,162730942431237),(278,1072133452394884563304542535688),(282,93091199117336788697726982),(284,124258706907271),(286,100067236438150),(287,17181614233),(288,314474552489432272435614580767),(289,633902377916765230322947842246),(290,1261021640901402632),(296,534838459649448123411544277028),(297,981901280825409620),(299,3578961104068319281160),(301,5571277035616017260552),(303,4021795574920528740398),(304,77379554490087315038904480),(305,67103352950414752787669142),(306,102266259734690),(309,1603345245595476013),(310,128452353101016640017170444),(313,4686036009554215944240),(314,391859901187940377),(315,7140220334441086233424713413689412),(316,1351821),(318,105565801291950),(319,208915733127260),(320,77380587633849634196521120),(321,7895918115861831000198),(323,93696104699460627078701094),(324,14020088513050674995245),(325,4058720597062371901472),(326,1148557007965921442),(328,9961593115210722435078),(329,1603345245595672612),(330,860289795288826018),(331,62871226944392128122421384),(333,1153027619224346784),(334,544758907138954726934582444164),(335,68727664730197),(338,9445602259984048185489),(340,292766964349345812),(342,169328817659957),(345,7969961818228297982102),(350,12987079838375883300889),(351,869296994543485073),(353,14093884496544365289527),(357,238711673119252502),(365,2576106208444534829790038247866390),(367,130868618288730361081012232),(368,1387141674136010772),(369,986407080079646870),(373,999919528229200025),(374,7859258830838087975044),(381,118209647484953),(382,1396149973036613654),(385,68725986992198),(386,38388006850630158207098888),(387,1153061705292898454),(388,7969961829221199396996),(393,24696938593),(395,122060220833990),(397,126035017979635242799349786),(399,186922681409556),(401,1144052860663316661),(402,202317522280513),(403,15237433991081979469849),(405,1441205211435089968),(406,67627213619285),(411,116011228913830),(417,9445602264933595455653),(420,1135023659967586357),(424,1148524020133961863),(425,76170591776987287626850511),(426,7181353014),(430,990910679572848773),(431,105565801316527),(434,1144052852273455157),(435,436900846605959193),(437,14906410421716555063328),(444,14093884494344268242975),(445,1144037465621373086),(448,623989487689469876103349305497),(449,139103321989303),(450,869299742987010207),(451,180876911181889),(455,7969862721992052097160),(458,100616857968790),(459,1148522920622260386),(460,107606942799089008109977620),(461,5608377720134768689176),(462,11806488200064138469401),(464,520010609877164609504174015098626918088735),(466,5152281742740121736583994464714894),(473,202318528774209),(476,869299743725363377),(480,517249969382001804713170455902165383143470),(488,14020088509751603462229),(489,7896021699202881994838),(490,7121267470701176307860),(491,76774648682762601346883737),(492,77380661434330680401559725),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,7896030706402270937174),(498,3579060201954503729177),(501,140754468741339),(504,1261043631469543444),(506,13691822212),(507,8191327264454925795460),(511,1468220762757849094),(513,959370086871089305),(516,8302034750498370150559),(520,139103321989273),(525,15053020595190753755202),(527,7895895594564756512854),(528,7969961819877565259926),(529,12987079838376689066064),(530,15385107021764349141045),(532,12618104422856248451091),(533,981897982155833478),(534,1585336894333091927),(535,1013428124531286169),(537,4686035995259021221919),(538,12987985061900783452168),(539,186922681409561),(542,262463237744594294381683556356),(545,1013428127752511638),(547,77075773323998688860176407),(548,118209782268051),(551,2150145887743171664255145149112326),(553,1013428677844287695),(556,227057674674255),(557,58337681405932862709162129),(562,1878069771338743868),(569,8302007727800624390277),(571,7969952822022145908869),(572,14093884494345342033979),(576,3579082717203525795857),(578,436900842579345425),(582,98962556821556),(587,1445724207111176252),(588,4612172457769041362976),(594,990910129817165977),(597,959382182505652377),(598,3579091739247865643088),(600,563009333223759897),(601,972894631594598548),(604,287231408959917638049996210196),(609,314474551308705532734266056724),(614,7969952822024495079572),(620,1540282755446259734),(623,29319661214925547374821384),(624,77380661308242536426627217),(632,140204712845465),(636,1441220604597764113),(646,76170591749961291077812372),(649,628941247772833425907936116886),(650,11437553318590417379350),(651,436900846270726169),(652,2576128490155799620174094440783916),(653,123709353566332),(684,53330676457522),(685,1013430327178879126),(692,292768064666509362),(695,2150173131189928875084353894891550),(705,1441187618913247249),(712,37783433305411993446514748),(714,1396180210076278806),(716,8265145769249180598430),(717,20771337599840442171142085379954458628),(718,1139528917520588948),(720,103064505204876433418346513),(726,262463237633895815540916764676),(733,54500497985455042025896464396077563908),(742,4280131067741811032132),(747,195720855175173),(748,9445746396616225054880),(750,373829007789203463),(755,38386863143492040308203568),(756,287227781186231020394604019744),(758,572010483352510495),(759,202318529019952),(760,1261090910469521416),(761,38388006882169101775986713),(762,572025878663118928),(763,202317387898928),(768,1441187619047464977),(770,980559736975376149370165018682),(773,15906472108),(777,1648386740299874350),(781,139654017433774),(783,1878051627853185060),(784,8389304402),(785,563009333223759904),(789,8458398706495536186244986965622804),(791,1724914395572043808),(793,309517654471344368206515503124),(794,1771049578256566239240),(806,6490633536406537384367935549652996),(811,1022593786930862530853161590806),(828,990910679572979859),(833,169328347856916),(836,35061247124809994245414937),(838,563003285909970976),(843,1711436585126035516),(845,1720444883154100286),(846,7969961829224420679827),(850,15348708936173010460720),(854,2509049960989184098336),(856,10330613578273650843665),(859,1720444884026638398),(860,38387453479834795660148768),(861,140202229071968),(866,1585320401457250335),(871,7969808689241884115092),(872,15237447501881062907935),(875,77681453790995008613195909),(878,1139534415212847257),(881,1769950938648330244),(882,1787965337157812228),(883,9335034403677772824780),(884,1144038014705451132),(885,1823994134176776196),(886,3318039),(887,1842008532686258180),(888,130856045297830),(889,3468379744108645072903),(890,138553499295951),(891,68725651447844),(892,175926223028284),(894,68010268698602297154076817),(896,1540353673946251286),(897,3318031),(898,3481873),(899,3547409),(900,14499618272979467206722),(902,7220825050611112224958839314137134),(904,3350807),(907,3449113),(909,3514649),(910,3547417),(911,8781650096964708647078),(912,118755578085440),(913,3383583),(915,68725987065941),(916,3547423),(917,139102516682905),(918,89464421622464652970622982),(919,116004986986561),(920,29319919527918515213860884),(923,2892073),(924,572025876515356727),(926,3547433),(927,14942340130748496445506),(928,1783483730447679532),(929,116010624778388),(930,1819512527466643500),(931,1842030525603495980),(932,14021128846213328175164),(934,2531609),(935,633901771793472780796741034008),(938,3547445),(939,2548009),(943,887244864277053472),(944,3547447),(945,130568490055422470280331314),(946,864796144030818462),(947,17114603735),(953,3547457),(954,3252551),(961,3481929),(962,3514697),(965,14610298737421724516418),(966,864771401797632064),(967,1134987379439861884),(968,1143994578694602878),(969,49183829430838356197426626065659478020),(970,940899719710127775767996104741),(971,17114833112),(973,68725651464277),(975,1148557005482795170),(977,100617462079638),(979,12655038427455247786006),(981,963850593599782998),(983,819735405523927094),(988,3514721),(989,572025878327500882),(992,67103020836979225140650134),(993,3449189),(994,104465887019183),(998,1008886589873487968),(1004,3481969),(1009,436878304268722198),(1010,972895731105652807),(1011,38387896309796549140422687),(1012,9371959417570392973447),(1013,58035191665068833410031680),(1014,15385733114479583600708),(1015,229252738285621),(1018,99517748904073),(1023,77379554463065167384281233),(1024,68723839246368),(1031,118761551470739),(1032,981897982155882520),(1035,37782916774043986845630481),(1036,8389099573),(1040,186925366075477),(1042,7969961829223414022291),(1044,1153061705292898479),(1050,123314344747336099095494722),(1055,162732083355656),(1058,10201726985),(1063,35737684877320),(1064,711649014467035166),(1069,195719647109125),(1072,7932964725840985636894),(1075,306280512346259488),(1076,562985691710218257),(1077,4686035996358868394015),(1078,1387137825643855877),(1079,208915598884924),(1083,414379000178802696),(1085,563003285909766176),(1086,1148541614937497807),(1087,262463238002875734109483745284),(1088,104465887019047),(1089,4686036004055450034244),(1090,180325276221465),(1091,1010274529158647972564272996414),(1093,1261055728110739476),(1098,8523849813),(1108,292766964684890132),(1117,1148541615004549255),(1122,7969952809929397182612),(1126,76472712533407705502777368),(1130,2951794321361308139528),(1131,233653469315120),(1134,9408663734191759048854),(1136,202318528651281),(1137,8191286701821508395143),(1142,14905541226988472623148),(1151,53332153114689),(1155,9224371954733737984178),(1157,16980074677),(1159,175934544551998),(1160,1878104410853965909),(1161,2892057),(1162,29319919527889374464360468),(1163,104465887043734),(1164,14093884498194169839678),(1165,14093884498192558907423),(1166,12618104422856248696854),(1168,1720444882952806462),(1169,3416421),(1171,972895731106570390),(1172,314474552304843223513463783446),(1174,3383639),(1176,3383607),(1177,18740379517029239962648584),(1179,14093884498192760234015),(1180,3416445),(1181,309520072655047512638869700640),(1182,309521886338974382107604516944),(1183,309521886338974382107604516896),(1184,4612235510914549915680),(1187,1013428677844312271),(1188,77379554481080115515662496),(1189,292182262238213470250569220113),(1190,13023973324872827199510),(1191,22012502021),(1192,195726291075125),(1197,76166975773704256911294488),(1198,1148536116774953113),(1199,3383679),(1202,689133764974657566),(1203,959366238378950809),(1204,572004987136565279),(1205,7969808679346682142867),(1207,11363716799950764785689),(1208,972885831676248197),(1209,7674732831760427630725),(1210,141304223498304),(1211,141295566454848),(1212,8302007698110253547656),(1213,1153060607593291957),(1214,999917878962077875),(1217,141304357945408),(1218,141295700901952),(1220,7895918079571503816727),(1221,1148557007965921461),(1222,232759023920584092863374237704),(1223,314473646569853338256736239648),(1224,7969961814377993674887),(1225,495449289687285792),(1226,2548021),(1227,186931808477266),(1229,1148518522240098454),(1230,3416405),(1231,1535797298432016471),(1232,292183169190877664491052728342),(1234,436886550471802888),(1235,1445708813008764960),(1236,240188780329896536974230421536),(1237,4686035980413802307632),(1238,11437661439067005837365),(1239,3449173),(1241,9371914347487110922366),(1243,229255422582804),(1244,14093884496543291547703),(1245,2810177),(1246,32644576221327636365049876),(1247,9445881505704557863102),(1248,1139528367697477686),(1249,7464798320405253933118329161383968),(1250,6715303975492518330420),(1252,9371635122109512581172),(1253,262470492037476332793191841836),(1254,117110606307475),(1255,233654610165825),(1256,14027366532),(1260,1589806406750830624),(1261,1441205211435089937),(1263,3416373),(1267,3456788388822905519775755858010465689382780950),(1268,1139534410984095768),(1270,53332018872385),(1271,519972560624373215246038185125622944579628),(1272,529896674200279170007562338438),(1273,32039854985043497655418929),(1274,15643401971192929099812),(1275,3514709),(1276,25692699239112873404039188),(1278,77380587570810235804811452),(1279,815249400700018821),(1285,77379554463061318557016224),(1289,15385147574503101579341),(1290,4612235510911798231076),(1291,7969808679346279424133),(1292,8781650078267037679670),(1293,7969961813278951940243),(1294,959366238378860676),(1295,314474553190480614179082043472),(1296,1157541660923166784),(1297,3121473),(1300,6490633543660572011995914073202720),(1301,1144014365272825887),(1302,1144031963700273247),(1305,3449175),(1307,11806488217657465503775),(1308,3449161),(1309,3579091732649654616072),(1310,14094852773211485429791),(1311,3579091732649788833800),(1312,9371617095063800545304),(1314,114861087508183985141809188),(1315,32946549349748970031824902),(1317,1139514621721690274),(1318,3449129),(1319,486432743778287624),(1323,1148548761762906291),(1326,86871083065377),(1327,100617461989524),(1329,77077359820568918949675170),(1331,11437553318590417354790),(1332,11806488200064608370720),(1333,7221384605554088682794637695565828),(1335,1720444882952806479),(1336,122113314269300151913250848),(1338,38388006895682650443800607),(1340,162731278073894),(1341,38386863152510234679238678),(1342,38385793119740276307787798),(1343,1531277205324841013),(1344,14020097521899197399100),(1346,193520556818464),(1347,1531292598487629849),(1349,9372081019710147657881),(1350,37783433354950489835978772),(1351,7969808679346279325747),(1352,16980386007),(1354,193520556802080),(1355,4612235510914549719071),(1358,1148555905367113890),(1362,3121433),(1364,15237582609869884022815),(1365,999917878961578119),(1369,186923151433810),(1370,3121493),(1371,11437373172956055117849),(1372,2576128491667288936085707345477676),(1373,180324605132825),(1375,99517748191253),(1376,103366375415972),(1378,180326417088537),(1380,3579082725450399875080),(1381,1715907196317302832),(1384,869298644079460514),(1387,3984933619668022067232),(1388,436899747094642720),(1389,180325611864134),(1390,35062427820024499074760724),(1391,1391629878721413128),(1392,262470492037476332793191841829),(1393,162732083421222),(1394,64381978300462753186365464),(1395,3984857043629741932592),(1396,103366375415941),(1397,99517749108884),(1398,1261055726500126728),(1401,194065949990934),(1402,1265547233580154912),(1403,554659404806624820135881441416),(1406,3579091732647238639638),(1408,12544308441011288948756),(1409,3481897),(1411,262466865186185465618499887131),(1412,32039670540121858879045636),(1413,1819512527936503857),(1414,391858251249369095),(1415,15975263202941212065817),(1416,170978420629512),(1417,1261038134381191175),(1418,70617630862870124648000514912680034308),(1419,9334863232798682423321),(1420,465525886210949823445525536671426419040260),(1422,119311306506264),(1423,122060220833942),(1424,1445673074249875464),(1425,19647258394216945212899336),(1426,153933775577110),(1427,162731277991944),(1429,15790975927630359339028),(1430,29319919505397767626555414),(1431,7674764377299790995598),(1435,29319845686888028522807328),(1438,2576106208444092040377174826680351),(1441,68725651447890),(1442,9298023809293577765012),(1443,972869339471618183),(1445,4686022498755199877167),(1447,972895731307806868),(1448,1441220604597764121),(1449,287227781813447324553695117320),(1451,855784546461016217),(1452,77380661294719090073796767),(1454,484581366492117963356714798398534962233388),(1456,119302783664152),(1457,162730942447641),(1459,195721458909220),(1460,77378373754332164943773841),(1461,954846694020915332),(1462,77380661164111952100982929),(1463,17181712599),(1465,1153060604975915181),(1466,5213094309532466471032427897823368),(1467,195721459155021),(1468,202317522280496),(1469,17181712597),(1470,15101239489),(1471,1144019871287582878),(1472,963857191877664901),(1474,15101255873),(1475,572025877857533988),(1476,1135012672032972972),(1480,1603468390025166868),(1481,869298644079460476),(1484,186922681647124),(1488,99515734925349),(1489,2951785314162053398536),(1490,7248314385),(1491,69824827482160),(1493,7969808689242353901701),(1496,25692182586151525154996232),(1499,1477234009930588228),(1501,186922815889428),(1502,77379554463065167451390111),(1505,9372081014208897974367),(1507,7969961829223414251670),(1508,15101264065),(1509,17181712537),(1510,3481957),(1511,972865490711134341),(1513,9445602263832338882705),(1514,37782326356634788933533728),(1515,869299743725289634),(1518,77378373745326065200660625),(1519,1148524020133937318),(1522,9335065930523156586658),(1523,7969952822025031950489),(1524,9445881514499442720934),(1525,22012264465),(1526,968391031027835033),(1527,38388006981259840262373424),(1528,180326417072145),(1529,100617260548231),(1530,15101075609),(1531,139647641436209),(1533,9371810781190369296534),(1534,1135012671898640556),(1535,69824827482120),(1536,963870386419851397),(1539,1387155418836803634),(1543,68725986992181),(1550,105564995960997),(1551,9371810781190369230996),(1552,83572547788824),(1553,1148524020133961878),(1556,138548129792049),(1557,116557896908849),(1558,8781668101465398689926),(1559,2924825),(1560,116558434312327),(1561,140200014921903),(1562,104465887043719),(1563,100617260753055),(1564,100617461858341),(1566,83572548050968),(1567,999917878961823894),(1569,1585320401322909721),(1570,1139516821281816738),(1571,9445872513896586551469),(1575,38388006850631808615448607),(1576,105562780467249),(1577,1135007166018068534),(1578,9445881514501053399206),(1579,162731278073864),(1580,1148518522240098457),(1581,1148518522441425049),(1582,14093884498192089202719),(1583,7969952809929397239961),(1586,7047444454062500708488),(1587,103366241173637),(1588,633901771793508825542048366751),(1590,1878069771338743844),(1591,38388006981259840597975120),(1592,186923151433753),(1593,180326417072136),(1594,180326417072153),(1596,76169005032684438986080286),(1597,27808430103891370167140360),(1600,15385431333715688726596),(1603,15906611365),(1604,968382781602914387),(1605,959367338091815044),(1606,17181630677),(1608,1153060607593250997),(1610,14093884494344469831742),(1611,1130522268155822230),(1614,130568674428267821642678304),(1615,175926223011872),(1616,1148557008100139191),(1619,1396163717401862163),(1620,11437512784544503373843),(1621,869295345343127702),(1622,968380035039117471),(1623,968380035039142047),(1627,2576153251072795879983591515750420),(1628,68725986992164),(1630,6161505288682851270664),(1635,8191327264456335212694),(1637,8117540287063797440645),(1638,981897982156210240),(1640,1603345246266236933),(1641,180325611864072),(1642,180325611864089),(1644,1144034165945630846),(1646,7121289989798958989471),(1648,100617461145637),(1650,3578961118363514093593),(1653,208915733127228),(1655,7969961827575153287318),(1656,14020088509750529499195),(1657,20771337592410081520240230993746149422),(1659,1148557009039663292),(1661,103366375415956),(1662,11806353092076257017881),(1663,14020088509751603454037),(1664,162730942431257),(1665,195720855248932),(1666,9298127387684947132540),(1667,14020088509751603200059),(1668,114861087508183985142071364),(1671,7674638256168252850309),(1672,1024053),(1676,99143944872889204607090694),(1680,140204712902846),(1681,180333262413849),(1682,68725986828320),(1683,1477234009393643528),(1684,108312969494662),(1685,162730942341125),(1686,76170185763930494244798588),(1687,1771049578256566222856),(1688,7084410011351044702356),(1691,202317387915335),(1698,1387144422915153940),(1699,981902380337037398),(1700,176474837794824),(1701,2398355979149968146440),(1702,119688342092277903713206338),(1703,10921296748234464854024),(1704,67706598221985866740383840),(1706,32038674285319895036256262),(1707,1148524020133937302),(1708,116011094679700),(1709,9445881522747390787746),(1710,972895731106103431),(1712,972895731106177159),(1713,1153027619290603581),(1714,972894631594459268),(1715,9371770247692936200340),(1716,4686035991409254129689),(1717,9372080983420290474079),(1718,103366375415980),(1719,1402114696782375190536),(1720,119860593524933),(1721,8043753310768959438996),(1722,309521886338974364513270726688),(1723,122408425186410819356295234),(1726,1837515932202229766),(1728,187471430713369),(1731,120960709206164),(1734,140204713017532),(1735,217710416314417),(1736,1771058585455820980232),(1739,77379074744117759553290256),(1741,959367338091905157),(1744,119688268305299409180672066),(1747,3579091735399238991880),(1750,1531292599292960835),(1753,15237582613718174720022),(1755,180325745983495),(1756,76167972019532010070442038),(1758,287231409033736142291944603668),(1759,13578452024990328553550),(1761,14093884498194169970782),(1762,17181630617),(1763,16980386008),(1764,17114603736),(1765,855784545655709831),(1766,100617462005910),(1768,16980385945),(1769,202317387923521),(1770,115154464449357872502439956),(1774,14905446628856175190060),(1775,17114603673),(1776,187473980727316),(1778,17114529985),(1779,16980312257),(1780,1153044660110418005),(1782,554658800159247563837660037256),(1783,116010758881415),(1785,9335065932723052347456),(1787,7969961822626344386713),(1788,1657384043010195473),(1790,972864940955279495),(1791,4058720595962860273696),(1793,972865490711117959),(1794,1135026966690889852),(1795,9408708777335999340706),(1796,99517748904068),(1797,1139516821349040288),(1798,14093884494345812033598),(1799,4686036008453496504368),(1801,12986944724889504325663),(1802,14905446628856040955950),(1807,1139528917520457876),(1808,139102651064513),(1809,12148039828),(1810,98966247743509),(1811,72240955538811803695046806),(1814,180324470562833),(1815,1157512525677469831),(1817,107606942254149055151636500),(1818,186923151433748),(1819,37783285731457754636484630),(1820,77380587633858429484122274),(1823,8389140533),(1824,15089819494548301324294),(1825,990910679573217413),(1826,887312492832915590),(1828,14093884496544902135855),(1832,864770297587572761),(1834,572025878663061589),(1837,1143997876692230165),(1838,8301859076023881072764),(1839,35666890761360860283920406),(1841,9445881514501254799550),(1842,1008889885857849365),(1844,119859452272786),(1845,16980386005),(1847,233653469315137),(1848,633901469562008875439562670096),(1849,1153061709319364767),(1851,3023169),(1852,77379554490087314904318097),(1853,572010485164728405),(1854,2150158272886700134584116373004294),(1857,1148555358832697503),(1863,65289890352962715876794501),(1868,1873511190358032392),(1870,2535563671855448907461402672087084),(1874,7084265880767993774144),(1875,4685968450060703891535),(1877,46734747541524),(1878,391859900382593044),(1879,47834460512309),(1882,531460493849042991),(1886,3579091732649453232148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1561419 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6cc58f80b307b9 0xdec1fa40ef862e 0x15e429a889a825f 0x17609a805d1146) (w 0x13cc72180ef1b0d 0x147402e84a78936 0x1ac448405d90c6 0x248c49c874880d7)) (q (w 0xa8e151861a89ab 0x26741f485fb1c65 0x11d44e544db9246 0x2d8c4428627051e) (w 0x4941c744f5856e 0xc741388294871f 0x674096824c852b 0x34441c412d856e))) (q (q (w 0x197410a45099132 0x45c05582e6842b 0xb1c3ae87510a2a 0x1b92287c66b06de) (w 0x22f207bc0f701fa 0x2c8464f40fd868e 0x210429d86908a23 0x5de0bb81528a9b)) (q (w 0x2fca2abc68714c5 0x237460f4561824e 0x353a2c6c2d115d6 0x2c82301c2d10436) (w 0x5da1cec39d03a2 0x32c41c417780ea 0xadc628461b906e 0x28a126c845049a)))) (q (q (q (w 0x2402048c091090e 0x28c1034325864a 0x18e60728ae48c4f 0x1ffa1ebcc5b07ad) (w 0x344122464b8402 0x390424984b4848b 0x196e3bb877b0e12 0x2a02340c1cb189d)) (q (w 0xdbc1a383af1446 0x1aa636d8dc48d0f 0x10221f0c12b07c1 0x161417544098af6) (w 0x1616075863885d7 0x69a214c66d0851 0x128c34e41a78cd6 0x1a762be887c8c73))) (q (q (w 0x412357c65f19fd 0x19a405d41058cda 0xa4e33182928177 0xd4a121c5870485) (w 0x193c2ab435388be 0x161e7118d668aaf 0x512176c0eb05d9 0xfa430f414587f6)) (q (w 0x1636711858c8c3f 0x205a085c0a50215 0x37c10f46c1868e 0x7b60f68480843f) (w 0x195a1e8c66307a1 0x197c03844818cd2 0x2960528a6a80e3 0x1d121d0cd030741))))) (q (q (q (q (w 0x9545fe46579c92 0xf7c03087ae8df7 0x2f5c185406187ba 0xa1e143824687bb) (w 0x1c3e330834d12dd 0x1c9608f81290f99 0xb0a3adc0eb0171 0x18be0ee836f0c5e)) (q (w 0xbba0bec1e102f9 0x194c2ab8ad10686 0x1b2436385df0c2e 0x15ec1308bbc8687) (w 0x7ac5798c4284c3 0x96412e82c08aaf 0xb062bd84a684bb 0x2172272c4e5178d))) (q (q (w 0xcfc2f446179956 0xb1c0e281ff118e 0x110e221885c83ff 0x17a60f382bb14d1) (w 0x1de61b680751319 0x21023c0c51b11dd 0x21743bc87899796 0x1de62a986d30b02)) (q (w 0x23ba3d2c33f14f9 0x243442e851b12d2 0x2fac41147ad8ef2 0x1e3c3cc80770f06) (w 0x5a406180e1096a 0x29ec07a8979179e 0x154c09a83e90cc6 0x14043bc890d06de)))) (q (q (q (w 0x1ebe24887ad03e6 0x135a3a5c74b180d 0x1d2c496895f110e 0x1de4486836f0cda) (w 0x15d42bf8e050862 0x1bcc08686ef0f5a 0x199c10f88df0aa6 0x43624887af058e)) (q (w 0x1ebc08687a71239 0x1de448685530cda 0xb1c1b78568821b 0x436086878089af) (w 0x1c4c2b4c1dd02a1 0x21040838075064e 0x1de4486836f021a 0x34c0ca410d8aa6))) (q (q (w 0x175c37746f391de 0x159c2b586490836 0xc9c65383010b2a 0x1c4c11989231262) (w 0x24140a889330e2a 0x1d4083866d11be 0x1db451c8cd2864f 0x1cc1b78471076a)) (q (w 0x25a442e474b856a 0xed23bcc5bf03e6 0xad4248836f0306 0x146c47787790a3a) (w 0x23bc3a5810d0a02 0x25ac058410d8a36 0x285c4b4885d1bfa 0x14046e4890d03fa)))))) (q (q (q (q (q (w 0x4320c1c51b11de 0x24340c1882303c2 0x3352086c5011b92 0x11ec2fe8183870e) (w 0x31c1fe86ef0836 0x6542b3820f01aa 0x24142488a7b07d2 0xdbc03a810711be)) (q (w 0x2e8a0f0c2b7174e 0xc9a1c3c07503ba 0xdbc23d832783ba 0xe1c1f383268e97) (w 0x2104083836f0e96 0x2c543f74327821a 0x237c48287590eba 0x385426b438787d2))) (q (q (w 0x33437583870052 0x87c11083e913f2 0x22841638667161a 0x12440f08841021a) (w 0xa633688df120a 0x228403a8b11156d 0x23bc28d83271082 0x1e22014c36f0052)) (q (w 0xa448686d304ea 0x2d432489f8821b 0x87e4dd891c83c3 0x36e4193c02911f1) (w 0x25dc00a800d0252 0x2f2c369890d0b2e 0x75419780be802b 0x5bc1628823005a)))) (q (q (q (w 0x21740738bab142e 0x23e450d81250f1e 0x25dc280866b0052 0x2f2c369890d0b2e) (w 0x2eaa00ac01501ea 0x4d42808e5d05a2 0x22d41b78014817f 0x24342cb8977017e)) (q (w 0x5609a8bcb0da6 0xbcc197821b02f5 0x19ac18082c505e2 0xdd430087691262) (w 0x2f2c4bb86d3121a 0x1fc13640bf8b2e 0x86c042832f0bfe 0x297c5e1802118ce))) (q (q (w 0x22d40958e5d05a2 0x1da43b78723017e 0x217441183750c02 0x7140f981fd02aa) (w 0x237c4828135002a 0x25dc15b86d3121a 0x5607a85971796 0x21745e183750bcd)) (q (w 0x1b4c48681230256 0x165c5e58977056e 0x1e9445a407f802a 0x243407a801500fe) (w 0x2f2c4bb82b70da6 0x154c2f340158b2e 0xadc3c784a309d2 0x1b4c486897706de))))) (q (q (q (q (w 0x140400a85971796 0x29343ec812c80ff 0x120c32a876d0ede 0x15441184eb0c02) (w 0x216031836f00ee 0x21403fcbcf00fd 0x24344bb836f03fe 0x199c2cb8bcb0da6)) (q (w 0x2fe42e8501002a 0x7fc00a850102d9 0x1b4c486897706de 0x4b633385971796) (w 0x2fc109805500fd 0x7fc00a8501025a 0x1b4c486897706de 0xc9c33385971796))) (q (q (w 0x2f2c4bb86d3121a 0x2d1c3c7407f8b2e 0x217416c81f3179e 0xd8c1ba830d0622) (w 0x23e41628eac817f 0x5b40298991061e 0xeba096c1690186 0xc3c19f822f1a92)) (q (w 0x18c096878f05b2 0x4b615b816d179e 0x208c66380731979 0x7cc0fe85e71786) (w 0x2fc09681c50b5e 0x2434280807f116a 0x2f2c4bb82b70da6 0x1e3a03fc0150b2e)))) (q (q (q (w 0xc3c07080e70476 0x2f2c36f82d10b1a 0x2fe03f8135002a 0x1cc096c4830825) (w 0x23e427683f907d2 0x1da43b68aa91472 0x7f41da885d1046 0x14040e285af03e6)) (q (w 0x22d41b78015056e 0x24342cb8977017e 0x21720aacbcb0da6 0xa447c8213010a) (w 0x2f3c070878f00aa 0x22d40aa816d02d2 0x5403f8135017e 0x24342cb89770a02))) (q (q (w 0x563c08bcb0da6 0xadc695883f0879 0x3d407f844280ab 0xed203fc0151082) (w 0x54420876903ba 0x241c29f8322810b 0x154c09a82c5094e 0x24c46d985150602)) (q (w 0x126c03f82b7010a 0x19ac1b7802911f2 0x13f44448dc9121a 0x16bc2dc84a68053) (w 0xc04166805480ff 0x123c4cb40859952 0x21742bd801b0b7e 0x1d40a8839d038a))))))) (q (q (q (q (q (q (w 0x243427b80151082 0x196c1ff401b8ece 0x11d41fc801b0206 0x335455d847108f6) (w 0x237c48283e90cc6 0x210415b89f70e36 0x43447c8785002a 0xbf200dc02911de)) (q (w 0x29a205fcb630eae 0x6c3b882b703ba 0x43447c8767121a 0x54420802911de) (w 0x23e200dc5970e42 0x6c27b84fd0de6 0x210200dc0151082 0xadc5b1402981a6))) (q (q (w 0x4041878c79045e 0x1c7439e814f01ea 0x1d40148bbb0f3a 0x13dc47c80151082) (w 0x4d416884fd11de 0x3aaa081c01b116a 0x23bc248810301ae 0x210427b84fd11f2)) (q (w 0x19245874103802a 0x88421b80b50f3a 0x248c5c8410d81ae 0x5566808735133a) (w 0x2b040bdc32f0551 0x43409a81550436 0x6c45a80151082 0xe7442e4155856e)))) (q (q (q (w 0x25dc014815483ab 0x40c00a85970ce2 0x3d40ee86348053 0x372452f8c1f0436) (w 0x210403a801b116a 0x5561d48103002a 0xadc0aa80d11141 0x1c8406180151082)) (q (w 0x19c20fec5970206 0x27bc47c41ff8206 0x18fc32283190756 0x351417085fd0812) (w 0x26dc4af885d0d06 0x1cd439981d113be 0x24141108c571a5e 0x1d400d88b511be))) (q (q (w 0x74615b80151082 0x2fcc07a813303a9 0x203c0aa80ed0f1e 0x24340e8813505a2) (w 0x1d415b81ff0da6 0x23bc39080151082 0x6c45a81030052 0x315a00ac1fd0b2e)) (q (w 0x40430b40298e7a 0x1394275410381ea 0x74616c8b5682ab 0x75607380e10f1d) (w 0xc7a0feceb51c29 0x2282001cab30006 0x23fc48041ff9d5e 0xe445c9426d802a))))) (q (q (q (q (w 0x7ec4868b6916da 0x1cc3d98823085a 0x14bc5598877133a 0x231c338850308fe) (w 0x12a4268888904da 0x7fc00a89010922 0x9b623f84ac83ff 0x24040ff8e7b1309)) (q (w 0x54480852f002a 0x54297890083ff 0x12444f681fe85b3 0x2c020ffc0151202) (w 0x56c0ab42e18186 0xc8e3388c230633 0x208c29785a114fd 0x7140f881fb10ba))) (q (q (w 0x55c00a89010922 0x22d444483231142 0x546f4432383fe 0xc8e46389830646) (w 0x247449687b11509 0x40c0ef80151202 0x1574334813505a2 0x2402193c0151202)) (q (w 0x36f21c3c01503be 0x35c1c383918a5e 0x231c24883270cce 0x24342ae81ff116a) (w 0x35e00a89010646 0x1244297899f14fd 0xc9e48680151202 0xb821c3c38b16ad)))) (q (q (q (w 0x26744af83631c1a 0x1ecc3d889170b0e 0x73472f85a301ea 0xb44297838710ba) (w 0x15743348491026a 0xc9c00a8901121a 0x22d419180d71082 0x1e1a06bc8c703fe)) (q (w 0xa66db80690052 0x2f3435285c90525 0xfa41108799133a 0x3854147832485c3) (w 0x1cf43f787dd14f2 0x2edc3c3877f0f0a 0xa437582e10006 0xfa40f080df019a))) (q (q (w 0x240424888df120a 0x88406b82b7002a 0x163406183908007 0x4d41d4849101ea) (w 0x7642af81ff116a 0xa600a890101ae 0x1f3c05683710c25 0x267439f86ef1732)) (q (w 0x20d4034806d0e52 0x1ef43d9851f0a56 0x9b451d828b028a 0x157c0ec80291c26) (w 0xadc24888df120a 0x240423f866301ae 0x1d412d4029802a 0x21744ad899b03d6)))))) (q (q (q (q (q (w 0xb441f4847f0052 0x24044868003026a 0x35c0ff88b5002a 0x124416c826c8007) (w 0x5400189010aba 0xa608e8db88007 0x2b629987731451 0x2bac19086fb04c9)) (q (w 0x127c16a80c1139a 0x3361e288c48183 0x23bc27f823f02d2 0x33411f40df8006) (w 0x37c00188ef02b6 0x11dc32c8baa819b 0xa601488b484b7 0x203c32c84770f1d))) (q (q (w 0x13fc0b78e030fea 0x33600188ef019a 0xa2e03c80770f1d 0xb66094811f0f1d) (w 0xbb617686591439 0xbb2190c0151201 0x96e075816f04b6 0xea4060828b040d)) (q (w 0x96c19085971112 0x2aaa060c0eb02d6 0xc405b807b0a16 0x23e42528bed0936) (w 0xc842cb81fb01be 0x1ee075816b04b6 0x1ee03d80c1118d 0x25c21d825d0145)))) (q (q (q (w 0x81c37d83610a1a 0x9e41ae86f5019a 0x23e44b38aeb1a52 0xb4408e812718ce) (w 0x3ac45a80290256 0x1ec0ac83210b2e 0x37b44be402984b6 0xd8404b850b04e2)) (q (w 0x81c37d86f5016e 0xdc72282f305a6 0x4a416c8441007a 0x3ac2528bed0936) (w 0x1ec0ac83210b2e 0x3004176403d84b6 0xa417c807b007a 0xb6436b823e8053))) (q (q (w 0xa406688f917da 0xa42014c07b01d6 0x276c1b5809b0e06 0xff43de87730e0e) (w 0x51415a8b2d0b4e 0x2b43ef403d80e6 0x1b2c306819d1bfe 0x15742aa890d0412)) (q (w 0x24140c58145007a 0x208c46382b511be 0x7bc0cc81c50642 0x22d40d581ad01ea) (w 0x3ac09288f90246 0xa612d802903e2 0x3ac23b802f0e85 0xa40b582ed007b))))) (q (q (q (q (w 0x3462014c4ff01d6 0x1e3a03dc78b0eea 0x874149402f805e 0x154c1f487308147) (w 0x1dc555818b0a5e 0x5a40b680c303aa 0x23e427d80151202 0x2b601488ef0006)) (q (w 0x24044c285651b4d 0x158c03d40c1802a 0x147c29582331472 0x7b46a5876d1352) (w 0x30415a858306da 0x18c01681d7065e 0x285c0b788230316 0xb6442e88b503aa))) (q (q (w 0x2b4092812b0252 0x546e284fb1202 0xc47c88df120a 0x1d0a016c02911de) (w 0x13a455584a3005e 0x7140c58da6805f 0x154c03180151202 0xb40ac815f005e)) (q (w 0x23bc00188f909f6 0xb54704402f8052 0x57c017828b00f2 0x11fc25c402f805a) (w 0x5448083e90cc6 0x54480852f038a 0x13ec016816b0186 0xa4477800311f2)))) (q (q (q (w 0x28e41f48bf080f7 0xad41b683b50eda 0x208c0c580730182 0x1932056c0151202) (w 0x2b243de80690ee6 0x11fc59b40c18b52 0x231c1b6852f056e 0x217445a80ad03f6)) (q (w 0xbc03d81250256 0x54480802d038a 0x23bc00188f91b8a 0xc646f240298052) (w 0xf62016cd570daa 0x1cfc538402f86b6 0x335455d832f089a 0x149c3c187711922))) (q (q (w 0x1c6438d851d0a72 0x22fc0ee815318f6 0x233c47c8be50db2 0x1d41f488f510f2) (w 0x50c281810d1132 0x1fec13f407b8952 0x1ec29d8c7113ee 0x1c243fd86ae80f7)) (q (w 0xffc5cc877713ee 0x11ec23a804b1612 0x2d8c0a78d2b1576 0x1cd43bf87d50c5a) (w 0x136c2fd82b70e2a 0x233c03a83e90cc6 0x248c1cc404b91ea 0x1c5428e86a1133a)))))))) (q (q (q (q (q (q (q (w 0x23ec0a98c7b0cfe 0x2f9445f807b03ba 0x1d41f4866310f2 0x140c36c810d1132) (w 0x2c2203dc4a90286 0x177422680ad90b6 0x2e6466a8abb0c8e 0x14e44ce89230f06)) (q (w 0x54c63d87150e32 0x33603a83e903ba 0x12c03dc07b11f1 0x2074152885481bf) (w 0x14ec63d81db038e 0x1ec06f88bf0dbe 0x226403a83e910f2 0x12a40a18503021a))) (q (q (w 0x61468384f480f7 0x1e141f486630bf6 0x2f343fc89230faa 0x37e3e389f71042) (w 0x226407c8dc711e5 0x23e4069807b021a 0x2ddc056404b8096 0x2f2445f40ad8c8e)) (q (w 0x3e4479807b0096 0x35f2025c10d1132 0x34c025407b9c82 0x248c4af83a08097) (w 0xeda093c7b30f62 0xabc1a28609092e 0x57e15d84f882b3 0x257c1448ab91b85)))) (q (q (q (w 0xdcc1b489391426 0x17bc13987d50fa6 0x124433486750cba 0xda45658d06830b) (w 0x103441f418b866a 0x1f0c3ec8b670c5a 0x1ff43fb87f90e7a 0x17ec32e8289043a)) (q (w 0x2e9c4e541ab8cea 0x1484298855d1696 0x19d4449889d1136 0x17444c88a30cd2) (w 0x1640db882c83ab 0x6ac33a889703aa 0x17ec15b88a30316 0x2d420d5c1350cba))) (q (q (w 0x6de02c882d0ee6 0x21241a381010a21 0x204c2e384e1038a 0x1f7c6e988e108e2) (w 0x13f44168075036e 0x123444d80590da6 0x147402e88990356 0x225c15b81350bf6)) (q (w 0x164258882c80bb 0x188a0d5c1350bf6 0x1740d5889b03ca 0x20b202ec1350bf6) (w 0x28e444d8cd500b2 0x18b43ea87d7044e 0x12ba0d5c1350bf6 0x37c4fb83351d3a))))) (q (q (q (q (w 0x2c242e485d30f8e 0x134306828f0bca 0x2aec2f7822f07f2 0x1f546958b63107e) (w 0x17ec32e87350efe 0x136a06fc075056e 0x16441680df01a6 0x11fc23d84751136)) (q (w 0x224c44e83e90356 0x17415b81350cba 0x14dc10b405980d6 0xfec693405d8c0e) (w 0x197c29d868680d7 0x7642b2898e826b 0x3bc6b241ab86ea 0x360455941b78936))) (q (q (w 0x13a4276848f07f2 0x75e0f28d2483ab 0x10643bd844d07fd 0x51e0a38e41082a) (w 0x7b64e585191c91 0x1b7409287c11be5 0xe1451686b4840f 0xf3c1e58b7306c6)) (q (w 0x2b4210bc6ab06b2 0x117c471422796ea 0x29c04f843f0916 0xbc2045c08b00ee) (w 0x1eaa12dc2d501c2 0xef41dd825b0116 0x22e43c82a503e2 0x14b453a8e2f10a9)))) (q (q (q (w 0xa436a88fb11ce 0x21e45b4847f0db6 0x30d445688f303f6 0x2660fd80770132) (w 0xf840e682411159 0xa740b4851d12ca 0x21e427f80eb142e 0x15942c8424183f6)) (q (w 0x96c0b4832f12ca 0x7ec50b87ab01c2 0x96e12088e70cea 0x1644456832f19f5) (w 0x14b433a856514ea 0x116c16982f084bb 0x10fc213848a84e3 0x46c687809f1cd2))) (q (q (w 0x7040e1896502ba 0xf0c2c8808f0aa6 0x2154138832f15a2 0x239c12d867504ba) (w 0xa423f80990482 0x2da436a88fb0db6 0xf4c47981fb10f2 0x10fc040408f8132)) (q (w 0xa541508c65014e 0x32da040cad106ae 0x23ec51680290cbe 0x14bc06186d50db6) (w 0x21540e680eb11ce 0x263c3188cb68133 0x22b447d8a2d0cd6 0x30c04c8bdd16da)))))) (q (q (q (q (q (w 0x38420f808106c6 0x239c297887903f6 0x22c42a81cd01d6 0x2065fa88f301ce) (w 0x2045b486df011d 0x382a040c87903f6 0x19d450a408b86b2 0x1d8439e8286811f)) (q (w 0x15246a340998462 0x1f646fc40a78a82 0x9c05587928237 0x24c44db8a4d0602) (w 0xadc3b4876b0eda 0x576163836f0cd6 0x143c3ec847f1ba5 0x1994467815d146e))) (q (q (w 0x82c70a86ed0442 0x23d41b782b7058e 0x1a0a0aec66b1d6a 0x1d843aa83010156) (w 0x183c12f8c951012 0x82c198879316f2 0x19ac75a836f058e 0x265443641c1856e)) (q (w 0x7040008027022e 0x7642878b030fb2 0x1bb41108665119e 0xadc163820b1c2a) (w 0x19ac75a88f506de 0x325412f400182ba 0x1ae43b4860f12be 0x17f46bb8001076a)))) (q (q (q (w 0x82c1988e1502ba 0x233c47a82c71d6a 0x61b7866b056e 0x2bc013c3330635) (w 0x19f40d38565022e 0x299c180823104be 0x1c2c07c89310ed6 0x233c3358c950e12)) (q (w 0x1da44af869b11ea 0x17f41b782b7076a 0x19141668656815f 0x325434d873f015e) (w 0x17f433588cf11ea 0xed43b4895f0bfe 0x352a057c36f056e 0x175c21e86eb00d2))) (q (q (w 0xb3c1668e490e8a 0x23d431b86450c92 0x257c2ff866b119e 0xed43b589230ed2) (w 0x103a0aec36f056e 0x103a0e0c7630b96 0xffc28281c10b9e 0x1acc22a861d1396)) (q (w 0x1dcc2fe88cf0d6a 0x1db451c876912be 0x17fc47a87410eea 0x97c22580a68383) (w 0x704339867b0d42 0x23e436c85f9119e 0x8ac37240a78bf6 0x1e2c2b78109148e))))) (q (q (q (q (w 0x4262fe88cf11ea 0x183c0848507004d 0x29c33e8479034e 0x299c18082330462) (w 0x24c43b5859702ba 0x1db4526876912be 0x19ac1b782b7076a 0xb1c0fe820a804f)) (q (w 0x1a6c057873f00b2 0x257c01388f3192a 0x233c47a83b50ed2 0x17f41b7866b056e) (w 0x239a013c8f303ca 0x39469640a78096 0x4261c487c4815f 0x8ec057415d85a2))) (q (q (w 0x576444815d07aa 0x1d40a584810e25 0x2434575855d0186 0x77c0ae8bdf07ba) (w 0x222400a81031202 0x22d416880291082 0x3bc682815482bb 0x2f5c1dd8aeb15d2)) (q (w 0x323424d82d11112 0x57447c84f3116a 0x70625982f282ab 0x13cc0aa8c35015e) (w 0x23e424d88b505a2 0x252426340af82ba 0x1a1436341558a8a 0xb341bb831a82bb)))) (q (q (q (w 0x77c57e41c38cfa 0x26140fec55d08fe 0x6c48081070752 0x82e0148841015e) (w 0x157424280bb1ce1 0xa442081071112 0x74c2af8afc8457 0x18a43068be88483)) (q (w 0x174411783f90fb2 0x36445d188d50e32 0x30a40f486b10c6a 0x222415283931046) (w 0xa44208075020e 0x7a6115890d08fe 0xfb4491892d0149 0x2c945d187150e26))) (q (q (w 0x7a442e81d30abe 0x241403a820b08fe 0xa442081070cda 0x3e4057801b1202) (w 0x2104057801b1202 0x77457a401b8052 0x38c00f40af87e2 0x82e0948d5c83d3)) (q (w 0x1a5c15c811b0ff1 0x196428e82f1065e 0x132c26788c1102a 0x39c0ad81f303de) (w 0x46e46385fb1d4a 0x39c08d84ff02dd 0xb3c2d6411b9d4a 0x8ae168896682b7))))))) (q (q (q (q (q (q (w 0x19b408886431cbd 0x157c4558535152e 0x1a3212dc85301e6 0x7a12ec1c50a5a) (w 0x23ba138ce0901c2 0x912143c8f90006 0x133a122c70f0e9a 0xa2628e868f12a2)) (q (w 0x33dc4c58c8705ed 0x4c400f428b86b2 0x34402c41318272 0x19e41ae83de851f) (w 0xa442042918992 0xa760208ac08527 0xfaa150c0f3106d 0x15cc0ae42af8db2))) (q (q (w 0xad606588f282bb 0x1e6a15dcab507a1 0xfe464442cf8a5a 0x14b418187271686) (w 0x154c24784e685a7 0xc0c3938b4307f2 0x288c5a842d98a5a 0xa22181cc5310de)) (q (w 0x248c63689b70186 0x13456242898442 0x1cd43bf8b270e5a 0x90a18cc22100ea) (w 0x18aa121c6150802 0x54c63d87150a3a 0x155449f431b8cc6 0x17ec0b143238cee)))) (q (q (q (w 0x2a444e04163914a 0x11fc4578163116a 0x3e445741638952 0x27040658a91064b) (w 0x17ec0c143278952 0x1640b18327116a 0x32020b1c8a5021a 0x1dfc1ac8c910a3a)) (q (w 0x11fc0868cd500b2 0x1b6c5c288af07d2 0xc9e0b184a91382 0x1642688b850649) (w 0x14b45a14325821a 0xd162488620866b 0xc9c45a8325115a 0xb3c001416382c6))) (q (q (w 0x32c1a28002864b 0x14ec6ea827e864f 0x17ec3318ddf116e 0x2d9a1b5ca91116a) (w 0x1dcc3e183af1742 0x14ec13f87fd0fee 0x229445b8a2b056e 0x2a4445a8b851bbe)) (q (w 0x22921b5c36b0186 0xdac02c8e3f170a 0x2a4421788b51096 0xfa40b1882f0022) (w 0x97a1b5c327115a 0x2484537836906e6 0x2b6c2e6877d12be 0x13a4275855307f2))))) (q (q (q (q (w 0x124c3f3884b024a 0x1431e86430c8e 0x1cbc4f6847f0cc6 0x1aa427888a5116e) (w 0xdac45782d9116a 0xc9c45684fb07d2 0x22920b1c163105e 0x1e5c6f288b50766)) (q (w 0xdae2f6805886d3 0x1aa470f88a5099a 0xda445b827f116a 0x1ecc3db89390fb2) (w 0x5bc28e81c50b4a 0x212c23b80e91c86 0x4a408f812500c2 0x13fc457847f0022))) (q (q (w 0xdc60b188ab0936 0x126c6b280e300c1 0x25c4074818080c3 0x126c27f8d5d00c2) (w 0x17ec1a3846486e7 0xda450c88a50faa 0x147445b85df1bca 0x154c7218565062e)) (q (w 0x4941b880611096 0x4424d83730252 0x22ac27f88af08fe 0x31bc45b406182c6) (w 0x13fc23f83699bca 0xdd60eb88a486e3 0x22d42fd865d06e2 0x22bc03088ad0092)))) (q (q (q (w 0xdd2030c1631156 0x22d42fd865d06d2 0xda623f88ab0092 0x154c51c8d23062d) (w 0x11fc13f893d0fee 0x14d433a865d0bf6 0x22b41ba8de5116e 0x22bc030882f06d2)) (q (w 0x54a1b8c1631156 0x64402c871901a2 0x1b6c45281eb01f2 0x19c41b48371116a) (w 0x58c030882f00ea 0xaac4e54369915e 0xf9c1fd834f0676 0x6a449d832315ae))) (q (q (w 0x11fc29a81df1592 0x6a632e85fb00ea 0x1f2c58c86691b7d 0x1edc384892d0fb2) (w 0x28fc2d383fb0f62 0x22d2155c07508fe 0x13cc45680490352 0x22bc030882f06d2)) (q (w 0x58c45588b1000a 0x22dc33a830280c3 0x229415b84fd1b92 0x39ac45a8b7b0dbe) (w 0xc0e0b188ab00c2 0xc0c41789c50171 0x1b7c4528e3f00b2 0x13f47358b7b116a)))))) (q (q (q (q (q (w 0x440b188ab00c2 0x2fbc14b8c3c80c3 0xd7428e85b50b72 0x2bac3fa8e0904f2) (w 0xb4432e85fb14be 0x37244218bc90ce2 0x20e434088268173 0x16143f48bf30266)) (q (w 0x1d6c42182d10172 0xadc6e480110ce2 0x19c45e4875b1062 0x16205cc0610022) (w 0x2e605c81639a22 0x27dc5e687fb0e91 0x14ec37b42978f32 0x1641508a5f0436))) (q (q (w 0xf845f9801e8607 0xc8e16880e701c2 0x14ec3e186330ba5 0x19d42a683470fee) (w 0x1a2c191884307d2 0xda6061865d0bf6 0xa5c308852519e5 0x6145a18ba700ba)) (q (w 0xfa45dd86750316 0x1c41e8843056e 0x176248865d0bf6 0x39c0708561003d) (w 0xc0c061836900ba 0x38fc02c82d11b92 0x17603080b90542 0x39c0708bf30f19)))) (q (q (q (w 0xb445e483030fd6 0x37845dd40e185ba 0x38402c80dd0bf6 0x18405c805d0542) (w 0x3845e4883081c3 0x2f344fa40e180ba 0x2fea0c2c221036a 0xfa40c280591b92)) (q (w 0x20c445f842f0256 0x2e415085fb0022 0x176030805d01c2 0x17205cc07318ad) (w 0xd1441c405d9792 0xa8428084f701c3 0x176030805d09fa 0x136c5b380c31871))) (q (q (w 0x62e1f486631246 0xbc410d832f170d 0x232214bc2d114be 0x3a62181c8bd170e) (w 0xda645e80750316 0x1d4248844716a5 0x2fec426865d07d2 0xdc60a188bd117e)) (q (w 0x80410d88451add 0x2b441e78ac1038a 0x8bc1b886df0772 0xa0c48b87a3061e) (w 0x50c61880c305a2 0x22f41a288be86e3 0x2b441b443759956 0x3d405980f115d2))))) (q (q (q (q (w 0x441b88c3706ea 0x184168805d0286 0xaec63843698186 0x22f415dc5fb0a76) (w 0x1b4c0c44371970a 0x4f461b8ad08313 0x340c485870606 0x2bac10d832f001e)) (q (w 0xda452f82f11c12 0x1740a1801106e2 0x932007c06105a2 0x24411787fd0e7a) (w 0xcdc09e8ceb183a 0x1bec006803908e6 0x161c5a28279065e 0xbc470484b30fea))) (q (q (w 0x203c168868b14be 0x4f627e8bc91b92 0xd8c45f83051099 0x30d45f981390266) (w 0x1d409e80ed003e 0x203c6e48bc91192 0x1740a1800f09fa 0x35b2007c06105a2)) (q (w 0x2fcc0998b7f1712 0x102099c2d1186a 0x7c0768a5f027a 0x13f44078dc90266) (w 0xea40a1868b0952 0x2c0c3b78b50827b 0x86c185822f048e 0xb443458a5f168a)))) (q (q (q (w 0x2ba20c4c2b70752 0x62406182b702f6 0x5ee02e8061001e 0xd8c11781dd1a95) (w 0x3c40598917061e 0x4f40c4807502f6 0x1740a1800f056e 0x3e0b1806105a2)) (q (w 0x1c6c10881dd1ca1 0x2fec42286030e76 0x3c403e80b30152 0x9bc2d985b11862) (w 0x32441788d6d04f2 0xb441c18ac115d2 0x2a4430d86d90ce2 0x2dac704405d9ba2))) (q (q (w 0x292c3d18c371702 0xb443cf8a9100ba 0x434473405d9ba2 0x3c6548807d8c36) (w 0x3c209ec10d1179 0x4402e80590046 0x3c00a80611ba2 0x3e00780151cd6)) (q (w 0xf5436481ad0505 0x20a45ef81570bc2 0x308c36a8351071a 0x4c4184405d85a2) (w 0x44095837281e3 0x2094078415780c2 0x1edc2d3417b8262 0xf940c8863509a6))))))))) (q (q (q (q (q (q (q (q (w 0x23e4110847f00ea 0x6b671f81eb056e 0x88403a850904ad 0x6b602c81ad0046) (w 0x93a035c06b0b75 0x327c1da8ae30086 0xadc110876b0e6a 0xa843af81808087)) (q (w 0xfa435642478186 0x353435c424d856e 0x363442188ed0c22 0x93e00385f90bfa) (w 0x385412783e90bb5 0x91c126832f067a 0x199400386eb0dca 0x36406482b70442))) (q (q (w 0xc7a064ce3f1082 0x1dbc67e40d985c2 0x1d416f8191193a 0x91e15b81eb08fe) (w 0x13a41fc8553147d 0x1f9446a424d89d6 0x1d412680f515fa 0x4f40868348849f)) (q (w 0x13ec1598b56827b 0x178c22442578256 0x37bc00f42838c72 0x153c35340f181e2) (w 0x1b841bd831d0c16 0xefc35f83a716fe 0x19642508dc5061a 0x178c2758c9709da)))) (q (q (q (w 0xa0c0788bcf046e 0x182c1af86a6846f 0xdec2c98b7f0a16 0xefc35f83a70dc2) (w 0x194c16b84011b8a 0xc3c6fb8311198e 0x3c45e782371b9a 0x3c03081570506)) (q (w 0x269c51b42378332 0xadc159c1d90aca 0x379c3cb88311086 0xb5e23f82d91082) (w 0x390c188850b032d 0x13ac493817b0bc6 0x65e24d8c8d163e 0x8dc0cb82d70541))) (q (q (w 0x8de0cc800f00c2 0x12b2017c38d005d 0xf2429783631242 0x21143d882bf12be) (w 0x210c2b28a3b0b4e 0x1d3c12c835b005e 0xbe1f486db021e 0x96603489230191)) (q (w 0x16451d804301b2 0xd544218bfb0aca 0x13445b083e90332 0x76415b806108fe) (w 0xafe11b84fb1062 0x10c356832f0fd9 0x76415f879f00b2 0x440178831056e))))) (q (q (q (q (w 0x13445b083e906aa 0x18411b84fb08fe 0xbc1698840805f 0x134411b84fb16c2) (w 0x8de2c28a5e805f 0x210c2b281cd0b49 0x31b441887b3004a 0x8dc02c82211c7e)) (q (w 0xe4721851d08fe 0x8641508b610936 0x210a15fc4d10bf6 0x1e5c11b883106d6) (w 0x134458e80391c42 0x32603480c8846f 0x10c06c82591349 0xd5441882b703b2))) (q (q (w 0x8dc15083e909a2 0x4e409882bf1082 0x184017812b0442 0x1ecc297861e84b3) (w 0x328442185650b4e 0x379c36d84e30e9e 0xa8423f822104b2 0x4c415f8841046e)) (q (w 0x184017812b0272 0x18f432181aa84b3 0xd642b284ad1062 0x1e7c57488430a5e) (w 0x8dc150825900b2 0x4c415f884108fe 0x44017812b0272 0xfa456e402f80c2)))) (q (q (q (w 0x30c2c282a10cc6 0x16345f9883103ca 0x209c09b8caf08fe 0xf542c6413985a2) (w 0x4e409583230f46 0x217209cc4d10022 0x6ae6f381f104ba 0x213402183e90849)) (q (w 0x331a11bc1c50cce 0x96609584fb187e 0x8dc12c81af04ad 0xa840788bcf0356) (w 0x13ec09581570506 0x4e402c84d106aa 0x26920d5c061005e 0x8841f480d90192))) (q (q (w 0x249c46640c9856e 0x324150849b1c86 0x38fc02188411246 0x16426883551062) (w 0x18409b82e30272 0x10e01781ab104e 0x5ea064c1370841 0x10a078c0f10946)) (q (w 0x32441880f103ca 0x1840178827026e 0x389406c40438356 0x36602c8831056e) (w 0x31143298c470791 0x36436d8cad0716 0x10c5b082191082 0x209c09b839504aa)))))) (q (q (q (q (q (w 0x4401781390356 0x1a0a017c4d100c2 0x92c39a89df051e 0xc44117822100ea) (w 0x32b41c58059058a 0x2b7c3414043995e 0xb1409cc28f01b3 0x1cdc15e41ab80b2)) (q (w 0xe3411788f1164e 0x1640d5830d061e 0x6ae0e9807508fe 0x11c07b82b9010d) (w 0x2c1c0a582490342 0xf9c38e873d0e52 0x1ef4308860f07da 0xaf410d80091476))) (q (q (w 0x23c456080c30aca 0xd5c5758363045e 0xb4448b8dcd1846 0x4408782670356) (w 0x13cc03a847f1196 0x10c279885303a6 0x10e36a83068013 0x11e0e9856506cd)) (q (w 0xd5401780670011 0x2432004c06109a2 0xb6442e406785b2 0x3240218067008e) (w 0x15942fa40479bce 0x214c47888ef08fe 0x3246f38197008e 0x3c03080430012)))) (q (q (q (w 0x213c02c4009805e 0x11e45e80f900ea 0x19e2688199032e 0x54a043c19710a5) (w 0x64402c8719048e 0x22f447880f903d6 0x77c12640c980ea 0x11fc03a80c90936)) (q (w 0x1b82064c79709a2 0x3de6468b1f0b16 0x4f40cbc0f900b1 0x21c06484d101ee) (w 0x123c5cc406780ce 0x16344ce8bc70186 0x335402c877f05a2 0x184033847f021a))) (q (q (w 0x19e004802f001e 0x1344043c10d032d 0x19c2798047005e 0x2601784d10012) (w 0x1d40f582b70c69 0x13cc24d824e808f 0x218445e81d300cf 0x11fc07a8221008e)) (q (w 0x32601c8d9a808f 0xbc17d804700b1 0xbc26880870012 0x2ba40848ad0808f) (w 0x159457e408785a2 0x23ba07bc47f03a6 0x11fc08681d300ce 0x3dc478406790ba))))) (q (q (q (q (w 0x138c650810d10a6 0x4dc07a8de71c42 0xa140268d5481ef 0x1d446a82cb0c6a) (w 0x13441aa822108fe 0x206419c834b01ea 0xbc09b80f700ce 0x4c4023808700b2)) (q (w 0x4f600880610012 0xc6442984f30511 0xce409e81d3021a 0x13441aa85fb1032) (w 0x21c02c80f700ce 0x4dc0088131008e 0x2601780610012 0x2202017c1010481))) (q (q (w 0x2c0c1738065058a 0x53c38a871913be 0x241442e838b01a2 0x2c5c01788c70362) (w 0x1994110814305ba 0x1cb2023c07508fe 0x19456282c9009a 0x277c581878305ce)) (q (w 0x8840a787150e32 0x233c28480750cca 0x3444030804706aa 0xb740048143035a) (w 0x1d445818b26808f 0xb141888683045e 0x231c42e81030716 0x50c16e8b17005e)))) (q (q (q (w 0x270a026c0f500ea 0xf2c32982a7038a 0x21541c58cab0792 0x8b43de87df057a) (w 0x10c36d835b11f6 0x13445f88f9021e 0x4402380f501a2 0x1d423f822100c2)) (q (w 0x240a181ad1a22 0x124150404385ba 0xcfc64f40478196 0x293405c404d838a) (w 0x1340f7876d103a 0xd442a812304a2 0x23ec19f82b70442 0x20e445f8b610f2e))) (q (q (w 0x23e201ac2a10092 0x112026c8bf1c7e 0x794162818f18b2 0x2104545833f0ab2) (w 0x295c62c40459c7e 0x21342a9860d073e 0x1f540e6859f0c4a 0x14d4636887b0f66)) (q (w 0x2a2c1a685fb08fe 0x1340228831118e 0x3c0048221006a 0xd603080430542) (w 0x380c08e8079003d 0xc7a022c16902de 0x22fc15b82e101ba 0x12a460782870196))))))) (q (q (q (q (q (q (w 0x78201ac009006a 0x374026c0b50c8e 0x23e2032c22107d2 0xa8441c872b1a22) (w 0x1cfc3078ea680cf 0x24f43a285310a42 0x11fc33486751696 0xe840cd80a480f3)) (q (w 0x24b44af87b919a2 0x1f4c3ee8923136e 0x1994110847f0faa 0x26f205ac6690abe) (w 0x7ec02280c3039a 0x11fc05a862d1852 0x261427f89050abe 0x1d02022c3a9047e))) (q (q (w 0xe844a7837f0216 0x24b44af8a3906f2 0x1ecc3d887b51246 0x17fc36286690abe) (w 0x210411f8985008a 0x1c2af8d11120a 0xa8433282210752 0x11623f806500ce)) (q (w 0xce442f8a2d00f1 0x17ec40c8de50696 0x209c42e885909fe 0x7a003c665000e) (w 0x7445e783110476 0x210427f812303e2 0x114003838b1a22 0x19415080670092)))) (q (q (q (w 0x1161c58dca800f 0x19e0e285350b51 0x1a05ac5fb0449 0xd403080090086) (w 0xd8c29a898e800f 0x15743348675186a 0x2b44072829d003e 0x21c084801b1c12)) (q (w 0xd602484a905a2 0x25041f685210555 0x157433a8a3b127e 0x11fc03a85fb0cba) (w 0x22e446188c9118e 0x3af455f818e8087 0x75c48640b988fe 0xd402180b90aba))) (q (q (w 0x10e02482d10022 0xd43db8e6f1061 0x11fc2fd855d0b4e 0x4402182931086) (w 0x21c54540358092 0xb44008856104e2 0x337404f8a5c8087 0x9bc5f9805100ae)) (q (w 0x35b4560801f04f2 0x4247048ad101ca 0x27e0e282d1010e 0x38240728133003d) (w 0x79441840b985a2 0x10c01a809f03be 0x215201ac0110092 0x3e40ec883907ae))))) (q (q (q (q (w 0xa42021c09f117e 0x100c11f8a8b0d3e 0x2c7419185610456 0x27e16880f91072) (w 0x21540a589130579 0x8ec5f9804501ea 0x30c0728075003e 0x21c6458e091072)) (q (w 0x23ec23f8043013e 0xd61688011006a 0x3824191804b1071 0x10e47382d1010e) (w 0x215451681d91679 0x1634197812308fe 0xadc41c832305e2 0x23ec02188bf01f2))) (q (q (w 0x11c192404385a2 0xd4021814301e6 0x32c04140478022 0x11c28186710dc2) (w 0x11e00880350086 0x20c0658cb90005 0x4245688ac10436 0x4401a8043008e)) (q (w 0x1c201ac05905a2 0x2b04178821b0186 0x27cc2f7404385a2 0x154c2aa86cb0c1a) (w 0x340c26e891d1a6e 0x3d42ea83150c76 0x34c4104821b04ca 0xfbc52f8aeb0b1a)))) (q (q (q (w 0x36b408c84af0186 0x24b44d787c30fb2 0x1a5c3f887f70ff2 0xb442fd8043065e) (w 0x44296865f0922 0x172021c2d11866 0xa016c2d1005a 0x230c0d440438086)) (q (w 0x11e0eb88311172 0x1bd42cc85e10d95 0x34c4104835d0616 0x3ac64583d709fe) (w 0x30cc04180470456 0x1e7c016804305a2 0x1c6410840438022 0x1d4017819110ba))) (q (q (w 0xa4c46381eb08fe 0x443cf802d0086 0x14d463687d4805f 0x297c10d847f1ba6) (w 0x3e42fd88390646 0xb401788bf11f2 0x1c02c80350f3e 0x3c03080110012)) (q (w 0x248c49c8a44800f 0x1b2a004c5fb0cba 0x374c306840b0e02 0x1e843ea82490bde) (w 0x86c11780090e6a 0xe5c54e8a5f0616 0x2ba44ff80e7065e 0x15846a8827101ea)))))) (q (q (q (q (q (w 0x30cc35585fb0022 0x22017c2b705a2 0xadc6808735068e 0xcbc06182a8806b) (w 0xd410d8ac114be 0x230415b802f1076 0xb64798011005a 0x140c05c80ed0311)) (q (w 0xbe1d4868b0286 0x9c407980e7052d 0xbc41d85611516 0xb441d486e10ce2) (w 0xbe01689030d16 0xd6168856104e1 0x20c29d84911519 0x30c2fd801f01ca))) (q (q (w 0x2d9c1f680a48087 0x200c40289231466 0x3d442b8c5d0ada 0x30d45f9804506c6) (w 0x19a447e80430476 0x86c1ea80870cea 0xb440848ad11582 0x240c01788c10022)) (q (w 0x23a2016c8f3005a 0x2404017c0cb0092 0x5ea016c8f3005a 0x10e279849b0192) (w 0xd8c41d8e65015d 0x1f1415b80f50256 0x21c52588c10f46 0x23a4168801115d2)))) (q (q (q (w 0x7740bb40458086 0x178c1bd84ee80bb 0x23044ba8caf13fa 0x2b0413d84a300ba) (w 0x20ec5258265003e 0xc3c3d18bf30186 0x1140988e09006a 0xb44008879f1216)) (q (w 0x1a62022c02d0086 0x2f343fd8b6719c2 0xcb4638879913ee 0x198c01a883b0a76) (w 0x37a01ac5fb07d2 0x60c0c5847508f6 0x163202ec5fb07d2 0x17441d812b0646))) (q (q (w 0xc8401a80871182 0x134402188e9008a 0x23f44698011005a 0x17ec1f48184805b) (w 0x219a01ac02d00b2 0x3c415b8bcf038a 0x1aa427d812b1182 0x23cc08683e91076)) (q (w 0x16401a89010196 0x3d40524035805a 0x15b462e8363061a 0x132c32c838710ae) (w 0xfb432482e90186 0x1f0c5b385d507c6 0x200c3fe87f70eaa 0xd340048ceb0f42))))) (q (q (q (q (w 0x230436a89030cd2 0x1241908e3f0bf6 0x55c11f84ff11e6 0x164332822111fa) (w 0x18401a88e9005a 0x58a021c007001e 0x3c0038061005a 0xcfc06888a8808b)) (q (w 0x8c4798c8d12ee 0x10c41d80451202 0xb402c803511d2 0x1e007800700c2) (w 0x2f3420c80690159 0x132007c3e90f06 0x39f2011c3e90442 0x60c107847507fa))) (q (q (w 0x17ec17c800500ea 0x12445a185250a6e 0x23ea001c0cb0006 0x36c011402d864e) (w 0x396c066403585ba 0x232400381431212 0x2f52021c02d170a 0x11629d83470396)) (q (w 0x10bc486885f06da 0xadc02188431ba2 0x22340038b851192 0x1b40604043805a) (w 0x14bc4f68ac9092a 0x11fc17c800503ca 0xfa416c8985009b 0x24240038dc509f6)))) (q (q (q (w 0x1760218903005a 0xd402c82fb0059 0x17442180431206 0xd61638558805b) (w 0x31d4481404380b2 0x54c02ec7190f06 0xb7452081df00ea 0x1860618903005a)) (q (w 0x18402c8035000d 0x1861f188c91206 0x16448681e51001 0x23ec02488c91206) (w 0xb447880611b0e 0x1b63a184c880d3 0x1740a8407189fe 0x210c03a81eb020e))) (q (q (w 0x361c47d806900e2 0x23c4003890300c2 0x23241f1802d0082 0x13f4020806c80bb) (w 0x2432030c02d11e2 0x1c6c3b8804916a2 0xb447880071116 0x5cc43f4069856e)) (q (w 0x1dc40cf8d2b075a 0x1c6c11887231606 0x52405f87130e32 0x154c42f80f506da) (w 0x23ec25382c11aba 0x1d401f81dd00d2 0x12fc01d8a410f22 0x19e415b80610186)))))))) (q (q (q (q (w 0x1c17c800505ba 0x13f44648909111a 0xee01688f100ba 0x1744648e3f0dd1) (w 0xb4478803b00b2 0xfe02483648077 0x1760168b7d11e1 0x2edc3a387d11b7d)) (q (w 0x1f243bf87d50132 0x2d9c144834b0672 0x19b411085fb1032 0x2434030c2c708fe) (w 0xb44788909000e 0x1a602e89031bce 0x242417c80050351 0x210c520807080db))) (q (q (w 0x1646f3890d00da 0x104478800700d2 0x1a602e8903005a 0x1d408381df1745) (w 0x11fc03484ff1086 0xb4478805d1206 0x176003803b07c6 0x1a60168c8d11e1)) (q (w 0x38c1fc85171085 0x3584114879109d6 0x240c23f83f506f6 0x390c2a980690dbe) (w 0x126c2798d87094e 0x223401d805d11f6 0x276201dc02d11e2 0x154c42f85a506da)))) (q (q (q (w 0x249c0f28317024a 0x1b842a18d730802 0x130428e859708fe 0x23c401d84c50976) (w 0x232415b8007005a 0x14fc2298d7280bb 0x210c0ef824e80d3 0x1a4481847f00ba)) (q (w 0xec26084bb098a 0x342202ec02d11e2 0x17ec32e89231272 0x24341a388c880e3) (w 0x1dac5a888428107 0x27e024890c810f 0x164038875b010d 0x12401f890d0dc2))) (q (w 0x232415b805d11f6 0x130428e83e3111a 0x17601688f10076 0xbdc37a83c515ed) (w 0x43c6df0db6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,529876723787971217738548289560),(1,262469585601330009506268258325),(2,1491011),(3,54),(4,229256563490852),(5,968354193227153473),(7,128452980497501072516579406),(8,163),(9,119860593524869),(10,16913277052),(11,32039670540123508146487300),(12,119860593524871),(13,1135024217039216764),(14,119860593524883),(15,9798992004),(17,5704687636),(18,140202162692289),(19,67707741676899863303299127),(20,138550613057660),(21,62871669760841434258464913),(22,17046683733),(23,139103254085719),(25,66800826099900788803485832),(26,53330676473909),(28,118211795525765),(29,139652742291582),(30,7969952806079227306117),(31,9371905325440153690165),(32,139649050722388),(33,98962556592183),(34,4612068860134003441695),(35,864774699728248919),(36,16980287575),(37,117653516230681),(38,3911146639524087996471),(42,49183585942887606744814765621750415368),(44,1474612),(46,1157564755432964222),(47,972895731106242695),(48,35893476351436979117128518451981639733),(50,696373),(51,1585355587909853264),(52,68010231787099202006958228),(53,54500498002787109528519923447734796292),(54,76771438688038812975030297),(55,153933305790481),(56,229256563753028),(60,172884213936297819862101145402085432836140),(61,212951379308764085510406840326),(62,9335016388175724199989),(63,9482639882014663393441),(64,64684652607830767927697494),(65,1144052856703139901),(66,3457018419702944014752005688074706367178522632),(67,349846997256197757451830317528876688965768),(69,1139516821348982944),(71,4686035998005518549028),(72,68009715098090362155139208),(76,15975411822828427010084),(78,972894631594926228),(79,1144031411797196887),(81,195719647109165),(82,881516675482676841161454436356),(83,117661971955737),(88,99515601305732),(90,4686036008453832048688),(91,76170591758970140204089492),(93,69824827285535),(94,1148536666665402575),(95,2287643989510319185942),(98,262463238002875734109953630214),(101,16979255381),(102,3911092585332570529812),(107,1134975281657454656),(108,1955580069388444925960),(112,963853891530301464),(119,8191322759755786788996),(124,99512312578073),(125,7084261362870956777536),(126,954868682508107837),(130,1396163716932059143),(134,5704687641),(138,12886237208),(139,51513223638715148703515830934464299026),(141,41875002505800958319918304270581039168),(144,38388006981259840262373393),(147,7160005062526609892874518368911391),(150,1477219165248036872),(151,9371954918369751449732),(154,4686035991409254129712),(156,6641066584805627600904),(162,436896997912608790),(163,6652843301376687705718196378181638),(170,77379554463064068074348704),(172,563000535318634528),(173,32038969437731422795522052),(174,1153061707440677054),(175,175930249584657),(177,1474685),(178,176478999117872),(179,7969714099905612546069),(184,1441220604597878809),(190,175926223028241),(191,14093884498192558989367),(192,118211795779732),(195,119859586490514),(198,4686035992508094480415),(200,233652730994696),(202,391859900516605972),(206,202317522141249),(209,11437373174605322534943),(210,3578961101869296041992),(211,1720444882952609847),(212,4612163453320042135577),(217,122060220833927),(218,195720318058549),(219,8191327264458348445828),(220,563010432735510596),(224,7969952822024025292948),(225,15385156547615750807578),(228,436884901540020272),(231,864777999537676313),(234,549710667369743574253097746457),(235,8389402689),(244,959350843269759108),(246,4259615216634865379296451580745828624012599340),(254,572010484828676118),(255,1134975281657454647),(259,344403144364613342279000958691870357266496),(261,972895731106128007),(262,140204712763580),(263,26297162157935633918795784),(265,1013428126947205273),(266,1711436585126076507),(267,4259790824104252341272619658687543902099914849),(271,11843341171760447528982),(275,42705668583689965552067585973433802888),(282,93091199117336788697726982),(284,124258706907271),(286,100067236438150),(287,17181614233),(289,1153061706836664527),(290,4611924736697107095560),(296,534838459649448123411544277028),(297,981901280825409620),(301,524934334872142704250326777909),(303,4021795574920528740398),(304,77379554463065167250063519),(305,67103352950414752787669142),(309,1603345245595476013),(310,436900847076155474),(312,815249399357685892),(313,4686036009554215944240),(314,391859901187940377),(315,7140220334441086233424713413689412),(316,1351821),(318,105565801291950),(319,208915733127260),(320,77380587633849634196521120),(323,138552828133500),(325,1148557006153883796),(326,1148557007965921442),(330,105016045478050),(333,1153027619224346784),(335,68727664730197),(337,139654017433791),(338,9445602259984048185489),(342,169328817659957),(343,16980386011),(345,4685909887870908629023),(346,1139533865389129813),(349,8389304345),(353,14093884496544365289527),(359,68725987008597),(364,972895725401415765),(365,2576106208444534829790038247866390),(373,120410952949913),(374,117110136316036),(381,118209647484953),(382,1396149973036613654),(393,24696938593),(395,122060220833990),(397,5192923313017355805592065646166024),(400,16912449632),(403,712789),(405,1441205211435089968),(410,68725986992210),(417,633902377326338801279115247778),(418,8389320789),(425,9298167940976609992911),(430,990910679572848773),(445,1144037465621373086),(448,623989487689469876103349305497),(455,7969961819875954598024),(461,5608377720134768689176),(466,5152281742740121736583994464714894),(480,517249969382001804713170455902165383143470),(488,1711436585126035541),(493,887298196832829572),(504,1261043631469543444),(506,13691822212),(507,8191327264454925795460),(520,139103321989273),(525,15053020595190753755202),(529,12987079838376689066064),(532,1540282755446136851),(533,981897982155833478),(534,1585336894333091927),(535,1013428124531286169),(537,4686035995259021221919),(538,12987985061900783452168),(542,262463237744594294381683556356),(551,2150145887743171664255145149112326),(553,1013428677844287695),(556,227057674674255),(571,7969952822022145908869),(588,4612172457769041362976),(594,990910129817165977),(595,999920077985456290),(597,959382182505652377),(600,563009333223759897),(601,972894631594598548),(609,314474551308705532734266056724),(614,7969952822024495079572),(618,1878069771338547260),(620,1540282755446259734),(621,1878069771875557396),(623,29319661214925547374821384),(624,77380661308242536426627217),(644,963869286505037845),(646,76170591749961291077812372),(648,2398346963153747886088),(649,628941247772833425907936116886),(650,11437553318590417379350),(652,2576128490155799620174094440783916),(683,436899745752096790),(685,1013430327178879126),(692,1261043631469543432),(706,959366236432547864),(714,1396180210076278806),(717,20771337599840442171142085379954458628),(718,1139528917520588948),(747,195720855175173),(748,9445746396616225054880),(750,373829007789203463),(756,11806488200064608182289),(759,202318529019952),(760,1261090910469521416),(761,38388006882169101775986713),(763,202317387898928),(770,980559736975376149370165018682),(781,1139528367697231896),(784,8389304402),(787,4543774792309250213741099427659912),(791,38387896273750158593155097),(794,1771049578256566239240),(805,77379554463065167384551569),(828,990910679572979859),(833,169328347856916),(835,38388006981251042357207088),(836,35061247124809994245414937),(843,1711436585126035516),(846,140202833764559),(852,139102650900633),(859,1720444884026638398),(860,38387453479834795660148768),(861,140202229071968),(864,4612172457769041264657),(871,7969808689241884115092),(872,15237447501881062907935),(875,77681453790995008613195909),(881,1769950938648330244),(882,1787965337157812228),(883,9335034403677772824780),(888,130856045297830),(890,138553499295951),(892,175926223028284),(893,138551351550127),(894,68010268698602297154076817),(898,3481873),(902,7220825050611112224958839314137134),(903,1387177408264028185),(904,3350807),(907,3449113),(909,3514649),(910,3547417),(911,8781650096964708647078),(914,8265109703064537825376),(915,68725987065941),(917,139102516682905),(924,572025876515356727),(926,3547433),(927,14942340130748496445506),(929,116010624778388),(932,14021128846213328175164),(938,3547445),(941,77681785917967723421515929),(944,3547447),(946,864796144030818462),(953,3547457),(961,3481929),(968,1143994578694602878),(970,940899719710127775767996104741),(971,17114833112),(988,3514721),(989,572025878327500882),(993,3449189),(998,1008886589873487968),(1004,3481969),(1009,436878304268722198),(1018,99517748904073),(1023,77379554463065167384281233),(1031,118761551470739),(1032,981897982155882520),(1036,8389099573),(1055,162732083355656),(1058,10201726985),(1064,711649014467035166),(1076,562985691710218257),(1077,4686035996358868394015),(1079,208915598884924),(1089,4686036004055450034244),(1093,1261055728110739476),(1098,8523849813),(1117,1148541615004549255),(1122,7969952809929397182612),(1131,233653469315120),(1136,202318528651281),(1159,175934544551998),(1160,1878104410853965909),(1162,29319919527889374464360468),(1164,14093884498194169839678),(1165,14093884498192558907423),(1169,3416421),(1171,972895731106570390),(1172,314474552304843223513463783446),(1174,3383639),(1176,3383607),(1179,14093884498192760234015),(1180,3416445),(1187,1013428677844312271),(1189,292182262238213470250569220113),(1190,13023973324872827199510),(1191,22012502021),(1198,1148536116774953113),(1199,3383679),(1202,689133764974657566),(1203,959366238378950809),(1209,7674732831760427630725),(1210,141304223498304),(1211,141295566454848),(1213,1153060607593291957),(1214,999917878962077875),(1218,141295700901952),(1220,7895918079571503816727),(1225,495449289687285792),(1230,3416405),(1232,292183169190877664491052728342),(1234,436886550471802888),(1237,4686035980413802307632),(1238,11437661439067005837365),(1239,3449173),(1241,9371914347487110922366),(1244,14093884496543291547703),(1247,9445881505704557863102),(1252,9371635122109512581172),(1253,262470492037476332793191841836),(1255,233654610165825),(1256,14027366532),(1263,3416373),(1267,3456788388822905519775755858010465689382780950),(1268,1139534410984095768),(1272,529896674200279170007562338438),(1275,3514709),(1285,77379554463061318557016224),(1291,7969808679346279424133),(1293,7969961813278951940243),(1295,314474553190480614179082043472),(1296,1157541660923166784),(1300,6490633543660572011995914073202720),(1302,1144031963700273247),(1308,3449161),(1310,14094852773211485429791),(1312,9371617095063800545304),(1317,1139514621721690274),(1318,3449129),(1319,486432743778287624),(1326,86871083065377),(1332,11806488200064608370720),(1340,162731278073894),(1347,1531292598487629849),(1351,7969808679346279325747),(1354,193520556802080),(1362,3121433),(1369,186923151433810),(1373,180324605132825),(1384,869298644079460514),(1387,3984933619668022067232),(1388,436899747094642720),(1392,262470492037476332793191841829),(1395,3984857043629741932592),(1398,1261055726500126728),(1401,194065949990934),(1406,3579091732647238639638),(1409,3481897),(1413,1819512527936503857),(1417,1261038134381191175),(1419,9334863232798682423321),(1422,119311306506264),(1423,122060220833942),(1425,19647258394216945212899336),(1426,153933775577110),(1429,15790975927630359339028),(1431,7674764377299790995598),(1441,68725651447890),(1447,972895731307806868),(1452,77380661294719090073796767),(1454,484581366492117963356714798398534962233388),(1456,119302783664152),(1457,162730942447641),(1459,195721458909220),(1460,77378373754332164943773841),(1462,77380661164111952100982929),(1463,17181712599),(1470,15101239489),(1474,15101255873),(1489,2951785314162053398536),(1490,7248314385),(1491,69824827482160),(1496,25692182586151525154996232),(1508,15101264065),(1510,3481957),(1511,972865490711134341),(1513,9445602263832338882705),(1514,37782326356634788933533728),(1522,9335065930523156586658),(1523,7969952822025031950489),(1524,9445881514499442720934),(1525,22012264465),(1526,968391031027835033),(1527,38388006981259840262373424),(1530,15101075609),(1531,139647641436209),(1535,69824827482120),(1536,963870386419851397),(1552,83572547788824),(1557,116557896908849),(1558,8781668101465398689926),(1559,2924825),(1566,83572548050968),(1578,9445881514501053399206),(1579,162731278073864),(1583,7969952809929397239961),(1587,103366241173637),(1588,633901771793508825542048366751),(1591,38388006981259840597975120),(1592,186923151433753),(1593,180326417072136),(1606,17181630677),(1610,14093884494344469831742),(1615,175926223011872),(1620,11437512784544503373843),(1637,8117540287063797440645),(1638,981897982156210240),(1640,1603345246266236933),(1642,180325611864089),(1644,1144034165945630846),(1650,3578961118363514093593),(1653,208915733127228),(1655,7969961827575153287318),(1656,14020088509750529499195),(1664,162730942431257),(1671,7674638256168252850309),(1672,1024053),(1680,140204712902846),(1685,162730942341125),(1701,2398355979149968146440),(1708,116011094679700),(1709,9445881522747390787746),(1710,972895731106103431),(1712,972895731106177159),(1713,1153027619290603581),(1714,972894631594459268),(1716,4686035991409254129689),(1717,9372080983420290474079),(1720,119860593524933),(1722,309521886338974364513270726688),(1731,120960709206164),(1734,140204713017532),(1735,217710416314417),(1736,1771058585455820980232),(1739,77379074744117759553290256),(1744,119688268305299409180672066),(1753,15237582613718174720022),(1762,17181630617),(1763,16980386008),(1764,17114603736),(1768,16980385945),(1769,202317387923521),(1774,14905446628856175190060),(1775,17114603673),(1778,17114529985),(1779,16980312257),(1790,972864940955279495),(1795,9408708777335999340706),(1796,99517748904068),(1799,4686036008453496504368),(1801,12986944724889504325663),(1810,98966247743509),(1811,72240955538811803695046806),(1814,180324470562833),(1818,186923151433748),(1819,37783285731457754636484630),(1820,77380587633858429484122274),(1823,8389140533),(1825,990910679573217413),(1826,887312492832915590),(1828,14093884496544902135855),(1834,572025878663061589),(1841,9445881514501254799550),(1842,1008889885857849365),(1844,119859452272786),(1845,16980386005),(1849,1153061709319364767),(1851,3023169),(1852,77379554490087314904318097),(1857,1148555358832697503),(1863,65289890352962715876794501),(1882,531460493849042991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1561419 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122c05481c51529 0x18b41538bf70dea 0x17ec23f87b30faa 0x1b7c4c2890300e2) (w 0xdc02e83a90db6 0x14741f18d650062 0x23c426284bb0982 0x19c401d8441005a)) (q (w 0xb4478803b0982 0x23ec0d4809e8077 0x13fc27989031086 0x14338890909fa) (w 0xb4478800705f2 0x126c27984c680bb 0x2c2c1188ce4813f 0x10d439f89cb1bba))) (q (q (w 0x19740ac8e3719e2 0x243449c87830f7a 0x12438a87190e3a 0xbe40028075164a) (w 0x7ac0a2866d1212 0x35743c840ad820e 0x126c07180e91366 0x217c0e98914815f)) (q (w 0x126c6ae8d6101ea 0x240c2a9851d0186 0x210c02e809f0b56 0x13cc01d8181015e) (w 0x1c3a05cc02d11e2 0x168c48687bd0eaa 0xb1c66c81df0a96 0x203c0598059124e)))) (q (q (q (w 0x16ac48180b90f22 0x1c0db85530a16 0x147424d805d111a 0x6040578843013e) (w 0xb447884f30076 0xd343dc8b2a8167 0x152c0ef890d0b46 0x142c2d58cd91206)) (q (w 0x126c4938b1f0aa6 0x1f8a05cc51d09e6 0x1c05c80f5058e 0x210c05980ed00b2) (w 0x60406184f3015e 0x23c402e803b013e 0x151466c40af805a 0x2bc48184530a7e))) (q (q (w 0x23c424d84f3013e 0xfc2057c03b005a 0xfc52040b3820e 0x1a5c3fe871d0166) (w 0x132c28e80830186 0x2bc47d8007098e 0x23c42fd86df1192 0xec02e86d9121a)) (q (w 0xfc02c4083805a 0x2bc47d804112ce 0x23c402e86df1192 0xfe0418659005a) (w 0x7741a380750a21 0x41c36c890d0107 0xfc42180af11f6 0x17436f88c9000e))))) (q (q (q (q (w 0x2b429a890c807f 0xb447880070092 0x2bc47d803f1206 0x2b40d48984815b) (w 0x17448482f9000a 0x23ec01f8903000e 0x3444486403f815e 0x27243a184aa80bb)) (q (w 0x104478805d00b2 0x23c447d80491086 0xfc016803b015e 0x124036890c8077) (w 0x240c05788fb000e 0xec27f884309fa 0x384a016c02d11e2 0x136201dc6d10f62))) (q (q (w 0xc0201fc11307fa 0x3d4092885706fa 0x30c17b83c502d2 0x1643248647096e) (w 0x176c0da85d30436 0x9fc3fb89af0f86 0x1c401687590cd6 0x17ec32f80070daa)) (q (w 0x7a020c3e91b8a 0x2e14020405d8252 0x2e1441d40418a76 0x13dc41d40418082) (w 0x23ca020c04109f6 0x2f24036c041068a 0x2b428080e0815b 0x20da020c06d0082)))) (q (q (q (w 0x3002036cbf516fa 0x5ac0b7818103e2 0xbb4075803d0dae 0x13fc11f8d1100b2) (w 0x104036883b11d2 0x23a2020c00705f2 0x1cac20886a9056a 0x2b65b7861a80db)) (q (w 0x1b441d89e90952 0xea4020832112ee 0x327c26a876a8083 0xfd425f8155038a) (w 0x16407685fb07c6 0x7dc413406d9c7e 0x374c3228c3d0346 0x24c449c87d90d26))) (q (q (w 0x327c3b4876b0ede 0x2be2fd865d038a 0x1604573836d104d 0x2bc2e385c108e2) (w 0xb4036809f1072 0xadc00383471356 0x2042036c4fd0bf6 0x2ce2ec85c70872)) (q (w 0x12740598347015d 0x361c26484cf1072 0x1b627e800700da 0x202c0e2857d1cf1) (w 0x1a1c3608499005a 0x14fc2a28811068e 0xadc003806d0a3a 0x1b627e85fb0cba)))))) (q (q (q (q (q (w 0x1b4c01683471355 0x210415b800700da 0x1be2036c8311cd6 0x209c1b68111043e) (w 0x2ce33685530b02 0x2b9c408836302b9 0x170c23884870912 0x2bc5a1851d0166)) (q (w 0x2e9441c880b0922 0x1b4c1f485fb09ee 0x1c15b89ab005a 0x11c42708826815f) (w 0x23846e9836d1016 0x13543b587d5075e 0xb436983e9015e 0x17ec15b80071356))) (q (q (w 0x20dc4188841068e 0x2be020883b00da 0x14180815b05f9 0x183c38640b385f2) (w 0x69c320867b0c22 0xbe400289b90d6e 0x1dac491876912be 0x2bc36c80ac8173)) (q (w 0x1b6020883b00da 0x84c2bd82070b81 0x12445e40ad83e6 0x25d405688bf0196) (w 0x2e92056c8c10a02 0x1224057c8150bf6 0x171c2ec8575199a 0x14743dd40c18b82)))) (q (q (q (w 0x14040f983e90182 0x8fc45e40c18922 0x1d6c02c40c18182 0x22f2064cd110a02) (w 0x22fc06080c9053e 0xc84217802d0cea 0xdf4460884d015a 0xd8c003802d06de)) (q (w 0x30630a8e62815b 0x3260af8e7711c1 0x36e065804910a5 0xc8206fc02f11e5) (w 0x23a406584910c42 0x19c427d84ff11e6 0x1b408a80ad1bbe 0x39633780e18082))) (q (q (w 0x1b341908e3f1181 0x1f3416a827081d3 0x7bc064881e81e3 0x37f407840f390ae) (w 0x326064881f142e 0x394074805901e6 0x215c07086cd0642 0x2b46ef88c106da)) (q (w 0x1b40208115000e 0x38fc0648058815b 0xbb402288e88193 0x215c434881f142e) (w 0x38fc02c82b70192 0x1e52022c7970642 0x2429d88e901d6 0x24e41a38bd509aa))))) (q (q (q (q (w 0x1140e283b50ed6 0xc8471f85fb00b2 0x11646082b70f2e 0x1dac2fd83e909a9) (w 0x23a406583210df2 0x32c190834711e6 0x13ec27f88f311d2 0x2304056806d008a)) (q (w 0xd1c46040458082 0x1c15b89ab0082 0x11401680411182 0x3d403181668193) (w 0xb1c28a8c570d06 0x1dc0be881e81c3 0x7140b68bcf0162 0xc0203bc2b7076a))) (q (q (w 0x1dc07a8725151e 0x13ec07080591436 0xadc1da81c50cd6 0x1cf43aa80df00ef) (w 0x1c40487730ec2 0x272c12f85f681bf 0x19ec308860f04d6 0x1ad435b86310c82)) (q (w 0x19ac17c8005034e 0x39627d826281c3 0x39409281cb10ad 0xed40e280e10aa6) (w 0x24c449187d90ed2 0x1c47e87590eba 0xadc01788f301be 0x319a070c8c1005a)))) (q (q (q (w 0x14541808059058a 0x3a633580f50e4a 0x3ad43418233089d 0xb1c198833d14f2) (w 0x3c615b82f9000a 0x29340788c6700b1 0xed43b5876d13be 0x2c7c0e2865911d2)) (q (w 0x23f407283f709d2 0x13ec19782b7000e 0x3c61358b5c81cb 0x1dcc39e875500ed) (w 0x183c12f80f10f92 0x18c4320867b0c22 0x154c0d386b50d6e 0x23f417c800501ca))) (q (q (w 0x1c19780e90cd6 0x37c01788f301c2 0x133203bc8c1005a 0x129424d80eb0d3e) (w 0x1b3a06fcdc509f6 0x56a070c3f701ce 0xc0401086490146 0x1407a872505fa)) (q (w 0x382010c8fd05f2 0x154c01084e90cb2 0x23a433183e90172 0xbc47984fb01be) (w 0x277c49182ad00b2 0xebc3b4876b1262 0x1c016866b00ee 0x32419088c1056e))))))) (q (q (q (q (q (q (w 0x1b40208115008a 0x2c3734021815a 0x151c0098019003a 0x117462a400b8a92) (w 0x1741fb40458c2a 0x1de15b813480bb 0xadc03b80fd1355 0xc8400386710eb6)) (q (w 0x140402081151ba2 0x5a203bc06d0042 0x1ff40e28761135a 0x19d42fd886f1aea) (w 0xd0426180c30cc2 0x1c280807700b2 0x2b40108dd10642 0x2ac21e407780da))) (q (q (w 0x2ae6e4802c8147 0x1b4010850100ee 0xb444a88bc80ef 0x1643388ddf0eb6) (w 0x8428081151a22 0x2b6020807700da 0x1dc0568dd1118d 0x86020806d0042)) (q (w 0x21340e6837d05b5 0x82c1ed40418aa6 0x361c04f8e4301c6 0x12445f406d8936) (w 0x38d203bc11500da 0x374341875313ee 0x842978007058e 0x3d40928040815b)))) (q (q (q (w 0x326275804189ce 0x286c40a8a170161 0x101c56c81c503c6 0x11fc064852f07f2) (w 0x22fc00380ad00b2 0x2b6010852f0196 0x1e0c3d9812504ed 0x15943cc899d109a)) (q (w 0xfa423f826d1566 0x8429780ad091e 0x22f4056c0cb117e 0x231c338898500ee) (w 0x264082823480ef 0xbe400287610eaa 0x249a04cc221058e 0x22fc24d84010082))) (q (q (w 0x150c2a58049199a 0x147400380ad117a 0x261403b802108fe 0x19c2020c8c70ce2) (w 0x165c34586ab0dc2 0x3a3a03bc0210082 0x16440a8a1703de 0x17ec03083f5174a)) (q (w 0x22fc461800705f2 0x84020807707c6 0x1841768058815b 0x230c00380ad07e6) (w 0x22fc03b80210082 0xb3c45e406187c6 0x840208061015b 0x46c0a04061917e))))) (q (q (q (q (w 0x19643fa800d02d6 0x2f9c075880f05da 0x164056800705f2 0x1a2c45f80611a22) (w 0x22f2030c0210082 0x58c5f680ad85b2 0x2c603080410042 0x25c245862702dd)) (q (w 0x1bec13e800d006e 0x257422080bd08ee 0x126c07584cd05da 0x454010859700da) (w 0x1a2c6888059015a 0x1dc01680210082 0xfda020c0b100c2 0x35a02ec05d023e))) (q (q (w 0x22f40658491066a 0x10427d84ff117e 0xae405a40418042 0x18632e81fb101a) (w 0x259442884070a25 0x2d415c880d142e 0x344402c80611436 0x1aac268859708fe)) (q (w 0x13c0dd40778cba 0xe3c50d8e69003e 0x13e0f88125179e 0x25e3aa87fd19d5) (w 0x13c02c82c705ca 0xf1c0b4832f0186 0x1dc0f882eb024a 0x197401084fb000e)))) (q (q (q (w 0x1d541638682809f 0x1de33589191012 0x101c6b080530de1 0x1dc02c8a1b003e) (w 0x5a402e80c30aa6 0x7c4092838f179e 0x334405140538022 0x1a0c17f83010672)) (q (w 0x20643b087550f86 0x1ff43fb82b1058e 0x317c13f8bef00b2 0x323403683bb0a3a) (w 0x11fc03082d910a6 0xa8c02988590bf6 0x4417c800506c6 0x1c33586ab09f6))) (q (q (w 0x1b2029c65d0042 0x11fc5f788530a3a 0x4427d85fb05b2 0x197405a40778cba) (w 0x14c02782a708fe 0x494677404f8042 0xd4c2358b2e80a7 0x1b424d8381062e)) (q (w 0xae40308853101a 0x14c03b847f05b2 0x13c20e84270802 0x4435480210b2e) (w 0x14d4010404f89f6 0x1c027856510d6 0x7a40b4404f8042 0x7c40928d61179e)))))) (q (q (q (q (q (w 0x379401640538936 0x13e27d804f00c3 0x1474036852f11dd 0x1de35484fb0022) (w 0xdf40e681270b49 0xb46b5885d0cd6 0x194477802500a6 0x164110866500ee)) (q (w 0x13ec027802908fe 0x1c17c80050d52 0x363c12840258042 0x294372819301ea) (w 0x108c2d381a703e2 0x21744a7803f0852 0x1ea43de87c91012 0x157404c80bb0f0e))) (q (q (w 0x164110898508fe 0xa4482823f0cda 0x146f3828711f2 0x94010800705f2) (w 0x363c5d3404f8082 0x10a40d386e50c0a 0x1f7c404894f007e 0xbe400287870f52)) (q (w 0x19b404c40538aba 0x1dc4bd805880ef 0x148c146802d00a6 0x1b6c01080070a3a) (w 0x181433d821680a7 0x253c06d86e503e2 0x28f401f8429034e 0x257c22c8a390fb2)))) (q (q (q (w 0x1ec43da87b7125a 0xbe4002855d085a 0x584140403f8cda 0xb4145867f041a) (w 0x840038359007e 0x36a01fc6db004a 0x154c2af867f1d06 0x1ef4211859f005a)) (q (w 0x14c01f805900ee 0x23bc43a88eb08fe 0x1c02784ff16c2 0x28b201fc0410042) (w 0x2fac2cf881d17a6 0x21e4488877f0f66 0x13e35583e908fe 0x2fac14580811039))) (q (q (w 0x2444027877f005a 0x19402c83590a5e 0xa1c36d80cb07d2 0x94010803f0952) (w 0x3c3fc403f8082 0xcd40dc83d108aa 0x14b42fd83e90e4e 0x13e47a800f88fe)) (q (w 0x8427f802511ce 0x2db47038b6880a7 0x1de167802080cb 0x7140fd8c2b15ad) (w 0x30ac0f18ad68103 0x2662fd84ff1036 0x28e0168a2100c9 0x28c056c55d143d))))) (q (q (q (q (w 0x1dc2fd80810132 0x13fc32e80530a6a 0x10401f847f0022 0x28845b640778042) (w 0x157403c4081805a 0x1cc52740798bf6 0x1e4040881b1856 0x2064197834b0672)) (q (w 0x10417c800511d6 0x1c010847f0022 0x96a039c03f0bf6 0x84167807303e2) (w 0xfc27f865d00a6 0x14e03b80590082 0x840278e5500c1 0x14c6f2404f804a))) (q (q (w 0x31bc01640618082 0x1974010847f00c2 0x5aa039c03f0bf6 0x3401e816f13e2) (w 0xbe417680eb101e 0x884047403d800e 0x239c01e8059058e 0x13c012800700e6)) (q (w 0x14c0108061005a 0x2102012c041007e 0x9441b804902c6 0x157c5ac8826807b) (w 0x85403584290aa6 0x1f5c49c892d1472 0x18b41f687d50fa6 0x202c6108845174a)))) (q (q (q (w 0x20f417c800500ca 0xfe2fd847f1056 0x209c2af81110149 0x253c3168c2103ea) (w 0x248c4968a390fb2 0x1ecc3d887b50f6e 0x11fc336883d00ce 0x1b5401f40418bf6)) (q (w 0x2b4016403f8082 0x11fc2fd8535007e 0x124420865d007a 0x944188007106e) (w 0xb3c420403d8042 0x94010803d0196 0xc401b8086807b 0x6046c384b3013a))) (q (q (w 0x209c6b08585003e 0xa9c610895f126e 0xb413f8bef0fe2 0x203c29a86711bca) (w 0x197423f8831000e 0x20dc24d8b610bf6 0x20e4010883d001e 0x3e0b18025007a)) (q (w 0x249a01fc589062d 0x1694408894d01ea 0x126c28e85430a96 0x129c721812e8083) (w 0x15941be8041013e 0x842cb80070d56 0x106413849b1056 0x1b6c01e8b1d0ce1)))))))) (q (q (q (q (q (q (q (w 0xf601288311082 0x8a027c6db12f5 0x13c02c80239c4a 0xf441b88311082) (w 0x8a027c025001e 0xa94413402385ba 0x167c6398565108a 0x11fc415877f0f66)) (q (w 0x14c1ac891080a7 0x147401180590736 0xf441b83e9009e 0x8400788410db6) (w 0x82007c0251062 0xea011c00f03ae 0xa4021402588fe 0x8c003800f0042))) (q (q (w 0x49442c804c8053 0xee1f4806302d6 0x86c3b7890f05ed 0xacc01d89a50322) (w 0xdbc15b847f07d2 0x5d40bc81168077 0xb3419981c30e22 0x374c2fe825f0836)) (q (w 0x24c44af87d9192a 0x183c3b4876b0ede 0x7944c983b50c22 0x19ac1b7803b11d6) (w 0x16433886cd005a 0x134400382f9000a 0x3c15b802108fe 0xf63cb802c8077)))) (q (q (q (w 0xa400380350075 0xcaa01dc00f0042 0xdbc6d98769056e 0xc5c01680f50aa6) (w 0x35c420080bd124e 0x2d3c036859d0a86 0x454010803b0936 0xa4003800f0752)) (q (w 0x175423e8ae08077 0x97c31886410c5a 0x1f6464a89b9034e 0x1844307895f1246) (w 0x1da43b5876f0bd6 0xbe400283b50d72 0x13e1b7866b056e 0x1c010805383ca))) (q (q (w 0xb1c0e44061801e 0x154c02e80e700b2 0x1c1d4811500c2 0x3c15b80210076) (w 0x10a01dc029007a 0xfa4026403d81d6 0x13c2ae88f511ce 0x79433886cd005a)) (q (w 0x84014803b000e 0x3c01e8043801e 0x231201ec0070042 0x9c5738059065e) (w 0x1b34016836f0002 0x12423f82b70ce2 0xa401d803d0086 0x1c00780210b2e))))) (q (q (q (q (w 0xfa447a804c8003 0x427d802796c2 0xa6010800f000e 0x84014855d00a5) (w 0x2b5a014c007001e 0x363428e85f903ca 0x36c7398a4b1c72 0x16415b847f004a)) (q (w 0x3c1d481150042 0xb4366867f000e 0x13ec27f82870052 0x82012c0230002) (w 0x94003800f006a 0x1c00084fb004e 0x3a000c00f0042 0x8441e8007009a))) (q (q (w 0x96000883707d2 0x84253855300a5 0x1c00783a9022a 0x210401280491072) (w 0x9e01680010046 0x794200803f0081 0x9c2a1854b1022 0x11fc41c800f005a)) (q (w 0x21040128049163a 0x1e5c00080210046 0x21040128049163a 0xf02000c0230002) (w 0x24e42ca83011c92 0x1da43b5893112be 0x19d417c8005075e 0x41c4c4400f86de)))) (q (q (q (w 0x205415c85ee8043 0x1c644af87d90586 0x9fa011c6750e26 0x18ba012c8031272) (w 0x941614027868e 0x10cc45f40258cea 0x389c0128029909a 0x183417c851d0b72)) (q (w 0xd62fd84b0804b 0xee4798075041d 0x332c076835d0e85 0xfe33c801f007b) (w 0x10645f8047118d 0x10e23f80751745 0x53438c80750321 0x11e0ef80f9020e))) (q (q (w 0x30c26783e30085 0x10407c8047020e 0x3e2021c1df0286 0xdea021c0430092) (w 0x27c2f283f50d7a 0x126c18b805f1ac2 0x41c0fe4047801a 0x379401680f9009b)) (q (w 0x10e00080070086 0x13e6b286591c11 0x14f419d834f03d9 0x257c348886f0a52) (w 0x53c38a87131272 0x37940168bff0cea 0x19742fd80831182 0x19b401781070642)))))) (q (q (q (q (q (w 0x10c47e88f300ea 0x400382f9000a 0xfc006804f0186 0xfc3388047005f) (w 0x207c1b688688087 0x3e442b86bb1182 0xdec36a82050142 0x13ac6b0805100ae)) (q (w 0x1c01784d1062e 0x111421c80010286 0x10c32a84c707ea 0x10e338803f001a) (w 0xfc0218407005d 0x19d401388be805f 0x17cc4a58814804f 0x5c201fc66b020e))) (q (q (w 0x10e1b788090ee6 0x159c1a785190165 0x24c449680a519d6 0x1c4c5ff89231272) (w 0xf9c083888b0e2a 0x230c45f807507da 0x11e33582f9000a 0x14e2f286fb0479)) (q (w 0x1766758aa51115 0x3a02fc739117d 0x159c2b5866b056e 0x17a030c1070be6) (w 0x30bc5b3405d80ba 0xd1c031c0471116 0x19e1a388be80cb 0xbbc10d806580ca)))) (q (q (q (w 0x196424d805d065e 0x17c030806280bb 0x1c54445406180ca 0x18e02f85fb09aa) (w 0x1c4498852913cd 0x222c5ff87150e26 0xbe400288c300ea 0xb141a381070cd6)) (q (w 0xcbc033826905de 0xf8c030821b00c6 0x36cc48d884c80c3 0x73c0a4871312be) (w 0x14402b80a100ea 0x357403f855301ea 0x4403081b71ac2 0x1b7c02780c300ba))) (q (q (w 0x165c190802d0ce2 0x1c0008dc71b92 0xfd4218844513a2 0x13c061805d098e) (w 0xb436f803d003e 0x371c6e486710642 0x1c33c802f0b2e 0x1332017c0590002)) (q (w 0x1c5201ec4bb098a 0xd1c023888b00e2 0x1c07680ef00ce 0x165c19080110002) (w 0x15c6ac84ca80af 0xb42d5851d007a 0xf619785470da6 0x132c02bc65918cd))))) (q (q (q (q (w 0x203c00f805d9c8a 0x30c197805c80c3 0x176407801f007a 0x13a031c49b00d1) (w 0xf4061805d001a 0x196425e8e08807b 0x8c445404f801a 0x11b401280510066)) (q (w 0x642dc85b50c1a 0x8e061853f0a8a 0x24a438a804700e1 0x25403a81cf0292) (w 0x30c011846f011a 0x17c083804f1aca 0x3400c81b3080a 0x16d42a2853f0a3a))) (q (q (w 0xc84369802d0b56 0x1c00085470b2e 0x159c0074023807a 0x19ac05785f3056e) (w 0x9f4266400f820e 0x3c05489730126 0x132c1f18031006e 0x7c0768001000e)) (q (w 0x9f2007c44b101e 0x3b468780610df6 0x30b2023c80f003e 0xbe402384670126) (w 0x203c00f8013000e 0xbe40298056808f 0xfa027c655000e 0xe940e7892901f6)))) (q (q (q (w 0x13c23380610df6 0x3c2478655008e 0x17c09f8107004a 0x7c076801300c6) (w 0xbe4407803d0046 0x14740008143000e 0x16e42da85450a7e 0xc84369802d0b56)) (q (w 0x542007c5970a8e 0x41c03a827f154a 0x171401681c5004e 0x183423484610c2a) (w 0x165c1908001000e 0x23404a82028027 0x482011c5c508de 0x9640a865d0bf6))) (q (q (w 0x9415b865d1c1d 0x5fa013c471090e 0x15fc01ec0290086 0xb401380230aa6) (w 0xc840008143000e 0xfe20280130b2e 0x8e402d81bd0745 0x193c2db804508c6)) (q (w 0x1b0c0118329030e 0x101401f88bb0182 0x40a1800705f2 0x1a52011c51d0026) (w 0xec43b589390cba 0x179450581c5015e 0x1d9411e8091008a 0xd8419786fb052a))))))) (q (q (q (q (q (q (w 0xf8c018803705ea 0xca432786530ce6 0x1b0c26584b306c6 0x1c17c869d0182) (w 0x4c2cb83210022 0x4e407801f01da 0x7e40a84830049 0x7c15b865d0d0d)) (q (w 0x841a38928803f 0x71400f81f70052 0x4c01680270b8a 0x165c1908001000e) (w 0x15fc01e802c8027 0x8c00985530afa 0x14fc28e8001000e 0x165c2a383210a8a))) (q (q (w 0x10aa007c00f101e 0x251c00740138032 0x151429f880f0026 0x3e4479400f9792) (w 0x7e21988568033 0x7c2ae8a5d1341 0x6fc05480210032 0xf0c734843b027e)) (q (w 0x9e400683c50776 0xbc42a8858f0fea 0x126c25e87431c12 0xbe432c848f093a) (w 0x19ac00d851d0286 0x13400040218dea 0xac5684023800e 0x207c04e84cd0916)))) (q (q (q (w 0x1c74445806f0186 0x8c00f827f0ffa 0x6c0008007020e 0x379401680111bce) (w 0xfe4096881e803f 0xc41e2897d044e 0xbcc245850b07c6 0x27405b850d099a)) (q (w 0x35843e680ed0072 0x8400f80190022 0x1c37a8671101e 0x1fdc51c800100ea) (w 0x14746f3801b04fe 0x966f2802d001e 0xc0406182c50381 0x71c1be80ff0292))) (q (q (w 0x1d8438e802510ae 0x147403a827f0ffa 0x203c010866b0036 0x379c6f28671005a) (w 0x3e40038001001e 0x203c37a8021003e 0x379c6f28671005a 0x3c28e8001000e)) (q (w 0x41c2ab8040803f 0x860a180f909a2 0x8446080350641 0x1c4a010c001000e) (w 0x1d446081491b66 0xcc06181cf01f2 0x4ec00680511aca 0x117c2358589040a))))) (q (q (q (q (w 0xc5c07a802d0aa6 0x126c2008927017a 0x150c2a580190026 0x50c40780210092) (w 0x400f800f0a3a 0x164017800705f2 0x3e06980cc801b 0x2aec119847500f5)) (q (w 0x1e0c0a78b6319aa 0x1e743cc871d0e7a 0x1d41f482f9000a 0x3c460401f856e) (w 0x3e4007c8e911fa 0x34000800709a2 0xb3c0ff402180b2 0x7ac0d240258196))) (q (q (w 0x41c03a8025117a 0x6541f48002804b 0x9447488fd1182 0x400380210032) (w 0x2d0a001c00d00b2 0x1b9413a88c31b42 0x31c10783fb07fa 0x140ca83e901aa)) (q (w 0x4248807505f2 0x86065800703fe 0x1c00081070105 0x8cc11880c4804b) (w 0x140ee8d911646 0x9e475810705f2 0xd8c1b78d210059 0x19b405285530166)))) (q (q (q (w 0x34ac0008007020e 0x24c44968b03107e 0x1c4c38c89230053 0xc84013888b0e2a) (w 0x22f447582b7004a 0x400680750042 0x860018597000e 0x1b4c157800b1ab5)) (q (w 0x114403d402b8af2 0x1f6420b8153033a 0x1dbc1198a390e2e 0x141da8d4b0eda) (w 0xbe15b807505f2 0x7141da89cf0edd 0xadc2de85c108e2 0xce28e80348063))) (q (q (w 0x401580150062 0xd8c2bc86d30486 0x1b4c0088579137e 0x11c40e2802e8057) (w 0x4a017c5bd0b82 0x73c2e38489003a 0x15c405c8a69038a 0xdbc01785530af6)) (q (w 0x15dc15b866307d2 0x7a009c36f005e 0x123c27684af01ea 0x2c22984010aee) (w 0x1b6415780130a3a 0x165c0038d690642 0xb433183e90002 0x152401980148017)))))) (q (q (q (q (q (w 0x2c05340138002 0x4c37e400b8002 0x214c2a9825303ee 0x3d407f81a70ab6) (w 0x2934654808500aa 0x1da43b6893112be 0xbe40028a691a96 0xdbc335800100ea)) (q (w 0x77415b88eb000e 0x59453440138002 0x1ffc35181c50bf2 0x9cc19086d91496) (w 0x8bc38f860d0c32 0x194427680f5017e 0x4c22984010aee 0x19ac2cb80110002))) (q (q (w 0x4e15b800706de 0x3fc22b86ff0111 0x21404d86e3034e 0x1c146548d2b00aa) (w 0x8c4498895f149a 0x1da43b6876f0466 0x79c24185e91a96 0x23ac15b80131036)) (q (w 0xb4335836f0016 0x1403a80a70056 0x2e00382f90002 0x1e1c38e80d302a5) (w 0x1d440a81db1c5a 0x17ec44140138002 0x1ffc1308ccc802b 0x165c4638977055e)))) (q (q (q (w 0x75438a85f0803b 0x15ec00e853b09b6 0x1d406981c7109a 0x4c0e286630002) (w 0x2c4c0a38152803b 0x1438a877f02a2 0x335200fc07505f2 0x25dc3c185c708e2)) (q (w 0x54c26d851d0e32 0x1d42cb80d318e2 0xae4ce86630002 0x2e8c11185dd002d) (w 0x3fc5d884b50a72 0x7dc42680d318e2 0x7400f899d0056 0x22fc03a86630026))) (q (q (w 0x2c46188bd07d2 0x164000800d0042 0x23a2001c003000e 0xbec190800b8576) (w 0x19c436f8de70002 0xec2cd80148027 0x12445ff80d5018e 0x23f403a819507d2)) (q (w 0x8c17c800511d2 0x1b7c00982870032 0x379c6f28671005a 0x16400080070006) (w 0x3c0034003801a 0x3600184f70002 0x3400083270095 0x41c38a8568801f))))) (q (q (q (q (w 0x403a800711ce 0x1c4c01487188027 0x9419080271116 0x1d40098923056e) (w 0x400388e711d6 0x36006800f117a 0xc0405986490bad 0x13cc02488f2801f)) (q (w 0x4e001800d09fa 0x23cc08380831181 0xc00684fd09e6 0x4c19080070002) (w 0xae40ed8634801b 0x24c46b1800e8027 0xa9c15889230012 0x2bb431a87150e26))) (q (q (w 0x207c1528857038e 0x19b447e80110026 0x1d4003866f020e 0x6c32e80010006) (w 0x2600680590092 0x154c36485e10685 0x24b400780a506c6 0x1c4c01689231262)) (q (w 0x71c576818d0e2a 0x41c33680590022 0x1d400380030cde 0x1c62009c65d0002) (w 0x120c15c806f11ae 0x4c42b82a5103e 0x17ec0048223043a 0x4433780490036)))) (q (q (q (w 0x41c02c800d11fa 0x2600180070002 0x33c00ac71d1115 0x19b400780b30f92) (w 0x24281400f820e 0xc000814309a2 0x5e15d89768013 0x2447984f30015)) (q (w 0x215a005c0010006 0x71c04583cf18d2 0xc841ac831b038a 0x399400b80750016) (w 0xea4000814307d2 0x23a402c800d0022 0xc00488f309e6 0xac410e8d008013))) (q (q (w 0xb41fc8be88017 0x33ac14d8299082e 0x206c1978ad10906 0xc845b483cd0796) (w 0x1b7c03a801117ca 0x2427e800d00b2 0x4a00bc0010006 0x8044298c2b1a56)) (q (w 0x3c1b1801703f2 0x24c458187830016 0x1c5438987191272 0xc8432e8001000e) (w 0x164475801117ca 0xc00484fd001a 0x2bb40378d968017 0xc27e80750016))))))))) (q (q (q (q (w 0x2400680590dbe 0x2e0038001020e 0x34c54380150f39 0x4003800b0922) (w 0x340088be50642 0x29c001800900b2 0x340048b8509fa 0x2004c0030002)) (q (w 0x2e02c800901f2 0x1c0838af31529 0x12400d853503be 0x50c00584d10a06) (w 0x242cb80030002 0x124020400d80b2 0x3c2aa8a28801f 0x11fc57e8313086a))) (q (q (w 0x50c28182f9000a 0x1d426f85970006 0x1dc438c87d90f06 0x2c9438e87bd0e36) (w 0x1c000810703be 0x407c8009001a 0x2a001c00900b2 0x362001c00309a2)) (q (w 0x1c163850903be 0xc16e8b1700ea 0x1a22002c0010286 0x13f403e4009867e) (w 0xb7458b800511e6 0x1600180010286 0x77c03a82dd0271 0x40018007058e)))) (q (q (q (w 0x13cc27b88e90017 0x4001810d000a 0xdbc00440058ce2 0x144bb86cd005a) (w 0x400386650016 0x94a002c68b0006 0x156c36f82610c96 0x239c429881b09ee)) (q (w 0x77408688bd11d2 0x54c07a80ff038a 0x1c6c0688245029e 0x2c190870f0ea6) (w 0x1c00182c7000a 0x2600080750002 0x1c16380970e1d 0x2ac001834d0002))) (q (q (w 0xf8c28e809e801b 0xd342fd86970e92 0x1d543fe8751179a 0xb1c00283210e1e) (w 0x23cc00080070006 0x141908009001a 0x13f427988f2801b 0x260058009001a)) (q (w 0xc82005cd110005 0xc163800b0fc6 0x40048107000a 0xe) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h20 h28 h36 h44 h50 h56 h64 h78 h92 h115 h116 h122 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1561419 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,Z823,(R u115 Z1808 115),(R u56 Z2767 56)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4006,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u85 Z1112 85),(R u36 Z2029 36),(R u121 Z3137 121)⟩,⟨⟨Z519,Z4139,Z519,Z519⟩,(R Z1364 u28 28),(R u124 Z2268 124),Z3385⟩,⟨(R (R Z665 u69 69) u78 78),Z1577,Z2418,Z3654⟩⟩,⟨⟨⟨Z35,Z3913,Z35,Z35⟩,(R u50 (R u20 Z898 20) 50),(R u101 Z1891 101),(R u56 Z2869 56)⟩,⟨⟨Z401,Z4048,Z401,Z401⟩,(R u85 Z1169 85),(R u121 Z2102 121),(R Z3205 u122 122)⟩,⟨Z543,(R u85 Z1481 85),Z2332,Z3458⟩,⟨Z748,Z1599,(R Z2457 u44 44),Z3718⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3938,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u20 Z995 20),(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨⟨Z455,Z4070,Z455,Z455⟩,(R (R Z1230 u84 84) u120 120),Z2154,Z3257⟩,⟨Z564,Z1513,Z2358,Z3521⟩,⟨Z774,Z1646,Z2484,Z3776⟩⟩,⟨⟨⟨Z139,Z3983,Z139,Z139⟩,(R u85 Z1069 85),(R u101 Z1987 101),(R u57 Z2953 57)⟩,⟨⟨Z488,Z4100,Z488,Z488⟩,(R Z1309 u28 28),Z2196,(R Z3314 u120 120)⟩,⟨Z604,(R Z1550 u78 78),Z2390,Z3579⟩,⟨(R u14 Z791 14),(R u101 (R u65 Z1704 65) 101),(R u116 (R u115 Z2627 115) 116),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,Z830,(R Z1813 u100 100),(R u50 Z2771 50)⟩,⟨⟨(R Z326 u5 5),Z4014,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1133 21),Z2052,Z3155⟩,⟨⟨Z524,Z4160,Z524,Z524⟩,Z1384,Z2299,Z3401⟩,⟨(R Z670 u69 69),Z1584,Z2426,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3920,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z930 u84 84),(R u101 Z1896 101),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z405,Z4052,Z405,Z405⟩,(R u20 Z1187 20),Z2117,(R Z3210 u122 122)⟩,⟨Z547,(R u85 Z1488 85),(R u14 Z2339 14),Z3467⟩,⟨Z754,Z1606,(R (R Z2461 u44 44) u64 64),Z3724⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3964,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R u20 Z1012 20) u52 52),(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨⟨(R u14 Z465 14),Z4078,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u57 Z1242 57),(R Z2166 u122 122),(R Z3262 u123 123)⟩,⟨(R Z586 u28 28),(R u14 Z1517 14),Z2369,Z3531⟩,⟨(R u14 Z779 14),(R Z1654 u92 92),Z2488,Z3783⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z3987,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,(R u21 Z1081 21),(R u101 Z1998 101),(R u57 Z3011 57)⟩,⟨⟨Z500,Z4115,Z500,Z500⟩,Z1313,(R Z2219 u123 123),Z3323⟩,⟨(R Z614 u92 92),Z1557,Z2398,Z3614⟩,⟨Z795,(R u50 (R u36 Z1726 36) 50),(R u37 (R u21 Z2710 21) 37),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3899,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z849 1) 21),(R (R u36 Z1840 36) u44 44),(R u56 Z2815 56)⟩,⟨⟨Z335,Z4035,Z335,Z335⟩,(R u21 Z1143 21),(R u57 Z2067 57),(R Z3179 u64 64)⟩,⟨Z531,(R (R Z1392 u92 92) u123 123),(R u101 Z2311 101),Z3430⟩,⟨(R u14 Z684 14),Z1588,Z2430,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3925,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z941 20),Z1905,(R u57 Z2915 57)⟩,⟨⟨Z429,Z4059,Z429,Z429⟩,(R u56 (R u20 Z1195 20) 56),(R Z2139 u44 44),(R Z3232 u64 64)⟩,⟨Z554,Z1501,Z2343,Z3506⟩,⟨Z762,(R (R Z1629 u28 28) u64 64),Z2472,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3968,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1044 21),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨(R u14 Z471 14),Z4084,(R u14 Z471 14),(R u14 Z471 14)⟩,(R u121 Z1265 121),Z2170,Z3294⟩,⟨(R (R Z590 u28 28) u44 44),Z1527,(R Z2379 u78 78),Z3568⟩,⟨Z783,Z1659,(R u50 Z2560 50),Z3825⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3991,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1104 85),Z2011,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R Z507 u78 78),Z4123,(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R Z1337 u92 92) u122 122),Z2250,Z3328⟩,⟨Z618,Z1561,Z2409,Z3618⟩,⟨Z809,(R u50 Z1732 50),(R u101 (R u85 Z2736 85) 101),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3905,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u115 Z2851 115)⟩,⟨⟨Z359,Z4040,Z359,Z359⟩,(R u85 Z1159 85),(R u57 Z2080 57),Z3183⟩,⟨Z538,(R u21 Z1452 21),(R u101 Z2322 101),Z3436⟩,⟨Z724,Z1595,Z2437,Z3712⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3930,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u115 Z981 115),(R u101 Z1932 101),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z446 65),Z4065,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u56 (R u20 Z1201 20) 56),(R Z2143 u44 44),(R Z3236 u64 64)⟩,⟨Z558,Z1507,(R u14 Z2347 14),Z3512⟩,⟨Z768,Z1634,Z2477,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3975,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),(R u37 Z1974 37),(R u121 Z2944 121)⟩,⟨⟨(R u14 Z476 14),Z4092,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u121 Z1277 121),(R Z2192 u44 44),(R u124 Z3302 124)⟩,⟨Z596,Z1539,Z2386,Z3574⟩,⟨Z787,(R u37 (R u1 Z1678 1) 37),(R u50 Z2566 50),Z3829⟩⟩,⟨⟨⟨Z178,Z3998,Z178,Z178⟩,(R u85 Z1108 85),(R u36 Z2022 36),(R u57 Z3112 57)⟩,⟨⟨Z515,Z4131,Z515,Z515⟩,Z1341,Z2256,Z3337⟩,⟨(R u14 Z624 14),Z1569,Z2414,Z3645⟩,⟨Z813,Z1765,Z2753,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3882,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z824 u78 78),Z1809,(R u56 Z2768 56)⟩,⟨⟨Z305,Z4007,Z305,Z305⟩,Z1129,(R u56 (R u36 Z2030 36) 56),(R u121 Z3138 121)⟩,⟨⟨Z520,Z4140,Z520,Z520⟩,(R Z1365 u28 28),(R Z2271 u100 100),Z3388⟩,⟨(R (R Z666 u69 69) u78 78),Z1580,Z2420,Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3916,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u50 (R u20 Z899 20) 50),(R u101 Z1892 101),(R u56 Z2875 56)⟩,⟨⟨Z402,Z4049,Z402,Z402⟩,(R u85 Z1170 85),(R u121 Z2106 121),(R Z3206 u122 122)⟩,⟨Z544,(R u85 Z1482 85),(R u14 Z2333 14),Z3460⟩,⟨Z749,Z1600,(R (R Z2458 u44 44) u64 64),Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3939,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u20 Z1001 20),(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨⟨Z459,Z4073,Z459,Z459⟩,(R (R Z1231 u84 84) u120 120),Z2156,(R Z3258 u123 123)⟩,⟨Z565,(R u14 Z1514 14),Z2361,Z3522⟩,⟨Z775,Z1647,Z2485,Z3778⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,(R u85 Z1073 85),(R u101 Z1988 101),(R u57 (R u50 Z2954 50) 57)⟩,⟨⟨Z489,Z4101,Z489,Z489⟩,(R Z1310 u28 28),Z2203,Z3319⟩,⟨Z606,Z1553,Z2391,Z3591⟩,⟨(R u14 Z792 14),Z1712,(R u116 (R u115 Z2630 115) 116),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z836 1) 21),(R u36 Z1825 36),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z331,Z4015,Z331,Z331⟩,(R u21 Z1140 21),(R (R Z2058 u100 100) u120 120),Z3158⟩,⟨⟨Z525,Z4161,Z525,Z525⟩,(R (R Z1389 u92 92) u123 123),(R u101 Z2304 101),Z3424⟩,⟨(R u14 Z678 14),Z1585,Z2427,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3921,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z932 u84 84) u114 114),(R u101 Z1898 101),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4054,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u56 (R u20 Z1189 20) 56),Z2135,Z3211⟩,⟨Z548,(R u85 Z1490 85),Z2340,Z3500⟩,⟨Z756,Z1609,Z2464,Z3733⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3965,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),Z1958,(R u57 Z2928 57)⟩,⟨⟨(R u14 Z466 14),Z4081,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u57 Z1245 57),(R Z2167 u122 122),(R Z3263 u123 123)⟩,⟨(R Z587 u44 44),Z1518,Z2372,Z3563⟩,⟨(R u14 Z780 14),(R Z1655 u92 92),(R u50 Z2547 50),Z3820⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3988,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u21 Z1085 21),(R u101 Z1999 101),(R u57 Z3012 57)⟩,⟨⟨Z501,Z4118,Z501,Z501⟩,(R Z1314 u28 28),(R Z2220 u123 123),Z3325⟩,⟨(R Z615 u92 92),Z1558,Z2399,Z3615⟩,⟨Z796,(R u36 Z1727 36),(R u37 (R u21 Z2716 21) 37),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z862 65) 85),(R (R u36 Z1841 36) u52 52),(R Z2832 u51 51)⟩,⟨⟨Z336,Z4036,Z336,Z336⟩,(R u85 Z1156 85),(R u57 Z2070 57),(R Z3180 u64 64)⟩,⟨Z532,(R Z1393 u123 123),(R u101 Z2313 101),Z3432⟩,⟨(R u14 Z687 14),Z1589,Z2432,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3926,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z944 20),(R u37 Z1907 37),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z434 65),Z4060,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u56 Z1197 56),(R Z2140 u44 44),(R Z3233 u64 64)⟩,⟨Z555,(R u14 Z1503 14),(R u14 Z2344 14),Z3508⟩,⟨Z763,(R Z1630 u64 64),Z2474,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3970,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨⟨(R u14 Z472 14),Z4085,(R u14 Z472 14),(R u14 Z472 14)⟩,(R u121 Z1268 121),Z2188,(R u124 Z3296 124)⟩,⟨(R (R Z591 u28 28) u44 44),Z1530,Z2382,Z3569⟩,⟨Z784,(R u37 (R u1 Z1666 1) 37),(R (R u50 Z2562 50) u52 52),Z3826⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3995,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R u85 Z1105 85),(R u36 Z2016 36),Z3105⟩,⟨⟨(R Z510 u78 78),Z4124,(R Z510 u78 78),(R Z510 u78 78)⟩,(R (R Z1338 u92 92) u122 122),(R u124 Z2252 124),Z3331⟩,⟨(R u14 Z619 14),Z1562,Z2411,Z3619⟩,⟨Z810,Z1756,(R u101 (R u85 Z2742 85) 101),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3907,(R u65 Z31 65),(R u65 Z31 65)⟩,Z883,(R u37 (R Z1888 u5 5) 37),(R Z2856 u120 120)⟩,⟨⟨Z378,Z4041,Z378,Z378⟩,(R u85 Z1166 85),(R u121 Z2093 121),(R Z3184 u64 64)⟩,⟨Z539,Z1470,Z2325,Z3437⟩,⟨Z730,Z1596,Z2439,Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3931,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u115 Z982 115),(R u101 Z1933 101),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z447 65),Z4066,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u56 Z1202 56),Z2148,Z3240⟩,⟨Z559,(R u14 Z1510 14),(R u14 Z2348 14),Z3514⟩,⟨Z771,Z1636,Z2478,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3976,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1064 85),Z1983,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u14 Z477 14),Z4093,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1282,(R Z2193 u44 44),(R u124 Z3303 124)⟩,⟨Z598,Z1541,Z2387,Z3575⟩,⟨(R u14 Z788 14),(R u101 (R u65 Z1692 65) 101),(R (R u50 Z2567 50) u52 52),Z3830⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3999,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u85 Z1109 85),(R u56 (R u36 Z2023 36) 56),(R u57 Z3117 57)⟩,⟨⟨Z516,Z4132,Z516,Z516⟩,Z1358,(R u124 Z2259 124),Z3339⟩,⟨(R u14 Z625 14),Z1571,Z2415,Z3651⟩,⟨Z820,(R u36 Z1770 36),(R u56 (R u50 Z2764 50) 56),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z826 u78 78),(R u115 Z1810 115),(R u56 Z2769 56)⟩,⟨⟨Z308,Z4008,Z308,Z308⟩,(R u21 Z1130 21),(R u56 Z2031 56),(R u121 Z3143 121)⟩,⟨⟨Z521,Z4158,Z521,Z521⟩,(R Z1366 u28 28),(R u37 Z2287 37),Z3395⟩,⟨(R (R Z668 u69 69) u78 78),Z1582,Z2421,Z3658⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3917,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z901 50),(R u101 Z1894 101),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z403,Z4050,Z403,Z403⟩,Z1180,(R u121 Z2109 121),(R Z3207 u122 122)⟩,⟨Z545,(R u85 Z1484 85),Z2335,Z3463⟩,⟨Z751,Z1601,(R Z2459 u64 64),Z3721⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3961,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u20 Z1010 20) u28 28),(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨(R u14 Z460 14),Z4074,(R u14 Z460 14),(R u14 Z460 14)⟩,Z1235,Z2161,(R Z3259 u123 123)⟩,⟨Z566,Z1515,Z2366,Z3524⟩,⟨Z777,Z1648,Z2486,Z3780⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3985,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),(R u57 (R u50 Z2955 50) 57)⟩,⟨⟨Z495,Z4102,Z495,Z495⟩,(R Z1311 u28 28),Z2214,Z3321⟩,⟨(R Z612 u92 92),Z1554,Z2392,Z3610⟩,⟨(R u14 Z793 14),(R u36 Z1723 36),(R (R u115 Z2646 115) u123 123),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3897,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z842 1) 21),(R u36 Z1831 36),Z2806⟩,⟨⟨Z333,Z4016,Z333,Z333⟩,(R u21 Z1141 21),(R (R Z2060 u100 100) u120 120),Z3167⟩,⟨⟨Z528,Z4167,Z528,Z528⟩,(R (R Z1390 u92 92) u123 123),(R u101 Z2307 101),Z3427⟩,⟨(R u14 Z681 14),Z1586,Z2428,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3923,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z933 u84 84) u114 114),(R u101 Z1901 101),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4055,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u56 Z1191 56),Z2136,Z3226⟩,⟨Z550,(R u85 Z1493 85),Z2341,Z3501⟩,⟨Z757,(R Z1627 u28 28),Z2468,Z3752⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3966,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R u37 Z1959 37),(R u57 Z2929 57)⟩,⟨⟨Z469,Z4082,Z469,Z469⟩,(R u57 Z1248 57),(R Z2168 u122 122),(R u124 Z3291 124)⟩,⟨(R (R Z588 u28 28) u44 44),(R u14 Z1519 14),Z2376,Z3564⟩,⟨(R u14 Z781 14),(R Z1657 u92 92),(R u50 Z2551 50),Z3823⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3989,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,Z1102,(R u101 Z2000 101),(R u57 Z3015 57)⟩,⟨⟨Z505,Z4119,Z505,Z505⟩,Z1319,(R Z2221 u123 123),Z3326⟩,⟨(R Z616 u92 92),Z1559,Z2401,Z3616⟩,⟨Z797,(R u50 (R u36 Z1728 36) 50),(R u37 (R u21 Z2719 21) 37),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u115 Z2849 115)⟩,⟨⟨Z344,Z4037,Z344,Z344⟩,(R u85 Z1157 85),(R u57 Z2074 57),(R Z3181 u64 64)⟩,⟨Z533,Z1447,(R u101 Z2317 101),Z3433⟩,⟨(R u14 Z690 14),Z1591,Z2434,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3927,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z962 u51 51),(R u37 Z1910 37),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z437 65),Z4063,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u20 Z1199 20),(R Z2141 u44 44),(R Z3234 u64 64)⟩,⟨Z556,Z1504,(R u14 Z2345 14),Z3509⟩,⟨Z764,(R (R Z1631 u28 28) u64 64),Z2475,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3971,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨⟨Z474,Z4086,Z474,Z474⟩,(R u121 Z1271 121),Z2190,(R u124 Z3297 124)⟩,⟨Z592,Z1533,Z2383,Z3570⟩,⟨Z785,(R u37 (R u1 Z1672 1) 37),(R (R u50 Z2563 50) u52 52),Z3827⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3996,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,(R u85 Z1106 85),(R u56 (R u36 Z2017 36) 56),(R u57 Z3106 57)⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,(R Z1339 u122 122),Z2253,Z3333⟩,⟨(R u14 Z621 14),Z1563,Z2412,Z3620⟩,⟨Z811,(R (R Z1761 u100 100) u114 114),(R u101 (R u85 Z2745 85) 101),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u50 (R u20 Z896 20) 50),(R u101 Z1889 101),(R u56 Z2862 56)⟩,⟨⟨Z396,Z4044,Z396,Z396⟩,(R u85 Z1167 85),(R u121 Z2096 121),Z3188⟩,⟨Z541,(R u85 Z1475 85),Z2329,Z3439⟩,⟨Z743,Z1597,Z2450,Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3934,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z983 u84 84),(R u101 Z1934 101),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z449 65),Z4068,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1216,Z2150,Z3245⟩,⟨Z560,Z1511,(R u14 Z2349 14),Z3515⟩,⟨Z772,Z1641,Z2482,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3979,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),(R u101 Z1985 101),(R u57 (R u50 Z2951 50) 57)⟩,⟨⟨(R u14 Z478 14),Z4094,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1288,(R Z2194 u44 44),Z3306⟩,⟨Z600,Z1544,Z2388,Z3577⟩,⟨(R u14 Z789 14),(R u101 (R u65 Z1698 65) 101),(R u116 (R u115 Z2623 115) 116),Z3831⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4000,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u85 Z1110 85),(R u56 Z2025 56),(R u57 Z3118 57)⟩,⟨⟨Z517,Z4135,Z517,Z517⟩,(R Z1362 u28 28),(R u124 Z2261 124),Z3341⟩,⟨Z656,Z1572,Z2416,Z3652⟩,⟨Z821,(R u36 Z1774 36),(R u56 (R u50 Z2765 50) 56),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z827 u78 78),(R u115 Z1811 115),(R u50 Z2770 50)⟩,⟨⟨(R Z323 u5 5),Z4013,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1131 21),Z2046,(R u121 Z3144 121)⟩,⟨⟨Z522,Z4159,Z522,Z522⟩,Z1378,(R u37 Z2291 37),Z3399⟩,⟨(R (R Z669 u69 69) u78 78),Z1583,Z2425,Z3660⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3919,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z903 50),(R u101 Z1895 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z404,Z4051,Z404,Z404⟩,Z1182,Z2112,(R Z3209 u122 122)⟩,⟨Z546,(R u85 Z1487 85),(R u14 Z2336 14),Z3465⟩,⟨Z753,Z1603,(R (R Z2460 u44 44) u64 64),Z3722⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3962,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨⟨Z463,Z4077,Z463,Z463⟩,(R u57 Z1239 57),(R Z2164 u122 122),(R Z3260 u123 123)⟩,⟨Z567,(R u14 Z1516 14),Z2367,Z3525⟩,⟨(R u14 Z778 14),(R Z1653 u92 92),Z2487,Z3782⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3986,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1076,(R u101 Z1997 101),(R u57 Z2956 57)⟩,⟨⟨Z499,Z4114,Z499,Z499⟩,(R Z1312 u28 28),(R Z2217 u123 123),Z3322⟩,⟨Z613,Z1556,Z2394,Z3613⟩,⟨Z794,(R u50 (R u36 Z1724 36) 50),Z2700,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3898,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z847 1) 21),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u56 Z2814 56)⟩,⟨⟨Z334,Z4034,Z334,Z334⟩,(R u21 Z1142 21),Z2064,Z3178⟩,⟨Z530,(R (R Z1391 u92 92) u123 123),(R u101 Z2310 101),Z3428⟩,⟨(R u14 Z683 14),Z1587,Z2429,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3924,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,(R u101 (R Z1904 u69 69) 101),(R u57 Z2914 57)⟩,⟨⟨(R u1 Z417 1),Z4056,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u20 Z1193 20),(R Z2138 u44 44),Z3231⟩,⟨Z551,Z1500,(R u14 Z2342 14),Z3505⟩,⟨Z760,(R (R Z1628 u28 28) u64 64),Z2471,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3967,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R u37 Z1961 37),(R u121 Z2939 121)⟩,⟨⟨(R u14 Z470 14),Z4083,(R u14 Z470 14),(R u14 Z470 14)⟩,(R u57 Z1251 57),(R Z2169 u122 122),Z3293⟩,⟨(R (R Z589 u28 28) u44 44),(R u14 Z1520 14),(R Z2377 u78 78),Z3566⟩,⟨Z782,(R Z1658 u92 92),(R u50 Z2558 50),Z3824⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3990,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u85 Z1103 85),Z2009,(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨(R Z506 u78 78),Z4122,(R Z506 u78 78),(R Z506 u78 78)⟩,(R (R Z1336 u92 92) u122 122),(R Z2222 u123 123),Z3327⟩,⟨(R Z617 u92 92),Z1560,Z2404,Z3617⟩,⟨Z808,(R u50 Z1729 50),(R u37 (R u21 Z2720 21) 37),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3904,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z873 65) 85),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u115 Z2850 115)⟩,⟨⟨(R Z352 u69 69),Z4039,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1158 85),(R u57 Z2076 57),(R Z3182 u64 64)⟩,⟨Z534,(R u21 Z1449 21),(R u101 Z2320 101),Z3434⟩,⟨(R u14 Z694 14),Z1592,Z2435,Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3929,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u115 Z980 115),(R u37 Z1911 37),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z443 65),Z4064,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u56 (R u20 Z1200 20) 56),Z2142,(R Z3235 u64 64)⟩,⟨Z557,(R u14 Z1506 14),Z2346,Z3510⟩,⟨Z767,(R (R Z1632 u28 28) u64 64),Z2476,Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3972,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1061 85),(R u37 Z1973 37),(R u121 Z2943 121)⟩,⟨⟨Z475,Z4091,Z475,Z475⟩,(R u121 Z1274 121),(R Z2191 u44 44),Z3300⟩,⟨Z595,Z1537,Z2385,Z3572⟩,⟨Z786,(R u37 (R u1 Z1677 1) 37),(R (R u50 Z2565 50) u52 52),Z3828⟩⟩,⟨⟨⟨Z172,Z3997,Z172,Z172⟩,(R u85 Z1107 85),(R u56 Z2019 56),(R u57 Z3111 57)⟩,⟨⟨Z513,Z4128,Z513,Z513⟩,(R (R Z1340 u92 92) u122 122),(R u124 Z2255 124),Z3335⟩,⟨(R u14 Z622 14),Z1566,Z2413,Z3644⟩,⟨Z812,(R (R Z1762 u100 100) u114 114),(R u101 (R u85 Z2746 85) 101),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u20 Z897 20),(R u101 Z1890 101),(R u56 Z2863 56)⟩,⟨⟨Z400,Z4045,Z400,Z400⟩,(R u85 Z1168 85),(R u121 Z2100 121),Z3200⟩,⟨Z542,(R u85 Z1478 85),Z2330,Z3454⟩,⟨Z747,Z1598,(R (R Z2456 u44 44) u64 64),Z3716⟩⟩,⟨⟨⟨Z88,Z3935,Z88,Z88⟩,(R u20 Z992 20),(R u101 Z1935 101),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z450 65),Z4069,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,Z2152,Z3247⟩,⟨Z562,(R u14 Z1512 14),Z2356,Z3519⟩,⟨Z773,Z1642,Z2483,Z3775⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3980,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),(R u101 Z1986 101),(R u57 Z2952 57)⟩,⟨⟨Z479,Z4099,Z479,Z479⟩,Z1305,(R Z2195 u44 44),(R u124 Z3309 124)⟩,⟨Z602,(R Z1547 u78 78),Z2389,Z3578⟩,⟨(R u14 Z790 14),(R u101 (R u65 Z1703 65) 101),(R u116 (R u115 Z2626 115) 116),Z3832⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4005,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u85 Z1111 85),(R u56 (R u36 Z2028 36) 56),(R u121 Z3132 121)⟩,⟨⟨Z518,Z4136,Z518,Z518⟩,(R Z1363 u28 28),(R u124 Z2265 124),Z3384⟩,⟨Z657,Z1573,Z2417,Z3653⟩,⟨Z822,(R Z1791 u51 51),(R u56 (R u50 Z2766 50) 56),Z3880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
