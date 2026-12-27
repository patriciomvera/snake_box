import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2717196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (lf 123705863938193) (lf 1597507) (lf 1925347)) (node (node (lf 1155085) (lf 125354526933016) (lf 1155085) (lf 1155085)) (lf 1925307) (lf 100344827939109294114897932) (lf 9445818464107209818288)) (node (node (lf 86321931657363) (lf 15302197348) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 188022327394326) (lf 3162371)) (node (node (lf 120409073885339) (lf 16913031292) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021021) (lf 193520556818524) (lf 3359031))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (lf 99517413531813) (lf 1630279) (lf 139104127590573)) (node (node (lf 9961593105863934074886) (lf 117658213859356) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12684992653) (lf 100949364644900102929432590) (lf 25233924200)) (node (node (lf 6641530511650192507012) (lf 12080472116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103366241173652) (lf 14698569883) (lf 3326223)) (node (node (lf 10478164998020038606860) (lf 131956428636256) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 69823350956091) (lf 130307497435301) (lf 3227973))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (lf 10847144912192639614982) (lf 1035945575395639430) (lf 110621361574202983892762670)) (node (node (lf 10035389073414974177288) (lf 123155906297886) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12819243183) (lf 6510223437) (lf 140754468946108)) (node (node (lf 100615582834835) (lf 12214796342) (lf 100615582834835) (lf 100615582834835)) (lf 855784546461073558) (lf 69825498701911) (lf 3391773)) (node (node (lf 10551960965571011592206) (lf 139653412798566) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 106115691372719) (lf 131407277777095) (lf 3490125))) (node (node (node (lf 1677795335) (lf 15771762704) (lf 1677795335) (lf 1677795335)) (lf 97318121808009) (lf 1695949) (lf 62129856716849)) (node (node (lf 14161191059) (lf 15033172003) (lf 14161191059) (lf 14161191059)) (lf 11215908654132681342992) (lf 1080978823360118928) (lf 1153061708313116862)) (node (node (lf 13745439023113) (lf 14362894422) (lf 13745439023113) (lf 13745439023113)) (lf 68723839311931) (lf 123710025097375) (lf 3260715)) (node (lf 8191210140627843104918) (lf 1581121) (lf 7584161893) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3260783) (lf 1204357) (lf 1204357)) (lf 123708011454609) (lf 1630403) (lf 62129722662989)) (node (node (lf 112709673787525) (lf 131951596797976) (lf 112709673787525) (lf 112709673787525)) (lf 4094042157) (lf 15906480325) (lf 2056403)) (node (node (lf 10537312403) (lf 16107503728) (lf 10537312403) (lf 10537312403)) (lf 12282405043) (lf 14967038103) (lf 3252619)) (node (node (lf 837756402579759250) (lf 125358687682646) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557073053) (lf 17248821471) (lf 3522871))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (lf 125906229469349) (lf 5839052807) (lf 9298240007368015970476)) (node (node (lf 113809185431687) (lf 15771861020) (lf 113809185431687) (lf 113809185431687)) (lf 1433647) (lf 14027448463) (lf 17114816731)) (node (node (lf 47830433718291) (lf 138550545711156) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 53332555816989) (lf 3227925)) (node (node (lf 103914386186389) (lf 126459138850916) (lf 103914386186389) (lf 103914386186389)) (lf 35738356146207) (lf 1062975421309026468) (lf 3375433))) (node (node (node (lf 4765048839) (lf 86871082516496) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 7047012361) (lf 140203907735759)) (node (node (lf 7674566190327676371080) (lf 15771877406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 7584096337) (lf 69826438225983)) (node (node (lf 100615582834823) (lf 13087801408) (lf 100615582834823) (lf 100615582834823)) (lf 12819341499) (lf 69825498701855) (lf 3490079)) (node (node (lf 88521357615255) (lf 1925240) (lf 88521357615255) (lf 88521357615255)) (lf 140200686117039) (lf 1071984270166999206) (lf 3473751))) (node (node (node (lf 1677860873) (lf 139647641436176) (lf 1677860873) (lf 1677860873)) (lf 1044931881915957412) (lf 1695939) (lf 13577312605488510795824)) (node (node (lf 14161240211) (lf 1925155) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 1794259) (lf 141304359002305)) (node (node (lf 153933305790472) (lf 15302418532) (lf 153933305790472) (lf 153933305790472)) (lf 68723839311925) (lf 140202699612319) (lf 3440943)) (node (lf 88521357631641) (lf 1441187619047702576) (lf 132506789404901) (lf 3473761)))) (node (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (lf 303139) (lf 6778626117) (lf 110016382146554406048989228)) (node (node (lf 95118293049477) (lf 86871887822876) (lf 95118293049477) (lf 95118293049477)) (lf 7315365933) (lf 1695823) (lf 1728691)) (node (node (lf 10537345173) (lf 100067638165556) (lf 10537345173) (lf 10537345173)) (lf 12282388627) (lf 1843415) (lf 3350935)) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 15101206689) (lf 3375425))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (lf 810742502202318980) (lf 98531217821735768159698950) (lf 62129856897071)) (node (node (lf 96217938911367) (lf 139648446742556) (lf 96217938911367) (lf 96217938911367)) (lf 7449485359) (lf 16040845519) (lf 2072701)) (node (node (lf 30238247673863) (lf 13087719478) (lf 30238247673863) (lf 30238247673863)) (lf 170427993604118) (lf 68725987057693) (lf 3408153)) (node (node (lf 720662262378037388) (lf 15301804132) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823216705567) (lf 61029942616103) (lf 3490121))) (node (node (node (lf 10134610055) (lf 100065222246416) (lf 10134610055) (lf 10134610055)) (lf 127005875364007) (lf 1477224662940811272) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 139648580960286) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 132506252353743) (lf 1720444884026638398)) (node (node (lf 100615985488007) (lf 126456722931776) (lf 100615985488007) (lf 100615985488007)) (lf 12819325083) (lf 52232641437727) (lf 3309861)) (node (node (lf 105014166282391) (lf 17047576702) (lf 105014166282391) (lf 105014166282391)) (lf 140200551866527) (lf 1908841) (lf 3244381))) (node (node (node (lf 84122371432581) (lf 11275534360) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915941000) (lf 1925339) (lf 132507192107217)) (node (node (lf 29138736029715) (lf 17046683683) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 14698569875) (lf 141304224686305)) (node (node (lf 10805780617) (lf 1925187) (lf 10805780617) (lf 10805780617)) (lf 33538661785629) (lf 140202699514015) (lf 3244337)) (node (lf 88521357598865) (lf 106115557105825) (lf 131957033582820) (lf 3391845)))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (lf 55528894341157) (lf 15369609413) (lf 132507057823917)) (node (node (lf 918828891648401540) (lf 100066027552796) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 6375989319) (lf 991285)) (node (node (lf 99516339626117) (lf 117659824472116) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136010772) (lf 1794139) (lf 3383707)) (node (node (lf 51131384569877) (lf 125359358771296) (lf 51131384569877) (lf 51131384569877)) (lf 9298023808194401632412) (lf 1876069) (lf 3506497))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 127008023044231) (lf 69826438291503)) (node (node (lf 927837191354310790) (lf 100066161770526) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228243471) (lf 1712209) (lf 139105067180221)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 104465887019174) (lf 53332690034775) (lf 3522841)) (node (node (lf 846764701413179532) (lf 15772467302) (lf 846764701413179532) (lf 846764701413179532)) (lf 96114251522628260181950494) (lf 1612349146718330918) (lf 3244363))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (lf 1035927981531652230) (lf 647245) (lf 9372026984762365821102)) (node (node (lf 1812127763) (lf 12885426211) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 123709085556881) (lf 140204578824383)) (node (node (lf 6715326495144419672198) (lf 12885884992) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9224227824150620029082) (lf 123710025195679) (lf 3326247)) (node (node (lf 105014031999119) (lf 16912449656) (lf 105014031999119) (lf 105014031999119)) (lf 140200551768223) (lf 66528037642343) (lf 3211615))) (node (node (node (lf 684626317392527492) (lf 10201096216) (lf 684626317392527492) (lf 684626317392527492)) (lf 1532077) (lf 6241787981) (lf 141303419314353)) (node (node (lf 29138736029701) (lf 1376323) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607917) (lf 1761367) (lf 1157564759124345056)) (node (node (lf 87421711769747) (lf 16107724912) (lf 87421711769747) (lf 87421711769747)) (lf 106115557187741) (lf 9371950412022486253726) (lf 3391797)) (node (lf 123708011454623) (lf 1153027620231151776) (lf 893035) (lf 3506535))))) (node (node (node (node (node (lf 548871) (lf 3342701) (lf 548871) (lf 548871)) (lf 123708011454621) (lf 565315) (lf 2056427)) (node (node (lf 9887797121270329483268) (lf 126454038577176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128655344124076) (lf 14027432133) (lf 9445818464106941382832)) (node (node (lf 99516071190675) (lf 15436415078) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607889) (lf 1540282755446259734) (lf 3187075)) (node (node (lf 102815008776339) (lf 17046683715) (lf 102815008776339) (lf 102815008776339)) (lf 106115557138605) (lf 193520556818512) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 5839118407) (lf 130307497500845)) (node (node (lf 9961593105864873598982) (lf 123155772080156) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906349229) (lf 14027448519) (lf 17114833147)) (node (node (lf 1237015) (lf 15772057652) (lf 1237015) (lf 1237015)) (lf 99517749035156) (lf 16846119067) (lf 3457297)) (node (node (lf 10478164998020038557708) (lf 15033368672) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 35738356211759) (lf 1062977070778040516) (lf 3293509))) (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (lf 100617059377319) (lf 4765294601) (lf 140203907735783)) (node (node (lf 10035389090457605750792) (lf 125354929586206) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 11879702671) (lf 7583965261) (lf 139105000063164)) (node (node (lf 87421443301511) (lf 138550679928886) (lf 87421443301511) (lf 87421443301511)) (lf 1531963) (lf 53332690001951) (lf 3440925)) (node (node (lf 10551960982613777399830) (lf 16107044971) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 106115691372703) (lf 131407143526599) (lf 3359055))) (node (node (node (lf 13745036271621) (lf 131951059927056) (lf 13745036271621) (lf 13745036271621)) (lf 128104984289445) (lf 1679555) (lf 62129454063665)) (node (node (lf 10403111059) (lf 15301640227) (lf 10403111059) (lf 10403111059)) (lf 11216124826914795126800) (lf 1080987069898670224) (lf 1148555359906676926)) (node (node (lf 1261021641035644936) (lf 15033172035) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 33539064504349) (lf 140202833862815) (lf 3309867)) (node (lf 8191210140627843104910) (lf 35738356260913) (lf 8121032805) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (lf 7084274890716363292816) (lf 1728707) (lf 62129722662957)) (node (node (lf 95118293082253) (lf 10201530392) (lf 95118293082253) (lf 95118293082253)) (lf 3288702989) (lf 13758931085) (lf 2056371)) (node (node (lf 12147925139) (lf 1376376) (lf 12147925139) (lf 12147925139)) (lf 12550840499) (lf 14430036119) (lf 3260675)) (node (node (lf 981886983952629915) (lf 126458199326806) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472877) (lf 15101321377) (lf 3277117))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 6912794631) (lf 1957999)) (node (node (lf 96217938927759) (lf 131951865233436) (lf 96217938927759) (lf 96217938927759)) (lf 3288719399) (lf 14966972615) (lf 17114816699)) (node (node (lf 17044108140551) (lf 139650057355316) (lf 17044108140551) (lf 17044108140551)) (lf 34638307581975) (lf 68725718605853) (lf 3277077)) (node (node (lf 103914386186381) (lf 15301697636) (lf 103914386186381) (lf 103914386186381)) (lf 69823350956079) (lf 1062977070777794724) (lf 3408201))) (node (node (node (lf 10134560903) (lf 9663963152) (lf 10134560903) (lf 10134560903)) (lf 127005875314855) (lf 5436383241) (lf 140203907735727)) (node (node (lf 7674638247921714299016) (lf 131951999451166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 6510223377) (lf 210015244632158)) (node (node (lf 100615985488019) (lf 117660629778496) (lf 100615985488019) (lf 100615985488019)) (lf 12685107379) (lf 69825364451415) (lf 3522847)) (node (node (lf 88521357615247) (lf 16912449643) (lf 88521357615247) (lf 88521357615247)) (lf 140200686117023) (lf 1044962122311188646) (lf 3490135))) (node (node (node (lf 84122371432583) (lf 85772107743256) (lf 84122371432583) (lf 84122371432583)) (lf 8560081976655523119240) (lf 1794255) (lf 13577312605488242360368)) (node (node (lf 7748434236364146507923) (lf 16107044899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783057) (lf 1728659) (lf 141304358904033)) (node (node (lf 153933305774088) (lf 15435874371) (lf 153933305774088) (lf 153933305774088)) (lf 35738221912093) (lf 140202699579599) (lf 3457327)) (node (lf 88521357631633) (lf 175926223028272) (lf 128108608659625) (lf 3490145)))) (node (node (node (node (lf 106662426886276) (lf 3408241) (lf 106662426886276) (lf 106662426886276)) (lf 319523) (lf 5167947781) (lf 110016824868412175078228012)) (node (node (lf 112711552835717) (lf 10469269532) (lf 112711552835717) (lf 112711552835717)) (lf 90673421238059478307602444) (lf 5436465223) (lf 137454121795762)) (node (node (lf 99516071190661) (lf 105565196386356) (lf 99516071190661) (lf 99516071190661)) (lf 12550824083) (lf 1761433) (lf 3449251)) (node (node (lf 51131384569883) (lf 14362280022) (lf 51131384569883) (lf 51131384569883)) (lf 139100905971869) (lf 1153045214564843680) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (lf 1026915284316102788) (lf 127008023109831) (lf 69826572574799)) (node (node (lf 113810124955783) (lf 10603487262) (lf 113810124955783) (lf 113810124955783)) (lf 4228243495) (lf 14966972559) (lf 8389369917)) (node (node (lf 47830433718279) (lf 117659958689846) (lf 47830433718279) (lf 47830433718279)) (lf 1396149973036613654) (lf 12839492374438441861196) (lf 3424537)) (node (node (lf 846764701413228692) (lf 138553766936676) (lf 846764701413228692) (lf 846764701413228692)) (lf 69823216672815) (lf 57731273252903) (lf 3539273))) (node (node (node (lf 13355835527) (lf 105562780467216) (lf 13355835527) (lf 13355835527)) (lf 127005338427527) (lf 1477237857080344584) (lf 131407143362735)) (node (node (lf 1204243) (lf 1376291) (lf 1204243) (lf 1204243)) (lf 8781505959783715618958) (lf 123709085573265) (lf 141304358887647)) (node (node (lf 118208171532423) (lf 12885778496) (lf 118208171532423) (lf 118208171532423)) (lf 16845889723) (lf 69825364418591) (lf 3211559)) (node (node (lf 122606352326807) (lf 16107110512) (lf 122606352326807) (lf 122606352326807)) (lf 105015642808479) (lf 62129454243941) (lf 3277149))) (node (node (node (lf 92918464454789) (lf 98966247473176) (lf 92918464454789) (lf 92918464454789)) (lf 385069) (lf 1053962173398220994) (lf 141303419363561)) (node (node (lf 29139004465171) (lf 12080971828) (lf 29139004465171) (lf 29139004465171)) (lf 97318390276241) (lf 14161584277) (lf 141304224686273)) (node (node (lf 720660063086346376) (lf 1597547) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570745373) (lf 9371954918371161194702) (lf 3309873)) (node (lf 106113677910169) (lf 141300197728433) (lf 128108541542568) (lf 3359079)))) (node (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (lf 10773132750418740527108) (lf 13758931077) (lf 139104396091597)) (node (node (lf 918828892453707908) (lf 105563585773596) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 7449731143) (lf 1024101)) (node (node (lf 10537312389) (lf 123157382692916) (lf 10537312389) (lf 10537312389)) (lf 103915996995749) (lf 6376104027) (lf 3293453)) (node (node (lf 10478020865789331144716) (lf 126458870415456) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1564735) (lf 13134568226422339960868) (lf 3522881))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 1035945575865442498) (lf 69826438094895)) (node (node (lf 1187857) (lf 105563719991326) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 6510223439) (lf 141304224653501)) (node (node (lf 47832446984199) (lf 12214689846) (lf 47832446984199) (lf 47832446984199)) (lf 104465887019158) (lf 69825498701915) (lf 3293467)) (node (node (lf 1302559) (lf 131956831289446) (lf 1302559) (lf 1302559)) (lf 106115691405495) (lf 1612345848116068390) (lf 3260747))) (node (node (node (lf 7305658333200028598407) (lf 123154966773776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121824421) (lf 647235) (lf 9372022478413690945710)) (node (node (lf 10134659219) (lf 548899) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 132505178579089) (lf 1153061709118554334)) (node (node (lf 7895918115861830975622) (lf 138551351017536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 140202833862871) (lf 3162411)) (node (node (lf 122606218043535) (lf 17046683768) (lf 122606218043535) (lf 122606218043535)) (lf 7084410014100092207262) (lf 7584161895) (lf 3244383))) (node (node (node (lf 756688309476966532) (lf 13087473688) (lf 756688309476966532) (lf 756688309476966532)) (lf 1925293) (lf 6241755205) (lf 9445818464107210014928)) (node (node (lf 29139004465157) (lf 1597608) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833297) (lf 52232641372183) (lf 1157564759124213952)) (node (node (lf 102815008792731) (lf 983107) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472891) (lf 1843297) (lf 3424565)) (node (lf 88521223381137) (lf 9445602264933595480224) (lf 909419) (lf 3539303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 581699) (lf 1941613)) (node (node (lf 86321394720901) (lf 10201423896) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 15906513101) (lf 9445818463007429755056)) (node (node (lf 10268876947) (lf 1376363) (lf 10268876947) (lf 10268876947)) (lf 8855301943827497320616) (lf 1540282755446259734) (lf 3195139)) (node (node (lf 120407194820755) (lf 17047249022) (lf 120407194820755) (lf 120407194820755)) (lf 106115557138589) (lf 193520556802128) (lf 3473719))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 6912860231) (lf 139104127393965)) (node (node (lf 87420906365063) (lf 125354795368476) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 14966989007) (lf 16980599003)) (node (node (lf 17044108140563) (lf 131953475846196) (lf 17044108140563) (lf 17044108140563)) (lf 846776247694688404) (lf 1126021967331868826) (lf 3522833)) (node (node (lf 88521223397525) (lf 138553498501216) (lf 88521223397525) (lf 88521223397525)) (lf 35738356211743) (lf 1062977070778040484) (lf 3293511))) (node (node (node (lf 2617434119) (lf 83572547584016) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 7047094343) (lf 132507192058063)) (node (node (lf 10035389090457605734408) (lf 126454441230366) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 16040468655) (lf 62128917192781) (lf 140754468831420)) (node (node (lf 100615985504407) (lf 139650191573046) (lf 100615985504407) (lf 100615985504407)) (lf 4228358203) (lf 69825498701903) (lf 3490077)) (node (node (lf 10551960982613777399822) (lf 16108052592) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 140200686117047) (lf 131407143297191) (lf 3359063))) (node (node (node (lf 1140924421) (lf 9664659472) (lf 1140924421) (lf 1140924421)) (lf 128104447385737) (lf 1794253) (lf 13577312605488510992464)) (node (node (lf 14161207443) (lf 15435874339) (lf 14161207443) (lf 14161207443)) (lf 106114751783081) (lf 1080987069898653840) (lf 141304359002353)) (node (node (lf 153933305790484) (lf 15033983072) (lf 153933305790484) (lf 153933305790484)) (lf 35738221977645) (lf 140202699612375) (lf 3326251)) (node (lf 8191210140627843072142) (lf 1441187619047702576) (lf 8121098345) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (lf 8264866511433774596240) (lf 1859779) (lf 68727060930637)) (node (node (lf 112710479126669) (lf 138548666662936) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 15906480269) (lf 1859795)) (node (node (lf 86321931657349) (lf 16912810108) (lf 86321931657349) (lf 86321931657349)) (lf 12148170899) (lf 122609976533143) (lf 3293443)) (node (node (lf 981886983818403986) (lf 14362173526) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472861) (lf 141302345490641) (lf 3277119))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 56630687948871) (lf 69826572574823)) (node (node (lf 113810124972175) (lf 10469965852) (lf 113810124972175) (lf 113810124972175)) (lf 4228259887) (lf 16040714439) (lf 16846119099)) (node (node (lf 30238650343447) (lf 105565330604086) (lf 30238650343447) (lf 30238650343447)) (lf 170428463505446) (lf 68725987057741) (lf 3277079)) (node (node (lf 103914654638229) (lf 15772450916) (lf 103914654638229) (lf 103914654638229)) (lf 69823350956063) (lf 1892455) (lf 3424585))) (node (node (node (lf 11208302727) (lf 11275468816) (lf 11208302727) (lf 11208302727)) (lf 127004935774343) (lf 7047094281) (lf 132507191861423)) (node (node (lf 7674638256168252850316) (lf 10604183582) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 7583965201) (lf 210015244632126)) (node (node (lf 118208171532435) (lf 123158187999296) (lf 118208171532435) (lf 118208171532435)) (lf 12685107355) (lf 52232909938719) (lf 3178789)) (node (node (lf 122606352326811) (lf 16913358972) (lf 122606352326811) (lf 122606352326811)) (lf 105015911309471) (lf 1071984270166769830) (lf 3539287))) (node (node (node (lf 92918464454791) (lf 86871619387416) (lf 92918464454791) (lf 92918464454791)) (lf 1044928033423917192) (lf 1925327) (lf 13577312604388730732592)) (node (node (lf 1220629) (lf 983075) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 14698602707) (lf 141304358904001)) (node (node (lf 10805780631) (lf 15436636262) (lf 10805780631) (lf 10805780631)) (lf 68723839311917) (lf 122609976598687) (lf 3178801)) (node (lf 106113677910173) (lf 175926223011888) (lf 132506789404841) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 6778560517) (lf 139104396091621)) (node (node (lf 112711552966797) (lf 11275567132) (lf 112711552966797) (lf 112711552966797)) (lf 11879686309) (lf 6376005711) (lf 1024121)) (node (node (lf 10268876933) (lf 12080144436) (lf 10268876933) (lf 10268876933)) (lf 837769598330101906) (lf 1843353) (lf 3514795)) (node (node (lf 33537050976269) (lf 138552827412566) (lf 33537050976269) (lf 33537050976269)) (lf 139100905906333) (lf 15504023779) (lf 3440961))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (lf 1026919682631049348) (lf 118211393151111) (lf 69826572574767)) (node (node (lf 113811198828687) (lf 11275583518) (lf 113811198828687) (lf 113811198828687)) (lf 3154436111) (lf 16040714383) (lf 68726792364093)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 1396149973036613654) (lf 12839492372788972978204) (lf 3473689)) (node (node (lf 846764701413228684) (lf 139653278580836) (lf 846764701413228684) (lf 846764701413228684)) (lf 69823216672799) (lf 61029808136231) (lf 3162443))) (node (node (node (lf 11208417415) (lf 9664225296) (lf 11208417415) (lf 11208417415)) (lf 127005875298439) (lf 1477237857751449608) (lf 140203773255855)) (node (node (lf 1543675923) (lf 12080021539) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 132505178595473) (lf 141304358756543)) (node (node (lf 118209782210711) (lf 15772155968) (lf 118209782210711) (lf 118209782210711)) (lf 12550824091) (lf 105785658223678075989245982) (lf 3227943)) (node (node (lf 87421577519247) (lf 138554572243056) (lf 87421577519247) (lf 87421577519247)) (lf 140200551833775) (lf 66527500755045) (lf 3293533))) (node (node (node (lf 92919001325701) (lf 100065759117336) (lf 92919001325701) (lf 92919001325701)) (lf 10994736881380318609442) (lf 1679437) (lf 132507057660081)) (node (node (lf 15944596496389) (lf 12215189558) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833321) (lf 1613973) (lf 141304224555201)) (node (node (lf 1269787) (lf 1925315) (lf 1269787) (lf 1269787)) (lf 95509714816837451367415836) (lf 8265145767599913156766) (lf 3326257)) (node (lf 106113677910161) (lf 869299194305052832) (lf 131957033566376) (lf 3424615)))) (node (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (lf 10773348923200854310916) (lf 15369543813) (lf 139104396091565)) (node (node (lf 1171471) (lf 10469531676) (lf 1171471) (lf 1171471)) (lf 12684992677) (lf 5302181903) (lf 1024053)) (node (node (lf 12147990677) (lf 125356405981236) (lf 12147990677) (lf 12147990677)) (lf 103915996881045) (lf 6241869851) (lf 3211535)) (node (node (lf 10478164980977407000588) (lf 15033262176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 35738356244535) (lf 130307497681093) (lf 3547567))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (lf 10846928735012479320070) (lf 963883583311200390) (lf 110620845065368920025317422)) (node (node (lf 44533509398543) (lf 10603749406) (lf 44533509398543) (lf 44533509398543)) (lf 91277957943850287122137102) (lf 7583965263) (lf 140754468946156)) (node (node (lf 84023517546408279781031942) (lf 15772074038) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 100617260679318) (lf 53332690034719) (lf 3326235)) (node (node (lf 52228882915351) (lf 15436021862) (lf 52228882915351) (lf 52228882915351)) (lf 106115691405471) (lf 13208364209916567142438) (lf 3293515))) (node (node (node (lf 1122313) (lf 125353990062096) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 745551) (lf 1974385)) (node (node (lf 10403094675) (lf 1597475) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 132506252353681) (lf 1153061709118554302)) (node (node (lf 7896026205551422750854) (lf 139650862661696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35738222026805) (lf 123710025162911) (lf 3195179)) (node (node (lf 7010483411371519295630) (lf 139654889193596) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9371810785588751548590) (lf 8121032807) (lf 3277151))) (node (node (node (lf 756688309946753158) (lf 117657945423896) (lf 756688309946753158) (lf 756688309946753158)) (lf 1532079) (lf 7315497029) (lf 9445818464107210014896)) (node (node (lf 10182728842672787832836) (lf 14362673238) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106114751733905) (lf 188022797295686) (lf 1157564758318907584)) (node (node (lf 120407194837147) (lf 1597560) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665309) (lf 53332690051153) (lf 3506485)) (node (lf 106113677893785) (lf 1153027620231053472) (lf 1941739) (lf 3342697))))) (node (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 123708011454617) (lf 1614019) (lf 68727060930661)) (node (node (lf 95117487743109) (lf 15771828248) (lf 95117487743109) (lf 95117487743109)) (lf 3288703013) (lf 14027432077) (lf 2056419)) (node (node (lf 99516339626131) (lf 1925288) (lf 99516339626131) (lf 99516339626131)) (lf 8855301943827497320592) (lf 14967038151) (lf 3227907)) (node (node (lf 120409073901723) (lf 123159664394326) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472885) (lf 15101321425) (lf 3506487))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (lf 99517145063557) (lf 6912925767) (lf 8855504637150434525356)) (node (node (lf 96216999387271) (lf 126454307012636) (lf 96216999387271) (lf 96216999387271)) (lf 8707709976289488437388) (lf 16040730831) (lf 16980598971)) (node (node (lf 30238247673875) (lf 12080578612) (lf 30238247673875) (lf 30238247673875)) (lf 103366241058964) (lf 68725987057755) (lf 3178773)) (node (node (lf 88521223397517) (lf 139653010145376) (lf 88521223397517) (lf 88521223397517)) (lf 69823350956087) (lf 1044961022799544484) (lf 3342663))) (node (node (node (lf 4764917767) (lf 85771570872336) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 5436399625) (lf 132507192058031)) (node (node (lf 6493974569610265067656) (lf 10604077086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 53331750395921) (lf 2089087)) (node (node (lf 118208171548823) (lf 12885450816) (lf 118208171548823) (lf 118208171548823)) (lf 4228341787) (lf 53332689936415) (lf 3522845)) (node (node (lf 10551960982613777367054) (lf 983147) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 106115691307167) (lf 1071984270166999238) (lf 3424599))) (node (node (node (lf 1677795333) (lf 138548129792016) (lf 1677795333) (lf 1677795333)) (lf 792726454291169416) (lf 1925325) (lf 13577312605488510992432)) (node (node (lf 12013756563) (lf 876579) (lf 12013756563) (lf 12013756563)) (lf 97318524493969) (lf 1761491) (lf 141304359002337)) (node (node (lf 1261021641035644936) (lf 15301640259) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738221977629) (lf 122610245099679) (lf 3391789)) (node (lf 8191210140077751713934) (lf 175926223028284) (lf 13282196226605860044900) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (lf 8265006124671490523280) (lf 1613893) (lf 68727060930605)) (node (node (lf 112711552868493) (lf 139648178307096) (lf 112711552868493) (lf 112711552868493)) (lf 7315234853) (lf 1062963875027648652) (lf 1859763)) (node (node (lf 99516339658901) (lf 17047027838) (lf 99516339658901) (lf 99516339658901)) (lf 12550856883) (lf 999917328870719638) (lf 3326211)) (node (node (lf 981886983952621714) (lf 15772336214) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996946589) (lf 17248821457) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (lf 125906229436549) (lf 56630687883271) (lf 62129856897103)) (node (node (lf 113811198713999) (lf 138548935098396) (lf 113811198713999) (lf 113811198713999)) (lf 3288719375) (lf 13893165199) (lf 9372081034554964132026)) (node (node (lf 47830836387863) (lf 12214362166) (lf 47830836387863) (lf 47830836387863)) (lf 170428463505430) (lf 53332555702301) (lf 3375385)) (node (node (lf 6936696433977169445004) (lf 131956697071716) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216705591) (lf 61029942616135) (lf 3457353))) (node (node (node (lf 13355786375) (lf 98965710602256) (lf 13355786375) (lf 13355786375)) (lf 100617059360903) (lf 1477237857751449668) (lf 140203773452495)) (node (node (lf 7674638256168252850312) (lf 138549069316126) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 62128917192721) (lf 210015244501054)) (node (node (lf 118209782145171) (lf 125357211287616) (lf 118209782145171) (lf 118209782145171)) (lf 16845873339) (lf 69825364418639) (lf 3227941)) (node (node (lf 88521357582479) (lf 17046683755) (lf 88521357582479) (lf 88521357582479)) (lf 140200551866551) (lf 1071983720075411622) (lf 3178845))) (node (node (node (lf 92919001325703) (lf 10200834072) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915957384) (lf 1794243) (lf 141303419363565)) (node (node (lf 15944596496403) (lf 16912449571) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849681) (lf 14430134419) (lf 141304358772929)) (node (node (lf 10268893321) (lf 876611) (lf 10268893321) (lf 10268893321)) (lf 68723839311901) (lf 140202699579551) (lf 3211569)) (node (lf 123705863954589) (lf 141300197744801) (lf 132506789388457) (lf 3539297)))) (node (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (lf 29140078338053) (lf 11953940561512599404548) (lf 132507057823949)) (node (node (lf 774704907479523460) (lf 98966515908636) (lf 774704907479523460) (lf 774704907479523460)) (lf 12685025453) (lf 7449747535) (lf 991333)) (node (node (lf 12147957909) (lf 13087703092) (lf 12147957909) (lf 12147957909)) (lf 1482805) (lf 15034138776) (lf 3547567)) (node (node (lf 51129237020685) (lf 139652339056726) (lf 51129237020685) (lf 51129237020685)) (lf 7084401006900703232156) (lf 1053968771944571074) (lf 3473729))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 127007486173319) (lf 69826438291535)) (node (node (lf 927837190414786694) (lf 98966650126366) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468967) (lf 8781650092566125265038) (lf 1711436585126035516)) (node (node (lf 47832446984211) (lf 125356540198966) (lf 47832446984211) (lf 47832446984211)) (lf 105015642742935) (lf 1826911) (lf 3490073)) (node (node (lf 846763051944411276) (lf 15435915366) (lf 846763051944411276) (lf 846763051944411276)) (lf 69823216607263) (lf 1612349146718330950) (lf 3195211))) (node (node (node (lf 13355901063) (lf 13087408144) (lf 13355901063) (lf 13355901063)) (lf 1035923583082487942) (lf 1477237857751433224) (lf 8855513644349823500462)) (node (node (lf 1812111379) (lf 12214255651) (lf 1812111379) (lf 1812111379)) (lf 35737416622097) (lf 132506252353741) (lf 140204578824415)) (node (node (lf 118209782145159) (lf 131954281152576) (lf 118209782145159) (lf 118209782145159)) (lf 16845856923) (lf 140202833862875) (lf 3309863)) (node (node (lf 122606218076311) (lf 139654083887216) (lf 122606218076311) (lf 122606218076311)) (lf 140200551833759) (lf 7047274597) (lf 3342685))) (node (node (node (lf 92919001391241) (lf 105563317338136) (lf 92919001391241) (lf 92919001391241)) (lf 1433773) (lf 5436448837) (lf 141303419314385)) (node (node (lf 29139004497941) (lf 12886278208) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 14094467220) (lf 141303419248833)) (node (node (lf 10404369013426501148690) (lf 16107044931) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187765) (lf 9371954918371161129118) (lf 3375413)) (node (lf 123705863954577) (lf 1153027620231151792) (lf 1925227) (lf 3457383)))) (node (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (lf 10773348927598900822020) (lf 1026932878448541828) (lf 139104127590605)) (node (node (lf 9961593097067841052678) (lf 13087506460) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 15906218149) (lf 7449862223) (lf 827445)) (node (node (lf 12147925125) (lf 126455917625396) (lf 12147925125) (lf 12147925125)) (lf 103366241173668) (lf 14967070875) (lf 3293455)) (node (node (lf 10478164998020038606868) (lf 15772418144) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 35738356244511) (lf 130307766132933) (lf 3178821))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (lf 10847144907794593103878) (lf 1035941177349128326) (lf 110621361578709332567638062)) (node (node (lf 44533509398537) (lf 117658348077086) (lf 44533509398537) (lf 44533509398537)) (lf 11879702695) (lf 62128917192783) (lf 1153060609606910140)) (node (node (lf 87421443301523) (lf 131953610063926) (lf 87421443301523) (lf 87421443301523)) (lf 104465886920854) (lf 53332690001999) (lf 3375389)) (node (node (lf 52231030431767) (lf 138553901154406) (lf 52231030431767) (lf 52231030431767)) (lf 140200686117051) (lf 1612349146650951718) (lf 3342667))) (node (node (node (lf 1140924423) (lf 126453501706256) (lf 1140924423) (lf 1140924423)) (lf 128104984289447) (lf 12175328519692063703106) (lf 62129856913489)) (node (node (lf 12013707411) (lf 14362001443) (lf 12013707411) (lf 12013707411)) (lf 62126769446929) (lf 1080987069898670284) (lf 1153061709118423230)) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (lf 35738222026781) (lf 140202833862863) (lf 3244331)) (node (lf 8191075032088930599054) (lf 9371810785588751483038) (lf 66528037642341) (lf 3293535))) (node (node (node (lf 756688309946753156) (lf 123155503644696) (lf 756688309946753156) (lf 756688309946753156)) (lf 1925295) (lf 7315628109) (lf 8892402629997261095088)) (node (node (lf 10182836931262867980292) (lf 15033761888) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132504104607913) (lf 188022797295638) (lf 1157563658807279808)) (node (node (lf 120407060603027) (lf 16912449603) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021045) (lf 1585320401457348688) (lf 3522869)) (node (lf 106113677893777) (lf 1153027620096835744) (lf 1958123) (lf 3178861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13f24efc3a507cd 0xd6c36149e1884e 0x1ccc41287e693c7 0x279e184833a93cb) (w 0x27a608c8227064d 0xa0a4f5c3b50d9d 0x12da1dfc3bf0792 0x63c2b081e500ae)) (q (w 0x27b613e82c1058a 0x140a3f8c8350fe1 0x5a439787190f8a 0x27c6245809893df) (w 0x1f124f9c5430a05 0x20ec3c049f59076 0xcbc4fcc72f13ef 0x27aa4fec16513f7))) (q (q (w 0x20d441949eb8a92 0x27fe34785c89067 0x1b32500c13502c9 0x8843134a038c5a) (w 0x13cc24483250452 0x2a40654a058d22 0x63a054c4730136 0x281e0d881b9069a)) (q (w 0x13fc504c9f50e5d 0x1c4c41e86ce9417 0x156423947138f8e 0x4e41974a0d8ac2) (w 0x284635186bc941f 0x1402509c83b1071 0x1c4c27f4a158272 0x286609c8553142f)))) (q (q (q (w 0x24724f9c12f13e5 0x286e49289290c2a 0x28761de83c70505 0x1b023a0c8350e81) (w 0x256250fc6a30dd2 0x28864d188cd03f2 0x253c511c6151421 0x256c4ae8a2592ae)) (q (w 0x24345118900944f 0x1eda511c909121e 0x7cc4604a29905e 0x1a8c3604a2b840e) (w 0x28be1c38a1e945b 0x21dc518c88d111e 0x28d641d87e29467 0x28e62c18a379072))) (q (q (w 0x1b9c35183910d81 0x1dee412877a9477 0x16c636685b10d41 0x160a51ec7e30b05) (w 0x28fe3cc87150fd6 0x27644ed86e912b1 0x1fdc40c87c89483 0x29161eb833e9487)) (q (w 0x1f12523c3d70675 0x1f1427e4a49946a 0x13f2526c7191497 0x92c2e54a4f9492) (w 0x1fae3f687ea94a3 0x28fc1f44a538f32 0x295e38a884094ab 0x1afa52cca390d9d))))) (q (q (q (q (w 0x26b41414a5b8d46 0x1b3a52ec2210452 0x20ec3c84a5f874e 0x298e3738a2c94c3) (w 0x225a532c9f70f21 0xbc41414a67822e 0xae415a832c94d3 0xae617f83fe856b)) (q (w 0x1b0a535c1e903bd 0x18143614a6d891a 0x29c608b88f294df 0x2442539c83b1021) (w 0x45c4934a75822e 0x29e630a86c494ef 0x1d1253dca6507d5 0x45c49547458e2a))) (q (q (w 0x29fe114831e94fb 0x1ef2540c1171249 0x9d422f87630fc2 0x17fc32582829507) (w 0x2a1e124833c950b 0x2a26085830d0641 0xfda24ec49d09f9 0xe1c3604a8b85fe)) (q (w 0x7cc1e583fc951b 0x2a461ad86c0951f 0x1d9613a87110ec9 0xf0c549c249067d) (w 0x2a5e188833a952b 0xa0a54cc3930d81 0x4445334a9b8d4e 0x2a76184832094cf)))) (q (q (q (w 0x1de254fc2950505 0x25f40094779906a 0x2a8630d86c492fb 0x2a8e44485df1101) (w 0x2a62552c1790025 0xe4c1904aa78d46 0x2aae121833e9553 0x20e2556c3cf0505)) (q (w 0x1a4427b4a6194c2 0x8a417f8270955f 0x208e41288229563 0x20ec3f94ab38f2a) (w 0x2ad6348833c8fe7 0x9d255bc6a50a49 0x29cc41c47638ec6 0x13c40bf85249073))) (q (q (w 0x29ce114826a89e3 0x2ae630e82f50d09 0x13fa55dca611405 0x1f8c3e2c7190f8a) (w 0x2aa255fc583157b 0x5040094ac18612 0x150455f4ac38292 0x26145618944958b)) (q (w 0x7f41c683fe9587 0x2b2653283e6958f 0xf9a565c3a70659 0xafc1fa4acd8f22) (w 0x2b241964acf858e 0x147c2b94ad1874e 0x7940ee84ab15a7 0x2b5e356869295ab)))))) (q (q (q (q (q (w 0x18f422f8a291009 0x2b6e207844e95b3 0x20f43e3c8250f8d 0xfaa56fc4fd15bb) (w 0x20943d64ae1875a 0x1154572c7e715c7 0x2ba635186da95cf 0x20f43c1c8250f05)) (q (w 0x2bb6367832d15d7 0x292a577c13910d9 0x132451e4a4b8a82 0x1aec27a832695e3) (w 0x2bce11485a50b4e 0xc8a57ac3910505 0xdfc57a4aaf955e 0x160c51a878095eb))) (q (q (w 0xcd61d28543066a 0x13f251ac3090645 0x1cc1384af78a82 0x2bee0be852495f3) (w 0xa0a57ec61f0b49 0x1b3a57fc381072a 0x152452c4b01946e 0xf72581c3ad14b3)) (q (w 0x2c160f281df06a2 0x3aa387c7110e1d 0xa741414711861a 0x279c1918321079a) (w 0xc3c3494b078612 0x2c2e27686ad1613 0x152442087eb0afd 0x1fb43e54b0d93d6)))) (q (q (q (w 0x1b3a588c787161f 0xc3c1414b138736 0x2c5e2648582962b 0x160458cca5307cd) (w 0x293e52785809637 0x19ea58ec4c90b09 0xcc258fc6830536 0x1c563e587150f0e)) (q (w 0x1ec2590c6ab0505 0x1c5c39c47b18fda 0xff41c48a1c8e73 0x5a2591c1ed07fe) (w 0x1c1c0024b258246 0xafc1fb47078e12 0x5ec0f04709858e 0x2b5e2768ad6964f))) (q (q (w 0xcea594c12302c9 0xc7a595c251162a 0x1c5c3c44b2d8612 0x2cbe12382828f13) (w 0x1dfa598c17b0369 0x8b459647178e2e 0x2cce57285848eff 0x1a4a59ac4c91211)) (q (w 0x113a59bc6ab0626 0x1d7c13a4b398992 0x1ee63dc845e8ebf 0xa0a59dc3770505) (w 0x205a59ec38f06fa 0x2cfe3f488179032 0x2bea5a0c5850cda 0xc825a1c6a90ad2))))) (q (q (q (q (w 0x29ec5654b45853a 0x20643d74a7b874e 0xc525a3c7350f5f 0x2d1c0b54b4981ce) (w 0x1c643c08aca9697 0x2d3e04281b8969b 0x21325a8c79507d5 0x27942c24b5380d2)) (q (w 0x16925abc16b16ab 0x4b41994b598c42 0x1c0c380800496b7 0x1c0e1da8b5a8e03) (w 0x14025adc7150a01 0x4d45aeca011412 0x1f2c52b86ca96bf 0x295e09185028f97))) (q (q (w 0x11ca590c6031641 0x20943994b6182fa 0x5945b1c7950e67 0xcca5b3c3eb16cb) (w 0x1a8c36e4b69874a 0x2db609788b896d7 0x5aa5b7c2a3072d 0x1c645254b7180ce)) (q (w 0x169a525c5830fc6 0xf5c3714b73883a 0x1c643c0833096eb 0x1e060bc81b28e33) (w 0x2a925bbc08b0199 0x13d40dc81b3010a 0x140c5248582954b 0x2de65a381689493)))) (q (q (q (w 0x3325bdc0f102c9 0xf0c0f24b7d85f6 0x23f42a0890e96ff 0x13ac18886929703) (w 0x4240bc80ea9707 0x2e1e2758311170b 0x16125c4c3d10dc5 0x13245244b8b94a6)) (q (w 0x2e3e03880c8971b 0x33c063848709bd 0x2e4e03b80ce9723 0x6ca50cc3b51431) (w 0xd543494b9582fa 0x28a43ec4b9786ae 0x2e223ecc55508be 0x48c2804a298d56))) (q (q (w 0x2e6616f83e89713 0x2e4a59dc3831675 0x12bc5b04b938602 0x102450681e503c2) (w 0x2d8630285a4941b 0xfb25b2cb6507d9 0xeb43674b9b86de 0x154c2814b9d8aa6)) (q (w 0xbac59d4b9f884e 0xc7a5d0c3fd07f2 0xa6c35f868b052a 0x2e7c50481629747) (w 0x2e962668454973f 0x1b2a5d3c0ab019d 0x209441e4ba98c5a 0x9dc13c83de9757))))))) (q (q (q (q (q (q (w 0x2ebe2ca85ca975b 0x2ec6004800702b5 0xa0a5d9c08b0371 0x53c4be4bb58ca2) (w 0xe1c4e68b3a976f 0xde41c482829773 0x2eee2b186de8713 0x9e41858233063d)) (q (w 0x11545a38162977b 0x2efe2568658968f 0x2f0631b86391505 0x20525e1c5950b91) (w 0x18ac2de4bc5904a 0x2eae5d587f4978f 0x173a3fbc8190fed 0xc9a5e4c62b0842))) (q (q (w 0x15c2e74bcb821e 0x1eb65e287ac979b 0x2cec50e82bf07f9 0xbdc50e4bc58706) (w 0xb4a5e7c3f907fe 0x2f1450e82eb0156 0x2f165e783831676 0xce25e8c68b0641)) (q (w 0x27d44104bd384a2 0xa0a5ebc4ff17ab 0x5ec1ac4bd98776 0x2f7656e84fe97b7) (w 0x6ca5efc3c50671 0x185435f4be182f6 0x2a7e1608a9e97c7 0x2a7a5f2c04f0b95)))) (q (q (q (w 0xffc19083270616 0x2fa605881e497cf 0xc7a5f5c02d0b4d 0x133422b4bed8d1e) (w 0x2fc6347832297df 0x125f9c48d0135 0x17a42e5470f8e1e 0x109c2de4bf58b2a)) (q (w 0x2fe605581e497ef 0x2ab25fdc34907bd 0x9f41cc4aad87aa 0x2ffe117832297fb) (w 0x1b74600c2cb0671 0xcf2601c6a307aa 0x301618489e7058e 0x1152530ca610da1))) (q (q (w 0x1334316866b0f5a 0x279c6028bfa980f 0x2d165a2832297f7 0x1e6a604c62b0dc5) (w 0xb240f2479b8f3a 0x279a605c3d3067e 0x109c2dd4c0d955a 0x154c5ee8b9c981f)) (q (w 0x304614a830497bb 0xc846028b0717f5 0xf144f34b078612 0xc246018af497f7) (w 0x304e59086dc9807 0x30560fc8a1d07f9 0x21123fac8250fe9 0xdec1414825899a))))) (q (q (q (q (w 0x154c45b4c178716 0x306e2e789bc9833 0x171a60ec68b0db9 0xf0c19f4c1f8b2a) (w 0x1d2e3ce874a9843 0x2c82611cab307d5 0x309637086df0c96 0x309e1848145148d)) (q (w 0x30a61c182f907fd 0x1af4615c6870b51 0xa0c1e886de985b 0x17f435f4c2f9642) (w 0xfe41908be70d16 0xcc4f84be7870e 0x1abe30186ae93e3 0x195a32dc5ff0cb5))) (q (q (w 0x102421d46578bfe 0x10fe204843e8877 0x10f22cbc40d0b2d 0x101c20f443d8812) (w 0x11062048440883f 0x189a32cc5ff0cb1 0x17f431446278bfa 0xd561aa8b488c53)) (q (w 0x184a5a4c5ff177d 0x17e430846138bf2 0x90610982408c23 0x8fa11ec2130479) (w 0x100c20b423f8426 0x10c62028430882f 0x18fa10dc2110435 0x17ec320463f8bf6)))) (q (q (q (w 0x18f62fd863c8c83 0x87a10ec2110439 0x54454a42118422 0x2a562eb8c0e843f) (w 0x28325d1c3911745 0x7d45e74a0d83de 0x28162fe8a04977f 0x2f0224ec54f0939)) (q (w 0x7d45e24bc18bf6 0x27b616189ec978b 0x301a552c4071549 0x3c0544bcf8bb6) (w 0x1c3638680048153 0x12382c7050009 0x1d6c13a40058e16 0x1d6e3ae82748e17))) (q (q (w 0xa4a13ac76104e9 0x1dac15e42938ece 0xaf63b482bc8ebb 0x117a3b0c7b508bd) (w 0x1eec22f47678f6e 0x1dae3de845e8ed3 0x120222fc7bf08bd 0x1f0c25044818f82)) (q (w 0x20d414944a19076 0x1c8e40c87228527 0x1cda3aec8190eb9 0x1fb43a447378fda) (w 0x12063f684808e93 0x1c923a3c79d0e8d 0x20b438547258f3a 0x1d8641687608e17)))))) (q (q (q (q (q (w 0x1d6a382c82f0e09 0x20bc3b3475b905e 0x1ca640f87288ecf 0x1d523a7c81f0e9d) (w 0x207c3d04755903e 0x1e8640588088f3b 0x9d2002c80b0009 0x202c3b442759016)) (q (w 0x1c6e3f0871a8ed3 0x1cea38fc7e10e3d 0x1f843d1473b8fc2 0x1e963f087a48f47) (w 0x1f7a3dac7e10fa9 0x1f8438647b78fc2 0x1dae3f0876a8e1b 0x1cf2390c78f0e41))) (q (q (w 0x1e3c3ac473d8f1e 0x1dd63c787748eb3 0x4a3c7c9750025 0x102c009446988d2) (w 0x101e20380128817 0x4a3ddc8dd0025 0x100400947bd92e6 0x102620480128803)) (q (w 0x4a206c40d0025 0x11bc009446388c6 0x1efe47d801288df 0x4a3e0c9690025) (w 0x260400947c39292 0x1f7e4c280128fab 0x4a3f0c9790025 0x24c400947ed92c2)))) (q (q (q (w 0x202e4b680129013 0x4a40cc87b0025 0x245c009481f92ca 0x20be42b8012905b) (w 0x11ca009c89f0025 0x2c23940118022 0x3e00784728017 0x27b2239cb2b067d)) (q (w 0x7ac5524835801a 0x2a600380a89077 0x25f219ac1390669 0x2724005800f0022) (w 0x5240a0840690af 0x5240a0897c90f7 0x23761d28a0e913f 0x210c47dc789065d))) (q (q (w 0x1a9c17a8396922f 0x185436286bd0d0a 0x18641cc49318bde 0xc9c19185a50616) (w 0x25262f7822917e2 0x19ee30b84d70cf5 0x189c4b0c2a30d81 0x2d141cc832092cb)) (q (w 0xc8a4b4c68b0d56 0x25ce114896d861a 0xf9a4bacaad0675 0x109c48f49799566) (w 0x17b4321867c9303 0x15442a6876a930b 0x154611383228a9b 0x177c4eb49ed8612))))) (q (q (q (q (w 0x177c49f4aa5936a 0x178c4da4b2b926e 0x30c62f188c2980f 0x26ea619c5e3126d) (w 0x102a61ac5d50bbe 0x1af255acab50492 0x1a5c4d9496592ca 0x247261cc695186f)) (q (w 0x30f634b8c3b8d32 0x172261fc5e31239 0x18144f14c418496 0xbac17b8bd89887) (w 0xff25ecc3ff07f2 0x305c1758c458782 0x103c27b4c4797b2 0xb0416680c69893))) (q (q (w 0x313601a831e9897 0x115a5decbbd0616 0x2ccc22b4c4f8992 0x314629b850e9667) (w 0x1b14360829b1535 0x314e35186de9537 0xc8401a829f0465 0x1b14360868b063e)) (q (w 0xc2c5de832098ab 0xbdc1758282977b 0x315e093870685ef 0x117a62cc53b0d9d) (w 0x1b0a62dc4bf098a 0x29bc3364c5d8d16 0x317e29e858094df 0x2bea630c30b17b5)))) (q (q (q (w 0x318e352856709da 0x13bc632c14d01d5 0x41c0bc830d18cf 0x4f4002872c98d3) (w 0x1dac4008612827b 0x31ae51b85808e5b 0xcea636c127065d 0x31c60aa8c6f8786)) (q (w 0x25044668c738612 0x31de29d858098eb 0x215a63cc56f18a5 0x1a9c3604c7b8aca) (w 0xdd413a878a98fb 0x1e2e05281e486eb 0x1ba42b783cb18a5 0x16002872a98ff))) (q (q (w 0x26a395c52918ed 0x7ac44d4c778916 0x18b42dc4c8190a6 0xc9401b841e9907) (w 0x1b1427b868b0912 0x3216273811d0d82 0x321e1da85490da1 0x3226085811f0801)) (q (w 0x322e2b6856710ad 0x1b2a646c0ef0e19 0x18b42db483f907e 0x3c00887c2991f) (w 0x2140684c918016 0x2c00787de9927 0x1ba46294c9593a2 0x32663028664992f)))))))) (q (q (q (q (q (q (q (w 0x326e052808b018d 0x1b3a64ec4c50b09 0x17ec33243b18762 0x127c3324c9f8bf2) (w 0x315e0988c569943 0x1cba651c12d065d 0x70a652c6cf1426 0x284c3674ca78e96)) (q (w 0x122c019841e9953 0x32ae08e81b909ee 0x32b60a6815312f9 0x1b325dbc157176d) (w 0x1b42657c2ad0562 0x5aa658c2ad0562 0x1c2c3b64cb381da 0x32de3728ae8996b))) (q (q (w 0x2bd265cc3d718a5 0x309265dc5ff0596 0x1bb41e283f70706 0x55c0a787d4997b) (w 0x1dd63ba845e997f 0x330615682ab0665 0x16ea002c00501fd 0xaac2dc4cc3808e)) (q (w 0x127c2db4cc58562 0xe144574cc78932 0xe1c54e4cc9870e 0x330e0228cc29997) (w 0x1dc2666c7391055 0x190c3414ccf8e0e 0x334e25d87b899a3 0x14d266ac3871659)))) (q (q (q (w 0x1da438387d301de 0x1bcc4a34cd78f72 0x1b0266cc97f12ee 0x33761928cdb8d16) (w 0x17ec3654cdf870e 0x338e1d086ce99c3 0x272c4a98a2f139d 0x1b94374895699cb)) (q (w 0x257437989d699cf 0x1bb44ee4ce799ce 0x339e67389d512b6 0xabe15682af038d) (w 0x13da674cccd0d41 0x125c3654ceb89ce 0xe841f34ced8b06 0x33c606a800499df))) (q (q (w 0xf9a679c037080d 0x115a67ac361073e 0x42c3e04cf78996 0x4400787c099f3) (w 0x103c6754cfb8016 0x33fe08f87d499fb 0xd02680c7b11051 0x47427b4d0384aa)) (q (w 0x2acc3504d0589ce 0x5541a04ab387da 0x342602c850e9a0f 0x1b3a648c9551921) (w 0x4b41984d0b8a8a 0x343e3248ae89a1b 0x34461c8861d14b5 0x344e05684d50199))))) (q (q (q (q (w 0x13543228433096d 0x28b268ac56d015a 0x203c31e4d178dca 0x33be1b08cee9a33) (w 0x346e32382510b91 0x309268ec6e51a21 0x1bb41e28cbd05f2 0x2c00787ec997b)) (q (w 0xfda68fc98f0022 0x2b9422b4d218782 0x1e341dc4d238b06 0x1e361b788ac8773) (w 0x143a692c79b07cd 0x2b9c2c24d2789ce 0x32ce6598cea95cf 0x34a63f7840f0e72))) (q (q (w 0x2a0a695c5831a46 0x1e541f34d2d99c6 0x2d8c0b54d2f8e66 0x34c650986d096c7) (w 0x1b0a530ca6107d5 0x27dc1974d338d4e 0x1bb41df8c249a6b 0x1cd43d784569a6f)) (q (w 0xbb41df8c129a73 0x173a609c6ed05f2 0x10542294d3b8866 0x34fe35286c09a7b) (w 0x215a6a0c41108bd 0x1a9442b4d4388ea 0x351e31586ca9a8b 0x71e0e387210141)))) (q (q (q (w 0x73e06881cf0195 0x1c0e0b489f90e05 0x172c2e382cb0505 0x1b0430e86870d4e) (w 0x4b43814d498d8a 0x352e35386be8e07 0x30ba635cc6b0d9d 0x34446298ae9059e)) (q (w 0x353e32385cc9a9b 0xa0c57a861d0d7d 0x354e20784529aa3 0x33ca454c3931151) (w 0x2c20f4d55801e 0x35661ec8c249aaf 0x356e2a2853b0ed5 0x27e60b489f90665))) (q (q (w 0x35762a2853b0f71 0x32522aac51b0aa9 0x1f8a64ac9d10022 0x210c3684d319a62) (w 0x358625184de9abf 0x2f145d082cf1675 0x16125d0c1f5177e 0xbb414144c7898e)) (q (w 0x34441df42f985f2 0x34463458322978b 0x143a6b1c2f907ed 0x359e0918d658842) (w 0x35a60b589e50b05 0x4e08e811f0025 0x1f826b5c385064d 0x35b64e28011001e)))))) (q (q (q (q (q (w 0x10226b7cd350f21 0x42c0094d718216 0x35ce1d38d348027 0x165a5a8c73316a1) (w 0x1e441f545978c02 0xc826bac3a71ae6 0xb3c32b4c4d989a 0x35e66298ae91aef)) (q (w 0x6e255dcabb07d5 0x186c5084d7b811a 0xbbc05580cc9afb 0x192c1ec86dc9aff) (w 0x2f4e1e98bd29b03 0x360e08e8b3d0641 0x22fa6c2c0a5018d 0x2ef46b14d87825a))) (q (q (w 0x33de0348cf69ac7 0x12ec22784990b05 0x362e03081689b13 0x8fa662ccc507d5) (w 0xe941974d8d8eaa 0x122420f4d8f825a 0x331e66385829b23 0x9aa65accb505c5)) (q (w 0x8e41964d9380ba 0x8ec1984d958746 0x1d8c3af870d18ae 0x125c24985b69b2f) (w 0x18fa663ccc71b33 0x100c2274d9b900a 0x9c0664d9d880a 0xb6c1f64d9f819e)))) (q (q (q (w 0x368e2a385829b43 0x2da26d2c2430671 0x12b421f4b69825a 0x10f22e0c5c11b4f) (w 0x143602b84ab0a1a 0x20a26d4c0e3031d 0x36b62c08dab8fd6 0x160a6d7c13909fd)) (q (w 0x4ec11f4db18996 0x33c013809a9b67 0x351c33f4027819a 0x36de091833e9b6b) (w 0x36e625980510171 0x24326ddc6971201 0x1bd45f34dbd8d2a 0x370634a890a9b7f))) (q (q (w 0x13fa6e1c6f10d79 0xc2419e4dc58aa6 0x372629b84fc9b8f 0x242a6e5c6150d79) (w 0x1fdc2db4dcd8d32 0x128c21e4dcf8f92 0x304e3218c129ba3 0x2f925e7c427179d)) (q (w 0x323c4844be5809a 0x375655e85809ba7 0x7726ebc6e916d5 0x27d44f04dd98156) (w 0x3776267866c9bb7 0x2d0616f84cf1681 0x13242a184271491 0x18bc21285b69bbf))))) (q (q (q (q (w 0x19ac59f85849bc3 0x37962ee89029bc7 0x1b0a6f3c5d91211 0x1a644794de98c42) (w 0x186411685a49bd7 0x37be2f289089bdb 0x13dc01b85a11b21 0xc8434586910d86)) (q (w 0x150c2c14df1864e 0x37d62ca85a49be7 0x37de086807102e5 0x1efa600c2cf1801) (w 0x1efa6fcc14b02a2 0x2c5a6fdc11f0216 0x37fe4208dfd8fd6 0x2f7a700c4270a05))) (q (q (w 0x30761288651183a 0xde61bc82f71645 0x199a701c38d143d 0xa6c1fb4e0585aa) (w 0x108c24e84a09c0f 0x140a24ec9f50c66 0x290c2dd44a19b9e 0x20e641c86649b9f)) (q (w 0x2c821bcc379177d 0x2ab437086df1802 0x382e1d786cc9c13 0xf0c48785491169) (w 0x7b40c64e0d878a 0x2f3a707c1e703ca 0x27d42804e1180d2 0x385621385009c27)))) (q (q (q (w 0x1f1270bca0b02c5 0x2a7a70cc72f0aa6 0xafc12b4e1b8776 0x386e70d8b2c9c3b) (w 0x387e70987a908a9 0x311a710cbab0d99 0x75c0d84c478412 0x84c19641d383a6)) (q (w 0x388e09a850083af 0x1374228806910a9 0x389620184050972 0x1a4a713c9f71041) (w 0xe9c4c14e298b2a 0xc841868cf29c57 0x3dc0b24e2d864e 0x38c671684f69c5f))) (q (q (w 0x251a719c11d070a 0xe941f54e359c56 0x38e606e84009c6f 0x38ee2a083a70e25) (w 0x1f3271ec4051c45 0x192c3704e3f91f6 0x390e16881e49c83 0x45471c4e458dc2)) (q (w 0x391e34c897a9c73 0x23e44b38ab112ed 0x17442f185e500ba 0x100c202844f08a2) (w 0x392634a897e9563 0x2ce2725c6991229 0x100e20184050bca 0x25fc1c38c891c61))))))) (q (q (q (q (q (q (w 0x148472389150d2a 0x1ec42014e3192f6 0x17943504e4d9052 0x392a726ce4d1c9f) (w 0x38ac1f34e519912 0x1b0c35e835b0dca 0x394e34b89669c57 0x191c5e14e558c2a)) (q (w 0x16c457a896712d6 0x245434b85d1046e 0xe9c34c86a1065a 0x260c4fb8a131046) (w 0x38ac37287910f2a 0x16c64b886c30d7a 0x395e72689771caa 0x1af272cc97f0a46))) (q (q (w 0x396e29186f11caa 0x2f567118bd50d41 0x21e44af8e5d8bca 0x396c4bb85150a22) (w 0x39644b1897f080a 0x397e26e85929cb3 0x39644974e618de2 0x38c6718894712f6)) (q (w 0x38c250ac4051429 0x259a718c97b0d2a 0x245434b8325045e 0x39046a84e598d32) (w 0x398e35189710dca 0x1b6a732c229064d 0xe4c0c64e678c86 0x39944b98e69869a)))) (q (q (q (w 0x245434b896711f2 0x1c4a71cce390d32 0x39ae2028af70a82 0x38e67248e311c71) (w 0x284171871f0ee5 0xa2415580bd0cc6 0xcb40e285830d42 0x1f8c41083e707d6)) (q (w 0x27d43cd87890e96 0xe94001845b0f9a 0x2f617780c68007 0x192422dc55f0dc1) (w 0x39b611489668ee7 0x1b02737c38d0d89 0x168427b4e71871a 0x322473288f89ce7))) (q (q (w 0x259c34a897f070e 0x158c3704e758d2e 0x19242b886e09cef 0x20844fa8e229cf3) (w 0x1a8c1c586be9cf7 0xd343604e7d8c42 0x3a063a7821c9cff 0x2aa273ace751c95)) (q (w 0x398a554c0e701ba 0x1a8c4b88d5107b2 0x39762028e5c9cc7 0x143c36d85c31b4d) (w 0x25dc72e895f0d26 0x1b9c35185631cc6 0x3a0e288895e9b4f 0x257c71181351c7d))))) (q (q (q (q (w 0x369c4c183a70a22 0x38c07484050306 0xd341904da781ce 0x3744978da70316) (w 0x38e4554887901ce 0x38c473a89471c92 0xf9c1ad83209553 0x1a8c72b4da7928e)) (q (w 0x25aa71cc3a71306 0x18542d285950bba 0x23e41148e4d12ee 0x1e5441186a10ba2) (w 0x1a5c4b38e391b4e 0x251c4978aa912c6 0x39c06e8e491cea 0x10747294aa99c96))) (q (q (w 0x24526d3ce5109ee 0x394434c8e591cd2 0x38c42008da70d22 0xc82554caa91c92) (w 0x39fc0c64da79912 0x38e63518d809c63 0x394609a8e3f1c79 0x1404504ca0902c9)) (q (w 0x39a61d28c6a9cb3 0x5ca282ca090a09 0x2d72504c1f100ee 0x19fa5aec135080a) (w 0x35bc1f34e758c8e 0xd5c1a886de9adf 0x39fe3c889de86af 0x328a554caa912f5)))) (q (q (q (w 0x12243134e85876a 0x70c3a487869d0f 0x1d260968d8f074a 0x1692744c1530a1d) (w 0x1a40b44e8b8c2a 0x3a3e0fb88551d1b 0x35de36d8d770dbd 0x3922748c3a71cd5)) (q (w 0x3a4e72689770dca 0x336274ac06f04dd 0x1ebc2018e910d2a 0x3a4c4c18af70f92) (w 0x3a5e497897b080a 0x3a661cd809d03c9 0xe9c749ce931305 0x25ec4978789065e))) (q (q (w 0x9ac126896a9d37 0xb5447c82290bba 0x1e440b483eb00ba 0xcbc3c389f70e6e) (w 0x3a7634b89670ba2 0x260c372840312ed 0x24544bf8e9d074e 0x20ac34c86a10d2a)) (q (w 0x24bc5548e9b0f66 0x3362201c97b10f2 0x3a7634a8e9b9c9a 0xa0a201c40312f6) (w 0x2fa64b88a1d17d2 0x3c74fc4350a1d 0x259c48a8d050832 0x22740be86970d32)))))) (q (q (q (q (q (w 0x2276273812312e2 0x3a8635385230319 0x64475086150b61 0x4b445e86fd113a) (w 0xf842bd86c70df6 0x257c43c84031d3a 0x34497897b1d2e 0x3a4c4bd8e531552)) (q (w 0x1064682489d92f6 0x1a5c34c8967122a 0x186c00685b11d42 0x15bc00786fb0dfa) (w 0xf8444e851f0ada 0x100c09688bd1d3a 0x25ec554897110f2 0x3a5c4af857b125e))) (q (q (w 0x16c6289895e8807 0x100a44eca1d07e9 0x38c2201ce970b62 0x16c6351800d0a3e) (w 0x16c435f834d1cc5 0x25dc3518aa70c2a 0x38c67488e4d1306 0x38c44a381f317cd)) (q (w 0x25fc4b38915022e 0x38c634a86970d32 0xed41c38a1f1305 0x1a64197897f122a) (w 0xc3c489470d2a 0x4e42a18a150f9a 0x144c4af8e31117a 0x24bc4bd8aa902ea)))) (q (q (q (w 0x208435040038806 0x259c1c38e64942b 0x38c634a869712fe 0x132c6d88ae51561) (w 0xd341a883f69563 0x2ac442a8ba10312 0x25dc71882ff023a 0x344b88e4d11f2)) (q (w 0xf2c0c448559c96 0xd5e7018c5306ae 0x2ac60068ea11519 0x3214362862117d1) (w 0x54c55881ed02f6 0xd5c4c18549117a 0x392429b800d070e 0x38c21abc699122a))) (q (q (w 0x24545ae88f901da 0x21541ab895f0d32 0x39244bd435790f2 0x1a641c9891490ab) (w 0x3c72689771542 0x1a244b8850f086a 0x1a9c0c781531d42 0x2ac64bd8523001a)) (q (w 0xd6c3318aa112ed 0xf9c1f586a10b06 0x21043cd88230fd6 0x297c0078843107a) (w 0xe9c55885370ada 0x1a8c291818f1306 0x251c00689710d4e 0x25da331c97b06ae))))) (q (q (q (q (w 0x1af472a8ab19c9a 0x100c00188550cc6 0x198e554897b125e 0x2a9c1cd85b118a5) (w 0x260c3c48915065e 0x38f474887cd0d32 0x2154331895f026a 0xc43c8357128e)) (q (w 0x24bc4bd8aa90806 0xd5e72e89768007 0x63428a88791cb6 0x100e75086c1069a) (w 0x16c6001851512c5 0x260c1d38e5110f2 0x2aa400684030dce 0xc4b1892f12f6))) (q (q (w 0x1bd45468e4a8807 0x258c4bd8403128e 0x2aa40068ea10006 0x1b9c71a8e508807) (w 0x2a9c4c146638dea 0x394434c83a7122a 0x29e47294aa98cc6 0x251c1ab838d15cb)) (q (w 0x16c443c86631552 0x258c497897b0806 0xc4b18e830006 0x36742f289768007) (w 0x2fd2201c4b91c4a 0x25dc4b58439049a 0x21522d8c5e50bba 0x158c2c940038006)))) (q (q (q (w 0x198c747898312ef 0xcbc4bf88bd074e 0x1e2409a86951b1e 0x101471187cd0e72) (w 0x388c3e487af0806 0x24bc202851112be 0x198e17f86848807 0xe1c4af8a7906ad)) (q (w 0x259c48a86f50a22 0x1a5434b869912fe 0xd5e4978403128e 0xd5e1ab851510f1) (w 0x352a201c5ef11f1 0xa943144aa98c2a 0x2e862ca85a696bb 0x14925f4c6f51519))) (q (q (w 0x1b82642c5570d52 0x1af26a5c4a5094e 0x27dc6c74d9d8d12 0x172411b8ad09c4b) (w 0x38d61d3832e9c63 0x393616f84cd0cd5 0x1e52728c2a30c51 0xd5c4bd4e5395c6)) (q (w 0x396e40b866886af 0x1b326afc7891abd 0x28e43684e5d874e 0x136c04680d09cc7) (w 0x2b96572897a9d07 0x336457283871c95 0x251c32e897b12fe 0x16aa572c97b0d2a))))))))) (q (q (q (q (q (q (q (q (w 0x1a544bd4cd9883a 0x38e63728e389d1f 0x1a5c2e88cd912cd 0x1e544118e550d42) (w 0x38e44c183a707ce 0xd6c747897f15ea 0x23e411389711b4e 0x369e4bd892f15ca)) (q (w 0x259a71cc5d10d41 0x1a8434b85d116e6 0x236c65a4e8f92f6 0x1b946a6496f92de) (w 0x2b9472a8e2a996b 0x3924345897b125e 0x1a3c747882b0f36 0x25ec47c82271b4e))) (q (q (w 0x35346c788bc9a9b 0x3536572892f13ee 0x259c1138e5519b1 0x1a5c2e888f912fe) (w 0x353441086a10d2a 0x39b41924cd992f6 0x277c1ad869711f2 0x38944bd892f0f22)) (q (w 0x10041868c65117a 0x24bc0018c8919b2 0x38aa001c4e715ca 0x23e411485a50d0e) (w 0x25fc4b386150806 0x20ac3cd86950d2e 0x1006572897b125e 0x1a5c4b385b111f1)))) (q (q (q (w 0xc4bd84010d42 0x23e41748a728007 0x5a45f1805d15ea 0x1b9435182370806) (w 0x2d6c4bf89670e72 0x1a5434b87cd1306 0x257c71e81351c76 0x24bc4b884050006)) (q (w 0xd5c4b18ae512f6 0x258c558897b1c96 0x19f2001c97b06ae 0x12b436d44018c9a) (w 0x10162a185808807 0xd5c4b18e57125d 0x28bc4a386a312f6 0x16c6723891510aa))) (q (q (w 0x22f40f98e9b07f1 0x251c1cd83b5070e 0x16c44c18e911cd6 0x21e44978e47122a) (w 0x258c42a86b10006 0x21e21abc97b06ae 0xd5c4af80030a26 0xd5e08189728007)) (q (w 0x16c629b84b90b25 0x1af242ac6f114f1 0x1a8c30a88bd8dca 0x251e3738a10925f) (w 0xc8a4b1c24b0679 0xc241148973822e 0x1a5c48a896711f2 0x296a4c1c0030d32))))) (q (q (q (q (w 0x260c4bd4a739c0e 0x2ac64fa8b889307 0x343a572c55b0db5 0xf5c1a04b5b8abe) (w 0x31960c183589713 0x3182644c2291469 0xb1432c4c6187a2 0x8a4185831e99b3)) (q (w 0x29a61728a689a1f 0x2bfc32382e90cf9 0xba41374d4d8d8a 0x146c22f4da7848e) (w 0x190c2e64e0788fe 0xebc1d98a829c4b 0x8c601b82309c57 0x226a71ec5a3053a))) (q (q (w 0xadc11e4e478726 0x2942724c5b70b76 0x176c6f04e4b8b2a 0xa0c57f8d329bc3) (w 0x13ac08587109a67 0xd461a8818c8e23 0x26ea5ddc6e71775 0x2daa72ac5dd0bca)) (q (w 0x4d41974e57955a 0xa0a736c9f71cd7 0x1af41518e8f8692 0x2c6b64e918d82) (w 0xa41334d6d938a 0xd440ef4e93806a 0x88c179826a86a3 0x17ac7254e9780e6)))) (q (q (q (w 0xb4425a86569c97 0xcc402485009d37 0x20ac410878913ea 0x150427f4e9d8276) (w 0x3a8e0f881729d43 0x234a752cb0f1c45 0x3a9e16f884b00ee 0x1e44754ca131739)) (q (w 0x2a5452185029d57 0x34bc0b24a43884e 0x3ab62648ae69a5f 0x303a757c3c11b49) (w 0x320c4724c0f8426 0x234c2f585ef11d6 0x20843f985d10426 0x154608f85509907))) (q (q (w 0x23b2543c157150d 0x1a5c4714eb18d2a 0x23bc66a82291d67 0x3aca75ac8ed1d62) (w 0x212a75bc8ed0bde 0xb5416f826700da 0x2bd43dd8ab3048a 0x322418f810b06b6)) (q (w 0x154434b88e30452 0x1744476830911d2 0x3ad446c8eb111de 0x3ad64698eb711d6) (w 0x3aca75bc11313d9 0x44c3dd4eb99912 0x15443dd4ebb8206 0xcf4124810b1d7b)))))) (q (q (q (q (q (w 0xa41364ebf8612 0x2f744784ec1844e 0x88470d8aad11b2 0x9b413788b3063a) (w 0x55c025815111be 0x23a419b8ec10f76 0x386e06d81231d6a 0x386c19c80551d79)) (q (w 0x386e1848ebf01b6 0x3ae275ac12f17b9 0x56a70dc8ed1c36 0x2f0a071c24901c6) (w 0x386c469415b84a2 0x8a430a8df49787 0x178c2ee88e311ca 0x156c6294e1b8ba2))) (q (q (w 0x2b2c0eb88f10736 0x16e44724eb98426 0x1e143fb85b89d7b 0x3b0634883229d7f) (w 0x3b0e2f28e1b11d5 0x2b2c50ac9f71429 0x23c42f282131d8b 0x1b9c47688eb11b2)) (q (w 0x2f0c46b86f10dea 0xcc409a88de9d8f 0x234a75cc2131d72 0x3b263508ec39d86) (w 0x3ae4765c9f71042 0x235c28a886f1d8e 0x29fc4694eb99786 0x1a5c4718a8d0d16)))) (q (q (q (w 0x3ae446c83871d8e 0x29a4123826894ff 0x23941148d0f0506 0x188447585d911a6) (w 0x17441c388e90c2a 0x3a9675287f89d73 0x2d6253fca7f11d9 0x7cc1fc4ec7845a)) (q (w 0x22cc1cd8c789d9b 0x3b3e1098d0d03ae 0x160a768c64316d5 0x1fcc6074ed38972) (w 0x237c4698e1b1042 0x23c41d288b318f2 0x2f0c46b88ed0736 0x2f8c17f8d62981f))) (q (q (w 0x31e6474838707ee 0x31e446c8c0f1d91 0x23c435188ed0736 0x3b2471381d6981f) (w 0x235c4768c0f18f3 0xe6c63c4c0f9786 0x23c460788e51da2 0x303e5e188d711da)) (q (w 0x2b2a63ccec911d9 0xe6c5454d638426 0x23641c381d711a6 0x303c41587891ac6) (w 0x303e63c8bc311ae 0x23b26b1c1171cc9 0x1a5c4764e1b9d86 0x91475d8a089c4f))))) (q (q (q (q (w 0x3a9c16f82671096 0xd6c57a8ab305aa 0x48c60788eb11d2 0x8a470d82130662) (w 0x22cc4698e2711c6 0x20ac3c481d7074a 0x2f0c46b88ed18f2 0x389c47188d31ac6)) (q (w 0xfdc6878a68981f 0x238c60788d9070e 0x75c1cd88d31c4e 0x23a463c882b0f12) (w 0x75a607cbc311ae 0x1afc1cd8eb9142a 0xc7c534868b07ee 0x235c47482291a1e))) (q (q (w 0x3acc1c388ed1786 0x237a50ac8d311da 0xcc447881351d9e 0x236476582131596) (w 0x235c607886f142a 0x2aca50ac8ed1786 0xb7c267866d1886 0x1a4c2e1850e981f)) (q (w 0x2fb46418af28b87 0x238c35088d30452 0x1ba447688f10d2e 0x99a579ca15070e) (w 0x1742b7850f00b2 0x4d40b587bb11be 0x3b408f810b0d22 0x7c4193831f10de)))) (q (q (q (w 0x48c46988b30452 0x75c198884b074a 0x1e2439c8817181e 0x238c41588270d46) (w 0x84c34b86a10dfa 0x29fc4708bc311ae 0x2bcc46c865d142a 0x29940eb4c8391da)) (q (w 0xb545e188d707d6 0x205c2648a6e9ac7 0x1a8c47686a1104e 0x235c6b183a711e2) (w 0x236453f88e11786 0x320e64182d515e6 0x197450a8a7f0df9 0x237c2b781e49ac7))) (q (q (w 0x21bc3dd8135014a 0xc9c08b811f0216 0x234c42588b30452 0x303c1cd83a50246) (w 0x1e2440b81d70662 0x1a84471882b104e 0x358c35188ed0d2e 0x2f0c46b82131906)) (q (w 0x2bcc46c8a7f11c2 0x18ac3288ebc83af 0x14bc3ec47bb8426 0x160c2c284fb0a36) (w 0x16e42dd8cc70cc2 0x1eec169824711ca 0xcc4459839b0156 0x234c42589df07ce))))))) (q (q (q (q (q (q (w 0x1e6c3c487f30fd6 0x208441482d505be 0x23b43508ab31056 0x239c46d82130d8e) (w 0x2bd41c988930dfa 0x2bcc46c81d706b6 0x23845e188d711d2 0x75e32e8a1514fe)) (q (w 0x23b446c8ec511e1 0x75c47586f30dca 0x28545e188d70426 0x27dc4108c7883af) (w 0x2f0c46b82131596 0x1794476421391e2 0x285437987bb91d6 0x84c37287ba9097))) (q (q (w 0x28540eb884b11b2 0x84e57586cc83af 0x1a2428747bb874e 0x1084628484b8dc6) (w 0x224e2a086ca90df 0x1612459c5310b09 0x91c6a748d38996 0x2366091850e91af)) (q (w 0x343a44ec1f31139 0x3ac447748db86ee 0x12b421e41d783ae 0x18ac33248df8b92) (w 0x237e46f8a5091c3 0x238e24682a50c4d 0x3a82472c68909ed 0x23a609a88e79c76)))) (q (q (q (w 0x2e9a475c64b182d 0x23c603b88ef85ce 0x14d250ac3ad07cd 0xc3c5ed4a7f88f2) (w 0x2bce1e28dd695d7 0x1b12476c69911d9 0x135c3424bc38c3a 0x23b446a4c798c36)) (q (w 0x2eac5d441d783ae 0x21e64c1887891ab 0x2d720edc1db1b71 0x1ba473e48ed891a) (w 0x2d763728ed09307 0x369a5d5c5d50b75 0x17e47034c838bda 0x235e2f688d69a9f))) (q (q (w 0x25a2647c5d3191d 0x11ac41a49698d46 0x289e6738a26906b 0x2f12396c5f90e59) (w 0x1bd46234bc58dda 0x12762a7849c988f 0x1fa673c5ed1a99 0x138a03ec07d000e)) (q (w 0x307203fc4e508c2 0x12f424e44e387aa 0x13961108cd4893b 0x30760eb80f51919) (w 0x1b1466e86891ce5 0x446aa4c8d8d82 0xe4c5e88a989a9b 0x238c0dc4d55823a))))) (q (q (q (q (w 0x2ba26d3c6c51ac7 0x1bac72f4db98dce 0x386e24486c49c0f 0x1402713c4b908a9) (w 0x39f62138e5f8252 0x333a505ca0b02c9 0x25be0eb82e312de 0x16e2667c3450659)) (q (w 0x109c2db4ea78562 0x3ace09a81669d63 0x1a4a67dc9ad19f5 0xe443624eb98d46) (w 0x1a5c4da4ebb8c3a 0x35c608f8d709d7b 0x7940f381e90319 0x3b1615b86409d87))) (q (q (w 0x26c2764cc3913b1 0xe1c764869b1872 0x3b2e34a89c89d93 0x3b241934ecf939a) (w 0x17bc4764ed1844e 0x10745b985a90072 0xc9c5f883871da2 0x3b4608b8075044e)) (q (w 0x13da76ac40709ed 0x150c4cb4ed7883e 0x15044684ed98a92 0x26c276cced9117e) (w 0x3b764ec8edb8d36 0x26ba76fc69b14b9 0x2ee2770c5e50bc6 0xb945348ee39d96)))) (q (q (q (w 0x1a4476a805504ce 0x3b241ab82290646 0xddc768811702de 0xdde7718b3a82df) (w 0x5cc1f88267048a 0xc8c3488ed500de 0x3b4408b83570452 0x132c586416f82de)) (q (w 0x2c3621d805a87e3 0x2cee2ba84651dad 0x25f20b7c16f1d91 0x3a54764c7c10d2e) (w 0x45c190830d1cca 0x9147644ee385ca 0x45c190830d1cca 0x3b9632886e29d93))) (q (q (w 0x262446181391ba9 0x264a773c697126e 0x3b9c46689411b5e 0x36be2c087e313ea) (w 0xfd40ae82cf1799 0x3b9437c415d82e6 0x122423086c31676 0x5741f784f7083e)) (q (w 0x3b8c13285f1113a 0x3b4413f82e51d92 0x1a2c54e8e650a26 0xc8418686910d1e) (w 0x45c0b783270442 0x2cee34b89c882bb 0xc2c0ae828314ba 0x5bc19382210642)))))) (q (q (q (q (q (w 0x3b7c4e6415d822e 0xffc5f382e514d2 0x119c76b4bcd864e 0x22b429889d897cf) (w 0x3b646d78a8d1872 0x2f9c53483f7077e 0x3b445e681fd03e6 0xc2c348868b1cca)) (q (w 0x2a7419382210642 0x574289811702de 0x399459d89ac82bb 0x9ba5e6c11702de) (w 0x19de03b8b930cee 0x250443283f113b5 0x399476b43f1919a 0x2f9e08b83210d22))) (q (q (w 0x219421384cb1491 0x48c61c8993137a 0x118c0378c8302e6 0x2b3c166867717ce) (w 0xc841868e6507ea 0x3b6437982ff022e 0x22b233bc5130dda 0x30e44ec83f10a62)) (q (w 0x1bb433b81fd040a 0x2a747328ed10de6 0x2274190830b0506 0x8840ae82ff179a) (w 0x7f60b78117064e 0x16c21d84611dad 0x5c41668c831daa 0xae41fb870902da)))) (q (q (q (w 0xbfc5e6828303fa 0xc34185822102ba 0x399419083270d22 0x144c768811702de) (w 0x5be34b899882bb 0x268a0b8c1391b89 0x45c73281fd82de 0x1a544d242b982ba)) (q (w 0x268c15c838707e3 0x1a6c4ec415d82ba 0x19de34a89948573 0x1c262e785ff1769) (w 0x1cb244ec4d70b25 0x1cb6332866b051a 0x3a3a51cca391751 0x6c40d982cd0542))) (q (q (w 0x1b2a535c1e114d6 0x153c5414acf8a96 0x2a5dac1d70a96 0x32e25e6c4d909a6) (w 0x1a3427b4be78dce 0x371609781689b5f 0x3a3e2c184790b01 0x1c025e0c1d71781)) (q (w 0x75c382470183ae 0x1c3e0eb870e8e0b 0x1c32383c1d70e0d 0x75c3b1470d83ae) (w 0x1d960eb87648ec7 0x1c2a3afc1d70ebd 0x75c3ad470b83ae 0x9d60eb82748eb7))))) (q (q (q (q (w 0x34b209ec1d70279 0x75c5414d2d83ae 0xdd60eb83749507 0x1266bc1d719ad) (w 0x75c678400583ae 0x315e0eb8c5699e3 0x38aa6cbc1d71b2d 0x12ec54141d783ae)) (q (w 0x222c28989929c57 0xeb42a486ce9d93 0x1c343ab823e9da3 0x1da63b487d29dab) (w 0x10c0e247d394fe 0x1c343b140438386 0x35406b81c294ff 0x3b7e3a6821c8387))) (q (q (w 0xcf2771c2db1505 0x17ac2e44ee793fe 0x2762774c5950496 0x1a7c4d84eeb8d3a) (w 0x3b4469288429ddb 0xa5433f4ed1875a 0x13243354eef853e 0x2c007881e9de3)) (q (w 0x117a779c99f0022 0x108c2274ef58e1e 0x1a5c4404ef78976 0x6dc0e681b89df3) (w 0x23ae4758dd6839b 0xae137802b04d1 0x222277dc68b0d79 0xa8c0dc4825904a)))) (q (q (q (w 0x2cbc2e64efd854a 0x3a4290818c9dff 0x153c21184fc81d3 0x3c060978a0a8a43) (w 0x3c0e13b827d072d 0x3c1612684390b95 0x3c1e29f85390f71 0x2c52784c2b10c79)) (q (w 0xcfc19d8b158486 0xcfc58a89749e17 0x3c3655686e2962b 0xcbc532ca6513bd) (w 0x47c27b4f0f874a 0x3c4e12585ce9e23 0x273278ac6991391 0x180c35f4f178d2a))) (q (q (w 0x13c21e4f198bfa 0x3c762f485c89e37 0x3c7e2e480590b8d 0x248a744c4391d11) (w 0x5243c74f218d32 0xe1c35f4f238282 0x1a5434c89cd1246 0x38ba792c5fd0c06)) (q (w 0x1ba478c4f278e6e 0x3c6613f89cd1772 0x17f430183f30d85 0x1af21f9c9cd1e4a) (w 0x2722794c6030bfa 0x109c22743f387e6 0x180c27386929e57 0xfca796c3090c02)))))))) (q (q (q (q (q (q (q (w 0x10842e643f39d96 0xd042108a569d97 0x1a5c67d4a578b9e 0x272448385eb1e5f) (w 0x119e233846d08e2 0x168a798c4210b8d 0x13fa118c5a50462 0x108427e4f33826e)) (q (w 0x43c081818c9e6b 0x1b8c1eb88c89e6f 0x17fc30185370a86 0x35d609a8d749e73) (w 0x3cee2a08e3b0a05 0x3cf61f58ca90f21 0x1b72611cc230d41 0x1a5c4d64f3f8736))) (q (q (w 0x26b452e85a49e83 0x18042fe828104fe 0x18042ff8c4094bb 0x3d0e3c4832c9883) (w 0x29744914f459056 0x241c7a3c6990d2e 0x119e2338f499392 0x3c4e30085ff1e25)) (q (w 0x21841808a031389 0x3d2e50984671372 0x384a7a6c145067d 0x119c4dc8f4f884e) (w 0x27442b786e288cf 0x3d4e18483389ea3 0x23227aac1510f1d 0xe6c1d283a71ea2)))) (q (q (q (w 0x2b927a8c5ff0c06 0x1d92572c5ff0c06 0x2a0a7abc35d06ca 0x3d6e1b08f5986da) (w 0x3d761cd81230681 0x3d7e217813b0a01 0x3d862ff86030db9 0x1e6c7b0839b07d5)) (q (w 0x255416a86a11056 0x27247a485d107e6 0xb5461189c89ec3 0xfcc7a485d112aa) (w 0x208c35089c89ec7 0x174426485830fce 0x17fc30186e30a6e 0x19e47b1839b138a))) (q (q (w 0x1b8a33ccf491ec2 0x1b9c7674f618ac6 0x3c5a33cc679133e 0x3cfa33cc6791e52) (w 0x25ca767c5ff0c06 0x19e44e449738612 0x174416a8c228cf3 0x19e44e883a71e92)) (q (w 0x308e1f989551392 0x24f434c8f2d1245 0x308e4e48c231e7f 0x36da7b1c0850191) (w 0x3d2c4104f658736 0xc1c05d83050d42 0x3d242e8827b04fe 0x19e44e889c907e6))))) (q (q (q (q (w 0x241c2f78f4084f7 0x24f2182c9c91e92 0xe6c1d384671b6e 0x1a84410830504f6) (w 0xfcc4aa89c90ba2 0x308c4c7867913a2 0x97c7a3427b9e92 0x20843f985ba84bf)) (q (w 0xc1e3b2880e860b 0x97e13d825f120d 0x2a0a13dc059087d 0x97c4e443f38c62) (w 0x119e5648e6a84bf 0x15043168dff1125 0x2b2608b83208cf3 0x4d41d389170da1))) (q (q (w 0x1fcc7584c238a82 0x3cec2da8aec9b6f 0x4d41d38c230a82 0x3cee10a83189bff) (w 0x2a0a7a0c5491471 0xfb2305c60b0c12 0x2b7c5d44f4996c6 0x14c21f4adf884e)) (q (w 0x3d9e01180049e97 0x1b2a7b4c06718ad 0x33c27b5c5450c6e 0x1c2c3ff4f6d8046) (w 0xc440a58b848fff 0x11ec2c24b8589d6 0x3c827b7c4c108ae 0x26b42f78a5d94ba)))) (q (q (q (w 0x1c143b749ad9392 0x3dc6171806700c2 0x241c4e28b3b1359 0x2cee1d086cc935b) (w 0x24f446483d71ec1 0x180c27f8135025e 0x4cc3874f618bfe 0x10847894f738252)) (q (w 0x26b45d484fd1372 0x284c4fa89071e27 0x3dde78a89229eeb 0x27243508f751041) (w 0x26e27bac3a7127a 0x3dd42e885d91882 0x26b44e483a7127a 0x1b9c7674c41920e))) (q (q (w 0x3c92620cc4113a2 0x3cfa767c9550dea 0x3d1a792c9c91ea2 0x3d544f34e399c72) (w 0x3cfe30086031706 0x24f450989f51e25 0x241c71c88211cda 0x2742789c9c9110e)) (q (w 0x27d46208f131ec2 0x221c4838e391042 0x27344e48ecf1392 0x2b963738ae49883) (w 0x38e4654cca91041 0x274479289c9120e 0x31044c78ecf15ca 0x2b964e6899f1392)))))) (q (q (q (q (q (w 0x2b92620c0570879 0xf92572c9c90d2a 0x38e61b683e585ba 0x3b3e335828d0cc9) (w 0x1a846fecdfd1051 0x17442ef8a5c9e27 0x27244d68a5d920e 0x3d1e5098ba89e4b)) (q (w 0x2b944d68f251e25 0x278c1f34ae59392 0x32a665486a09e27 0x1b6a7aac5310b01) (w 0x17fe2ff86030dce 0x3cfa7b0c47f0cc9 0x3c5449183090aa2 0x154c46489070736))) (q (q (w 0x2b9429b85ff13a2 0x1bd41ad895507ce 0x17f43018f290d86 0x20ac3cd899f139a) (w 0xf9a2ffc9c90d42 0x27444aa8f15874e 0x1b0c37386f506b6 0x1e6c2ff893d1e52)) (q (w 0x17f430186a11056 0x17fe4cf89cd1392 0x263a794c2d90ec5 0x17fe4cf85ff0a22) (w 0x3ce62a08f3913a1 0x3cfe09a803f0661 0x25c42fb8cd71639 0x14e429f89ad110e)))) (q (q (q (w 0x1b0a7bac01915ca 0x13142c2852f1152 0x3dd27bcc5fd0c06 0x4d40b281691e7e) (w 0x1e245728f39127a 0x1fac7bc882b0e72 0x221c4e486a11052 0x17fe4d689cd0bfe)) (q (w 0x17f43018f511e25 0x25545dc86c2910f 0x263c796893d110e 0x17f413f86030bfe) (w 0x2724350882b0f36 0x29744e48f21139a 0x1d4a2ffc9ad1392 0xe6c1f348878eb6))) (q (q (w 0x272434a85fe935b 0x125424c844e8bff 0x8fa572c40f14bb 0xe843b14887910e) (w 0xf0c1fe4f138756 0x3ce628a85fe9e5b 0x28240b9806f016d 0x3cdc2ff846d04fe)) (q (w 0x17fc2388b0503c2 0x2de13f828107ba 0x3ac2140c1170bfd 0xe845da4b058c5a) (w 0x3d4637a8e6e9e6f 0x3c8a4cfcf39133d 0x3ce618485ff0aa2 0x6e278cc6951e31))))) (q (q (q (q (w 0x376c4104f758066 0xc244b189b90d42 0x27442a089071e72 0x21824dcc9c9133e) (w 0x126c7478f3d1dc6 0x2dc15b8af703e2 0x23247a286d118b2 0x35cc0b883a70246)) (q (w 0xf8467189b9127a 0x15cc2ff89710bee 0x13e4238846d0af6 0x208450989f50a82) (w 0x274435088290fd6 0x2de48389c9133e 0x241c05b815d12a9 0x2de4cf857b0bfe))) (q (q (w 0x3dda236c4971505 0x13ac55a40b7816e 0x180c75b8f230d26 0x241c18485ff0c02) (w 0x22a2238c9c91e42 0x12fc54186c30a52 0x17dc30185830b02 0x267c7bc89710bfa)) (q (w 0x14fc29c8a828c03 0xab416e839d0c02 0x25c42fb8ab307ce 0x1fac7bc882b0f36) (w 0x11c449e86a11052 0x180c4f1899f1392 0x271478b89230bfa 0x22f2300c9c912aa)))) (q (q (q (w 0x9622fec5fd0c06 0x89c13882670bda 0x282409f81430f1e 0x17fc12f827f00ee) (w 0x9fe6d8899e84bf 0x2a0a263c52d098d 0xf9c15682db073a 0x1e6c4b885f71566)) (q (w 0x11c449e86a11056 0xe8c1f546039392 0xd841b6876505ae 0x14e4263845f0c06) (w 0x97c430827f0a7e 0x241c2fe89cd0502 0x1fac46e88c90c02 0x20ac414879b0f12))) (q (q (w 0x25c42fb89550d42 0x24f405b89c9133e 0x248c78c892308e2 0x1c1a05bc0b71392) (w 0xaec2dc425f8276 0x1a6405b427f8566 0x25e435040b79392 0x263c28985fe8503)) (q (w 0xa4433640b7816e 0x11c6027850e8523 0x2da263c23504d5 0x125433540b79e4a) (w 0x158c5f34495893e 0x26fc55389c08bef 0x158c70345fd914e 0x18061c38e468bff))))))) (q (q (q (q (q (q (w 0x270a301c3cb192d 0x28bc4a2478f8cca 0x16d419948619286 0x22f616f866c9153) (w 0x24aa464c22f0f7d 0x22dc494891b0bee 0x86418c49079222 0x43c560421986ca)) (q (w 0xe1c37a83fe9247 0x25565188872927b 0xa0a4b8c2550b95 0x2dc19d83bb0782) (w 0x124c24d866492f3 0x126e103893c8927 0x16a24c7c6470b9d 0x29402d499f8c42))) (q (q (w 0x17a43218c1e9373 0x272605b8e56938b 0x1d7a4e6c0b71559 0x26924e8c39f0752) (w 0x28c64d3891b145e 0x25da553cce51241 0x28944ad49778dde 0x24a44978924944b)) (q (w 0x314a55ac92b123a 0x1af449f8621155a 0x2ab605b86a31b96 0x269a560c3c5192d) (w 0x1b9c4a64be78dea 0x2f9c4ae4c978dd2 0x190c78e4be7992e 0xf1436f4c978b2a)))) (q (q (q (w 0x2186430891099c7 0x24d44a68cd51235 0x20c0cd4ce5934a 0x391e0a487d48107) (w 0x2ffc5a28c0d0282 0x26cc4a189dd0612 0x395e05b8929111a 0x244448986a319c5)) (q (w 0x1a1c2d14ce39256 0x244c3748ce29dc7 0x19446dc4ce39256 0x3c5e2f485a29b73) (w 0xf9a78cc137065d 0x165478b4f1d8332 0x247c50d89251e2f 0x2dc1df4f21923a))) (q (q (w 0xa0e05b8282877f 0x2872054c0b70151 0x2dc2394a1d816e 0x2c8e05b8b2288e7) (w 0x2cf257fc0b715fd 0x2dc1c44b3d816e 0x283605b8a0c8713 0x2efa54fc0b7153d)) (q (w 0x2dc60a4bbf816e 0x305e05b8c16982b 0x30ba57ac0b715e9 0x2dc5834c2f816e) (w 0x300e05b8c02960f 0x25d2606c0b71819 0x2dc0054975816e 0x2f6605b8bd88017))))) (q (q (q (q (w 0xbda54dc0b71535 0x2dc00742f7816e 0x4605b8010801f 0x352265ac0b71969) (w 0x2dc6a84d49816e 0x34de05b8d369aa3 0x360a6abc0b71aad 0x2dc17c4d83816e)) (q (w 0x2f1605b8bc485f3 0x3822609c0b71825 0x2dc1bc4e09816e 0x311e05b8c4686f3) (w 0x29a2748c0b71d21 0x2dc6734a69816e 0x34ce05b8d3299cf 0x29aa5e6c0b71799))) (q (q (w 0x2dc6a64a6b816e 0x3c2e05b8f0a9a9b 0x3bfa786c0b71e19 0x2dc5974eff816e) (w 0x23ae05b88ea965f 0x24aa05bc0b71629 0x180e45b89130c06 0x21b258ac13f0fa9)) (q (w 0x28ae515887f03f2 0xcfa791c00b1059 0xe8c3b14f2582a2 0x3dde6008f0c9e73) (w 0x189a518ca311299 0x345c361848d1dfa 0x444044f798372 0x443ea4f7b8016)))) (q (q (q (w 0xe4c3518f789efb 0x44007880a9ef3 0x7b44234f7f8016 0x1402640cc8103ea) (w 0x3c7914f818842 0xbc41df4f238022 0x16927c1c3f907fe 0x17bc7c2c2250c32)) (q (w 0x291c34586de9f0f 0x29a27c4c14507ae 0x2a3c7c18f8b86f6 0x3e0e37488b703e6) (w 0x1efa5e2cbc51515 0xff27c6c00b0022 0x1ba45e24f8f94d2 0x11f43324bc5870e))) (q (q (w 0x3e461728a9a88fb 0x29a249ec387127a 0x3e4e1ff83f90776 0xdec60b8a691889) (w 0xf647204c459f26 0x3e561ec82829c83 0x50c059835103c9 0xce40e480e286a3)) (q (w 0x2dc141830f06b2 0xd666618e4881c7 0x2e82661c0850071 0x3c7be4ba18bd6) (w 0xd943b14f7d8016 0xdbc44a4f9786ba 0x3e6e0a587c09f33 0x39127cec4290a01)))))) (q (q (q (q (q (w 0x1a8c7bb4e4587b2 0x22c04686269eef 0x3b927cfc1b90d86 0x39146174ee587b2) (w 0x3e7609d8f9c9c8b 0x211a7d0c6e51211 0x21227d1c1e903e2 0x21267d1889103f6)) (q (w 0x2e827d1c3610501 0x27346d24fa58452 0x2bfc17380c69f4f 0x2140d881b903aa) (w 0x3eae05580c69f53 0x3eb63738aff1459 0x2a4a7d7c3d51d21 0xbd41414a938292))) (q (q (w 0x5ec1414fb185d2 0x6e40d9808b1f67 0x11ac7614fb595fe 0x22e2761ce9b0cae) (w 0x17dc45a4fb783f2 0x2cb27dcc90d11ea 0xf341414fbb8452 0x3e2c7964fbd87a6)) (q (w 0x1a2c1148f9e9e5b 0x3e2e1c98321064e 0xfdc17282f101c5 0x12c42ba40e3878a) (w 0x2da2bacc5316d6 0x248c47940b7939a 0x16a491c8f5112a 0x1b0a7cfc2450162)))) (q (q (q (w 0xa743624fbf9dfa 0x246c64489989f83 0x3f163288b6a9f87 0x20ba535c17914d5) (w 0x1dc03a885d06ae 0xc44416482f80de 0x391e72389429f8f 0x258a7e4c06f1f3d)) (q (w 0xe8c1964fcb8622 0x19f2762c6411d8a 0x3f362f6864305ea 0x3dea7c6c00f1f19) (w 0xeec1414f7b801e 0x3f4618489629f9f 0x2f8657f8be10505 0x3f4e4b1868f14a1))) (q (q (w 0x29b27eac2b3047d 0x3e2c11080990d16 0x27a419381b90642 0x29b67db893493d3) (w 0x3c9249ec6f51279 0x3cb47c94f258492 0xe1c5e88a8c9e5b 0x3e2e02e826697a3)) (q (w 0x3cb637a81f91e59 0x2872535c13f14d5 0x3b341ff8f9385e2 0xdec5348c149d9b) (w 0xf047e74fb78716 0x91403782669f9f 0x9bc2f782349faf 0x17bc33e4fd984ce))))) (q (q (q (q (w 0x3f6e492891d1436 0x207a7eec759047d 0x1b327efc14b02a2 0x8847de4fe18c6a) (w 0xf4c5554fe3965a 0x9342f5826c9fcb 0x3f8e57a8fe29fcf 0x2bd27e1cfc31269)) (q (w 0x2d247744fe99556 0x15847914feb9c96 0x19c42e64fed8ab2 0x3fc626885929fdf) (w 0x2c9c1414ff38de2 0x18d43334ff59f7a 0x3efe57f8fbe8ccf 0x1a3c1a083d31f7a))) (q (q (w 0xf4c7214ff78d0e 0x390e52885c91692 0x3b8a7e9c5ed1fa5 0x3b8e6e585ef0c2a) (w 0x3fe6015823504d1 0xfea7fdc479089d 0x3ef46d24ffd85f2 0x5440a5897c9b4b)) (q (w 0x40065a485c89fff 0x2c1a801cb3f0cd5 0x25e61848b4512f2 0x3abe1848eaf06ed) (w 0x9ba802c8411751 0x8945ac50079e36 0x4fc0a1897ca013 0x403632385c8a017)))) (q (q (q (w 0x403e26984d910ad 0x31861418b2118c1 0x215a6e7cdcf1c45 0x374434150118ac2) (w 0x40562b08ff2a027 0x259435e84850b25 0x405e35186e70ac6 0x13fa80cc56910ad)) (q (w 0x1344be4e3b9c76 0x326e0368c9aa037 0x169280ec6f11b95 0x2f2a80fc6150bde) (w 0x18841414bcb8726 0x408e5ac8282a043 0x408a5eec13917b9 0xafc57a8d0f17da))) (q (q (w 0x2d7a687c26d04e2 0x7fc1fa4b5f884e 0x409609f8808a047 0x409e03a806f0fa9) (w 0x40a60878b3d064d 0x2c02815c79b1039 0x8a4687502d874e 0xc2c11082829a1f)) (q (w 0x2cf4817c321064e 0x326e1798c9aa063 0x18c631882390b71 0x2fba819c0070469) (w 0x40d640a806915c6 0x244a81bd02b07d5 0x215a81cc897071a 0x2d440b4503b82fa)))))))))) (q (q (q (q (q (q (q (w 0xfaa5a8c06905be 0x1954371503d85b2 0x2d0c42b8571207f 0x34e40b450418d22) (w 0x410e3d784549a73 0x1cba617cd59185d 0x1bc2064d599e9e 0x17bc687901f00ea)) (q (w 0x215a822c22906ae 0x407a823c5570abe 0x15c480c50498b2a 0xa0c597900ca033) (w 0x3852825c6870d4e 0x3ec48034e3f9c7e 0x3f4c18789ff095a 0x1f824b1c24b12c6))) (q (q (w 0xb643334fd380de 0x401e03081668ccf 0x173258ac1431629 0x193c21e504d8c56) (w 0x79474d86e2a09f 0x3bd62148ef4a0a3 0x4092785cfbd1e15 0x38842dc50258286)) (q (w 0x388615f82588b73 0x387a829c2370661 0x1ffc3084e1f884e 0x415626785848fff) (w 0x2c9a740ce8113a1 0x134442b4b2787a2 0x416638389d0a0af 0x3d2603482df1e91)))) (q (q (q (w 0xff282dc3d30681 0x2d8c1f3505d859a 0x6c60be81b096c7 0x17c2826c4212099) (w 0xb7c1f5505f8496 0x418e40b866ca0c3 0x419617982e70505 0x419e2678a3f20c1)) (q (w 0xfb2834c70d1e25 0xe8c53f506b85ba 0x10f42e74a7f873a 0x377616f8ddca0db) (w 0x2daa79cc39d1e71 0x3e3a837c65107b2 0x3b341c5837b143a 0x1a1c80f4ecd83e6))) (q (q (w 0xd6c0dc4f8fa03a 0x41ce2a98f00a0e3 0x1a3c187900d0505 0x353283acfbd0682) (w 0x3b8c35284d109ae 0x3e3e80e8f8f1262 0x276a83bc01b0631 0x41e629b85531582)) (q (w 0x38e62286a301c5 0x1f0a83dc4cb08a9 0x352283ec13f0286 0x2f3a46bc8d715fe) (w 0x4bc0b24bcf85be 0x41fe57f86c09a93 0x2cfe3328b3f0b05 0x3edc1ff8f9307f1))))) (q (q (q (q (w 0x1c5427f4f9383f2 0x3ede1608a9a8e2b 0xefa840c0530879 0x420e36f89839306) (w 0x1a8c36e84b118a5 0x421e50e83faa10b 0xbda844c0db0679 0x7d45ec83fd06f6)) (q (w 0x18741df4bd98786 0x2f6e5ed8282a117 0x1afc1fb861d1439 0x2d748458a5a8d7f) (w 0x422e058828294b7 0x42364d885e113a5 0x375a847ca6904dd 0x19442e44dd78ca2))) (q (q (w 0x41261149048a123 0x40245348b2f04d1 0x424e2ca88db0452 0x128c4408e950879) (w 0x1a0c33e8eff0c2a 0x2cbc17f8c170c8e 0x195a74ac37b0716 0x19e44d15095858a)) (q (w 0x4266162815aa12f 0xce2800d0010b95 0x92c272909b9f9e 0xefc6eb509d8612) (w 0x2f6a6ebcc170716 0xcc25edc34104a2 0x13947e74ebf9d7e 0x3ff650e8ffc89cb)))) (q (q (q (w 0xfea84fc04b00f1 0x4bc5364f919f22 0x3cb44614a6d826a 0x90c7fc50a19332) (w 0x428e79688b69ff3 0x42964d785d91351 0x3f32554caa905f1 0x2cbc8484fcd8c3a)) (q (w 0x194c2e450918506 0x1a9c6488283165e 0x3ef45ed4c918d4a 0x429e30e828297b7) (w 0x1a1c3538d1b0d8a 0xf4414150a98d82 0x42b61778ba6a157 0x173483a81510879))) (q (q (w 0x2bfc0f78251202a 0x42c615f867ca15f 0x2bac14150b3a01a 0xe5432589c895d7) (w 0xb2c85850b595fe 0x8c414a85a4a163 0xa5611b904c8463 0x297a7cac3d11f29)) (q (w 0x346c14150b79426 0x42ba85cc6870d4e 0x42be57f83950c8e 0x37d285dcfbd03c9) (w 0x19444e44df58bd2 0x11ce7de8472a17b 0x408285fc2a91505 0x3ef457550218d4e)))))) (q (q (q (q (q (w 0x1af2575c6c30c42 0x15a47bf50c18c3e 0x43162428964a187 0x2bfc36090210d89) (w 0x431686286bca043 0x10f282dc25120b5 0x19642e485c704aa 0x18847e08b58a18f)) (q (w 0x43265e68d9e9f83 0x3e5a865c6c90cd5 0x39b439750cd85b2 0x4346328815aa19f) (w 0xfb21f9c62f07e5 0x4345a750d3947e 0x63e28f818e969f 0x2d405882d120d9))) (q (q (w 0x31de0198c76a1ab 0x409286bc3090aa1 0x1b9c5ad5025828a 0x31e63788c7896b7) (w 0x32d22ffc1f70bfd 0x1ac479050d98ade 0x318659e8c609e43 0xd4285ac6e52169)) (q (w 0x9dc7bb4351801a 0x182e2fc860a9eef 0xfca849c5eb2125 0xb2486a43f38bf6) (w 0x3a9e11c8ea6a1ab 0x38a4f4c39313d1 0x17b44b140e38dd2 0x32463438c9092c7)))) (q (q (q (w 0x235a820c68b2081 0x4746f848d78bda 0x175c7584df18726 0x326e0f58c9aa1b7) (w 0x29aa1a8c46b06a1 0x1bd47c941018202 0x3e4e1ec904094d7 0x3ea2575caff15d5)) (q (w 0x36e47484fa983d6 0xf446a8504198a6 0x1b1435390a687a3 0x429e57f8d518d82) (w 0x1a1c35390090505 0x54478550dd95d6 0x437e114901e9e17 0x215a870c06902d5))) (q (q (w 0x92c72150e38caa 0x439634583409c87 0x40ea808c5592021 0x40440f281e1016a) (w 0xf4c87286c30c3e 0x22b40f790dd0486 0x429a81dc35b06ce 0x12b462050dd9c82)) (q (w 0x258e7748e4b12c6 0x2fe67de8bf91fe9 0x2d72620c5631969 0x1b94351906f07a2) (w 0x28ec85e8af49feb 0x1c6439750e794c6 0xc1e1838640a1d3 0x782875cf4f1379))))) (q (q (q (q (w 0x2e2c83050ed82fa 0xf6481f4b8b899e 0x134c2c9503f8ae2 0x43c631a8a60a1df) (w 0x43ce0f790110b25 0x1ccc79fcf3f02d1 0x43d63c8879513ee 0xe9c31c8d5f1b29)) (q (w 0xb7416c87649abf 0x43e657a902ea1ef 0x3f4287dc6530879 0x178c48050fd8246) (w 0x3d1414a86d0a1ff 0x284c4fa854115ee 0xcea14ac3a71042 0xe9c47a51018d1e))) (q (q (w 0x165471e8df4a207 0x2d747e689cc9c7b 0x61c2924fcd8dca 0xd041cd86d0a20b) (w 0x172c2e6868f0c56 0x2bdc27f84210246 0x441e2a089f51426 0x1b9464b825b1309)) (q (w 0x339a4c2c6151bea 0x4402884c6f10c2a 0xadc76a510b828a 0x33366668164a21b) (w 0x2b0e1948eb71585 0x31f657a8c7d0505 0x3ade2f185dd1351 0x191c6418f1b1dfd)))) (q (q (q (w 0x30d48524eff84fa 0x429634386c0986b 0x35b2887c2cf1fd5 0x11345254d6d8aae) (w 0x160a224c5410892 0x27d43f78af7088a 0x11240b5872f0e72 0x43c43b144498a82)) (q (w 0x43341ae83651e26 0x400e80185829497 0x14dc2a085430c05 0x43c64f281648c07) (w 0x1a0a888cdd7143d 0xbac54d51138c8e 0x33a40b5511587f6 0x1a8c4b08a1099d3))) (q (q (w 0x445e6f5890a92c3 0xfea88cc5431e01 0x446e1c690a705da 0x269a88ec2510505) (w 0xfaa88fc6f10dca 0x3c4c866c3e7219a 0x21408d81b8a243 0x449605681e4a247)) (q (w 0x129406751278ac2 0x16a2894c0ad03ca 0xffa895c61f0832 0x8d27dbc3f91f6e) (w 0x8d6134802b053e 0xee2896cea113b5 0x15046ea427584ea 0xb0616082828773))))))) (q (q (q (w 0x3512897c4f90a2d 0x2ae435e8c7909a2 0x42a483a82a305ea 0x416c5a44d458496) (w 0x429434585c914a2 0x390a898c24b0d82 0x26c42ca912b2022 0x48c18c869f042a)) (q (w 0x44ce09788cd0bee 0xf9c03382dd20d1 0x1cdc3c9816b07da 0x2592834c77d0ef2) (w 0x164c343859509b2 0x44d60fb85f71c86 0x25ec4e390692265 0x17dc4ed81330252))) (q (w 0x274c7a4886503ee 0xd6c834c12f119a 0x249c4ac8d452262 0x4bc46685f70246) (w 0x44ce2f58eec9a8b 0x3bb26a2c9271a8a 0x13e485490af1f1e 0x10af924e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,19949194611137382822494212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,99515802632220),(19,515044718053547161499015979150),(21,1044931881915957381),(33,10551960982613777399815),(62,92369178460297),(63,131956429430928),(65,47193029724323313617874886896212115460),(84,4422080338314117699579800034803847),(91,1148518521837527190),(94,72844237712862870622011528),(113,631425892489710327135999434904),(116,116010960257179),(128,8191075032089131950227),(158,212945636025492529259076435972),(173,8781695141208258961583),(174,1008912431551160473),(183,125359358943328),(184,1540300897387995167),(199,1004404982089474194),(216,8080394567646874599564),(225,10551960982613777358867),(227,67962582286406772106685809587392741382),(230,8228094621026117386380),(231,62870636590030026458628232),(233,8227964015537009361036),(235,2576128490155799620174094440783916),(237,122607224676495),(254,15302656096),(264,1315106070263537668),(265,170982581846078),(268,11363649248705133256724),(269,1315079681447600132),(270,1315106069726666756),(271,869295344739147911),(280,71335183677961894102442152),(282,71637415128336662732808358),(286,1324087980348203014),(287,1324114368627269638),(288,1324114369164140550),(303,119989097627488584571437060),(314,311992928758686608703401328670),(317,126457663250599),(319,1612345848116011055),(320,544992733879058492),(321,12483674284),(328,111225344837124888237309997),(329,126034501461787381667758092),(330,933476915841682148304714473527),(343,10551960975468025602070),(346,170427993677839),(348,16912416869),(350,126941269622481847775969294),(352,105015844151468),(379,106115355779217),(380,132504104681649),(386,1697914241036107814),(387,311994441502579288907440308268),(410,29319661219447290957447199),(424,67103020661321796974485639),(426,100067639189659),(427,1031423831812808851),(428,108209708009455643145977879),(442,307041168527758110209454997532),(443,106115557138606),(444,1153027618150523025),(452,106115557081245),(472,1720444882952609823),(476,572010485164728342),(479,140200686117036),(488,5192928284428645720605370663420063),(498,11806425149670295044141),(504,138553498476640),(505,279808000370424893023302664236),(512,77380144848956864486310063),(513,9445881521098123239623),(514,1585320401323089951),(515,108311694327940),(516,109411205955716),(517,116008275722372),(518,124804368744580),(523,1459221259950268420),(527,125358017388676),(536,12027736550504854511622),(541,126458200178887),(542,117661570228358),(543,126457663250566),(544,126458200121478),(548,4685945926015252635668),(557,9445881514501254799550),(559,15053020595190753755202),(561,112709740839044),(563,3210026236890128506905),(564,113809252466820),(566,2251609936497483573855380341899308),(567,120406322233476),(568,8191322758105713942663),(569,1040432130780553366),(574,111225344864159681416372293),(576,129661279064764051601522700),(585,13577312604388730724423),(586,13577312602189103489072),(589,9335065917328211706009),(590,1860056472676393039),(592,33249297426092078395867158),(611,4706083583113257583045430704406660),(625,9445881510650816422063),(626,9334921801040758481065),(632,1126021967331434643),(642,3468379737509561810964),(646,14966907031),(656,188025011888207),(678,122407650373614628820762655),(680,99517749076101),(682,105785658223679725256687646),(698,633902378470176560832933511326),(715,15436906723),(728,1153045210403168337),(732,4685968447862754230310),(736,131407277514886),(737,619042261483807790925434208406),(763,1148557008301383839),(766,77379738772830983683883036),(767,1148550411231420561),(768,1139514621720789020),(769,76471199355393227235000372),(773,279807395833728110513388732462),(776,13429734148748914294828),(777,13429788191944442740780),(787,1080994217999302828),(788,1135039063399170220),(792,13208377720715449131055),(798,13503521126143398363182),(799,13503584177088541343790),(800,13503584176538181550126),(811,1080995317645164718),(812,1144046262788145326),(813,1144045712428351662),(817,77380144848956864553558185),(819,111225861386506744799698991),(827,138552827387990),(828,572019281996030039),(829,77380144857964065217847501),(855,1144052860663316666),(863,633901773896662836524113854623),(896,1751936540138848260),(897,4685720713594532995080),(898,1769950938648330244),(899,1787965337157812228),(900,77077544414117043620905126),(901,1751958533056086060),(902,1823994134176776196),(903,1842008532686258180),(904,99516138307731),(905,188574767759422),(906,423386197419933718),(907,3547445),(908,227052842434582),(909,3318029),(911,3318031),(912,3350799),(913,3481873),(914,3547409),(916,3252501),(917,1585336894333083677),(918,500916249433740747871160036878566971506754),(921,3449113),(923,3514649),(924,3547417),(925,3318043),(926,3350811),(928,3416349),(930,3514653),(931,3547421),(932,3468280650071825137689),(933,3547423),(935,3252517),(938,3252519),(940,3350823),(941,1769972931565568044),(942,128452426897000134244352014),(943,1783483730447679532),(944,14352044320389790793794),(945,1819512527466643500),(946,1842030525603495980),(947,14499618272979467206722),(948,12876304794493026664514),(949,14942340130748496445506),(953,9445881516150522241214),(954,11252991316006586122306),(956,3416373),(957,3449141),(959,1031427681043259565),(960,6936696435076882399379),(961,3449143),(964,3547447),(965,67102393472023290447011975),(966,702630269400129597),(967,111230030337156604477898832),(973,3547457),(974,3252549),(976,3285359),(977,3318085),(978,3318087),(982,3023177),(983,3481929),(984,3514697),(986,3318109),(987,3318111),(988,14610298737421724516418),(989,1400689310483095607),(990,80273342496875),(991,92368775725188),(992,1026900988382969956),(993,864771401797632064),(994,227055460081686),(995,3449175),(997,188574767890526),(1001,2515281262251981717995589676318748),(1002,1134987379439861884),(1004,2555846082063747991168796903096350),(1007,1143994578694602878),(1008,1080944183911415920),(1013,3514721),(1014,963850593599782998),(1016,3416421),(1017,3383655),(1018,3449191),(1019,3481959),(1023,277331515939669825596911108140),(1028,819735405523927094),(1029,1035908187637710950),(1035,3481969),(1036,684627416702812184),(1039,1008886589873487968),(1041,3449209),(1042,1080947483116970008),(1046,810728206269186100),(1047,6678482547141717557264),(1049,3416445),(1050,557135889458790364289495687303),(1052,14130714927699797540944),(1053,7268863929193220677766),(1055,233104988815454),(1060,725163654659670032),(1061,77077802650529023699435670),(1066,1139543212245655740),(1067,119860593524856),(1072,7121262936861622845492),(1079,968389378672681031),(1084,548888),(1085,887309742174822532),(1091,32040297616812779986280454),(1097,1720444884026662999),(1102,9445818456959444689056),(1103,824242854582845560),(1108,93695846661227923003334678),(1113,1585335794821365789),(1118,111225344855152482161532945),(1124,8449424029661579591814),(1129,193520556802065),(1130,1616862092798517342),(1131,77380587593332081292550301),(1132,999917328870719511),(1133,1031430430090764457),(1134,1396163717603188767),(1135,574474002033391384641664237702),(1136,13577880060690827116624),(1137,131957302001805),(1138,16845930644),(1139,4685909891719199383574),(1140,4685909891719199383577),(1141,9408979020801700774077),(1142,138554573168781),(1143,62870599741582824055120008),(1144,62870599741582824055185553),(1149,238048428613654),(1155,54406311020664021645164574),(1163,210560637919254),(1169,9334809190150695190556),(1175,140204713058533),(1176,5192923329040936208371049727074460),(1182,9335065917328211648672),(1187,140204713017569),(1188,623994626029937016361509421204),(1194,7121127828872801714200),(1200,140754603188397),(1201,8892371100950370640041),(1202,9445872513900076630220),(1204,9408969986663605567636),(1206,99516809379987),(1207,2271773491464582780496249394085892),(1208,8560329705973257527431),(1209,100617461989529),(1210,1148518522240204950),(1211,9408852901870192296095),(1212,1144014922813980820),(1214,80273342496888),(1216,1035926876180766772),(1217,1148557008569901247),(1218,9408979020804251230377),(1223,8892371099300029391014),(1231,9335083949869669654692),(1238,175934678769724),(1244,59847953106111429574983815),(1250,1148550411634647238),(1252,9445881522748464226476),(1254,140200551833772),(1256,14610298723676822274079),(1263,1441187618913443871),(1264,188023401332823),(1265,139105000063037),(1266,2892057),(1267,104465887043734),(1268,76473413343025127910252692),(1269,1720444883153903647),(1270,824258248953725061),(1271,3468379737509561810952),(1272,108313439240333),(1273,12618009843414641926169),(1274,3383639),(1275,3383607),(1276,2287643984011888607240),(1277,154485544902678),(1278,279253415144636436),(1279,1071984270166614182),(1280,1261055728110739476),(1281,1720444884228038718),(1282,72544293883936524698296489),(1283,65892360838755939798630540),(1284,6235715653377287422097),(1285,423386195406536724),(1286,68009604521225754697244822),(1287,1396163717401862175),(1288,140754603188460),(1289,3383679),(1290,1441221704109490207),(1291,572008835561537558),(1292,69824827285535),(1293,8744567407048492089396),(1294,106115691282591),(1295,140204712665276),(1296,725145517147291678),(1297,9445489639754243637348),(1298,77380661159573164745588800),(1299,7084117246034754437184),(1300,1148548761762881695),(1301,869283245211238424),(1302,140754603188412),(1303,140204712665269),(1304,8264708866751091703860),(1305,6678405971103772573720),(1306,100617461989524),(1307,3137889),(1308,4685981958111478136912),(1309,1148557008301367469),(1310,226505905651792),(1311,176478126587984),(1312,1157494381789249600),(1313,3800484194429417340950),(1314,1148518521434792086),(1315,1148518522240098454),(1316,3579091736498750930966),(1317,1000293939306801620495058313269),(1318,227055460081734),(1319,436900847076171846),(1320,8560329705973257527465),(1321,2892097),(1322,29319919473864323361112112),(1323,56829324605287432133439569433671221335),(1324,572010484359217183),(1325,77380661434357071432130748),(1326,1477237858758156356),(1327,1720444882952658999),(1328,4685968442362645954608),(1329,140204712927420),(1330,1400655222267109407),(1331,84122639171612),(1332,106115355779241),(1333,1139534413736255647),(1334,58337386136381010359820311),(1335,911200342696349283335164002352),(1336,92369245610036),(1337,77380661434330680401559725),(1338,819739254820618292),(1339,84122639728692),(1340,1153060609002873020),(1341,571992890495336486),(1342,1143998427991883828),(1343,2150098845719631841347876782391300),(1344,1080948033208582196),(1345,262470492037476332793191841836),(1346,1148550412171165868),(1347,968374537145360519),(1348,12617949331),(1349,9445818439365111021737),(1350,1153060609606557877),(1351,9445881489758954447001),(1352,140754468945981),(1353,855784545856987271),(1354,1612345298226176038),(1355,104465886789779),(1356,1153060609606459549),(1357,1153060605445677230),(1358,103366375415956),(1359,105015844151461),(1360,1153060609002676412),(1361,8855464059666629992472),(1362,9372026978707803414633),(1363,567521729950777396),(1364,77380587593330981445533873),(1365,855784546259771542),(1366,77380661434350473757720630),(1367,107764287570068),(1368,227059285286982),(1369,544992733879042096),(1370,6641395388265725198388),(1371,1139532766213980314),(1372,77380587593332631719485609),(1373,4685981958109330391088),(1374,194070111248406),(1375,436900846740570134),(1376,1148557008100139191),(1377,76773541869104381845233790),(1378,572010484829126678),(1379,9445872482559699689625),(1380,103366241173657),(1381,1396185707835744294),(1382,226503757905980),(1383,1720444884026613847),(1384,571992890830938150),(1385,9371954918370892693659),(1386,5152286701149998147341654684778638),(1387,1017933926738911410),(1388,2271904730338006202848682145497134),(1389,1477288986652835910),(1390,3137879),(1391,572019281996005463),(1392,1441221704109391903),(1393,3449161),(1394,1477288986652958799),(1395,3837359667078345834504),(1396,1153061709319880926),(1397,76473782494087081736003741),(1398,572008833883758630),(1399,5829855722268025618455),(1400,226506979418206),(1401,1148557009173881015),(1402,139100905971886),(1403,1540300898059345990),(1404,8560081976655388745861),(1405,9224371956382669463709),(1406,9335097462319832735908),(1407,139100905914525),(1408,194072325898302),(1409,572010484359241759),(1410,13208440776058102145111),(1411,9371810781190369230996),(1412,1126024165750956215),(1413,1017933926738911415),(1414,569517103203430547493825347719),(1415,3514711),(1416,2810167),(1417,210019539738718),(1418,9297875169613139968124),(1419,193521630584926),(1420,194068164886588),(1421,3579091739246523301948),(1422,193521630584924),(1423,9445818464106941382829),(1424,140204578291884),(1425,1153027619291390109),(1426,153941761531912),(1427,77077212197062438848536726),(1428,153941761531924),(1429,8855464076159304409142),(1430,103366375415972),(1431,1040433780048076967),(1432,6936818032816711508108),(1433,3837359667078345818120),(1434,131952670416977),(1435,1148542163887808659),(1436,12101573076292473503812),(1437,1720444884026400827),(1438,103915996954781),(1439,34156213174255431157792848),(1440,34156139369260889183625233),(1441,1148538315596882077),(1442,99517749108884),(1443,31435023104297871358459912),(1444,1144046262788087982),(1445,180871340654600),(1446,1860056469454905382),(1447,6936696433977102311557),(1448,4169256928720676110353),(1449,92368640614409),(1450,154487894016080),(1451,3579082725447514095624),(1452,9335097462319832473764),(1453,1148557009375469775),(1454,1148557009375518910),(1455,463918594066161684),(1456,1044961022799282285),(1457,2398355985746165399560),(1458,2398346971949840908308),(1459,2398355979149095649300),(1460,11437274089914821238809),(1461,1153061709319880894),(1462,6715326459403781218327),(1463,8744621485983115149468),(1464,153933305774085),(1465,1044961022799282309),(1466,9408965508355497320607),(1467,62870636653085369849487502),(1468,180871340670984),(1469,1261037034399776787),(1470,72845455256526777146785932),(1471,67102504256071074493677710),(1472,1144031964371361887),(1473,137454121574547),(1474,100615985537171),(1475,824246153520529555),(1476,9408663734191356371094),(1477,4169401060404111065105),(1478,4169401061505099153430),(1479,62870046267194771252543621),(1480,594278926303732231058777817224),(1481,72845455238512379174199438),(1482,8080520668986331078804),(1483,124258908332187),(1484,11806425149670295044113),(1485,1441220604597764125),(1486,1720444882482896927),(1487,314467903028214760684908609544),(1488,1040457421158686884),(1489,1153060604975915181),(1490,12101573076290661130248),(1491,62870636662092569238446216),(1492,1720444884228038750),(1493,13208413748962578186278),(1494,1144019871287582878),(1495,1044962122512515238),(1496,963857191877664901),(1497,6936754982421794029713),(1498,2576128491667288936085707345477676),(1499,968374535333118072),(1500,869298644079460476),(1501,9408979025751650582687),(1502,1026924081684324520),(1503,1153027620096696465),(1504,314470321470415540720478142508),(1505,1153060609002537133),(1506,9408979020801700700329),(1507,13208945174268497936422),(1508,1040455769877504071),(1509,1139510222534189209),(1510,1013429776952729733),(1511,38387564200843729392771080),(1512,1153060605781254292),(1513,1040432131183337631),(1514,4464580488032411901977),(1515,207264250781718),(1516,9445872482560169468049),(1517,5071174386037333283627667467509910),(1518,572004985794387999),(1519,1148524020133937318),(1520,76470978332270053733671060),(1521,9445872513900143747260),(1522,1044962122310688903),(1523,1157564200911634496),(1524,1139548159779283125),(1525,8560320698771720708229),(1526,124807187701924),(1527,12101573076290526912520),(1528,124806717800596),(1529,1067447680156934276),(1530,1085494519158849702),(1531,13208364209916567281702),(1532,549700692145356836058130727057),(1533,1148524020133961878),(1534,9298023808193663434908),(1535,1031423832416747653),(1536,131403921899695),(1537,9445881522745175892149),(1538,100617462079638),(1539,1144039658134380649),(1540,1148555358832672879),(1541,8191178623676855869590),(1542,1148518522441531542),(1543,7464553207366021465375787568341009),(1544,8855301943827497287845),(1545,1148550411634352305),(1546,9445746381770133438623),(1547,139101174472878),(1548,6641539505101927538740),(1549,8781668101464324505702),(1550,14942159953224739758086),(1551,1071984270167023814),(1552,869295344537821334),(1553,38387453493357689371549721),(1554,9445881516150320775340),(1555,1148518522441425049),(1556,9445818439364506919072),(1557,1130533264211607716),(1558,9445872506202756776100),(1559,9445881516150320627871),(1560,1026907584580100126),(1561,1026920778719633462),(1562,1080990369707925609),(1563,138553766936697),(1564,16913301625),(1565,125356406153316),(1566,15302295673),(1567,1026919679208005684),(1568,9408979020803848183967),(1569,139104999022653),(1570,9445872482560169549984),(1571,1139534413736370321),(1572,14094073925),(1573,7047444454062500708488),(1574,103366241173637),(1575,12101573076292473487368),(1576,968389381894357087),(1577,1153061709319749822),(1578,9445872501801958678696),(1579,14647012062339038109700),(1580,1720444883154198590),(1581,123314603042287727034376258),(1582,139104060145843),(1583,1585320401323122719),(1584,9408654724793481027741),(1585,1139531116677685405),(1586,75564874335441879278280851),(1587,7932901679850289528979),(1588,968373436358566035),(1589,572010485298987070),(1590,1396149973036507155),(1591,869295345343127702),(1592,968380035039117471),(1593,968380035039142047),(1594,7932969245937045520414),(1595,108313439338637),(1596,9335137996365679403184),(1597,9408843898520101027960),(1598,1153060604975890604),(1599,1148557007630377119),(1600,725166955476254736),(1601,1085494515534733448),(1602,1148541614736162970),(1603,14093884489946423025695),(1604,1031424932129874068),(1605,1004420928095117432),(1606,9445872502351714492564),(1607,13208440776058035019846),(1608,5132071145749814730407088525484096),(1609,62870636594536924620849285),(1610,1144034165945630846),(1611,1148550411634647206),(1612,13577871053491706593360),(1613,6383334645262242160775),(1614,1585329197751697485),(1615,1657386792460812368),(1616,111225344855152483168288847),(1617,1396149973036556313),(1618,154489907298366),(1619,15975303740284385574934),(1620,572023680109625406),(1621,8412661156899544367261),(1622,968361341193584760),(1623,210015244132399),(1624,1720444882952527919),(1625,1261126106317266952),(1626,9408979020803646857375),(1627,1148557009375576286),(1628,9445881522747390484639),(1629,1139542110049312935),(1630,9408924967160811806901),(1631,9298127387684947132540),(1632,1396146124343336982),(1633,59243416400319521383055493),(1634,108210667240147475707183151),(1635,13209454081026391023695),(1636,869298644079050780),(1637,1139516820879220884),(1638,207259619737620),(1639,1396149423549374502),(1640,77380661380308928101482672),(1641,119687567288490562035482690),(1642,1139516820879220900),(1643,168797668150216573936684183442075429158916),(1644,1144046262788145329),(1645,140754468438195),(1646,9445872479811256221844),(1647,9445872482560035291284),(1648,210015244607582),(1649,76472749255711228795732020),(1650,67705896988974545163960372),(1651,77380587593334832286212253),(1652,544992731194359816),(1653,14430011540),(1654,14094897809208430542927),(1655,1441221708136063035),(1656,19949194611138482535448580),(1657,108312969494662),(1658,1441220604597854239),(1659,12101532540045589946385),(1660,8412530531066719535204),(1661,1026940575633997924),(1662,14429618245),(1663,9297974246605583335548),(1664,3088713),(1665,8523251546600273789063),(1666,118210654806173),(1667,7932955736241568268447),(1668,8191322758106854899847),(1669,1720444883154100286),(1670,1396146123605008409),(1671,9335097462316812542088),(1672,138000857333908),(1673,72845418376549429549342860),(1674,8892371093253319286929),(1675,140204713058492),(1676,15053047628335000698926),(1677,8892375605650314944687),(1678,1148557009375109293),(1679,981902380337037398),(1680,9445602263833748308143),(1681,3837359668177857445896),(1682,238048629997628),(1683,122060220711062),(1684,1589888870592487432),(1685,64983600163954495997550600),(1686,519972560299795235629690440237428496515116),(1687,2398355985746165415956),(1688,1589840494832894014),(1689,1139540459775164573),(1690,227053312335894),(1691,1148550411030372524),(1692,3837283092686849622024),(1693,8781690634858913194150),(1694,12101532542244747280389),(1695,140754468692156),(1696,123314344765348847867699266),(1697,119860592836685),(1698,23386847556020356282090736954302168386247374069780),(1699,210022760964190),(1700,1261055726500126740),(1701,1153061706366836926),(1702,981897982156251301),(1703,15053034108739421585474),(1704,1153060609002537134),(1705,1477288986652753928),(1706,140754468380829),(1707,1026940575633998021),(1708,154488296628246),(1709,122408425186410819356295234),(1710,119688342092277903713206338),(1711,4685936917165254303791),(1712,1080987069898653895),(1713,72544293960492768682025108),(1714,999917328870326343),(1715,999917328869679127),(1716,3579091732646768836616),(1717,869294244891959444),(1718,77077876451020516003250288),(1719,292768064666525718),(1720,109413554888838),(1721,1860056469454905366),(1722,4685864843627626627097),(1723,77380661420845722727334094),(1724,77380661434356521609445582),(1725,7564011834922329342097),(1726,1153061709319905485),(1727,72845455265533977341075596),(1728,9445881521099398045855),(1729,99517749117085),(1730,53198639737299335484866695),(1731,7895918079571503816727),(1732,12987985065750416711748),(1733,153933305790471),(1734,1787985130246430726),(1735,1396151622303997977),(1736,130307430326404),(1737,8560081976655523119113),(1738,1396172513696210991),(1739,421967749342159459622661945971799740268548),(1740,1612345848116158543),(1741,14462814868921438027822),(1742,140754468831443),(1743,7674638256168252850309),(1744,1441187618913361937),(1745,1585320400517718047),(1746,6752310067930179379359),(1747,633901773527669405504108732564),(1748,981886983952621719),(1749,3088737),(1750,207264452165724),(1751,15235317908),(1752,193520556818449),(1753,88859811269309688327757847),(1754,945859036502570463696186761310),(1755,1860047126223708247),(1756,9408979015306290380975),(1757,15302197369),(1758,16912810105),(1759,9335065917328211574932),(1760,1376381),(1761,1139548160853377249),(1762,1261055726500126728),(1763,100617462005910),(1764,188031454339142),(1765,1153060609606951141),(1766,1376309),(1767,31435871731111196889497625),(1768,117661771554950),(1769,108207716049339255087751238),(1770,436900847076171798),(1771,1148557008704118973),(1772,57430433512784046031290513),(1773,227056064118871),(1774,111225344855152483302383633),(1775,4169428084752130498582),(1776,196820165517391),(1777,34156213156237184021954608),(1778,126455112474729),(1779,1080956277666685031),(1780,1139548160047677613),(1781,12080971897),(1782,8892375604550803300525),(1783,131952670613609),(1784,16980025501),(1785,1585320400987488287),(1786,1085497268072390820),(1787,5903665252851260727429),(1788,824251101457080452),(1789,99517077823622),(1790,207265525932126),(1791,38387195238940657437827097),(1792,1540287703718486038),(1793,140204712665245),(1794,13577600837514064396392),(1795,9408924968812025217169),(1796,9445881505702342967468),(1797,1720444884026351671),(1798,7121303500597303713887),(1799,4503234732205480656826965045690510),(1800,38387564200843728251985937),(1801,227054990180374),(1802,188023401275414),(1803,3468379712770348843016),(1804,1265581320118198294),(1805,1153060606586691772),(1806,1035925232349929606),(1807,3837386685927330594824),(1808,1035927981732978822),(1809,1540278906014588953),(1810,9408924972660920205478),(1811,1477295583722520584),(1812,1126026915805282482),(1813,2150175605558518084890695901233196),(1814,887312492832915590),(1815,1261037034668236822),(1816,589329584920792304737065599031),(1817,945862036767875206),(1818,1396185707835744278),(1819,1441187618577842207),(1820,11806479219254303899693),(1821,38386973864500974041096214),(1822,596758434119240263244606505128),(1823,463918594536169494),(1824,9445881516150320652447),(1825,345766766337638051012813086252177298808982),(1826,77380661294707545067479190),(1827,76167972019532010070442038),(1828,108209708009455643145977862),(1829,1040457421293019305),(1830,13577312605488242237457),(1831,25233924209),(1832,1135039063399170237),(1833,2695489),(1834,131956831363177),(1835,623966514704295407736429379608),(1836,391851652166107156),(1837,15680241429891399680048),(1838,1720444884026400823),(1839,1540278906014343187),(1840,9335137992517187010705),(1841,4685968444013859700798),(1842,1031427680908943508),(1843,9445881521099398504670),(1844,38386973864503722820165663),(1845,1396163717401862169),(1846,1860034479021023257),(1847,1153060608667033757),(1848,1153060609606557853),(1849,1067479019862401172),(1850,72846488539946319787458735),(1851,9445881514501254660255),(1852,9445881516149314142367),(1853,1697904892972556313),(1854,1540287703248216083),(1855,1855518784631529503),(1856,262473513872351464558487134212),(1857,72845344589573134576918664),(1858,1396185707164459033),(1859,1080994217999245484),(1860,8523395679382683246727),(1861,9335137996365948010660),(1862,153933305790481),(1863,193520556818509),(1864,1153060609606541486),(1865,792726454291046533),(1866,348491185451042873032619328034278568919064),(1867,8560068465856640852101),(1868,8191075032088661450767),(1869,131957436235919),(1870,207263780757511),(1871,8191322758109539254407),(1872,1540300898059345942),(1873,5866753748655930482824),(1874,1616840099679887385),(1875,13208337187765825708079),(1876,1860056470931382303),(1877,1445725305213296671),(1878,4169432588352093732872),(1879,869298644213735593),(1880,1612349146718330967),(1881,10330568524683177787400),(1882,572004985794191385),(1883,126459139006569),(1884,1148557008368713906),(1885,1153060609002479789),(1886,139653278580857),(1887,4058752127205888016406),(1888,116010624778388),(1889,326710787595978910934708934924408722735250),(1890,906265805156997957200971833399),(1891,9335097462319832539309),(1892,8053768216),(1893,1071984270166507591),(1894,9445872482559229943961),(1895,13577312605488242360365),(1896,572010483352567839),(1897,193528073035870),(1898,30830043577577798159613956),(1899,1026936177452810372),(1900,1144031963700273247),(1901,15301845112),(1902,16913301624),(1903,1747451633954234372),(1904,131956697145449),(1905,9445872508951535845545),(1906,9408965504507206557855),(1907,8781695141205171814550),(1908,1071983720276615337),(1909,16912416821),(1910,15301804085),(1911,8892402627796626940069),(1912,13577312605488242499632),(1913,1008926177124515936),(1914,2150158273491163044394182490865668),(1915,12101532540046865457220),(1916,125354527105048),(1917,140754468831411),(1918,1067448230181314708),(1919,596757225156450586629024088233),(1920,423386195809214484),(1921,864795044384989340),(1922,8560329705974398263431),(1923,119687567288493311217205314),(1924,13503521126143398363185),(1925,824253301151490183),(1926,9408965508355497320620),(1927,292766964819157014),(1928,115461875736709),(1929,14905541226988472623148),(1930,1441221704109490231),(1931,1085497268072390852),(1932,1396163717401862163),(1933,117661570228361),(1934,11806335077677747380245),(1935,1071984270166999175),(1936,76471790025011701868167220),(1937,981897982156111924),(1938,855784545857036423),(1939,1932073379146440726),(1940,122105677222655503525879852),(1941,12101532543345400348740),(1942,9335065917328345866399),(1943,1026940575633997945),(1944,1071984270166999111),(1945,1540282755446136851),(1946,188029843783767),(1947,21103644603738430964414118423584686124),(1948,14905446628856175190060),(1949,1387199398966370324),(1950,572008834085142576),(1951,93702081588658444217532423),(1952,4685981958111478022175),(1953,238048428613670),(1954,207262103035942),(1955,1860056472676524126),(1956,4169256927621164466193),(1957,126457663250575),(1958,855784545655709849),(1959,227056064061462),(1960,1139540463197888669),(1961,104465887043750),(1962,1585335794821480477),(1963,15089914069593136472110),(1964,20771337592410081520240230993746149422),(1965,2535563670948496279326200072478766),(1966,824256599484260375),(1967,1540287703248461831),(1968,111225344864159682288812109),(1969,62870046285209169761992837),(1970,100616454529047),(1971,20856405592772658119983110),(1972,14647012062339038109705),(1973,1720444883556900943),(1974,20856405592772658254225414),(1975,12987985065750416695304),(1976,2271793298505211346584496205070345),(1977,15089828501747556081668),(1978,7268863929742976516229),(1979,9408979010355669123247),(1980,77078356079854138502127764),(1981,981897982156128310),(1982,1135026966690889852),(1983,1035947774888738918),(1984,188029843726358),(1985,631425891714888518797667762206),(1986,8892375604550803234985),(1987,1085493419445690537),(1988,9445881505702342811801),(1989,792726454291169289),(1990,119860593524904),(1991,5192923329040936284932243392372892),(1992,77380587377136758519308448),(1993,77076548078255234622922872),(1994,140200551743647),(1995,14905446628856040955950),(1996,756690507694350397),(1997,68915523942520203527618660),(1998,188022327271431),(1999,59848285192545700758487175),(2000,1157565308946677872),(2001,4612231011161266962491),(2002,1040457421158785193),(2003,9408663734191960457385),(2004,5131868101517745363237142298427525),(2005,53199193144132843315757192),(2006,1148557008301310109),(2007,9445881522749269598391),(2008,132503634845865),(2009,783720903834050715),(2010,76470978278226308315119761),(2011,1153060605781311648),(2012,9408852879875328360478),(2013,1031427681043259561),(2014,105015642783903),(2015,76473782246383603732947092),(2016,9445872504003733766317),(2017,67706081564503874487107636),(2018,9445881522747994521775),(2019,6752319077325906935860),(2020,59848285192545700959928455),(2021,1040432130579153043),(2022,9408979020804250853545),(2023,106115691372716),(2024,1040432131384615062),(2025,72541784865505680842326128),(2026,1324114369768120326),(2027,6494042136800291659911),(2028,596741507091464576815783280772),(2029,5192886172401683367290121199845428),(2030,1842028325774876678),(2031,8264965591174996852832),(2032,1720444884227702831),(2033,76471605571119701638324383),(2034,824254950418931862),(2035,8523427179288220205191),(2036,76471568704654251964833942),(2037,76775645023141753464930473),(2038,8302039248048468779060),(2039,72846525433434467273851046),(2040,9445818456959444705440),(2041,9335137992517187395744),(2042,9408979020804250837151),(2043,5132011709816189466968577182711956),(2044,574473093752453557095543177385),(2045,12101532537847171039300),(2046,633898145016036473604085645471),(2047,824246153117728888),(2048,76775645027646455489609894),(2049,34156213156237184156172336),(2050,1927610467087081566),(2051,1261021641035644935),(2052,9335097462319832473769),(2053,716156463525953656),(2054,8892375605650314879142),(2055,1013429776952729720),(2056,1013432525396369528),(2057,633898146676441614016524451974),(2058,9335137992516180377759),(2059,77078356133923176915927199),(2060,1148540514217484408),(2061,752181411314696312),(2062,1139548160853319905),(2063,9335137994716478775460),(2064,1153060608197116061),(2065,7121298999746992775313),(2066,716156463525953590),(2067,9297920205609078169724),(2068,815247201072816281),(2069,3023169),(2070,1589840493758914615),(2071,846776247426293908),(2072,815247201408360596),(2073,1026919682631049351),(2074,13614206090334710210577),(2075,202864257908784),(2076,9334903780586948034588),(2077,2821360087704341832939538221910699697985003573),(2078,1441214007528112175),(2079,1148555357825917087),(2080,77380661434362019234717918),(2081,1914087021606387720),(2082,9335137994713458876569),(2083,1148541615004549240),(2084,9335137995816191828137),(2085,76473819441645366543745193),(2086,1044962118283944007),(2087,9408915964910768808070),(2088,5172633491494854327299237135769750),(2089,170435509936150),(2090,1585329197751697425),(2091,8892344073304957091960),(2092,2150098845719631791801134055735300),(2093,8523220018653901873302),(2094,9445602257236141539471),(2095,8855486619450369974439),(2096,1441214007528112145),(2097,15680241428791619616816),(2098,102266461036689),(2099,4169401061503622692881),(2100,1551065097871824529662298408467186511251751764445379092500),(2101,1441214007528095789),(2102,71939609680763667063554182),(2103,9445881522747994398879),(2104,720662261975318589),(2105,572004983512440852),(2106,596757225156310956348273844374),(2107,11363464594521126412293),(2108,76471679358062456069611551),(2109,12101532540045724098568),(2110,7084265880767993774144),(2111,1153060609606402205),(2112,117661570228367),(2113,77380661434362019100475585),(2114,1153061709319626942),(2115,77378373745322217581052063),(2116,824256599484965011),(2117,837764099362381959),(2118,131956697137257),(2119,8560158547195238596744),(2120,77077581330138582339649705),(2121,9335092958717990576297),(2122,1080995317645164721),(2123,8264713368152836989015),(2124,8560329707621518287023),(2125,869295345343234214),(2126,9335092938926110187689),(2127,684630166153011332),(2128,626466575771387917061055053854),(2129,626465669077023212141118128158),(2130,140754468757692),(2131,1153060609002422429),(2132,77380587593332633263112375),(2133,1148522920018280607),(2134,72845455265533977341075592),(2135,23386847569632814824542552427235299930748178333783),(2136,9445818463007429484711),(2137,633898146676459638312786477231),(2138,9408979020801432281245),(2139,1860056471401144375),(2140,76473819441645366543835308),(2141,67102135271650004401569934),(2142,77380661434351570652618924),(2143,433311053604868139712348897324),(2144,1153060609606852813),(2145,77077507507122496574054502),(2146,9445872513900076630225),(2147,5152326320672602221556276707909806),(2148,68010120926460533521105029),(2149,911162256478245234053829091376),(2150,122113314206249757130080309),(2151,1265559328208117785),(2152,9408884439714383716527),(2153,3579091732649453518896),(2154,8523413693229088104591),(2155,100617462030469),(2156,9408979020803177095327),(2157,1612349146651205719),(2158,77380661434357070827872413),(2159,9335137994716478873769),(2160,153933305774097),(2161,9408915957763271942264),(2162,1130507972356915350),(2163,77380661434351573471256757),(2164,154485075001366),(2165,1860113097994985494),(2166,67103463518288104782012566),(2167,9445746397715132317841),(2168,194065480204308),(2169,77379554427030319830114424),(2170,11843201538727361036295),(2171,15089945617330784911409),(2172,1139510223205376148),(2173,8818584116408188526726),(2174,1040432131384614935),(2175,125355600846953),(2176,124807321936022),(2177,819747499681521727),(2178,9224371956382669693087),(2179,1022608598670481767612419940439),(2180,76473450461726246408888477),(2181,1022421581299966105),(2182,33551454927356013437829124),(2183,628946084324734182053226406057),(2184,140204712976577),(2185,77380144830941916288123055),(2186,77380587377136758519234705),(2187,1474728),(2188,436896994691325972),(2189,77380587593311190034677917),(2190,1040433780786299047),(2191,1157564208629399648),(2192,1000352270494138392211066626092),(2193,846764701413154949),(2194,67103020796430335752716433),(2195,68009715161141307633746065),(2196,512564606734553706001419346056),(2197,1139536614974398628),(2198,12618716926699893350422),(2199,15033630807),(2200,348491351847951068734410673862793252561046),(2201,1049465718112714805),(2202,2854839791048789716413428667031909065630597265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2717196,get4 s2717196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2717196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44d489bc5371415 0x44c41ad8f4910ca 0x237a89ac9d30bee 0x199c79b48df8496) (w 0x205c10c8d2f1416 0x59439887350ef2 0x11d42f0897b138e 0x25944d8835b0c0a)) (q (w 0x1a1c2ca90a50d7a 0x274c89a815111be 0x13e42fb89db215e 0x8666a28959124e) (w 0x276a79bca1513b5 0x1b7a857ca63173a 0x276c1cd86a3226e 0x42bc1ad8a151a5e))) (q (q (w 0x1cbc39b8a130f32 0x130c33250af9a92 0x2ed440b860b226b 0xb742a5854f0d92) (w 0x282c39a83ab0742 0x271c0b28d2f16ca 0x44cc10c513792f6 0x25646a290af119a)) (q (w 0x3fdc46f4219924e 0x351612580070236 0xb7c26690630e69 0x181464d886521c2) (w 0x1a1c34789e317b6 0x131a5edc367115a 0x10dc5a48cd904ee 0x2f6c2e48a5117ca)))) (q (q (q (w 0x2e1c2f08d4512fa 0x40ec45689b103de 0x274c493824b06ce 0x1a3c47790c6898f) (w 0x2fe41a091270b1a 0x25f464d806d1f7a 0x1b9c1258b871a8a 0x41a25c3c1f70de2)) (q (w 0x1bc427c8123098e 0x278a5edc9270dce 0x46c34385951ac6 0x5447ff81ef11be) (w 0x249c1b384c7115a 0xd043478e42898f 0x34bc505839b0a6e 0x21940fb86e70496))) (q (q (w 0x351637889d31e92 0x23bc32c843d0b99 0x1b0c313858f08c2 0x3a5c03986870b2a) (w 0x35140a88fff11be 0x131c7a4886503ee 0x1b9c12584f917b6 0x3bb2263c6f113a6)) (q (w 0x13e45c38f031fd6 0x274c3738f4910ca 0x131c1ad89270de2 0x178489b4b8792b2) (w 0x54446f85951362 0x131c1ad8b870246 0x1b9c4ed895909f2 0x1cd2263c6f113a6))))) (q (q (q (q (w 0x438403484cd2086 0x1b0c01988e4970f 0x7bc08d8d630372 0x249c89984c697b7) (w 0x131c83988cc898f 0x250410c86e713b6 0x305a10cd117225e 0xbfc4b1838b1ff2)) (q (w 0x385a263c6f52152 0x2194097907900d2 0x44bc5358c47119a 0x86688b82191282) (w 0xf9a6a2d1070fc5 0x244a70bc1651eba 0xb546c94f5d8d32 0x24726c9c3ed02d6))) (q (q (w 0x42e46e58ff98d2e 0x35142c184b91572 0x1a6448d892b0a82 0x3c4a7e6cfcd0496) (w 0x351458b503b85ba 0x187c7fc4d458a82 0x15c42b48f231422 0x22dc6a2892b1972)) (q (w 0x1a6448d89252232 0x1a826a2cfcd0496 0x441c41044498892 0x1a6448d892b0892) (w 0x3ea2224c24b0dca 0x8ac5b94fa980e6 0x20b448e8fcd8b2a 0x52e0a8814b0d2e)))) (q (q (q (w 0xc3c84890091879 0x22dc0a58b890d1e 0x1bf434c891b2232 0x8646a2824b0892) (w 0x10245284449a22e 0x443c7744b89881a 0x438426e884e9a8b 0x1bc412590751572)) (q (w 0x6a427b4ab99652 0xb4450681dd0912 0x1a444ff8efb14a2 0x2bfc7de905b0d1e) (w 0x283612581ef072a 0x364c187829d0505 0xd6c5068f031c2e 0x3bee2fb824b2262))) (q (q (w 0x23bc77d858d1c85 0x20ac427879b03ee 0x3fac78d8e4f21c2 0x17dc55c814b124a) (w 0x3ba472584ad0b2a 0x41d472789248297 0x27d441485010246 0x10840a5872f0e6e)) (q (w 0x30f42ca8e4b2012 0x52e34c824b09f2 0x24744fa8f811c95 0x4bc6a486970e5e) (w 0x52e34c814b116e 0x1b9c7d689612179 0x8640a58f5c8b1b 0xaf20a5c449222e)))))) (q (q (q (q (q (w 0xfaa15ec2d90c6a 0xe6c1af836b1e52 0x48c3cd83411c2e 0x1d8a224c73902ca) (w 0xfb255cc35f06d6 0x120277dc3e72076 0x120630484110986 0x2b3c22f86092269)) (q (w 0xd8c1b88762959f 0xdc6241841e86c7 0x445c0a585eb1879 0x3864495414b8432) (w 0x22dc097911102ca 0x38a70cca6b0d32 0x1f2c57b40e39bae 0x392c77484210c56))) (q (q (w 0x246c301892b187a 0x386670c83e10d32 0xcfc19c80571f8d 0x392c8048fcd1f9e) (w 0x3862794c24b0b2a 0x445c27c814b01c6 0x158c82040e38432 0x3e5a0a5c6a30dce)) (q (w 0x9ce8908efb04e6 0x1a644884e198e1a 0x26e2071c21901c6 0x1a64439421980da) (w 0x38e071888b01c6 0xe9c736872f02c9 0x4d434c89131f03 0x30f44c289249f8f)))) (q (q (q (w 0x280439b88291c9e 0x38c7e386991256 0x40ee09a8ccc9f8f 0x305c69f504181c6) (w 0x3f6c32286471a9a 0x407c20c86f305fe 0x30f479089250b2a 0x16b435886971c9e)) (q (w 0x3f1c34c90411a7f 0x3f1e084882c9a9b 0x1e026a6cd4d1bd5 0x280407147818212) (w 0x27dc71a89589fb7 0x38c09a8fdb0e5e 0x4d43e24fdb9a9a 0x23340a589daa03f))) (q (q (w 0x4102821cd492083 0x410c39789f711ba 0x182c4d8504192b2 0x410e2e885eb0cca) (w 0xb541f18f3b04d1 0xfb4621866887c7 0x1b8c315904307c6 0x160c28d85370a7e)) (q (w 0x2d744e984c9163a 0xc4d189db0d46 0x205c39887790652 0x1fbc39b87990e6a) (w 0xe8c1ce839b0e72 0x27dc19882371cd6 0x3f6c8208a010e5e 0xf8e07181351a9a))))) (q (q (q (q (w 0xd9418c828707d9 0x14dc58b8956850f 0x39ac1cd86df16ba 0x1cbc39c89f70fde) (w 0x25344ae86a302ca 0x3f6c82083e31482 0x38c6a681350d62 0x2c5e2a0901e87c7)) (q (w 0x27d40b88a6b1199 0x1cba535ca010e5e 0x29ac4d18a01162e 0x3cee88889da94d7) (w 0x38c6a683e314d6 0xf8e1d2846681c7 0x38e6a680e3124d 0x38e0718d4d1215))) (q (q (w 0x1b1c37e85ed0529 0x21cc34c888a852b 0x107a071c0e314d7 0x120c25184e1179a) (w 0x91c8538898979b 0x3c6c2e64d4d8496 0x3fcc33a867104d6 0x31e2338c5ed0b26)) (q (w 0x13dc3228d571f62 0x1a2435386a50b92 0x173a33ac5ed0d0e 0x2f345978d57094e) (w 0x369c2c983950906 0x19c4819843c979b 0x17b42c98fef1fe6 0x1a945e684f68ce3)))) (q (q (q (w 0x43141c086870d12 0x10f25e6c5931b4e 0x3c0c7f54f1b801e 0x3ffc5064fdb9132) (w 0x250446685eb1f9a 0x237c02b8e42941b 0x390e2f585951c96 0x28327f7c5e50cc9)) (q (w 0x12b478d4a0d8d32 0x2cbc20c85cb0b92 0x1a2435386a509ee 0x374278dc5eb0b2a) (w 0x191c83a868302a2 0x235c853839505d2 0x235e12585ed2152 0x295a6e8c6991345))) (q (q (w 0x351e343868b1a8e 0x19646d7830f14ad 0x3c0c2308489072e 0x1b0435e89650546) (w 0x351a52bc6c71a8e 0x2c4e4fa8a131626 0x1b026a3c6991361 0x16547e08fdb1e36)) (q (w 0x3cd47254fdb8bd6 0x3c6c50686c09e6b 0x3f6c2f585951f82 0x1b1c07b869f1a8e) (w 0x283627c80e301da 0x3c13584e91ce5 0x237c25682c517ca 0x16547258ee91fd6))))))) (q (q (q (q (q (q (w 0x3ad44964feb8bd6 0xe045978a0d1fd6 0x3c6c36086bd2182 0x16542f58fc11fb6) (w 0x3b427c869f1a8e 0xe0607180f70d8e 0x3dea506c6991159 0x4054338855911ae)) (q (w 0x186c360839503de 0x230a33ac6750d7a 0x19d627c86750d3e 0x19d434c8eb512b1) (w 0xe046a68a0d2212 0x374407180f701da 0x19d60fb8e608703 0x101a46bc2011cc1))) (q (q (w 0x107420c800f0022 0x4420584f69a8f 0x3536007800b1aae 0x4054347815120d9) (w 0x9dc0f78bd308e6 0x445a6abc64704a2 0x15ec89743818702 0x3dee12591069cc3)) (q (w 0xe027e0c2e90469 0x7ac6d343819cc2 0x3dee2f68f7a9fb7 0x103c2108daf14a1) (w 0x36ba528c45708aa 0x10a446f8453081e 0x130c22f870f0076 0x386246fc4f914a2)))) (q (q (q (w 0x294607880f90266 0x115c22a84111de9 0x1b0c20f88e48823 0x2f6c6b181b9012a) (w 0x2560f78aff17c2 0x48c7fb90d503c9 0x1042814bdb82d2 0x3ffc0be90c89c33)) (q (w 0x2ac1738bf903c6 0x3bd61e9827703de 0x1e6c39c8a5102d1 0x133403484110f66) (w 0x2542f08ef510ca 0x23340f78e431362 0x14dc2a585530a9e 0x3c407c86c709f2))) (q (q (w 0x22b44e9897b138e 0x390a208c0ed01ee 0x13e40f78eed0b12 0x294607b88ad0d8e) (w 0x3bd6030842913dd 0x3bd43868eab04e5 0x104452888cd025e 0x271c4bd895913a6)) (q (w 0x3c407c86991282 0xe0436386fd01c6 0x54487d85ca8823 0x2f4c605868f13fe) (w 0x54402d4a5184a2 0x1f421b80b304aa 0x2440458d47080e 0x1a940dc878109ee))))) (q (q (q (q (w 0x2bac57f8be10d12 0x13dc20e840680fb 0x302c348831102a2 0x25203ec07d17a6) (w 0x7bc03e85f514a2 0x10446e6407d8b12 0x2443788dd08123 0x15ec28b40918702)) (q (w 0x24673080908167 0x1b046d386211e35 0x3eda1c0cf510406 0x3f3c88a44118406) (w 0xe340dc8efd13e2 0x17d410185168beb 0x39bc360868909ee 0x1a644a088ad071a))) (q (q (w 0x38c07b80ed09f2 0x1e7c20b4a518122 0x294437a912e95d7 0x120448e40918122) (w 0x1ee47218199032a 0x307438381f71df6 0x1b1c0348061109e 0x3d407789151242)) (q (w 0x35042294a51924a 0x17ac27d8f73123a 0x152c52888df02d2 0x248407684f90a6e) (w 0x249407a80ef122a 0x18947de48df8f62 0x3cd44b286bd14ae 0x284c24e88df1626)))) (q (q (q (w 0x20a43cd873913ea 0x393c2f2882b1042 0x3ad445b80ed0496 0x23cc49288971226) (w 0x244493891101c6 0x23cc7c78c3c94a3 0x2946048892714a2 0x295e0f78e431799)) (q (w 0x13dc0e9869120b5 0x25435e8489091a 0x14dc7f68f351626 0x393c41089f514ae) (w 0x249436384f90496 0x244407180ed11e6 0x249c4898eb5116e 0x429a0e9ca510122))) (q (q (w 0x13e452881d31aae 0x244c75a88b71222 0x37f472741d38122 0x13e40e9851694a3) (w 0x3bec31a8ab883a7 0x4cc7b98c1d159e 0x237c79a891d09fe 0x27d4509849d102e)) (q (w 0x20a4413879b0e72 0x393c2f2882b1042 0x3ad445b89151242 0x237e47980f5124a) (w 0x1a4427858f11dd 0xf4c5ed81ef00ba 0x92c0f78e43012a 0x20ac39c858901da)))))) (q (q (q (q (q (w 0x22dc36384f91c9e 0x237c44b89251d6a 0x1bf446f889700fa 0x1b1c07180ed09f2) (w 0x244c75a88b71222 0x1f60e98091124e 0x44ba04ac1331de9 0x1f60e9807d0de2)) (q (w 0x180c2a990a31235 0x2f5c69f41d387c2 0x74c79688b7025e 0x180c528891a8c07) (w 0x249c48888f303a6 0x180e048892500fa 0x3d4436085f511c9 0x17d61c686f50406))) (q (q (w 0x3dec34287e31da5 0x131c794891b046a 0x92c2f682ff03a6 0x180c47986f309f2) (w 0x1f6048891100fa 0x24635284e915f5 0x215c3298ecb1c45 0xb9c05580cd011a)) (q (w 0x16542f5900917c2 0x24480781ef1dda 0x2c3c5ce88cd0a6e 0x38d43c488430f0e) (w 0x4d45a88865115a 0x91c4d183a713a6 0x21944d181ef1f6a 0x23341d389d316a2)))) (q (q (q (w 0x38d43c48843173a 0x2c3c27f88ad026a 0x3a8409a8e350f0e 0x256471a8787161e) (w 0x3b46e681350d32 0x91c7e041d381ee 0x1bc488490a719ce 0x4d475042358bda)) (q (w 0x180e82b90f2898f 0x131c4d182351215 0x256471a8787161e 0x3dc0e98699115a) (w 0x35cc41041d3826a 0x237e09a8e4f046b 0x3c6c80e4a57924a 0x1e1c58784c71236))) (q (q (w 0x30f419785952012 0xe9c09a84f90bda 0x249c4898a5711e6 0x1f407180ed03a6) (w 0x295e74e8ed483a7 0xe061c686f50701 0x4d436387132259 0xfc0b44b138a82)) (q (w 0x2c4c1d987151daa 0xc09a8b170e5e 0xe044d185410652 0x104201fc5ad09f2) (w 0x242a1c0c38d0dea 0x3b434c88ad007e 0x3e407b807d03a6 0x3dd201fc0e301e2))))) (q (q (q (q (w 0x13dc28b8d910406 0x39bc53c86c10d12 0x1bcc34c88ad071a 0x3b427c80f7007e) (w 0x39b201fc1d301c6 0x22dc0fc8f910736 0x34fc41089f502e2 0x39b441044118dea)) (q (w 0x1af478d891c8e2b 0x12e47f786050c16 0x14dc2a586c90b26 0xaa438a83af09f2) (w 0x153c208838b182e 0x5c445b901f03f2 0x208441389f5102e 0xc07686f51c9e))) (q (q (w 0x2082208c9250652 0x104448d8e4f162e 0x40743384411924a 0xdec3528b2f1b86) (w 0x40547c88f230716 0x14dc1cd88b703f2 0x27d480f8e6d02e2 0xbfc63c86f309f2)) (q (w 0x208458b891b0bda 0x249c47984111a7e 0x38c03e81d3007e 0x1f658b8af0807f) (w 0x17dc44841d38a82 0x276a208c8b11146 0x283428b86990b1a 0x38c07b803f09f2)))) (q (q (q (w 0x1c561cd82808ce3 0xd6c589c6510dba 0x1a8c5318fad0dce 0x22644a289350bca) (w 0x3dc01f86711282 0x16344ae467181c6 0x19c4496894d1136 0x19c607180f7007e)) (q (w 0x25125e6d1111161 0x2f3470189a70bea 0x26842c6893e8beb 0x22625ebc9d71156) (w 0x19c45eb44118822 0x3dc01f80ed0bea 0x312422945f581c6 0x3c407c8a568ce3))) (q (q (w 0x4d419883290006 0x20ac3c48e6b0746 0x295e4ed895d1c9e 0x1e2436e839b141d) (w 0x52c41586511176 0x1a8c4ac8e4f1f5a 0x19447d64a0f8dce 0x283c233839b16d6)) (q (w 0x295c53186e706b6 0xe8c76a4a0f8b5a 0x27d47ce8e6b0662 0x393c41588210f12) (w 0x283450789a3129a 0x3e407b803f0b5a 0xc09a80e301e2 0xe044d34a0d8652)))))))) (q (q (q (q (q (q (q (w 0x274a1c0cbcd1c06 0x17d41c08a0d0d32 0xe0607180f7007e 0x1a8c4b090bd20fd) (w 0xfc34c89da8beb 0x186c2ab8d4c941b 0x283e7338b5b125e 0x3b450686a3128e)) (q (w 0xfc0718381223e 0x42d455043819ba2 0x150c55e8df2941b 0x2ac1ec82d294af) (w 0x3ed4328824705ce 0x39841c04aa183d6 0x2d6e09a8b6c8703 0x24ac0a58e611235))) (q (q (w 0x2c725b6c381007e 0x3a425e6ce4f1b56 0x1a8c3728b5d1b02 0x14dc70c8c1c97af) (w 0x163436f8763112e 0xe6c1cf83a905ba 0xf9c1f68dc51222 0x1e6c39c89f513be)) (q (w 0x2484727882b1042 0x1b9c09786a3122a 0x44444898a6306b6 0x163450789248b1b) (w 0x38c07689470dce 0x249c01f892b0d46 0x38e1c08b6d116e 0x246c2a18a51124d)))) (q (q (q (w 0x24945b688b701c6 0x119c48840e38702 0x1b0448989c906b6 0x1b94351911112c2) (w 0x38c5ae839b0c86 0xfe01f83811256 0x38e019802d0191 0x120c2428d9d09ed)) (q (w 0x16362a584fe88cf 0x21e4380872701f9 0x7ac7da40fd8032 0x160c3958cd28e4f) (w 0xfc5354a0f9d1e 0x8dc8268af694d7 0x27d45098acb0da2 0x2db61d3854113ee))) (q (q (w 0x13f25edc52f1505 0xb7c4264bc99792 0x334e0a08fca9893 0x1b0435e830f16dd) (w 0x37425b7d0e50682 0x29aa673ca6b0a2a 0x2f243684d3f8a2a 0x154c1d68f3c9793)) (q (w 0x339c69f891a9a83 0x34fe05280c899cf 0x285e1da8139142d 0x34626abc69912f9) (w 0x18747fe4d198eca 0x360636086c50d4e 0xff41ff82c7182d 0x876010821c9b3b))))) (q (q (q (q (w 0x296a6d3c0f71e01 0x3dc5054a5b9bae 0x7b46c04a0b826a 0x371634883389b03) (w 0x4e47358f270f0d 0x77456981e49b9b 0x30f2569c0ab2252 0x24da6e8c387125e)) (q (w 0x2f8c61e4dd78d2e 0x36ea6fecdd10d46 0x1a8c5f18dfd178a 0x263c63e4bc59ba2) (w 0x263e1c38ebb214a 0x3b434b8e651369 0xe6c736872f02ca 0x243c0ae8a8b111e))) (q (q (w 0x24ac2bd8139070e 0x1ac434b8a249ba3 0x37f634b894e944b 0x3c8c14185691c81) (w 0x39e41c3838b06f6 0x38666be8a1f0796 0x386670c8a2f1249 0x1a2c721c221063d)) (q (w 0xbfc54586bf143a 0x24ac48786bf870e 0x27dc46e4e199c32 0x3aae03488649d3b) (w 0x23aa054c04f0151 0x1a4a475c38b077e 0x25842cb83970696 0x2d742ba84e9125e)))) (q (q (q (w 0x192c360907f0d46 0x1d221a5c6a316d6 0x9e41ed457581ae 0x48427b43db84ee) (w 0x44005800f0816 0xc525b5c61f1a8e 0xc5634984f701be 0x3b2e35183d91d21)) (q (w 0x115277ac3b51b99 0x1a946a34b7996f2 0xd2a771cdcb1dc6 0x155c733434b939a) (w 0x3c9e497890e9e03 0xc2466a8c4d0465 0x15c47204233870e 0x19743588a229e53))) (q (q (w 0x305c6a84a238b32 0x3d4634c891a9aa3 0x40247d884010505 0x17bc30a86870d4e) (w 0xf261e4845a8803 0x2aac5d8909f1fb1 0x3cb46238fcf0486 0x3b5a22dc27705fe)) (q (w 0x32140c480090216 0x35f46208f2f09d2 0x3aec63e827d1aaa 0x3c943e14c479d7a) (w 0x1d544034c859f7a 0x12dc0548440900f 0x1b847f9820b059a 0x11ac230855f1882)))))) (q (q (q (q (q (w 0x3aec63e864d09a2 0x193434185ed1d7a 0x134427c8c7d05d2 0x110425b40a99d76) (w 0x355428a80a88417 0x100477140a9987a 0x3b5e5178c3c8803 0x173a1e4c6550791)) (q (w 0x94e3298253086e 0x1b1c358869912a9 0x18ac75285b6886f 0xefc48f89810dc2) (w 0x28bc4b086992222 0x3a9434c8ce29d4b 0x338e51786c707c2 0x338c752d1111ca9))) (q (q (w 0x3b5c5b58557086e 0x251c7018a2f0a2a 0x8a4345831e886f 0x305a2abc387151a) (w 0x26ba671ca630792 0x36c0904f2f8d2e 0x390c31386c49f1f 0x390e4b2868b070e)) (q (w 0x35227c8c00f0815 0x31f27d6c3a5219e 0x16c45bc4fb79d76 0xbb460b45b193de) (w 0x39e479490aa9f83 0x3fb62b48cfa9fd7 0xe6c140835b1a2d 0x3fce4628c3116ba)))) (q (q (q (w 0x247c65a85712185 0xe346c04ff79afa 0x38646e888d09b03 0xbbc0134dd18cba) (w 0xadc6c64e1984ee 0x1b447a28a0f13c2 0x22546b983a70276 0x13e4482890f1702)) (q (w 0x1fac4108a1313ea 0x14bc2c24d8d9052 0x289280fc4c11ffb 0xf42819c65d145e) (w 0xf463518e791e52 0x32d21a5c34b1221 0x39fa1e8c3d11fda 0x1f8c2024e799d3a))) (q (q (w 0x3ca61c38dea9cff 0x36ec7f6c8f714f2 0x3341508026a083 0x30b418e84f6804f) (w 0x1fac7698680863b 0x1a84559882905aa 0x17448598de4985b 0xc746a3864d185a)) (q (w 0x1a1c30a88f31f6e 0xd6c6e586a50d12 0x1a64511854114f2 0xa0a616cdbb2082) (w 0x30b447f4ed385de 0x2a0c1ce88f4985b 0x22d416e84c51972 0x23e44828909121e))))) (q (q (q (q (w 0x3ca447b5043855a 0x180630090389e53 0x243a013c4df004d 0x3ca679488f7143e) (w 0x150481cca511211 0x3ca67948c2d209b 0x9a82bcc2d1211 0x312450881f10c3e)) (q (w 0x3a6c16286551566 0xf6448186e11bce 0x14dc2a188b520de 0x23cc6aa8af514a2) (w 0x3ca46dd8c2d0d32 0x9e487905706b6 0x280428180491839 0x208439c89f50e32))) (q (q (w 0x1a8416e8f391056 0x12609a8ab30502 0x194436e82c70b91 0x17446f389030b2a) (w 0x12460188f48e33 0x355457a88950e32 0x241447c835b1bd6 0x3ff2024c8710d46)) (q (w 0xe744148a830fd6 0xa0435082dd2086 0x225415487191566 0x23d46f58d5515ea) (w 0x14e42a188b51972 0x9c02485370a7e 0x23e4482890f0d46 0xd6c7948dbb185a)))) (q (q (q (w 0x15045284027a0ae 0x30b482680268093 0x9c516890e804f 0x37ec1298f8c804f) (w 0x1b046468c7d0d4a 0x12401342538b2a 0x45c27b4027a0ae 0x45c0a289788093)) (q (w 0x9e01388fe8e33 0xfb41f382dd1e71 0x2ae416c8a6e945b 0x30b63b58a2d06b6) (w 0x294480f853f0a72 0x323648288f90992 0x66a65cccb107d5 0x1ce407a816b002e))) (q (q (w 0x13147fe40178e8e 0x3ca608e8f789bcf 0x5ca3b4c7690a69 0x358c3614ffd80d6) (w 0x338667089cea087 0x2942177c2ef1ce9 0x242427c86e91702 0x15ec01388f70de6)) (q (w 0x16541188db49ceb 0x18f2118c6150bd2 0x24226dac6cb0576 0x2422826c8f70de6) (w 0x3c243685057925e 0x243c4f083ad1a82 0x1dac4068a1313ea 0x14a425d905719c2))))))) (q (q (q (q (q (q (w 0x150c2028df314a2 0x57c43c88211426 0x1a8441487eb203e 0x294482b8dba880b) (w 0x240c38c82309a83 0x243c45a88f513c2 0x208450989f51b1a 0x350437e815f10f2)) (q (w 0x15ec01385830972 0x64473a83e11b76 0x1c6635088290fd6 0x18ac5ba8c8d11e9) (w 0x242445a84c90e5a 0x1e6c73a85990d62 0x205c41487eb1056 0x57c43c86a1104e))) (q (q (w 0x407c6dd892f0d46 0x14dc35088290fd6 0x2e0438c85390a7e 0x36ec20284f90e32) (w 0x3e8401344059cea 0xc5c49147198af6 0x243c4818a5f0462 0x1c9c2f482ee8463)) (q (w 0x234443489c10222 0x8c2177c6151162 0x10144fa8dbb13c2 0x15ec01383e10dfa) (w 0x12e473a88211426 0x1a8441487eb0b06 0x13e438c8b810e32 0x240a646ca510e33)))) (q (q (q (w 0x109c08887271dca 0x113c44a884d116a 0x1cb26a0c6a308f6 0x16146a087690bf6) (w 0x57c43c86b10992 0x14dc29f85390a86 0x1bf43518c0f191a 0x15ec01387190cba)) (q (w 0x39d41f08dbb0b32 0x205c41487eb0f62 0x398420286a1104e 0x136c26a8c94880b) (w 0x2bd2177c2ef10d2 0xc24190887b180a 0x2f744798a7111ea 0x23d238cc8b50d32))) (q (q (w 0x2bd45e986471c62 0x37d41ad8e3d0636 0xa0a43dc6150b2a 0x13543228e191dde) (w 0x1a9c3528d47015a 0x37d40f8887b0d86 0x18542ca85a30832 0x23d4812847290f7)) (q (w 0x1f8c6f58ec716da 0x21ec42644738b2a 0x1c6423985830996 0x37942ca85a3083a) (w 0x36ec30a84050ba2 0x15ec01386e5121e 0x1a6449147199cea 0x8c243dc19117ba))))) (q (q (q (q (w 0x12e422284fd15ba 0x21ec45a84730b06 0x9c3728e75121e 0x10742d681910af6) (w 0x1c646f285950b46 0x36ec20285d10c2a 0x4402118c4051bde 0x8c473044739f7a)) (q (w 0x37bc3728b808463 0x9c27c84050462 0x191c6a840278af6 0x1bcc2c184b90d06) (w 0x1bcc5e28dd08463 0x249227ec699080b 0x57452887198d32 0x22da43dc0270af6))) (q (q (w 0x57461e49239d9a 0x26a2538c0270af6 0x1b4256ec9371ef6 0x28944ae4bd3876e) (w 0x3fcc4684a259d3a 0x2f5c7fb4bdd9176 0x32360f888ee97af 0x24ac4348fb700ee)) (q (w 0x1a645128bdd17ae 0x208401384cb1bb6 0x160c25c865d14e2 0x289635088290fd6) (w 0x289651286e51d79 0x23c608888f11f69 0x297c45d889b10a6 0x201c31e4bdd9092)))) (q (q (q (w 0xadc4f08521047e 0x35cc7a286d10276 0x284c4fa8dfd074e 0x197453886a11042) (w 0x29c46fe4521944a 0x201e4f089c08c7b 0xe6c5ae89e11271 0xd2c1ad8c0307ce)) (q (w 0x13e435189610d82 0x2b0c7e888068697 0x15ec1a589451256 0xd6c4d68aaa8697) (w 0x29f454e8ac321f2 0xd2c37289451256 0x2b0c50448078376 0x2514434892b14fa))) (q (q (w 0x26b46ed8bd6935b 0xd2e26589f50696 0xd2c37289ad11a1 0x27d440385830996) (w 0x1e6c013863d0d32 0x20a43f588211056 0xd2e2908a710d42 0x2b72403ccb11571)) (q (w 0x1a844108ddb0d2e 0xd2e29080270696 0x14864928a8121f1 0x232c0f888ef0d32) (w 0xe8c81e49ad80ee 0x1dac504ca2d1572 0xd2c5288f2e944b 0x289c27e887a8697)))))) (q (q (q (q (q (w 0x29443588e9d142e 0x3d74379866289fb 0x12e42f78615208a 0x198e41487eb0b06) (w 0x2944331887b12ad 0x198e350834b004e 0x2e4c47780ad0cb5 0xa5433f81f100ee)) (q (w 0x22dc427892b0602 0x411449789310d32 0x1a842bd85ef0c2a 0x218a14ac3e10322) (w 0x13f43318295135a 0x160c52884b90996 0x20a43f58821004e 0xa561a585990d42))) (q (q (w 0x411437986991245 0xbba331c0270696 0x1f4c5ee85191bb6 0x1ac4331892f19c2) (w 0x284c0af8879004e 0x166427e8e8f052a 0x12ec25c88210696 0x1fac2c085830996)) (q (w 0x232a177c6a11052 0xbbc455886311e2 0x13f425c84cb1092 0x2084013858314a2) (w 0x166435088290fd6 0x343a14ac2950696 0x225c45380770bd6 0x258c48f42ef908e)))) (q (q (q (w 0x13e44f086991222 0x4114350882113ea 0x13f614a834b004e 0x24fc4f08f351375) (w 0x1a8441089f514a2 0xa541a5802709fa 0x24943798ecc852b 0x253a1a5c15d116e)) (q (w 0x37c445244fd82ba 0x97e09b825e8cc7 0x21ee0ae8f831255 0x23c62fd90db136d) (w 0x1e3e2fc85fb0f1d 0x248e45b811721f1 0x3fdc86d83d11239 0x1b84315864b1246))) (q (q (w 0x345c1ad83e70736 0x1b946be86a31cce 0x24c634b88c287a3 0x2a543b382b71b35) (w 0x21a2478c8f121b6 0x270416d8c8300ee 0x2acc1f390db1e72 0x1dac4028ab90c7e)) (q (w 0x22c4154901f0ece 0x29f44da8df121f2 0x19741e889cf1256 0x14dc0af8879004e) (w 0x150c29c853f0a82 0x1fcc415879b052a 0x1a8441487eb1042 0x28b21e8c6990c7a))))) (q (q (q (q (w 0x407c3b5863f9572 0x37c41548891135b 0x22dc46388cb1246 0x30b2513c15f10f2) (w 0x198c538c4c9203e 0x1a5c4d5891d135e 0x14fc0af88790d46 0x20ac3cd82950a72)) (q (w 0x209c40b88290fd6 0xf4434c863d0d42 0x22c415489ac8cc7 0x29f44eb8df121f2) (w 0xf4433189cf1256 0x20a43cd87eb0d32 0x9c31e86a11056 0x14fc2a0815f10f2))) (q (q (w 0x1b821e8c2950a72 0x7420b463d9d96 0x1a8200ec455089e 0x24bc49546639b56) (w 0x41f47e449ada08a 0x40fc20e84070876 0x1a8c87c8aaf1dca 0x22ec114811706ae)) (q (w 0x2b6a21dc91312ba 0x3b944dd8aaf084e 0x249454085210452 0x2a844c04a818d46) (w 0x109c17789e9109e 0x1da4424847b089e 0x21e43588a7114ce 0x327c2c286a302be)))) (q (q (q (w 0x205c3d88a81181e 0x20a43f58a27104e 0x1a84415879b135a 0x1a642bd887b0876) (w 0x13e429b854107a2 0xa5429f85390a86 0x3232177c6a3004e 0x24942908863105e)) (q (w 0x148625c84c90996 0xc8c458868b14e1 0x29f44eb82291796 0x148417789cf1256) (w 0x1e6c3f58817144e 0x1a844158829104e 0x1a6443d89ad0876 0x15ec27c83d10b32))) (q (q (w 0x14dc0af8879004e 0x150c29c853f0a82 0xc247bb42ef852a 0xf4645c88b71246) (w 0xf4461e8c271bad 0x14dc2a182ef0d32 0x150475e8027052a 0x1a641e8443b852a)) (q (w 0xa542a18537004e 0x3f5c40443d185de 0x2abc371841d058a 0x8a41ab90f907b2) (w 0x1486351891114ea 0x92c5c1830f1d85 0x3d34885833b1556 0x14841eb814516ea))))))))) (q (q (q (q (q (q (q (q (w 0x1a8c1e8892f0d32 0xbbc14a8537004e 0x29f464443d18876 0xf444a286991256) (w 0x150401382ef0876 0x379c5124295852a 0xf4609a8e1485df 0x1da221dc1351c5d)) (q (w 0x1992290c66508fe 0x1b9486e48499812 0xa5614a8e6090f7 0x20a43f585210b09) (w 0x1afa290c827102e 0x1a6449546bf8de6 0xe447d38af49247 0x1a6448f49818612))) (q (q (w 0x27a60058f90935b 0xe1c27286f31515 0x289e1cd8fe889cb 0x26a2533c22919a9) (w 0x28741fa49a98d2e 0x29d62ee829494e3 0xa52540c6e91789 0x220a540ca811d4a)) (q (w 0x285c4e04a9594d6 0xd2a50bc939118a 0x9c2bd81710d32 0x30cc74a8a7882e3) (w 0x5c437985d10bc6 0x8c43f189f51246 0x1bcc7668ed9142e 0x174427c865d05fe)))) (q (q (q (w 0x1c640138a95052a 0xa520b8ca751502 0x5c67ae81710bca 0xfc1a5ca751359) (w 0x2ad201fc17102be 0x176436386b10d32 0x30f20b8c2950baa 0x175601389ad130a)) (q (w 0x168a38cc5e5127d 0x24924c2c4850906 0x5c42ea86990bca 0x111457b4171852a) (w 0x1f8c41e85830f8e 0x247c2a08b6d14be 0x174434c89111256 0x29d40b8803f052a))) (q (q (w 0x5c63729032807f 0x2fb2222c4fd1101 0x8a486f8877070e 0x2542222c445208a) (w 0x111227ec88302ba 0xa54013857b0bc6 0x11342c14445807e 0x2c5c39787e302d2)) (q (w 0x175609a82950a82 0xc5c2ea840512b9 0x2d6c55e8230880b 0x24e435f82ff0a82) (w 0x1114202892d128a 0xa542e8802702e2 0xf9a0b8ca75007e 0x30c2118c7911522))))) (q (q (q (q (w 0xe6c7fa82311d3a 0x1b9449789a916ba 0x26a2202c2950d46 0x20ba222c883208a) (w 0x8dc2c1826f0996 0x22045b68aed0fc6 0xe9c79e82d50d2e 0x9c2e88c070a82)) (q (w 0x10142229049052a 0x5c453a803f004e 0x21d48228c32880b 0xfc14a8027080a) (w 0x111649789a8880b 0x4d422288e71381 0xe6c7368230888b 0x8c635186e516ba))) (q (q (w 0x23a434b90491369 0x8c601384450462 0x24e434b9049126d 0x29d40b884050462) (w 0x39520b8c03f004e 0x17944ab42318b5a 0x424c551440582ba 0x8c427e840510ee)) (q (w 0x1a5c517894e8463 0x13fc32f87ca880b 0x1f8c2c18697135e 0x10145528541162e) (w 0x9c14a8231026a 0x424c4ab42318af6 0x2caa202ce550bca 0xa5401384050462)))) (q (q (q (w 0xa52118c171007e 0x395414a44059dc2 0xd5c7e98d0e888b 0x17442f284fd9112) (w 0xc2c50286928bab 0x197e351909106fe 0x175447485e513ae 0x16547e68ec70b4a)) (q (w 0x101411484451f4a 0x1c6414a85d1004e 0xa5401f81710462 0x230c35f894e807f) (w 0x8c62f188a482e3 0xa5235fc5e51155 0x17744a847c79d6e 0x3edc17491128f97))) (q (q (w 0x28167928f9a905f 0x3aec7db8fbd1556 0x92467c90f8942f 0x270253ad0d70486) (w 0x177448f4a818bba 0x2a562ee88829523 0x2bd47d8824304d1 0xd2c1148fbb06fe)) (q (w 0xa542e880270f8e 0x1a6461f434b807e 0x5245c447c7852a 0x3f4428b85d119a6) (w 0x15ec27c87c721ae 0x9c01f834b052a 0x9c27c834b12c6 0x1116222834b807e)))))) (q (q (q (q (q (w 0x3512202c34b0809 0x3f445358a93139a 0x12b4804843d00ae 0x10147748e4b0b2a) (w 0x174401f834b088a 0x9e27c8027052a 0x23fa01fca63121d 0xe9c1404295804e)) (q (w 0xa5437890408697 0x1b141ad834a880b 0x3c9c47a86150de2 0x101414a8dbb1bca) (w 0x3aec11988f6880b 0xa542028deb0de2 0x8ce14a86f11fda 0x439432682bf0d01))) (q (q (w 0x22d46fc8fb71f7a 0x10746a384d11d76 0x1a24352831d173a 0x185442a901d1446) (w 0x1a844108a131b76 0x10146f282331bd6 0x243a119c2950de2 0x7dc2c9431d960a)) (q (w 0x11160978e12880b 0x20843588e7b1f72 0x20843f98909063a 0x1454438431d884e) (w 0x37bc350831d0f8f 0x2ae2119c2950466 0x8cc481431d983a 0x258e25780ce8467)))) (q (q (q (w 0x223a511c4e91685 0x9c0b74a7d94fa 0x2a8428a8ef89543 0x2a9628a8aa09547) (w 0x5c449b8a191369 0x1a5c48e84e5145e 0x5c66fe82330d32 0x154c8508bd5126d)) (q (w 0x26bc4da8adf084e 0x8cc0138ed70d2e 0x37f40b88c351546 0x2abe1b383e682e3) (w 0x30f437880a9188d 0x2ad608f88188153 0xe9c73d88a90d99 0x284c4158789026a))) (q (q (w 0x42c87c48a99042 0x3c947ef881f1556 0xf4c7f14abda1ae 0x2a255ecabd07a7) (w 0x8cc0b88aa107c2 0x2b0e0338d3c8153 0x24dc61d90d7142d 0x3ad445486971186)) (q (w 0x1a8455086f10152 0x3adc0b88aa30466 0x59460e863e8153 0x24dc09a8f5f142f) (w 0x31f460188a50552 0xa8c34c891d1aaa 0x26d44a386e714c6 0x26644b389ab135e))))) (q (q (q (q (w 0x1ce43cd80270d2e 0x1a8441089f51056 0x5c455180a9186a 0x88478587e092cf) (w 0xd6c54e8b2d0216 0x249446590d70502 0x281419f4999927e 0x247486b8a7507a6)) (q (w 0x1a5c46189370d32 0x1a844b38eb51152 0x5c455180a9186a 0x100480e40a98466) (w 0xf4e671843682e3 0x3f5a0b8c6f102e1 0x1074371881f058a 0x40fc77984f70ad2))) (q (q (w 0x2c144d3443787b2 0x1fcc4ef88c1086e 0x1a8441588210f36 0x43e41ad868b0d22) (w 0x44ac4a68fc30646 0x45c4d08bf1064e 0xd5c822822902ba 0x1a642cc887f1236)) (q (w 0x9c11980a90bba 0x230e3168db6886f 0x155a4b3c515086d 0x101441249af8dea) (w 0x1b8431586650972 0x277c43683d90ac6 0x20ac413879b102e 0x31f41ad88891c9e)))) (q (q (q (w 0x1b9c5318a3b0c0a 0x230c439888f128e 0x101644486a11042 0x2b7c2a98f0b10d9) (w 0xe444c08819111e 0x322486b8fbb0216 0x26bc43b840510ea 0x5c44b3888910e6)) (q (w 0x8cc2ee8699086e 0x8dc7c544058152 0x109c39c8dcf1d66 0x399407686a11056) (w 0x236c1c38ce514d2 0x253434c891b0452 0x2f5221bc0270d62 0x26047dd4825884e))) (q (q (w 0x259c412893492cf 0x260601386991236 0x28164608abd1269 0x26044d38eb51152) (w 0x10dc35086991236 0x24aa21bc5dd004e 0xf4e0b883d3135e 0x25744b388251259)) (q (w 0x9c5f383d31226 0x2a42028699086e 0x3cb460c43d38466 0x26bc492891115be) (w 0xe4464288ba92cf 0x435c7dd85530216 0x244c4968adf1912 0x109c5ea896712ae))))))) (q (q (q (q (q (q (w 0xf4c34c843702e2 0x395411980a9080a 0x2a4202843702e2 0x157c6b643d38466) (w 0x251c3738aad0c3e 0x27d41e8496793ae 0x26060978e1487a3 0x1d5c3828c1d16e1)) (q (w 0xacc1f547058ea6 0x1e6c382823d05b2 0x37c42084a3b8e72 0xd6c51383e68823) (w 0x2f1c31e4a279f76 0x2d6c51d86e70ac6 0x10445138003128a 0x241c7a781230266))) (q (q (w 0x39f41e889671302 0x5c401386b1084e 0x27d4415879b086e 0x104635088210fe6) (w 0x32240858f250fc1 0x232c492839b21ae 0x22a44618999127e 0x208434c84111d6a)) (q (w 0x2a421b81710d42 0x395420283d30466 0x2a4202843702e2 0xf4e4d480a98466) (w 0x2a44cd85151105 0x6542404405804e 0x152c77d87b90332 0x18427f870d0e0e)))) (q (q (q (w 0x5940b4801901de 0x884785880a832b 0x2bd487c8b2d0216 0x4d449c90d71fca) (w 0x26bc4d641998246 0x9c054899b07a6 0x3cfc50b44118466 0x24e41548135086f)) (q (w 0x247c2fe8c0315ea 0x27043738a630d32 0x26ec4db896b0d62 0x9c4cd83d302e2) (w 0x1ce43c4879b0466 0x10444a886a11056 0x285a240c4050152 0x322449c83a71fc2))) (q (q (w 0x5940b480ed00c2 0x229a2fec9b712d6 0x247c0cc85fd1be2 0x120475a88c50d32) (w 0x20843cd87391426 0x10444a886a11056 0x10141e981711376 0x9c054899b0466)) (q (w 0xf4c0b88e548333 0x8cc054899b0332 0xd7c14040a9804e 0x36cc19741998742) (w 0xe9c73642339596 0x22d46fc905a87a7 0x189c70d84f6880b 0x2fa4362829f0d12))))) (q (q (q (q (w 0x104637a838719be 0x277c45a814b121d 0x52c1ad803e8297 0xfe350882b0f36) (w 0x23d448786e721cd 0x30745b8870c8297 0xc2412a84488903 0x280409488f50902)) (q (w 0x242444a803b02ca 0x3b439c89051bf6 0x17f64388449823a 0x37f2313c4890d85) (w 0x286443a44118822 0x21dc84e893d1456 0x9c3588aa51466 0x36ec61e8aa10152))) (q (q (w 0x22a613e8fb68c7b 0x824015804f00f1 0x24f417f908f131e 0x3aec4548b2f1bfa) (w 0x2a8405485ed0de2 0x18f40af8dbb187a 0x30f42088aa08057 0x13345a344118056)) (q (w 0x2f5449f885100d2 0xfdc16785cf0842 0x18945978a6918fa 0x42941048a6d0d4e) (w 0x24f45f48e430d8a 0x9c37a909d070e 0x36ec61e8aa10152 0xac20880ed1bfa)))) (q (q (q (w 0x134477f402b8c7a 0x3aec2f68fb7105e 0x2a8405484f90de2 0x18f66dd8411987a) (w 0x3cba119c3a70465 0x2c4c57a482f8c7a 0xd6c46886a30dce 0x273c21b88b09153)) (q (w 0x10de1948003026a 0xe8c21b86a31775 0x277c45482810736 0x1e243cd835b0726) (w 0x22a6350882b0e72 0x20bc4548a631d79 0xac61e8aa10152 0x1a8441083d31546))) (q (q (w 0x3f12417caa30056 0x2bd47a989450dce 0x1c541c8837f165e 0x2a744a248a986b6) (w 0x1202483c8a914c6 0x3bec09989678252 0x24fc44c849d032a 0x27d4001893b126e)) (q (w 0x65438a8f52832b 0xe441bf8393165e 0x1e6c414882106b6 0x1c56350882b0e72) (w 0x241c38a8a9d1bad 0x30f455080a9105e 0x2a8c015863d1b76 0x20be34b88a48e2b)))))) (q (q (q (q (q (w 0x2512452d03b0d41 0x22a4531816521fa 0x22a6350882b0e72 0x2ae2483c24b1ea5) (w 0xec49bc16512ce 0x24ec4048899032a 0xe6c1d589070006 0x20262408762832b)) (q (w 0xb647e880031276 0x48c099812906d6 0x5940cc828107d6 0x1a8441587390f36) (w 0x22440a88fd08333 0x26640cc80131132 0x352445288a9032a 0x3b4085811f023a))) (q (q (w 0x20a43cd87390e2a 0x2a8c350882b1042 0xc5c55080a90c7a 0xae0158dbb187a) (w 0xac87f84111dc1 0x1a4473986c28057 0x168419241518d16 0x424c7a841958d86)) (q (w 0x9c01580a9129a 0x18f60138f508823 0xd5c687806f103d 0x3ad41e98a048e2b) (w 0x1a84410865f134e 0x16942f2871510fe 0x41241148fa51342 0x3f3480484110c7a)))) (q (q (q (w 0x165401382950bd6 0x339a14ac0a90056 0xc82013c0a9004e 0x94a0a8c32702a2) (w 0xe1c362861f0c42 0xa5401388f70dea 0x16a2129c0a90056 0xd2c01f4411883a)) (q (w 0x42c4806403f9bde 0x18f62ca85e90c2a 0xa54129803f0151 0xfc378863c807f) (w 0xac054835b15ea 0x54401fc295004e 0x16c20a8c02b004e 0x7dc09980610852))) (q (q (w 0x22d470b8c49183a 0xc2412883ed1df6 0x52c47a89091d6a 0x241447c8871112a) (w 0x1a8441587390f36 0xac28a863d1bde 0xe4c1ad81510152 0xa54129802715ea)) (q (w 0x104611784108b63 0x23d475a83090809 0x1044202c8710296 0x165457a85b10d76) (w 0xa5412980270a2a 0x10460a880a90056 0x37e45c18d030815 0x22d435383cd1612))))) (q (q (q (q (w 0x101475a83090506 0x1654438814b11ea 0x8bc0a5c0a90056 0x5442088327045a) (w 0xa5412980270a2a 0x17f441541518056 0xfc42a8def0d42 0xac28a83290006)) (q (w 0x94c01381510152 0xe440a5403f852a 0xa520a5c027023e 0x23e422443cd8f8e) (w 0xf346f786a11056 0x54401f814b10aa 0xa5412980270a2a 0x9aa01fc0a90056))) (q (q (w 0xa0c5f289ff058a 0xc2c3e1814b965e 0x8a41914151861a 0x94c279869284a7) (w 0x40247e68c9102a2 0x8a489589af1f4a 0xfc01385eb0b2a 0x546054802b052a)) (q (w 0xd6c2ea834b111d 0x1e2439c843684a7 0x275c727882b0f36 0xe9c1e98acc879b) (w 0xe4c1ad8253079a 0x4cc6c542538552 0x1ce46c98efb183a 0x2514727882b0f36)))) (q (q (q (w 0x21d444c893b127e 0xe4c57a8b2f04a6 0x17ac804835b06fe 0x94e00182290b2a) (w 0xc34185814b080d 0x3c6c12981948297 0x54428a84f91912 0xa540b885a50cbe)) (q (w 0x9c1148fa50296 0xfc2f58fcd2012 0x656054802b0b2a 0x52c2d286b90d25) (w 0x17ac80482291f4a 0x1d4c11942538b2a 0xa041b5835f0eb6 0x209c3c488170cce))) (q (q (w 0x21ac35083a71056 0x22142ea84fd14fa 0x33347274233862e 0x8cc09a8f8113ae) (w 0x8ce07685eb0b5a 0x1e6c39c89371b25 0x393c0cc882b0756 0x24ec49f89450bca)) (q (w 0xc11988751132 0xec12682531f76 0x42c08e84f3080e 0x5c432f819501da) (w 0x18147d290091f9a 0x17ac2ca82290b4a 0xa5401f80270a2a 0x9e0a880a90056)))))))) (q (q (q (q (q (q (w 0x2562015c35b1599 0x1c2c3b6403f8de6 0x1e6451240a985c6 0x656816858282a3) (w 0x242a0ccd103121d 0xebc3674233804e 0x270c264878e84a7 0xebe34c8920852b)) (q (w 0xc241e6c11f17fd 0x1a6434b89211356 0x24ec0a781570f7a 0xe445f643d3931a) (w 0xc24606822d0d26 0x24844d586a309ce 0x1a5434c86971396 0x263449d83d3139e))) (q (q (w 0x14444c643d3938e 0x10463228c1e880b 0xcea21bc1bf02c9 0x15241cd88c702aa) (w 0x1b1c2fd8ce10d9a 0x26dc82489c28893 0x13f62ee85e5120a 0x1a844108a130891)) (q (w 0x1a5c4e589ab09fa 0xc244c689c70d2a 0xf4c20283af133a 0xa0a1d7c9c71276) (w 0x8e42dc43d385f6 0x40ac33444058766 0x1a9423289648893 0x16e6013894a8b63)))) (q (q (q (w 0x5a42eacd6708a9 0x20ac41487390f62 0x18f634c89188bfb 0x1a9454c80270a22) (w 0x264480e89888cbf 0x18f2333c5e50bc6 0xc246d24715804e 0x1ef634b89888f1f)) (q (w 0x119423584e1203a 0x285c49944e18d4a 0x5a416980610486 0x48c16a862b11fa) (w 0x205c0f283ed0cca 0x209c1cd879b0e72 0x264472782811056 0x12e427086750156))) (q (q (w 0x1814360835b0b26 0xaa44c6895f0d7a 0x24ca270c6a50cce 0x39043c78997074e) (w 0xfb416f899111fa 0x1a84140882b0f36 0xd6c27081f710b2 0x199c3608af50722)) (q (w 0x3ae44cb44e18d4a 0x36442ce8281075a 0x2408580e709ee 0x199c27088bf0312) (w 0x228443e84e90a4a 0x1af41ad837f004e 0x1c545f485b90d82 0x1454288865f0d4a))))) (q (q (q (q (w 0x62616783dc81cf 0x18741eec38b0d89 0x1bd4622890a89c3 0x116c6a8461d804e) (w 0x339a22dc6f509ca 0x274c56f89bd213a 0x13e42bd823308b6 0x162c560802713b6)) (q (w 0x15ec1f08a2120f2 0x23f222dc61d004e 0x264a2c5c45b0a22 0x299c31e461d8a22) (w 0x162c22d861d0a22 0x262434b89928b17 0x14442c5845b0c3b 0x165488e85ce88b7))) (q (q (w 0x116e28a845a8b17 0x10fa31ec68d0b9d 0x20b232fc4a3001e 0x1c0ac46678d32) (w 0x151431986d08e2b 0x1f1e2ed8f2a8f1f 0x171a220c50b0881 0x101a40fc64f0866)) (q (w 0x59242ac157029e 0x373a452c1690032 0x35ba217c23b085e 0x229438748a9874e) (w 0x1e544fb873318da 0x1a8c37e48c78f22 0x33a483c6c50d86 0xe2c50e49378412)))) (q (q (q (w 0xc0c37983fd177e 0x1a9c1bd8c649277 0x271402c8c9692cf 0x26062f6904a92d7) (w 0x263e1178bf116e5 0xcb24ccc34d0731 0x156407349a98556 0x1d94401861281cf)) (q (w 0x1d961b38ed08ab3 0x1992401c4271719 0x35640b249ad87e6 0xddc81749af81ee) (w 0x21cc38188b6936f 0x3c8a381c9111256 0x24624e1c56b0aca 0x18546fa4a05804e))) (q (q (w 0x1f0634b87c0944f 0x34b2515c47b1ff5 0x10942274a338512 0x1b945f14a3b9b32) (w 0x187c6b14a678d46 0x212a536cd170d86 0x212e0f284af096a 0x29d611d842b0b79)) (q (w 0x10fa53ec43f0a1d 0x151c2bf4aa18946 0x20fe3fb883e9547 0x1b8a552d0371de1) (w 0x2ab637086ff0d46 0x2a0a55ecd5b1e25 0x23842e74acd9942 0x2b7634a897c95b7)))))) (q (q (q (w 0x1dbe3ad876f05c1 0xfb257bcccd0d41 0x5545fc4b1385be 0x29440918c50962f) (w 0x101c67580ed15ee 0x1444779840b0812 0x215c237846308d2 0x118c23485131032)) (q (w 0x3e94333440b88de 0x17642ef880b19f6 0x118c234840708de 0x11a43df840b10ae) (w 0x2942205c46f08c6 0x1a543ea45df8a6e 0x1e0e3c1832e8ccf 0x6ba3d0c7a10fb9))) (q (q (w 0x9c33347dd8116 0x118c2058d1f12fa 0x42231c46f08d2 0x165421986930a46) (w 0x5a47b6816a88d3 0x1c442758b9688df 0x206612482668ccf 0x2f7a313c6870c4d)) (w 0x2cae1848bfb00aa 0x2d0e03780750fd9 0x13fc27f1989 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,19949194611137382822494212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,99515802632220),(11,15975150599754777567237),(14,99143871166988698312605766),(19,16979533911),(21,226512079429694),(31,1157564208629350464),(33,10551960982613777399815),(36,115461875736729),(62,38387564173825981395951641),(63,131956429430928),(65,47193029724323313617874886896212115460),(72,1139532766213562525),(74,51682885181447),(84,33853833920188962826453008),(89,14362542177),(91,1148518521837527190),(94,72844237712862870622011528),(113,7674732831760427630725),(115,9445872500154771431545),(116,116010960257179),(126,1033125766064871907334),(128,8191075032089131950227),(158,212945636025492529259076435972),(165,38552297673989447882213834889935224964),(168,71115989949248703876587916558055432221),(173,8781695141208258961583),(174,1008912431551160473),(183,125359358943328),(184,1139543212245655721),(196,9372022455321329352886),(199,1004404982089474194),(202,4685909895568496795703),(204,1144014372185055295),(216,8080394567646874599564),(225,10551960982613777358867),(227,67962582286406772106685809587392741382),(230,8228094621026117386380),(231,62870636590030026458628232),(233,4685981954812271845401),(235,2576128490155799620174094440783916),(237,122607224676495),(254,15302656096),(261,589328980125787105439928926342),(264,1315106070263537668),(265,170982581846078),(268,59848063818106017361830023),(269,1315079681447600132),(270,1315106069726666765),(271,869295344739147911),(280,1026906485068472348),(281,16979918935),(282,1697926882869567510),(286,1324087980348203014),(287,1324114368627269638),(288,1324114369164140550),(297,1720444882952609847),(303,14647106643980540108804),(313,122113314269304002955452469),(314,311992928758686608703401328670),(317,126457663250599),(319,13209309965838314905647),(320,544992733879058492),(321,12483674284),(323,11807303351597028188180),(328,111225344837124888237309997),(329,126034501461787381667758092),(330,1657456611449176161),(343,10551960975468025602070),(346,170427993677839),(348,16912416869),(350,1039908020563749124113713905678),(352,105015844151468),(375,479170744036687511012086748975743252226077),(379,106115355779217),(380,132504104681649),(386,1697914241036107814),(387,311994441502579288907440308268),(394,75566202600099326507532468),(398,2150098845719558013830939430526982),(410,29319661219447290957447199),(421,4686017987456105152567),(424,67103020661321796974485639),(426,100067639189659),(427,1031423831812808851),(428,108209708009455643145977879),(433,14905446626656480772125),(440,125358352932996),(442,307041168527758110209454997532),(443,106115557138606),(444,1153027618150523025),(448,76473081297118850762317849),(452,106115557081245),(471,7181353014),(472,1720444882952609823),(476,572010485164728342),(479,140200686117036),(484,9445881507353221144751),(486,125906229543045),(488,1860043276791767065),(489,1085469776657367185),(493,864796144030818462),(494,1153060608667033773),(497,3210026235790281138201),(498,11806425149670295044141),(504,138553498476640),(505,279808000370424893023302664236),(512,9445872514449899561129),(513,9445881521098123239623),(514,4685968447862754172975),(515,108311694327940),(516,109411205955716),(517,968354193227153521),(518,124804368744580),(520,8892375605650516467910),(523,1459221259950268420),(527,125358017388676),(535,3837386685925652897799),(536,12027736550504854511622),(539,10330604557878645956628),(541,10330568524685056909337),(542,117661570228358),(543,126457663250566),(544,126457193095302),(546,1860034479557697561),(548,11843318662559812943920),(557,139103321989303),(559,15053020595190753755202),(561,80273342496881),(563,1153060606855192724),(564,4685803659969039927738732335292563),(566,2251609936497483573855380341899308),(567,693267278405405726601897902086),(568,8191322758105713942663),(569,1022417732271071382),(574,111225344864159681416372293),(576,122414069709916001290829830),(585,13577312604388730724423),(586,13577312602189103489072),(589,9335065917328211706009),(590,1860056472676393039),(592,33249297426092078395867158),(611,12618144956902162227225),(624,1153060609002578093),(625,9445881510650816422063),(626,9335137974922383892649),(632,1126021967331434643),(638,9335083925125624324201),(642,3468379737509561810964),(646,14966907031),(656,4203859268754592015650423095596728113984716828),(678,122407650373614628820762655),(680,99517749076101),(682,105785658223679725256687646),(683,9445872502352050036905),(684,307042076882518952194490089516),(698,28412155085388391460806675),(709,71939609694265668510605484),(710,1540300897656692758),(715,15436906723),(728,1153060608935755995),(732,1139528366354800704),(736,131407277514886),(737,619042261483807790925434208406),(746,812155769087243837049850224648),(751,122603667595361),(762,9445881522747994464413),(763,1148557008301383839),(766,933473892937211103989964414984),(767,1148550411231420561),(768,1139514613868953628),(769,633898146196763212205050273912),(773,279807395833728110513388732462),(776,13429734148748914294828),(777,13429788191944442740780),(782,15302574166),(787,1139535514053419196),(788,1135039063399170220),(792,13208377720715449131055),(798,1071983719068778662),(799,1000352269977598010409148071965),(800,13503584176538181550126),(811,1080995317645164718),(812,1144046262788145326),(813,1144045712428351662),(815,1035947775090065607),(817,23690420328),(819,1017916332270862483),(824,12102009949646054014984),(826,9335137992517187002513),(827,138552827387990),(828,572019281996030039),(829,77380144857964065217847501),(855,1144052860663316666),(863,1080949680596918300),(896,1751936540138848260),(897,628928552723305164119141040136),(898,89168609670513698986409990),(899,1787965337157812228),(900,77077544414117043620905126),(901,1751958533056086060),(902,1823994134176776196),(903,1842008532686258180),(904,99516138307731),(905,188574767759422),(906,6715326495144419672197),(907,3547445),(908,1080963974248079414),(909,3318029),(911,3318031),(912,3350799),(913,3481873),(914,3547409),(915,9334836215053907296401),(916,3252501),(917,1585336894333083677),(918,500916249433740747871160036878566971506754),(921,3449113),(923,3514649),(924,3547417),(925,3318043),(926,3350811),(928,3416349),(930,3514653),(931,3547421),(932,3468280650071825137689),(933,3547423),(935,3252517),(938,3252519),(940,3350823),(941,1769972931565568044),(942,128452426897000134244352014),(943,1783483730447679532),(944,14352044320389790793794),(945,1819512527466643500),(946,4685909879623765975069),(947,14499618272979467206722),(948,307041169708493860410606764060),(949,14942340130748496445506),(951,32038895664264827462058000),(953,9445881516150522241214),(954,11252991316006586122306),(956,3416373),(957,3449141),(959,1031427681043259565),(960,846764701547470995),(961,231451358846998),(964,3547447),(965,67102393472023290447011975),(966,702630269400129597),(967,14093884491595690663998),(973,3547457),(974,3252549),(976,3006815),(977,3318085),(978,3318087),(982,3023177),(983,3481929),(984,3514697),(986,3318109),(987,3318111),(988,14610298737421724516418),(989,1400689310483095607),(990,125358687854678),(991,92368775725188),(992,1026900988382969977),(993,864771401797632064),(994,227055460081686),(995,12101573075742046683204),(997,1035933475532513344),(1001,2515281262251981717995589676318748),(1002,1134987379439861884),(1004,2555846082063747991168796903096350),(1006,56825896815999337094086801),(1007,1143994578694602878),(1008,1080944183911415920),(1013,3514721),(1014,963850593599782998),(1016,3416421),(1017,3383655),(1018,3449191),(1019,3481959),(1023,277331515939669825596911108140),(1025,4169428084752600719382),(1027,8195039304452594787686918367092765),(1028,46525129951315658936051423037645537286),(1029,1035908187637710950),(1035,3481969),(1036,6752301057431852613767),(1039,9408884439714182652111),(1041,3449209),(1042,4464580496829645774873),(1046,810728206269186100),(1047,125354795540508),(1049,3416445),(1050,557135889458790364289495687303),(1052,14130714927699797540944),(1053,7268863929193220677766),(1055,197370860912734),(1060,7464558159129905195981896342634576),(1061,631416523351564853400065794198),(1066,968382234062151812),(1067,119860593524856),(1072,7121262936861622845492),(1079,968389378672681031),(1084,548888),(1085,9408979020803646677149),(1091,32040297616812779986280454),(1097,1720444884026662999),(1102,9445818456959444689056),(1103,824242854582845560),(1106,153933305790469),(1108,571992890830938134),(1113,1585335794821365789),(1118,111225344855152482161532945),(1121,15237582624166152822871),(1123,1012731970867714610003559235590),(1124,8449424029661579591814),(1129,193520556802065),(1130,1616862092798517342),(1131,9335137992517186986129),(1132,999917328870719511),(1133,1031430430090764457),(1134,1396163717603188767),(1135,38387859393784905019613209),(1136,13577880060690827116624),(1137,131957302001805),(1138,16845930644),(1139,4685909891719199383574),(1140,4685909891719199383577),(1141,1148557009375207613),(1142,138554573168781),(1143,62870599741582824055120008),(1144,487322567291523635773375323645597236953154),(1149,238048428613654),(1155,9335133494965008072892),(1163,210560637919254),(1169,139650057355385),(1175,140204713058533),(1176,125354929758238),(1179,68009752068149049088393352),(1181,9335137974920840208529),(1182,9335065917328211648672),(1187,140204713017569),(1188,623994626029937016361509421204),(1194,7121127828872801714200),(1200,140754603188397),(1201,62871780468320326447669384),(1202,9445872513900076630220),(1203,76471679389624492671361171),(1204,9408969986663605567636),(1205,1148550411634647175),(1206,99516809379987),(1207,2271773491464582780496249394085892),(1208,8560329705973257527431),(1209,100617461989529),(1210,1148518522240204950),(1211,9408852901870192296095),(1212,1144014922813980820),(1214,80273342496888),(1216,9335183037310157815977),(1217,1148557008569901247),(1218,1044961022799651021),(1223,1044961019779252357),(1228,9298023808193461977243),(1231,9335083949869669654692),(1236,1396149973036703791),(1238,500914421643819640010504582637496452988972),(1239,3800421121490753363990),(1243,869294245563146388),(1244,59847953106111429574983815),(1249,9408843898519966613556),(1250,1148550411634647238),(1252,9445881522748464226476),(1254,140200551833772),(1256,14610298723676822274079),(1263,1441187618913443871),(1264,188023401332823),(1265,139105000063037),(1266,2892057),(1267,104465887043734),(1268,981900731069595794),(1269,1720444883153903647),(1270,824258248953725061),(1271,3468379737509561810952),(1272,108313439240333),(1273,12618009843414641926169),(1274,3383639),(1275,3383607),(1276,2287643984011888607240),(1277,154485544902678),(1278,279253415144636436),(1279,1071984270166614182),(1280,1261055728110739476),(1281,1720444884228038718),(1282,1139528365549494324),(1283,65892360838755939798630540),(1284,122113314206249757130022941),(1285,3468379729265103708185),(1286,77380661434357069687218333),(1287,980554901272097694702830632989),(1288,140754603188460),(1289,3383679),(1290,1441221704109490207),(1291,3568500366793346693032449944603238202729480198),(1292,69824827285535),(1293,8744567407048492089396),(1294,106115691282591),(1295,140204712665276),(1296,725145517147291678),(1297,140202430685341),(1298,53171412006152339592386521244270780445),(1299,1139543212379906212),(1300,1148548761762881695),(1301,1477237858623922246),(1302,122113314206249757130063927),(1303,140204712665269),(1304,8264708866751091703860),(1305,4259615213975922570278424086425014244458504238),(1306,100617461989524),(1307,3137889),(1308,4685981958111478136912),(1309,13209345994635333984324),(1310,226505905651792),(1311,176478126587984),(1312,1157494381789249600),(1313,3800484194429417340950),(1314,1148518521434792086),(1315,1148518522240098454),(1316,3579091736498750930966),(1317,1000293939306801620495058313269),(1318,227055460081734),(1319,436900847076171846),(1320,66528037576798),(1321,2892097),(1322,29319919473864323361112112),(1323,436896997979709462),(1324,572010484359217183),(1325,9445881522748665946305),(1326,1477237858758156356),(1327,1720444882952658999),(1328,4685968442362645954608),(1329,140204712927420),(1330,1400655222267109407),(1331,1148557009375502524),(1332,106115355779241),(1333,1139537711398584407),(1334,631425893817929943637071995028),(1335,911200342696349283335164002352),(1336,7121289985950399856799),(1337,77380661434330680401559725),(1338,13208364209916567019527),(1339,84122639728692),(1340,1153060609002873020),(1341,571992890495336486),(1342,69521425950599287017750662),(1343,2150098845719631841347876782391300),(1344,1144040757646008425),(1345,262470492037476332793191841836),(1346,1148550412171165868),(1347,968374537145360519),(1348,12617949331),(1349,9445818439365111021737),(1350,1153060609606557877),(1351,9445881489758954447001),(1352,1035926878462746676),(1353,855784545856987271),(1354,1035911485299957784),(1355,104465886789779),(1356,1153060609606459549),(1357,1153060605445677230),(1358,103366375415956),(1359,105015844151461),(1360,126457864577158),(1361,12986944727638283509791),(1362,34156213156237182209867824),(1363,567521729950777396),(1364,77380587593330981445533873),(1365,855784546259771542),(1366,77077876509567861988524222),(1367,1441187619047645213),(1368,227059285286982),(1369,544992733879042096),(1370,6678405983749633261592),(1371,1139532766213980314),(1372,14905446628856040898589),(1373,4685981958109330391088),(1374,2576128492272046993798201755557932),(1375,436900846740570134),(1376,1148557008100139191),(1377,12101532542244747419653),(1378,572010484829126678),(1379,9445872482559699689625),(1380,103366241173657),(1381,1396185707835744294),(1382,33615797797734080989287648863071428972138501357612),(1383,4549872033103966266778950729452905511210565698),(1384,571992890830938150),(1385,345764107516461582118808967110381446242440),(1386,5152286701149998147341654684778638),(1387,1017933926738911410),(1388,2271904730338006202848682145497134),(1389,7464498730753579028238997021065296),(1390,80273342496893),(1391,572019281996005463),(1392,1441221704109391903),(1393,3449161),(1394,1477288986652958799),(1395,3837359667078345834504),(1396,1153061709319880926),(1397,1747451636101980164),(1398,572008833883758630),(1399,5829855722268025618455),(1400,226506979418206),(1401,1148557009173881015),(1402,139100905971886),(1403,544992731194376212),(1404,8560081976655388745861),(1405,9224371956382669463709),(1406,9335097462319832735908),(1407,139100905914525),(1408,194072325898302),(1409,572010484359241759),(1410,13208440776058102145111),(1411,9371810781190369230996),(1412,1126024165750956215),(1413,1017933926738911415),(1414,569517103203430547493825347719),(1415,3514711),(1416,2810167),(1417,1441214007528095761),(1418,9297875169613139968124),(1419,549710363957796166458557046929),(1420,194068164886588),(1421,3579091739246523301948),(1422,193521630584924),(1423,9445818464106941382829),(1424,140204578291884),(1425,1153027619291390109),(1426,153941761531912),(1427,77077212197062438848536726),(1428,153941761531924),(1429,1148524020133961863),(1430,103366375415972),(1431,1040433780048076967),(1432,6936818032816711508108),(1433,3837359667078345818120),(1434,131952670416977),(1435,1148542163887808659),(1436,12101573076292473503812),(1437,1720444884026400827),(1438,103915996954781),(1439,34156213174255431157792848),(1440,34156139369260889183625233),(1441,7895967656007152246870),(1442,99517749108884),(1443,31435023104297871358459912),(1444,1144046262788087982),(1445,180871340654600),(1446,1860056469454905382),(1447,6936696433977102311557),(1448,4169256928720676110353),(1449,92368640614409),(1450,154487894016080),(1451,3579082725447514095624),(1452,9335097462319832473764),(1453,819741999438700567),(1455,463918594066161684),(1456,1044961022799282285),(1457,2398355985746165399560),(1458,2398346971949840908308),(1459,2398355979149095649300),(1460,11437274089914821238809),(1461,626469297182805269617078141080),(1463,5192923314230155959457504298238102),(1465,1044961022799282309),(1466,9408965508355497320607),(1467,62870636653085369849487502),(1468,3837283093786361249800),(1469,1261037034399776787),(1470,72845455256526777146785932),(1471,67102504256071074493677710),(1472,1144031964371361887),(1473,137454121574547),(1474,100615985537171),(1475,4169432573504190054417),(1477,4169401060404111065105),(1479,62870046267194771252543621),(1480,594278926303732231058777817224),(1482,8080520668986331078804),(1484,11806425149670295044113),(1485,1441220604597764125),(1487,314467903028214760684908609544),(1488,1040457421158686884),(1489,1153060604975915181),(1490,12101573076290661130248),(1491,62870636662092569238446216),(1492,1720444884228038750),(1493,13208413748962578186278),(1494,1144019871287582878),(1495,1044962122512515238),(1496,963857191877664901),(1497,6936754982421794029713),(1498,2576128491667288936085707345477676),(1499,968374535333118072),(1500,869298644079460476),(1502,1026924081684324520),(1504,314470321470415540720478142508),(1505,1153060609002537133),(1508,7748727289405614060789395989651518),(1510,66528037576796),(1511,38387564200843729392771080),(1512,1153060605781254292),(1513,14093884489946221633567),(1514,4464580488032411901977),(1516,9445872482560169468049),(1517,17614238568165740544017971682778382365),(1519,1148524020133937318),(1520,76470978332270053733671060),(1522,1044962122310688903),(1525,8560320698771720708229),(1526,124807187701924),(1527,12101573076290526912520),(1528,124806717800596),(1529,1067447680156934276),(1530,1085494519158849702),(1531,13208364209916567281702),(1532,549700692145356836058130727057),(1534,9298023808193663434908),(1536,131403921899695),(1537,9445881522745175892149),(1538,100617462079638),(1541,8191178623676855869590),(1543,7464553207366021465375787568341009),(1544,8855301943827497287845),(1545,1148550411634352305),(1546,9445746381770133438623),(1547,139101174472878),(1549,8781668101464324505702),(1550,14942159953224739758086),(1552,869295344537821334),(1553,38387453493357689371549721),(1554,9445881516150320775340),(1556,9445818439364506919072),(1557,1130533264211607716),(1559,9445881516150320627871),(1563,138553766936697),(1564,16913301625),(1566,15302295673),(1567,1026919679208005684),(1568,9408979020803848183967),(1569,139104999022653),(1573,7047444454062500708488),(1574,103366241173637),(1575,12101573076292473487368),(1577,1153061709319749822),(1578,9445872501801958678696),(1579,14647012062339038109700),(1580,1720444883154198590),(1581,123314603042287727034376258),(1582,139104060145843),(1583,1585320401323122719),(1584,9408654724793481027741),(1585,1139531116677685405),(1587,7932901679850289528979),(1588,968373436358566035),(1589,572010485298987070),(1590,1396149973036507155),(1591,869295345343127702),(1592,968380035039117471),(1593,968380035039142047),(1594,7932969245937045520414),(1595,108313439338637),(1596,9335137996365679403184),(1597,9408843898520101027960),(1598,1153060604975890604),(1599,1148557007630377119),(1600,725166955476254736),(1603,14093884489946423025695),(1604,1031424932129874068),(1605,1004420928095117432),(1607,13208440776058035019846),(1609,62870636594536924620849285),(1611,1148550411634647206),(1612,13577871053491706593360),(1613,6383334645262242160775),(1614,1585329197751697485),(1617,1396149973036556313),(1618,154489907298366),(1619,15975303740284385574934),(1620,572023680109625406),(1621,8412661156899544367261),(1622,968361341193584760),(1623,210015244132399),(1624,1720444882952527919),(1625,1261126106317266952),(1626,9408979020803646857375),(1627,1148557009375576286),(1628,115464222261413094382616623),(1629,1139542110049312935),(1630,9408924967160811806901),(1631,9298127387684947132540),(1632,1396146124343336982),(1633,59243416400319521383055493),(1635,13209454081026391023695),(1636,869298644079050780),(1637,1139516820879220884),(1639,1396149423549374502),(1640,77380661380308928101482672),(1642,1139516820879220900),(1643,168797668150216573936684183442075429158916),(1644,1144046262788145329),(1645,140754468438195),(1646,9445872479811256221844),(1652,544992731194359816),(1653,14430011540),(1654,14094897809208430542927),(1655,1441221708136063035),(1656,19949194611138482535448580),(1657,108312969494662),(1658,1441220604597854239),(1659,12101532540045589946385),(1662,14429618245),(1663,9297974246605583335548),(1664,3088713),(1666,118210654806173),(1667,7932955736241568268447),(1668,8191322758106854899847),(1669,1720444883154100286),(1670,1396146123605008409),(1672,138000857333908),(1673,72845418376549429549342860),(1674,8892371093253319286929),(1675,140204713058492),(1676,277332120402588641210264829996),(1677,8892375605650314944687),(1678,1148557009375109293),(1680,9445602263833748308143),(1681,3837359668177857445896),(1682,238048629997628),(1683,122060220711062),(1684,1589888870592487432),(1685,64983600163954495997550600),(1687,2398355985746165415956),(1688,1589840494832894014),(1689,1139540459775164573),(1690,227053312335894),(1691,1148550411030372524),(1692,3837283092686849622024),(1693,8781690634858913194150),(1695,62870046294216368882516103),(1697,119860592836685),(1699,125908712800453),(1700,1261055726500126740),(1701,1153061706366836926),(1702,1026940575633997972),(1703,15053034108739421585474),(1704,1153060609002578094),(1705,1477288986652753928),(1706,140754468380829),(1707,80273342496821),(1709,122408425186410819356295234),(1710,119688342092277903713206338),(1711,4685936917165254303791),(1712,1080987069898653895),(1714,999917328870326343),(1715,999917328869679127),(1716,3579091732646768836616),(1717,869294244891959444),(1719,292768064666525718),(1720,109413554888838),(1721,1860056469454905366),(1722,4685864843627626627097),(1723,77380661420845722727334094),(1724,77380661434356521609445582),(1725,7564011834922329342097),(1726,1153061709319905485),(1727,72845455265533977341075596),(1728,9445872508949119623325),(1729,99517749117085),(1730,53198639737299335484866695),(1731,7895918079571503816727),(1732,12987985065750416711748),(1733,153933305790471),(1735,1396151622303997977),(1736,130307430326404),(1738,1396172513696210991),(1739,421967749342159459622661945971799740268548),(1742,9445872482559699771552),(1743,7674638256168252850309),(1744,1441187618913361937),(1745,1585320400517718047),(1747,3468379728164115685401),(1748,981886983952621719),(1750,207264452165724),(1751,15235317908),(1752,193520556818449),(1754,945896811412502722554310017087),(1756,9408979015306290380975),(1757,15302197369),(1758,16912810105),(1759,9335065917328211574932),(1760,1376381),(1761,1139548160853377249),(1762,116011228913830),(1763,100617462005910),(1764,188031454339142),(1765,1153060609606951141),(1766,26296424220610443178385433),(1767,31435871731111196889497625),(1769,108207716049339255087751238),(1770,436900847076171798),(1771,125356540370998),(1772,57430433512784046031290513),(1773,227056064118871),(1774,111225344855152483302383633),(1775,4169428084752130498582),(1776,196820165517391),(1777,34156213156237184021954608),(1778,126455112474729),(1779,1585329197751574557),(1780,1139548160047677613),(1782,8892375604550803300525),(1783,131952670613609),(1784,16980025501),(1785,1585320400987488287),(1786,1085497268072390820),(1787,5903665252851260727429),(1791,38387195238940657437827097),(1792,1540287703718486038),(1793,140204712665245),(1794,13577600837514064396392),(1795,9408924968812025217169),(1796,9445881505702342967468),(1797,1720444884026351671),(1798,7121303500597303713887),(1799,4503234732205480656826965045690510),(1800,38387564200843728251985937),(1801,227054990180374),(1806,1035925232349929606),(1807,3837386685927330594824),(1808,1035927981732978822),(1809,1540278906014588953),(1810,9408924972660920205478),(1811,1477295583722520584),(1812,1126026915805282482),(1813,2150175605558518084890695901233196),(1814,887312492832915590),(1815,1261037034668236822),(1817,945862036767875206),(1818,1396185707835744278),(1819,1441187618577842207),(1820,11806479219254303899693),(1821,38386973864500974041096214),(1823,463918594536169494),(1826,77380661294707545067479190),(1827,76167972019532010070442038),(1828,108209708009455643145977862),(1829,1040457421293019305),(1830,13577312605488242237457),(1831,25233924209),(1832,1135039063399170237),(1833,2695489),(1834,131956831363177),(1835,623966514704295407736429379608),(1836,391851652166107156),(1837,15680241429891399680048),(1838,1720444884026400823),(1839,1540278906014343187),(1840,10201342039),(1841,4685968444013859700798),(1842,1031427680908943508),(1843,9445881521099398504670),(1844,38386973864503722820165663),(1845,1396163717401862169),(1846,1860034479021023257),(1847,1153060608667033757),(1848,1153060609606557853),(1851,9445881514501254660255),(1852,391848905736118303),(1854,1540287703248216083),(1855,1855536378965319711),(1856,262473513872351464558487134212),(1857,72845344589573134576918664),(1858,1396185707164459033),(1859,1080994217999245484),(1860,8523395679382683246727),(1861,9335137996365948010660),(1862,153933305790481),(1863,193520556818509),(1864,1153060609606541486),(1865,792726454291046533),(1867,8560068465856640852101),(1868,8191075032088661450767),(1869,131957436235919),(1870,1860034479222349855),(1871,8191322758109539254407),(1872,1540300898059345942),(1873,5866753748655930482824),(1875,13208337187765825708079),(1876,1860056470931382303),(1877,79172890468361),(1878,4169432588352093732872),(1879,869298644213735593),(1880,1612349146718330967),(1882,572004985794191385),(1883,126459139006569),(1886,139653278580857),(1887,4058752127205888016406),(1888,116010624778388),(1889,326710787595978910934708934924408722735250),(1890,906265805156997957200971833399),(1891,9335097462319832539309),(1892,8053768216),(1895,13577312605488242360365),(1896,572010483352567839),(1897,1085469776657350801),(1898,30830043577577798159613956),(1901,15301845112),(1902,16913301624),(1903,1747451633954234372),(1904,131956697145449),(1905,9445872508951535927465),(1906,9408965504507206557855),(1907,8781695141205171814550),(1909,16912416821),(1910,15301804085),(1912,13577312605488242499632),(1913,1008926177124515936),(1914,38386604753960420403027993),(1915,12101532540046865457220),(1916,125354527105048),(1917,122113314269304002955452476),(1918,1067448230181314708),(1920,77380661420846272550281435),(1921,864795044384989340),(1922,8560329705974398263431),(1923,119687567288493311217205314),(1924,13503521126143398363185),(1926,9408965508355497320620),(1927,292766964819157014),(1928,115461875736709),(1929,14905541226988472623148),(1930,1441221704109490231),(1931,1085497268072390852),(1932,1396163717401862163),(1934,11806335077677747380245),(1935,1071984270166999175),(1936,76471790025011701868167220),(1937,981897982156111924),(1940,9408979013654069641373),(1944,1071984270166999111),(1945,1540282755446136851),(1947,11807060187454525374495),(1948,14905446628856175190060),(1949,1139537712270786680),(1950,572008834085142576),(1952,4685981958111478022175),(1953,238048428613670),(1955,1860056472676524126),(1956,4169256927621164466193),(1957,126457663250575),(1962,1585335794821480477),(1963,15089914069593136472110),(1964,20771337592410081520240230993746149422),(1965,2535563670948496279326200072478766),(1968,111225344864159682288812109),(1969,62870046285209169761992837),(1970,100616454529047),(1971,20856405592772658119983110),(1972,14647012062339038109705),(1973,1720444883556900943),(1974,20856405592772658254225414),(1975,12987985065750416695304),(1976,2271793298505211346584496205070345),(1977,15089828501747556081668),(1978,7268863929742976516229),(1980,77078356079854138502127764),(1982,1135026966690889852),(1983,1035947774888738918),(1986,8892375604550803234985),(1987,1085493419445690537),(1988,9445881505702342811801),(1990,119860593524904),(1991,6641530511650326749316),(1993,77076548078255234622922872),(1994,140200551743647),(1995,14905446628856040955950),(1996,756690507694350397),(1998,188022327271431),(1999,59848285192545700758487175),(2001,4612231011161266962491),(2004,626448742861052900785783971973),(2005,53199193144132843315757192),(2006,3210026233039891406868),(2007,9445881522749269598391),(2009,783720903834050715),(2013,1031427681043259561),(2014,105015642783903),(2015,76473782246383603732947092),(2016,1139543209829441713),(2019,6641535013599545688116),(2021,1040432130579153043),(2022,1044962122512277637),(2023,106115691372716),(2026,1324114369768120326),(2027,6494042136800291659911),(2028,596741507091464576815783280772),(2029,5192923328738667769889108981350545),(2030,1842028325774876678),(2035,8523427179288220205191),(2037,9445881516149313994911),(2039,13577348635934931648592),(2040,9445818456959444705440),(2044,125356406153268),(2046,5903647236803349586055),(2047,824246153117728888),(2048,76775645027646455489609894),(2049,34156213156237184156172336),(2050,1927610467087081566),(2051,1261021641035644935),(2053,716156463525953656),(2054,8892375605650314879142),(2055,1013429776952729720),(2056,1013432525396369528),(2057,633898146676441614016524451974),(2058,9335137992516180377759),(2059,77078356133923176915927199),(2060,1148540514217484408),(2061,752181411314696312),(2063,193520556679197),(2064,1153060608197116061),(2065,7121298999746992775313),(2067,9297920205609078169724),(2068,815247201072816281),(2072,815247201408360596),(2074,13614206090334710210577),(2076,1080956277666619486),(2079,1148555357825917087),(2081,626473226597592412882832957588),(2083,1148541615004549240),(2086,1157564203730337856),(2087,9408915964910768808070),(2088,5172633491494854327299237135769750),(2089,170435509936150),(2090,1585329197751697425),(2092,2150098845719631791801134055735300),(2094,9445602257236141539471),(2095,8855486619450369974439),(2096,1441214007528112145),(2098,102266461036689),(2099,4169401061503622692881),(2101,1441214007528095789),(2104,720662261975318589),(2106,596757225156310956348273844374),(2107,11363464594521126412293),(2109,12101532540045724098568),(2112,117661570228367),(2113,77380661434362019100475585),(2114,1153061709319626942),(2115,77378373745322217581052063),(2116,824256599484965011),(2117,837764099362381959),(2118,131956697137257),(2120,77077581330138582339649705),(2122,1080995317645164721),(2123,8264713368152836989015),(2124,8560329707621518287023),(2125,869295345343234214),(2130,140754468757692),(2131,1153060609002422429),(2134,72845455265533977341075592),(2138,9408979020801432281245),(2139,1860056471401144375),(2140,76473819441645366543835308),(2141,67102135271650004401569934),(2143,433311053604868139712348897324),(2146,9445872513900076630225),(2149,911162256478245234053829091376),(2150,122113314206249757130080309),(2152,9408884439714383716527),(2153,3579091732649453518896),(2155,100617462030469),(2156,9408979020803177095327),(2157,1612349146651205719),(2159,9335137994716478873769),(2160,153933305774097),(2161,9408915957763271942264),(2162,1130507972356915350),(2164,154485075001366),(2165,1860113097994985494),(2166,67103463518288104782012566),(2167,9445746397715132317841),(2168,194065480204308),(2169,77379554427030319830114424),(2170,11843201538727361036295),(2171,15089945617330784911409),(2175,125355600846953),(2176,124807321936022),(2178,9224371956382669693087),(2182,33551454927356013437829124),(2184,140204712976577),(2186,77380587377136758519234705),(2189,77380587593311190034677917),(2193,846764701413154949),(2194,67103020796430335752716433),(2196,512564606734553706001419346056),(2197,1139536614974398628),(2199,15033630807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2717196 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49c5aec4810c7d 0x1304296858496db 0x1046219841096e3 0x12a606884a9018d) (w 0x185c2d14b8983fe 0x14fc25d8a48971b 0x8ec87481689727 0x54c3ef4b9780c2)) (q (w 0xd4c1a04b9d829a 0xc445c1824b0506 0x248a5ddc14f1a36 0x248e4ed890f0452) (w 0x18403380d30e0d 0x3ae34580ea977f 0x2f16030804502d1 0x248e4ed89231d79))) (q (q (w 0xdce1b9860f0d6d 0x105a080c1e90201 0x159c6a3447788ee 0x2f2e20e8cc2978f) (w 0x37e01a80df0811 0x16aa5ebc6eb19a1 0x2f7604d8c77091a 0x196a5f1ce6d1cfd)) (q (w 0x2d548704be79a26 0x3b546674b558996 0x2fee003812097d3 0x38425ffc81b1931) (w 0x133469c4c0785be 0x2be617e8af89813 0x303636e909507ed 0x3c8a48bc9170d9d)))) (q (q (q (w 0x1a544944c1982fa 0x2aa2613ca05183f 0x6ba176c2ed182e 0x185c78b41af82f6) (w 0x11347314aa99a8e 0x18ac2a483b50e06 0x22dc48882371256 0x53c5fa89c50b8e)) (q (w 0x16542e8850b029a 0x5a2381c5e5124a 0x27161da812d194a 0x27164e28fcb1221) (w 0x159c0c280eb0a49 0x3ae27384f51a8e 0x3ac5facf21183d 0x20b420889c5116e))) (q (q (w 0x16544928f051f9a 0x244a4e2c51310e6 0x297c4c086bd0de6 0x284c34a89291436) (w 0x271422685830fc6 0x244438185dd0bc6 0x3f344168f851776 0x249447985d11e0a)) (q (w 0x30fc54885950bca 0x3ac45b85490a26 0x10442ee85e317ea 0x3c147e6882d0e06) (w 0x179449288f30ba2 0x144c61f8a910b2a 0x1c0e59b90908bc7 0x3e1438185e31255))))) (q (q (q (q (w 0x24947828fcd105a 0x30fc2f2859511e6 0x178e2e884e71522 0x178e2f185111235) (w 0x14924e2c5df1249 0x1aa43498b8306aa 0x1c0c11285a71a8e 0x294250dc5eb0b2a)) (q (w 0x24944958b378a92 0x139c40f8a1a985b 0x3c8a50dc5eb0b2a 0x74189847515ae) (w 0x1c042e4879f165e 0x3fbc03380610c56 0x209c3d8881708aa 0x16642f189151052))) (q (q (w 0x108406989250992 0x168c3028ba1044a 0x139c287843301d6 0x286c61688b7029a) (w 0x21cc288891b138a 0x3c147e6882d0a26 0x1a8447985eb0b2a 0x53407547018bc6)) (q (w 0x3ac4f588b681d7 0x1664288891b17ea 0x24ac208865d0b5a 0x208450984e70e06) (w 0x20b45dd89110d42 0x17a47c28f051f9a 0x3ae2f185950e02 0x23ca380ccb11505)))) (q (q (q (w 0x55428740eb81d6 0x271603087068e07 0x286e2fe89eb80ce 0x5aa597c6630b09) (w 0x7e03180c1003e 0x137a060c695124d 0x1974288846508d6 0x3044948927140a)) (q (w 0x28160758ff88183 0x2eee361866f0d81 0x2fd62a483ad0da1 0x30b62b3856d1e45) (w 0xbb2618c14d1059 0x260c84242ed8de6 0x30d637490829867 0x160a61dc6e91865))) (q (q (w 0x1bcc6a84c458a92 0x19242b58cb6988f 0x10462f484109893 0x34fa628cdb50d9d) (w 0xe941404c6580d6 0x115c02084309907 0x7ac58b4c85889e 0x151425d857e962f)) (q (w 0x32360398c928aff 0x32462ca85eb1e09 0x309a649cc27124d 0xed44884c9589f2) (w 0x1ec42378cf69933 0x1a401d89150e6e 0x30fc64888f2993f 0x31643804a919522)))))) (q (q (q (q (q (w 0x20841448a130762 0xeb479e86a10502 0x1a543e947018a92 0x5a406a870f01ea) (w 0x3f6261fc45f02d6 0x30fc02e88f30492 0xed45418911050a 0x248448a8ca9076e)) (q (w 0x1ce401d8007124a 0x208450983b11056 0x1bcc88d43b78d42 0x225c494839b03fe) (w 0xedc294852718b2 0x152435088211426 0x12ec38089130606 0x132449289151242))) (q (q (w 0x213c74785811522 0xede62285491b62 0x2a46188814f0679 0x3a4c1338cf319d5) (w 0x30fe548882d00e6 0x32462988c471251 0x249a650c11b1f8d 0x54c6184cc5940a)) (q (w 0x33360c18c669863 0x1602668c30111e5 0x106461e4cd38a92 0x2fee0068bfa99bf) (w 0x77a670cc570f71 0x29464d8f9f1f66 0x79264dc1eb02a6 0x244c1c480ab078e)))) (q (q (q (w 0x33ac41d835b0696 0x1c0c48889270bc6 0x338e65081eb09ce 0x1ce428988731652) (w 0x249c2f186a11056 0x311445b8b299936 0x17467b884f0fd6 0x23cc227842108ae)) (q (w 0x246c35088290f62 0x21cc49385e30a22 0x36246704c9b8a26 0x225c3958af7203e) (w 0x108438189111936 0x245422b844f00ce 0x22dc3d884e71242 0x1a8441487eb188a))) (q (q (w 0x249c28988730bc6 0x417a64dc5111236 0x7d46108af91276 0x3441ad8a9a95f3) (w 0x1bf46b08efb11de 0x244c3638921124a 0x17b4125826a91df 0xc040688aa119c3)) (q (w 0x33846b048ef91de 0x61c0e590650196 0x247c2198f23156e 0xd457c88ef1c92) (w 0x33ac5fd8121005e 0x34c48885990e06 0x213c62b8929082e 0x14c43aa879d0e0e))))) (q (q (q (q (w 0x17403480670886 0x48c01e8d5d1ab6 0x5ac597858311e6 0x24540c88af7203e) (w 0x1ce43cd84e71242 0x22dc41087f31056 0x1a8441487eb188a 0x249c28988730bc6)) (q (w 0x326c20785111236 0x23be67e8c9a8887 0x29421a8c1903bd 0x23bc6508b2902a6) (w 0x174034884f03d6 0x20a43f58c45116e 0x144c43985e30d42 0x225c288891b124e))) (q (q (w 0x17540b344438886 0x20ac39c84e70886 0x178c35088290f62 0x23cc493851310e6) (w 0x21402e80c88887 0x7ac0918c3102ce 0xf4e6bf83d28bab 0x10d441680851b3e)) (q (w 0x77c287817902f6 0x21cc27380ad0baa 0x1a8441587390a26 0x23be0f589270bc6) (w 0x17560f585d503bd 0x3284141808b0361 0x1ab42ea80a50156 0x23bc791817d15f6)))) (q (q (q (w 0x144c43984e703d6 0x178c350882b0e72 0x132449284b9124e 0x246c22184cb109e) (w 0xc467045d58a22 0x294056882d087e 0x23be18080d1019e 0x92c2f68e9720e9)) (q (w 0x2b4416843f15f3 0x3c4c65c4afb814a 0x66c2be836b1572 0x2bec0658081033a) (w 0x1c0c47781f51226 0x315c06980d91222 0x17403383010e0e 0x1dac4798123007a))) (q (q (w 0x1cac57b816b0f72 0x248448a85d5112e 0x1e6c289887309ce 0x284c41587470e72) (w 0x1a8441487eb1042 0x130425c89270bc6 0x213c26489250976 0x144448d84430996)) (q (w 0x9ec0ff89628bab 0x143c61f88970496 0xbf44888707141e 0xf4092805d00ce) (w 0x244c4798123025a 0xedc3808af702d6 0x213c2ea88b70a92 0x12e426084cb0976))))))) (q (q (q (q (q (q (w 0x20a439c87eb0886 0x248448a86a11056 0x178c289887309ce 0x110e49385111236) (w 0x10fc23584af1c1d 0x31bc125830f0622 0x87e61083c3043e 0x324444b81ff1919)) (q (w 0x53c61f882d0486 0xed419745d58602 0x23cc48985d51222 0x12ec4928701109e) (w 0x29447478db10972 0x15241db8c4519a6 0x20ac3c48921122a 0x48c35088290fd6))) (q (q (w 0x5a44e287b88bab 0x323444b80ef0e56 0x245425c84c10976 0x3572477c0151242) (w 0x3bc80f85831436 0x3c8a4b1c8290fd6 0x225c04281b11712 0xbf40fa88ef12c6)) (q (w 0x3b42738921122a 0x20a43f5882b0e72 0x30c403981230d42 0x178c22185d5116e) (w 0x21cc49385111236 0xa241f548ef8a26 0x27163c48e3492c7 0x23ca11ac2350d41)))) (q (q (q (w 0x244c746884f11de 0x22dc3818911046a 0x139c091850b0baa 0x20ac39c851310e6) (w 0x178c288891b0d42 0x2b460c48ef924e 0xa0257dc1e503c2 0x2c5c489808b20e2)) (q (w 0xe6c63689110786 0x1444b878915f6 0x22940b48061122a 0x3b44778e8d109e) (w 0x178c350882b0e72 0x110c2898873124e 0x12e404e8f629713 0xedc62281c1105a))) (q (q (w 0x1d2c5c488b70a92 0x225c02e88290fd6 0x245400280d701a6 0x213c452816900c2) (w 0x1a8441587391d1a 0x249c2f185111236 0x2e26221851310e6 0x244c2a483ad0385)) (q (w 0x2e240f581ff116e 0x1d2c48a8897000a 0x213c0b48061114a 0x1a8441587391d1a) (w 0x178c288891b0886 0x70e2898873124e 0x1c1c5c4cd5d141d 0x1840e180ef203e))))) (q (q (q (q (w 0x248448a88a502d2 0x20ac39c851310e6 0x110c35088290fd6 0x249c2f185111236) (w 0xc440c28c668387 0x20b457c88f29833 0x247c2198f231832 0x132423b89251756)) (q (w 0x244422a84530e06 0x315c01d8bc5008e 0x357445b879d0e0e 0x139c49089150a92) (w 0x1fcc415873901da 0x3dbc06a88ef1042 0x144c43981c302c2 0x1a8441487b10fd6))) (q (q (w 0x178c288891b0886 0x354c6754c19924e 0x24545078707008e 0x144448d85e31242) (w 0x11c83d4c21924e 0x357460c8707109e 0x248448a80f51842 0x5847b780d501da)) (q (w 0x1fac28988730386 0x110c35088290f62 0x249c2f185111236 0x1154023846e9833) (w 0x1ee2610c4cb19ee 0x2bec25d839b18b2 0x22dc22a872903d6 0x4095804701fe)))) (q (q (q (w 0x3540b08921122a 0x359422940d5912e 0x308442780d508de 0x70c0b08f6f1832) (w 0x284c3d887eb11de 0x20ac41088290e72 0x139c48a84430d42 0x246c2f1851310e6)) (q (w 0x33aa06ac9270a22 0x35449380ed19be 0x20ac39c81688387 0x33a443944438d42) (w 0x11be49385e30a26 0x248448a8d5d13d6 0x144448d851310e6 0x198a477c0d508ea))) (q (q (w 0x2e2257dc9270bc6 0x20a409287eb13d6 0x245445b86a115ee 0x11d449385e31242) (w 0x144448d846f01aa 0x30660e1851310e6 0x23bc4f58afb141d 0x246c2378921122a)) (q (w 0x70c28988730a22 0x245457d8b8891df 0x246c06a84751242 0x392448f4c218a22) (w 0x30c621089270bc6 0x2ae41cd809f0579 0x1d9c77d8b6f0e3a 0x294449485451ab6)))))) (q (q (q (q (q (w 0x2be449286fd0d2a 0x10e41258241105a 0x87c4898c310b5a 0x1fac488872b0e06) (w 0x48c093879b0fe6 0x20ac41088291046 0x30843aa86a115ee 0x30640dd88ef01a6)) (q (w 0x644479846f00c2 0x21cc2738921122a 0x246c2f186c70a26 0x35423a89270a22) (w 0xeda04fc1c30176 0x144c43988b70cc6 0x249c288891b0bc6 0x5ec83288f2843f))) (q (q (w 0x87c0f580c703be 0x331421f8053009e 0x225c04684610a16 0x249210fc0d5013e) (w 0x332120c91f1406 0xe6c12084db07a6 0x2940ef81e502f6 0x77e0f5808d02a6)) (q (w 0x110c02e8b2911e5 0x284c0ef8ce30246 0x144c43986a11042 0x225c0e189270bc6) (w 0x27e10f80d5013e 0x139c45b85d50a1d 0x246c2f1851310e6 0x35610f89270a22)))) (q (q (q (w 0x249c06a8a05013d 0x1ec467e8cf6813f 0x11bc07686a11052 0x21cc04f884f00d2) (w 0x144448d85e30a26 0x32443e9409f924e 0xe6c1e08c590d2a 0x23ca06ac921122a)) (q (w 0x3543798d511556 0x245449087011226 0x3a3c25d8a51124a 0x20845098c4519a6) (w 0x32a464c8c1f0d42 0x27c29b850915f6 0x144448d89270bc6 0x7346bf83888387))) (q (q (w 0x7360fa8ca1011a 0x7d4298893b1251 0x73405280cc83bf 0x7d40ef8897011a) (w 0xadc51940cd8606 0x2d341f58c590da2 0x33448983a70696 0x14dc49089151222)) (q (w 0x2084509882b0f36 0x249423a89270d42 0x1f4c3b58806819b 0x316479e86950502) (w 0x73635088211426 0x17bc6a391010b45 0x1a54494861b187a 0x24942b6856711e6))))) (q (q (q (q (w 0x213c25c84c9019a 0x12ec0e6839b1b62 0x70c45b8c2d08ea 0x27c29b850915f6) (w 0x249c288891b0bc6 0x73648989151242 0x1a0435e82cb21c9 0x307c379861b1aa2)) (q (w 0x3340e6830301aa 0x20845098db1109e 0x14dc2848afb0d42 0x30b423a89270bc6) (w 0x12e404f81c3116e 0x246c26489250976 0x144448d85810a22 0x33604f8afb0a6e))) (q (q (w 0xbac17b83891661 0x2bec066858281ab 0x144448d809f0a6e 0x15945b58c3c813f) (w 0xe2c1df8c53210a 0x1a8c50f86e90d7a 0x24ac28985311252 0x33644b8927013e)) (q (w 0x33aa0e1c6a91aed 0x380c60f41cd883a 0x249c288891b019a 0x20aa066c09f1256) (w 0x77e2f186a111f6 0xfac1f683a91eb1 0x185c247421f99ea 0x23434d891d1a8e)))) (q (q (q (w 0x160c6d884b9109e 0x294441489250fd6 0x225c49385e30d42 0x15942b585370a62) (w 0x24ac4e1855b1236 0x1b946be4241813e 0x249c5288925057b 0x270c48d82411252)) (q (w 0x27c49585370ab6 0x3a441678ae88483 0x1da2165c6a30dbe 0x273424f891105de) (w 0x1b0c30286250cca 0x24541cd828106b6 0x1e6c35184751242 0x205c41487eb1056))) (q (q (w 0x146c26486a1104e 0xbde493892914a2 0x146c3ec8cd7086d 0x171406f826a876f) (w 0x2fec32b85c10b86 0x6a40f040df9e06 0x48c28780df03d6 0x22dc67580ed15ee)) (q (w 0xedc52e8547081e 0xb54483835b0502 0x18ac332866b0c0a 0x18447982f70dc6) (w 0x17f4427805d00ce 0x15ec2648c0f14a2 0x139c27c8921122a 0x11d423082411226)))))))) (q (q (q (q (q (q (q (w 0x24ac15e89250d46 0x1ec44158739013e 0x1a8441388171052 0x144c4398929019a) (w 0x1b9c48d89270bc6 0x27c49589290596 0x10dc45b40df8482 0x33ac06380ed03d6)) (q (w 0xa040758d471d36 0x199430386b5123a 0x1b84355862b20ca 0x1ce423284610dbe) (w 0x294441388171056 0x213c04688f300ba 0x90426485fd00d2 0x178c27389250d42))) (q (q (w 0x27c49580cd1226 0x14c444b851310e6 0xb6456640eb81be 0xfac7d18e390d6a) (w 0x2944075839b0502 0x209c3cd88170992 0x1bfc29386a11056 0x11d449089151236)) (q (w 0x244c06f89250d62 0x144406689270bc6 0x23402980ca81d7 0x213c180850f09b6) (w 0x4384479812300ba 0x3b46508af719d2 0x20ac39c8531112e 0x139c288891b0d42)))) (q (q (q (w 0x178c06f851310e6 0x32a0d4c241124e 0xbde027805319a2 0x24440efc3a503bd) (w 0x48c0a98157116e 0x139c17b850f076f 0x33dc42780cd1226 0x249c2f1851310e6)) (q (w 0x359c22942f78482 0x34c1e9c9eb02d2 0x36243dc82f7105a 0x103c20d848b0906) (w 0x1ec43f581a919d6 0x1a8441588290e72 0x3ac288891b0a4e 0x178c2738921122a))) (q (q (w 0x249c23a851310e6 0x1b6a06fc0df0482 0x246c37f84c911c2 0x1ac44928607124a) (w 0x6a625d8da281d7 0xb2a17bc697124d 0xf4c3dc44438dca 0x20b420780d31b12)) (q (w 0x245465081cd19d6 0x20ac39c84e71242 0x1a8441487eb0f62 0x249c2f1851310e6) (w 0xedc48943d38482 0x113a1dbc0cd124e 0x31c25c81a519fa 0x2a14786446f8196))))) (q (q (q (q (w 0x22c17d846e8907 0x244409681de88df 0x22dc0c0846f0906 0x3c8c51186a90a4a) (w 0x108421a804f00a6 0x327c42783b70a1e 0x149c17b891d07a6 0x1a8441487b10a5a)) (q (w 0x178c48984e71236 0x249c0c880df019a 0x110c494851310e6 0x144404f892b0482) (w 0x32c16680b883bf 0x33ac31580330dc6 0x73448e80eb0a42 0x248448a8ca10816))) (q (q (w 0x11ac41388170322 0x151c27880c10a32 0x23cc832805d14a2 0x13242fe8069109e) (w 0x249472785111236 0x22dc49385e303be 0x27c49580cd1446 0x14940c0851310e6)) (q (w 0x33a075c4e70482 0x143c02980cb034e 0x23cc83280eb076e 0x17f402e8069109e) (w 0x604288891b0992 0x178c27385250182 0x249428988731c9e 0x14e120892703be)))) (q (q (q (w 0x90427383b71d3d 0x102c0e68c3c8183 0x48c57b800501a6 0x1840338191122a) (w 0x249472784c90bfa 0x32842f184e703be 0x14c791891b0182 0x21cc120892701be)) (q (w 0x1ac437f40c18a26 0x12b451586db0ed2 0x146c060850f0842 0x248448a891b14a2) (w 0x178c04f892b09ce 0x393c41487b10322 0x249c06681df124a 0x14c79184910482))) (q (q (w 0x307a029c51101be 0x27c49580530d46 0x49457b4053924e 0x1ee43ec8cd71436) (w 0x17f4030806709f2 0x72c06840c18d42 0x241c1cb82a10196 0xb542928605030e)) (q (w 0x3c8c26f88b70cca 0x12442a3849f092a 0x17f4427805d0182 0x24942648a51181e) (w 0x209c3518443102e 0x14a429786a11252 0x248448a891b0a62 0x178c04f892b09ce)))))) (q (q (q (q (q (w 0x225c06f8241124e 0x244c289887300a6 0x1b8a029c511019a 0xb3c32c40c18a0e) (w 0x37e1d383ea819b 0x3ae1a482970581 0x61e43e80f71141 0x123a0d3c5ad11e1)) (q (w 0x41620efc41b0112 0x1c1a120c1250256 0x1c2a150c1250256 0xd02160c3a9073e) (w 0x56e128815b059e 0x279a17bc3491539 0x38607082f701ca 0xd4c54e80db13cd))) (q (q (w 0x16540708693069e 0xa8c59640db8612 0x944141822d0b4a 0x4222070c0db0b2a) (w 0xc92072c0e10612 0x94611685a50546 0x3941288c010505 0x165406d80e10b92)) (q (w 0x2e3400740db8612 0xd4c34984e91a8e 0x171421e80570682 0x346c6f682830612) (w 0x101a070c6450b2a 0x1efa072c5a716e6 0x954072822f1c96 0x165406d80e10b96)))) (q (q (q (w 0x102411780e481c3 0x16542e485c704aa 0x118c3f042a381b6 0x8be072822f05ef) (w 0x8b412884f30b4d 0x2d2436c89cd0d26 0x172c02b815b0682 0xc242ca822f04aa)) (q (w 0xa8c07082a301b6 0x39411488c881c3 0x25c206dc59501b6 0x38406d80e58872) (w 0x1a544ad40db8b2a 0x56e0138dbc81c3 0x23f406d85eb1216 0x13da128c0db0bd6))) (q (q (w 0x1c4423482a38832 0x35c40e68409029e 0xc24128843909ce 0xa8e27382a284a3) (w 0xe543108ccb120d 0x15b42c586af0316 0xa8c00884b10ad6 0x199c28785230a22)) (q (w 0x36c2f4814f0e22 0xc24273869304a2 0x102c3f0418b8b2a 0x12c436b80cc8547) (w 0x95428785cf0682 0x47c0e640cd82ae 0xa8c085818a8693 0x139c34980cd0692))))) (q (q (q (q (w 0x36c2f483090b2a 0x1a544ea40cd84a2 0x9460ad88fc8317 0x242c06680db0bd6) (w 0x1dfa066c0db0bd6 0x2c1a06dcfcf06ee 0xa8e1848b4512ea 0x466083811905ed)) (q (w 0x168a1a4c22d133d 0x37bc485434f9a8e 0xede1878a9e86a7 0x25f21e9c10b1569) (w 0x5aa203c105022a 0x18941ee440b81ee 0x1184232857287bb 0x11be0a18ffc88d3))) (q (q (w 0x38aa241c2011c0d 0x3a3c2c085830a4e 0xcbc7ea83308917 0x13ce37382ca89e3) (w 0x1b2a290c415089d 0x78a15dc6cf0576 0x1bbc1e4452382f6 0x110602b84408793)) (q (w 0x2aaa2b9c3131999 0x45c1e9458b8782 0x17060fd8b4e87a7 0x259a2e1c11f131d) (w 0xf0406d43bd877a 0xf063748a5a81b7 0x212a2e2c6f31b01 0x17e42ac45d58ae2)))) (q (q (q (w 0x181e08d8bca8ab3 0x3462312c5db1609 0x7ac5fc46598bf6 0x199e2ed88c28cc7) (w 0x2e4a357c6a314d9 0x7fc06a44238846 0x1b2e2ed8e1e81ab 0x26a223cc4790fa5)) (q (w 0x1a460446cf8766 0x1b660988b968daf 0x2e2377c5e1159d 0x2e606880c90586) (w 0x24e2161c5dd137d 0x1a5444647018bba 0x1dfe34a89428e23 0x1f4e37586a91e01))) (q (q (w 0x36823f0c9cd1849 0xafc2e4480786da 0x229a411c6871642 0x17944ea482d8bba) (w 0x213e00582f69097 0x2ff2439c17d02f2 0x335c0b2489784ee 0x195c78648b798ae)) (q (w 0x29f2461c27904fa 0xcba464c00d029e 0x15643324345868a 0x23864f5875e8ab3) (w 0x14444c580271379 0x23c657f86c291df 0x114a479c0271219 0x38fa23bc45508ee))))))) (q (q (q (q (q (q (w 0xb7c06f48fb874e 0x236c53482689223 0x8a449449138452 0x1b7a48ac6991872) (w 0x391a48ec6a90ad2 0xca44bc89ed0282 0x14bc3cd8a249243 0x2cbc29f85391056)) (q (w 0x24ee2648a510d42 0x24ec4a18c891871 0x14544d2815d12b6 0x27644bf89cb1096) (w 0x252461c493b93aa 0x24ee4ec88af1276 0x243449d851502b9 0x409c1ab8c389277))) (q (q (w 0x2ee45964949921a 0x25c628a89a492cf 0x5ca4bcc1171275 0x7a44ec81171292) (w 0x106c3488048931f 0xe9401546918aa2 0x36a446781b31d3a 0x219a015c16d162a)) (q (w 0x150c0fd87e31b62 0x252446781731d3a 0x9f4348802b131e 0x265408b890d2062) (w 0x11944ec89710a26 0x144c4ca81171276 0x144c4bc89948057 0x288c81f8f7c82db)))) (q (q (q (w 0x3a842a889dd0d16 0x233c4c78123162a 0x26544b889f51d3a 0x2434818802b0a26) (w 0x52a015c16d022e 0x16545d083230b86 0x30e448a85d10586 0x9dc01588210d42)) (q (w 0x45c0b6890d2062 0x574486402b93b2 0x25c42bd802b12b6 0x45c490890c8057) (w 0x395a0a5c02b1286 0x57c0a586c70d2e 0x45c01589d9062e 0x52e0f8846e8057))) (q (q (w 0x162c3ea804b1031 0xb8c3c782ee82db 0x30743b68ce900c6 0x1b3c55c870b0e1a) (w 0x284c3f580df18b2 0x4c4093879b0f12 0x2084414835f06d6 0x1a841a582351056)) (q (w 0xc76a4063874e 0x143a237c1310652 0x543ea84390c7a 0x8dc29b862b08de) (w 0x31a466782531676 0xe9c63688af06ea 0x48c4df89cb0512 0x18c494812d119e))))) (q (q (q (q (w 0x272c4ca82350d32 0x1b3c1a583290006 0x20ac3cd80df0f12 0x20844fa8a13098e) (w 0xc031446f8d42 0x28ac59740638652 0x203c2188f0918b6 0x1d5c3ac87670f4a)) (q (w 0x2cec685823f0ea6 0x20a43d88375199e 0x284c62c89f5098e 0x4c434c82891042) (w 0x1b3c1948003046a 0xe9c3c4879b01be 0x18c1a586a11056 0x217a218c6950b5a))) (q (q (w 0x3dfc16f84350432 0x1d9c40784751e12 0x543a987591016 0x342c11b8ed5047e) (w 0xdd46318ccf1676 0x240c634869508de 0x262c462891f114e 0x284c62c89f5098e)) (q (w 0x4b409182891042 0xc11a81310d32 0x1e6c06f86cf0652 0x20ac1d3878918da) (w 0x10c4031834b0d42 0x8d61c58a728433 0x35ba15dc5410575 0x4d487a434b86c2)))) (q (q (q (w 0x10c617d8ed28717 0x33ba237c09f1255 0x14e452744c78f36 0x195c59086e28aa3) (w 0x18f60458b7c8b17 0x1a463448dc90dc5 0x1db61418b211611 0x309a405c4bb0b05)) (q (w 0x16f204fc927013e 0x307a40cc2ab0562 0x35c0e044f389e6 0x156c27940d78142) (w 0x13ce64a89268383 0x1c2a42fc12f0a05 0x110c492470b8746 0x14c6d686a0918b))) (q (q (w 0x2464493891b0bc6 0x2f3446245e389e6 0x14dc04f892b1236 0x246402989270bc6) (w 0x14e4938c1f09e6 0x96204fc2a517e5 0x70402944f3809a 0x324c2378c93124e)) (q (w 0x706098900680a7 0x1dba0e1c46b0385 0x11be332866b051a 0xd422f1c4af1e95) (w 0x31c24384df094a 0xd46052806b019e 0x312c06784870135 0xbe2175c27705d6)))))) (q (q (q (q (q (w 0x24f417cc2ed177a 0x126e10383870936 0xbe617f838705f1 0x23f23b7ca7918a9) (w 0xaa24dc49b02ba 0x126e4c9849b0d2a 0x3a3c2c1828908d9 0x2fd46588c590762)) (q (w 0x1e6c50987eb142a 0x3cf441588211052 0x157c7f843b1875a 0x23161bb805288db) (w 0x14a472c8e51ce1 0x246e34c8919870e 0x435c4b3810b02d9 0x5b646d8a691912))) (q (q (w 0xddc4db8a8919fd 0x5b45ea894286ef 0xac4468c39122a 0x9c4df84270586) (w 0x5b42f5891282db 0x934123837691b7 0x244e0138c3886ef 0x9c1bb88db1871)) (q (w 0x42c67f416d82da 0x236e0938d9686ef 0x24562ca85e91bd9 0x303236fc6a90dbd) (w 0x247e3518c331306 0x3561c480d51f55 0x20d62698835019d 0x7ac0d58dd90711)))) (q (q (q (w 0x248658c8b1c8357 0x32a1c4c3c70711 0x15ac63d4925810a 0x24a64b48052924f) (w 0xbe61c382f907fd 0xbda0e1c5650385 0x3572495c11b0212 0x3a9c3ae493b98ae)) (q (w 0xecc15a86390472 0x8e4657875c9293 0xad61d982b50c72 0x1d764c880270315) (w 0x4b41da8549122d 0x25a634c805292cf 0xbda4b8c02713a9 0xcfa4bcc157029e))) (q (q (w 0x19da4c1c04d0096 0x32f4029498f88b6 0x138637984e0933f 0x17a430a82ed0d09) (w 0x31cc4b442ed8de6 0x13941c3876e9353 0x14f422f43878de6 0x26540b6890c89cb)) (q (w 0x1dbe015888c82db 0xfdc5458c131c39 0x270e013898a936f 0x2622502c027130d) (w 0x15c0f24a15804e 0x112622483ec9437 0x43b250fd0d10ed9 0x17847564a338ad2))))) (q (q (q (q (w 0x448c3c084628bc3 0x296e6ad827288c7 0x29b6219856d0a1d 0x29ce2a48a3f15c1) (w 0x173211ac3c50469 0xc92322c6450866 0x35aa53ec30d0216 0xfb2542c053023a)) (q (w 0x20cc3cc86b7051a 0xa361b687310e6e 0x24821a5c39d0695 0x37ca54ec53106de) (w 0x434a555ce9d0fc6 0x10a42814ab585be 0x13240ca44298276 0x140e0fa81e4832b))) (q (q (w 0x31aa0c7c18f0369 0x3192566c549076a 0x5d40d04acf83e2 0xc8619080528343) (w 0x1b0a555c4c91555 0x1a942748e290636 0x2be611988fc8637 0x2bee05583d903c5)) (q (w 0x2bec6308b3d0fb9 0x361a083c10702f2 0x3e6448647dd826a 0x32414c809a960b) (w 0x3c427409b819e 0x1c7405142998022 0x12f4249844e8147 0x398a249c8130f56)))) (q (q (q (w 0x35743dc871d8c66 0x204e46c89f88f57 0x1e4c3988d8b142d 0x8fa427c3290006) (w 0x37c402949f98262 0x2c2608e8052960f 0x2c5629c85291ba9 0x1202590cf1d02c9)) (q (w 0x1602594cab90262 0xadc5524b319a62 0x18ec7314b3b8556 0x2d365808c449693) (w 0x3a125a7c549076a 0x2baa5b5c8430f12 0x100c6bb4aeb8ec2 0x25b6085896c8807))) (q (q (w 0x1f0a0ebc60d03ad 0x1c2a3e1c14d02a6 0x5146fb470b873a 0x10c46cf4b7d83d6) (w 0x21345a9907a971b 0x13b42b39104909b 0xe161c280529727 0x22d25cbc5651f19)) (q (w 0xe0c18f437986f2 0x2dac6434ba1845a 0x2ee6878858496d7 0xd4c6f283c11219) (w 0xf0648586a10d2a 0x14a5dec2511215 0x4b47178a2f945e 0x37044868c7f116a))))))))) (q (q (q (q (q (q (q (q (w 0x1ce45de851310e2 0xf0648783c11056 0x2ef608d841b19d5 0xf0444a8e031b79) (w 0x2dea1e0c90b121e 0x117c3dc870f0542 0x23ac3604b7b8a8e 0x14dc81c86a30dd2)) (q (w 0x242c6de890b1582 0x313402948eb91ea 0x2fce2b891249797 0xf0648783c111d5) (w 0x242c475c51104a1 0x1efa1e0c3c111fe 0x3f041fc4bf5829a 0x315c6c54bf987fa))) (q (q (w 0x2bda5fec0f519ae 0x2ff65fe8ce91ed2 0x14c45fe89a911e9 0x23e46f38b2f1aba) (w 0x132432e8def120a 0x20ac39c8b37116a 0x242c72788290fd6 0x1b1c5c0853b0a8a)) (q (w 0x104487f49a98782 0x37c44b44bfd9bca 0x1efc13c8b8c9803 0x9e65c281eb162e) (w 0xf9c1f588191571 0x11dc5df818c9033 0x5d400b8bab04fa 0x79c55c823704ae)))) (q (q (q (w 0x20641cd83ab067e 0x1d843b587b90f3e 0x23e447b901f0e56 0x1e6c248846b120a) (w 0x1ec441087f31056 0x240c35088290fd6 0x7d45bf4257912a 0x12bc426827904ae)) (q (w 0x108421984350946 0x20a43d881550e06 0x95e273856d0d42 0x1ee0678d9f00f5) (w 0x1a0434186150be5 0x15247aa890d0de6 0x128c03d81f5116a 0x178c0af8435095a))) (q (q (w 0xcfc47a42798606 0x136c32f45f392ce 0x7d40f280cf0ace 0x13c02b85f3116a) (w 0xc0c13c827b087e 0x108444a85e3109a 0x1a8441487eb0f62 0x2e047aa88f28be7)) (q (w 0x20a43f586c711fa 0x27ac71346838d42 0x23d40fa8c6d019e 0x15246ae8e0d116a) (w 0xe6c21f804f1952 0x1a0c80f85f304f2 0x1e2448288f9112a 0xc0c2f187eb1056))))) (q (q (q (q (w 0x1a8441487b1109a 0x9e648584210782 0x2ddc063804f1541 0x1ea2f9c5e30116) (w 0x772341c5e31542 0x311445a8a1d02fa 0x33c25c84db0cbe 0x17cc341804f00ae)) (q (w 0x2134181827903fe 0x1ec4210815f0bc6 0xf0435088290fd6 0x10844818dd31216) (w 0xf0435088210fe6 0xe34231417d9216 0xf1c5fc4279912a 0x41345bbcc470d07))) (q (q (w 0x37044868b1d1212 0xf8466988b503ea 0x20a43d8884d0fd6 0x242c21083c10d42) (w 0x1a0e0fa868296ff 0x1ee43b482a11c5d 0x186c5618f8d0a32 0xbb434080531202)) (q (w 0x6a447a84b9070e 0x1a0c45a8967188a 0x41341818c470c8e 0xf8448288f91212) (w 0x21343f5882b0e72 0x1a8441487b11456 0xbb6486890b0782 0x7d413c89a90b05)))) (q (q (q (w 0xbb459b84c9116a 0x23cc47e84330872 0x5f442687eb121a 0xf0435088290f62) (w 0x9e65bf890b0842 0x197459b86f906f1 0x108442686c70af6 0xf0435088290f62)) (q (w 0x14c444a86b11216 0x2b62176cb7f04f2 0x2e0444982bb19da 0x1b1c48288f911fa) (w 0x20a43f588211426 0x201462842bb8d42 0xc0e25d857d0ece 0xde689187810f7d))) (q (q (w 0xe240428bf50355 0x3560ff837901aa 0x17406a8c451169 0xaec21c830308aa) (w 0x14c4293889505da 0x21345bf8a2b04f2 0x1ec43f5817d0b5a 0x1a8441088291426)) (q (w 0x241447c83c11216 0x15241d840d58842 0x59415780d682fb 0x19c03089eb0542) (w 0x3e3415e890c81af 0x14a0d5c5190a4e 0x103c0308d0516f6 0x7422784551586)))))) (q (q (q (q (q (w 0x28ac41587390afa 0xa8213cc8290f62 0x114c0b581690046 0x1c843cf827901ae) (w 0x117c3b087b9043e 0x1d2c39c879b0ed2 0x20a43d88a2b1056 0x6ac81c40d78322)) (q (w 0x5f448780d70a36 0x1fac48288f90352 0x20a43d8884d0176 0x108406a88f70d42) (w 0x2ac57f8dbc8357 0x7ac2c184b900f6 0x25a203dc2d5116a 0x15f4227840f1a0a))) (q (q (w 0xde41ad8ab300f6 0x57c0d588b503d6 0x1ec4210884d0fd6 0x35447b86a11052) (w 0x1ee21c84331216 0x243a0d5cd7112d1 0x1d9c221880518a2 0x36242648b350afa)) (q (w 0x33ac2078507089e 0x16b448288f90356 0x28ac3f588211426 0x1a8441487b10842) (w 0x243429484391216 0x145c03d88950a62 0x3fa03dc15f0af6 0x27ac229816b0046)))) (q (q (q (w 0x3fe72f8f070e52 0x73420d81b11a99 0x1efc0428f110363 0x10cc21c8c6909ce) (w 0x23e408e80ff11fa 0x27d44158739120a 0x161426085811042 0x7ac0c887eb00f6)) (q (w 0x1a8441487b1109a 0x3fe02984211216 0x7ac04281b119d5 0x242c34c80fe823b) (w 0x33cc5df845281ff 0x243c6758d5d081e 0xd6c582832721b2 0x1ec4210890511f2))) (q (q (w 0x13045e689090b02 0x1ec2c280ff0872 0x242c35088290fd6 0x66207fc0d511ee) (w 0x243448090d9019a 0x3fc14086950d2e 0x10e434c80530356 0x1ec45a8bcd1212)) (q (w 0x94406a88f71216 0x32dc6de40ff9216 0x3fc669890f0c86 0x2f342c089090a6e) (w 0x1a8441487eb00f6 0x110c484407b9216 0x213405d80d7179a 0x20a43f581a90f62))))) (q (q (q (q (w 0x23e4482817d121e 0x27d421089f311fa 0x35447b86a11042 0x110c15e8b9681af) (w 0x24246de80ff9892 0x10844f988fd14a2 0x5f4487882113ea 0x241406a88f70d42)) (q (w 0x407c3b341ab91f2 0x35c11e88950ea6 0x16dc4868bc5056e 0x14f434a8d8f0b76) (w 0x23e40d481ab0a6e 0x1ec4818421120a 0x1fcc41587390f12 0x1a8441487eb1042))) (q (q (w 0x206206bc0d511ee 0x407c3b587d90d92 0x6ac6f888948357 0x16dc663805311e6) (w 0x108448288f90d32 0x20843f9882b0f36 0x23dc35088290fd6 0x300448641ab921a)) (q (w 0x161428d81aa8363 0x35c03d89030896 0x35435088290fd6 0x9460768cea847b) (w 0x23f4207823d1965 0x1a84415873911e6 0x243c29d81aa847b 0x8f42278b3521b2)))) (q (q (q (w 0x1ec481869900a6 0x35435088290f62 0x243406b88b50842 0x9ea0d5c8f311fa) (w 0x664091833f04ae 0x206457b890f0736 0x14a43b58cd701fe 0x240c210890511f2)) (q (w 0x1fcc415879b00f6 0x243406b88b51042 0x242474788f311fa 0x160c25d858114a2) (w 0x1a8441487eb0356 0x18403380d511ee 0xe6c25585228333 0x10c404683eb1f1a))) (q (q (w 0x318c06780c905aa 0x1740cc889503d6 0x20ac3cd807b0bc6 0x22d421087b1109a) (w 0x23cc47e890d01ae 0x160c25c8a511212 0x1a8441487eb0356 0x94203dc0d511ee)) (q (w 0x1ec229816b081e 0x1ce421088f311fa 0x1a8441487b11056 0x15bc617407b8d2a) (w 0x35629f880a8193 0x14a06bc10f00a5 0x6940f2410f93ce 0x15b47c6419983ce))))))) (q (q (q (q (q (q (w 0x6ae1868052834b 0x78e0f180eb018d 0x8f631a8caf0cd5 0x20ac3cd90cb07d5) (w 0x272a128c827102e 0x17745ea4257804e 0x3dc1434279884e 0xaee1c78052855f)) (q (w 0x14a110c22100a5 0xc8c02942ed863e 0xc361c180528607 0x14a08bc11700a5) (w 0xc9c029431f864a 0x48618b81208647 0x14a081c10300a5 0x44c029410b8216))) (q (q (w 0x47e08f80528227 0x14a113c22700a5 0xc5c1cb43098612 0xc2e1858052864b) (w 0x14a193c37d00a5 0x8a4029437986fe 0x8b611680528453 0x14a1bec39300a5)) (q (w 0x2cb4029437f8722 0xe1e59e80528707 0xd521c4ca3500a5 0x30a40294355862e) (w 0xe465d18052871f 0x14a1c9cb4500a5 0x300c029439795ea 0xf0660280528763)))) (q (q (q (w 0x14a218cbed00a5 0x31d4029444b97e2 0x148e634805288ab 0x14a29ec9ed00a5) (w 0x3474029466b99aa 0x1c8668280528d07 0x14a394ccab00a5 0x337402947539992)) (q (w 0x224e65d8052909b 0x14a479cd8300a5 0x2a6402940138026 0x25a673280529203) (w 0x14a4f3ce2d00a5 0x38cc02949ed951a 0xd5e1ab8052946b 0x14a0aec15d00a5))) (q (q (w 0x35c40294a8d9aaa 0x2b0e78880529533 0x14a56cc3171e05 0x32d40294af59b8e) (w 0x2cb67578052960b 0x14a59acc6100a5 0x24f40294b3d9f76 0x2d166df8052927b)) (q (w 0x14a5bdcf7900a5 0x40a40294b7f97a2 0x2e3662080529703 0x14a5cbcec700a5) (w 0x2b240294ba3a1be 0x155e2ab80529593 0xc521c0c3170701 0xc5c5b74315862e))))) (q (q (q (q (w 0x2eae63e805296df 0x14a5dfcf2900a5 0x13f402945c38b86 0x29ae18b8a6a89fb) (w 0x14a5e8c3171f1d 0x2a2402940498092 0x2cae59580529513 0x14a06dc0db00a5)) (q (w 0x8bc02942a38546 0x2f566f68052845f 0x14a1e9c3d300a5 0xc5c5fd41198232) (w 0xf361e68052862f 0x14a1a4c34900a5 0xac02940cd819a 0x2fb668880528057))) (q (q (w 0x14a5f8cec100a5 0x1dbc029497392e6 0xbe617c80528edf 0x14a24dc49b00a5) (w 0x29f4029416d82da 0xdde1bb805294fb 0x14a48ac91500a5 0x41c029431b8636)) (q (w 0x25b64b68052820f 0x102a029cba100a5 0x24644ca4ba180d2 0xe6c34c86951516) (w 0x21643ee8e8d13f6 0x264437b820903f2 0x19da4c7c98f1266 0x1bdc4c783ff1236)))) (q (q (q (w 0x126a33bc99105fe 0x21f224dc9910d32 0x126e47e849b0cee 0x29ea33bcb4b189d) (w 0x19da48dc23905b2 0x2a0c07c80670826 0x284c6368e0b1b2e 0x14ec2a285db13ee)) (q (w 0x104e31684c91cc6 0x2c743328f571a9d 0x1e443f1881107ce 0x398c16e85450826) (w 0x18b42ed891b154a 0x3c32209c4c9074e 0xc2c34946778c56 0x2ecc59a46938d56))) (q (q (w 0xc9c18f46ab870e 0x298c4ed43278616 0x246e2a185531346 0x30e0618e9907d5) (w 0xdda4c7c64f1559 0x3be44454a7b8d2a 0x22760f7889c9517 0x2d2e35485650db5)) (q (w 0x290e09c85431485 0x26525fac5dd0d41 0x5b25fdc9a50a22 0x1ba411a4c018d32) (w 0x2fe63798bf8846b 0x122a601c3671add 0x14540ae448b9ab6 0x2dda602c94b11fa)))))) (q (q (q (q (q (w 0x1c2c76f4b778de6 0x304e16f8aa4981b 0x11ac23284df0171 0x4345be8085140e) (w 0x2e60fd8009000e 0x264a086c30b0e11 0x10745614a079566 0xe5a5bec22917e2)) (q (w 0x281c4ca82d51fae 0x3f9c4c585dd0d2a 0xd6c5a18b7d0fda 0x23f4114896906ae) (w 0xd5e60281171326 0x24ca3f6c52917b5 0x27a24b4cb5b0fba 0xfc24c5c4eb09d2))) (q (q (w 0x8b42d549e9940a 0x1f745774a058c32 0x1b761df86dc8fbb 0xc62087c979021d) (w 0x1d043bc819b0042 0x1a8c36a8fae940f 0x2ff45548f8c8dab 0x1dca577cde521fe)) (q (w 0x10438747738dd6 0x8b6116831e8083 0x37ba5a1cd97110d 0x159c0d24aef95de) (w 0x1a846808cf6834b 0x56c57788fc96b7 0x6c634a81b095df 0xf84484904d14f1)))) (q (q (q (w 0x2df634a890d1232 0x6c444a89a914a1 0x2df24d4c8eb11fe 0x26a66dd89a90d32) (w 0x335c5becae509ed 0x19c030816501da 0x1ec469385fd0246 0x14bc29485370e72)) (q (w 0x294403d882b1052 0x37bc2648e4f179a 0x23e448280ff1212 0x24340ad88fd09ce) (w 0x23fc0d888950d2a 0x1c0c47a40ff91d6 0x22d4031807b0a6e 0x241459b85e514a2))) (q (q (w 0x27ac29b8a0e97b7 0x1fac45a81690e06 0x20a40be88f50e72 0x1a84031807b1056) (w 0x289a507c8f9120a 0x379457786150636 0x1a6434a890d21fe 0x3fc4878bdb1212)) (q (w 0x6c444a89a911ee 0x23fc0ad88fd09ce 0x11c338431b91d6 0x3bc5078161027a) (w 0x20a43d880ed01ea 0x139c0d8889500c6 0x1a840be815b11fa 0x243c4d488f70636))))) (q (q (q (q (w 0x23ac47f890501fe 0xa14141416191f2 0x20643618f130d4e 0x9541278903072e) (w 0x77c3b587bf1372 0x186c06984bb088e 0x69409e858309b6 0x19c5a980610a6e)) (q (w 0x1c0c0aa8af700ba 0x1cac0b0816b203e 0x1ce43f987eb116a 0x20a40be88f50f36) (w 0x18c03d882b1042 0x2f6c484831b0d42 0x23dc34c80ff121e 0x139c47c89051352))) (q (q (w 0x1a54486815b11fa 0x6c444a88eb11fe 0x1ec289887080f7 0x398a03dc15b11fa) (w 0x4e460140ff8992 0x1ec485415b874a 0x13b40c08ab680f7 0x60625e866482c3)) (q (w 0x205c4108a130479 0x258c14041a5904e 0x13bc0a7850e8363 0x26004871483bf) (w 0x22b211ec2e500f5 0x61e07b8187004e 0x276c1e48c1714c5 0x27f434c8a21076a)))) (q (q (q (w 0x80c0fc8969030e 0xca428a83e10af6 0x352c2c942038a22 0x37344ed839b0abe) (w 0x3aac5a3424f9dea 0x274c25c900f0bb6 0x233480890150b26 0xe044de8427049e)) (q (w 0x11844c988ad026a 0x144437a851508d6 0x1584877424f8406 0x93e34c824e84ab) (w 0x12e48078eab0d95 0x23342e290f313a6 0x4d41c08a19137a 0x380c34c899313b6))) (q (q (w 0x14542358461049e 0x264a127c5110dea 0x2c3c34c82e59c02 0x23bc1cd832f0f0e) (w 0x12ac2e38969222a 0x167c29b85610962 0xcc269841f0b26 0x3bf434381b913e2)) (q (w 0x23947378e71071a 0x80c12780ed030e 0x145423083290a22 0x144443e42038dea) (w 0x1454101888b004e 0x1bd47718eec8407 0x93e34c820300f6 0x29a44668a21210d)))))))) (q (q (q (q (q (q (w 0x264c4ed82331432 0x15ec53186c10d4e 0x1bd41ee869907c2 0x59c8078eaa8637) (w 0x384c29b872f0b26 0x61c4de842715be 0x28645108a6b13a6 0x1bd41f0857b026a)) (q (w 0xe342328699049e 0x187c77641678636 0x264c0b389db128e 0x59e34c888b0d32) (w 0x22b44de8135135d 0x1a644c98a6b1116 0x59c14c86a51ce2 0x144412786f50406))) (q (q (w 0x45c5a241678a2a 0x1ea0c3c167040e 0x80e0b381f9127a 0x26f2103c49b1325) (w 0x222c4668eab173e 0x248c10380270fba 0x8245bf82ed01da 0x138457c893d1302)) (q (w 0x298c0c3865d0a22 0x59c4f6868b1232 0x3292103c2030dea 0x233475581631236) (w 0x58e01387dd1116 0x21f4770896915ed 0x248c1cd81631326 0x2dfc17683f701da)))) (q (q (q (w 0x24f42ab8a690412 0x246453181870652 0x59c4f686a70d16 0x1ec10382030dea) (w 0x18ac25b41638a22 0x61e30f829882cf 0x145443e80271115 0x32bc030831c8407)) (q (w 0x28040b483e701be 0x1e2439b87911086 0xca4001878713ee 0x81e19783a7026a) (w 0x25644ed88ad074e 0x2a340138135138e 0x80c0b18a630c3a 0x1bbc452910c8407))) (q (q (w 0x1ccc40b83331e32 0x27dc509849d0cce 0x1e543cb838b118e 0x4d419480030f22) (w 0x81c456424f874e 0x276c09a83a7160e 0x9c44589c712b2 0x80c37385150c3a)) (q (w 0x93c1f3420382c6 0x26c44ed89d3074e 0x81e44589c712b2 0xe9c4668b8d13b5) (w 0x2332127c3e713be 0xc6e4fb8b8d11ba 0x4d418d8d7313b5 0xd6c127879113a6))))) (q (q (q (q (w 0x14dc6dc424f93a6 0x27d41e889bd09fe 0x405a18dc1350f22 0x2c4c466886503ee) (w 0x58c103831b13be 0x222c12783970cba 0x2564101835b004e 0x1202101c163004e)) (q (w 0x80c30e4207824e 0x1a6477682038a2a 0x186c34042038406 0xc6e09a88fa849f) (w 0x251c30f90470595 0x42dc3c843338dce 0xe2e28a89a28703 0x1e445098a5f0a82))) (q (q (w 0xd9c4ed83a707ce 0xf2653b8111115a 0x1142199c3330405 0x8400d81a30afa) (w 0x407c783825f004a 0x2b8c3f589e10632 0x1e644fa87410ef2 0xf9c3c887930f2a)) (q (w 0x6e21383671ade 0x3c1c541821704bd 0x35428089e10a72 0x1de43f58319203e) (w 0x1e443c9879913ea 0xe741d1842706ce 0x1b9437040218036 0x16fc2ed862b13a6)))) (q (q (q (w 0x109c280832b0b76 0x14dc3f989f50736 0x27844bd89c70036 0x14a42a8421793ea) (w 0xa1c80f80d51506 0x8410b87770fc6 0x109c00d83a3073a 0x160a00dc9c712f6)) (q (w 0x1f8c06a82ef0a72 0xd42010c4c90f22 0xb7c432821783e2 0x184a12fc9d305aa) (w 0x20347628449051e 0x1614294876b1002 0x1fac18c901f01aa 0xfb43c987990ef2))) (q (q (w 0x132401089f704be 0x6c4de896b13a6 0x271c4bd86b10b32 0x4144be836701da) (w 0x29dc0ad88cd022a 0x268c3638111115a 0x3bb427c83c90666 0x2a4c03d401b94ee)) (q (w 0x42ea147c3e70736 0x2b3c04d808f08d2 0x12e403581f1014a 0x23346d8858310ca) (w 0x13e44ed8ed10a82 0x268c44f88ad06ce 0x258405b823280d7 0xd4c77840b78dca)))))) (q (q (q (q (w 0xf5c5ba8a930c56 0x160c466853704be 0x2dc4e984c91be6 0x205c3f5806b0d46) (w 0x44453b87970f32 0x250444f810512fa 0xa3c4d181150036 0x22b41b3810512fa)) (q (w 0x6c4a08a770222 0x1ea00dc515022a 0x1ae805801b1f52 0x31dc07180bd09bd) (w 0x63427b846b08ca 0x2de13e827701d2 0x2bec05ec8e713b5 0x7c40a289410246))) (q (q (w 0xb1415f8c1a81c7 0x274c6d780c71006 0x406415e841b0112 0x14dc2868e3b13b6) (w 0x48c00d80b701c6 0x1c40a28941027e 0x7c428a89a32016 0x13da05bc0ab00d6)) (q (w 0x21c0448c771316 0x38e18082328113 0x136c005898b156d 0x34468981d503b6) (w 0x13546cf40e9818e 0x38c0748089015a 0x15c44c790ea81c7 0x300c4ed80210736)))) (q (q (w 0x22427b8bf111ce 0x25ec0438c770062 0x402c09183e1138e 0x22b44d181451282) (w 0x28a405e408993a6 0x2f61f08c1120ca 0x43148328a290df9 0x2f401c841d0466)) (w 0x3a64d183e10d12 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,19949194611137382822494212),(4,819742003801809029),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,81922609283100),(11,15975150599754777567237),(13,9334741633961690849345),(14,99143871166988698312605766),(15,84634842762101855451463685),(16,8356632563193479990595823342116893),(19,16979533911),(21,138548733771828),(31,1157564208629350464),(32,15089756444153048276996),(33,10551960982613777399815),(36,115461875507252),(41,1031430429486719028),(49,2576165633193640785307732891901977),(53,5131843342112349171870089106612289),(61,168),(62,38387564173825981395951641),(63,131956429430928),(65,47193029724323313617874886896212115460),(68,2676394343246006788826216442821524997404287041),(72,1139532766213562525),(74,51682885181447),(77,515044717463179285298995593348),(79,130302598029444),(81,14462598659850004193286),(84,33853833920188962826453008),(89,14362542177),(91,5131882956798069213846200465940545),(92,594278925455096431426927657093),(94,179611063507700313636512164813943552296455462264954902),(96,9408965508355027689662),(97,435606627913749041256376095984300446588936),(100,9445881516149850865823),(102,127008962437172),(106,193520556761167),(107,86321931657268),(109,1031430430359216180),(111,1441221704109449264),(112,138551350992960),(113,2821372328729790099653637728836437760956997719),(114,8560329705974398378119),(115,9445872500154771431545),(116,57224201824426689822829229751163692792374312115430920567377346880097604788246),(117,12819341489),(126,1033125766064871907334),(127,4685981961959768834110),(128,999886538988003475),(129,84122639949876),(131,631416521322206814367086944308),(133,10000425012),(134,631419243840446817494164095028),(135,8855405533766356074548),(137,84122639835188),(139,10268876852),(140,1080950232232017972),(142,64987363579003348823711877),(143,10000310324),(144,5756068780064155664437),(158,212945636025492529259076435972),(165,716156463324733575),(168,71115989949248703876587916558055432221),(173,3210026233041367851037),(174,1008912430745722932),(176,9335052420825262547101),(177,139103321989175),(179,8191291231262276173935),(182,9298122889581065871412),(183,125359358943328),(184,1139543212245655721),(190,113945944449108413187104799),(192,13577312605488510992463),(195,9335133495515099644110),(196,9372022455321329352886),(197,138554572218480),(199,552178083897710948408508956812),(202,4685981954812741689399),(204,67102393467518591308046478),(208,10478448742390829391884),(210,13909417050859064918063),(211,59485508672314747789346716269643661378),(212,193520556695583),(213,12013690932),(215,56826413324834500674486412),(216,11806461199907992092717),(224,1261038133911388167),(225,9445881515601102069975),(227,67962582286406772106685809587392741382),(230,125908510998661),(231,62870636590030026458628232),(233,4685981954812271845401),(235,172884213875453066930966378404622432133164),(237,122607224676495),(239,999917328065290387),(241,4503162921708420250694875018789000),(254,15302656096),(257,1139536065151549495),(259,1002816059063748978364282757126),(261,589328980125787105439928926342),(264,1315106070263537668),(265,170982581846078),(267,594278925196851023244053061767),(268,2576165633193640807843323886100505),(269,1315079681447600132),(270,1315106069726666765),(271,53171655395067583412431608611286155295),(272,95119098552372),(275,92919806599220),(276,125905424130100),(278,8449455560357066211380),(279,72544109497576520995094580),(280,1026906485068472348),(281,16979918935),(282,1148557006153900205),(286,12953460911),(287,1324114368627269638),(288,2150098845719631791801134525636612),(295,77380587593335930254631088),(296,933445177185382079002013343792),(297,1720444882952609847),(298,9445746389465640984721),(299,68177841971287),(313,122113314269304002955452469),(314,311992928758686608703401328670),(316,544992185599582233),(317,126457663250599),(319,13209309965838314905647),(320,544992733879058492),(321,12483674284),(323,11807303351597028188180),(326,1265580220942393389),(328,111225344837124888237309997),(329,126034501461787381667758092),(330,1657456611449176161),(332,131956026753228),(336,14647012049144898576388),(337,864791743836618804),(343,96725429056282854917644313),(346,128462463042712374295846959),(348,16912416869),(349,103915459944500),(350,140204713058509),(352,14352044306644888551455),(353,1135033558257049705),(357,140754603188446),(370,12618536782715201241110),(373,3914977999496187675971710406951044),(374,103366039732276),(375,479170744036687511012086748975743252226077),(379,131951194325124),(380,9445872508949119631412),(385,97867541938228),(386,1697914241036107814),(387,311994441502579288907440308268),(388,12282388532),(389,12550823988),(390,106115557072948),(394,75566202600099326507532341),(395,702645114753835061),(397,4685936913316963606553),(398,2150098845719558013830939430526982),(399,846774597487591476),(400,103366039601204),(401,103365100077108),(402,7084401006900166230069),(403,842263300809064500),(410,29319661219447290957447199),(418,1396149423549374486),(420,9335083949869669654580),(421,562985691509088278),(423,8707908163813708087502),(426,100067571884085),(427,1031441972680376372),(428,108209708009455643145977879),(433,14905446626656480772125),(440,125358352932996),(441,14020088508101261893661),(442,307041168527758110209454997532),(443,1134989028707237940),(444,139100906020916),(446,139100905775156),(447,139100905906228),(448,1445725305683058743),(449,103366375276596),(450,106115556941876),(451,103915527053364),(452,100616321007668),(453,10268639328),(455,9445818439363969941556),(456,1153060604707446836),(457,97868145918004),(459,139100905914420),(471,7181353014),(472,9445881522745175892020),(475,860288146155643045),(476,572010485164728342),(478,9334921798841399500947),(479,140200686117036),(480,100617059221556),(486,125906027847732),(488,1860043276791767065),(489,81922609283096),(493,864796144030818462),(494,1153060606586658989),(497,3210026235790281138201),(498,11806425149670295044141),(504,138553498476640),(505,279808000370424893023302664236),(512,9445872514449899561129),(513,77380661420845722727334087),(514,4685968447862754172975),(515,84122639843448),(516,109411205955716),(517,1261037034668236808),(518,124804368744580),(520,1085494519158989007),(521,21103786607845173868427161714087600153),(523,1459221259950268420),(527,125358017388676),(529,53332153065494),(532,1540282755446136839),(535,3837386685925652897799),(536,124807187562548),(539,10330604557878645956628),(541,10330568524685056909337),(542,117661570228358),(543,126457663250566),(544,15436669079),(545,140204713058526),(546,1860034479557697561),(549,124805576818740),(554,7932969212397511671838),(557,139103321989303),(559,15053020595190753755202),(561,56825417196149820414279793),(563,1153060606855192724),(566,9445881516150522241184),(567,61146779990770191806619569453269368848),(568,8191322758105713942663),(569,1022417732271071382),(571,99143871166988697640960004),(572,307041169708493862060008423452),(574,111225344864159681416372293),(576,122414069709916001290829830),(577,9408924968812025192593),(581,551315923019910383822771350907974771392556),(585,15348200035464847679556),(586,13577312602189103489072),(592,33249297426092078395867158),(596,7637744768020833730696),(611,1950128466028929083),(625,9445881510650816422063),(626,1010191112170186327141122588703),(632,11438305440069153112070),(633,1035927981531652233),(638,9335083892139335950388),(641,67102504287595721525436558),(642,3468379737509561810964),(646,14966907031),(656,12101532542245418876933),(657,968361341596360756),(670,824251650474549300),(678,122407650373614628820762655),(682,105785658223679725256687646),(684,500916249433740747871159991840370332123180),(697,968376734893375635),(698,28412155085388391460806675),(703,1585336894333091919),(709,631421964071223004235155488940),(710,1540300897656692758),(715,15436906723),(728,1153060608935755995),(732,1139528366354800704),(736,846763051877277829),(737,127558717841460),(746,77076954032733892203765910),(751,122603667595361),(752,4169419077553211621384),(753,15436669071),(761,69520577224711166858862737),(762,9445881522747994464413),(763,1148557008301383839),(766,933473892937211103989964414984),(767,1148550411231420561),(768,1139514613868953628),(769,633898146196763212205050273912),(771,8449347462419258081413),(773,279807395833728110513388732462),(776,13429734148748914294828),(782,15302574166),(786,1612358493171146839),(787,1139535514053419196),(788,1135039063399170220),(792,13208377720715449131055),(798,72845455256526777952116878),(799,1000352269977598010409148071965),(800,13503584176538181550126),(802,8892375605649576943782),(811,1080995317645164718),(812,33854018585804027250196524),(813,1144045712428351662),(815,1035947775090065607),(817,67102135271649454511538321),(821,1139516820879081524),(826,9335137992517187002513),(827,9408965499556786962543),(828,572019281996030039),(829,77380144857964065217847501),(833,1148557009375043636),(840,103372566488501108851007558),(841,1148542163887808564),(853,631402014212371438817057579060),(855,77078355976275195363303572),(863,1080949680596918300),(869,4169428079254102523912),(871,1396185707164606511),(874,1148557008167231671),(875,4169432572404678443025),(876,56628540022791),(878,9445881521099196866732),(879,1153061707239350462),(896,1035927977974374454),(897,8191322758108935544991),(898,89168609670513698986409990),(899,1787965337157812228),(900,77077544414117043620905126),(901,14352044306644888641580),(902,1823994134176776196),(903,1842008532686258180),(904,138548666638360),(905,188574767759422),(907,3547445),(908,1080963974248079414),(909,3318029),(910,38387564173825980926386238),(911,3318031),(912,118210654609460),(913,3481873),(914,3547409),(915,9334836215053907296401),(916,8412661156898135056436),(917,1585336894333083677),(918,500916249433740747871160036878566971506754),(921,3449113),(923,3514649),(924,3547417),(925,3318043),(926,3350811),(928,3416349),(930,3514653),(931,3547421),(932,3468280650071825137689),(933,3547423),(935,3252517),(937,869298640253255708),(938,3252519),(940,3350823),(941,1769972931565568044),(942,131955757621360),(943,1783483730447679532),(944,14352044320389790793794),(945,1819512527466643500),(946,4685909879623765975069),(947,14499618272979467206722),(948,307041169708493860410606764060),(949,14942340130748496445506),(950,9408857406568660320428),(951,138546787024920),(953,1148550411231813822),(954,11252991316006586122306),(956,3416373),(957,3449141),(959,138550679904310),(960,846764701547470995),(961,231451358846998),(964,3547447),(965,67102393472023290447011975),(966,702630269400129597),(967,14093884491595690663998),(973,3547457),(974,3252549),(976,3006815),(977,3318085),(978,3318087),(981,65799361937179488462671738836804452414),(982,3023177),(983,3481929),(984,3514697),(986,3318109),(987,3318111),(988,14610298737421724516418),(989,1400689310483095607),(990,125358687854678),(992,1026900988382969977),(993,7932964730244871258176),(994,227055460081686),(995,12101573075742046683204),(997,1035933475532513344),(1001,1148550411634614491),(1002,1134987379439861884),(1004,2555846082063747991168796903096350),(1007,1143994578694602878),(1008,9445881516150320717996),(1013,3514721),(1014,2150175606465101724096830399414301),(1016,3416421),(1017,3383655),(1018,3449191),(1019,3481959),(1023,277331515939669825596911108140),(1025,4169428084752600719382),(1027,1441220604597739537),(1028,46525129951315658936051423037645537286),(1029,193520556818511),(1033,4503227309703474267309133080502280),(1035,3481969),(1039,9408884439714182652111),(1041,77078282337941882249027756),(1042,4464580496829645774873),(1046,1035913684323213340),(1047,125354795540508),(1049,3416445),(1050,4564054720894298257203219592708231),(1052,14130714927699797540944),(1053,7268863929193220677766),(1055,197370860912734),(1060,7464558159129905195981896342634576),(1061,1135039055815188585),(1062,9445872479810115239988),(1063,8437762201606905936544709327659030),(1066,968382234062151812),(1067,119860593524856),(1071,12617996332615759814681),(1072,7121262936861622845492),(1079,968389378672681031),(1081,72543150154257864512987270),(1084,548888),(1085,9408979020803646677149),(1091,32040297616812779986280454),(1097,1139542110049198132),(1099,1135012671898640540),(1102,77380144799411770892738717),(1103,824242854582845560),(1106,153933305790469),(1108,571992890830938134),(1113,1585335794821365789),(1115,36266631649398491095385318849015126654392035491844),(1118,111225344855152482161532945),(1121,631424986754742959876469121207),(1122,106115557081140),(1123,1012731970867714610003559235590),(1124,69521425950599287018021011),(1129,193520556802065),(1130,1616862092798517342),(1131,9335137992517186986129),(1132,999917328870719511),(1133,421967749342159459622661945971799740309508),(1135,38387859393784905019613209),(1136,262463237744553761984097697801),(1137,131957302001805),(1139,4685909891719199383574),(1140,4685909891719199383577),(1142,138554573168781),(1144,1139548160517324957),(1145,97868213100596),(1152,1153060609606262836),(1155,9335133494965008072892),(1160,11806488226453558583313),(1161,15301812311),(1162,1085494519158644788),(1163,572008833883758614),(1164,139101174472756),(1166,1153061707037786271),(1167,633902378470248625025047863484),(1168,4169401060404111065148),(1170,62870636581019528467644549),(1171,1148540514956050552),(1172,9408969986661927780404),(1173,131951932645510),(1175,140204713058533),(1176,125354929758238),(1179,68009752068149049088393352),(1181,21103644608692608973194863281422131204),(1187,140204713017569),(1188,1052357243690982083009507156015),(1194,7121127828872801714200),(1200,140754603188397),(1202,9445872513900076630220),(1203,572010482681241625),(1206,11007057972),(1207,2271773491464582780496249394085892),(1208,1080932088410931287),(1209,100616321048628),(1210,1148518522240204950),(1211,9408852901870192296095),(1212,1080982120351064196),(1214,80273342496888),(1217,104465886683271),(1218,1044961022799651021),(1221,14161658060),(1223,631421964108125508379063353534),(1228,9298023808193461977243),(1231,9408924967160811806772),(1238,500914421643819640010504582637496452988972),(1239,3800421121490753363990),(1243,633902378027315076080547979398),(1244,59847953106111429574983815),(1249,1139537163924217958),(1250,1950128462002315286),(1252,9445881522748464226476),(1254,140200551833772),(1256,14610298723676822274079),(1263,1441187618913443871),(1264,188023401332823),(1265,139105000063037),(1266,2892057),(1267,887312490618208308),(1268,123159664599136),(1269,1787965337627672585),(1270,1153060609606557748),(1271,3468379737509561810952),(1273,12618009843414641926169),(1274,3383639),(1275,3383607),(1276,88859811125189551979700247),(1277,154485544902678),(1278,279253415144636436),(1279,1071984270166614182),(1280,1261055728110739476),(1281,1720444884228038718),(1282,8892375604548789968948),(1283,126032730542820661523546117),(1284,122113314206249757130022941),(1285,3468379729265103708185),(1286,77380661434357069687218333),(1288,140754603188460),(1289,3383679),(1290,1139536064412590180),(1291,3568500366793346693032449944603238202729480198),(1292,69824827285535),(1293,67102725648525156399825031),(1294,106115691282591),(1295,631419546256508799318075302060),(1296,725145517147291678),(1297,140202430685341),(1298,53171412006152339592386521244270780445),(1299,1139543212379906212),(1300,1148548761762881695),(1301,1477237858623922246),(1302,122113314206249757130063927),(1303,140204712665140),(1304,8264708866751091703860),(1305,77077101530108795473338518),(1306,945862035157073972),(1307,3137889),(1308,4685981958111478136912),(1309,13209345994635333984324),(1310,226505905651792),(1311,176478126587984),(1312,1157494381789249600),(1313,31133566534276586880155679),(1314,1148518521434792086),(1315,1148518522240098454),(1316,3579091736498750930966),(1317,1000293939306801620495058313269),(1318,227055460081734),(1319,436900847076171846),(1320,66528037576798),(1321,2892097),(1322,29319919473864323361112112),(1323,436896997979709462),(1324,572010484359217183),(1325,53171695977222787670108087562583679029),(1326,1477237858758156356),(1327,1720444882952658999),(1328,4685968442362645954608),(1329,140204712927420),(1330,1400655222267109407),(1331,1148557009375502524),(1333,1139537709519003701),(1334,8523364151436311257238),(1335,911200342696349283335164002352),(1336,7121289985950399856799),(1337,4685909887870908629023),(1338,13208364209916567019527),(1339,84122639728692),(1340,1153060609002873020),(1341,1134989028707213364),(1342,103365100068916),(1343,2150098845719631841347876782391300),(1344,1144040757646008425),(1345,262470492037476332793191841836),(1346,106113879220276),(1347,968374537145360519),(1348,12617670708),(1349,15302066200),(1350,140754468184116),(1351,9445881489758954447001),(1352,118209782268051),(1354,1035911485299957784),(1355,104465886789779),(1356,109411407282228),(1357,1153060605445677230),(1358,4612194978515957301277),(1359,105015844151461),(1360,126457864577158),(1361,12986944727638283509791),(1362,34156213156237182209867824),(1363,567521729950777396),(1364,8892371100950639263949),(1365,4169401057655331938335),(1366,77077876509567861988524222),(1367,1441187619047645213),(1368,227059285286982),(1369,544992733879042096),(1370,34155733495845923638968337),(1371,1139532766213980314),(1372,14905446628856040898589),(1373,4685981958109330391088),(1374,2576128492272046993798201755557932),(1375,436900846740570134),(1376,1148557008100139191),(1377,115461875343412),(1378,572010484829126678),(1379,9445872482559699689625),(1380,103366039642164),(1381,1396185707835744294),(1382,572010485164466207),(1384,571992890830938150),(1385,345764107516461582118808967110381446242440),(1386,5152286701149998147341654684778638),(1387,1017933926738911410),(1388,864795044049289269),(1389,7464498730753579028238997021065296),(1390,80273342496893),(1391,572019281996005463),(1392,1441221704109391903),(1393,3449161),(1394,1477288986652958799),(1395,3837359667078345834504),(1396,1153061709319880926),(1397,262473514794756239832709087236),(1398,572008833883758630),(1400,226506979418206),(1401,1148557009173881015),(1402,100616455241780),(1403,544992731194376212),(1406,9335097462319832735908),(1407,139100905914525),(1408,194072325898302),(1409,572010484359241759),(1410,9408979020803646677044),(1411,16979828788),(1412,10537312308),(1413,1017933926738911415),(1414,569517103203430547493825347719),(1415,3514711),(1416,2810167),(1417,1441214007528095761),(1418,436899197472710678),(1419,67103315912816914783772817),(1420,194068164886588),(1421,3579091739246523301948),(1422,193521630584924),(1423,9445818464106941382829),(1424,792366253381403565750231441430),(1425,1153027619291390109),(1426,153941761531912),(1427,77077212197062438848536726),(1428,381133864561195213698560981336115002925074),(1429,1148524020133584948),(1430,869298644213637172),(1431,544992736026787920),(1432,4685968444013859799102),(1433,3837359667078345818120),(1434,9408623198495705374772),(1435,572023680713629727),(1436,12101573076292473503812),(1437,34155991763765507916161063),(1438,1031427681043161140),(1439,34156213174255431157792848),(1440,34156139369260889183625233),(1441,3456759796463128546016421143241575382460186628),(1444,38386973864497126689980463),(1445,1153061708313092311),(1446,4685909895568496771103),(1447,572010484359159839),(1448,4169256928720676110353),(1450,436899743067701265),(1451,3579082725447514095624),(1452,9335097462319832473764),(1453,4464580493529835577361),(1454,3568500366793346693032449944603238202729447430),(1455,463918594066161684),(1456,1044961022799282285),(1457,2398355985746165399560),(1458,2398346971949840908308),(1459,2398355979149095649300),(1460,11437274089914821238809),(1461,4685968444011242053657),(1462,3568500366793346693032449944603238202729488390),(1463,5192923314230155959449807045705781),(1464,193522435891277),(1465,1044961022799282309),(1466,9408965508355497320607),(1467,1139543209829204127),(1468,3837283093786361249800),(1469,77078356079842593428635700),(1470,12102009949646054219855),(1472,783716505653289012),(1473,137454121574547),(1474,100615985537171),(1475,4169432573504190054417),(1476,980554901272097694701622673437),(1477,4169401060404111065105),(1479,62870046267194771252543621),(1480,594278926303732231058777817224),(1481,1126020317795803295),(1482,8080520668986331078804),(1483,9335097462319832473652),(1484,11806425149670295044113),(1485,1441220604597764125),(1486,9371914350785645805694),(1488,1261037034668236817),(1489,9335137994716478775348),(1490,12101573076290661130248),(1491,62870636662092569238446216),(1492,1720444884228038750),(1493,1153060604506112052),(1494,1144019871287582878),(1495,1044962122512515238),(1496,963857191877664901),(1497,6936754982421794029713),(1498,2576128491667288936085707345477676),(1499,968374535333118072),(1500,3579082725447514112020),(1501,1139548160853401788),(1502,118211258589317),(1503,9408979013652660330548),(1504,314470321470415540720478142508),(1505,1153060609002537133),(1506,153934245339143),(1507,8449613206687204286623),(1508,7748727289405614060789395989651518),(1509,103366039478324),(1510,66528037576796),(1511,38387564200843729392771080),(1512,5756068781163868618805),(1513,14093884489946221633567),(1514,8892375604550803234868),(1515,77077913376038260135559344),(1516,9445872482560169468049),(1518,70126146921143557438939268),(1519,1148524020133937318),(1520,76470978332270053733671060),(1521,29319845718411576177057817),(1522,1044962122310688903),(1523,42207877518690417524345286283314208908),(1524,51509653805871586026788609554301108228),(1525,8560320698771720708229),(1526,137999716352052),(1527,12101573076290526912520),(1528,116009483796532),(1529,77076658808251026444042385),(1530,25233924199),(1531,13208364209916567281702),(1532,1139543209829449888),(1533,138546787385430),(1535,15791480342336852787280),(1536,1135024766794563705),(1537,2398355982999265452054),(1539,38387564200843729392836625),(1540,34155991633139125805260808),(1541,8191178623676855869590),(1542,262473513872351470606270898180),(1543,7464553207366021465375787568341009),(1544,8855301943827497287845),(1545,34156213156237182209867793),(1546,9445746381770133438623),(1547,139101174472878),(1550,14942159953224739758086),(1553,38387453493357689371549721),(1557,1130533264211607716),(1562,9408979025751919280321),(1563,138553766936697),(1564,16913301625),(1565,1148557008570015937),(1569,139104999022653),(1570,1585336894332993567),(1571,139104395731118),(1572,1148557009375387855),(1575,12101573076292473487368),(1577,1153061709319749822),(1579,14647012062339038109700),(1580,1720444883154198590),(1582,139104060145843),(1583,1585320401323122719),(1585,1139531116677685405),(1590,1396149973036507155),(1592,968380035039117471),(1595,108313439338637),(1596,9335137996365679403184),(1600,725166955476254736),(1601,4464580475937112907807),(1602,812187197062890234389511913540),(1605,1004420928095117432),(1607,13208440776058035019846),(1611,1148550411634647206),(1614,1585329197751697485),(1617,1396149973036556313),(1619,15975303740284385574934),(1622,968361341193584760),(1623,210015244132399),(1631,9298127387684947132540),(1632,1396146124343336982),(1633,59243416400319521383055493),(1635,13209454081026391023695),(1639,1396149423549374502),(1641,1585336894333091871),(1643,168797668150216573936684183442075429158916),(1644,1144046262788145329),(1645,140754468438195),(1652,544992731194359816),(1653,14430011540),(1655,1441221708136063035),(1656,19949194611138482535448580),(1657,108312969494662),(1658,1441220604597854239),(1659,12101532540045589946385),(1662,14429618245),(1667,7932955736241568268447),(1668,8191322758106854899847),(1669,1720444883154100286),(1670,1396146123605008409),(1674,8892371093253319286929),(1675,140204713058492),(1680,9445602263833748308143),(1681,3837359668177857445896),(1682,238048629997628),(1683,122060220711062),(1684,1589888870592487432),(1685,64983600163954495997550600),(1687,2398355985746165415956),(1689,1139540459775164573),(1690,227053312335894),(1691,1148550411030372524),(1692,3837283092686849622024),(1693,8781690634858913194150),(1695,62870046294216368882516103),(1697,119860592836685),(1699,125908712800453),(1700,1261055726500126740),(1705,1477288986652753928),(1707,80273342496821),(1709,122408425186410819356295234),(1710,119688342092277903713206338),(1711,4685936917165254303791),(1712,1080987069898653895),(1714,999917328870326343),(1716,3579091732646768836616),(1719,292768064666525718),(1721,1860056469454905366),(1722,4685864843627626627097),(1723,77380661420845722727334094),(1724,77380661434356521609445582),(1725,7564011834922329342097),(1726,1153061709319905485),(1730,53198639737299335484866695),(1732,12987985065750416711748),(1735,1396151622303997977),(1736,130307430326404),(1738,1396172513696210991),(1742,9445872482559699771552),(1745,1585320400517718047),(1747,3468379728164115685401),(1751,15235317908),(1752,193520556818449),(1756,9408979015306290380975),(1761,1139548160853377249),(1762,116011228913830),(1765,1153060609606951141),(1767,31435871731111196889497625),(1771,125356540370998),(1773,227056064118871),(1774,111225344855152483302383633),(1775,4169428084752130498582),(1776,196820165517391),(1777,34156213156237184021954608),(1779,1585329197751574557),(1780,1139548160047677613),(1785,1585320400987488287),(1786,1085497268072390820),(1791,38387195238940657437827097),(1793,140204712665245),(1794,13577600837514064396392),(1796,9445881505702342967468),(1797,1720444884026351671),(1801,227054990180374),(1808,1035927981732978822),(1809,1540278906014588953),(1810,9408924972660920205478),(1812,1126026915805282482),(1818,1396185707835744278),(1819,1441187618577842207),(1826,77380661294707545067479190),(1830,13577312605488242237457),(1831,25233924209),(1832,1135039063399170237),(1833,2695489),(1834,131956831363177),(1836,391851652166107156),(1837,15680241429891399680048),(1838,1720444884026400823),(1840,10201342039),(1841,4685968444013859700798),(1843,9445881521099398504670),(1844,38386973864503722820165663),(1845,1396163717401862169),(1851,9445881514501254660255),(1852,391848905736118303),(1854,1540287703248216083),(1856,262473513872351464558487134212),(1857,72845344589573134576918664),(1858,1396185707164459033),(1859,1080994217999245484),(1860,8523395679382683246727),(1861,9335137996365948010660),(1862,153933305790481),(1863,193520556818509),(1869,131957436235919),(1870,1860034479222349855),(1871,8191322758109539254407),(1873,5866753748655930482824),(1875,13208337187765825708079),(1876,1860056470931382303),(1877,79172890468361),(1878,4169432588352093732872),(1880,1612349146718330967),(1882,572004985794191385),(1883,126459139006569),(1886,139653278580857),(1887,4058752127205888016406),(1889,326710787595978910934708934924408722735250),(1890,906265805156997957200971833399),(1892,8053768216),(1895,13577312605488242360365),(1896,572010483352567839),(1898,30830043577577798159613956),(1901,15301845112),(1902,16913301624),(1904,131956697145449),(1906,9408965504507206557855),(1907,8781695141205171814550),(1909,16912416821),(1910,15301804085),(1912,13577312605488242499632),(1913,1008926177124515936),(1915,12101532540046865457220),(1916,125354527105048),(1917,122113314269304002955452476),(1918,1067448230181314708),(1922,8560329705974398263431),(1923,119687567288493311217205314),(1927,292766964819157014),(1929,14905541226988472623148),(1930,1441221704109490231),(1934,11806335077677747380245),(1935,1071984270166999175),(1944,1071984270166999111),(1945,1540282755446136851),(1947,11807060187454525374495),(1948,14905446628856175190060),(1949,1139537712270786680),(1952,4685981958111478022175),(1953,238048428613670),(1955,1860056472676524126),(1956,4169256927621164466193),(1963,15089914069593136472110),(1964,20771337592410081520240230993746149422),(1965,2535563670948496279326200072478766),(1968,111225344864159682288812109),(1970,100616454529047),(1971,20856405592772658119983110),(1973,1720444883556900943),(1974,20856405592772658254225414),(1976,2271793298505211346584496205070345),(1977,15089828501747556081668),(1978,7268863929742976516229),(1987,1085493419445690537),(1988,9445881505702342811801),(1993,77076548078255234622922872),(1994,140200551743647),(1995,14905446628856040955950),(1998,188022327271431),(2005,53199193144132843315757192),(2006,3210026233039891406868),(2014,105015642783903),(2015,76473782246383603732947092),(2023,106115691372716),(2026,1324114369768120326),(2029,5192923328738667769889108981350545),(2030,1842028325774876678),(2037,9445881516149313994911),(2047,824246153117728888),(2048,76775645027646455489609894),(2049,34156213156237184156172336),(2050,1927610467087081566),(2053,716156463525953656),(2054,8892375605650314879142),(2055,1013429776952729720),(2056,1013432525396369528),(2057,633898146676441614016524451974),(2060,1148540514217484408),(2061,752181411314696312),(2063,193520556679197),(2064,1153060608197116061),(2065,7121298999746992775313),(2074,13614206090334710210577),(2079,1148555357825917087),(2081,626473226597592412882832957588),(2083,1148541615004549240),(2087,9408915964910768808070),(2088,5172633491494854327299237135769750),(2089,170435509936150),(2090,1585329197751697425),(2094,9445602257236141539471),(2096,1441214007528112145),(2098,102266461036689),(2099,4169401061503622692881),(2101,1441214007528095789),(2106,596757225156310956348273844374),(2107,11363464594521126412293),(2112,117661570228367),(2117,837764099362381959),(2118,131956697137257),(2123,8264713368152836989015),(2124,8560329707621518287023),(2125,869295345343234214),(2130,140754468757692),(2131,1153060609002422429),(2134,72845455265533977341075592),(2138,9408979020801432281245),(2140,76473819441645366543835308),(2141,67102135271650004401569934),(2143,433311053604868139712348897324),(2150,122113314206249757130080309),(2152,9408884439714383716527),(2157,1612349146651205719),(2160,153933305774097),(2161,9408915957763271942264),(2162,1130507972356915350),(2169,77379554427030319830114424),(2171,15089945617330784911409),(2182,33551454927356013437829124),(2184,140204712976577),(2194,67103020796430335752716433),(2196,512564606734553706001419346056),(2197,1139536614974398628),(2199,15033630807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2717196 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a1c361834d03c5 0x8cc83282f30d4e 0x129c07484f7083a 0x2b45c780c7094a) (w 0x2ada074c07103e2 0x137c5c781d503b6 0x7c427b841b0016 0x96c2e58656827f)) (q (w 0xf8460880bd04c6 0xcc47ce8fd4817b 0x842d689f713ea 0xc945148c030cae) (w 0x1b0c37e8397053a 0x2f4068848508ce 0x106c01c89d307c2 0x25ec23a876b0eae))) (q (q (w 0x108c4568b15138e 0x14dc55f40219346 0x1a24346898b0042 0x224074843d027e) (w 0x2dc07189d30992 0x1c428a89a300d6 0x402c091801b03e2 0x5144a084f90286)) (q (w 0x8646a8c8e8037 0x1ea035c0770465 0x2262e880719e0a 0x2de09683b513f9) (w 0x1ec039806d12f9 0x47205ec2d5018e 0x6c4c940e38236 0x89403d401b828e)))) (q (q (q (w 0x16547c3807a81d3 0x4fe34a888a823b 0x1ea0a3c5ef00f5 0x76e1ad81d5967a) (w 0x1020f1c24b00f5 0x10622b844f0032 0x172a112c70b0e99 0x1ea119c5c9209e)) (q (w 0x11c09e407780ee 0x19c62b8b888497 0x1fac0b58165203e 0x10046e5425b8e6e) (w 0x58c22d893284bf 0xafe3028b3e851f 0xcba199c8390d99 0x133445e42138426))) (q (q (w 0x1ef412f807a869b 0x5c403d425f8de2 0xd462f6807a82e3 0x1ea1a9c1f12249) (w 0x89c03d415d82ba 0x9c6138807a844f 0x1ea110c22100f5 0x93403d406f80de)) (q (w 0x8a6114807a849b 0xc0a1e4c68f0641 0x40e08184018356 0x1ea17cc6f305f1) (w 0x91c03d426784ce 0x25f4805878a848f 0x115e11083be8893 0x233445685311599))))) (q (q (q (q (w 0x14540ae44679282 0x11a6596807a82bb 0xc7a136c26d00f5 0x159c779446b9532) (w 0x3fc4e9449b8ada 0x17944de449d93b6 0xaec5d944ab8bb6 0x1386219829889a7)) (q (w 0x13b61848a8700f5 0x1ea27fc53d00f5 0x9c45042498492 0x14f611083828a03) (w 0x24ca2a8cba30f81 0x15ac14c4557804e 0x30ac36145618aca 0x7e60fc89768ae3))) (q (q (w 0x1ea135c26b00f5 0xbdc4be840d0aa2 0x25522a8cd570faa 0xc4c1de457d82ba) (w 0xef63568b928627 0x11b224dc55d0935 0x1184554446d8dd6 0x9560fb82548abb)) (q (w 0x426a2ddc6a31869 0x13bc46445bf8612 0xc1e2fd830689df 0x10122e2c5f90ffd) (w 0x7ac23144058c72 0x2be057883488c7 0x281a175c2cd05d5 0x133c55a45c981f6)))) (q (q (q (w 0xace1598b3a899f 0x1ea2edc1eb0d55 0xbcc03d42f185e2 0xbd617a807a85e7) (w 0x1ea111c22300f5 0xbfc03d42fd85fa 0x17ae2f5807a85ff 0x1ea180c30100f5)) (q (w 0xb9c03d42e985d2 0x98e131807a85cf 0x1ea130c26100f5 0x1cc03d407580ea) (w 0x1b6036807a80e7 0x1ea121c24300f5 0x8ac03d4245848a 0x996132807a8457))) (q (q (w 0x1ea12ec25d00f5 0x9bc03d426984d2 0x9be2938c5e80f7 0x169a2f6c56f1a4d) (w 0x2b742a845ef8452 0x17e61848ac88aa3 0x171a309c1470bdd 0x103417b86430812)) (q (w 0x102617b83510fbe 0x9aa206ccaf0151 0xd62333c2f501d2 0x1cc06843598e0a) (w 0x2ab2338c08705e6 0x19fa344c3d90ca2 0x1524734468d828e 0x1ab631b85b68d57)))))) (q (q (q (q (q (w 0x1bbe17a82e90505 0x29fa382c03f14f1 0xcc6198832d008e 0x1c2e4c9842710bd) (w 0x2f7a38ac6e51419 0x10642d5474d83c6 0x1a64114478b8c2e 0x1bdc34247bf8f16)) (q (w 0x17443df47c185fe 0x1d7628885e50eba 0x169c30f8eeb0451 0x17442ca85a30f7f) (w 0x79a3eac75d0832 0x3742c482d1059e 0x2f4433f86850cb6 0x23418085ff0242))) (q (q (w 0x352487088cd10ca 0xda418c877d0e6e 0x135c445846112b2 0x27643e0812181da) (w 0xd3c3438daf1b86 0x123c10a822b0452 0x274c26b878b0c2e 0x1d744c987d50956)) (q (w 0x144423284610ba2 0x1a12167c5150832 0x162617f86f7028e 0x3ac44ed862b0db9) (w 0x1af477545ff8c4a 0x1bd477546bd8d0e 0x21947558ba48dbb 0xd3c36e86bc8deb)))) (q (q (q (w 0x1bde246846508c2 0x2de235ec48d0d79 0x1d764328eab099a 0x164c1fe83bf0af1) (w 0x2334097875d0412 0x16a413180e9182a 0xb3c23284610d7a 0x26f421385151116)) (q (w 0x274c20c85111326 0x1bdc24684870b12 0x187c77542638dba 0x106426c848f091b) (w 0x1116213844489b3 0x4d411b833f1281 0x18b436585bd0246 0x39122bcc9bd084e))) (q (q (w 0x161c2bc89db1562 0x2874246848f0b1e 0x15ec2228a21119a 0x13341f089bd084e) (w 0x18944ed448d8fe6 0x30ac2c785871aee 0x123431180e9091e 0x197437a87a90fe6)) (q (w 0x21944de842708c2 0x185c2c4448d9d56 0x1b449b458989ae 0x8f404b897d014e) (w 0xf3446283850216 0x1a3c218844b00a6 0x123c13182290b52 0x14c2ff40978832))))) (q (q (q (q (w 0x1fcc2d48c2b0d1e 0x1bd424687a90452 0x25c2c7900f090e 0x145444582cf08ca) (w 0x14444c989bd084e 0x14e2c489d30832 0x28740fc857913b5 0x1ea43f98445119a)) (q (w 0x219475586f5099a 0x13da04bc9bd084e 0x1b42a884eb0216 0xbf426c80d100e6) (w 0x23b431180970412 0x274c02984850c3e 0x14444c982cf0b12 0x14e28a888b0832))) (q (q (w 0x276204bc54d0ec5 0x8ac1148dc30242 0x16ac3438daf042a 0x185c0a3848f069e) (w 0x1454232846109ae 0x14c20c85111326 0xb641a388088243 0xfb41f3813305ba)) (q (w 0x22b473e81650336 0x27d439b87450f26 0x1ddc3be8779011a 0x271c5c3831910ca) (w 0x204213888b12f6 0x1bd47298b128337 0x22b404681f990ca 0x8a41b4819b01ee)))) (q (q (q (w 0x66e213888b042a 0x39f40b28a0106b1 0x1e544fa87f30e66 0x2502104c4270f22) (w 0x1a3c09181350676 0x8241f3839b1cb2 0x25ec085897d0076 0x1a741b780ed084e)) (q (w 0x2e1c432808d115a 0x16a46d780ed005e 0x145444582cf0336 0x25644c989bd084e) (w 0x1064288812113a6 0x2332017c9d900a6 0x4bc3cd87250186 0xb7c5bc87b30246))) (q (q (w 0x403c4328eab0dea 0x30e25c85910b0e 0x5ac39887410339 0x3ef407a81e102ea) (w 0x23404781f7115a 0x3dcc4f58bcf10ca 0x14dc04081230252 0x153c2a5845f0f72)) (q (w 0x233423a897b138e 0x2064458adf0aa6 0x1e4477d827303b5 0x1f3c29980811c26) (w 0x152c4a0876b0ec2 0x276c18d8adf0a9e 0x123c01786b1128e 0x25ec4e3857b08ea))))))) (q (q (q (q (q (q (w 0x256409089d30186 0x222c4de842700a6 0x106428889930a2a 0x2ed2017c465059e) (w 0x9d2040cadf19de 0x1a740ea4097812e 0x217a061c3430732 0x25040618275012e)) (q (w 0xb7416c808107a2 0x1e6c4fa8b9b07ce 0x25ec4e388371062 0x2564456836f084e) (w 0x7544a0408193b2 0xd0c1ce869d0732 0x7204bc9d912b2 0x12f43d186650f5a))) (q (q (w 0x25c541876307e6 0x2e6c1f382dd05b2 0xdbc4bd89c70b32 0x25e4ec8959115a) (w 0x11da061c62f0301 0x1e744f5816b01ea 0x205c73e80c30f72 0x1e5c4fa8ae30e66)) (q (w 0x166404b87910f2a 0x22b4213897b138e 0xdbc04086b70a56 0x2064ec8959115a) (w 0x8a45848bf109ed 0x145444580810d3a 0x188c4ec85111326 0x11d401786050c3e)))) (q (q (q (w 0x4844e989bd059e 0xce2017c0530832 0x1efc1a740538492 0x11942ca84610bd6) (w 0x1692017c419005e 0x2232040c5950bd6 0x1a3c5e44097804e 0x48c19f833d0736)) (q (w 0x284c4fa81e30f8a 0x9240ab833e8243 0x66e1b283e48303 0x187c57e80e91a65) (w 0x76e22d8874833b 0x5260a481410aa1 0x25ca104c2d504cd 0x8ac5b94263844e))) (q (q (w 0x43a13ac5eb0b2a 0x4b4109410f878a 0x89c1914213876a 0xc0474141138226) (w 0x9c4710826c859f 0xcf41db807a86b3 0x90c1414369867e 0x25d44e6830f067e)) (q (w 0xf4617a8270876f 0x2914188824912f9 0x422c4be43e5948e 0x7840f2817902f6) (w 0x1066114897282f7 0x27a2222c2290711 0x1ea243c9a309f2 0x1542246c1e306a2))))) (q (q (q (q (w 0x1bc03a82650206 0x123e085855084cb 0x22c25ec06d1b09 0x2e14331897d05e6) (w 0xda413644d983d6 0xeac31c86cc86d3 0x14ae73e89ea8757 0x2b1a299c5dd1335)) (q (w 0x26dc19c454d85fe 0x15e61e283091656 0x9c22c3c43f1a4d 0x91402682830442) (w 0x1646027826a8b13 0x115e1fb84570645 0x164e48c8cdb05d9 0x17fe1a882472019))) (q (q (w 0x16ec2b281871421 0x14241db41879876 0xc52284cac1046a 0x2844360848906f6) (w 0xc563518a2f12ca 0x2c00780110aa1 0x3e5e187e08017 0x460a382290b55)) (q (w 0x19ea1bdcd470c2e 0x2c7c41145ab8bd2 0x9a22ddc64317ae 0xbcc15345e98b12) (w 0x169230bc0e90116 0x355a311c62101d2 0x9c2331c06f00ea 0x2aba33dc29b053e)))) (q (q (q (w 0x198a35ec2871d02 0x89c18146cb8622 0x92403682668d9b 0x1bde38690cc8dbb) (w 0x108451547458482 0x14f61bf853c8ebb 0x1b023dfc487130d 0x117a1d8c6a30762)) (q (w 0x87e10f87c1a1ee 0xa423eacf5708bd 0x8a42f842918512 0x1bda3eec26700f6) (w 0x1f7e194800318da 0x11fc54184990b6d 0x1b8c31586651d9e 0xc1cd839d0746))) (q (q (w 0x1f8628d85370652 0x17562ea8a330015 0x1b8a3ffc28711b5 0x1a1c0648f950cde) (w 0x15bc2f78011140a 0x1d42a840c9828e 0xc9c17485e904e2 0x40c0a380d71702)) (q (w 0x12ec55140d78452 0x1dcc48e800a8cdf 0x2b400547738dd6 0x10ac11d83049013) (w 0xbc411e8b34860b 0x10ae1e581ed07ea 0x22322bcc4690af1 0x1945f741db83b6)))))) (q (q (q (q (q (w 0x14b435a89ac80cb 0x1bb42bc45278a4e 0x12fe25f8da28af3 0x42d40058565001d) (w 0x3e3728c490e2a 0xcb4179823704cd 0x185a35ac39b1f2a 0x90c1cb46178c42)) (q (w 0x27344bc83391796 0x1c56184853d12ea 0x24021e8c22107a1 0x3ac133480d8d46) (w 0x1ba448f4337866e 0x208e17e90229033 0x822215c3850855 0x121426f4209846e))) (q (q (w 0x22c06884a9054e 0x1232242c2f3054f 0x5041e786630dde 0x78c4ff8ee70672) (w 0x1db20a0c64306a2 0x138c6e2868f046a 0x1ba41e281e30e9a 0xf3e2f28888878b)) (q (w 0x2a246c6511e3d 0x31243728d7d1696 0x1d3618582ec89c7 0xd44174824700f5) (w 0x1b40a989b880f7 0x1f02418c439049a 0xe7c28d85470a5a 0xa045288b2f1566)))) (q (q (q (w 0xda241ac4c90bca 0x2ebc119804f00ae 0x15e0f185950bd6 0x127c32087a10aa9) (w 0x46608c87268467 0xf6405582e705a5 0x285a169c651048e 0x39423d0c75f18ae)) (q (w 0x19dc33248398912 0x19de35186050c42 0x251a1f9c3f30ab1 0x1a4c14145598c3e) (w 0x8dc269870890bf 0x134e347830b1a1a 0x2b5a116c2bb0459 0x1b9c40642bb8616))) (q (q (w 0x14b62968c9c901b 0x21c64e68f951171 0xe5a440c15d1101 0x192e53384e30c96) (w 0x2a440c881129d 0x190c37587d30b56 0x1f4e34a876e8b57 0x1ffe6ca87ff02c9)) (q (w 0x118c44ac1531d3d 0x1a8c273903f15fe 0x335c3158f60916b 0x1ac41cd84370dc6) (w 0x10de29b851b0d46 0xa84287875d0f71 0x154693475d8246 0x10842ce822f04d6))))) (q (q (q (q (w 0x3a1c2cf85a101a6 0x335c67580051456 0x1d740b280ed1e3a 0x199431586e307b6) (w 0xd6c16a89070c0a 0x6a421b828107d6 0x1a8c35880031172 0x1e6c28d84f9075e)) (q (w 0x1fac3d8882b0e72 0x17441388171052 0x14dc2fe806700c2 0x24b472784e714a2) (w 0x167649a893f0992 0x199423f8de10fb1 0x395400185a18c56 0x375a3aec51b0992))) (q (q (w 0x1b8c438837f1bd2 0x205c2ce81bb0eba 0x208441385370fe6 0x21d47278bcd14a2) (w 0x24fc49a83af1272 0x395428984f90d8e 0x333a438c6990d46 0x1da41ba8a2b0b6a)) (q (w 0x1814061866505de 0xfac1ad82d9120e 0x146c3f082810362 0x1a8c3588a51165e) (w 0x1fcc41587890f36 0x20a43f587b11042 0x13243508827102e 0x1f8644488830187)))) (q (q (q (w 0x1d7c3aa8c5709e1 0xe8c371862b1d9e 0x1d8a3aac39b073a 0x6c438682d917d2) (w 0x1d54636828107d6 0x30c2fe806100ce 0x1e6c35184e70992 0x209c40b882b0f12)) (q (w 0x195414c47558d42 0x176c51186c30912 0x1a8c3908b0906fa 0x407c66387d8917b) (w 0x1a443188bd1156 0x160c59785fd0a36 0xc27384f90d8e 0x20a43f588210fe6))) (q (q (w 0x1a844138817052a 0x232646589bb1caa 0x349a45bc8b70f71 0x111e2108447164a) (w 0x1b8c31588c90b6e 0x1fcc39c86a30736 0x1e246c789bb1042 0x232672a86a11056)) (q (w 0x3d9a46ac0691ee1 0x23546748453063a 0x48c098850f0842 0xfac0d88ea7065e) (w 0x26ec4648c6d0502 0xc27387e10eaa 0x1e6c37f88710d32 0x20843f9882b0f12)))))))) (q (q (q (q (q (q (q (w 0x205c14a88290f62 0x395428986a1104e 0x198633085b68fc3 0x23264448d8f1195) (w 0x14dc2b785830992 0x1e2437f88710fc2 0x1a8441487eb1056 0x228a3f0ce550a26)) (q (w 0x18ac45e8ecf0f42 0xe6c1ce83a30dc6 0x15bc4d0899d0d46 0x22d46a38b7a8f43) (w 0x1c845848a2303d6 0x1c3416c863f1146 0x216c3d08c6d07d6 0x17f4034806100ce))) (q (q (w 0x1ce43c4879b09ce 0x267441388171056 0x285a3d0c56f1342 0x29d42de88a30656) (w 0xe8c371862b117a 0x26844ce86a30736 0x19841f545bd8ade 0x1334223885b0b7a)) (q (w 0x20843f987390f42 0x363c460856f1342 0x1a84415879b0f12 0x1f844cd887f088f) (w 0x1a6472a85130006 0x122dec6ff10e2 0x10dc66b8c6d203e 0x1ac409681a902ca)))) (q (q (q (w 0x10de58e851b0992 0x29bc3b88ea705c1 0x31b41cb828513d6 0x1b8c1cd83d91f2a) (w 0x19c21b88bb0eba 0x14dc2fe806900c2 0x13e43638a51163a 0x1a64351800309ce)) (q (w 0x25444a986ff10e2 0x1e244a689570992 0x20843f9882b0e72 0x209c40b88290fd6) (w 0x144c2de88770d42 0x1a6406142e19caa 0x209c40b82950006 0x220c4448e550d42))) (q (q (w 0x1c82061c51310ea 0xbda2decd89081e 0x1c42330c06d00e6 0x149a061c5130186) (w 0x1f6441a8cf50522 0x1a64390840f1b12 0x250c5b885311132 0x13e4363893910e2)) (q (w 0x1ec4415879b0006 0x205c14a88290fd6 0x29445e6851b104e 0x1c4672a86a10992) (w 0x14c43ec85bd1121 0x1ec427c88cf16e2 0x1b822dec51b0fd6 0x146c363839b0b42))))) (q (q (q (q (w 0x116429a45a18a6e 0x1d7c31f855506c2 0x1c3416c87d10fb6 0xa041f581b113d6) (w 0x294428d86c718da 0x1e6c6c7806700c2 0xd86350882b0f12 0xd842d08695137d)) (q (w 0x1c446c786990eaa 0x132452885370bfa 0xc27384f9179a 0x1fcc415878905c2) (w 0x209c40b82951042 0xd860618e550d42 0x12042d0cea71571 0x31b414083eb14ea))) (q (q (w 0x2a341cd862b1156 0x1e243cd8c5315d2 0x20843f9882b0e72 0x15bc34c818b0d42) (w 0xd844dd893f1192 0x1e2417080030186 0x209c40b82951056 0x30e72a85130d42)) (q (w 0xc34c844707e1 0x144c43f89351336 0x1212061c0c31caa 0xf647ca83870442) (w 0x14dc16580e086c3 0x25344ab82e114a2 0x359451540c38186 0x64408d876912f2)))) (q (q (q (w 0x13e419483af09ce 0xe1e34c871485c3 0x25e43028e051249 0x77c28788f10cc2) (w 0x1a8c27384ad0caa 0xb1406541df8c56 0xa6432b8661011a 0x77e74d81df09de)) (q (w 0xe4a223c3870185 0xc242768e0914f6 0x30c22386ff0d32 0x87e67a821e8727) (w 0xe4c1c385df0315 0x4943a243938186 0x30c1c383f0888f 0x110c3e940c38726))) (q (q (w 0x154404684bc870f 0xe1a1c9c0e30016 0x3221c3c0c30d32 0x5c45b4485883a) (w 0x1dac0ba85811572 0x22bc80f85250fb2 0x1b1c28c86a91446 0x1ce44e584e709f2)) (q (w 0x148c1cc45df919e 0x1a342a8861914fa 0x192444a84d51452 0x219c18085df0016) (w 0x10743c5840f19ee 0x331c11481470192 0x233c61c8d950db2 0x1fcc3d887eb1b1e)))))) (q (q (q (q (q (w 0x20ac41088290f12 0xb0c4df89430d42 0x110c34c800309ce 0x143a1c3c3870186) (w 0x9aa2efc27b00aa 0x12c370c229028e 0x1c4621a850f00aa 0xe1a3a2c1eb0725)) (q (w 0x110c1f843878d2a 0x25e21c3c0c3070e 0x1a643e944ff89fe 0x30e28880c28ebb) (w 0x162a3b8c6e91af1 0xefe178823d077e 0x10fc13d804f0fb9 0x177c02587dc84f7))) (q (q (w 0x59a2c5c27b0a1e 0xb5417e8ef100fe 0x154028804b0fba 0x395427384350a1e) (w 0x15634a857c80a3 0x59e36380c30d32 0xc242348bcb021d 0x178c50d843e821f)) (q (w 0x15f61158606886b 0x143f58de719ad 0xc1428d85470032 0x2bdc06988290bfa) (w 0x5643508a51165e 0x26fc4e5850f025a 0xefc13d858b1286 0x57c72a84e70ee2)))) (q (q (q (w 0x132400180c30d32 0x1b1c430415982ce 0x279c80f8752860b 0x2a9c675805119ae) (w 0x643f5881700c2 0x209c2fe851b01da 0x29445978af71052 0x1244182812d0d42)) (q (w 0x395427386c702b2 0x1a6428883e102ce 0x6626480030186 0x233a028c6e90595) (w 0x14428889a50032 0x96200cc6950186 0x162c5c887dd0156 0x219c24882fd03ea))) (q (q (w 0x14bc02e80690fb2 0x294459785fd0a36 0x272c45784c90d42 0x139c36384f9134a) (w 0x14428881671caa 0x6421581bb0006 0x2ce200cc0c30d32 0x5662108a9919fa)) (q (w 0x1440c586950031 0x660618699021e 0x14614c861f069d 0x1a8c7148355156e) (w 0x42467540c38b2a 0x10e459c8551081e 0x139c4bc850f0842 0x10e418885508213))))) (q (q (q (q (w 0x78c4bc850f0682 0x203c0228fdc82cf 0xc1c3208345199e 0xb6448386050cca) (w 0x38dc0d4835b0522 0x132443b886d1906 0x20ac3c4879b10fe 0x209c40b88290fd6)) (q (w 0x1f62148c8891c9e 0x379c207851b14ba 0x21ac6758a51165e 0x1a24744811907a6) (w 0x303c42282910376 0x209c3d887eb102e 0x21dc2648e4f1052 0x21fc444888510ea))) (q (q (w 0x1b1c27c86a30a26 0x1a6400c85ad09ce 0x15434c87d30006 0x167202ac6990d8e) (w 0x1a6458e82950eaa 0x205c41487eb0006 0x46602a86a1104e 0x1e2449a8d8f1181)) (q (w 0x1a8441581190523 0x232449f411980aa 0x1e240af8119060b 0x46602a86a11056) (w 0x19b433282d90465 0x8ce58e8a510992 0x15cc53e82210505 0x72c06543458216)))) (q (q (q (w 0x1fac11941cb8ce2 0x1a8441388171052 0xd541a6885a86ab 0xd563508827102e) (w 0xd544318cf71341 0x137c14d85250396 0xb42078e870532 0x9d4561841b0066)) (q (w 0x241c30283450812 0x6ec3448e89072e 0x139c36384f90232 0x1ec434c80190b5a) (w 0x1a8c02a86a11052 0x2944030843686ab 0x1e2409688a502d2 0x20a43f5882b0e72))) (q (q (w 0xefe3508827102e 0xb5426f81cf10a5 0x106c019802d1d1a 0x1024091866d1586) (w 0x241c1a2850f0c0a 0x1a24744839702b2 0x253426483bf1176 0xd54496895712a6)) (q (w 0x1a6400c84e70d8e 0x1ec441587390006 0x1a8441388171052 0x14b410f403380aa) (w 0x16f46c784bf1286 0x1b1c58e8a510a36 0x20ac3c4879b0006 0xc1435088290fd6))))))) (q (q (q (q (q (q (w 0x1e240af8291052a 0x1a8441388171056 0x103c5618408839f 0x1f642878a5d029a) (w 0x8cc28d847f02b2 0x1b1c27c8b1d14a2 0x1fac3d886990b5a 0x139c74481bb1052)) (q (w 0x1a844138817052a 0x2db450b41598032 0xc0ac83f0843f 0x62c02a8699039e) (w 0x31a019c03301c2 0x1fc039808705e6 0x3e540a684b70812 0x1b1c44a81d103b2))) (q (q (w 0x31e219850f0c9e 0x15434c8119039d 0xcc3278aad018e 0x256a070c4e70032) (w 0x254c4a68695077e 0x38445d892d12ae 0xcc3278aad018e 0xc34c801909ce)) (q (w 0x7fc269403380aa 0x10843a988af0642 0x335c4338a2b203e 0x229428d806101da) (w 0x2cbc2fe81651d1a 0x4b434a84bf14a2 0x1e24888869909ce 0x1fac3d8882b0e72)))) (q (q (q (w 0x209c40b82951052 0x31e26480190d42 0xf2412684390219 0x2c2451a82210642) (w 0x642738a85070a 0x22cc44840e18d32 0x444426480c7119e 0x20a43f580e10032)) (q (w 0xc3bf83f10d42 0xcc00c911100aa 0xcc00c91110316 0x33ac57287d880ab) (w 0x20a428d852f0f62 0xddc3508a51165e 0x1b1c27c89cb115e 0x1a6434a84c90006))) (q (q (w 0x3a240dd80e12222 0x44441f884e70032 0x62c00c803300aa 0xce00c80332222) (w 0x2bd42a8811f09fd 0x1560f184ed1522 0x38a40d580710811 0x207c2d38d470d52)) (q (w 0x3b8413a82290b2a 0x15428880330ba2 0x139c36380190d32 0x79c006818c8033) (w 0xce2f18441087e 0x64221838712b5 0x177c13340558d2a 0x154436d806d0c92))))) (q (q (q (q (w 0xbb4106811f0d16 0xe3c5448457150a 0x1bb469b830d0442 0x144c273805505fe) (w 0xfda063c6990032 0x1bb469b83cb061a 0x64063805505fe 0x91c42f40558d32)) (q (w 0x30e464b8595122a 0x110c27380550d32 0x89c65f40558032 0xc241bb82a30606) (w 0x2a6428740c789da 0x1b32070c4e70546 0x3840a78551023e 0x1a644cf830909da))) (q (q (w 0x66288801900aa 0x2c5c0f585f30e05 0xaf4528893e80ab 0x156c29b89351286) (w 0x642b585650016 0x43608a855081c3 0xc5208cca511195 0x1ba488881870b2e)) (q (w 0x22220acc4e7057a 0x33aa0c5c87f14a2 0x278c140418d9a8e 0x6346758ee10912) (w 0xe944fd816501da 0x2c15e86a3025a 0x73e00c856b0aca 0x14dc0e781191181)))) (q (q (q (w 0x2c15e856f0ab6 0x46600c856b0aca 0x4645188a5112ad 0x28bc28980e10316) (w 0x156c29b86c7057a 0x642b585650016 0x27541bd8c3881c3 0x14dc07089a514a2)) (q (w 0x15ac2b2800b0ab6 0x1c52070c6990032 0x15ac2b2800b057a 0x15e408740198032) (w 0x1a640708019018e 0x25e454b8d568033 0x6634a801881c3 0x602087c50902b1))) (q (q (w 0x1bcc2a641198786 0x3a0c40480ce82b3 0x7cc5bb418b83d6 0x62c26a800a839f) (w 0xeba0c5c3011d06 0x32120e8c5fb1cba 0x15b485d41d98f4a 0x55426a80ad0c7a)) (q (w 0x2f4c54140ad83d6 0x18cc07f42339782 0x151438e42918a8a 0x22c7ca817a860b) (w 0x3b3c1f9417b810a 0x1e6c38b8286861b 0x62e0f5818a850f 0xaac7a1431580ba)))))) (q (q (q (q (q (w 0x18ec3688a611086 0x2192190c3a70a8a 0xc56870816b062a 0x151425d86371cc5) (w 0x1fbc3fd8cc6868b 0x34cc343862286ab 0x2bfc4d886150d86 0x3b940ce885686f7)) (q (w 0x207c351856f18c6 0x2c2c14c43878b2a 0x188c868819d0506 0xa621c7c595103e) (w 0x1bf4493881f02c2 0x188c810819d0506 0x261400541618b2a 0x1a1433e86870c9a))) (q (q (w 0x110c15e8926833b 0xf2607c896e877f 0x36c418a836506ba 0x1fac46683e707d6) (w 0x1d24093879b0e72 0x357c48b88431082 0x146429d8c590a3a 0xfc636c83a70cba)) (q (w 0x348c1b2857511a9 0x152476880b714e6 0x3aac46c8d3887e7 0x1a3426a865f0813) (w 0x318c64588570c9a 0xaa417483f3119a 0x26c40a3861506f6 0x11e423a847b0d3e)))) (q (q (q (w 0x26f41a283f10ed2 0x25ec4e381910d62 0x144c445865d09ce 0xfc61df89db074e) (w 0x1f5c2c18f571631 0x14d42a284bb0642 0xf22190c3a70ed2 0x36c41b2835d0556)) (q (w 0x23341f383eb062a 0x4c43cd87390fd6 0x210c4208749024e 0x316428e891715da) (w 0xe9c32e85190a76 0x345421984088793 0x10266318c8b10ae 0x2dac53982b107e5))) (q (q (w 0x11ec2608409119a 0xfc41e4832108ea 0x25ec4e381910d62 0xefc4ed865d09ce) (w 0x1ab21f8c5131116 0xa1483a43f3884a 0xf9c4668f1302aa 0x2d22212c9c71da2)) (q (w 0x10941b28f571e26 0x26f41a8842583c6 0x1f8c3cd87f307e6 0x1f5c3da85830fde) (w 0x1da429a85450976 0x2a21f9c97b138e 0xfac6d8836506ba 0x21043cd87eb07ce))))) (q (q (q (q (w 0x10ae29d8c591086 0x2e1418080ad0e89 0x3aac2658d2a815b 0x1fd413f443790ca) (w 0x10ac421883d0f36 0x9fe32e89c718b2 0x1a9c32383df21c9 0x2ef44f1867f176e)) (q (w 0x191442b861b09b6 0x9fc4de835103c6 0x2b446683ad1da2 0x146429d84370602) (w 0x222c1f083bf13b6 0x18e4054427f8a26 0x398c1b2835d0176 0x15247688a73086e))) (q (q (w 0x73477640a9938e 0x215c44a897d0236 0x139c6318b851916 0x23341d680a887bf) (w 0x1974289888b07be 0x1962054c3bf13b6 0xd941ae83df8562 0xeb47688a731cc6)) (q (w 0x1024220c8cd0a92 0x11ec26080a9137a 0x9fc1f9845908ea 0x64435883f11282) (w 0x1974289888b09ce 0x3daa054c3bf13b6 0x15142c187e31426 0x10944de427f8976)))) (q (q (q (w 0x160c3f7879b04fe 0x151425d87d70f6a 0xc843b485351282 0x11421f8c97b138e) (w 0xf9c2d9879515c6 0x32b21f9c3a715a2 0x143c74585a3006e 0x3aac1f989e30d0e)) (q (w 0x193433f84d50cbe 0x26c41bd861505d2 0x222c27389bd0bae 0x17441df89db0a26) (w 0xde63188571916 0x191475582371025 0x215c01b8d150866 0x29644668c631916))) (q (q (w 0xefc4ed84e7074e 0xde2e885131116 0x143c32684a30cfd 0x318c0aa8c8b10ae) (w 0x18541748b03119a 0x139c2eb89b106f6 0xfce2e883bf13b6 0x191442b8c630881)) (q (w 0x25041f989bd03c6 0x11d423d84c1006e 0x17444ed865d08b2 0xfca01bc3bf0152) (w 0x1a3c265834f08c2 0x23340568d0710ca 0x90c215839b075a 0x26c41bd86150552))))))))) (q (q (q (q (q (q (q (q (w 0x276c32e89c70bae 0xdee28c85d1077e 0x278c85c8bad21c9 0x276c1f081bb1da2) (w 0x22434388f087e7 0x2e1483a855104ee 0x2ef45db83f3119a 0x78c32288570c36)) (q (w 0xf244a0837b137a 0x174401b83f10a32 0x1ac41df89db0152 0xde289888b0322) (w 0x4b41d288c72199 0x1d12054c7b50fae 0x304c552886505aa 0x1a7c0c689b086f7))) (q (q (w 0x341bd839b0332 0x32b469385870bc6 0x15bc5118299177a 0x18bc36c80a9119a) (w 0x274c4bd89c7137a 0x2a624885131116 0xe9425f8a532199 0x187c6c88cea8333)) (q (w 0xa64478892b177a 0x15bc51186891d12 0xf840548199119a 0x274c27389c70af6) (w 0x2a63da84910d46 0xea41608f5720d5 0x12fc3f7879b219a 0x1bd43d68e4c8333)))) (q (q (q (w 0x18ac21084d910ca 0x25045ba81550e06 0x15bc35184e70152 0x23345118299177a) (w 0x1f3c3eb87b50332 0x271c289888b13a6 0xe1c25540a98922 0x233405485d1211a)) (q (w 0x1f3c3eb87b50332 0x64435887690a6a 0xdc4e9897b138e 0x3c43c886f68153) (w 0x4b465189fd13ee 0x207c0614199874a 0xdee2f582c18b2a 0x34e403080670331))) (q (q (w 0x274c4bd89c7025a 0x219481a834c8333 0x23345118299116a 0x274c289888b0332) (w 0xb042554199924e 0xca40cc85d1211a 0x66649389d309ce 0x33ac0e688551a4d)) (q (w 0x116451582e10842 0xf9c33b89e28583 0x1ecc3d8879b1036 0x274c4bd86b10582) (w 0xb8623a89270d46 0x1ec41cd881b1091 0x25ec35882c105c2 0x249c23f86a313a6))))) (q (q (q (q (w 0x6644a08eed08ea 0x2a423a847b08fe 0xdc4ed89d30992 0x42341c784aa8583) (w 0x6644a082c10ba2 0x2a423a847b08fe 0xdc4e989db0992 0x12f454f86b48153)) (q (w 0x161c8288b2700da 0x38c14c8cad011a 0x23342b788b503d6 0x144c44589411b1e) (w 0x2e42071c6a313a6 0x6b417380a700da 0x63448388f11256 0xf842308eed0c3e))) (q (q (w 0x77a053c6a30af6 0xb640504199894e 0xfac02181c50e3e 0x664371839b219a) (w 0x249c14c88b5119a 0x1a8c4e380e3014e 0x1fbc3a587890f36 0x13242c187e9102e)) (q (w 0x222c21b80bb13a6 0xc1c15f40438a26 0x66c1ae89e305b2 0x276c35183e707d6) (w 0x2862c187ef0f36 0xb4c744892b0e4d 0x173a053c4e70ade 0x1b4c1a0868f0a0e)))) (q (q (q (w 0x2ee0f1816712f2 0x2ef4493898f0531 0xe944a085f50176 0x2841cd80a7119a) (w 0xf8421b80430b5a 0x144c44584e70af6 0x10e4e989db0992 0x12ac2ca881f00a1)) (q (w 0x147402185d1211a 0x2a422e85190a36 0x10e01b89d313b6 0xb5443280551199) (w 0x2a9460985370a92 0x1464de862d01fe 0x1ed402ac79b04e5 0x2863b4853506aa))) (q (q (w 0x20542108ae31455 0x11fc64586650e06 0xeb446680a108ea 0x104c316894100a2) (w 0x25ec4e38191137a 0x3f6a028c4c909ce 0x35bc13a886506b6 0x143c0918cad16a2)) (q (w 0x3a2414c892b0866 0x11d44668c8b18c6 0x1ac41d3832114b2 0x139c4bd89c70322) (w 0xf8402186c70dfa 0x1324289888b0af6 0x3e5a050c03713a6 0x18d47688ae303b2)))))) (q (q (q (q (q (w 0x3a3c24e88cd0fce 0x271c27c85371916 0x11d44e984c90d8e 0x1e945718c848153) (w 0x3b446228a4b0fce 0x1c0a07fc4c90a92 0x2334631816789c2 0x11d423d80a901fe)) (q (w 0x64427c82910ed2 0x16b4273897b138e 0x144c44589d300a2 0x20c421b40a98d62) (w 0x1da42a8854501ff 0x6443588475177a 0x144c445897b138e 0x66464581668333))) (q (q (w 0xeb44668c63170a 0x14405089410152 0x144c44584e70d62 0x146021803713a6) (w 0x42402d84b30aed 0x55c21c883100da 0x103c675892b0236 0x1e944a08c8503c6)) (q (w 0x284c571827314be 0x1f8c3f389bd0f36 0x160c21b8a390fde 0x14422e85190a76) (w 0x271c2bd84f90992 0xdc4e985131116 0x2ada021c0430d8e 0x25f40c6817f0a0e)))) (q (q (q (w 0x172c21984391256 0x9d42ca8161048e 0x10c2e8908d0956 0xf84273803713a6) (w 0xe743ff40378af6 0x3c5412d87988087 0x196c56c8bba80a3 0x51c1a7868d0d0e)) (q (w 0x3bb2050c3e11dda 0x136c18080a10aba 0x159c2b684370c36 0x1d9446685371916) (w 0xefc4ed84f91d92 0x83c85d40a1915a 0x1a32054c30105ea 0x12b4776811b8c2a))) (q (q (w 0x2504381843f1542 0x5864568765119a 0x1a941de83250d85 0x51c30a818d0cce) (w 0x2254124804f1dda 0x178c0548161062e 0x250438181550af6 0xd9c1f080f700a2)) (q (w 0x233427389c712f6 0x22b41df89db0eca 0x41d408e8eec8153 0x2a41a8811d83c6) (w 0x1444a080a102aa 0x13e4764851301ee 0x23341b3897b138e 0x22b41df89db0eca))))) (q (q (q (q (w 0x2abc12081648143 0x19c3cd8739050e 0x160c6b488cd0fde 0x25ec4e385370ade) (w 0x4b4787416181ee 0xc620bfc36702cf 0x19c3cd87170d7a 0xd9c2c18d690fde)) (q (w 0xe7c3e0419981ee 0x1e4a0cdcd2f16ca 0xa840de83e70b92 0x151c3dc819b037e) (w 0x271c77685990332 0x3dc264836712f6 0x1c5c02183e68333 0x19c3cd87890e72))) (q (q (w 0xd9c2c18d690fde 0x8ac104404381ee 0x32b45b28ebf0cc2 0x3dc1b38123029a) (w 0xf9c60683188337 0x1e6c38b8287002e 0x2adc59c81750f66 0xc5c675818d081e)) (q (w 0x127c248819b0b0e 0x26f402187d90932 0x3d24432897b138e 0x13240b0836701ee) (w 0x6644668eed0b32 0x13e476488ad13a6 0x250427380a113b6 0x13240b0837b0a26)))) (q (q (q (w 0x3b2445689d31dda 0x139c05089db09f2 0x27c6b080ca8087 0x1984003890708ca) (w 0x161c56c82e70066 0x178c32b88c309de 0x2dd425683d702aa 0x9d405d40338d46)) (q (w 0x10c38183d70066 0xb2c0cc88cd1dda 0x3dc7a4886502c2 0x15ec1f084f91d92) (w 0x132427388ad06ce 0xce05089d313b6 0x120438d80d90105 0x1d1c143827302ca))) (q (q (w 0x184033879b0e72 0x3d242c18d690fde 0x10e264836701ee 0x1084571869f0039) (w 0x296c381879d0f2a 0x250402185371aba 0x3b2407b80510992 0xd9c4bd89c709f2)) (q (w 0xcc3b288cd09ce 0xce45680a113a6 0x1e2c1a780e908e5 0x15b430d869f1362) (w 0x5542e88c8b0ace 0x10c08e80a88087 0x3dc028894102aa 0x271c27c8ec90a26))))))) (q (q (q (q (q (q (w 0x23342e8836712f6 0x22b41df89db0eca 0x207c50f80c28087 0x274c26484e702c2) (w 0x78c5b740838b2a 0x23344a08cad1f7a 0x276c37e876500a2 0x9d42ca86230106)) (q (w 0x3b2407b84ab211a 0x271c2bd83e109f2 0x1744456836712f6 0x14a4019804313a6) (w 0xce01b88ad0a5e 0xd9c01bc3811e29 0xce0198eea8087 0x3ef4141830f0675))) (q (q (w 0x2862b68bc68107 0x185a054c56f0d11 0xd415340bb872a 0x12f40bc86610aa2) (w 0x9dc0f58727036a 0x30e04582f3072a 0xcc08ec5111345 0x8ac5f5826a8067)) (q (w 0x394800897d2132 0x3960f185eb0b2a 0x11b4375889d0015 0x13e4764416183de) (w 0xb3a0bcc15f02eb 0x18540ce419980ee 0xb9c7d5419b9b96 0x6b63168332833b)))) (q (q (q (w 0x19840da80dd0371 0x3f3c07482a70116 0x3760ff82fd1046 0xfea074c23d1a41) (w 0x23320dac1ed078e 0x25040da81bd969e 0x8f44e984c901d2 0x25641c690210e0a)) (q (w 0x7320dac0331dda 0xf0c08c80e11256 0x3940f18a90837f 0x152421b84ab01cb) (w 0x268c06e81bf119a 0x3764e9838d0d8e 0x6fe49581cd0aa1 0x151444a8d430ed1))) (q (q (w 0x25ec4e385370a76 0x20c44de41c589ce 0x13246b48a391d56 0x2874894839283b3) (w 0x2ec17e866103bf 0x3a2205dcc6303da 0x3b42558ceb0142 0x139c0e28d69086e)) (q (w 0x54c05d8eab0992 0x7b46318781037e 0x274c1c681910d62 0x256406e8941037a) (w 0x6d401f89d30992 0x77a05dc9a30066 0x318c17e86610186 0x3760f6838d0f02))))) (q (q (q (q (w 0x24ac2a88f7519d5 0x2ee05d8eec836b 0x26f4152818f0211 0x3f3c1dd83ef18ba) (w 0x55c0c0833d1752 0xe3400680070492 0x36466854913a6 0x372c0a386a50335)) (q (w 0x42601f8c4705fe 0xcba012c025082d 0x18b4364832d13f2 0x15146ad872d0eae) (w 0x55c31a872c82af 0x18cc23741578a8a 0x315c3d587b90766 0x19c034873902ca))) (q (q (w 0x160c6b482530fde 0x11420abc4c902ae 0xd8c3d78319004a 0xa0c0b582a90e6a) (w 0x1084069831313d6 0x3a24287879d0aa2 0x139c29b8d5b1aba 0xc4c141418181ee)) (q (w 0x44a45c885510156 0x3aac0fa82fd1062 0x28740c08d6900ba 0x9d42ca8cad0c46) (w 0x1df40ab85d10956 0x96c3c3881b1082 0x1ac44bd89c712b2 0x274c264859901ee)))) (q (q (q (w 0x305c6f441579346 0x1a2c18782430506 0xf0c0aa8c71067e 0x6040ab89408303) (w 0x2ec45685290a5e 0xcc4ac81091346 0x3947a089bc82af 0x55c46680b71282)) (q (w 0x256408489d30992 0x3dc4d186c70066 0x33aa05dc0bb115a 0x317433d8029005a) (w 0x90c2f88c170106 0x46419f80e103c6 0xa61e1815518e2 0x18ac42b81e31a75))) (q (q (w 0x3d0433283dd137a 0x3a435386050506 0x16c436086c5214a 0x31143f4881713a6) (w 0x142c3028ada8107 0xce419f868f18ba 0x222c05d8eec81c3 0x61c08789648177)) (q (w 0x290435183bf01d3 0xcc4ac80bb13b6 0x154205dceeb0d62 0x43e2738e8904ea) (w 0x4664f58c5702d1 0x55e0b1845b1281 0x2ec01989591dd6 0x3aac205403382f2)))))) (q (q (q (q (q (w 0x219482a87ef0e72 0xcc05b88cd03ea 0x222c45689d301ee 0xa0c0558b908177) (w 0x154450e83132252 0x17ac2ca82750c46 0x20c4776818785fa 0x594432805d0246)) (q (w 0x1fbc39c8ba102d6 0xcc05b8b1d119a 0x3cec05d89d301ee 0x3bac4d1888b115a) (w 0xf140728eec816f 0x2de77580b71282 0x1ce47058ba108dd 0x206c42087f91d4e))) (q (q (w 0x2c7412d8de30fde 0x271c019862d0992 0x3a205dc0f712f6 0x2ec4ed8a410d46) (w 0x26f44e983e10956 0x60401440bb8d62 0xa47a088cc8053 0x274c28489db0992)) (q (w 0x22b405d8941137a 0x3bac05b89a31116 0x41546948b32816f 0x54c06e88651d56) (w 0x7b42648781036a 0x12ac3168b6b119a 0xe344e98033137a 0x2ee4d18e0313b6)))) (q (q (q (w 0x10dc076818d2119 0x20c429b856d03b2 0x318c3c081b51d12 0x1e2474288cd03da) (w 0x274c0198b1d0fde 0x380c4ed84e7071a 0x26f205dc9a30176 0x38206ec549200a)) (q (w 0x20c00681b507de 0x78c0728a91211a 0x284c571881701ba 0x1f8c3f387e90fd6) (w 0xa426488cd19a6 0x380c4ed80bb1282 0xe344e989a30066 0x36775888b016e))) (q (q (w 0x3bb2014c4211a4d 0x3477583e10212 0x3aac2658b56801b 0x1ce45ae408390ca) (w 0xe8c09881270f36 0x2c744908bb90fde 0xcc1b380f70992 0x274c445897b138e)) (q (w 0x1c3479c90cc816f 0x5ac0e0812700ce 0x1e6c2648bb9050e 0x2ee58e87ef0e72) (w 0xe9c71a81310fbd 0xcac1b2833081bb 0x2e2c7468b1308a2 0x1e6c26488651d56))))) (q (q (q (q (w 0x2b8c3f787390f12 0x3c407c8b1d0fce 0x25ec4ac89d30176 0x29c07140e1938e) (w 0x33f407040a798c6 0x276c0768329014e 0x3e46c788cd01ba 0x2c743f7879b0f12)) (q (w 0x268c4ac89d30176 0x3bac01989c712f6 0x256444580b7115a 0x2382053c9a3001a) (w 0x5ac156834701b2 0xabc0cf83ed1772 0x2de1b380f707ce 0xe4c1738aff1535))) (q (q (w 0x318c0618b170ada 0x4944668eeb03d6 0x9cc37e870d01a6 0x1e6c4bd89c70d8e) (w 0x268c4e98b1d0fde 0x136205dc03312b2 0x15bc0f585d5177a 0x111c46640dd87ae)) (q (w 0x19c05d89db01ba 0xa1c0b58123007a 0x2dc45680831772 0x1e6c39c87170e8e) (w 0x274c2648b1d0fde 0x271c4bd89a312b2 0x9d44be40bb8066 0x3ab45c289b10956)))) (q (q (q (w 0x4ac02388cd0bc2 0x11e01d806102d2 0x4f406e8e8d10c9 0x25ec27c81bb02aa) (w 0x3e5c83540dd9282 0x37446683a913a2 0x1c1c13990cd13b6 0x3e407880470e1a)) (q (w 0x2dc45689410176 0x1e6c39c87170e8e 0x274c2648b1d0fde 0x271c4bd89a312b2) (w 0x222c00680a70066 0x15bc2218eea808f 0x14446689db014f 0xd9c4bd89c702fe))) (q (q (w 0x222c45680f712b2 0x160480f8abc816f 0x1e643f782af07ce 0x1cc439b87390ef2) (w 0xe8420640bb86ce 0x1e4c15783e707da 0x1d0c3a08a130ef6 0x4f406c819f0e7e)) (q (w 0x5940b5803d00ce 0x2d541b387650176 0x14dc22140bb81ee 0x1a743f789d90b02) (w 0x233206cc0330e72 0x19bc27240a7814e 0xf9a06ec581203e 0x1fbc3cd82870482)))))))) (q (q (q (q (q (w 0x29c092870f01ba 0x5940b5803d00ce 0x13e405d89db01b2 0x19744bd89c70066) (w 0x2dc4ac80f706ce 0x268c445800d115a 0x13043ea403d808e 0x37c2c2857f0556)) (q (w 0x1fbc5658c5907ce 0x1ce44fb8a130f32 0x29e1d3872f0e6e 0x35743f584c10b09) (w 0xf9c58d8c570f32 0x1c9a05bc3a71ade 0x219429d84c1217e 0x234c2c085850afe))) (q (q (w 0x2d0a05dc97b138e 0x38d45658caf0262 0x1e6c3c48a1301be 0xd7405d87ef0fc6) (w 0x3e407880b706ca 0x2764631831501da 0x1aac46680a70d3a 0x29e4bd89c70066)) (q (w 0x29c4ed83bf1dd5 0x2b2053c9a312b2 0x49446a40ad98c6 0xfac0b2816b0562) (w 0x2cc43f7879b0e72 0xeb42a48cd306ca 0x2b477540bb9da2 0xcc04180bb119a)))) (q (q (q (w 0x1142041c65d12f6 0x1ce45718e8d0496 0x234c26587ef0fce 0x6ec05688651d56) (w 0x2b64a0897b09f2 0x23543af82a102d1 0x1e6c39c8ae10562 0xd941ae8b310fde)) (q (w 0x3b441d6854919a6 0x3bac67e80ac8177 0x3e407880bb119a 0x271c019808301da) (w 0x19744d1895912f6 0x3baa019c0a71282 0x250401989db001e 0x34023803d014e))) (q (q (w 0x360bc85111116 0xbaa007c2fd04cd 0x5cc1338c17006a 0x1dc6ce8bf907fe) (w 0xfe2019c2ff040a 0x6bc1414035943a 0xa9a01ec19d15fe 0xf457f82f30446)) (q (w 0x221a023c085033a 0xbc401a4083808a 0x11ba01acb2303da 0xd9c78a40a79c16) (w 0x9a42798270815b 0x3665358eea8177 0x29ac0ab90971379 0x8206ec00d1326))))) (q (q (q (w 0x2562010c541085a 0x276c4e989d901ba 0x189402a87fa81bb 0x3740068993138e) (w 0x274c56f854f0ed6 0x264c4ec8a6b137a 0x25ec4e389db001a 0x204423e87c680ab)) (q (w 0x130c3fc87f30f62 0x109c31680550b6e 0x276453589bd0956 0x344c989d313b6) (w 0x1542a58ade80ab 0x274c4ec8a6b137a 0x1a74006899313b6 0x1cbc4fa852a80ab))) (w 0x282c5008b791e0e 0x37607b8427026a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1491011),(2,19949194611137382822494212),(4,819742003801809029),(5,14631420108),(6,14429388853),(7,869285998554652808),(8,1085497267937902644),(9,81922609283100),(11,15975150599754777567237),(12,17114521721),(13,76470424844374500784930881),(14,99143871166988698312605766),(15,84634842762101855451463685),(16,38387564200851428122222671),(18,1459221259950268453),(19,16979533911),(20,122060220317767),(21,138548733771828),(23,125909182554232),(25,633901773564405250071914004625),(26,1153027620096696477),(27,572008834085126199),(30,5131875529460286344420341589311624),(31,1157564208629350464),(32,1012734087889932557149410598930),(33,4685896368825018261533),(35,42041703699648341380891355898197377157),(36,115461875507252),(40,21103644608683843855147266000799604756),(41,104465887019143),(42,1144046256948969525),(43,1148544913942167735),(49,2576165633193640785307732891901977),(50,12101573076290526912517),(53,1139494828096168023),(54,9731907719),(55,10268778631),(56,1044962122311327879),(57,9731907717),(58,10268778629),(59,10268844169),(61,132506654728328),(62,38387564173825981395951641),(63,131956429430928),(64,129757876101284),(65,32040297616812779986280471),(68,1040455773166035049),(72,1139532766213562525),(74,51682885181447),(75,684615321202122776),(77,515044717463179285298995593348),(79,130302598029444),(80,1031446924644360351),(81,14462598659850004193286),(83,4259943249667243259201141412890358372572184592),(84,631421964108125504529765884063),(86,11806488200064608411677),(87,557135586046667267725002342535),(89,14362542177),(91,21103644608691701909890769986515050500),(92,594278925455096431426927657093),(93,8560325178182897877156),(94,48362419886954710867836977),(96,9408965508355027689662),(97,76473413536682110843330705),(99,9298127392634896875572),(100,77077913362518663213867060),(102,127008962437172),(106,193520556761167),(107,1085493414815014964),(108,1040415084860071989),(109,1031430430359216180),(110,1182081070102540191790288064205520995203915801),(111,1441221704109449264),(115,9445872500154771431545),(117,12819341489),(126,1033125766064871907334),(127,4685768980720211072520569343426585),(128,999886538988003475),(129,90170222338100),(131,631416521322206814367086944308),(133,10000425012),(134,84122639941766),(135,8523427208428701081746),(137,103364361756724),(139,10268876852),(140,119996218070701036592578564),(141,9335137999664482746544),(142,14429388896),(143,10000310324),(144,15238051037011849756759),(159,10201571352),(160,9408924972107942797365),(163,16175145189),(164,100615582834820),(165,716156463324733575),(168,71115989949248703876587916558055432221),(171,139103321989240),(172,1139543209829179545),(173,3210026233041367851037),(174,12953264180),(176,77077913344508114471477405),(177,139103321989175),(179,292766964819157017),(182,9298122889581065871412),(183,125359358943328),(184,139104396026081),(186,14429388824),(189,5172564142671518223296825515942008),(190,113945944449108413187104799),(195,2821370977072471533073349438058692427528601734),(196,9372022455321329352886),(197,8892312515668482334856),(198,1031444175865364628),(202,4685981954812741689399),(204,8892253969423082397841),(206,6457081089159628685448),(208,10478448742390829391884),(210,13909417050859064918063),(211,59485508672314747789346716269643661378),(212,193520556695583),(213,12013690932),(214,38387564223371075929112638),(216,11806461199907992092717),(222,5829743150422102245431),(223,8855468597903289892998),(224,1261038133911388167),(225,9445881515601102069975),(227,67962582286406772106685809587392741382),(229,4219177004745284363123610434470021),(230,125908510998661),(231,1139543209829195929),(232,1720444883825246273),(233,4685981954812271845401),(234,125906699345972),(235,172884213875453066930966378404622432133164),(237,8301904111468586385432),(241,15503646887),(252,356563003258210531553063698457),(254,15302656096),(257,1139536065151549495),(259,1002816059063748978364282757126),(261,589328980125787105439928926342),(264,1315106070263537668),(265,572017629506822169),(267,594278925196851023244053061767),(268,2576165633193640807843323886100505),(269,1315079681447600132),(270,1315106069726666765),(271,435607954930828453739312737378324975919110),(272,11611185204),(273,11611185285),(274,10810269444492654731308),(275,11074052148),(276,15369281588),(278,8449410521610939695156),(279,72544109497576520995094580),(280,1026906485068472348),(281,4259615213976105121872004117032728697103548447),(282,1148557006153900205),(286,12953460911),(287,1324114368627269638),(289,12282355879),(290,11745419399),(291,15503581351),(292,12282290311),(293,212947147625596995554257289220),(294,15503515783),(295,77380587593335930254631088),(296,933445177185382079002013343792),(297,1720444882952609847),(298,1153045213557809297),(299,68177841971287),(301,8701468188776658283868981884559380),(302,11208532105),(303,9335137992516649820246),(304,11879620745),(305,100615582687284),(306,128103373414452),(307,96768164659336),(308,127555161342116),(309,1044931881714614408),(310,127554490237064),(311,1585335794821455903),(312,127555161325704),(314,15504023685),(316,544992185599582233),(317,8855473096557933756468),(319,69825901371471),(320,544992733879058492),(321,12483674284),(326,1265580220942393389),(327,1139534415145738326),(329,126034501461787381667758092),(330,1657456611449176161),(337,864791743836618804),(343,96725429056282854917644313),(345,4169432588350281605159),(346,128462463042712374295846959),(348,16912416869),(349,1017933926738911284),(350,140204713058509),(353,1135033558257049705),(357,140754603188446),(370,12618536782715201241110),(371,11879702673),(372,16174686383),(374,103366039732276),(375,479170744036687511012086748975743252226077),(376,12953460909),(377,11879686289),(378,16174686381),(379,131951194325124),(380,1139543209829204020),(382,12953460881),(383,16174817457),(384,16174686353),(385,97867541938228),(386,4685981954811802279998),(388,12282388532),(389,12550823988),(390,33615920458638984860151399100037940612634407026734),(393,1139516821147476115),(397,4685936913316963606553),(398,2150098845719558013830939430526982),(399,846774597487591476),(401,103365100077108),(403,842263300809064500),(410,29319661219447290957447199),(411,7047507517102942773384),(418,572013784035090494),(420,9335083949869669654580),(421,562985691509088278),(423,8707908163813708087502),(424,16175145191),(425,67103020796429785594249361),(427,1031441972680376372),(428,8560325178182092259462),(432,42374010698603939561121821333847605300),(436,1044935730005196936),(440,125358352932996),(441,14020088508101261893661),(442,307041168527758110209454997532),(443,1134989028707237940),(444,139100906020916),(446,139100905775156),(447,139100905906228),(449,103366375276596),(450,106115556941876),(452,100616321007668),(453,10268639328),(456,1153060604707446836),(459,139100905914420),(469,1720444883556638767),(471,7181353014),(472,1153061709319430196),(475,140200014872726),(476,572010485164728342),(479,1148557009375387768),(480,100617059221556),(486,125906027847732),(487,1080947481573662744),(488,1085495065156059188),(489,81922609283096),(493,864796144030818462),(495,33854018585804027250221100),(497,3210026235790281138201),(498,9408663723744921944184),(512,90169886793780),(513,77380661420845722727334087),(514,572014334193360943),(515,84122639843448),(520,1085494519158989007),(524,125906363555892),(527,125358017388676),(529,53332153065494),(532,1540282755446136839),(535,3837386685925652897799),(536,124807187562548),(538,69521425910060841983803551),(539,64985076007068682890756121),(541,10330568524685056909337),(542,117661570228358),(545,140204713058526),(546,125906363514932),(548,4503165397588498816952375146741880),(549,124805576818740),(554,7932969212397511671838),(557,139103321989303),(559,15053020595190753755202),(561,6936691930376937980017),(563,55011954666224288915193953),(564,106115557154868),(565,7342650915933889019956),(568,8191322758105713942663),(571,99143871166988697640960004),(576,122414069709916001290829830),(577,9408924968812025192593),(578,77077913362518660730626100),(579,15033172055),(581,551315923019910383822771350907974771392556),(582,9408884439714182324359),(583,81922609938484),(585,15348200035464847679556),(586,13577312602189103489072),(589,1004420928095117408),(590,76775644523176768112934974),(592,33249297426092078395867158),(596,7637744768020833730696),(597,15435964521),(607,1585329197751590943),(611,1950128466028929083),(615,4169401061503622676497),(625,1148557009375576279),(630,118209782014004),(632,11438305440069153112070),(638,9335083892139335950388),(640,1139528363938881564),(641,67102504287595721525436558),(642,3468379737509561810964),(646,14966907031),(656,12101532542245418876933),(657,968361341596360756),(659,4103507276490550193379988303330092996650025004),(661,119998505633616957727252489),(665,1035951067718557792),(670,139100503253044),(680,9798992004),(682,105785658223679725256687646),(683,1139528365683712054),(684,1148557008570163405),(688,1148549861341847756),(696,9335115476716328812708),(698,28412155085388391460806675),(702,1031410636062523525),(707,8486502191234995634310),(708,8560127016500154392628),(710,1540300897656692758),(712,8560185563295243337863),(713,1153060605781114932),(715,15436906723),(720,67133275152251083079786674996017242141),(725,9408924972111030395086),(732,1139528366354800704),(733,633902378396466153429483135184),(735,869295344940531764),(736,846763051877277829),(737,127558717841460),(738,33853944789819433645621292),(740,15384854802590412783621),(749,77075441183528923159470132),(751,69521425950599287017889927),(753,15436669071),(756,8560127016499953066036),(757,15638257893),(758,1148536115768320150),(759,1044961022799544372),(763,1148557008301383839),(764,103366375186484),(766,933473892937211103989964414984),(767,132506655146159),(768,1139514613868953628),(769,633898146196763212205050273912),(773,279807395833728110513388732462),(776,13429734148748914294828),(777,1085493419445878836),(782,15302574166),(785,1139538264443338925),(787,1139535514053419196),(788,1135039063399170220),(792,13208377720715449131055),(799,1000352269977598010409148071965),(805,9408979020804116897844),(811,1080995317645164718),(812,33854018585804027250196524),(813,1144045712428351662),(816,131951194415241),(817,84122438541365),(821,1139516820879081524),(824,936843840987472005),(826,9335137992517187002513),(828,572019281996030039),(833,1148557009375043636),(840,103372566488501108851007558),(841,1148542163887808564),(853,4685909894467978453023),(855,77078355976275195363303572),(863,1080949680596918300),(869,824257148368265269),(871,1396185707164606511),(874,1148557008167231671),(875,4169432572404678443025),(876,56628540022791),(878,824255499839086727),(879,1153061707239350462),(880,8892362064610836152372),(887,16174760113),(890,99137230411186905348096025),(896,1035927977974374454),(899,1787965337157812228),(900,77077544414117043620905126),(901,103371053324002928567246873),(902,1823994134176776196),(903,1842008532686258180),(904,4888627758121361310770538675757108),(905,188574767759422),(907,3547445),(908,1080963974248079414),(912,118210654609460),(913,3481873),(914,3547409),(915,9334836215053907296401),(916,8412661156898135056436),(917,1585336894333083677),(921,3449113),(923,3514649),(924,3547417),(925,3318043),(926,3350811),(931,3547421),(933,3547423),(934,103366643712052),(935,3252517),(937,869298640253255708),(940,3350823),(941,1769972931565568044),(942,16912424984),(943,1783483730447679532),(944,14352044320389790793794),(945,1819512527466643500),(946,4685909879623765975069),(947,14499618272979467206722),(948,307041169708493860410606764060),(949,14942340130748496445506),(950,9408857406568660320428),(951,138546787024920),(953,9408924968810817503391),(954,11252991316006586122306),(956,3416373),(960,846764701547470995),(961,231451358846998),(964,3547447),(965,1085495068914720932),(966,702630269400129597),(967,14093884491595690663998),(973,3547457),(974,3252549),(977,3318085),(983,3481929),(984,3514697),(987,3318111),(988,14610298737421724516418),(989,1400689310483095607),(990,125358687854678),(991,15034138720),(992,2292174755704676234238833057022001),(993,7932964730244871258176),(994,227055460081686),(995,12101573075742046683204),(997,1035933475532513344),(1004,2555846082063747991168796903096350),(1013,3514721),(1014,2150175606465101724096830399414301),(1016,3416421),(1017,3383655),(1019,3481959),(1025,4169428084752600719382),(1027,1441220604597739537),(1029,193520556818511),(1030,1148557008301170740),(1035,3481969),(1036,77078356133924276696260796),(1039,9408884439714182652111),(1042,4464580496829645774873),(1046,1035913684323213340),(1047,125354795540508),(1048,1040449722094067847),(1049,3416445),(1052,1135039063399112893),(1053,7268863929193220677766),(1055,197370860912734),(1061,1135039055815188585),(1062,9445872479810115239988),(1063,8437762201606905936544709327659030),(1066,968382234062151812),(1067,119860593524856),(1079,968389378672681031),(1081,72543150154257864512987270),(1084,548888),(1085,9408979020803646677149),(1088,1026875694917255192),(1091,32040297616812779986280454),(1097,1139542110049198132),(1098,8191322758109539328135),(1099,1135012671898640540),(1102,77380144799411770892738717),(1103,824242854582845560),(1106,153933305790469),(1108,571992890830938134),(1113,1585335794821365789),(1122,106115557081140),(1130,277318517883936931956115259401),(1131,9335137992517186986129),(1135,38387859393784905019613209),(1137,131957302001805),(1139,4685909891719199383574),(1140,4685909891719199383577),(1142,138554573168781),(1144,1139548160517324957),(1145,97868213100596),(1155,9335133494965008072892),(1160,11806488226453558583313),(1161,15301812311),(1162,1085494519158644788),(1164,139101174472756),(1168,4169401060404111065148),(1171,1148540514956050552),(1172,9408969986661927780404),(1175,140204713058533),(1176,125354929758238),(1181,21103644608692608973194863281422131204),(1188,1052357243690982083009507156015),(1200,140754603188397),(1203,572010482681241625),(1206,11007057972),(1208,1080932088410931287),(1214,80273342496888),(1217,104465886683271),(1223,631421964108125508379063353534),(1228,9298023808193461977243),(1239,3800421121490753363990),(1244,59847953106111429574983815),(1249,1139537163924217958),(1250,1950128462002315286),(1252,9445881522748464226476),(1254,140200551833772),(1263,1441187618913443871),(1264,188023401332823),(1265,139105000063037),(1266,2892057),(1269,1787965337627672585),(1270,1153060609606557748),(1271,3468379737509561810952),(1273,12618009843414641926169),(1274,3383639),(1275,3383607),(1277,154485544902678),(1279,1071984270166614182),(1280,1261055728110739476),(1281,1720444884228038718),(1284,122113314206249757130022941),(1288,140754603188460),(1289,3383679),(1290,1139536064412590180),(1291,3568500366793346693032449944603238202729480198),(1292,69824827285535),(1294,106115691282591),(1297,140202430685341),(1298,53171412006152339592386521244270780445),(1299,1139543212379906212),(1302,122113314206249757130063927),(1303,140204712665140),(1307,3137889),(1308,4685981958111478136912),(1309,13209345994635333984324),(1310,226505905651792),(1311,176478126587984),(1312,1157494381789249600),(1313,31133566534276586880155679),(1314,1148518521434792086),(1316,3579091736498750930966),(1318,227055460081734),(1319,436900847076171846),(1320,66528037576798),(1322,29319919473864323361112112),(1323,436896997979709462),(1324,572010484359217183),(1329,140204712927420),(1330,1400655222267109407),(1333,1139537709519003701),(1334,8523364151436311257238),(1336,7121289985950399856799),(1339,84122639728692),(1342,103365100068916),(1344,1144040757646008425),(1346,106113879220276),(1348,12617670708),(1349,15302066200),(1350,140754468184116),(1351,9445881489758954447001),(1354,1035911485299957784),(1358,4612194978515957301277),(1365,4169401057655331938335),(1366,77077876509567861988524222),(1371,1139532766213980314),(1372,14905446628856040898589),(1373,4685981958109330391088),(1376,1148557008100139191),(1378,572010484829126678),(1380,103366039642164),(1381,1396185707835744294),(1385,345764107516461582118808967110381446242440),(1386,5152286701149998147341654684778638),(1391,572019281996005463),(1393,3449161),(1395,3837359667078345834504),(1397,262473514794756239832709087236),(1398,572008833883758630),(1400,226506979418206),(1401,1148557009173881015),(1403,544992731194376212),(1408,194072325898302),(1409,572010484359241759),(1410,9408979020803646677044),(1411,16979828788),(1412,10537312308),(1414,569517103203430547493825347719),(1415,3514711),(1416,2810167),(1417,1441214007528095761),(1418,436899197472710678),(1420,194068164886588),(1422,193521630584924),(1424,792366253381403565750231441430),(1428,381133864561195213698560981336115002925074),(1433,3837359667078345818120),(1435,572023680713629727),(1439,34156213174255431157792848),(1440,34156139369260889183625233),(1446,4685909895568496771103),(1447,572010484359159839),(1448,4169256928720676110353),(1452,9335097462319832473764),(1453,4464580493529835577361),(1455,463918594066161684),(1456,1044961022799282285),(1457,2398355985746165399560),(1459,2398355979149095649300),(1460,11437274089914821238809),(1464,193522435891277),(1466,9408965508355497320607),(1468,3837283093786361249800),(1470,12102009949646054219855),(1472,783716505653289012),(1473,137454121574547),(1474,100615985537171),(1476,980554901272097694701622673437),(1480,594278926303732231058777817224),(1482,8080520668986331078804),(1483,9335097462319832473652),(1484,11806425149670295044113),(1485,1441220604597764125),(1486,9371914350785645805694),(1488,1261037034668236817),(1491,62870636662092569238446216),(1493,1153060604506112052),(1496,963857191877664901),(1499,968374535333118072),(1500,3579082725447514112020),(1503,9408979013652660330548),(1506,153934245339143),(1509,103366039478324),(1510,66528037576796),(1514,8892375604550803234868),(1516,9445872482560169468049),(1518,70126146921143557438939268),(1520,76470978332270053733671060),(1521,29319845718411576177057817),(1522,1044962122310688903),(1523,42207877518690417524345286283314208908),(1526,137999716352052),(1528,116009483796532),(1529,77076658808251026444042385),(1530,25233924199),(1531,13208364209916567281702),(1533,138546787385430),(1535,15791480342336852787280),(1536,1135024766794563705),(1539,38387564200843729392836625),(1540,34155991633139125805260808),(1541,8191178623676855869590),(1547,139101174472878),(1550,14942159953224739758086),(1553,38387453493357689371549721),(1563,138553766936697),(1564,16913301625),(1569,139104999022653),(1571,139104395731118),(1575,12101573076292473487368),(1577,1153061709319749822),(1579,14647012062339038109700),(1580,1720444883154198590),(1582,139104060145843),(1585,1139531116677685405),(1590,1396149973036507155),(1595,108313439338637),(1596,9335137996365679403184),(1600,725166955476254736),(1601,4464580475937112907807),(1602,812187197062890234389511913540),(1605,1004420928095117432),(1619,15975303740284385574934),(1622,968361341193584760),(1623,210015244132399),(1632,1396146124343336982),(1633,59243416400319521383055493),(1639,1396149423549374502),(1643,168797668150216573936684183442075429158916),(1644,1144046262788145329),(1653,14430011540),(1655,1441221708136063035),(1656,19949194611138482535448580),(1657,108312969494662),(1659,12101532540045589946385),(1668,8191322758106854899847),(1669,1720444883154100286),(1675,140204713058492),(1682,238048629997628),(1690,227053312335894),(1691,1148550411030372524),(1692,3837283092686849622024),(1695,62870046294216368882516103),(1699,125908712800453),(1705,1477288986652753928),(1709,122408425186410819356295234),(1712,1080987069898653895),(1719,292768064666525718),(1721,1860056469454905366),(1722,4685864843627626627097),(1725,7564011834922329342097),(1735,1396151622303997977),(1736,130307430326404),(1738,1396172513696210991),(1747,3468379728164115685401),(1752,193520556818449),(1756,9408979015306290380975),(1762,116011228913830),(1767,31435871731111196889497625),(1771,125356540370998),(1773,227056064118871),(1774,111225344855152483302383633),(1775,4169428084752130498582),(1776,196820165517391),(1779,1585329197751574557),(1780,1139548160047677613),(1785,1585320400987488287),(1786,1085497268072390820),(1791,38387195238940657437827097),(1793,140204712665245),(1797,1720444884026351671),(1801,227054990180374),(1809,1540278906014588953),(1810,9408924972660920205478),(1812,1126026915805282482),(1818,1396185707835744278),(1819,1441187618577842207),(1826,77380661294707545067479190),(1830,13577312605488242237457),(1831,25233924209),(1832,1135039063399170237),(1833,2695489),(1834,131956831363177),(1837,15680241429891399680048),(1838,1720444884026400823),(1840,10201342039),(1841,4685968444013859700798),(1843,9445881521099398504670),(1845,1396163717401862169),(1851,9445881514501254660255),(1852,391848905736118303),(1857,72845344589573134576918664),(1859,1080994217999245484),(1860,8523395679382683246727),(1861,9335137996365948010660),(1862,153933305790481),(1863,193520556818509),(1869,131957436235919),(1870,1860034479222349855),(1873,5866753748655930482824),(1876,1860056470931382303),(1877,79172890468361),(1882,572004985794191385),(1883,126459139006569),(1886,139653278580857),(1889,326710787595978910934708934924408722735250),(1890,906265805156997957200971833399),(1892,8053768216),(1895,13577312605488242360365),(1896,572010483352567839),(1898,30830043577577798159613956),(1901,15301845112),(1902,16913301624),(1904,131956697145449),(1906,9408965504507206557855),(1909,16912416821),(1910,15301804085),(1915,12101532540046865457220),(1916,125354527105048),(1917,122113314269304002955452476),(1918,1067448230181314708),(1923,119687567288493311217205314),(1929,14905541226988472623148),(1930,1441221704109490231),(1934,11806335077677747380245),(1944,1071984270166999111),(1945,1540282755446136851),(1947,11807060187454525374495),(1948,14905446628856175190060),(1955,1860056472676524126),(1956,4169256927621164466193),(1964,20771337592410081520240230993746149422),(1965,2535563670948496279326200072478766),(1970,100616454529047),(1973,1720444883556900943),(1974,20856405592772658254225414),(1988,9445881505702342811801),(1993,77076548078255234622922872),(1994,140200551743647),(1995,14905446628856040955950),(2006,3210026233039891406868),(2014,105015642783903),(2015,76473782246383603732947092),(2037,9445881516149313994911),(2047,824246153117728888),(2049,34156213156237184156172336),(2053,716156463525953656),(2055,1013429776952729720),(2056,1013432525396369528),(2057,633898146676441614016524451974),(2060,1148540514217484408),(2061,752181411314696312),(2063,193520556679197),(2064,1153060608197116061),(2079,1148555357825917087),(2081,626473226597592412882832957588),(2083,1148541615004549240),(2088,5172633491494854327299237135769750),(2089,170435509936150),(2090,1585329197751697425),(2094,9445602257236141539471),(2096,1441214007528112145),(2099,4169401061503622692881),(2107,11363464594521126412293),(2112,117661570228367),(2118,131956697137257),(2131,1153060609002422429),(2134,72845455265533977341075592),(2138,9408979020801432281245),(2157,1612349146651205719),(2160,153933305774097),(2161,9408915957763271942264),(2169,77379554427030319830114424),(2182,33551454927356013437829124),(2184,140204712976577),(2197,1139536614974398628),(2199,15033630807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2717196 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bcc29b862b167d 0x181406e89411582 0x271c4bd852f1422 0x3470188ad1326) (w 0x3760ab89a30992 0x27cc4a08bd91199 0x3aac39c89f50876 0x2c7457387ef0fc6)) (q (w 0x268c21384c901ba 0x55c4de84ab115a 0x27645208a6b1c06 0x15436389d31326) (w 0x1a74445800d12b2 0x3406c899281bb 0x3405940d9937a 0x156451190e281c3))) (q (q (w 0x26bc10188ad2042 0x39dc0068993026a 0x233437389611f2a 0x264c531835b07c6) (w 0x222c06c8eeb001a 0x268c02a80dd1282 0x109c25040d981c2 0x4bc29b800d1326)) (q (w 0x272446682cb0c56 0x17dc4de84ab12c2 0x344c98a6b0dce 0x3844d1888b13a6) (w 0x156775805501b2 0x3406cc1570a2d 0x43ca06eceeb12b2 0x1c22070c46109a2)))) (q (q (q (w 0x406443d40e38a1a 0x1740c58eaa81cb 0x3e6006851681d3 0x1722084d0b51a2d) (w 0xe8439d870d02ee 0xabc4ed8f130a96 0x25043bc87990bee 0x4cc09487310e6e)) (q (w 0x26bc5d08b63026a 0x271c4bd836701ee 0x6ec4c98a6b137a 0x14dc33a88651d56) (w 0x222c02a80f9001a 0x2274301412581ba 0x1bc409288ad0122 0x49629b805501f2))) (q (q (w 0x42d4094c2031281 0x276c4568a63125e 0x23340978553135e 0x3e402a888b024a) (w 0x264c4ec8a6b137a 0x29343974125801a 0x196c12790108257 0x9541808675215a)) (q (w 0x219402e81f709ba 0x17dc0958ba102d6 0x3dc4d781351282 0x3e4378888b115a) (w 0x29ac4de842700aa 0x494006899313b2 0x4044048885681ef 0x436c41f89da8257))))) (q (q (q (q (w 0x51c31589b1057a 0x186c63c84d70d02 0x429c07082e90256 0x15407c86f101ee) (w 0x264c4ec8a6b137a 0x3cda070c125001a 0x1c3415490471f2e 0x235c10083011d06)) (q (w 0x19c07890a70f36 0x22b43e6805d1d56 0x1c2c04a89ef0a0a 0x384466812f1b4e) (w 0x222c06e89c712f6 0x109c02a80f90de2 0x264c4ec8a6b137a 0x15634e8125001a))) (q (q (w 0x276a033ca2302c1 0x305c1fc4095958a 0x2a3c0f983cb047a 0xc4c17b40dd8dd2) (w 0x2d64123824d0506 0x17ac13a85950b9a 0x402c12e817281c3 0x17ac13a80e10b9a)) (q (w 0x132404a40e183e6 0x256006899313a6 0x23346ef91111379 0x276402a809501ba) (w 0x25644e9800d1326 0x276c06e88cc812b 0x5ca078c5410a86 0x1dc2e080f7913e)))) (q (q (q (w 0x414126855081f3 0x9d42f580e10b9a 0x2b54257908081c3 0x81482e80ce824b) (w 0x311c43284b900ee 0x1f143f18db10b06 0x256401f80f105fe 0x4ae00680551326)) (q (w 0x29243fb84c1034d 0x108c2138b150f92 0x4be4c9897b05ca 0x2564ec812b0129) (w 0x252095c2f10505 0x8d41db40958d3a 0x37446681391282 0x305a06ec9d90246))) (q (q (w 0x4ce1fc83fd047a 0x7940ee851f069d 0x305c35d82d10ca6 0x12c40f2413d8b2a) (w 0x4f41fa8cd9096a 0x287409280e10266 0x7cc2ca85eb0c46 0x85c203817281c3)) (q (w 0x384776412580ee 0x19e44de8139119a 0x264c06e89d313b6 0x1542bd812313b2) (w 0x198c0b940e1801a 0x4f60908a3c8267 0x19e44de80e11282 0x276407889d30992)))))) (q (q (q (q (q (w 0x264c02a80dd13b6 0x376c4de40e1801a 0x25046d887e30242 0x2334019813910ca) (w 0x38401f81cf02b2 0x276407880dd13b6 0x15404a812312b2 0x2b9a019c00d1326)) (q (w 0x1a74019403f80ba 0x187c31080988067 0x2665698726812b 0x37608085c10891) (w 0xbda056ca3f0159 0x128c25289b90202 0xb9c12380cf1722 0x2ac0f88077008e))) (q (q (w 0x2b445681110e4e 0x26f4466812310ca 0x132455588e720ce 0xe9c2a080550cf2) (w 0x344c989d913b6 0x11e2bd803313a6 0x36c2021c5410085 0x3f422840ad9632)) (q (w 0x376c3bb87a90632 0xe9c57640e1884e 0x113c52687a881e3 0x8fc3ac87fd0bce) (w 0x26f42e6842101e2 0x51c135821501c2 0x13dc207841f0b32 0xb1c04284b909d2)))) (q (q (q (w 0x674856818b0312 0x1dc04c827d0552 0x219418087270332 0xca42a0815f015a) (w 0x48c023865d074e 0x444473813b026e 0x10c45681e913b2 0x264c2bd8a19119a)) (q (w 0x276c01983e1001a 0xb5c443408580aa 0x1e246ed83eb1596 0x36c43f787e30f36) (w 0x2e54331818b10ca 0xd6c1b2835d0f02 0x11c1d38541010a 0x7a408888e70276))) (q (q (w 0x23344e38043115a 0xcc00689931432 0x10e34e805513b6 0x26f426485410279) (w 0x25044ed89d30cf2 0x11e00689930086 0x78c19e86cb06d1 0x414086408586a2)) (q (w 0x33c0b980a50133 0x219425c81f100ee 0xfa46d8858305aa 0x15046ed87910fc6) (w 0x2640b940ad93b6 0x36c443281f100ee 0xcfc1248ddb0fc6 0x2144de80ad0736))))) (q (q (q (q (w 0xd9c3b288cd028a 0x264c4ed85410066 0x10c4a08047001a 0x2e14099404780aa) (w 0x216088814503d2 0x36c443281fb01f1 0x3b44754835b0fc6 0xcc0888085119a)) (q (w 0x344c989db0a82 0x22b402a80431282 0x2d843344043808e 0x26f476285eb0b2a) (w 0x1e7440280250f8e 0x85478387671362 0x1fac18c901f0d3e 0x27dc3bc8ae3102e))) (q (q (w 0x1e4c3ca87970f32 0x25ec16f83ed0f22 0xd9c02186c7138e 0x14fc29c80331282) (w 0x96265800d1326 0x3c1c062805f0e0d 0x1fac82a901f032e 0x3ec3cb87990e46)) (q (w 0xb7c01283ed01e6 0x271c4bd844313a6 0xd9c00689930086 0x3bac26585370066) (w 0x7941798f94804b 0x11e0f880a5042e 0x17e4de82751dd9 0x137a056c1f120a1)))) (q (q (q (w 0x88c25480390836 0x3161798671010e 0x16b40628f950159 0x1a8c03b81f100be) (w 0x219400d80470132 0x10c0c88537004a 0x17e02a80330af6 0xdc4179808f01a1)) (q (w 0x13dc14188571a8e 0x7840558183030a 0x1dc0f8835303ca 0x41dc228408f89d6) (w 0x13dc383840f01f6 0x2b8c3f5901f1e0e 0x1e4c3ca87990ef2 0x35bc1f3813b09f6))) (q (q (w 0x34c275808f0736 0x11c04c805f12fa 0x271c4bd89d30992 0xd9c0c8857b0086) (w 0x219402a801b0a6e 0x264c0198941004a 0x14dc0218443001a 0x14a40d140259dd6)) (q (w 0x1d3c18c821d02ee 0x1d7c07d869f0b92 0xe8c1ce82dd0e1a 0xfb479984290e76) (w 0x1d1c4fa8a2d07ce 0x1f943f1879b0e2e 0xd9c26485830fde 0xaf480c8442808f))))))) (q (q (q (q (q (q (w 0x11c4e98eeb00bf 0x10c4e3897b004a 0x264c01989410376 0x19cc1384025801a) (w 0x3e245ba8ec305ea 0xc44187868b076e 0x90c0f183d70676 0xe2023c145148a)) (q (w 0x406404981150836 0xedc03a8223008e 0x94023c14507ca 0x4232012c04300aa) (w 0x23e4e984ab00ae 0x2e64315839b1559 0x1db2049c3e11c9a 0x99c347889f0446))) (q (q (w 0x194419c833f1b8a 0x400c4de82d503c6 0x1a8c371862b13c2 0x27d42a18eeb0992) (w 0x24c43280770fc6 0x1e6c3f48817011e 0x274c2648df30fde 0x94466815b1282)) (q (w 0x10c006899306ce 0x26602a857b0066 0xe40f1841d0be1 0x88c043826704e2) (w 0xe61798077022a 0x27d44c9854313c1 0xa7c14e8c5c810f 0xe444f833d04ce)))) (q (q (q (w 0x1dc04c89cd05e6 0x1e6c1b3809310ca 0x78c3f488170fde 0x15c4d8869b13b2) (w 0x1f8c0478087137a 0x56c4a084c91be6 0x10c02a8025119a 0x15ec00689930066)) (q (w 0xb54801403993a6 0x88c2e782670c56 0x227c28687090cc6 0xcfc347830f0622) (w 0x26f40f185430672 0x10c02a808f010e 0x274c2648df30fc6 0x94466815b1282))) (q (q (w 0xe400689930066 0x1a6c4ec80390daa 0x21c4de80571362 0x274c2648df30fc6) (w 0x23340ad89410086 0x344c98033004a 0x2662988a4e8073 0x26c41db8123025d)) (q (w 0x1974363892f12c2 0x109c04c89d90dca 0x15401c8141137a 0x56c4a085430086) (w 0x264c0198025119a 0x6c5f94025801a 0xb7c23a886510ae 0x25ec51683ed0ed6))))) (q (q (q (q (w 0x26f201cc1e9138e 0x11ec42b87c7131e 0x1fac2c2876908ea 0x25ec3ca879915c6) (w 0x274c264857b138e 0x2ae29f85390a6e 0x9d405a86550415 0x215c03f8be1000e)) (q (w 0x1abc06e8efd012a 0xd6c4f181b92086 0x15ec1f080ab0072 0x1ac429f853903d2) (w 0x2aac46685370122 0x1a8c4c989d30066 0x22b400681110086 0x3efa01cc055004a))) (q (q (w 0x44401c8f9507b2 0x23340f480430d46 0x264c4e980331556 0x15401288ad001a) (w 0xf201cc9411dd6 0x6c061811102f6 0x25200dc07703d2 0x6e4821870d002a)) (q (w 0xd6c1b289e31e72 0x25ec43284cf20ce 0x2aac46681e9138e 0x10a479989d30066) (w 0x44402186a31326 0x15401288ad001a 0x4064046803c80ff 0x1fc03b801b0186)))) (q (q (q (w 0x7a4021857b0222 0xcc4a08aab119a 0x22b4006899313a6 0x3bac01c8055004a) (w 0x13242c187e313ea 0x377200dc03913a6 0xcc2bd80931886 0xe602186a313a6)) (q (w 0x7ec03b80b901ed 0x9f434780e2807b 0x23c419c833f04ee 0x377401c86050daa) (w 0x26f40f1803d10ca 0x1fa43cd8817010e 0x23346f987ef0fc6 0xcc3518111010a))) (q (q (w 0x94456857b1326 0x15404789d30992 0xe600680430036 0x21c4de80571db5) (w 0x11c4668df30fc6 0x15400d803913b2 0x132400689930086 0x39e4466401b93a6)) (q (w 0xaf468b835b01ca 0x22b40218eeb1326 0x2504006801b004a 0x424775400d8066) (w 0x9445680430036 0x145402a400d801a 0x2562006c00d1346 0x18a200dc9d902ae)))))) (q (q (q (q (q (w 0x9613885a505e2 0x2de2019c2e704d5 0x9dc05d403980d2 0x10e26d800a807b) (w 0x18640458be70cf9 0x61a023c27705f6 0x3204423805d029a 0x2d6c627810f1d12)) (q (w 0x22442d3840f0142 0x1afc4b385eb0b2a 0x22ac44d88b1114e 0x1a64006405589ce) (w 0xca4001825a801b 0x36c429b85fc80af 0x1fe2b6889480ef 0x10664280410f4d))) (q (q (w 0x252a042c9c3137d 0x90c19c4087851e 0x21e04389948117 0x2360b1845b1289) (w 0x1542047c23d0255 0x58c44640919d12 0x132c03b409383b6 0x24cc00c894480ef)) (q (w 0x5a41258452812b 0x277400c89948157 0x22fc00c88d0815b 0x257400c894a816b) (w 0x1fac03480768173 0x644d340779052 0x2dc411940c3930e 0x3167b5854904de)))) (q (q (q (w 0x3464c68019139d 0x256a06ec5571285 0x202c3b540e18b72 0x38e80f872b1ab6) (w 0x261a072c62b17ed 0x2344d34087810e 0x23605680870032 0x3c64da80191311)) (q (w 0x3ce4c8801913ad 0x154207bc257075d 0x351c0e680a1112a 0x95c4c640f989ce) (w 0x3f61738ba681f7 0x2e2043c027010d 0x64450408d811a 0x158c03341019162))) (q (q (w 0x157c2dd8e6680cf 0x41637585ab09a2 0x4265ca8d7b0015 0x4364da8df51381) (w 0x8a40a3844b1d15 0xdf43614111801a 0x9c1ab4115801a 0x4ae00685130056)) (q (w 0x18ac2f5824713fd 0x19e41d38e63137a 0x99a099c4c90a82 0x224c16285a504ca) (w 0x406462986e30d76 0xe5c1bf82291f2a 0x1c244de413d801a 0x292440182370842))))) (q (q (q (q (w 0x233409c8543066a 0x132409989db027a 0x341cb837f0616 0x44ac4e989410716) (w 0xc0c191844b17da 0x45c11481110712 0x4ac4ac8993001a 0x340ae802b0a26)) (q (w 0x382c2da8d528057 0xdd4565861311aa 0x6c4636868f195e 0x284c3d8831f01be) (w 0x20a41ad879b0f12 0x18c140882b1042 0x272c4bf85dd17ea 0xe9c32e802b111a))) (q (q (w 0x4460068229015a 0x351c141800d0575 0x245420885ff0c26 0x22ba095c00d0b2a) (w 0x26fc03181111612 0xac446812b0586 0x3405689951396 0x31e06389428223)) (q (w 0x344ca83e10222 0xe9c50182188223 0x208450980c70267 0x44442589d50d42) (w 0xf844e58995015a 0x31e006802b111a 0x31a088c5d91049 0x2ca2063c02b1cc2)))) (q (q (q (w 0x37c367832f18da 0x20ac3cd87890e72 0x4f61d386a10502 0x506425812b0585) (w 0x388a0a2c0c717f5 0x1eec587862b1e62 0x2142ca832f0f0e 0xe9c27c814704f2)) (q (w 0xac4468145026a 0x53446f89d4829b 0x536015888d028a 0x51c08282790109) (w 0x51427c80c7134a 0x5344ee802b111a 0x9345f2826a818f 0x394414d8a7d045e))) (q (q (w 0x2042f784890c52 0x44404285950bd6 0x223411480c713aa 0x340a284f90056) (w 0x2bdc1248f64818f 0xd6c076837707ce 0x20ac3cd81d5088a 0x37406682c30d42)) (q (w 0x22340a284f9018e 0x1542063c00d0056 0x9c402683770802 0x51c17f85c304d2) (w 0xc32026c00d0452 0x13243958de7034a 0x209c40b88290fd6 0x14444d241058c5a)))))))) (q (q (q (q (q (q (q (w 0x16643168e0b020a 0x50445780ad12fe 0x2a1472788211426 0x1344ea89950452) (w 0x2b600680c712b6 0x945448be50aa1 0x9d42f784891ca2 0x8a42ca85eb0102)) (q (w 0x11a40ea4105801a 0x4144df80ad1286 0x34063895b009a 0x13427c816c809b) (w 0x13600680c712b6 0x38c78a85a107d5 0x1bcc2c940ad874e 0x1fac0568877018f))) (q (q (w 0x20a4435879b0fe6 0x1a8408a882b1042 0x21fc54a88830d0e 0x18540a3812b1d16) (w 0x221443c82290a22 0x9c43e8019111e 0xbbc43540ad801a 0x1bf43c78c59151a)) (q (w 0x2224442887910fe 0x644478877074e 0x1444006802710fa 0x20ac3cd802710fa) (w 0x20a43f588211426 0x1d8a088c8891c9e 0x6947058ecf01c6 0x1fac4108a130c5a)))) (q (q (q (w 0x132441388171052 0x220c2f580708283 0x10c41e9886b0282 0x246443f8323160e) (w 0xf3c72781110126 0x21e411480ad1112 0x21f400c888f110a 0x34015804d004e)) (q (w 0x13b41e984448127 0xac43e809310ea 0x24e006804d004e 0x6ac53e86b91c51) (w 0x169c050810f015b 0x2f1411f410f8102 0x1fac071832d0eae 0x177427e89f70e66))) (q (q (w 0x1e543cc882d0a66 0xe9c1f382810f22 0x44600683290006 0x10843cf89eb08ed) (w 0x3bc28787610f72 0x28ec395901f01ea 0x1fac02b80a10f86 0x20a445d87f30f62)) (q (w 0x253435089671042 0x18044a987cb12a2 0xc27385990222 0x103c09585110652) (w 0xaa41ad8115083a 0x1a1c3618919072e 0x185400881471d16 0x46a088c00d0452))))) (q (q (q (q (w 0x113c2db84b90c56 0x1fcc3d8850f0842 0x208441480a1173a 0x2a046418bf5016a) (w 0x246408880b9021a 0x1b0c1ad839705d2 0x44343840f083a 0x18540a3812b1d16)) (q (w 0x139c11480270b32 0x22aa05ac00d0032 0x15ec37e8a8d0266 0x208450981d107c2) (w 0x43600680270d42 0x3437e8a8d1145 0x74409e810d0a22 0x9c35088211426))) (q (q (w 0xf8419480030032 0x2b600680ac821b 0x2040568071045d 0x8a42e88e550b2a) (w 0x18fa038c00d09ce 0x126416c801d0f46 0x4046f38a25092a 0x294437e851b151a)) (q (w 0xc2bd8bcd0992 0x1ec4415879b0652 0x209c40b88290fd6 0x3cc06883e10d42) (w 0x269a00ec00d004e 0x1664086801d0a22 0x13405a80710032 0x2bac020401d8126)))) (q (q (q (w 0x294407a80ef0a8a 0x379c02b81410e56 0x1bf42648a8d1136 0xca4001802712ae) (w 0x1a8441487eb0f62 0x29a020c00d0af6 0x22ac31682b50992 0x1dc076805700aa)) (q (w 0x10448c8b070646 0x8a42cc857b052a 0x20ac3c4801909ce 0x20a43d888211426) (w 0x1c43508827102e 0x8f41414041801a 0x143c27a827b0692 0x230424d8153112a))) (q (q (w 0x139c4cd862d0426 0xc2c218912b1342 0xc8c08f855105da 0x34114891914fa) (w 0x9345f2826c80ab 0x154402a80a78bd6 0x29f42188323023e 0x34114894d1232)) (q (w 0x13405a80410a22 0x99a020c01d0126 0x198429b81231a12 0x15445288af705fa) (w 0x1dc076811f10d2 0x23448c8a7d0646 0x7402080b901e6 0x9c05a80710d42)))))) (q (q (q (q (q (w 0x139c0498229009a 0xf0200ec00d0032 0x1b82020c00d10aa 0x34174824500da) (w 0x5dc00b80aa80ab 0x117c3dc873d13d6 0xa041d0901f0e56 0x1ec4415873902fa)) (q (w 0x34c49688290fd6 0x1ec451d80550aa2 0x208441488510fe6 0x24d43808bf500ee) (w 0xc49c80951132 0xd6c48c83970082 0x103c20e81150d86 0x4ac74580110d0e))) (q (q (w 0x9c2888615028e 0x4600684e70452 0x13b422283cd091d 0x3bea00bc00d0612) (w 0xb6407180419572 0x160c54682511132 0xc2bd84c90dfa 0x1fac415879b127e)) (q (w 0x1c600683e11052 0x6403885111269 0x24fc7278027012a 0x14dc6b0850e8033) (w 0x294433081230136 0x2bdc2a881f5014a 0x3b408f88b910a2 0xc8c59b912b00ee)))) (q (q (q (w 0x24d453e8b070862 0x6449685111232 0x24fc04a87191c9e 0x7407b8011002e) (w 0x8a4026802709ce 0x145a008c00d0126 0x9c008802b04be 0x2c40674019809a)) (q (w 0x118c330858f05ce 0x2a3439381ef0f02 0x140442c8b0906fa 0x17944af813d1222) (w 0x2644727882b0f36 0x216200ec00d004e 0x39c589800b04aa 0x298c373855906b6))) (q (q (w 0x2cc4c3801d132e 0x1e243cd8d8f117e 0x9c4c88e4f1056 0x15c5178996803b) (w 0x2c1c19188a101da 0x742dc80871232 0x644c88e4f1052 0x8a402680270056)) (q (w 0x3400880fb0126 0xa047b28af68033 0xe5c07682430bba 0x111404285b906b6) (w 0x374066866b03aa 0x8a404980110032 0x1c82008c00d009a 0x29f46318b0901f2))))) (q (q (q (q (w 0x2840484019801a 0x83a00ec4e7083a 0x34063404d8196 0x14dc025847080ef) (w 0x8f41228b3f04ce 0x37a462e82830c0a 0x2464176830b0d16 0x2762042c00d0452)) (q (w 0x4476440878022 0x4643dc408d89f2 0x1ccc3f58c59203e 0x1e6407780f51426) (w 0xf9c02887910f2a 0x45436188ad06b6 0x3a2c4de8687068a 0xe9c30a81470256))) (q (q (w 0x8a44e3895913a6 0x276c00680170006 0x5c4a089d30c96 0x4c466b4091801a) (w 0x248445480f50a5e 0x2132049c35b00a2 0x2ffc2b84095801a 0x25407684f504b6)) (q (w 0x127429d80930992 0x271c4de84ab0c5a 0x22b426483a7060a 0x15ec36386fd151a) (w 0x25044ac80910cba 0x8a400b8003011a 0x24e0068011010e 0x24c2ca85eb021d)))) (q (q (q (w 0x139c1d38a59119a 0x256400b89410452 0x21c04680910992 0xca049c00d0022) (w 0x91469c886500ba 0x2334141812d0dae 0x6fc6f4840f0b3e 0x1c8400c8327022a)) (q (w 0x197400b89411612 0x66006822914fa 0x1e440b28f1d1639 0x1e1c4fb87370fd6) (w 0xce09683a51b1e 0x177c16285910bd9 0x1b8c2cf8cad12fa 0x3e5467581cd207e))) (q (q (w 0x8a427386210506 0x2334483800d0d46 0xc2c89585610066 0x19742bd831f0d1e) (w 0x8a453e80171282 0x1a8c2558019115a 0x344ac80910992 0x195c162804c812b)) (q (w 0x178c0278d61086a 0x187c04f8f950182 0x22542b88de90bda 0x23342b784f5195a) (w 0x25408f897d0066 0xac53e8019115a 0x5c4a0822909ce 0x132432e89590af6))))))) (q (q (q (q (q (q (w 0x12ac04989db0d46 0x44043808d0122 0x13c0264019801a 0x137c2f690510b0e) (w 0x7342328c77195a 0x44015818d19d6 0x15bc7ca86e31d36 0x99c0368864809b)) (q (w 0x42c08f8f4912fa 0x224c162804d01da 0x15bc7ca903f0dc6 0xe5c4568033119a) (w 0x641ad837d06fe 0x15ec00b89410452 0x256404680910cba 0x4404989db0d46))) (q (q (w 0x25f200cc00d010e 0x2d640568283091a 0x17ac04082750d26 0x24c4ed80190b2a) (w 0x8a404384e70022 0x18b40424019801a 0x26f4255881913b6 0x1dc4e984c909ce)) (q (w 0x29f4191811f12fa 0x29c00682291232 0x10c4191811f12fa 0x4400c891914fa) (w 0x4740068229010e 0x17a44be40198022 0xe5c1bc810b05d2 0x7542228147079a)))) (q (q (q (w 0x19e44a089d30612 0x13600682291bfe 0x289c4a0807d13a5 0x150402689bd019a) (w 0x302a026c00d0452 0x7dc1e683971ffe 0x2504466830903aa 0xc6c43285370aa6)) (q (w 0x274c4de8c0715be 0x2ba03ec00d02e2 0x6cc0848be10cc2 0x7dc1be87811076) (w 0x163c69f4085801a 0x29f4426866112fa 0x340fb81710452 0x21c1ad88a8810f))) (q (q (w 0x8a40b8808517ba 0x17bc066894104ea 0x342ca85eb172e 0x25f405280bc810b) (w 0x2c240858b6717ba 0x9d4114808501da 0x7dc2ca85eb172e 0x25041d38b5110ca)) (q (w 0x340b889d3019a 0x250409a8a19119a 0x1344d1807d019a 0x644c9802b1116) (w 0x136006801113b2 0x2ee439b852f02a1 0x2ca03ec1351402 0x285a042c0190056))))) (q (q (q (q (w 0x10bc70987910e5e 0x4d44de84ab084e 0x411c15489411b72 0xe5c1d888ad13a6) (w 0x1b9c406892f0ab2 0x276c04289a314c6 0x222c4bd89c7009a 0x276400c89930056)) (q (w 0x364006801112b2 0x64008802b13b2 0x341ab887c8023 0x64289813e8033) (w 0x2f541cc40198022 0xae006814701ae 0x256201bc541006d 0xc8c1ad80370d2a))) (q (q (w 0x341148011022e 0xde00c8011027e 0xdc3df8515027d 0x6600c84f90022) (w 0x4400c815d027d 0x20e42d34019801a 0x4435885eb0102 0x12201bc00d0452)) (q (w 0x42024d03f1a8e 0x1245c0404d8d2a 0x45c5f68bf11446 0x198407e4049801a) (w 0x158c58481070bb6 0x377a042c00d03ee 0x1fcc07240878272 0x14dc3f182370db6)))) (q (q (q (w 0x26414b858504ce 0x22b41cc8531007e 0x109c04388cd0092 0x274c4de84ab0992) (w 0x1bfc01b869513b6 0x112c3df830b0056 0xd5c1818bed0646 0x57411485130a2a)) (q (w 0x6400886b1022e 0x66008813f001a 0x154420e80731985 0x7ac023828300aa) (w 0x8a45848523064e 0x4382015c00d028e 0x345ad8e8d1eda 0x11e0068a84807f))) (q (q (w 0x2ccc3d986b31a49 0x4384678802319ee 0xac4328eab0996 0xca4001812d119a) (w 0x22b41d380110d8e 0x13409589bd0db2 0x2332024c00d0032 0xac3f58843018a)) (q (w 0x3aac3c3878906da 0x5a41a58e351ade 0x271c19480030092 0x44363812b137a) (w 0x13445683a70032 0xf9c5b88f5a8093 0x1fbc4a4805598b2 0x27dc3f98a130f32)))))) (q (q (q (q (q (w 0x1cbc39a87370e72 0x271c19480030092 0x4ac4de827f074e 0x28a024c04d0022) (w 0x201c00f82d70eb6 0x1e6c39280df19de 0x11442d78e5c80e7 0x8c03987b31086)) (q (w 0x3aac26590e119e2 0x4c4466802b10ca 0x271c1948003025a 0x4ac4de827f0d8e) (w 0x13445680190022 0x6f2011c00d0092 0x64755844d0056 0xae363812b009a))) (q (q (w 0xac00c802302d1 0x8e02688ad0092 0x1e643f783ab00a9 0x1cbc39b87391426) (w 0x3d405b402b84fe 0x8c298836f00a2 0xf841d386fb0056 0x271c19480030d62)) (q (w 0x1b1c09589bd0032 0x8e02689a30022 0x32b4645850300f1 0x9f41e385890592) (w 0x9a42e1827108ce 0x256402382ff0176 0x57c19480110046 0x1e2c02680191346)))) (q (q (q (w 0x340958229028e 0x32451180f88047 0x6409688cd0a46 0x177a015c00d1612) (w 0x1b84069897d0e22 0x18475580050afa 0x5a40b288a500ba 0x139c00c83290006)) (q (w 0x2c2419386ef0256 0x34114804d115a 0x6a411c8f588093 0xc5b489df04de) (w 0x215a028cb710652 0x1214511897d0e22 0x1fbc02888cd0a46 0x1cdc39c89f70f32))) (q (q (w 0xac1a580490e5e 0x22b458483270dde 0x4ac4de84e7138e 0x8a40a3878b124e) (w 0x3400c8011009a 0x79c14581a08057 0xf9c5cd839b1e72 0xdbc298879b0e8e)) (q (w 0xc7c4cc81e68093 0x1694142868f1f2a 0x2dc435b86050c22 0x13d402487ef106e) (w 0x12042f180c91002 0x4b4098850f119a 0x1ac42cc8123024e 0x139c4e383290006))))) (q (q (q (q (w 0x51c3c589270256 0x64400c83e10452 0x274c015836f0a62 0x1260068011009a) (w 0x29f202aca6516d1 0x1644be8259112e 0x23342428cad0a1e 0xca4358823700aa)) (q (w 0x249c09584e70032 0x13411481470f16 0x441b7819107c2 0xc043704055801a) (w 0x166006805d1d56 0x15402c804902d1 0x6402689d30056 0xe741d185c48093))) (q (q (w 0x1fbc35b83e716e2 0x1ce414688330f32 0xdbc02487310e6e 0x442cc802b0a62) (w 0x34da015c04d13a6 0xac4ac82ff007a 0x4ac01189db124e 0xca44e981470f16)) (q (w 0x3402689a30452 0x210c26387c08047 0x28e4501860d0a76 0x12ac4de81ad1576) (w 0xae2648305138e 0x16542f5801d0bdd 0x2a7445685230056 0xc5a783a7119a)))) (q (q (q (w 0x8c26480110652 0xae006804d1346 0xd6c72281eb03f1 0x100c345831f045a) (w 0x23342b785ed0842 0x641148123025a 0x4435883e10dfe 0x2c2401589db0cba)) (q (w 0x3402680230956 0x1fac2938b1c807b 0x1e143c3836d102e 0xca40018d8f02ce) (w 0xd840f240498992 0x15bc0f58cad014a 0x34c4be8049119a 0x18475580050afa))) (q (q (w 0x5a40b288a500ba 0x276c32e83290006 0xf41a584ab0056 0x268c0118019115a) (w 0x3402689bd0022 0x1c8429180f88093 0x1e643f78051119a 0x1cbc39b873913ee)) (q (w 0x70c01e834b0092 0x644d189c7137a 0x4435883e10dfe 0xac4ed80230cba) (w 0x3402688ad1612 0x741ed86de807b 0x29f46a385610c52 0x207c01b85ef0912))))))))) (q (q (q (q (q (q (q (w 0x1ac42ca85eb0102 0x7600682290022 0x1e6c39c86d9043d 0x2a7445983a30fde) (w 0x276c00e89bd007a 0x1ac41f086ff0056 0x644e383290006 0x8c26480110cba)) (q (w 0x75a00ec04d1346 0x3dac50186650a76 0xca4001862d1472 0x178c28186f48057) (w 0xf2c2b785ed0842 0x12ac091812d119a 0xbf48298266807b 0xf40b4805d1d56))) (q (q (w 0x205c1b9802b13b6 0x1ce44198a1315c6 0x1f8c3f387e90f12 0x14c445987ef0fca) (w 0x41445684ab137a 0x132400e8959008e 0x1ac44d180230cba 0x271c11480190022)) (q (w 0x264c288800d009a 0x57c897401d809a 0xae00c801d0047 0x9a201ec00d12d9) (w 0xbfc2e182712036 0x34114803d028e 0xd6c5ca80e88093 0x1e4439783e702d2)))) (q (q (q (w 0xe9c4668d3503de 0x3458481351432 0xe944fd8e8c80a3 0x19c24188cd10ca) (w 0x4d402889db208e 0x276c3b988cc80a3 0x1561cd83a7074a 0x4d4028878d1add)) (q (w 0x15400c801d0022 0xac0a382290f16 0x14aa028c00d009a 0x5a43af8e6b1622) (w 0x34d46b7872f06da 0x4d41a583290006 0x21947558c0880ab 0x3e4c2d485db081e))) (q (q (w 0x6e418f88ed0d1e 0x2c244e980110d62 0x403c0424059801a 0x7bc02c835b03f2) (w 0x1541d288cd1446 0x8a400888ad005e 0x276c0158135138e 0x109c6e782390636)) (q (w 0x274c255801d0032 0x3402689bd00a2 0x183c0cb82928057 0x1d8c10882dd06e6) (w 0x2d7c07a8c1d0ea2 0xac1b7884f1066 0x10bc2138dcf0472 0xc2cc84ab137a))))) (q (q (q (q (w 0xd2c4e989c70652 0x4d4008804d00a2 0xae0068019003a 0x133416f862b1cb5) (w 0x5a443285cd0e6a 0x9ac02e8661009e 0x29f414d822f049a 0x17bc30284890c52)) (q (w 0x16542f58081006e 0x8a400886b10056 0x274c00e8019026a 0xae006804d00a2) (w 0x5a437a805d001d 0x8dc709872f0f52 0x12ac4de84271b9e 0x2f94012400f826a))) (q (q (w 0x2042f7822f0912 0x4435885950bd6 0x3c0068229007a 0xac4ac804913a6) (w 0x64114804d003a 0x3ac4c1400f801a 0x46124826904da 0x23144c1823d04cd)) (q (w 0x9240ea822901b6 0x10644454019801a 0x34026800f1282 0x13400b8940803b) (w 0x394c5cc4017801e 0x3ac36e88650dea 0x51c4e980530736 0xd6c4be80110ba2)))) (q (q (q (w 0xf3411481d5007a 0x264c213801d0612 0x250406689bd002e 0x46006804d001e) (w 0x8a400c803d12f9 0x3c4a08309079a 0x34026801112b2 0x154403a8358801f)) (q (w 0xe5c3a682828023 0x9c41368391048a 0xe5a00bc00d00de 0x1d4089826d048e) (w 0x40c00b85510022 0x341764011801a 0x660068302802f 0xc8a00ec00d063d))) (q (q (w 0x345844025801a 0xbe006810a8057 0x86a01bc00d023d 0x341844049801a) (w 0x13e006830a809b 0xdf2028c00d1231 0x3453b4053801a 0x166006838280ab)) (q (w 0xf02033c00d072d 0x3422a4073801a 0x206006852280f3 0x1a0a042c00d1251) (w 0x34394408d801a 0x24e00683748123 0x1d4a04ac00d145d 0x340024099801a)))))) (q (q (q (q (q (w 0x26e0068cf0800b 0x2f2a050c00d11e5 0x344f640a3801a 0x29e0068a8c814b) (w 0x2eaa055c00d1609 0x345df40ad801a 0x2ce0068b06815f 0x2a2205ac00d1591)) (q (w 0x3415140b7801a 0x2f600683d28173 0x1c82060c00d0b7d 0x343b740c5801a) (w 0x32600682f8818f 0x45a009c00d0025 0x341c240cd801a 0x346006815c819f))) (q (q (w 0x89a069c00d08d5 0x3411040d7801a 0x36e00685f881b3 0x14f2072c00d0225) (w 0x341e840e7801a 0x3ce00684ec81d7 0x98a07bc00d08d1 0x3444040f9801a)) (q (w 0x36006827a81f7 0x121c061c0c31345 0x1ce039806681fb 0x10e06584d50085) (w 0x2a2a065c00f1871 0x3c30e800f0a26 0x233c4b389428203 0x41634a8eda8207)))) (q (q (q (w 0x259c6eb4107801e 0x3c084c931001e 0x24b44b388ba8217 0x22b459086aa821b) (w 0x40c3c8872f0166 0xe9c09681071ae6 0x4340858941119a 0x40e00781fd0202)) (q (w 0x42e00785131df1 0x1a5c0078b5b10b9 0x3a2467980d2821b 0x174475b89ff0b9a) (w 0x8dc29b862b021a 0x24c66782531c16 0xf9c65781d10512 0x1e6c3c48a1301be))) (q (q (w 0xe9c273882b1042 0x16a069c00f081e 0x274313843917ca 0x5400f800b0aa2) (w 0x4c411b8ed514da 0x2714636832d0246 0xe9c3c487390e4a 0x7e16b86a10ba2)) (q (w 0x3a243478cf30039 0x108429b862b0b8e 0x210c2288db11cba 0x103c27387b30fde) (w 0x7c06f401d8996 0x132c034801d0f36 0x21742e88eb717ea 0x7ac06986970d42))))) (q (q (q (q (w 0x14c63180c50122 0x139c0c8802b0102 0x20ba00fc00f0d62 0x208450981d100c6) (w 0xcba02dc00f0d42 0xe9c367832d0106 0x210c68583de80c7 0xd7c03187890f76)) (q (w 0xe9c06f83e70512 0x18e00786971356 0x397407a80452219 0x15c636832d065e) (w 0x1e443cc89f71426 0x16b434b89ab00c6 0x7c02d8eb70462 0x375c00783a70196))) (q (q (w 0x1d8a00fc00f0006 0x3b6a022cb710916 0x5404d405b801e 0x1ce423a816b083e) (w 0x34e43d987690262 0x33dc29d85451666 0x7ac43284370996 0x31404880e9081e)) (q (w 0x271c273819118c6 0x315a031c00f13b2 0x1d7c24081690002 0x31b46578ab911aa) (w 0x37c14487890e72 0x61d383e706be 0x1a60718caf1571 0xf9c06f80010fde)))) (q (q (q (w 0x24ec6604083874e 0x3d478e8ab90b02 0x1fac02b80e3203e 0x210c42087890137) (w 0x271c03188ad0106 0xd6c06f805b13a6 0x222031c3a707ce 0x5400585510c4e)) (q (w 0x48c0988ed514da 0x1e244e28c6d199e 0x219416b8093003a 0x31404880e903d6) (w 0x644015808118c6 0xa244ec89c709ce 0x175c4de85d106b6 0x7600783a71362))) (q (q (w 0x1e24000809b1081 0x61d383e701be 0x43f7884300d1 0xf9c031801d115a) (w 0xe9c4e989c701be 0x4645c4400180b6 0x1fac02b901f01ea 0x36c44378450803b)) (q (w 0x5a443281230996 0x244074840f03d6 0x22b40298c63018a 0x1ccc3f58c6d003a) (w 0x1e543cc89f715c6 0x16c4ec80010f22 0x25044e389d3074e 0x40400184e7003e))))))) (q (q (q (q (q (q (w 0x3c30e800f0206 0x15c077801c8003 0x253c34b8958803f 0x7f4007800100af) (w 0x28c2a84001801e 0x3b444984063816e 0x134079806306b6 0xdc2a84069801e)) (q (w 0x3cc05c8081805e 0x62034c06902aa 0x2e2041c03701ae 0x20c5db8551005e) (w 0x4026806901e6 0x924033806280d3 0x39c7de833f0486 0x1a430e4089809a))) (q (q (w 0x53c05c4069801e 0x3cc0418551005e 0x1a44c3802f809a 0xbc4a540698002) (w 0x112000c00100d2 0x4cc038894319de 0x1fac16e82d903a2 0x20a4128879b1426)) (q (w 0x1794528882b1042 0x1b1c0858e4f0992 0x11600080030cba 0x282410f89e501c5) (w 0x1ccc636801c80d3 0x1e443ca879913ee 0x1f9c0988782803b 0x282416c80e300d2)))) (q (q (q (w 0x761d3801d01be 0x7445680a70571 0x25044e389b102ea 0x1b1c32e86fd008a) (w 0x187400780010006 0x600781fd001e 0xbc000800f00ad 0x2192000c00f0c3a)) (q (w 0x5a200ec05d1d46 0x1cbc2c183eb017e 0xe9c6b98b010f22 0x160c51b8252808b) (w 0x33c0f68a7080af 0xbfc37983f680bb 0x36450e406980a2 0x92038c07700d2))) (q (q (w 0x2462a8807781ae 0x18a049c0b7017a 0x18e02680f301ee 0x3c1f0869701f5) (w 0x3c03181088137 0x1be417f805c813b 0x22bc023803501b2 0x36405d40358132)) (q (w 0xfd42f883c7143a 0x320442382fd1062 0xc1f0803b007e 0x8c4350882b0e72) (w 0x4c048403f801e 0xd40598071007e 0x4e0318099016e 0xd62a8803700ed))))) (q (q (q (q (w 0x1ce440b8295003d 0x1a844158829104e 0x4c06580711dc2 0x27403180030d8e) (w 0x375c00780010136 0x1a54007800100c6 0xd605b80348027 0x1ef4007801302dd)) (q (w 0x3c76e4013801e 0xfe05980378026 0xb34352809f0085 0x1b462380a50d8a) (w 0xbfc0288035000e 0x32410680690de6 0x2d32021c0d100e2 0x18c4a083b50992))) (q (q (w 0x23342a4804313a6 0x3fc4de40479346 0x17601a84c91472 0x23c03f800d0a1d) (w 0x3a240a9860b0686 0x206c39c801e801b 0x10140068665103a 0x151474489bd0c5a)) (q (w 0x132402e85370a76 0x25ec2738035211a 0x222c02889b1138e 0x6ec03c89d301a2) (w 0x268c0218047001e 0x22b400080371326 0x1d72000c013007e 0x3c4d8800d804e)))) (q (q (q (w 0x117c3a581c68027 0x1f3425082b70476 0x175c52183450996 0x14bc58182e5084e) (w 0xc2a084f90a52 0xe9c45689c70652 0x4466813912b2 0x4c46681390772)) (q (w 0x7e00080270166 0x52c85680670125 0x12e4432806b03e2 0x376c3f185831b62) (w 0x15040668027003e 0x31c013888b0002 0x4009869b0002 0x7c00689d2803f))) (q (q (w 0x1a6c070400d8002 0x346ff894f12b2 0x36007800109f2 0x19c141804f0169) (w 0x7e1a8807b01d6 0x173432c84910879 0xaa4123864705b6 0x19c02b8e6314aa)) (q (w 0x219404984cb06b6 0xd4400f806b00de 0x9c4ac89bd074e 0x4006854109f2) (w 0x406380271116 0x3401389d2801b 0x4c34d8001018e 0x23a4070400d8002)))))) (q (q (q (q (q (w 0x125c3ba401389f2 0x160c1718e8f0b1a 0xa241588b010e26 0x308c1d388a9008a) (w 0x15044e389591aea 0xde09a83290006 0x3401b86950025 0x9c063400d8002)) (q (w 0x36c44f80728027 0x4c445894101f2 0x41c0068001018e 0x4e0078c36801b) (w 0x90c12480670069 0x4011800c806f 0x2564013895a801b 0xfe04b888a8047))) (q (q (w 0x2762021cc0113b1 0x3744a040138026 0x11e4b889d2808b 0x400680d1225d) (w 0xdc07380c0801b 0x342a08194806f 0x26ca028c0010046 0x15e00789b1142a)) (q (w 0x1dac05682a90081 0x13143c887e30e56 0x150451c8f470042 0x484578402181ce) (w 0x271c4568021137a 0x4c01380a712f6 0x3432e86fd0a82 0x11401180570d8e)))) (q (q (q (w 0x41c00084f900a2 0x74c01b80448027 0x427c803f0086 0x41400980d1001a) (w 0xc74500400d801e 0x35bc217872f0472 0x109c2eb8d351b9e 0x121c0004013826a)) (q (w 0x362888001801a 0x222010c5150001 0x70410f40239ffe 0x3c006861c806f) (w 0x10634b8056801b 0x10e34a800d09f2 0x2028c00f1362 0x10c00684f90252))) (q (q (w 0x1a6c0284057801e 0x146021805713b2 0x3202bc0431db5 0x20c01188cd1d6a) (w 0xfc00d8051009a 0x10c00089d90042 0x60078057001a 0x3c4d8891301e1)) (q (w 0xefc4ed400d8002 0x1a5c000899313a6 0x150c097401b801a 0x4e405980fd115a) (w 0x9c02288cd0a2a 0x3400d84f9007e 0x3200dc001018e 0x21c07e40218d2e))))) (q (q (q (q (w 0x40808027119a 0x13e401f80450a2a 0x6e063801b0202 0x8e000805f13b5) (w 0x2c4122903f1619 0x1bc02780d90506 0xd405a80250286 0x9c4018900a804b)) (q (w 0x7c40358125033a 0x145416a82df10ca 0xc601380230166 0x18ac207869109ed) (w 0x1fcc57190db0f8e 0x13243c8879513ea 0xc41f68035884e 0x941ad806707b2))) (q (q (w 0x3f401180470be2 0x14544ed80b3010a 0x13e401f802700aa 0x16b41f0801b0202) (w 0x400780c7001a 0x2c2b480aa8037 0xaf4372808d1fd6 0x113c00480288047)) (q (w 0x160c2078d910a6e 0x1ebc3f580c5022a 0xcc3c28787115a 0x25040af88cd1b1e) (w 0xefc4e984c90d46 0x26000800f13b6 0x1fbc58e85550b05 0x18c46f0821f0e72)))) (q (q (q (w 0x450487b70992 0x1ce46ca8036804b 0x307401287fb0f12 0x1f62012c6d91412) (w 0x2c742c18de70a52 0x1e643f987eb1bc2 0x2cc45680250f22 0x174c26480090376)) (q (w 0xefc28889d30186 0x271c00d800d0006 0x276c4c9894113b2 0x3c72012c0010042) (w 0x2f8c74e8fad0f22 0x22940024027874a 0x3a747d6872f0aea 0x1609a8543004e))) (q (q (w 0x289460e84c500f9 0x7ac05740279412 0x3b401a4029801e 0x4c013807d0736) (w 0xe44328029115a 0x11c40184c90a72 0x1421188cd0046 0x175c213842f1346)) (q (w 0x9427c81350406 0x271c4ed894113b2 0x34001801b0042 0x3434d8001001e) (w 0x15440428b82800b 0xf840178040801b 0xf540454013800a 0x1b809a)))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,127),(1,1491011),(2,12214657089),(4,5131981998952719834858917265416217),(5,14631420108),(6,631417731428726135555041050756),(7,229),(8,9445872504000579141785),(9,68177841938497),(11,12617924772),(12,11946721428),(13,17114259631),(14,48060446708989380836589577),(15,1139543212379283592),(16,121),(21,1286293),(23,14429978807),(30,1343635),(36,160531650748420),(38,1499315),(41,16980091037),(44,12617965732),(45,1024120),(50,12101573076290526912517),(51,16980091054),(55,10268778631),(58,10268778629),(64,1220742),(65,1458309),(66,1148555906574942356),(73,12617564184),(74,17114833089),(80,11946803357),(84,631421964108125504529765884063),(87,1148557008502522013),(89,2072733),(97,123153758814294),(98,14430011549),(102,1253525),(106,193520556761167),(108,1417381),(114,12617719941),(128,704536),(138,139105000063133),(140,119996218070701036592578564),(164,100615582834820),(165,716156463324733575),(229,4219177004745284363123610434470021),(241,15503646887),(257,1139536065151549495),(259,1002816059063748978364282757126),(274,10810269444492654731308),(292,12282290311),(302,11208532105),(304,11879620745),(345,4169432588350281605159),(348,16912416869),(411,7047507517102942773384),(424,16175145191),(529,53332153065494),(559,15053020595190753755202),(585,15348200035464847679556),(607,1585329197751590943),(625,1148557009375576279),(632,11438305440069153112070),(656,12101532542245418876933),(680,9798992004),(715,15436906723),(902,1823994134176776196),(903,1842008532686258180),(921,3449113),(924,3547417),(943,1783483730447679532),(949,14942340130748496445506),(973,3547457),(1004,2555846082063747991168796903096350),(1013,3514721),(1014,2150175606465101724096830399414301),(1016,3416421),(1081,72543150154257864512987270),(1106,153933305790469),(1137,131957302001805),(1254,140200551833772),(1263,1441187618913443871),(1275,3383607),(1284,122113314206249757130022941),(1298,53171412006152339592386521244270780445),(1323,436896997979709462),(1334,8523364151436311257238),(1371,1139532766213980314),(1393,3449161),(1418,436899197472710678),(1422,193521630584924),(1440,34156139369260889183625233),(1460,11437274089914821238809),(1470,12102009949646054219855),(1496,963857191877664901),(1500,3579082725447514112020),(1506,153934245339143),(1550,14942159953224739758086),(1575,12101573076292473487368),(1619,15975303740284385574934),(1736,130307430326404),(1810,9408924972660920205478),(1819,1441187618577842207),(1859,1080994217999245484),(1860,8523395679382683246727),(1886,139653278580857),(1898,30830043577577798159613956),(1906,9408965504507206557855),(1915,12101532540046865457220),(2057,633898146676441614016524451974),(2060,1148540514217484408),(2063,193520556679197),(2096,1441214007528112145),(2118,131956697137257),(2199,15033630807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2717196 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x4a006c0810019 0xcdc02c40138d2a 0xce402589cd01b2 0x2840068249067a) (w 0x3600d804d0106 0x16b42cb800513b6 0x3c000801307c2 0x3c0008ebc800b)) (q (w 0x190c27182b88027 0x276c00289bd1362 0x3c00080211326 0x72453688728037) (w 0x12240db80070012 0x45402988e31b22 0x26f435180af018a 0xac2738101000a))) (q (q (w 0x264c84685110186 0x3c010801b13b6 0x844d882b90002 0x329c3f74007801e) (w 0x1fb40c984bf0a8e 0x3bc39c81188013 0x2c745dc87ef01ea 0xd7c16c875f0012)) (q (w 0x13244ef8e3706d6 0x3b52004c3a5025a 0x22945e282b301de 0x27dc3998b6902ca) (w 0x4b400487910f2a 0x12411290608013 0x2adc0e5859b10ca 0xb400584df0fe2)))) (q (q (q (w 0x124c142829b002a 0x3a1c6c884890922 0x289430288e3081e 0x14bc29486c309ee) (w 0x2a403386a31362 0x139c744808107c2 0x30c00488cd0ade 0x22b44ec908d0a22)) (q (w 0x40400d89d3000e 0x276c00189c71282 0x844c98005137a 0x3072005c001001e) (w 0x565dc816900c2 0x1ce400a8131040d 0x28240058b1d0fde 0x22b44a089c70006))) (q (q (w 0x30c2648101000e 0x6c4e989930a22 0x1f62005c0010042 0x2c742c1852916fa) (w 0x1e6457187eb203e 0x3a24040800b0f2a 0x132400488cd0ade 0xc27385110186)) (q (w 0x144de8941138e 0x423400388ad13a6 0x276c4c981010036 0x16c00780010042) (w 0x404c71240078042 0x44037825d04c2 0x190c1a886e5003e 0x26f44ed89b10572))))) (q (q (q (q (w 0x222c00384f9000a 0x2600780010042 0x844d880b30571 0x4e452b400b801e) (w 0x2b8c77b40118992 0x1c3406a84150fce 0x4dc09d8a09144a 0x1c3a00ac5290a5e)) (q (w 0x160c22f84fb0a42 0x1e6457187eb01aa 0x14bc29480150f2a 0x5609b813b0992) (w 0x105462780650039 0x1e6c5718a090e1a 0x542c287ef0fce 0x1324091813b026e))) (q (q (w 0x271c4d88011119a 0xec2784015801e 0x14dc77280670126 0x1d5c4fb87eb0b06) (w 0x28943b587910f32 0x19c0a580928037 0x40645a08ee510ca 0x26c423a852f0c12)) (q (w 0x33400289bd13b6 0x7600780011116 0x542118b150035 0x742648005137a) (w 0x271c4a08011119a 0x26c434d89d90006 0x222c06683e1010a 0x423400588ad13b6)))) (q (q (q (w 0x8400489d3000e 0x1a001c001001e 0xc0af857b225e 0x13e410182b88007) (w 0x250400189a3000e 0xe00780211362 0x42cb800d1381 0x12c0404007801e)) (q (w 0x36400b8019066e 0xcf419c8013139a 0x141f0800703c6 0x392003c003009a) (w 0x260a48075066e 0x5c2a8804b066d 0xbc5d8804d007a 0x27341eb80d90012))) (q (w 0x26f40f1833d0672 0xc026800713b6 0xe00083e1000a 0x3c0008ebd13b5) (w 0x404a89d88003 0x26c434d800312b2 0xf0042 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h20 h28 h36 h44 h58 h64 h81 h92 h106 h108 h110 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2717196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,Z818,Z1659,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z247,Z3932,Z247,Z247⟩,(R u85 Z1073 85),Z1931,Z2909⟩,⟨⟨Z486,(R Z4026 u20 20),Z486,Z486⟩,Z1227,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3317⟩,⟨⟨Z654,Z4100,Z654,Z654⟩,Z1536,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,Z920,Z1765,Z2797⟩,⟨⟨(R Z323 u5 5),Z3951,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1110 85),Z1983,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z506,Z4044,Z506,Z506⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2320 101),Z3390⟩,⟨⟨(R Z695 u16 16),Z4137,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1557,Z2586,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z960 u20 20),(R Z1815 u100 100),Z2832⟩,⟨⟨(R Z375 u16 16),Z3972,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1157 85),(R u36 Z2022 36),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z541,(R Z4062 u124 124),Z541,Z541⟩,(R Z1393 u123 123),Z2388,Z3452⟩,⟨⟨(R Z746 u16 16),Z4153,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1584,Z2626,Z3677⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3913,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1027,(R u101 Z1889 101),Z2869⟩,⟨⟨(R u65 Z441 65),Z3999,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1203 u20 20),(R Z2060 u100 100),(R Z3262 u123 123)⟩,⟨⟨Z567,Z4084,Z567,Z567⟩,Z1504,Z2417,Z3522⟩,⟨Z773,Z1606,(R u36 Z2659 36),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3822,(R u65 Z21 65),(R u65 Z21 65)⟩,Z823,(R u101 (R u65 Z1698 65) 101),Z2765⟩,⟨⟨Z286,Z3936,Z286,Z286⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨⟨(R u106 Z492 106),(R Z4030 u20 20),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u121 Z1265 121),(R u108 Z2203 108),Z3322⟩,⟨⟨(R Z665 u69 69),Z4125,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1540,(R u108 Z2467 108),Z3579⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,(R u36 Z1774 36),Z2803⟩,⟨⟨Z333,Z3956,Z333,Z333⟩,Z1129,(R u101 Z1988 101),(R u121 Z3143 121)⟩,⟨⟨Z516,Z4048,Z516,Z516⟩,Z1341,Z2333,Z3415⟩,⟨⟨Z703,Z4141,Z703,Z703⟩,Z1561,(R Z2592 u122 122),Z3652⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3897,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R u36 Z1828 36),Z2840⟩,⟨⟨Z401,Z3976,Z401,Z401⟩,(R u85 Z1167 85),(R u36 Z2028 36),Z3231⟩,⟨⟨Z546,Z4066,Z546,Z546⟩,(R u85 Z1475 85),Z2392,Z3465⟩,⟨⟨Z751,(R Z4157 u124 124),Z751,Z751⟩,Z1588,(R Z2642 u123 123),Z3721⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3917,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1037 u92 92),(R u101 Z1894 101),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z450 65),Z4006,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,(R u121 (R u106 Z2096 106) 121),Z3294⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4088,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1513,Z2424,Z3539⟩,⟨Z804,(R (R Z1630 u16 16) u64 64),Z2674,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z836 1) 21),(R u36 Z1724 36),Z2776⟩,⟨⟨Z290,Z3940,Z290,Z290⟩,(R u21 Z1085 21),Z1958,(R u121 Z2944 121)⟩,⟨⟨(R u106 Z498 106),Z4034,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u121 Z1277 121),(R u108 (R u106 Z2250 106) 108),Z3328⟩,⟨⟨Z671,Z4129,Z671,Z671⟩,Z1544,(R u108 Z2479 108),Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z930 u81 81),Z1791,Z2813⟩,⟨⟨Z343,Z3960,Z343,Z343⟩,(R u21 Z1133 21),(R u101 Z1998 101),Z3158⟩,⟨⟨Z520,Z4052,Z520,Z520⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2345,Z3433⟩,⟨⟨(R Z719 u110 110),(R Z4145 u124 124),(R Z719 u110 110),(R Z719 u110 110)⟩,Z1569,Z2601,Z3658⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3902,(R u65 Z125 65),(R u65 Z125 65)⟩,Z980,(R (R u36 Z1840 36) u44 44),Z2850⟩,⟨⟨Z405,Z3980,Z405,Z405⟩,(R u85 Z1171 85),Z2045,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z555,Z4072,Z555,Z555⟩,(R u85 Z1487 85),Z2400,Z3495⟩,⟨⟨Z756,Z4161,Z756,Z756⟩,Z1595,Z2647,Z3745⟩⟩,⟨⟨⟨Z178,(R Z3922 u20 20),Z178,Z178⟩,(R Z1041 u92 92),(R u101 Z1901 101),Z2888⟩,⟨⟨Z462,Z4015,Z462,Z462⟩,Z1219,(R u121 Z2109 121),Z3304⟩,⟨⟨(R u108 Z609 108),Z4092,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1517,Z2428,Z3547⟩,⟨Z808,Z1646,(R (R Z2694 u100 100) u124 124),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,Z901,(R u106 Z1755 106),Z2792⟩,⟨⟨(R Z296 u69 69),Z3945,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),(R u37 Z1969 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z502,Z4040,Z502,Z502⟩,(R (R Z1309 u25 25) u28 28),Z2276,Z3341⟩,⟨⟨Z690,Z4133,Z690,Z690⟩,Z1550,Z2541,Z3618⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,Z954,Z1811,Z2824⟩,⟨⟨(R Z352 u69 69),Z3965,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1143 21),Z2011,Z3193⟩,⟨⟨Z531,Z4058,Z531,Z531⟩,(R (R Z1389 u92 92) u123 123),Z2383,Z3439⟩,⟨⟨(R Z723 u110 110),Z4149,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1579,(R (R Z2616 u49 49) u59 59),Z3665⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z988 u81 81),(R u37 Z1873 37),Z2856⟩,⟨⟨(R u1 Z417 1),Z3987,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1191,Z2052,Z3252⟩,⟨⟨Z559,(R Z4076 u124 124),Z559,Z559⟩,Z1496,Z2412,Z3506⟩,⟨⟨Z767,(R Z4165 u124 124),Z767,Z767⟩,Z1599,Z2652,Z3752⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3926,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1062 85),(R u37 Z1907 37),Z2903⟩,⟨⟨Z473,(R Z4020 u20 20),Z473,Z473⟩,Z1223,Z2170,(R Z3311 u124 124)⟩,⟨⟨Z645,Z4096,Z645,Z645⟩,Z1529,Z2434,Z3564⟩,⟨Z813,(R Z1655 u92 92),(R u37 (R u21 Z2710 21) 37),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3817,(R u1 Z11 1),(R u1 Z11 1)⟩,Z819,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z270 u5 5),Z3933,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1932 101),Z2910⟩,⟨⟨Z488,(R Z4027 u20 20),Z488,Z488⟩,Z1228,(R (R Z2195 u44 44) u59 59),Z3318⟩,⟨⟨Z656,Z4101,Z656,Z656⟩,Z1537,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,Z921,(R u36 Z1770 36),Z2798⟩,⟨⟨(R Z326 u5 5),Z3952,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R u121 Z3132 121)⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2322 101),Z3395⟩,⟨⟨(R Z697 u16 16),(R Z4138 u124 124),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1558,(R Z2588 u122 122),Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,Z967,(R u36 Z1822 36),Z2837⟩,⟨⟨(R Z378 u16 16),Z3973,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1158 85),(R u36 Z2023 36),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z543,Z4063,Z543,Z543⟩,Z1447,Z2389,Z3454⟩,⟨⟨(R Z747 u16 16),Z4154,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1585,Z2632,Z3680⟩⟩,⟨⟨⟨Z152,Z3914,Z152,Z152⟩,Z1028,(R u101 Z1890 101),Z2878⟩,⟨⟨(R u65 Z443 65),Z4001,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1205 u20 20),(R Z2062 u100 100),(R Z3263 u123 123)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4085,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1506,Z2418,Z3524⟩,⟨Z774,Z1608,(R u36 Z2661 36),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,Z824,(R u101 (R u65 Z1703 65) 101),Z2766⟩,⟨⟨Z287,(R Z3937 u124 124),Z287,Z287⟩,(R u21 Z1079 21),(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨⟨(R u106 Z495 106),(R (R Z4031 u20 20) u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1268 121),(R u108 Z2205 108),Z3323⟩,⟨⟨(R Z668 u69 69),Z4126,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1541,(R u108 Z2468 108),Z3602⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,Z925,(R u36 Z1775 36),Z2806⟩,⟨⟨Z334,Z3957,Z334,Z334⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u121 Z3144 121)⟩,⟨⟨Z517,Z4049,Z517,Z517⟩,Z1358,Z2339,Z3417⟩,⟨⟨Z705,Z4142,Z705,Z705⟩,Z1562,(R Z2593 u122 122),Z3653⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3898,(R u65 Z116 65),(R u65 Z116 65)⟩,Z971,(R u36 Z1831 36),Z2841⟩,⟨⟨Z402,Z3977,Z402,Z402⟩,(R u85 Z1168 85),(R u36 Z2029 36),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z550,Z4069,Z550,Z550⟩,(R u85 Z1478 85),Z2394,Z3467⟩,⟨⟨Z752,Z4158,Z752,Z752⟩,Z1589,(R Z2644 u123 123),Z3722⟩⟩,⟨⟨⟨Z172,Z3918,Z172,Z172⟩,Z1038,(R u101 Z1895 101),(R Z2884 u64 64)⟩,⟨⟨Z455,Z4009,Z455,Z455⟩,Z1216,(R u121 (R u106 Z2100 106) 121),Z3298⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4089,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1514,Z2425,Z3540⟩,⟨Z805,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2677,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3827,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 (R u1 Z842 1) 21),(R u36 Z1725 36),Z2778⟩,⟨⟨Z292,Z3941,Z292,Z292⟩,Z1102,(R u37 Z1959 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z499,Z4035,Z499,Z499⟩,(R u121 Z1280 121),(R u108 (R u106 Z2253 106) 108),Z3333⟩,⟨⟨Z681,(R Z4130 u124 124),Z681,Z681⟩,Z1545,(R Z2485 u110 110),Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z932 u81 81),Z1808,Z2814⟩,⟨⟨Z344,Z3961,Z344,Z344⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R u58 Z3177 58)⟩,⟨⟨Z521,Z4055,Z521,Z521⟩,(R (R Z1366 u28 28) u59 59),(R Z2350 u42 42),Z3434⟩,⟨⟨(R Z720 u110 110),Z4146,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1571,Z2604,Z3660⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3903,(R u65 Z127 65),(R u65 Z127 65)⟩,Z981,(R (R u36 Z1842 36) u44 44),Z2851⟩,⟨⟨Z406,(R Z3981 u20 20),Z406,Z406⟩,Z1180,Z2046,Z3245⟩,⟨⟨Z556,Z4073,Z556,Z556⟩,(R u85 Z1488 85),Z2401,Z3500⟩,⟨⟨Z757,(R Z4162 u124 124),Z757,Z757⟩,Z1596,Z2648,Z3746⟩⟩,⟨⟨⟨Z179,Z3923,Z179,Z179⟩,(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),Z2890⟩,⟨⟨Z465,(R Z4017 u20 20),Z465,Z465⟩,Z1220,(R u106 Z2152 106),Z3305⟩,⟨⟨(R Z612 u92 92),Z4093,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1520,Z2429,Z3550⟩,⟨Z809,Z1647,(R (R Z2697 u100 100) u124 124),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z904 u20 20),(R u106 Z1756 106),Z2793⟩,⟨⟨(R Z298 u69 69),Z3946,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u106 Z503 106),Z4041,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1319,(R u37 Z2278 37),Z3378⟩,⟨⟨(R Z692 u16 16),Z4134,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1553,(R Z2564 u49 49),Z3619⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,Z956,(R Z1812 u100 100),Z2826⟩,⟨⟨Z353,Z3966,Z353,Z353⟩,(R u21 Z1144 21),(R u36 Z2016 36),Z3199⟩,⟨⟨Z532,Z4059,Z532,Z532⟩,(R (R Z1390 u92 92) u123 123),Z2385,Z3447⟩,⟨⟨Z724,Z4150,Z724,Z724⟩,Z1580,(R (R Z2618 u49 49) u59 59),Z3666⟩⟩,⟨⟨⟨Z139,Z3909,Z139,Z139⟩,Z1016,(R u37 Z1878 37),Z2858⟩,⟨⟨(R u65 Z434 65),Z3989,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1196,Z2053,(R Z3258 u123 123)⟩,⟨⟨Z560,Z4077,Z560,Z560⟩,Z1500,Z2414,Z3517⟩,⟨⟨Z768,(R Z4166 u124 124),Z768,Z768⟩,Z1600,(R u36 Z2653 36),Z3753⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3927,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1064 85),(R u37 Z1910 37),Z2906⟩,⟨⟨Z476,(R Z4021 u20 20),Z476,Z476⟩,Z1224,Z2188,(R Z3313 u124 124)⟩,⟨⟨Z647,(R Z4097 u124 124),Z647,Z647⟩,Z1530,Z2435,Z3566⟩,⟨Z814,Z1656,(R u37 (R u21 Z2716 21) 37),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z820,(R u37 (R u1 Z1672 1) 37),Z2753⟩,⟨⟨Z284,Z3934,Z284,Z284⟩,Z1076,(R u101 Z1934 101),Z2911⟩,⟨⟨(R u106 Z489 106),(R Z4028 u20 20),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1230,(R (R Z2196 u41 41) u59 59),Z3319⟩,⟨⟨Z657,Z4102,Z657,Z657⟩,Z1538,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3577⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,(R u36 Z1771 36),Z2799⟩,⟨⟨Z331,Z3953,Z331,Z331⟩,(R u85 Z1112 85),(R u101 Z1986 101),(R u121 Z3137 121)⟩,⟨⟨Z513,Z4046,Z513,Z513⟩,(R Z1339 u122 122),(R Z2325 u110 110),Z3399⟩,⟨⟨Z698,Z4139,Z698,Z698⟩,Z1559,(R Z2589 u122 122),Z3649⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3895,(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,(R u36 Z1824 36),Z2838⟩,⟨⟨(R Z379 u16 16),Z3974,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1159 85),Z2025,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z544,Z4064,Z544,Z544⟩,(R u21 Z1449 21),Z2390,Z3456⟩,⟨⟨(R Z748 u16 16),Z4155,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1586,Z2639,Z3716⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z3915 u124 124),(R u36 Z154 36),(R u36 Z154 36)⟩,Z1031,(R u101 Z1891 101),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z447 65),Z4003,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1213,(R Z2063 u100 100),Z3292⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4086,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1511,Z2420,Z3525⟩,⟨Z775,(R (R Z1628 u28 28) u64 64),(R u36 Z2664 36),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,Z825,(R u101 (R u65 Z1704 65) 101),Z2767⟩,⟨⟨Z288,Z3938,Z288,Z288⟩,(R u21 Z1080 21),(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨⟨Z496,(R Z4032 u20 20),Z496,Z496⟩,(R u121 Z1271 121),Z2214,Z3325⟩,⟨⟨(R Z669 u69 69),Z4127,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1542,Z2469,Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,Z927,Z1782,Z2811⟩,⟨⟨Z335,(R Z3958 u124 124),Z335,Z335⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨⟨Z518,Z4050,Z518,Z518⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2343,Z3427⟩,⟨⟨Z709,Z4143,Z709,Z709⟩,Z1563,Z2594,Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3900 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,Z972,(R u36 Z1837 36),Z2842⟩,⟨⟨Z403,(R Z3978 u124 124),Z403,Z403⟩,(R u85 Z1169 85),(R u36 Z2030 36),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z551,Z4070,Z551,Z551⟩,(R u85 Z1481 85),Z2395,Z3488⟩,⟨⟨Z754,Z4159,Z754,Z754⟩,Z1591,(R Z2645 u123 123),Z3724⟩⟩,⟨⟨⟨Z173,Z3919,Z173,Z173⟩,(R Z1039 u92 92),(R u101 Z1896 101),(R Z2885 u64 64)⟩,⟨⟨Z459,(R Z4011 u124 124),Z459,Z459⟩,Z1217,(R u121 Z2102 121),Z3299⟩,⟨⟨(R u108 Z598 108),Z4090,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1515,Z2426,Z3545⟩,⟨Z806,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2680,Z3763⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,Z883,(R u36 Z1728 36),Z2790⟩,⟨⟨Z293,(R Z3943 u20 20),Z293,Z293⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u106 Z500 106),Z4036,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1282 u81 81),(R u108 (R u106 Z2262 106) 108),Z3337⟩,⟨⟨Z688,Z4131,Z688,Z688⟩,Z1546,(R u121 Z2516 121),Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z934 u81 81),Z1809,Z2815⟩,⟨⟨Z346,(R Z3963 u20 20),Z346,Z346⟩,(R u21 Z1141 21),(R u101 Z2000 101),Z3178⟩,⟨⟨Z522,Z4056,Z522,Z522⟩,(R (R Z1367 u25 25) u59 59),(R Z2354 u42 42),Z3436⟩,⟨⟨(R Z721 u110 110),Z4147,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1572,Z2613,Z3661⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3904,(R u65 Z128 65),(R u65 Z128 65)⟩,Z982,(R (R u36 Z1843 36) u44 44),Z2852⟩,⟨⟨(R u1 Z408 1),Z3983,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,Z2047,Z3247⟩,⟨⟨Z557,Z4074,Z557,Z557⟩,(R u85 Z1490 85),Z2408,Z3501⟩,⟨⟨Z761,Z4163,Z761,Z761⟩,Z1597,Z2649,Z3747⟩⟩,⟨⟨⟨Z181,Z3924,Z181,Z181⟩,(R u21 (R Z1059 u5 5) 21),Z1905,Z2901⟩,⟨⟨Z470,(R Z4018 u20 20),Z470,Z470⟩,Z1221,(R u108 (R u106 Z2158 106) 108),Z3306⟩,⟨⟨Z618,Z4094,Z618,Z618⟩,Z1525,Z2430,Z3551⟩,⟨Z811,(R Z1653 u92 92),(R (R Z2699 u100 100) u124 124),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z906 u20 20),(R u106 Z1758 106),Z2794⟩,⟨⟨Z300,Z3947,Z300,Z300⟩,(R u85 Z1107 85),(R u37 Z1971 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u106 Z504 106),Z4042,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1331,(R u37 Z2285 37),Z3384⟩,⟨⟨(R Z693 u16 16),Z4135,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1554,Z2573,Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z957 u20 20),(R Z1813 u100 100),Z2829⟩,⟨⟨Z363,Z3967,Z363,Z363⟩,Z1154,(R u36 Z2017 36),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z538,Z4060,Z538,Z538⟩,(R (R Z1391 u92 92) u123 123),Z2386,Z3449⟩,⟨⟨Z737,(R Z4151 u124 124),Z737,Z737⟩,Z1582,(R Z2619 u59 59),Z3668⟩⟩,⟨⟨⟨Z141,Z3910,Z141,Z141⟩,Z1018,(R u37 Z1879 37),Z2859⟩,⟨⟨(R u65 Z437 65),Z3990,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1197,Z2057,(R Z3259 u123 123)⟩,⟨⟨Z564,Z4078,Z564,Z564⟩,Z1501,Z2415,Z3519⟩,⟨⟨Z771,Z4167,Z771,Z771⟩,Z1601,(R u36 Z2655 36),Z3754⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3930,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1066 85),(R u37 Z1911 37),Z2907⟩,⟨⟨(R Z481 u42 42),(R Z4024 u20 20),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1225,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3315 u124 124)⟩,⟨⟨Z648,(R Z4098 u124 124),Z648,Z648⟩,Z1532,Z2437,Z3569⟩,⟨Z815,(R Z1657 u92 92),(R u101 (R u85 Z2736 85) 101),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,Z822,(R u101 (R u65 Z1692 65) 101),Z2764⟩,⟨⟨Z285,Z3935,Z285,Z285⟩,(R u21 Z1077 21),(R u101 Z1935 101),(R u121 Z2939 121)⟩,⟨⟨Z491,(R Z4029 u20 20),Z491,Z491⟩,Z1232,(R u108 Z2201 108),Z3321⟩,⟨⟨Z660,Z4124,Z660,Z660⟩,Z1539,(R u108 Z2466 108),Z3578⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,Z923,(R u36 Z1773 36),Z2802⟩,⟨⟨Z332,Z3954,Z332,Z332⟩,Z1128,(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨⟨Z515,(R Z4047 u124 124),Z515,Z515⟩,(R (R Z1340 u92 92) u122 122),Z2332,Z3412⟩,⟨⟨Z699,Z4140,Z699,Z699⟩,Z1560,(R Z2591 u122 122),Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3896,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,(R u36 Z1825 36),Z2839⟩,⟨⟨Z400,Z3975,Z400,Z400⟩,(R u85 Z1166 85),Z2026,Z3211⟩,⟨⟨Z545,Z4065,Z545,Z545⟩,(R u21 Z1461 21),Z2391,Z3458⟩,⟨⟨(R Z749 u16 16),(R Z4156 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1587,(R Z2641 u123 123),Z3719⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3916,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1036 u92 92),(R u101 Z1892 101),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z449 65),Z4005,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1214,(R u121 (R u106 Z2093 106) 121),Z3293⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4087,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1512,Z2421,Z3528⟩,⟨Z776,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2669 u20 20),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,Z829,Z1712,Z2768⟩,⟨⟨Z289,Z3939,Z289,Z289⟩,(R u21 Z1083 21),(R Z1957 u110 110),(R u121 Z2943 121)⟩,⟨⟨Z497,(R Z4033 u20 20),Z497,Z497⟩,(R u121 Z1274 121),(R Z2222 u123 123),Z3327⟩,⟨⟨(R Z670 u69 69),Z4128,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1543,(R u108 Z2478 108),Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,Z929,Z1785,Z2812⟩,⟨⟨Z336,Z3959,Z336,Z336⟩,(R u21 Z1132 21),(R u101 Z1997 101),Z3155⟩,⟨⟨Z519,Z4051,Z519,Z519⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2344,Z3432⟩,⟨⟨Z718,Z4144,Z718,Z718⟩,Z1566,Z2600,Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,Z979,(R (R u36 Z1839 36) u44 44),Z2849⟩,⟨⟨Z404,Z3979,Z404,Z404⟩,(R u85 Z1170 85),Z2031,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z554,Z4071,Z554,Z554⟩,(R u85 Z1482 85),Z2399,Z3491⟩,⟨⟨Z755,Z4160,Z755,Z755⟩,Z1592,(R Z2646 u123 123),Z3742⟩⟩,⟨⟨⟨Z175,Z3920,Z175,Z175⟩,(R Z1040 u92 92),(R u101 Z1898 101),Z2887⟩,⟨⟨Z460,Z4013,Z460,Z460⟩,Z1218,(R u121 Z2106 121),Z3300⟩,⟨⟨(R u108 Z600 108),Z4091,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1516,Z2427,Z3546⟩,⟨Z807,Z1642,Z2686,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,Z900,(R Z1737 u42 42),Z2791⟩,⟨⟨(R Z294 u69 69),Z3944,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u106 Z501 106),Z4037,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1288,(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3339⟩,⟨⟨Z689,Z4132,Z689,Z689⟩,Z1547,(R Z2537 u81 81),Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,Z936,Z1810,Z2823⟩,⟨⟨(R Z349 u69 69),Z3964,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1142 21),Z2009,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z528,Z4057,Z528,Z528⟩,Z1384,Z2382,Z3437⟩,⟨⟨(R Z722 u110 110),Z4148,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1573,(R (R Z2615 u49 49) u59 59),Z3663⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3905,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z985 u81 81),(R (R u36 Z1844 36) u44 44),Z2855⟩,⟨⟨(R u1 Z411 1),Z3985,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1190,Z2051,Z3251⟩,⟨⟨Z558,Z4075,Z558,Z558⟩,(R u85 Z1493 85),Z2411,Z3505⟩,⟨⟨Z763,Z4164,Z763,Z763⟩,Z1598,(R u36 Z2650 36),Z3749⟩⟩,⟨⟨⟨Z184,Z3925,Z184,Z184⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2902⟩,⟨⟨Z471,(R Z4019 u20 20),Z471,Z471⟩,Z1222,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3310⟩,⟨⟨(R Z644 u5 5),Z4095,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1527,Z2432,Z3563⟩,⟨Z812,(R Z1654 u92 92),Z2700,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z907 u20 20),(R Z1761 u100 100),Z2796⟩,⟨⟨(R Z322 u5 5),Z3948,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u106 Z505 106),Z4043,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2317 101),Z3388⟩,⟨⟨(R Z694 u16 16),Z4136,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1556,Z2579,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z959 u20 20),(R Z1814 u100 100),Z2830⟩,⟨⟨Z372,Z3971,Z372,Z372⟩,(R u85 Z1156 85),Z2019,(R Z3206 u122 122)⟩,⟨⟨Z539,Z4061,Z539,Z539⟩,(R (R Z1392 u92 92) u123 123),Z2387,Z3451⟩,⟨⟨Z743,Z4152,Z743,Z743⟩,Z1583,(R (R Z2620 u49 49) u59 59),Z3670⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3911,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1022,(R u37 (R Z1888 u5 5) 37),Z2865⟩,⟨⟨(R u65 Z440 65),Z3997,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1202,(R Z2058 u100 100),(R Z3260 u123 123)⟩,⟨⟨Z565,Z4083,Z565,Z565⟩,Z1503,Z2416,Z3521⟩,⟨Z772,Z1603,Z2658,Z3755⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3931,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1068 85),(R u37 Z1913 37),Z2908⟩,⟨⟨(R Z484 u42 42),(R Z4025 u20 20),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1226,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3316 u124 124)⟩,⟨⟨Z651,Z4099,Z651,Z651⟩,Z1533,(R (R Z2456 u44 44) u64 64),Z3570⟩,⟨Z817,(R Z1658 u92 92),(R u101 (R u85 Z2742 85) 101),Z3810⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
