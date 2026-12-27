import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2693847 : Store4 := (node (node (node (node (node (lf 155653) (lf 4228358203) (lf 68727060930637) (lf 1835104)) (node (lf 1543675923) (lf 125908377247941) (lf 141304224522429) (lf 1543675923)) (node (lf 106113677910169) (lf 101553310987325458780586000) (lf 3424565) (lf 106113677910169)) (node (lf 12685025453) (lf 139103053766869) (lf 3359079) (lf 12685025453))) (node (node (lf 11074183301) (lf 139101174472877) (lf 7584210991) (lf 123156577386536)) (node (lf 99516071190661) (lf 44535120437257) (lf 17248952513) (lf 99516071190661)) (node (lf 10773348923201055662084) (lf 6107603027) (lf 3506497) (lf 10773348923201055662084)) (node (lf 8781505959783715618958) (lf 1585320401323032608) (lf 3424627) (lf 8781505959783715618958))) (node (node (lf 40134925950983) (lf 105015844126878) (lf 141303419347153) (lf 123158724870216)) (node (lf 87421443301511) (lf 181425459019852) (lf 3547567) (lf 87421443301511)) (node (lf 385063) (lf 120960776315028) (lf 3342667) (lf 385063)) (node (lf 106114751766673) (lf 59930162274341) (lf 3441023) (lf 106114751766673))) (node (node (lf 84122371432581) (lf 1153027620096835744) (lf 17248887001) (lf 84122371432581)) (node (lf 1270064576834289691) (lf 5436465223) (lf 3293473) (lf 1270064576834289691)) (node (lf 792726454291169416) (lf 14564270233) (lf 3440987) (lf 792726454291169416)) (node (lf 1387141674136125460) (lf 196819158614054) (lf 86871619387416) (lf 1387141674136125460)))) (node (node (node (lf 1204359) (lf 35738222026805) (lf 13429734148748914294828) (lf 92369580261406)) (node (lf 1220629) (lf 1026937276964839556) (lf 140754468700348) (lf 1220629)) (node (lf 123708011454623) (lf 114912858284177) (lf 3359031) (lf 123708011454623)) (node (lf 15906218149) (lf 139103053717709) (lf 3506535) (lf 15906218149))) (node (node (lf 4764803079) (lf 4362592315) (lf 909359) (lf 109963242962996)) (node (lf 810731505810817156) (lf 110514274869385) (lf 3162371) (lf 810731505810817156)) (node (lf 125906229469349) (lf 6107586579) (lf 3227973) (lf 125906229469349)) (node (lf 26941055115281) (lf 141302345474209) (lf 3187075) (lf 26941055115281))) (node (node (lf 40134925950981) (lf 35738221944865) (lf 9445818464107210014928) (lf 125358553464916)) (node (lf 1261025489527685140) (lf 14631420108) (lf 3178773) (lf 1261025489527685140)) (node (lf 1384489) (lf 22951903254) (lf 3391829) (lf 1384489)) (node (lf 132503030800529) (lf 1603340847750348836) (lf 83572547584016) (lf 132503030800529))) (node (node (lf 92919001391241) (lf 55531042054213) (lf 8389615675) (lf 92919001391241)) (node (lf 7010483411371519295630) (lf 16040714439) (lf 3408169) (lf 7010483411371519295630)) (node (lf 1044931881915941000) (lf 122060556427418) (lf 3408225) (lf 1044931881915941000)) (node (lf 103915996881045) (lf 132506789388457) (lf 109961363914776) (lf 103915996881045)))) (node (node (node (lf 2483101701) (lf 68723839311917) (lf 139104396091597) (lf 116558836432926)) (node (lf 46730922074117) (lf 4899528711) (lf 25636487230) (lf 46730922074117)) (node (lf 123708011454609) (lf 132506252353741) (lf 3506487) (lf 123708011454609)) (node (lf 7449485359) (lf 123710025097375) (lf 3375473) (lf 7449485359))) (node (node (lf 10134560903) (lf 532543) (lf 62129856946225) (lf 138550545711156)) (node (lf 2080579607) (lf 119311039013001) (lf 3252619) (lf 2080579607)) (node (lf 1026915284316102788) (lf 1531274456545771540) (lf 3408201) (lf 1026915284316102788)) (node (lf 62126769446929) (lf 9445746397716005191840) (lf 3416479) (lf 62126769446929))) (node (node (lf 40134926082057) (lf 1441187619047604256) (lf 9445818463007429755056) (lf 131956428636256)) (node (lf 119307817394325) (lf 7315497029) (lf 3490073) (lf 119307817394325)) (node (lf 1333091880732508196) (lf 123709622493385) (lf 3539285) (lf 1333091880732508196)) (node (lf 3959857203) (lf 129757943210180) (lf 98965710602256) (lf 3959857203))) (node (node (lf 6198790635083801870468) (lf 55531042021381) (lf 2072701) (lf 6198790635083801870468)) (node (lf 53328528793617) (lf 62128917192783) (lf 3162411) (lf 53328528793617)) (node (lf 1532079) (lf 68725718605909) (lf 3514795) (lf 1532079)) (node (lf 103366241058964) (lf 16175145161) (lf 131951596797976) (lf 103366241058964)))) (node (node (node (lf 4630814725) (lf 139101174472891) (lf 1135039063399170220) (lf 98967321215016)) (node (lf 10182981044251920580612) (lf 113812943986823) (lf 17249050817) (lf 10182981044251920580612)) (node (lf 55528894308389) (lf 132505178546321) (lf 3375425) (lf 55528894308389)) (node (lf 11879702671) (lf 193520556802128) (lf 3482023) (lf 11879702671))) (node (node (lf 13355901063) (lf 516143) (lf 13577312605488510795824) (lf 125357211287616)) (node (lf 188435) (lf 8560262142083443769480) (lf 3416479) (lf 188435)) (node (lf 3154452519) (lf 121510599237781) (lf 3162443) (lf 3154452519)) (node (lf 106114751783057) (lf 1876069) (lf 3539325) (lf 106114751783057))) (node (node (lf 110510650499207) (lf 141300197630113) (lf 811091) (lf 110510650499207)) (node (lf 972865490711134344) (lf 15906513101) (lf 3440927) (lf 972865490711134344)) (node (lf 128104447402149) (lf 14564368537) (lf 3473751) (lf 128104447402149)) (node (lf 1482805) (lf 7449894951) (lf 125353990062096) (lf 1482805))) (node (node (lf 96217938927759) (lf 125907840344261) (lf 1711436586065559612) (lf 96217938927759)) (node (lf 53330676293657) (lf 62128917192777) (lf 3178801) (lf 53330676293657)) (node (lf 7315267629) (lf 68725718556749) (lf 3424613) (lf 7315267629)) (node (lf 170428463464470) (lf 1080992018976014504) (lf 1474612) (lf 170428463464470))))) (node (node (node (node (lf 141838207991812) (lf 12819341499) (lf 68727060930605) (lf 1867876)) (node (lf 1812111379) (lf 125908377182341) (lf 139104127525053) (lf 1812111379)) (node (lf 123705863954585) (lf 101553901283135817486237712) (lf 3473717) (lf 123705863954585)) (node (lf 11879686285) (lf 123709890928845) (lf 3408231) (lf 11879686285))) (node (node (lf 13221666949) (lf 139100905971885) (lf 7584211023) (lf 125355600674856)) (node (lf 117108257235077) (lf 1477224663142154308) (lf 17248821441) (lf 117108257235077)) (node (lf 99517413531813) (lf 5704933395) (lf 3522881) (lf 99517413531813)) (node (lf 1450033) (lf 141302345490653) (lf 3539315) (lf 1450033))) (node (node (lf 22541129293829) (lf 1581121) (lf 141303419347121) (lf 125357748158536)) (node (lf 86871553228934) (lf 1695949) (lf 3383707) (lf 86871553228934)) (node (lf 319495) (lf 118761551593620) (lf 3211601) (lf 319495)) (node (lf 132504104607917) (lf 1603340847750594628) (lf 3473791) (lf 132504104607917))) (node (node (lf 92919001325701) (lf 1613893) (lf 17181769944) (lf 92919001325701)) (node (lf 102265185853586) (lf 7449731143) (lf 3178789) (lf 102265185853586)) (node (lf 1044931881915957412) (lf 1008925627771322520) (lf 3277149) (lf 1044931881915957412)) (node (lf 1387137825643986964) (lf 196819963920422) (lf 92369177608216) (lf 1387137825643986964)))) (node (node (node (lf 9798992004) (lf 68723570860085) (lf 13429788193594314162220) (lf 98966650126366)) (node (lf 29138736029715) (lf 1630279) (lf 25636585582) (lf 29138736029715)) (node (lf 106113677861009) (lf 132506252353743) (lf 3408183) (lf 106113677861009)) (node (lf 15906349229) (lf 1135030266232520908) (lf 3539303) (lf 15906349229))) (node (node (lf 2617434119) (lf 4362592315) (lf 132507191861423) (lf 123157382692916)) (node (lf 1237015) (lf 128107132035271) (lf 3187075) (lf 1237015)) (node (lf 125906229502117) (lf 1744981) (lf 3293509) (lf 125906229502117)) (node (lf 35737416572945) (lf 141302345375905) (lf 3219847) (lf 35737416572945))) (node (node (lf 22541666230281) (lf 1441187619047702576) (lf 9445818464107210014896) (lf 131955623329876)) (node (lf 1261021641035644936) (lf 5436448837) (lf 3375385) (lf 1261021641035644936)) (node (lf 26940786663461) (lf 188021991850006) (lf 3424597) (lf 26940786663461)) (node (lf 132504104607889) (lf 130307766132933) (lf 1179664) (lf 132504104607889))) (node (node (lf 110511187435657) (lf 46734143692805) (lf 1007707) (lf 110511187435657)) (node (lf 8191210140627843072142) (lf 13893165199) (lf 3424553) (lf 8191210140627843072142)) (node (lf 163831125229612) (lf 1810525) (lf 3440993) (lf 163831125229612)) (node (lf 12617949348) (lf 15638241481) (lf 116558433779736) (lf 12617949348)))) (node (node (node (lf 4630585349) (lf 68723570810925) (lf 139104396091565) (lf 123155906297886)) (node (lf 46732801155093) (lf 647239) (lf 210014909087806) (lf 46732801155093)) (node (lf 1351717) (lf 132505178579089) (lf 3522871) (lf 1351717)) (node (lf 7449600047) (lf 122610177917086) (lf 3408241) (lf 7449600047))) (node (node (lf 11208302727) (lf 4362592303) (lf 62129856716849) (lf 109964048269376)) (node (lf 1677910023) (lf 8560262142083443769540) (lf 3293443) (lf 1677910023)) (node (lf 1026919682631049348) (lf 1531270608053633044) (lf 3424585) (lf 1026919682631049348)) (node (lf 91880723694654925561987088) (lf 9445746397715736690848) (lf 3441021) (lf 91880723694654925561987088))) (node (node (lf 79790579942186610048679940) (lf 106115557105825) (lf 1007715) (lf 138553498501216)) (node (lf 720660063086346376) (lf 7315628109) (lf 3522841) (lf 720660063086346376)) (node (lf 1333088032240467976) (lf 15101272277) (lf 3359063) (lf 1333088032240467976)) (node (lf 3557187603) (lf 129757943210148) (lf 105562780467216) (lf 3557187603))) (node (node (lf 7379454313395251101828) (lf 11953868503918762827780) (lf 68727732019293) (lf 7379454313395251101828)) (node (lf 53330676293663) (lf 53331750395977) (lf 3244331) (lf 53330676293663)) (node (lf 12483674284) (lf 53332555767885) (lf 3539297) (lf 12483674284)) (node (lf 4228276263) (lf 16175145129) (lf 138548666662936) (lf 4228276263)))) (node (node (node (lf 10000343173) (lf 139100906021045) (lf 1135037413527748780) (lf 105564391079976)) (node (lf 99516071190675) (lf 13826056326) (lf 141304224686273) (lf 99516071190675)) (node (lf 55528088969221) (lf 8855378520966094717072) (lf 3408193) (lf 55528088969221)) (node (lf 12819226791) (lf 193520556802080) (lf 3539313) (lf 12819226791))) (node (node (lf 13356032135) (lf 516127) (lf 1657386792661942320) (lf 131954281152576)) (node (lf 253975) (lf 8560262142083443753096) (lf 3449251) (lf 253975)) (node (lf 2751782919) (lf 119311307415701) (lf 3244363) (lf 2751782919)) (node (lf 132504104607919) (lf 59930162520133) (lf 3359103) (lf 132504104607919))) (node (node (lf 92919001325703) (lf 1153027620231151792) (lf 811059) (lf 92919001325703)) (node (lf 972865490711117960) (lf 14832738501) (lf 3490079) (lf 972865490711117960)) (node (lf 97318121808009) (lf 15101272265) (lf 3490135) (lf 97318121808009)) (node (lf 33538661834773) (lf 7449665575) (lf 131951059927056) (lf 33538661834773))) (node (node (lf 96217938911367) (lf 125908377215173) (lf 14020088513050138345532) (lf 96217938911367)) (node (lf 53330676293649) (lf 53331750363153) (lf 3326257) (lf 53330676293649)) (node (lf 4094009381) (lf 12839492374438441861196) (lf 3457381) (lf 4094009381)) (node (lf 170427658059798) (lf 1941613) (lf 1572928) (lf 170427658059798))))) (node (node (node (node (lf 1106053) (lf 12685107355) (lf 68726792429645) (lf 1966192)) (node (lf 82814444134824463330082835) (lf 954875284611965060) (lf 140754468831452) (lf 82814444134824463330082835)) (node (lf 106113677910161) (lf 123709085573321) (lf 3506485) (lf 106113677910161)) (node (lf 15906250925) (lf 139103322218709) (lf 3424615) (lf 15906250925))) (node (node (lf 13221798021) (lf 1135012671898730668) (lf 7584210991) (lf 131952670539816)) (node (lf 117110136316053) (lf 1477220814650114056) (lf 141303419248833) (lf 117110136316053)) (node (lf 125905692598437) (lf 745555) (lf 3547567) (lf 125905692598437)) (node (lf 26941189333009) (lf 141302345490641) (lf 3252619) (lf 26941189333009))) (node (node (lf 22541666164741) (lf 35738356260913) (lf 132507057660081) (lf 131954818023496)) (node (lf 1253401) (lf 1794253) (lf 3178761) (lf 1253401)) (node (lf 96218610196615) (lf 120960574849172) (lf 3342673) (lf 96218610196615)) (node (lf 106114751733905) (lf 1603340847750594596) (lf 3506559) (lf 106114751733905))) (node (node (lf 110511187370117) (lf 46734412161093) (lf 1024123) (lf 110511187370117)) (node (lf 119859250946194) (lf 14027448519) (lf 3309861) (lf 119859250946194)) (node (lf 1044928033423917192) (lf 12765696388745191374874) (lf 3318163) (lf 1044928033423917192)) (node (lf 11363464594523139899412) (lf 16175145189) (lf 98966247473176) (lf 11363464594523139899412)))) (node (node (node (lf 1089541) (lf 35738221977645) (lf 139104396091621) (lf 105563719991326)) (node (lf 46732801122323) (lf 5302198343) (lf 210014909087806) (lf 46732801122323)) (node (lf 123705863905425) (lf 123709085556937) (lf 3424567) (lf 123705863905425)) (node (lf 3288719399) (lf 1135028616763703500) (lf 3178861) (lf 3288719399))) (node (node (lf 4764917767) (lf 4362592303) (lf 1974385) (lf 125356405981236)) (node (lf 1677910035) (lf 114912455614601) (lf 3195139) (lf 1677910035)) (node (lf 125906229436549) (lf 51132995510293) (lf 3342661) (lf 125906229436549)) (node (lf 62126769446953) (lf 9445746397716005191888) (lf 3375485) (lf 62126769446953))) (node (node (lf 40133852274697) (lf 1441187619047702560) (lf 9445818464107209818288) (lf 138552693194836)) (node (lf 1261025489527685128) (lf 6241787981) (lf 3408153) (lf 1261025489527685128)) (node (lf 22542605918217) (lf 22951804950) (lf 3473749) (lf 22542605918217)) (node (lf 8855301943827497320592) (lf 130307766132901) (lf 86871082516496) (lf 8855301943827497320592))) (node (node (lf 110512261177481) (lf 55530236715013) (lf 1007675) (lf 110512261177481)) (node (lf 1318945) (lf 1712209) (lf 3457321) (lf 1318945)) (node (lf 1433773) (lf 53332555817045) (lf 3473761) (lf 1433773)) (node (lf 12617949332) (lf 15638241449) (lf 123155503644696) (lf 12617949332)))) (node (node (node (lf 2483200005) (lf 11658630518499585720364) (lf 139104127590573) (lf 125354929586206)) (node (lf 46732801122309) (lf 5302181895) (lf 17249050865) (lf 46732801122309)) (node (lf 29140078370853) (lf 132506252353737) (lf 3178813) (lf 29140078370853)) (node (lf 11879702695) (lf 1843297) (lf 3441009) (lf 11879702695))) (node (node (lf 13355786375) (lf 4362592287) (lf 1657386792662171728) (lf 116561118134336)) (node (lf 1677910023) (lf 7969930299079227113608) (lf 3326211) (lf 1677910023)) (node (lf 1368103) (lf 12544200348022960848916) (lf 3457353) (lf 1368103)) (node (lf 91882494649641645491191824) (lf 9445746396616225063072) (lf 3473789) (lf 91882494649641645491191824))) (node (node (lf 79791760533807327459983364) (lf 141300197728433) (lf 1007699) (lf 131956697071716)) (node (lf 972865490711134356) (lf 14027432133) (lf 3162395) (lf 972865490711134356)) (node (lf 1333091880732508168) (lf 14564368585) (lf 3408215) (lf 1333091880732508168)) (node (lf 483379) (lf 127558718357668) (lf 109960827043856) (lf 483379))) (node (node (lf 112161729937549) (lf 11953940561512800755716) (lf 1711436586065690716) (lf 112161729937549)) (node (lf 35736342700049) (lf 44535388905489) (lf 3309867) (lf 35736342700049)) (node (lf 3288703013) (lf 68725987057749) (lf 3375461) (lf 3288703013)) (node (lf 3422871575) (lf 132506789159081) (lf 1294366) (lf 3422871575)))) (node (node (node (lf 11074084997) (lf 106115557138605) (lf 1957999) (lf 109962437656616)) (node (lf 117108257235091) (lf 1646665) (lf 141304224555201) (lf 117108257235091)) (node (lf 55528894341157) (lf 8855446076609906966672) (lf 3440961) (lf 55528894341157)) (node (lf 16040452263) (lf 1585320401323032608) (lf 3359091) (lf 16040452263))) (node (node (lf 1122313) (lf 106115691405471) (lf 1657386792527724592) (lf 138551351017536)) (node (lf 188423) (lf 745549) (lf 3482023) (lf 188423)) (node (lf 335911) (lf 121510330671253) (lf 3260747) (lf 335911)) (node (lf 106114751766697) (lf 59930162520101) (lf 3383707) (lf 106114751766697))) (node (node (lf 110511187370119) (lf 1153027620231151776) (lf 679987) (lf 110511187370119)) (node (lf 1269787) (lf 15906480325) (lf 3211553) (lf 1269787)) (node (lf 128104984289445) (lf 123709622395033) (lf 3539287) (lf 128104984289445)) (node (lf 29140480991253) (lf 196819964149830) (lf 138548129792016) (lf 29140480991253))) (node (node (lf 7674566190327676371080) (lf 117111478853765) (lf 1711436585126035516) (lf 7674566190327676371080)) (node (lf 10625612834976808763408) (lf 62127843385361) (lf 3375413) (lf 10625612834976808763408)) (node (lf 7315234853) (lf 123709890978005) (lf 3506533) (lf 7315234853)) (node (lf 170428463366166) (lf 68727060930661) (lf 1638472) (lf 170428463366166))))) (node (node (node (node (lf 1204357) (lf 1548349) (lf 68726792429613) (lf 2064508)) (node (lf 10403094675) (lf 1026932878649892996) (lf 140754468831420) (lf 10403094675)) (node (lf 123705863954577) (lf 132505178595529) (lf 3522869) (lf 123705863954577)) (node (lf 12684992677) (lf 139103322218701) (lf 3457383) (lf 12684992677))) (node (node (lf 7231862348606289805445) (lf 1564735) (lf 909391) (lf 105565196386356)) (node (lf 117110136283269) (lf 1477224663142154248) (lf 1157563658807279808) (lf 117110136283269)) (node (lf 99517145063557) (lf 679955) (lf 3178821) (lf 99517145063557)) (node (lf 62126769446959) (lf 141302345490593) (lf 3449251) (lf 62126769446959))) (node (node (lf 40133852209157) (lf 35738356260897) (lf 141303419117745) (lf 123159530176596)) (node (lf 18143619768341) (lf 1794255) (lf 3391763) (lf 18143619768341)) (node (lf 11678310534) (lf 22951903302) (lf 3375445) (lf 11678310534)) (node (lf 132504104607913) (lf 1603336999258325028) (lf 3539327) (lf 132504104607913))) (node (node (lf 110512261111941) (lf 55530505183301) (lf 8389615707) (lf 110512261111941)) (node (lf 10551816850933027127318) (lf 14966972615) (lf 3375401) (lf 10551816850933027127318)) (node (lf 1044931881915957384) (lf 14967087323) (lf 3375457) (lf 1044931881915957384)) (node (lf 1387141674136010772) (lf 132506789388489) (lf 105563317338136) (lf 1387141674136010772)))) (node (node (node (lf 1409359877) (lf 68723839311925) (lf 132507057823917) (lf 109961766567966)) (node (lf 29138736029701) (lf 598087) (lf 25636585534) (lf 29138736029701)) (node (lf 123708011454617) (lf 132505178579145) (lf 3473719) (lf 123708011454617)) (node (lf 4228259887) (lf 123710025195679) (lf 3285391) (lf 4228259887))) (node (node (lf 9597689991) (lf 4362592287) (lf 62129856946257) (lf 131953475846196)) (node (lf 2080579607) (lf 128106595131529) (lf 3227907) (lf 2080579607)) (node (lf 810742502202318980) (lf 1531274456545771588) (lf 3375433) (lf 810742502202318980)) (node (lf 62125695639569) (lf 8302034753247350751392) (lf 3391869) (lf 62125695639569))) (node (node (lf 40134926016521) (lf 11806208975238779502624) (lf 9445818464106941382832) (lf 125359358771296)) (node (lf 119307280507017) (lf 6241755205) (lf 3473689) (lf 119307280507017)) (node (lf 26940786663433) (lf 188021991850006) (lf 3490133) (lf 26940786663433)) (node (lf 434227) (lf 128108474179749) (lf 92368640737296) (lf 434227))) (node (node (lf 110512261243017) (lf 55531042086981) (lf 8255135803) (lf 110512261243017)) (node (lf 53328528793625) (lf 53331750412361) (lf 3522857) (lf 53328528793625)) (node (lf 1532077) (lf 68725987057755) (lf 3490145) (lf 1532077)) (node (lf 12148048020) (lf 128108474212521) (lf 125354526933016) (lf 12148048020)))) (node (node (node (lf 4630683653) (lf 106115557187765) (lf 1080994217999302828) (lf 131951999451166)) (node (lf 10182836929063844724740) (lf 581639) (lf 17249050849) (lf 10182836929063844724740)) (node (lf 29139809902597) (lf 123709085524113) (lf 3350935) (lf 29139809902597)) (node (lf 12819243183) (lf 53332555735073) (lf 3457393) (lf 12819243183))) (node (node (lf 11208417415) (lf 516155) (lf 1657386792662171696) (lf 123158187999296)) (node (lf 204823) (lf 8560262138234951729288) (lf 3350935) (lf 204823)) (node (lf 3154452519) (lf 121510599237829) (lf 3490121) (lf 3154452519)) (node (lf 106114751783081) (lf 827491) (lf 3506557) (lf 106114751783081))) (node (node (lf 84122371432583) (lf 141300197728417) (lf 1007667) (lf 138553766936676)) (node (lf 972861642219094152) (lf 14832771277) (lf 3293467) (lf 972861642219094152)) (node (lf 92919941079177) (lf 119311307448473) (lf 3424599) (lf 92919941079177)) (node (lf 417811) (lf 1062977070777794724) (lf 116557896908816) (lf 417811))) (node (node (lf 112161729912964) (lf 117111747322053) (lf 1711436586065690684) (lf 112161729912964)) (node (lf 53328528744465) (lf 62128917192781) (lf 3326251) (lf 53328528744465)) (node (lf 4094042157) (lf 68725987057741) (lf 3391845) (lf 4094042157)) (node (lf 170428463464486) (lf 15638012073) (lf 1376296) (lf 170428463464486)))) (node (node (node (lf 13221568645) (lf 139101174472885) (lf 925807) (lf 116559507521576)) (node (lf 117110136283283) (lf 40136939708425) (lf 17248952545) (lf 117110136283283)) (node (lf 55528894275589) (lf 696403) (lf 3473729) (lf 55528894275589)) (node (lf 16040583343) (lf 193520556703776) (lf 3391859) (lf 16040583343))) (node (node (lf 40133852209159) (lf 106115691307167) (lf 132507057856689) (lf 116561655005256)) (node (lf 87421443301523) (lf 745551) (lf 3514795) (lf 87421443301523)) (node (lf 2751782919) (lf 120960776315076) (lf 3293515) (lf 2751782919)) (node (lf 132503030833321) (lf 55531981545509) (lf 3408255) (lf 132503030833321))) (node (node (lf 110512261111943) (lf 1153027620231053472) (lf 1666398938913718322) (lf 110512261111943)) (node (lf 1270046982769172498) (lf 15906611405) (lf 3244321) (lf 1270046982769172498)) (node (lf 128104447385737) (lf 15101272217) (lf 3391835) (lf 128104447385737)) (node (lf 1387141674136125476) (lf 196819964149798) (lf 1245208) (lf 1387141674136125476))) (node (node (lf 7674638256168252850312) (lf 125907571875973) (lf 141304224653501) (lf 7674638256168252850312)) (node (lf 88521357598865) (lf 62128917192721) (lf 3391797) (lf 88521357598865)) (node (lf 7315365933) (lf 139103322218715) (lf 3539301) (lf 7315365933)) (node (lf 1396149972701069334) (lf 62129722662957) (lf 1736788) (lf 1396149972701069334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a32cc28f068d 0x1194247465b8526 0xd2232fc23b0cbb 0x11542474661863e) (w 0x15de2d885768cc7 0x154c1a646658b26 0x199e06684cb0986 0x19a60e7809303c1)) (q (w 0x14bc335c5bd0aa5 0xf8422d81fa8cdb 0x12f425f85870a22 0x4f41a685590ab6) (w 0x16f428444bd851e 0x19c62d885ae8cdf 0x19d623a86738ad2 0x4dc0fb46778736))) (q (q (w 0x13cc090816b0472 0x12bc25584b109c6 0x123233cc0030952 0x8c143467b883e) (w 0x121419f8341081a 0x38e04380e28cfb 0x7e233fc66b0995 0x1444340c48f08ae)) (q (w 0x156c25d84bf0b82 0x11741a446838aae 0x2ec0e781f88d0b 0x1a2618f83308d0f) (w 0x16b4345c5bd0b75 0x119423c848f0d1b 0x2fc060800a8d1f 0x2ec34183488d23)))) (q (q (q (w 0x9f41a14693863e 0x19c42c94695814e 0x1a5e22984928b27 0x18bc318840d0c59) (w 0x1a6608180d88c63 0x8fe11e823f02e5 0x18fa34dc10101b1 0x17aa34ec35906c2)) (q (w 0x1a7634e85e906aa 0x1a7e1b0835f0c81 0x1a7c2f4835b0bd9 0x1a8605283408d3f) (w 0x154c351c5bd0a8d 0x1a5e34b83dc8d4b 0x184a353c5b10a35 0x159a354c10f0202))) (q (q (w 0x1ab62dd86ab8b7a 0x1a9419946af873e 0x130c2ce845e8d63 0x1ace2d385008b3b) (w 0x161c35ac5990ab1 0x1ae633784fc8d6f 0x122a35dc3f708c5 0x182235ec4c30b76)) (q (w 0x124a35fc60f0d76 0x1b062c284bb0b82 0x15a4361c5b10a91 0x186c1f686388d8b) (w 0x17a41f585ee8d8f 0x1b2e1f783d08d93 0x15ba355c6ab0aa5 0x1486290856f8ae2))))) (q (q (q (q (w 0x1a9c27f46cd873e 0x1b3e232848a8d4f 0x152a368c00f03c5 0x14140f146d38b4e) (w 0x122a36ac54f097e 0x9dc19f46d788aa 0x1b6e118848e8db3 0x146412846dd88ca)) (q (w 0x146236fc5bb0986 0xfc423146e18cde 0x17e405285fe8dc7 0x1b9e0de81728dcb) (w 0x942374c3610c51 0x71c13046eb8462 0x142628481f68ddb 0x1642377c1cf03c5))) (q (q (w 0x159429f46f18b7a 0x1bce0b582c109ea 0x2a37ac09f03d9 0x87c24446f7813e) (w 0x5ac25b84f68df3 0x1bee331834689ef 0xae237ec41f0921 0x13fa16ac2b705aa)) (q (w 0x15c428246ff8b62 0x1b5419947018a9e 0x1532381c1cf0dab 0xccc382c57b0b32) (w 0x1242384c3c70e0f 0x15c42a746df8dbe 0x1c361ba85f28e17 0x1602387c1c702d1)))) (q (q (q (w 0x1c4e2ba87118b7a 0xf8238ac46b091d 0x117419947178e26 0x13d627a816a8e33) (w 0x10ec378c6f10b75 0x123238ec4910e37 0x198c1a4471f8de2 0x5a40c4844a8e43)) (q (w 0x71c0b3472387ea 0x1b84126472587ea 0x1ace35985b28dc3 0x1bda393c5a70b65) (w 0x8c412646f7814e 0x13fc25c851b0e53 0x2a395c1cf03c2 0x11e2396c0a3013a))) (q (q (w 0x1a3423b472f88ca 0x1cce11881f68e63 0x1b8611886e103ed 0x1cd627585a70a39) (w 0xf5239bc2dd0831 0x154c1a3473984f6 0x44c0a8473b8986 0x17042ad86fa8e7b)) (q (w 0x143428884bb097e 0x155a37dc23103ee 0x1cfe2e085578b4e 0x117436d8741868e) (w 0x14ca37dc6fb08ae 0xa9c2b587438b4e 0x169c286456b873e 0x123c0fb850d8b82)))))) (q (q (q (q (q (w 0x1d1e2d284ae8e8b 0xf441ea81890831 0x1d2e11181728e93 0x1d2a275c5a709d5) (w 0x1d1c29d421b8436 0x11da3a3c2c10006 0x640a9474b87f6 0x19d633a83988e9b)) (q (w 0x77a339c67308f1 0x1cec2a3474f839e 0x15242d885308ea3 0x130e26185088ea7) (w 0x7da284c20703d9 0x4641e34755839e 0x1d66356848e8eaf 0x1cda25ac4b70969))) (q (q (w 0x5a41ea81850886 0x5ca25bc12907a6 0x15bc1cc4737830e 0x156a3aec5c50eb7) (w 0x1d86288875f8ae2 0x1d523b1c46508e9 0x148412647658462 0x9a4319424d8736)) (q (w 0xc7c1a345218c72 0x1da6339839a8ecf 0x7ea3b5c7610699 0x100c23b476d8ec2) (w 0x14de2b885368807 0xe7a269c4c109a5 0x9a4197476f85fe 0x1dce17683a08ee3)))) (q (q (q (w 0xcc2369c6d30b65 0x16cc2a7847908aa 0x140428284bb097e 0x13ce279816a897f) (w 0x140600184af0962 0x12be25884af0005 0x117425d854b0661 0x12fc23c81e10b66)) (q (w 0xc7c3a883308963 0x152e1b184628977 0x112c22782d90835 0x153e02580cc8837) (w 0x18b23a8c025025d 0x12c23bac62904d2 0x11d23bbc093041e 0x224284477985a2))) (q (q (w 0x13be26084ee8a13 0x7dc3bdc4c10a25 0x1bbe04986ee8efb 0xa12260c4c10a0d) (w 0x12fc0f0477f85ba 0x83c04984bf88ae 0x1b4c19847778eee 0x12842fd478188ea)) (q (w 0x14ee29d82c08f07 0x11e23c2c21702e5 0x15242d7832f08aa 0x16642cb47878972) (w 0x10f42b6c56d0b2f 0x16c4266443d8742 0x9414244ff89fe 0x1e262bb8530850b))))) (q (q (q (q (w 0x18123c5c18703d9 0x3e42fd478d892a 0x14d62cc85348f1f 0x24c2fc44cf899e) (w 0x1d4e3a983328f23 0x17523c9c4570db5 0x7f23cac2f905fe 0x45c33c4797815e)) (q (w 0x1e6e36184cc8f33 0x12a625584a90005 0x12ae25c85490661 0xd2a276c59909d9) (w 0x16bc397479d8eda 0x12e6394851b0972 0x7ea2d7c4990bf5 0xe041644729839e))) (q (q (w 0x10cc1cf479f8712 0xa0e14183d48867 0x54a3d0c45d0695 0x16a426a47a38232) (w 0x33626780cc89ab 0x139a267c75107a1 0x125422747a58b7a 0x1a4e11d86928f4f)) (q (w 0x11d23d4c3750bfd 0x1bc06d47ab87fa 0xd2a3d7c3610f5b 0x1e123b0c1ff0ec2) (w 0x5c41124785843a 0x1bc421b417182da 0x1ae40f042258916 0x16f62de85748f63)))) (q (q (q (w 0xf123d9c235091d 0x15e40f187b588b6 0x16cc29285a70a0e 0x2ec3b045078b72) (w 0x1c7c21b47b78476 0x9740dc87848e3f 0xf340f547b984be 0x121a1e6c463090e)) (q (w 0x107c24547bb830a 0x1c6e38d848a8f7b 0x15e23dfc5a70b81 0x1a9419847278e4e) (w 0x148419947c18cc2 0xf8c35b834a8f87 0x5bc09881ea8f8b 0x1f262d885828f8f))) (q (q (w 0x1bca3c4c7890549 0xf823e5c4270852 0x19b415247cd88b2 0x16562d385948cdb) (w 0x16142d385c10915 0x107c232813d07c6 0x15643d081fe8f9f 0x115c0ff47a18a1e)) (q (w 0x16642e0850f0926 0x1f462c285870b4e 0xf823e9c665086d 0x156c22d85710b12) (w 0x1f5620f83dc8ab7 0x156e1a5855b0ec1 0x1d8611d80bb0f41 0x149422d851303fd))))))) (q (q (q (q (q (q (w 0x197c3e885c707be 0x3920ffc23b0176 0x1b4c23d4513871e 0xcd61378405066a) (w 0xf0a23dc5a70af1 0xfec24345798e0a 0x1e863df85848e0b 0x1c6a2ddc6a30b75)) (q (w 0x70c11f46a388ca 0x161a38dc25d04c2 0x1f242a447bf8b32 0xc7c3ba83328a93) (w 0xc2c1d947c9853a 0x16063d285808617 0x15ea3d2c3fd08ed 0x6c06a457b8b32))) (q (q (w 0x1654299459981b2 0x16560ca825e8a67 0x1f4610e8785047e 0x97413081c1047d) (w 0x6e403c81a08383 0x8743c287d1047e 0x1f341a540798382 0x6e639f86608343)) (q (w 0x192a3e8c40d090d 0xa3c32247d7883e 0xf1c2de85528fb3 0xedc14782690696) (w 0x2ec0dc865e8aa7 0x16f605283428373 0x97225ac4b50005 0x1e1232fc207044e)))) (q (q (q (w 0x107c0ff47db8376 0x1f76147855a83ff 0xa9a3efc0bb0c2d 0xbf420f843b0a66) (w 0x14ce1db83de85fb 0x30a3c5c78b03dd 0xa92061c007000a 0x6ac2ed47538ea6)) (q (w 0x149429141ab835a 0xa3c1db83e08a47 0x1f8639f83488a4b 0x1f8e2e481af0be1) (w 0x1f1620f828f0f89 0x161e2c386b50cc1 0x1ad632a81af0bb1 0x1f96084823f04bd))) (q (q (w 0x16123f3c7a10921 0xe141a045858b4e 0x88410c81728fd3 0x1f0618f87c08fd7) (w 0x36c3f6c01f0685 0x6bc31d47ef8146 0x1cc432e47f18ba6 0x1fce1ad86e28e63)) (q (w 0x1fd610e81c304c1 0x1fca3fbc21f03d9 0x88c3dd47f3893e 0x1c8e0df87228447) (w 0xcd20e0c1050381 0x41403c433586f2 0x12ce259800280f3 0x212001c4ad0005))))) (q (q (q (q (w 0x13c40b54085898e 0x12b629c82c082d7 0xb02263c53d0581 0x150416044f18a7e) (w 0x14e62af83648583 0x117a1b2c56106c9 0x168422f453d8b3e 0x117e2d1845e8a7f)) (q (w 0x14e2042c5b10109 0x16c429e45398b62 0x14fe2d3853e8a7b 0x136a268c57109a1) (w 0x16a40b544db8ae2 0x12b62d484ac82d7 0x14a2001c5ab0005 0x163c26345298b4a))) (q (q (w 0x135e2b284d6898f 0x14aa270c56509c1 0x1594259452b8aca 0x13c62b284f08967) (w 0x19f227dc51709f5 0xfb425b4517858a 0x74c0e88500896f 0x1e2c00e81308a83)) (q (w 0x1ed40ef455f83de 0x16e42d984c108f6 0x11ee08c83fd08ee 0x8be11780bb03f1) (w 0x15862e3877b03f1 0x159620b818b0911 0xf1c0bc82d10de5 0xa3c3144571878a)))) (q (q (q (w 0x167e20f862e8b1f 0x17e22d0c12703dd 0x159424245a3841e 0x169619f82dd0acb) (w 0xf122d3c6830cc1 0x77c22985030af6 0x115c1fe811908f6 0x840f5447b88f6)) (q (w 0x5cc2d5c7c70b53 0x98412e8223032e 0x149c13945b18fee 0xc8c19087468b67) (w 0x1ed610f85fa8cfb 0x7ac16f8189082d 0x7823ddc4870912 0x1c6637f86c30e32))) (q (q (w 0x1402258c4bf0961 0x16c209cc139027e 0x16ac0f6413f843e 0x2b605684ae897f) (w 0xf7a2d5c23b0c21 0x16c61db841f027a 0xbc617882f70581 0x14ca3e3c46b0915)) (q (w 0xdb416047f9827a 0x1ab6356839a8ff7 0x7e23fec36d0e2a 0xdb419747ff83ae) (w 0x200e11d84909003 0x1b62402c2990569 0xedc3ea48078712 0x202609d81fa8fab)))))) (q (q (q (q (q (w 0x1a02056c0b30159 0x15cc2b3877b0d16 0x15ce1fe83c28167 0x852340c4650f49) (w 0x11e210ac16b0a2a 0x19c43b1451588d2 0xff43b1480b8ad2 0x63c0c8848c8ec7)) (q (w 0x12b42c6840a901b 0x6d40b584f8901f 0x13e611b81f6836b 0x13e2205c1790815) (w 0x67410d44f983aa 0x204e22d83e09023 0xf8240ac18f03ed 0x6342994817805a))) (q (q (w 0xac40b41918322 0x20661db83c2902f 0xaf615f82bd0605 0xf0a15fc46d091d) (w 0xedc40b42d385a6 0x20761fd84849037 0x54a209c4130261 0x11b4246481f802a)) (q (w 0xd0c16d838a9043 0x209617682b89047 0x1cd6128873502a9 0x19bc345879303f1) (w 0xf0a28cc2510a32 0x101416584750e4e 0x1fe417183e08597 0x13d23c9c13d076e)))) (q (q (q (w 0xb6c14348278472 0x27c414c3410686 0xb1c1c54007800e 0x1ab6356865c8717) (w 0x162a3b4c4650ed1 0xc84400482b8ef6 0x130e26184e69003 0x1e12416c5c70921)) (q (w 0x70403c87b9033e 0x6ec0b94079820a 0x1af42b341c38386 0xbe617c86048d7b) (w 0x11d22ecc0790bb1 0xa2415b482f88ce 0xb5418e483185aa 0x7c15942d58572))) (q (q (w 0x8c428c431d8572 0x8c409e87348a33 0x20ce04f83428e6b 0xcc2275c4eb0e79) (w 0x7b2362c39b0d8a 0x81c38245a98b52 0x1cf641581fc8e0b 0xf14299814b086d)) (q (w 0x170c2bb85850b2e 0x119424585bf0b82 0x52e1fe841f076e 0x19da35ec6bd0735) (w 0x7aa33bc37508ca 0x104e24385a90826 0x99e13384050785 0x7da2d4c2dd050d))))) (q (q (q (q (w 0x7ea116c22d0282 0x13cc25980ad0286 0x83c23b40ad89ea 0x5ac2c68408906b) (w 0xfc42508462906f 0x1b8e1aa86e29073 0x89241dc53d0b7d 0x1c7a112c41f08ca)) (q (w 0x2a38fc3fd08ca 0x36404d883d80ba 0x28406d483f81aa 0xa3c17e484180ca) (w 0x159c335834885fb 0x211622a83489087 0x36a421c8430735 0xbfc21e484780c2))) (q (q (w 0x212606080d8887b 0x1bf202bc05701fe 0x2fc0054235846a 0x104e20987ba9097) (w 0x213601283cf0261 0x36a393c72708f9 0x9d2018c0d50062 0x1962293c4a90a4e)) (q (w 0x1a943b847cd8f9a 0xbb4226484f8cb2 0x1d641cd485187f6 0x214e21f825a8eb3) (w 0xf7242ac17d101d 0x21661a688578d6e 0x15ca42dc40d0909 0x1adc1f04573876e)))) (q (q (q (w 0x1bc6378843490bb 0x213242fc41f0f7a 0x9a4384484d8f16 0x9ec19f4861876e) (w 0x14bc153486386a2 0x219e2bc833290cb 0xd2a434c3b70789 0x73c0f0486b816e)) (q (w 0x21be11881f890db 0x21c619f80230681 0x21ce28787bf07c1 0x1a0a43ac0f90191) (w 0x126437c48778462 0x1c0638081e090f3 0x35243dc189025d 0x9ec1a1487d8202))) (q (q (w 0x2206260857e90ff 0x220e1af810f01a9 0x34a442c53d0a15 0xd0a443c0ff00d2) (w 0xd02444c34105b6 0x128c23148239046 0x10d2446c35f1117 0x1cca21ac3c30cca)) (q (w 0x1bea332c58b0ef6 0x16c0b346fb827a 0x58c0cd825e911f 0x1c0638083329123) (w 0x100a449c1030725 0x73c43744038422 0x106244ac0b710df 0x1dec41644198316)))))))) (q (q (q (q (q (q (q (w 0x1abe3578490905b 0x32a44bc06f0abd 0x4d40b1479b8f36 0x226e13d82b29133) (w 0x21ee1ea887b07a1 0x207244ec09d10fd 0x14f240ec3c306d6 0x2940f741dd83ba)) (q (w 0x7c01180d6913f 0x4a404d81ee803f 0x228e03780d89143 0xf5244bc89701ad) (w 0x1a140fd433b8676 0x8c42328744914b 0x22a609481ea914f 0xa22373c1b70dcd))) (q (q (w 0xa9219ec023067a 0x22ae292828f029a 0xf4c1e881870ea1 0xdd423286bc8ea3) (w 0x23404a84b4915b 0x1e1e1ba8786915f 0x22c6182830d0591 0x19bc05b868503f1)) (q (w 0x15040f048b38cd6 0xd6404e83428a83 0x22d61098478813b 0x11f236cc3830db1) (w 0x1bfc10981df02fa 0x1d7c33048b78ce2 0xc7c2a948b98a22 0x149435b834c8aa7)))) (q (q (q (w 0x170424748bb851e 0x119c2ce48bd8a7e 0x23061ac85bc917f 0xf1a2d0c0a70b41) (w 0x1b5c1a448c384d2 0x23163df83de8daf 0xe1e1c38417090d 0x9723b6c76d0691)) (q (w 0x1f9c1ef48c78202 0x2326286848c8fcf 0x11943de48cb8462 0x233e1ba8688919b) (w 0xf42468c2171151 0xd7c23148d385b2 0x235e1ad846291ab 0x54a3d6c35d0f59))) (q (q (w 0xdd425848d9807a 0x237603180da91b7 0xcf23d0c7a10f79 0xd5c44e433d85b6) (w 0x216e24a885a913b 0xb2a28bc3810a2d 0x6dc44842cb859a 0xe2e161838a859b)) (q (w 0x224615b80231061 0x19f445787fb065d 0xa9417982ef0082 0xb02179c0950546) (w 0x1d5a3fdc36d06e6 0x7741994757876e 0x20440b850091bf 0x78c0ef818f0402))))) (q (q (q (q (w 0x13043aa81fb02a2 0x4f40e7877b09de 0x5440bb81de831f 0x73c27784c1031e) (w 0x130c0a8418f827a 0x1fe409e81910326 0x205c04084b28323 0x78c1e381fb002e)) (q (w 0x139c37f85770cde 0x4641db81cf09d2 0x1b440c744c3827a 0x117a0c7c1cf0982) (w 0x12cc13984670646 0xa7c16884310816 0xf1c1e285710026 0x544014818f0afe))) (q (q (w 0x14ac2c684c302a6 0xf843c984f502d6 0x73c0c883b7027a 0x117a0c8c7f90232) (w 0x117a191c46f0652 0x14a423482730cfa 0x9ce168853b101e 0x117c25483210b65)) (q (w 0x644139846f0646 0xa7c168843102f2 0x63c2bf83c7078a 0xa40a887f90f26) (w 0xedc09e83e102a6 0x5fc10087ca8053 0x171423a865d0916 0x15543af86710a72)))) (q (q (q (w 0xc7c05c80830cc2 0x5fc10088268107 0x19c42e284750cba 0x19640c7c5550ebe) (w 0xd92139c0bd0966 0x102421184f101be 0x80411c816b0b1a 0x11d432e848b02fe)) (q (w 0x63c33885c509ae 0x19842aa875f0aae 0x6e418f808304e6 0x20e132826b04d2) (w 0xcc206fc66b0cb1 0x16b42a384790106 0x151a041c31f01be 0xc7c041832f01be))) (q (q (w 0x37e08f81e28107 0x14920c7c0b70f81 0x22ac1e342738a92 0x1c4429a857b0643) (w 0xc7c3b885470a9a 0x213444f4323876e 0xca61ac80a50b7a 0xd96337866b1149)) (q (w 0xa3c065867f10d5 0xa12205c0b700a2 0x216c1e883d305b6 0x22041e34285881a) (w 0x19fc33042db83c6 0xf3c14344238192 0x16f44448025804a 0x16c00543cf814a)))))) (q (q (q (q (q (w 0xf7614783dc88bf 0xa4c3a34469876e 0x130e147834a8917 0x135e292882b03f5) (w 0x14061608371065d 0x14a605c81d703f5 0x1b0c1bc8779065d 0x132404b452b8ce2)) (q (w 0x28442340978952 0x1526373825e8a73 0x1c822b8c88f0015 0xf3a2bdc0bb0476) (w 0x95c0b381610d76 0x2940f643cf84a6 0x19f639388688b67 0x5640af83cf01b5))) (q (q (w 0x5661ac85b3014a 0x36a1e7c5a10ae1 0x1a0adc25302b6 0x4a40b383cf00de) (w 0x94e052835902b6 0x106c163829b05a9 0x5cc003819d1046 0x42c12b80370016)) (q (w 0x94c0ab80db01ae 0x294094815902b6 0x16cc10b821f043a 0x2940f785a106b2) (w 0x17d407885ca800f 0xbfc17d8644806f 0x55e0e788a681e3 0xdd41cc86ab0cc1)))) (q (q (q (w 0x2e405e809682b3 0xffc379415b816e 0x6761e383c505a2 0x94e32684950c95) (w 0xb562f883590c95 0xf3e1fb806f02d1 0xffe1db841f0fcd 0x13922b8c4a90989)) (q (w 0x108a272c1210966 0x76c04b45b3816e 0xeec040802d0a7a 0x11d41a38661002e) (w 0x155c198832f08f2 0x16fc2e086c30ce2 0xeee18f84650d9e 0x20401682e10e8d))) (q (q (w 0x19841cc801704de 0x15bc198832f068e 0x17042e286c30aae 0xa8a016c31f0b7e) (w 0xf7a170c2ef051a 0xbbe38881fb08b6 0x10a411c88c90ea9 0x4640f1467f8282)) (q (w 0x1b463c483c28d57 0x77c0f0801509c9 0x996132874689cb 0x1c9e0e780b703f1) (w 0x1d52041c4650105 0x4f43cb4747827a 0x1e26232867a8ef3 0x107c38f47938d16))))) (q (q (q (q (w 0x1f2e1f588d68f2f 0x6423fcc45b07b9 0x1d1c0ef823702fe 0x1c4433786ff039e) (w 0x13a42bb83c509ce 0x544407c3b70232 0x208e05287ac902f 0xd32413c0b706c9)) (q (w 0x12c0aa4847816e 0x133e26783d28097 0x56a426c3270a79 0x146200bc32f002e) (w 0xd3228cc0f9016e 0xe414d488190ee 0x1a2c3318658911f 0x1a9c12548a78cd6))) (q (q (w 0x4f408c88168d4f 0x1dde1ba8776902f 0x1523e6c28f0f99 0x2f40d040558ae2) (w 0x204c0fb41a1852e 0x204e3bd87110ae3 0x1f32464c0ed04a1 0x6423e6c66b0e22)) (q (w 0x82c08c88690e26 0x11ee1fe847b0426 0x21dc34285610921 0x55a46bc0b70462) (w 0x20427248e1827a 0x73c3a381e103f2 0x1d9420187a50286 0x13043bd8465041e)))) (q (q (q (w 0x1e242df86710b8e 0xf6c3a244038462 0x235c43b88810d0a 0x1e22471c0b70462) (w 0xa3c3ea4789844e 0x15d4345878891cb 0x196422c83dc8f13 0x1b3c2e085570b0a)) (q (w 0x10dc122867a91cf 0x19c42c885c30f4a 0xff42c187110f7e 0x16c2122c465083e) (w 0x1a142b0467b8e22 0x1b74342c6830ac3 0x1dc2474c231016e 0x1d043de46d38da6))) (q (q (w 0x23ae12287d48e83 0x170422c858507b9 0xa3c20f87bd0e82 0x23b608c81de87bb) (w 0x2b2477c2690665 0x9a438c48f18116 0xc941a348f38126 0x9c41e348f5851e)) (q (w 0xc9c25748f78236 0x131c2b1837a91f3 0x8cc11584f486f7 0x131e18f852a8457) (w 0x1ef42b1c45307bd 0x4f43e648fb883e 0x23fe05e84ae91fb 0xe620d0c1430341))))))) (q (q (q (q (q (q (w 0xa86179832d0542 0xcba179c1010481 0xb4c19749018a4e 0x9d428042d384de) (w 0x8c424645018a5a 0x4c14f85269207 0x24161ed8490853f 0x241e106811d03cd)) (q (w 0xa3c09e874d0a4d 0x1274130429f853e 0x3c40f474d843e 0x40c08685cc903f) (w 0x6960d284f28b9b 0x123c171846b0581 0x8dc15f42e38922 0x73c08a8678857f))) (q (q (w 0xdc429d448f8232 0x6a40d2490986f2 0x63402a8152834b 0x54425784f3034a) (w 0x11bc2ce418d8272 0xb3c29341a989e6 0x11d2237c3310666 0x40c2fa490b88ae)) (q (w 0xf8e09e83e2921b 0x6923ffc0b90ffd 0x12bc02a814f09f2 0x53e42580d480ab) (w 0x4242f041a58062 0x180227cc6a90bda 0x1074227490f821e 0x244e35284c29223)))) (q (q (q (w 0x245630081090be9 0xfa4092840f07ad 0x4a41668784824b 0xf5e08085f4859b) (w 0x1b9c24488d1070d 0x87c3a686ed0446 0x103e107847c870f 0x77c27281750495)) (q (w 0x17b4049862a89cb 0x246607a85ca922f 0x1eb248dc2910695 0x24762fa85fd0206) (w 0x18ba48fc3b7078d 0x177a490c5f10126 0x2f448d49238f22 0x243648686009237))) (q (q (w 0x24962fa80ff0b95 0x1a621e4c3fd0791 0x4740ef492786ba 0x81c3a54929841a) (w 0x12741c3474b87a6 0xfbc3738168870f 0x34a24ec12911a2 0x8fa468c05b0182)) (q (w 0x231e4638261037a 0x1b9c0a2805b02c1 0x59c1f481328dcf 0x9ac132416182c2) (w 0x1d2e3a581f084cb 0xb4a493c06f124d 0xb4e2bb86c3076e 0x34a1c8c3910591))))) (q (q (q (q (w 0x77a495c089121a 0x2034125417d82fa 0x10962128436901b 0x23404a84af1211) (w 0xd1a496c333065e 0x149a336c28f0cda 0x78c1678019077e 0x57c06d42cf8666)) (q (w 0x149e08180d482bf 0x10ea497c35b0d75 0x5fc10a456d8ada 0x24c6100819302ff) (w 0x1974367847908ea 0x21a2499c46506ea 0x171447d49358aee 0x24de2ac875f0f7e))) (q (q (w 0x9ce31682730f91 0x1e923e4c3611145 0x1b7449945938b26 0x15543af86710b8a) (w 0x217443548a38cc2 0xdee137837a90bb 0x1982215c42b0899 0x24ce05b844d90ee)) (q (w 0x244e18f89130ee1 0x24e623c820703d5 0x24ee20683e907a5 0x22a21c3c10f070d) (w 0x5940b481950436 0x1b4e36984788437 0x16e02d80c10d31 0x7bc04d80a10016)))) (q (q (q (w 0x22a61af81b90bea 0xfcc49ec49f08c5 0x22a64548606927f 0x69648681a50be9) (w 0x6941e480890e0d 0x24fc1ca82690c0a 0xc7c0dc85fd06be 0x22a408981270c0e)) (q (w 0xf2634686dc834b 0x1804041c3750105 0x68425a47078bfa 0x1c1a454c65b0582) (w 0x18c22f41a5834a 0x6960d2860680c7 0x16b222fc12903dd 0x117c30147078f26))) (q (q (w 0xf543bf83d28f27 0x284195860307da 0x180a3c9c1a50f26 0x6960d287930252) (w 0x51a144c2890575 0x7bc0ca88910076 0x1bc1fb83cf02ca 0xb94144419586c2)) (q (w 0x1c22144c8310586 0xf3e15d8263076e 0xeae1b0831f0756 0xeac2538447079d) (w 0x180c12c8361063e 0x59c44b80d90112 0xa2414d803b0072 0x65408981271062)))))) (q (q (q (q (q (w 0x1bc1b08463096e 0xe619581a507ee 0xf0c17087d510a9 0x14d43df8801078e) (w 0x1564361857705a6 0xedc14786590aaa 0x18042fe831f04d2 0xed444983ac834b)) (q (w 0x121416182c505b2 0xf434c42598aca 0x1f5415280ab0c2e 0xc7c134828f0986) (w 0x2c02d860e8757 0x1a2c29a857b0756 0x151c2a6866b0e22 0x24fc12c836b0662))) (q (q (w 0x96618f849706be 0x28412c84710349 0x6960f780890136 0x180a12cc5230b35) (w 0x3c04b41a5834a 0x2f42be8537054a 0x21842a983c70172 0x9a418f83b7051e)) (q (w 0x17f408980c50757 0x6963018039034a 0x18c10dc1290435 0xe40d283ed1142) (w 0x1efc3ea860480c7 0x125418f83470ab2 0x49c418828b0c06 0xd8410d8463032a)))) (q (q (q (w 0xe403183f700de 0x22e40fc40398656 0xf409a816480c7 0x8c405b80cb03fa) (w 0x134c3bd863b0be2 0x69620f88e6832b 0x12321e7c28f10d5 0x1a2c2ce83df03e6)) (q (w 0x107c43485750e22 0x125423144b7876e 0x177a2bdc3f30a6f 0x2240f7457d8072) (w 0x155408986c30666 0x15f405b886b0aa6 0x17f4134831f051e 0x8c3bf459b8c06))) (q (q (w 0x32a011c3d507a6 0x8c0f74617807a 0x166c1f681290047 0x44c44c459b8656) (w 0x12dc1ef86998346 0xff412282310e3e 0x179c232841f076e 0x12de2f785f30be2)) (q (w 0x11b40ea883b1041 0x128c49985fa83ab 0x128c24b84b7125e 0xe418f87f3125e) (w 0x181a25bc59b07ee 0x12dc05b86011146 0x1ed40f644b78afa 0x21e42fd47098112))))) (q (q (q (q (w 0x2dc3e0871f86d6 0x15f425b89330e12 0xf4c13c8418896f 0x7ac2bec3d504f3) (w 0x1c2609483f70fe6 0x19c419880890e95 0x119432e85bf0d86 0x1d2e1ba831f0462)) (q (w 0x1086210814107bd 0xfdc2f9874b0bd9 0x17723a5c7090252 0x24cc3a545dd80da) (w 0x11942db89388e97 0x17b41ba83310e16 0x22438481290be6 0xdd4303445f88be))) (q (q (w 0x127407b85dc8eff 0xc7c451863d1086 0x117c300877f016e 0xe418f87090e96) (w 0x24ba22fc4b70b36 0x3dc2e5449d892e 0x24cc38f80b71086 0x1b424e85df0c02)) (q (w 0xfdc25b845f0436 0x17e401c831f0b36 0x86e2bc832e8073 0x14d43b882e10ff5) (w 0x15542ac84b50d86 0xeac32c866d0022 0x207419743ab863e 0xccc008879a88bf)))) (q (q (q (w 0x1dc4352891a896f 0x16dc23a4579863e 0xcbc10d870b08a6 0x1a5a10dc40504de) (w 0x15643af87bf0b8a 0x10161498427068e 0x7a2cdc35f127d 0xd8435d401f8186)) (q (w 0x1efc3fc81f88bbb 0x130c2ae85590ef6 0x97420a823e8cdb 0x1b0c46f4415890e) (w 0xc7c26185530aaa 0x1c0a2a9c3b704d2 0x12bc45786a5823e 0xdc41bc89090582))) (q (q (w 0x1b7439f87668e3f 0x2f438f828d851a 0x1554330471f8172 0x79c1e088348e7f) (w 0x15742aa84c10ce2 0xc7c38f474b841e 0x8cc406471f84d2 0x79c483811f0a82)) (q (w 0x146c2df85510982 0x130a119c3330e32 0x114c1e185750cd6 0xff418f82690aa6) (w 0x16b41db859c8ee3 0x1dfe0e7831f0f4a 0x35405587711239 0xd7c1ca8039121a))))))))) (q (q (q (q (q (q (q (q (w 0x1e942d6868b0f66 0x10923b8c039041e 0xa541a341a7834e 0x7440d385410de6) (w 0x241c1b8811f03c2 0x22425883350a0e 0x130433585970ee2 0x1e942dc85ad0b6a)) (q (w 0x83c18f860507fa 0x32a08fc4650072 0x8cc26680b5007e 0xfe18f826911e6) (w 0x185a0d3c7190e7d 0xa2c28282b709a2 0x1d2c1e0834b03ce 0x119418f81a704c6))) (q (q (w 0xd6c1fb80b7041e 0x83c232803f0c8a 0x6520d3c49f0072 0x11dc28385b90226) (w 0xfc32283f7034e 0x76449085f108ca 0xe4107849f0486 0x65638f86d2807f)) (q (w 0x119401c820f0efd 0xfe24f811f007e 0x8c433486b90e4d 0xa6a0e8c5f1034f) (w 0x79e15b82bb05ca 0x216201fc03f0c0d 0x10c441a42338526 0xcd645c8726852b)))) (q (q (q (w 0x139201fc03f0c05 0x9921a5c5230982 0x16e4496872f06e2 0x2e4146834b0aa2) (w 0xc7c118844d017a 0x1132212c1cf041e 0x19ac33044318156 0x134633484cd89fa)) (q (w 0x1912272c1490849 0x100c3ef45078806 0x11342728507124e 0x742272c3b90072) (w 0xe410784e50806 0x134605b84d083a3 0x127c01f843103a1 0xb84160403f8c0e))) (q (q (w 0x1e1c23388af0a62 0x86c13486d30af2 0x103a0e8c31f06ea 0x19c43c381df0782) (w 0x73c1ba820f0dfe 0x151407d830285c3 0x196c457839b0732 0x3620d0c31f0342)) (q (w 0x190434f806f121a 0x77c1de84768607 0xef637f86710a7a 0x59c03781950c81) (w 0x1ccc0fc81a3026a 0xef428d850b0496 0x193c0e784650462 0x1cba1dec20f063e))))) (q (q (q (q (w 0xe410783c18792 0x129c1f983bd06ea 0xef601f82430072 0x17b21e4c6c10a65) (w 0xe4107803f034e 0x16fc36e440f877a 0x1ddc2f7803905c2 0xef601c83bd081e)) (q (w 0x181a207c31f109d 0x109418143bd877a 0xee406281490372 0x2dc26643038072) (w 0xc0c48b85ed03c2 0xfc0ec81cf0862 0xfe01c820f077a 0x1b74015834b0b8d))) (q (q (w 0x73c0ab844d0462 0xdd410784b1011a 0xe41dc814902af 0xcba01fc3bd007e) (w 0x1c5427b82650ff6 0x17141068209045a 0x1d7c1a5877b0d86 0x2e405e855d0aaa)) (q (w 0x8c44408767080a 0xe40e78149063e 0xfc3034303851e 0x180425185fa807f) (w 0xfc2fd434b807e 0x1bbc1df8332877b 0x1cfc37f86c30a7a 0x2dc0e78093063e)))) (q (q (q (w 0x6425b43bf88ca 0x8e40b584e30242 0x1b3c217878082d7 0xe641ba831f08ca) (w 0x151c361868b0ad2 0x138427a442f8662 0x155417f88b701fa 0x210c0ac8239046e)) (q (w 0x24020acc5a70cc2 0x15a420083fd0d86 0x10ba200c3990cea 0x562217c375063e) (w 0x73c0dc8375063e 0x3f420f88ac82b3 0xc26e840105fe 0x23404a8159017a))) (q (q (w 0x6e40418465085e 0xe418f83750c0a 0xef4250834b007e 0x114c42b403f8c0e) (w 0x107c1ee828f0cb2 0x24c21786048803 0x128401f86070863 0xfe01c834b077a)) (q (w 0x83c18f81950849 0x11cc1e1419588ca 0xedc13485531226 0xc7c26185550aee) (w 0x15a42c181a08697 0xc7c170821b0aaa 0x68610783750962 0x2142188c3110769)))))) (q (q (q (q (q (w 0x1b3c23a8399083a 0x5ac0fc43bd88ca 0x22e410582130dde 0x166c2ef416b899a) (w 0x114e2fd89330787 0xcd605b82310669 0xfb408f84030ca9 0xfc01c835f08c6)) (q (w 0xe420185f0823f 0xf4495411f823e 0x2ac05d88670da2 0xff4147834b076e) (w 0x118c1f686c70a42 0x18ec497835f0c66 0x52418f811f0bce 0x114c1ca803f0072))) (q (q (w 0x83c0d3411f8c0e 0xe41df811e834f 0xefc0b584d0877f 0x52418f81cf016e) (w 0x5ae01c811f0126 0x22e439382470b65 0x5ac31e80b709a2 0x47e01c811f0126)) (q (w 0x52432081950695 0x744258416b8072 0x65601c8375041e 0x5ac0ca84030341) (w 0x22fc2d6416b8072 0x23404a847d1152 0x12c41fe85550b06 0x68417083b70436)))) (q (q (q (w 0x17742f68375039e 0xfc18f816b053a 0x19020b5c039041e 0x5242f685dd084a) (w 0xe401f814902ae 0x55e08f893302d6 0x18ca0b5c375081d 0xfc2f385dd0106)) (q (w 0x65608f81570c6e 0xdd40ca8093031d 0x47c01c81570c6e 0x1aec2fe411f8c0e) (w 0xf43a941578d3e 0x43c44180d90112 0xc7c2ef819586be 0xd2c055828f04d2))) (q (q (w 0x81c3d241a18c02 0x167435f85ad118e 0x52418f84650372 0x43c0e783b70c8a) (w 0xfc35d846307e6 0x19042f48039023e 0xe40d0869f0d76 0xef20d0c11f007e)) (q (w 0x5ac0d041d1838e 0x86e1ba83ba82d7 0x17742fe4247883a 0x86e20f821a85c3) (w 0x113c20d82b10e45 0xfdc1dc81c7048e 0x68417085e90d76 0x91e01f811f02d6))))) (q (q (q (q (w 0xb84123821b0be1 0x5ae01f81a102d6 0xccc2a3866b079d 0x5ac049831f04d2) (w 0x24bc30041a18072 0x6860d0803f0bfa 0x1a2c08f803f03a1 0x16dc36185690a8e)) (q (w 0x6841ba83310e16 0xe418f816b0126 0x5ac21881a08437 0x18020b5c21b0072) (w 0x177432141a18786 0x17f42ee85de8437 0x17ba170c083048f 0xb840d0421b8436))) (q (q (w 0x69432a41a1807e 0x69432842e187da 0x68417085df111a 0x118a0d2c11f02d6) (w 0x1a7c10d82e187da 0x6960b5803f034a 0x22bc36184c70a01 0x1d0405e85bf0526)) (q (w 0x10bc04a8159119a 0xc7c23280830c0a 0x5ac08f82430072 0x9720acc1a50342) (w 0x81c113823b122a 0x2dc45c84d103f2 0x56408f803f039e 0x744218416b8072)))) (q (q (q (w 0x1b0c2b485470d16 0xdd4198870b0b6e 0x5640b5831f0126 0x181c08f803f0072) (w 0x47e14b848a807f 0x19e40acc0110549 0x834104877b0a6a 0xccc38085510a9a)) (q (w 0x6720b5c1cf0e06 0x11b421084f5023a 0x15dc29e87bf09e2 0x15542ac837306da) (w 0xc7c33087c10466 0x47620f83b7039e 0x161406f846b1151 0x1304169853d0aae))) (q (q (w 0x1bf42e385bf0b82 0x2e41db81cf063e 0xbfc21d40df823a 0x11bc00c8332833b) (w 0x68637f86c303c6 0x9420d2c8b9045d 0x6920e8c0fb0362 0x135427141a58176)) (q (w 0x824090836d01c2 0x405c8085041a 0x6840f081e30662 0xc7c0e786ff0d86) (w 0xccc1bd83308003 0x9c435240858d86 0x151c1ed873a81c3 0xc7c016832f0922))))))) (q (q (q (q (q (q (w 0xb420287fa805b 0x22bc118831f0eca 0xb601c844d017a 0xcbc3b3837305c5) (w 0x1dec361875f0b8e 0x48618f850b0a22 0xb438a85bb1001 0x2f445782310242)) (q (w 0xb02016c039089a 0x742090c31f080a 0x6a20e8c0fb0d9a 0x7dc49483b70282) (w 0x15442a3877b0982 0xbfc0e841a9839e 0x7de482876683a3 0x1dec3b2866b0d16))) (q (q (w 0xc7c19985510a8e 0x6a4198422f8462 0xb3c11588bc8353 0x12cc1348331120e) (w 0x1e72115c33304e2 0x1d6a119c143052e 0x1c5407d85c5057a 0x9bc19681210ffa)) (q (w 0x1514118802d04d2 0x1522016c039115e 0x231c1108219047e 0x125c30041218202) (w 0x11ac1324251807e 0xb3e07d876e857b 0xb3a171c78d007d 0xb3e17f81b10ada)))) (q (q (q (w 0x15743bd886f0bf5 0xe401f84990cc2 0xd2e18f8400865b 0x6842df436d85c6) (w 0x73c18f86fd01be 0xdb42fe437b8462 0xb8c0e889250f92 0x94419680bb0156)) (q (w 0x12642fd85df0462 0x94601c8335007e 0x94612885af007d 0x243406a835f0c01) (w 0x1912171c5df0112 0xd7c1d9432d8af6 0x2ac05d82e286db 0x24c0e7823100c6))) (q (q (w 0xb418142e38072 0xece171844d017a 0x1f4407d82070499 0x221c3fd86430baa) (w 0x2f430788af005a 0x11340d284050156 0x177432281cf0462 0x224128803f063e)) (q (w 0x177c1d982e30072 0x17f41a580390126 0x24c2ef82510bba 0xbd4029402d8072) (w 0x131416082a50546 0x21425484b50a62 0x14e132816b01c2 0x1d920b5c69f0659))))) (q (q (q (q (w 0x171429e849307b2 0x15543af846b0ef6 0x10143b380530aba 0x18c05e80b9051e) (w 0x17740e7823102d6 0xe40a4831f018a 0xb4128803f08e2 0x14e01c83350bbe)) (q (w 0xe41818269045d 0xb020b5c053005a 0x12bc13787fb0352 0xc7c070822f096a) (w 0x113405c80bd0462 0x16fc0fb876481c3 0x384000850b0aaa 0xb40a4831f080a))) (q (q (w 0x73c0d2823102d6 0xe4029844d017a 0x212029c34b0003 0x1b0c0d0822b08d6) (w 0x10142e385bf0982 0x18c05e80b90dfa 0xb401f8471063e 0x8c401c81cf0002)) (q (w 0x2e41bd403f80a6 0x14c01f844d017a 0x601c802d0002 0xb6361857708bd) (w 0x9a418f84c30aaa 0x9a4016403f876e 0xaf4197402d876e 0x22bc1ec87fb0a7a)))) (q (q (q (w 0x8ec0a18697080a 0x155436181cf0f6e 0x1d7c2e285590f7e 0x234147831f068e) (w 0x17d4103811303ca 0x181409087d11276 0xb430184010bf6 0xd1c2ae85550982)) (q (w 0xe40e78251063e 0x10042f8402d851e 0xa7401683630af6 0xb61ca831f0656) (w 0x14e05d87e11005 0x91a042c23f04b9 0x184a016c251005a 0x9a405580bb032a))) (q (q (w 0x180c147831f007e 0x2234300403f8242 0x17ec128803f07da 0x94401681570bbe) (w 0xfb41fb87c2805b 0x81c089816504ba 0x19a43778135007a 0x130436181fb0196)) (q (w 0x1554113877b09a6 0xd2403180ed0aba 0x73c049831f0846 0x81c244403f816e) (w 0xdac2ae84c10cd2 0x24c18f87c10692 0xe401f802c80c7 0x664074402d84a2)))))) (q (q (q (q (q (w 0x17400580870fd6 0x166406a825d04be 0x37c055822701b2 0x14c3048101023a) (w 0x212a01fc31f083e 0x36c06a803100ca 0x1824080803f0112 0x1894311841f00a6)) (q (w 0xd8423183f107d6 0xfe18f861d0bc6 0x9c4043c7110051 0x203c0f182db09fa) (w 0x37e0e78119076e 0xa7c38583730661 0xc7c0f087010a0a 0x45c24740e1839e))) (q (q (w 0x96c0d18151023b 0x89c11b80e1040e 0x13a42aa8747068e 0x2e405e81a10a16) (w 0x37c09e81cf063e 0xa4415805481c3 0x46440b880f02a6 0x35202ac13d039e)) (q (w 0x248c2fe836107ae 0x2ac05d80e10112 0xc7c01f813d0eda 0x1e6201fc1cf03b2) (w 0x5540a9823702ea 0x142c274803d0e8e 0x2f435481a101b2 0xc7c05580b90176)))) (q (q (q (w 0x1db406f813d039e 0x73c18f80df0d92 0x8ca070c13d0d3e 0x2ac3b64143817a) (w 0x154364890f01aa 0x22404a808d0286 0x118c2fb813d01c2 0xb418f803f0d3e)) (q (w 0xa840a9403f839e 0x50c11b811d03c6 0x17dc09e87470a52 0x130436185350ace) (w 0x1564335877b09de 0xc7c1a3855d0aaa 0x122202ac28f039e 0x784198820706d6))) (q (q (w 0x224441860081c3 0x13f42a380e10bbe 0x4f43ce80ab0e76 0xfc14780550bee) (w 0xfe0e7802d063e 0x15609d82910f39 0x21a01fc03f0bf5 0xf142bf857509de)) (q (w 0x21e0e783b70232 0x96a070c7f70bc9 0x5bc0c2826105e6 0xfac1f8841702da) (w 0x18a437482df08c6 0x55e0f68489090e 0x47e1a387c7023d 0x55c0b5c21f0bf1))))) (q (q (q (q (w 0x38601f808901c2 0x17243f180ed0879 0x14c2f08079082a 0xfec34f85f1083e) (w 0x121c1e687d106d6 0x179410f84130df2 0x183a0bac31f0bc6 0x19ec317405380a6)) (q (w 0x118c19883f10a8e 0x18b430c86290dd2 0x616244836b0826 0x6561b083eb08c5) (w 0x107c068841500a5 0x6543148645079a 0x55c18f81850fa2 0xb4070817502d6))) (q (q (w 0x1efc1904053807e 0x15542ac85770a6a 0x18b43ba8347076e 0xa3c14e831f0c32) (w 0x55e200862e81c3 0xa7431687750645 0xee4200863082eb 0x122430c836b02ea)) (q (w 0x11c418f81ed090e 0x100431884ce82eb 0xf940ab41858772 0x87c0708185830a) (w 0x11c418f81750442 0x974111823e81c3 0x87c2f084f90e9a 0xd8c3e280bb072a)))) (q (q (q (w 0x1f441e6813d0be2 0x178c2f2821f0826 0xc8c30c4175853a 0xa74209862d0eea) (w 0x55e3e881568333 0x18943ef813d0ab5 0x974113828f0802 0x55c1e680d1082a)) (q (w 0x12241b581990fa2 0x61413940d1863e 0x88410f8619027a 0x384044817501a2) (w 0x11c418f832b00a6 0x198201fc03f005a 0x107c18f811f0172 0x16bc01f85fa80a7))) (q (q (w 0x170c47b8052807f 0x1efc2bb82d30ebe 0xc7c2d885830b12 0x1a4441f4053876e) (w 0x3dc2a740d19082 0x2c4077842281c3 0x18e05b80628163 0xf7c0e583191221)) (q (w 0x18a407083f10ba2 0x1db425e84cb08b6 0x47e05b813d06ca 0x198422d88c50ab1) (w 0x167c09e80b70eda 0x5340654157863e 0x1db42ae86ef09a6 0x2dc0e78661099a)))))))) (q (q (q (q (q (q (q (w 0x18a20a6c093063e 0x126403141758816 0x161c08f4063807e 0x47e18f8157016e) (w 0x7b41b58089031d 0x47c0abc21f0df2 0x47e031803f0932 0x2c407684150c11)) (q (w 0x2dc20980890846 0x47c30c821f03da 0x126401f802d00c6 0x126410f84128163) (w 0x18aa0c2c5f9023f 0x1f2a0ccc49902ae 0x1e440ba41a18932 0x6640d08157063e))) (q (q (w 0xfc0168499030a 0xb42fb80630162 0xf3409f402d8bf6 0x1264087835f070e) (w 0x424042403f843e 0x2f409d876c80c7 0x2c602e80d2810b 0x34e13f812d07a9)) (q (w 0xa209dc28b1061 0x15dc27687bf11ee 0x4641db850b0a1e 0x171c47d413f839e) (w 0x1c4434588fa82af 0x616208845082eb 0x4fe118813f0e8d 0xb20ccc6b90e8d)))) (q (q (q (w 0x4fe2fc8603027e 0x125420687510fa1 0x17dc09f81a187ca 0x69614786fa827f) (w 0x1bf20d4c7d310d1 0x12aa0f2c7470a1a 0x1c7436f85bf072e 0x7de0d6841f0dfa)) (q (w 0x18140f2c23103c9 0x17e409f85f7005a 0x121416c8564827f 0x8ae08a81de8447) (w 0x782020c04102a9 0x8be0e782310d4e 0x1c2202ac0bd00a9 0xf941424233893a))) (q (q (w 0x75611b81d4848f 0x105a014c1190051 0xa1c244818b0dc6 0xb7423183cb10e2) (w 0xe142428353067e 0x13ac28e424d892e 0x24cc016425187a6 0x9ce1b0846284df)) (q (w 0x9bc24a83f10bbe 0x180c0298604850b 0xa4609e83fe80a7 0x1df20fbc31f03ed) (w 0xa7e3f385c708b6 0x118a150c41f0dfa 0x9cc2f881f70d3e 0x14c1f5802d0462))))) (q (q (q (q (w 0x17b2151c26f050a 0x181215ec5f103ee 0x3620fbc23103ee 0x174060851f1192) (w 0x26c0a8800b09da 0xb4e0f581ed0226 0x81c23f82510495 0x194430981ad05a6)) (q (w 0xaf41b080d303ee 0xa8c24b8693027a 0x8c4142805307d6 0x17f409f826f005a) (w 0x7de1f8827280a7 0x14c2fb4251892a 0xa160d2802c80a7 0xb2029c0530bee))) (q (q (w 0x8d2029c0530002 0xa211ac6870a1a 0x8d2151c71109da 0x204c2a342358462) (w 0xcf415a42bd8aa2 0x3e42ef42d381b6 0x2440ad844c85b3 0x2462ef81d9005a)) (q (w 0x2dc42e845b0f39 0x14c048813e85bb 0x4f439e85b08123 0x3b40d5873485bf) (w 0x35c06a803d00d6 0xb8e1b0844d0156 0x18242e780ff01a9 0x113434981d10156)))) (q (q (q (w 0x22411882e30c4a 0x746016825106c2 0x35401e80ed0e69 0xfac15b42e381ae) (w 0x193c032827f05e7 0x156c16f800b0516 0xb8c05580c1017e 0x4f40d686930c26)) (q (w 0x74431086510462 0x22418f802d04a2 0x196048836100a6 0xb40d6c1a50bf9) (w 0x2f413483aa83a3 0x2040e8861d0c46 0xcac12381d9018a 0x744226802c83a3))) (q (q (w 0x94609e82a083a3 0xa1413fc2310c8a 0x10043124285805a 0xc7c0e882850c3a) (w 0x244032813f0c02 0x40c061406580a6 0x1e2c06d80d70262 0x2461af855f03de)) (q (w 0x244061c26f0bbd 0x4fc03280530112 0x4fe09e87dc8123 0x17343ef81ab05f9) (w 0x35401e8103021a 0x4fc05580bb01ae 0x7461188089063e 0x19b430480ab0a4d)))))) (q (q (q (q (q (w 0x744312841f0d26 0x65412382310bfa 0xcac04880c306be 0x125c0298089063e) (w 0x15c2029c02d00ca 0x15742ac877b0f7e 0x10a4416822c80cb 0x402940918462)) (q (w 0x14e2ff802d805a 0x17fa061c19702e5 0x14343904197849a 0x746118886f10ee) (w 0x26625484c90131 0x5604c801503bd 0x77e11c81370ea9 0x21b2116c0bd1011))) (q (q (w 0xfec49a4015802a 0xa16194846284df 0xd92150c381067d 0x13fc43642df827a) (w 0x98c40c42e38192 0xb7e05d82de85eb 0xd3416f828f0c39 0x1a1a16fc66b0176)) (q (w 0xbf611d80bb0ed6 0x4f447687cd09f9 0x5bc1204303839e 0x2ec09f416d82da) (w 0xd9427e88ec82df 0x17dc09e80b70c06 0x16a419f4241839e 0xbf2190c48510e2)))) (q (q (q (w 0x182430e8323851e 0x13f416f860e8653 0xb7e0e788ed0606 0xc0e30a83230c85) (w 0xc0a191c853090d 0x81c16fc32905be 0x9bc28543238646 0x81c3a38119090e)) (q (w 0x89c16f83290606 0xd6437184630646 0x121c21f826084df 0x1fac03d80e885bf) (w 0x394348800b047e 0x27416f82210432 0x9bc08087ef050e 0x68428b83210712))) (q (q (w 0x1ee1ac86e308c6 0x39610382410bbd 0x13bc260881f0d55 0x46404388690afe) (w 0x180c043c13d039e 0x39424383fb0bee 0x23b203dc07b0342 0x3960e780870e0a)) (q (w 0x90629285810f45 0x103442d833707a1 0xb7e1ac857a84df 0x21d4494822911e1) (w 0x1dec26984c10e4e 0xd34333855d008e 0xa3c05b80f9039e 0x33606682a6808f))))) (q (q (q (q (w 0x1e740fd845910e5 0xc0e1aa86ba8453 0x8a2142c3590509 0x47a16ec2dd08ba) (w 0x9ba191c21f079a 0x17ec191811f07ca 0x1fac0e1842a823f 0x4f429243238432)) (q (w 0xb7605b82dc8653 0xa3c16e432d827a 0xc141d642dd827a 0xc341d6433586a2) (w 0x1ec4393430d86a2 0xd1e1ac8462866f 0x4f419487bf0ec1 0xdce0e481668697))) (q (q (w 0x1c82072c19901c9 0x8ec05d86830ac2 0x3ce07985f48333 0x1002191c3230591) (w 0xcfa1bdc3dd08aa 0x97a1c3c27b06ae 0x2e447f439781da 0x18b419486288757)) (q (w 0x22c415d43b38c32 0xaec01a82b28777 0x2d414b834c877b 0x18cc1bd863a816b) (w 0xf0e24a8499077f 0x6942fb43cb868e 0x18a411880e4879b 0xf34072c6430c3a)))) (q (q (q (w 0xdec31243cf8796 0x19121eec1a507af 0xf7e30e862903ca 0xf2c1e7849507ba) (w 0x125403d85fa8797 0xc8a1e7c3cb07f2 0x1c6c1cc848305da 0x182c1b583890202)) (q (w 0x1efc2b787610642 0x163c1d9813d0b12 0xf3c31586190c4e 0xfe424a83590a2e) (w 0x3941e683218796 0xc841e583f9092a 0x186c03d83d68643 0x17c2191c3c30c3a))) (q (q (w 0xb742f3837b00f6 0xf0c19083230bfa 0x18a416e861880f7 0xc8403d83238bca) (w 0x178c048804680f7 0x742023c1cf0c46 0x6940234091816e 0x188416e85ec808f)) (q (w 0x1ec0728047808e 0x11c1ef40e58642 0xc8403d80e5092a 0x17c2023c3210646) (w 0x11a03dc49506f6 0xa142ef4047849a 0x2dc44040e5808e 0x11c072811f051e))))))) (q (q (q (q (q (q (w 0x39419683d6823f 0x1254072c28f023e 0x7b42408340823f 0x15aa190c0a506b2) (w 0x14407c828f05f2 0xf5c190807b0c02 0x11c07283c3023e 0x238c43b8844808f)) (q (w 0x11c2fe4051816e 0x1844254047849a 0x15c39680db01aa 0x242404c406181fe) (w 0xa54246407b895e 0x13f4260868b0b72 0x11940e781e1045e 0x39616884088133))) (q (q (w 0xf2207dc0fb073d 0x1f9208fc2390282 0x5063fa871b0fb6 0x78608b826b0da9) (w 0xc6a117c19b0b29 0x9ae16282c70a2e 0x9ac18a88630445 0x96421c422386fe)) (q (w 0xa3c05b80cc84b3 0x18fc2f585d7009a 0x93a066c2ed04d6 0x8c40d8841f04b2) (w 0x88c31a85d70c96 0xfec01680cd062a 0x3b42448485040e 0x40c08483ad05da)))) (q (q (q (w 0x3361bf83b1020e 0x38a081c2230bfd 0xdfc3f48369040a 0x1714331834e81c7) (w 0x39c26c84db0aae 0x37411d80bb051e 0x38c308863f06d2 0xdfc1d880ed0912)) (q (w 0x40a066c02d019a 0xeb4066802d062e 0x9a440c40cd86fe 0x38e016819681bb) (w 0x8aa073c221047d 0x4b414141038426 0x65e1b782c0820f 0x1c3a102c1cf066d))) (q (q (w 0xf9443d422387e6 0x93e2d1872e8457 0x7da12cc889050d 0x13ec0d9426b8942) (w 0xa561b7882e8367 0x73c27e82a30a05 0xb06251892e8547 0x107c2328593086d)) (q (w 0xdf41d842c787fa 0x1dec3df815685a3 0xfac3a441578a1e 0xc56469874885f3) (w 0xd0a057c0af01c1 0x941a140e18146 0x96446040259112 0x4f4394425986b2))))) (q (q (q (q (w 0x4f414782288637 0xc461c183108643 0xc8e24f83e508c5 0x1c5a070c27d01c1) (w 0xcb61db8757027a 0x23b4196826d0545 0x27c1a0432d839e 0xda61268606866f)) (q (w 0xd021b7c3eb1135 0xdfe195836b0dca 0xb1e163865f0f2d 0x81c113870708ed) (w 0xb1c0d1826104be 0xbe2163c46507fa 0x1b7217cc6d904f6 0x7f60fe877b0b8e))) (q (q (w 0x22121d6c23107fd 0x75e0eb8529064e 0x2292193c19f02e5 0xec609e893702ae) (w 0x1b8a128c23104a1 0xc4c0c243b3892a 0x1600280a8830b 0x1144227818b064d)) (q (w 0x128437140a98406 0xdd418f86c48627 0xdd43398398864f 0x12e0d7804a8733) (w 0x19720d7c29f0919 0xf0e05b829f8d0a 0xf260dd87eb0fa1 0xf22127c36b049d)))) (q (q (q (w 0x5d42b343c98936 0x196447c853a8797 0x28c3f643cd884e 0x160048004879f) (w 0x2610181810185 0x9b4192881b0799 0x99c1e38659069a 0x17042bb85570b0a)) (q (w 0x239c14783b70b7e 0xf3413681588187 0xd34133802b064a 0x30c292865908d2) (w 0x155c2df8577051e 0xedc2e085850e86 0x19840fa853e8057 0x155c232869d063e))) (q (q (w 0x25a061c3b70b82 0x11e404081db04e2 0xa5c198853f065e 0xf8418f866106ea) (w 0x16fc33886c30d3a 0xedc2e085850aae 0xae01584650186 0x2a034c06906e5)) (q (w 0x206005812d0506 0x1fc204bc02d0bd5 0xc3c15d40c38356 0x8040bf412d84ee) (w 0x5e423b415988f2 0x1b3a0bfc2110496 0x23420c0c65d0326 0xe0c18641938202)))))) (q (q (q (q (q (w 0x76e1aa836e8357 0x2a2034c3f300d1 0x73c01440098012 0x2a625281408053) (w 0xbe20a0c0a504b1 0x2540f041f586aa 0x1bc1ae82b883c3 0x846161838c8403)) (q (w 0x170406385570691 0x31e20f87bd0d7a 0x23720a8c81502a1 0x6e4329424b8142) (w 0x31427c810f005a 0x4c00782da84b3 0x203c3a781530546 0x4641db81cf027a))) (q (q (w 0x4e1c782d0801f 0x99e18f86b10985 0x1baa136c31f11dd 0x223a07ac0f50362) (w 0xed406c82d305ce 0x43418b806b06da 0xe4a086c19506be 0xdb41da83670422)) (q (w 0x1efc014419586be 0x7ec0a9850f008a 0x218a014c119101e 0xf6c36b404586fa) (w 0x1d1c11b86788423 0x45c08c8115039e 0x9c605b83b0822b 0x7bc10381130cf9)))) (q (q (q (w 0x9d213bc3fd03da 0xa5417842758f56 0xc7c197428387fa 0x93c1d7429586ea) (w 0xcc0a3424f86a2 0x9743ed825e8547 0x12fc0e142c38942 0xb460e3821f0792)) (q (w 0x8740e382cd0835 0x1dec2778150859b 0x1e142fc4137826e 0xb4e19d81f082a3) (w 0xd041a28355050d 0x17f4135860485b7 0xb9e02e884884d7 0x188420e82cd0dd9))) (q (q (w 0x1dec2e287790926 0x1194330855d0ebe 0x184c32986470176 0x11943d48758859b) (w 0x2dc33040ef81de 0x197430885c10aae 0x3be166860701de 0xb3610f82d104c1)) (q (w 0xb0c11f822701dd 0x3be25082cd0fea 0x3bc34e81b90bc1 0xd541f882cd0c0e) (w 0x8fc2fe883906b6 0x3be25087f50586 0x1812166c3db108d 0x3be13585f901de))))) (q (q (q (q (w 0x1c94111819b0e6d 0x98410180090562 0x12840e386bb04be 0x1194398419b87e2) (w 0xac602986068447 0x67c22583fb0446 0x81c101822702e6 0xe6407b85d6833f)) (q (w 0x181c11384650d5e 0x8840c5844b083a 0x241768319033e 0xfc412f8261040e) (w 0x187a004c4a10dc6 0x198430885d7015e 0x1c9c26585110ebe 0x89c11e80b71166))) (q (q (w 0x17fc04988da815f 0x97410382190c0e 0x240e181cb015e 0x2625086e30336) (w 0x2be0498375031d 0xa20c5c02d0c0d 0x841154029827a 0xfc413d887f0e72)) (q (w 0x24302418f86aa 0x22d2004c5fd01de 0x1b52081c1030d66 0x2541158263022e) (w 0x40c27983ab001a 0x1d1433f876d046e 0x4f4232831f06ea 0x178c0ec81a10c0e)))) (q (q (w 0x66c07785ef039e 0x181413580090bd2 0x340c785ea801b 0x66c07781d90bde) (w 0x181413580090bd2 0x17a434e8838801b 0x25411b818c822f 0x37c407874503ae)) (q (w 0x73c08c813d076e 0xc7c0e78103010a 0x25c303846506ea 0x178c00681170656) (w 0x9ac00485e90336 0x4c60501de 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11342094401),(1,216055242866692),(2,98966248267911),(3,8265100717857529208985),(4,869282696529715272),(7,55529364168745),(9,77379554476576516424859807),(10,762596453855854163665327636486),(11,102762089251004094200602645),(15,972885832011817093),(17,8560320691077555593380),(18,8597155632979574562964),(20,3726481021160122425366),(21,14131183310306911461400),(22,2072661),(24,972865490711117959),(27,86871083065377),(28,11342094388),(31,1139534413736353945),(32,10920801280799883444231),(34,1031448024424554697),(35,1139536064346128552),(37,10920981420936486133777),(40,532505),(41,2072788),(42,369335304974573575),(43,972864940955279495),(45,8302007703608214364295),(48,972894628171948177),(49,9445746381770938744991),(50,188570942292006),(52,1085460430070161553),(60,1153027619626934417),(61,309513120224451282288920018948),(64,8560320691626036052102),(65,68725986992201),(67,59380406329385),(72,4362510361),(75,139102449238040),(76,37783101119885884734742548),(78,117111142949011),(84,8892344059559182336159),(86,767540355626201779705238142980),(87,563003285439946777),(88,7416311777694326096007),(89,23689936918),(90,22951436295),(97,1080969473349263401),(99,36876406899306595080151061),(102,9445872500154973249752),(104,7969898762884168802457),(105,1044961021121699973),(110,1603340847750488137),(112,972894630990520453),(113,2072801),(114,13429734148748914237484),(115,1139516821416157343),(120,1080973868241920017),(121,86867928686625),(122,1441214007527809041),(125,1585320400517603345),(129,37783433282871452972195881),(131,1044961021927006341),(134,1153045213155106961),(138,11437220039022644183046),(142,93693891081159634069897222),(143,67077592096815),(144,9445872482559229943961),(146,1085493417432424617),(150,72846340893926240267346056),(155,1950086129596571684),(156,2140020493476518051844),(157,574473094970082794889727213639),(159,369335305779879958),(160,8412674674295496188036),(161,5503336455),(165,68727060865065),(166,46732801286169),(167,65287897933450025815294084),(168,106115557081140),(171,20871782438),(172,7707625171273715408989293098991662),(173,28588845998084),(175,70427898747191049426509972),(176,596741507091464576815783280772),(181,139101174472756),(182,12819210398),(183,369335305779879967),(184,138551351550127),(186,27716886566),(190,11363685274753373192237),(191,114859759342613973703311405),(192,25636610095),(194,77380587593332631518183569),(197,1015893),(200,13208323652227797712937),(201,7121204408210355814535),(202,633901470742740133036606865561),(203,15053106167432971141196),(204,31),(206,13577312605487772336145),(210,4899479593),(211,562996687028002841),(212,4169459615997775708196),(213,9445746397715535339721),(214,13422305321),(215,67077591777318),(217,123615026459538941398024208),(218,33852284393686771224117264),(220,8389304351),(224,1153027620096696465),(232,4362510358),(234,60479716868155),(237,1031441426616492230),(238,126035018141776923609833493),(239,170427859460137),(240,25692699261630871540932613),(242,62126769479721),(243,8560262138234817020038),(250,9298240002969365553353),(251,140753663238297),(254,562985691710275606),(255,68727060348959),(256,70125999509340898131779737),(258,279256165802778644),(264,1720563078908928022),(266,2361457992901419450412),(269,9445759879369774923800),(274,68727060922416),(276,38486262726678),(278,170427658084359),(279,1153027619224346784),(281,1031448023216332969),(282,62126769479711),(287,106115691282591),(288,3726571094801937383432),(290,1616860993286873153),(291,1139543212245549256),(293,7969808684294551576709),(294,16980386005),(295,63142893891654086006130401708679864385),(296,7583834153),(297,1157541660789178452),(300,869283249036984405),(306,27203967239142594794635270),(307,382846105064488980),(309,106113140654152),(310,1531279404348022804),(311,9335137996365947936981),(312,7583637529),(313,140753059258521),(314,63144901610016973332370042797693640708),(315,6678387956154769383516),(316,623994323909329221329681359012),(319,1080973866564067369),(321,123324453689200277686329425),(322,1153038614743285913),(324,574473094970082798192624205956),(326,562996687967690817),(328,62129185472553),(330,1531292599292960836),(335,8389115926),(336,1139531116745236676),(337,11678310537),(344,1736828),(350,187471430664230),(351,3129403),(352,123708548587689),(353,1085473625820536992),(355,9445602248436692688997),(357,4612235513113841639501),(358,188023937753113),(359,508967237542486033),(360,1139543209829376177),(361,70126147123832480853303460),(362,1080983215097413656),(364,83569393803297),(365,8412706206641256824964),(366,4899282969),(367,1139543211171455129),(368,140752858054825),(369,2213847997219260776468),(371,7969898751339229552775),(375,1860157077788606486),(377,8449581673792694419592),(378,195726291075173),(382,4698054687),(385,140751784190121),(389,77380144799411771631329440),(392,77380144799408472895103136),(393,132505446981825),(394,9298240004618901397700),(397,170427859410966),(398,8560262142083443769477),(400,40135530192918),(401,132506520920280),(403,563003285439774740),(404,196819359965225),(406,3726571104149061410857),(410,77379554490089514330611913),(411,990910679572979859),(414,125359158239381),(419,140753059356825),(421,454903699236790303),(434,27716272150),(436,15101239420),(445,925769),(447,972894627768803380),(451,1031445275242733721),(453,138553499295951),(456,1013432526336262303),(459,1153027620231053345),(460,4612235510913945960508),(469,26642407428),(470,62129185497126),(473,139104395894985),(477,70125999554385140944240776),(478,8560262142083443753095),(479,131954818678848),(480,68725651284028),(481,8389115929),(485,23690354726),(487,972894627769163909),(497,196819963920425),(511,62129185472550),(513,68727060570165),(514,5503574078),(519,55531511914569),(524,1135039063399170237),(525,633901471333153050184327233708),(529,382823562190438420),(535,563012082338537492),(537,12987016795678822506528),(538,34156213174253781957345348),(550,5704785942),(573,563012082606710825),(598,213861052039244),(600,4612100396326377136148),(601,222652312633348),(602,224851335888900),(604,563000535318757408),(605,50583239704596),(606,4899282966),(608,3547445),(609,188021991874582),(619,454903697894588438),(631,3547433),(633,217707194990636),(634,222105241501740),(636,869283245211238424),(644,12147204117),(646,3137847),(649,8302039238151454810258),(650,1711436584052031547),(652,53330676416537),(657,3547457),(658,196819359965222),(660,20804059155),(661,15385147574503101579341),(666,3481929),(667,139104396050648),(668,7969808679346279424133),(670,1878068121400131634),(677,9445777924012371411096),(683,3449175),(687,1026920232118288521),(689,196820836663334),(690,9445872508401713119436),(695,3514721),(697,1603350194404761668),(699,3416421),(702,76171182117838039713030308),(706,3449191),(717,132506252026009),(720,117110136447109),(722,633901773527709959895014637781),(725,116558836432959),(728,196820165500969),(734,972894630655205529),(748,77379665039928123292680208),(750,140750978621593),(812,22951903305),(816,22951927830),(818,197366699671590),(819,315269567779880968),(821,3383639),(823,3383607),(824,3416445),(827,563009333559468064),(831,8187715631),(832,1711436585461653564),(836,186923151433748),(837,3383679),(838,3137917),(839,68725651259452),(840,87421443301508),(842,972894630990749829),(844,1044928025571156005),(845,7969862721992052097160),(846,119302649348120),(847,119303454654488),(848,990910679572979865),(849,563012083210911792),(854,563003285909782560),(855,495449290693918752),(858,8855464055267173736489),(859,2941271),(861,140751985516713),(865,3416405),(869,1062975419631304873),(871,25636610158),(872,32644723813290777401393160),(875,210029673037846),(877,25636585537),(878,25636610113),(880,292766964483670048),(881,140753663336649),(882,84122639433780),(883,58337533773424132162265223),(888,1724940787072729168),(890,117110606307475),(891,117110136283270),(892,1153060607593291957),(893,4698153001),(894,25636511806),(895,3416373),(898,140754467790909),(901,3514709),(902,9297843613625530097688),(904,3383655),(905,2941285),(917,292766964684947476),(918,117108257235078),(919,208915598639164),(921,170428664791078),(924,1044961021927170212),(928,67077793267782),(931,170428463489065),(932,9298240004618901356740),(940,549492487027671072),(942,210562987032656),(943,3514711),(945,1711436585461653596),(947,22951927878),(948,563003285909766176),(950,45083332493334),(953,1585381974309830688),(957,3547447),(961,17248952384),(964,196275644375153),(967,105559626096665),(970,900799097895395409),(971,563012082606784560),(975,139103053717710),(976,24093081713),(979,9335137999664684073136),(980,116556621946973),(982,8301940149613870915732),(983,905316444572688532),(988,9445602264933125587089),(989,9445872508401712857269),(990,25636585585),(991,3481959),(996,905316444572688534),(997,140752858128585),(998,27716558886),(999,68727060611113),(1000,1153060609002873020),(1002,196820165500998),(1003,131955623321684),(1004,131954818023495),(1007,131951999451159),(1013,139101174472878),(1017,16175079625),(1023,20804255763),(1026,65289669037080275546341511),(1027,1139529467276402889),(1029,194072191795292),(1031,163284255154217),(1032,1139542110049312935),(1035,55528894365737),(1041,68009936571621333592703129),(1042,8560262138234951237713),(1043,27716272153),(1044,8412688192242478907524),(1045,2941239),(1049,972894630655205523),(1050,14020088513050138124341),(1051,33853944789819433645621292),(1052,132505648308417),(1054,905307647540011140),(1056,7969898762884168753285),(1057,436899746893004822),(1059,22951804953),(1061,716156463525970052),(1062,1878068121399869459),(1068,60479716769814),(1071,67077793480784),(1074,1855527031841275912),(1076,195720318328868),(1078,169328817643540),(1084,139102986444981),(1086,7969862721992052097172),(1087,1031443076219478164),(1089,1013416029299327124),(1091,6235715653377287422097),(1093,127558450086081),(1094,127558449897625),(1095,13826056343),(1098,170428664815641),(1099,68916741616796746657218708),(1102,1031441426146336915),(1103,117110136406169),(1107,27716558910),(1109,108210962374525363704635429),(1110,563010433071095840),(1111,1842018980395655174),(1114,14020088513049064284205),(1117,55530236461078),(1121,13134536697925339783204),(1125,170982246301761),(1126,25636610161),(1127,1531292599292960788),(1130,140753059455129),(1131,7382507545),(1132,1333140808999944228),(1136,68723839246377),(1138,196820165501001),(1139,8389509193),(1140,8389140505),(1141,563012082606850113),(1143,12544240880419607224340),(1146,22951977033),(1150,27716558889),(1153,210014909087809),(1156,1783494178157273166),(1157,1711436585126035507),(1161,454914145604149270),(1162,106113677393950),(1164,79169199546393),(1167,195719848296484),(1170,88520953937936),(1175,140752589496489),(1176,4095668111911504289844),(1182,132506722246872),(1183,132506252411049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693847,get4 s2693847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x181400487f30c01 0x24c21140098bfa 0x242ff80b701da 0x9ac2ef85fd0626) (w 0xc9c2848768801b 0x1a7c303808586ea 0x1b8c41c85eb012e 0x180206fc4a10bd2)) (q (w 0x181c3f980ed010a 0x21625086e30bfe 0x89c42184550eb1 0x96c1b580b70c8e) (w 0x87c16886f9005a 0x128437187f3010a 0x17f407685f901be 0x18141358009001a))) (q (q (w 0xa60e78028801b 0x2132042c2990565 0xd642ef40df83a6 0x45e24a860681df) (w 0x6362d6868b1199 0x1b0c2268017119d 0x1b741e085bf041e 0x181a00bc375063e)) (q (w 0x1d8a041c02d0106 0x66e1ba818f831a 0x53a0cfc1ed0bf1 0x15e07f80570a72) (w 0x17ea059c0b30865 0x60c03b414f91d2 0x7e203bc07f00fa 0x8c422e84551196)))) (q (q (q (w 0x1fe07885da80fb 0x18ca078c2310d59 0x84c2794183801a 0x84c0be84768343) (w 0x2334346868082fb 0x17ec20185f88387 0x223a0e9c6070582 0x1a8410087c90512)) (q (w 0xd6c1fb806f1082 0xcdc00541d78466 0xc74036805f0bae 0x19841a7828b0572) (w 0x177c07a80b700fa 0x155c2e38523083e 0x75c23286db0b82 0xe941d183a70bf6))) (q (q (w 0xb041fb81d30d76 0x181430385fd06b6 0x21a434c879680fb 0x15dc11883fd075a) (w 0x18fa07ac8cd0b7e 0x24bc03e824d005a 0x1fcc03ec07d092e 0x1f41a9893e83a7)) (q (w 0x75c000863e83af 0x10b400681d30c66 0x43c163400180fa 0x98c21a407d8946) (w 0x1bc10082b705da 0x75e1fb80f483a7 0x17e435083a91045 0xd6c2f7821b0806))))) (q (q (q (q (w 0x11c40fa85fd03ae 0xb220ebc42d0bfa 0xe1406681ab066a 0x75c066c607092e) (w 0x6ae2fe835b0002 0x25e24b88d5012d 0x17e411980f50bdd 0x25c30383f70806)) (q (w 0x75e2fe83f70356 0xff4475828b03a5 0x8cc301841f076e 0xd6c1fb84030bf2) (w 0x25c0eb86070bfa 0x25e2fe83f70356 0x17f40d5c2c10bf5 0x166c3024097812e))) (q (q (w 0x7ba04bc0970bbe 0x69c04b41d3813e 0x17f40d580530c0e 0x2252029c5ff0072) (w 0x93c0d3c5b90ef6 0xe0c1be82c9060a 0x404b85fb0bf2 0x6ae02985fd0582)) (q (w 0x1dc0a381cd02cd 0x74c1548171030e 0x1bdc005834303da 0xb041fb81ab0b42) (w 0xa64182847106b6 0xdf416482eb0bfa 0x1aea03bc0530706 0x17f41ad80770752)))) (q (q (q (w 0x83c0d3872e80ef 0x246425c41478bf6 0x18ec13b8638834f 0x17e437a8207034e) (w 0x17c19e800b028e 0xacc0ed831d00da 0x1dc1b583f70572 0xe0c1be82c9060a)) (q (w 0x14c04b835b0582 0x246439540778bfa 0xd042fd8089041e 0x17c00583370bf2) (w 0xeea033c06700da 0x180a0a3c27b008a 0x17ec1fb860501ea 0xfdc1ad8067028e))) (q (q (w 0x14c04b80770582 0x127c35d40678bfa 0x3342fe835b00ce 0x17f41ad800100a6) (w 0xc7c063842e8003 0xaea029c46506ea 0x16fc176857705ea 0xff423288cd10be)) (q (w 0x1de162856480cf 0x7aa04bc75d1199 0x17e2063c12b043a 0xe0403b40cd850a) (w 0x3d610784b080ef 0x17e2091c1230bf1 0x85c2fc412b83de 0x69e10e85f8828f)))))) (q (q (q (q (q (w 0x17e2052c0a50bf1 0x26c2fc41ab83e2 0x27e04f85f88137 0x17e2050c0a10bf1) (w 0x49c2fc40a7814e 0x4a609485f8824f 0x4ca097c1d9025d 0x7a42fc413383b2)) (q (w 0x74e35085f8839b 0x17e20ebc5bd0bf1 0x1eec2fc41db8f72 0x7b62af85f883d3) (w 0x17e20f7c6950bf1 0x1bdc2fc41f19022 0x1e603c85f883f3 0x17e2100c5d90bf1))) (q (q (w 0x225c2fc42039082 0x85e44f85f88427 0x17e2003c0070bf1 0x7640b041eb83d6) (w 0x86e43c85f882c3 0x17e2011c0230bf1 0xfc2fc40d181a2 0x34e06985f8807f)) (q (w 0x17e2083c1070bf1 0x5042fc40a98152 0x87641985f88283 0x17e210fc6f50bf1) (w 0x76400240818102 0x76612585f8800b 0x17e2111c2c30bf1 0x15c2fc422b85a6)))) (q (q (q (w 0x31e06385f880af 0x20208ec2370239 0x87415982bb006a 0x4e402084b2806b) (w 0x20608080d08083 0xffa09cc0bb1175 0x62409742338476 0xf541e883430042)) (q (w 0x4be11882908043 0x6bc22b86650ac5 0x1efc2b1423d8462 0x6ba125c50f035e) (w 0x4aa0d7c13d0462 0xfcc2314025804a 0xfac039424f8942 0xc409581ed003a))) (q (q (w 0x1d1a0f6c46301b6 0x2a2125c13d0496 0xfac15d40a98212 0x9de184880484c7) (w 0xaac172879f0e91 0xbcc1c382d704f6 0x38444e800b00ba 0x174131827b06ae)) (q (w 0x38413d889d0016 0x20f415d426386ae 0x38444e800a850b 0x111c0b0428986ae) (w 0x75c01081250bba 0xec44e80e1050a 0xf9c1ab805d056e 0xee144827b04c6))))) (q (q (q (q (w 0x9ec36584410605 0xc6443f801b00e2 0xec13d82b70566 0x4010401b87ce) (w 0x61f3827b053a 0xe2c20684950891 0xa6c15682e90002 0xf9c13d801b03ce)) (q (w 0x4002887e8003 0x613d833f0076 0x1616483070109 0x9ec000821d0015) (w 0x1418783bc8037 0x4069827b0036 0x202c1d0400587ce 0x9843c7401b8c0e))) (q (q (w 0x177c300801b01da 0x7341fd84450882 0xef4176873907a2 0x2c43f833f06d6) (w 0x34c00280450542 0xec13d8001043a 0x2dc171400187ce 0x209c1088846800b)) (q (w 0x6e345866b016e 0xf0a000c3550001 0x16413b4021844e 0x1a2c20f86d6808b) (w 0x19ac36b40598cd6 0x16426540718d16 0xbec07d40858192 0x5e00b818a8193)))) (q (q (q (w 0x67a069c16d04b5 0x10427a40fb82d6 0x49614783e28083 0x181a0b0c7a10fa9) (w 0x50c03d416d8f52 0xc7c10786710e5e 0x1ee0468095039e 0x119403d85bf0db5)) (q (w 0x5fc072407b851a 0x16344778333106a 0x12b4385851b0b72 0xde428286ff0982) (w 0x3d4436809906e2 0x83c232828d00f6 0x1bc4246407b863e 0x2660b485f6811b))) (q (q (w 0x1fa072c1290bed 0x304058407f8f2a 0x3d609e81fe8163 0x80c00541298c2a) (w 0x1d62058c0b106c2 0x1da20a1c46502da 0x1ab433b88ad1262 0x128c0f6416d86ea)) (q (w 0xd743d680db00d6 0xc7c09f406b821e 0x192c07a8610827f 0x76c1f28227027e) (w 0x7b400e813100f2 0x33406d80ab0256 0xd7c44185fd0946 0x5ac30381a7111a))))))) (q (q (q (q (q (q (w 0x17dc035810f033e 0xd7c0af812a803b 0x7600e810f111a 0x332035c0370c01) (w 0x4fe2ff80f5800e 0x11e20afc01d0c01 0xdd4232817f831a 0x181c103813f02be)) (q (w 0x4fe0cf801d02d6 0x17fa0afc3750d1d 0x8bc3028069019a 0x42c09f819f02a2) (w 0x57c0dc861280d3 0x18140e5825f044e 0x67c0b58607040e 0x1a4085813f003a))) (q (q (w 0x20c328406980f2 0x26004823f0446 0x8fc12f81bb0c09 0x67c0d3810102a2) (w 0x16ac0a14079827e 0x1ac07a860102da 0x181c121806900f2 0x1a600e819f02d6)) (q (w 0xd02035c1990be9 0x1e61b587a906b2 0xc406d83cf00e5 0x95c1ac808100ae) (w 0xc6034806b033e 0x1ce03f83990bfd 0x15c06a80bf0162 0x1f5c473863e80af)))) (q (q (q (w 0x2040bf80088103 0x69c103805706c2 0x1a4250846504ae 0xc40b5860700f2) (w 0x260cf801d00d6 0x95c43e81d91095 0x1ac0c9819f00d2 0x2c09381688063)) (q (w 0x1ca02bc0bf019e 0xc42308057110e 0x2400381930f5e 0x181c10384650942) (w 0x95c12a801d02d6 0x1804035819f00d2 0x5bc2fa4007803a 0xd2c3244009863e))) (q (q (w 0x89c2fb80090c22 0x2a4111824f0646 0xd7c006828f0c0a 0x260878007014a) (w 0x3ac07481470a25 0xbc063823f00c6 0x16c17380d907f2 0x2c216810f0182)) (q (w 0x1c050809b0012 0x761af84a3111a 0xbe2fe837b0011 0x1f2c2fb86b50d45) (w 0xbb4017892f021a 0x128c03e801d032a 0x10b420f803f0c0e 0x1c052810f0012))))) (q (q (q (q (w 0x7608082e68013 0x1802017c6e5000d 0x1c044818b085e 0x12ea018c02f0012) (w 0x224300818b0f52 0x240178007014a 0x1e018826b051e 0x260e783210bed)) (q (w 0xa52017c2c70c05 0x1b0c338852d04ea 0xa5c2df82f7115e 0xdec3a087bd012e) (w 0x2542328375063e 0x9aa018c007085e 0x1812018c0310106 0x128c0188259005e))) (q (q (w 0x180444683ed0b36 0xc4300403f8062 0x19bc08a81e280af 0x55427484e70dfe) (w 0x220c06c8089007a 0x4f400480ab0172 0x73c18f805506be 0x1a2202dc5f7000e)) (q (w 0x89c20282bd1212 0x68c441825f0112 0xa3c02d80ab0756 0xc412c813d0012) (w 0x17dc0f080570946 0x1c18f803f039e 0x128c3e5802e8013 0x15c01882590bfa)))) (q (q (q (w 0x260c5800904d6 0x14bc01e807f054d 0x1f7c3e6869b00c2 0x1944190813d0156) (w 0x73c1ac826b0fb2 0x236406c402f800e 0x7ec080811d0156 0x55c307822d0a52)) (q (w 0x73c0ba837b09ce 0x107c125823b027a 0xf940178359000e 0x12641a385f7008e) (w 0x1212017c3690c0e 0x7c14340318b4a 0x105c0de80d2803f 0x4cc373403d8906))) (q (q (w 0x121c11082190fd6 0xd0c051872d007a 0xb840188389003e 0xd6400382df0242) (w 0x7e01786070932 0xdc17683cb0739 0x7414c8045056a 0x38404e800b00ba)) (q (w 0x201c164829d04d6 0xec018836b00ee 0x17dc09e83590626 0x181c24c801f0606) (w 0x2ac0ab81fa803b 0x7419e82af01ae 0xc414e826b068e 0x73c1ac83130076)))))) (q (q (q (q (q (w 0xc0c2fb813d000e 0x18043038499003e 0x7600485ff06d2 0x102004c0090bfd) (w 0x82c2778137036a 0x162c05c8049009e 0xca426b8241065a 0x46409e81cf051e)) (q (w 0x7200fc087080e 0x1bc1fb835900ce 0x2401d86030012 0xc61bd85fc805f) (w 0xa3c3e7402f805e 0x2401d8602806f 0x17dc1bd814b0bfa 0x180a017c01d005e))) (q (q (w 0xd1c2fb83e5003e 0x1c12184a1049e 0x9ac0048359003a 0x260178605005e) (w 0x180200ec1650bed 0xfd42fb401f85b2 0xf6193818a805f 0x62a01fc00103e9)) (q (w 0x10a408f40418336 0x37423981dc808b 0x17dc01c83b71226 0x15643df85351156) (w 0x15542bb891f04ce 0x9a40c5831f0986 0x11e1f985f68073 0x17da02bc1bf0bed)))) (q (q (q (w 0x6dc2fb405b8246 0x1860e285f680bb 0x17da031c1c70bed 0xfdc2fb406787da) (w 0x1ce1f485f680d3 0x17da03bc3ef0bed 0x5742fb40798392 0x1b603685f680fb)) (q (w 0x17da037c06f0bed 0x49c2fb405f80be 0x2060a285f680ff 0x17da04ac1630bed) (w 0x524098409782ce 0x18cc01d86348137 0x1c4c461409d8c72 0x24f2050c3b70a4a))) (q (q (w 0x252051c04706be 0x4d4225841b0312 0x440f140a9883a 0xae2008c08f0196) (w 0xd2058c06f005e 0xd613d83eb062a 0x96052802508c5 0x125405fc04708c5)) (q (w 0x31e07282168183 0x62a02bc0570131 0x26203dc23100f6 0x204019817300b6) (w 0x4942f44081812a 0x33600983908197 0x145202bc05b00ad 0x1bc096405b8416))))) (q (q (q (q (w 0x3cc2fd40cf805e 0x18dc1ba863c81a7 0x36e25080be81ab 0x23206ac0d50c69) (w 0x1c342f5408d883e 0x386034846281bb 0x682074c0090bf5 0x30c0ce40eb8416)) (q (w 0xa8c04c40c38ba6 0x342fd40f5812a 0x180a085c42d0203 0x83410487bf0322) (w 0x4f43a386e10a1e 0x18da086c1cf0462 0xa4c0b0410f8fe6 0x37c056411588ca))) (q (q (w 0xafc0be801107b2 0x19c423281cf03f6 0x1d7c05a40118d9e 0x13d405684b30a22) (w 0x6c2d684fd02fa 0x11940e7808f0116 0x6e1e182370472 0x8a2045c0af0315)) (q (w 0x1faa047c1cf027a 0x2b612e825f00ba 0x13c14788fd10c9 0x14340ef404f85f6) (w 0x20ac18d40af8302 0x23d413240b58322 0xc7c15e8065065e 0xc43024065851e)))) (q (q (q (w 0x2b407381c081bf 0x36649280d8815b 0x39e2f980090c79 0x4762f780090c71) (w 0x47e2f580090c69 0x129c090c36101c1 0x181c00d80848247 0xd5413880e10932)) (q (w 0x17ec04580b70bfe 0x36200dc60500a2 0x107c0e882cf0156 0x17ec1b0806f046a) (w 0x17ec0f285df0012 0x6c042c5df0012 0x233200dc60501be 0x4d430381fb0a1a))) (q (q (w 0xd5423180970932 0x17fc034806d00c2 0x73c04580b704e2 0x3dc2e580090bbe) (w 0x212030c0090bbe 0x181400d80610f1e 0x17c200dc60101be 0x382030c63b0012)) (q (w 0xb1a042c35b0946 0x19c17e8603122a 0x2142fe8463051e 0x25e1a984a3072a) (w 0x11ec2fe803f0c05 0x242ef809705ba 0x214018403f8c0e 0x38c01f85ff029a)))))))) (q (q (q (q (q (q (q (w 0x181a018c0090bbe 0x25e00d803f81c6 0x25c2fd84030c09 0x6e302801b0062) (w 0xc60c582dd0c7d 0x25e2f480090c65 0x2ae30680090bc1 0x199a056c1050159)) (q (w 0x172c300804d01ee 0x181a06cc28f016e 0x3642fa85fb015a 0x18f2056c28f05fa) (w 0x2b406cc4950942 0xb341b240ad8036 0x402038c66b00e2 0xfc00d842d015a))) (q (q (w 0x141138396815b 0x8412d4005840a 0x17140084021840e 0x1d7c26584fd0ef6) (w 0x211c038855d0aaa 0x1194147867f016e 0x18cc37186348023 0x6c2168011001a)) (q (w 0x1e0c00d4011815a 0x6c3c18010815b 0x62c01080048023 0x1600d80630126) (w 0xedc134804d0da1 0x8630185cb051e 0x1600880050bf5 0x127c250808b0c6d)))) (q (q (q (w 0x24400d8011000a 0x18e2008c2dd000b 0x22c01486350002 0x440068633016e) (w 0x16002801b085a 0x4c066830b0591 0x18ca009c3530622 0x14008800d021e)) (q (w 0x16028801b085a 0x118a008c26f08c5 0x47c056802981de 0x136002801b008e) (w 0xa200ac1cf0029 0xa6002801b008e 0x52045c1170035 0x229c05c80bd09fa))) (q (q (w 0x14107823103a2 0x17fc02680290116 0x13600285de8053 0x694014408b81d2) (w 0x42c00d40298116 0x181c060801a8123 0x171c26080148127 0x74436e80b9017a)) (q (w 0x24c048820f000a 0x24601480050d3a 0x17a42f983f10a6d 0x3a049c01b000a) (w 0x39c04e80870e0a 0x6c216800d01b2 0x1f4430140ad800a 0x142c37f8015040e))))) (q (q (q (q (w 0x74439982970172 0x4f400281cf0df6 0x5600d84950122 0x205c00782490219) (w 0x24c05680150772 0xa404880050d3a 0x23842f340158c0e 0x10c1d54093800a)) (q (w 0x82c07581b5016a 0x464043817902a6 0x205c40780af001e 0x34049809d027a) (w 0x54470801b085a 0x177a007c0910052 0x60441b40158146 0x171402d88b508ea))) (q (q (w 0x15543af86710a56 0x6c216876708ca 0x3c0c58375063e 0x62c1ba828f081e) (w 0x543004029801e 0xa6002801b0052 0x109c32c86b70195 0x40c27a4043853a)) (q (w 0x242403282370472 0x4f40c584650086 0x23c05c84b30756 0x73c02a81e1051e) (w 0xa4002800f063e 0x1403d402981d2 0x3a002c00f0052 0x3e300808b002e)))) (q (q (q (w 0x127c0fb80050bf9 0x16026801b001e 0x128405584f90025 0x4e071864c801f) (w 0x65a00dc18b0c7d 0x14063402986ee 0x12541ac80248087 0x15601d804d800a)) (q (w 0xec02a81a504fd 0x1c30385fb0086 0x7e4095403b800a 0x18c04a80990066) (w 0x177a019c0e500e6 0x1254008403b8076 0x39439c405580ce 0x16e06f800500ce))) (q (q (w 0x4202ac60700aa 0x1812008c49507ca 0x154008806584e2 0x177a008c6070076) (w 0x107c0d74007800e 0x1e00280068077 0x156002809f0255 0x3d2019c0050065)) (q (w 0xa040b884190886 0x7ac23183d507a6 0x4423880e500ce 0x51c040407b800a) (w 0x1423181eb04aa 0x54402e8080810f 0x10c2ef405d828e 0xb742fe408180a2)))))) (q (q (q (q (q (w 0x40d680808117 0x20401d8604811f 0x206047801108ca 0x179a047c66f05dd) (w 0xa92021c0430066 0x139c02481530032 0x3f41cd40498a5e 0xeac25a84df0052)) (q (w 0x23f421385670092 0x4f414788e7009e 0x12f405d80b9017a 0x4400080970086) (w 0xd404b40298102 0x44238832b0d3a 0x1841bd8043800a 0x17ea014c0810052))) (q (q (w 0x60a019c0810066 0x10b4000803305ba 0x1ea000c0290102 0x39402a800b010e) (w 0xce0028067020e 0xa2024c00100b5 0x6024800100ca 0x4423883550069)) (q (w 0xd4c1914029800a 0x1f3c00840358c02 0xcc021828f00c2 0x4601a860106a6) (w 0xd4c005805d0c6d 0xcc02a822b020e 0xce00280e500ce 0xd416e80290bf9)))) (q (q (q (w 0x20400080330022 0x3c2008c5ff0003 0x94c139402981f2 0x41f5818b0bd6) (w 0x4123864a8067 0xce0c580330c0e 0x1da40448207033d 0x2ac06880ed007a)) (q (w 0xd841ba8199002e 0xcc0088035800a 0x5c04b40338bbe 0xcc008803d8106) (w 0x402886348067 0xcc0c5829d001a 0x412386068087 0xdd401440438086))) (q (q (w 0x1262fd80110053 0x242a027c29d001a 0x1db411c85ad02b2 0x2dc23283c300e2) (w 0x13c0214055800a 0x12842a5404f8066 0x16c024804280b7 0xcc06283e5009e)) (q (w 0xce3028001072a 0x42021c18b0021 0x1262ef80e9002e 0xcc00880530315) (w 0xd7c19140118092 0x126002812a8067 0x29a027c0050355 0x140e6405b800a))))) (q (q (q (q (w 0x186002816a80bb 0x7a2032c00503a5 0x140f74071800a 0x20600281f080f7) (w 0x84a043c0050401 0x1410b4089800a 0x24e002815a8123 0x67a04bc00503d5)) (q (w 0x1410a4099800a 0x27e002821a813b 0x342011c0050045 0x140a040a3800a) (w 0x2b6002837e814f 0x292057c005043d 0x1407240a5800a 0x2e600280fa816b))) (q (q (w 0x9203fc00500fd 0x1402b4025800a 0x15e02f82b8800b 0x25a008c0110c01) (w 0xcc008405f8afa 0x8a019c6050bbe 0x1fcc03980b50002 0x7f205dc01100e7)) (q (w 0x10c118813d016e 0x3205dc0bb0066 0x2ec2fd807305ba 0xce30280330022) (w 0xf5404b849704f1 0x18fc03b835b08c6 0x17a039c0b50002 0x17f40168077016a)))) (q (q (q (w 0xcc216801100e6 0xec4458634805b 0xd6c1f5801308ca 0xea009c0010c7e) (w 0xb4009818b08ca 0x17ea009c0330022 0x441ad83eb1116 0x139c02540118026)) (q (w 0x442fe4013811e 0x2d403380228023 0x6008829d0002 0x2011c03b023d) (w 0xcc0218011006e 0x1fc13e80268003 0x1407f869100ea 0xbc06780a301ae))) (q (q (w 0x16052835700de 0x4602d807f0091 0x34a013c0010c05 0x13a016c0ed0146) (w 0x2bc005805b00fe 0x192401486568017 0x17ba014c0010c72 0xbe00085e7025e)) (q (w 0x30a019c13d0479 0x1c44306859101fe 0xcc31c85b10466 0x4216841f027a) (w 0x26424080648067 0x25201bc06904e6 0x1e9c16d808100ba 0x17242448079030a))))))) (q (q (q (q (q (q (w 0xe7c064836b05da 0x7c45385670736 0xd1c118869d0022 0x11c24a85fb0182) (w 0x62c30386050002 0x10e02885fa8077 0x177a01dc2b10076 0xe2c447404b815a)) (q (w 0x29403280890162 0x3cc3b9404f8002 0x177c0538005009e 0x4436e85c50ade) (w 0x1600084710096 0x141ac802b0bdd 0x1da2002c0010dba 0x81c41480ad005a))) (q (q (w 0x294048809900fe 0x400285e706b2 0x48c2538024800b 0x11c400285f105aa) (w 0xec0a7832b0076 0x4600b85ea800b 0xf200bc0170bfd 0x5c2f38635006a)) (q (w 0xa7c0f980548057 0xc7c33085550a7a 0xa431a80d5076e 0x119423880b711d2) (w 0xec002802b0053 0xae1d98604800b 0x694322804d0bd1 0x14400286070056)))) (q (q (q (w 0x1ec04d402b8bf6 0x244016c099030e 0xd600080a506aa 0x140d680050bbe) (w 0x5c2fd802b11d2 0xce405c40058bf6 0x37c06d8607013e 0x3416e800d053a)) (q (w 0x2a442c402b800e 0x192c06086068077 0x2401583630062 0x340418007053a) (w 0xec45d402b800a 0xc6000828f076e 0x12840318047004e 0x3430282dd08e2))) (q (q (w 0x140158007016e 0x146405988d6800b 0x8c400280f9016e 0x2941288036800f) (w 0x431c85ef0c86 0xde05280368057 0xcc11980a30155 0xce09783bf027a)) (q (w 0x17bc1ac837b0055 0xdc2fe402b8002 0x1abc03688248077 0x17a400f85c900d2) (w 0x16143ea828b0076 0x1bf434e82cf0b82 0x14195837b083e 0xd6401b401f8462))))) (q (q (q (q (w 0xac00f85e7077e 0x10c002842d0c0e 0xac1ac8032803f 0x142168607005e) (w 0x1400f8271003e 0x1a401285e8803f 0xae195869d08c6 0x294012802d0091)) (q (w 0xdec34e802b005e 0x382015c0010656 0x23a41df827106aa 0x7c23884a70056) (w 0x1f5200fc005085a 0x742c2807f0276 0x1a7403781350b82 0x1c00883ad0dfa))) (q (q (w 0x1a432486350462 0x140c5837b0036 0x18d41288001003e 0x1e00f80050316) (w 0x179a00dc03d0c7d 0xdec00d40118022 0x7c01480110242 0x10b40038471094e)) (q (w 0x5c31c4011800a 0x1401480230082 0x440038465003e 0x126403840078002) (w 0x4216860700c2 0x2a008c007000a 0xa2c176806900ae 0x217c34e85e9040e)))) (q (q (q (w 0xdec0a581c302c2 0x1194195811d07fa 0x5dc0d9400b8002 0x8942d682ff0506) (w 0x70c022805910be 0x9c1fe8465002f 0x90c004800b016e 0x90c004800b04e2)) (q (w 0x2e00380050022 0x90c08e80dd031d 0x2600084710012 0x6e00080530c91) (w 0x119405b814b002d 0x44004801b07fa 0x1400382430016 0x3a42ef40058c02))) (q (q (w 0x2600a8004800f 0xe431a80630061 0x9c05b88e90306 0x11c05f83530fe6) (w 0xfc2388009093e 0x1fcc0024009800a 0x181c2e186dc8017 0x17f419480e30f7e)) (q (w 0x2400280270016 0xd400685e68023 0x3c2f3400d853a 0x342fe80250272) (w 0x127c013839506a6 0x36004813d000a 0x46c361809304d9 0xca401c80a10b06)))))) (q (q (q (q (w 0x3408f87f30bfa 0x9c0028011027a 0x2c045400d8012 0x26302800d0012) (w 0xa005c24d0009 0x15cc1e285430032 0x1dec2bb83010ffe 0x171c2df81b10596)) (q (w 0x8c44818797011a 0xff42328005072a 0x23941db841f022a 0x244758297048a) (w 0x2c30380270007 0x9c00182b08017 0xfc00240038016 0x360e180088017))) (q (q (w 0x96a007c0030bf5 0x44c03e88690f12 0xff40068207012e 0x3c251888b004e) (w 0x141a9800b0012 0x5dc0bd81a88023 0x107c02281d5013a 0xff41db800d063e)) (q (w 0x2423286390c6a 0x842fe400d8002 0xb1c08880010bfe 0x24002802707fa) (w 0x1c00680850946 0xc008800b000a 0xc0a5811c800f 0x4004800b000e)))) (q (w 0x409480088007 0x4f40098086801b 0x2dc004800d083e 0x42416340018002) (w 0x2c003800100d6 0x3c25180030012 0xa 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  intro h14 h28 h44 h47 h52 h58 h59 h63 h64 h78 h92 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u124 := (R (R (R Z3958 u14 14) u60 60) u78 78)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z3945 u14 14) u78 78) u91 91)
  have u43 := (R (R (R Z3951 u14 14) u78 78) u107 107)
  have u51 := (R (R (R Z3954 u14 14) u78 78) u115 115)
  have good : Claims4 f s2693847 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1449 21),Z2767,(R (R Z3952 u14 14) u78 78)⟩,⟨(R u1 Z408 1),Z1755,Z3200,(R u1 Z408 1)⟩,⟨Z809,Z2033,Z3566,Z809⟩,⟨(R u85 Z1104 85),Z2361,Z3784,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1541,(R u51 Z2813 51),Z4025⟩,⟨Z499,Z1831,(R u124 Z3308 124),Z499⟩,⟨(R Z906 u17 17),(R u57 Z2070 57),Z3618,(R Z906 u17 17)⟩,⟨Z1180,(R (R Z2461 u44 44) u64 64),Z3837,Z1180⟩⟩,⟨⟨Z151,(R (R Z1605 u91 91) u127 127),Z2899,Z4105⟩,⟨Z543,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3339,Z543⟩,⟨(R u51 (R u27 Z954 27) 51),(R (R Z2166 u105 105) u122 122),Z3670,(R u51 (R u27 Z954 27) 51)⟩,⟨Z1222,Z2560,Z3883,Z1222⟩⟩,⟨⟨Z178,(R Z1658 u92 92),(R u124 Z3095 124),Z178⟩,⟨(R (R Z642 u5 5) u14 14),(R u37 Z1959 37),Z3473,(R (R Z642 u5 5) u14 14)⟩,⟨(R Z1036 u92 92),(R u124 Z2269 124),Z3737,(R Z1036 u92 92)⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3919,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1501,(R Z2776 u53 53),Z3963⟩,⟨Z459,(R Z1763 u97 97),(R (R Z3207 u122 122) u125 125),Z459⟩,⟨Z813,Z2044,Z3572,Z813⟩,⟨(R u85 Z1109 85),Z2372,Z3791,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u27 Z1554 27),(R u63 (R u51 Z2824 51) 63),Z4038⟩,⟨(R Z506 u78 78),Z1848,Z3317,(R Z506 u78 78)⟩,⟨Z924,(R u57 Z2083 57),Z3635,Z924⟩,⟨Z1194,Z2477,Z3866,Z1194⟩⟩,⟨⟨Z157,Z1620,Z2906,Z4116⟩,⟨(R (R Z588 u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3412,(R (R Z588 u28 28) u44 44)⟩,⟨Z989,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3708,Z989⟩,⟨Z1227,(R (R Z2567 u52 52) u58 58),Z3895,Z1227⟩⟩,⟨⟨Z184,Z1726,(R u57 Z3112 57),Z184⟩,⟨Z771,(R u101 Z1996 101),Z3509,Z771⟩,⟨(R Z1041 u92 92),(R (R Z2325 u105 105) u125 125),Z3759,(R Z1041 u92 92)⟩,⟨Z1331,Z2686,Z3928,Z1331⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1515,Z2793,Z3970⟩,⟨Z474,(R u43 Z1774 43),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z474⟩,⟨Z823,Z2051,Z3578,Z823⟩,⟨(R u21 Z1133 21),Z2417,Z3826,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u63 (R u27 Z1560 27) 63),Z2863,Z4048⟩,⟨(R u43 Z519 43),Z1862,Z3322,(R u43 Z519 43)⟩,⟨(R Z932 u81 81),(R (R Z2140 u44 44) u58 58),Z3653,(R Z932 u81 81)⟩,⟨Z1202,Z2484,Z3875,Z1202⟩⟩,⟨⟨Z161,(R (R Z1631 u28 28) u64 64),Z2911,Z4137⟩,⟨Z604,(R u37 Z1911 37),Z3437,Z604⟩,⟨(R (R Z1011 u28 28) u52 52),Z2260,Z3715,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u57 Z1242 57),(R (R Z2588 u113 113) u122 122),Z3901,(R u57 Z1242 57)⟩⟩,⟨⟨Z188,Z1732,Z3158,Z188⟩,⟨Z786,Z2019,Z3517,Z786⟩,⟨(R u85 Z1066 85),Z2335,Z3763,(R u85 Z1066 85)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u124 Z2690 124),Z3936,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1530,(R Z2803 u117 117),Z4017⟩,⟨(R Z481 u14 14),Z1798,(R u124 Z3303 124),(R Z481 u14 14)⟩,⟨Z898,Z2056,Z3614,Z898⟩,⟨(R u85 Z1158 85),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3830,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u63 (R u27 Z1571 27) 63),(R Z2883 u64 64),Z4071⟩,⟨(R u43 (R u27 Z528 27) 43),Z1869,Z3331,(R u43 (R u27 Z528 27) 43)⟩,⟨(R u51 Z943 51),Z2156,Z3661,(R u51 Z943 51)⟩,⟨Z1216,Z2541,Z3879,Z1216⟩⟩,⟨⟨Z174,Z1652,(R u57 Z2926 57),Z174⟩,⟨(R Z616 u92 92),(R u101 Z1934 101),Z3463,(R Z616 u92 92)⟩,⟨Z1019,(R u124 Z2265 124),Z3721,Z1019⟩,⟨Z1288,(R u51 Z2607 51),Z3910,Z1288⟩⟩,⟨⟨Z334,Z1750,(R (R Z3181 u58 58) u64 64),Z334⟩,⟨Z796,Z2028,Z3545,Z796⟩,⟨(R u21 Z1080 21),Z2346,Z3778,(R u21 Z1080 21)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2696 u115 115),(R (R Z3944 u14 14) u78 78),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1475 85),Z2768,(R (R Z3953 u14 14) u78 78)⟩,⟨(R u1 Z411 1),Z1758,Z3204,(R u1 Z411 1)⟩,⟨Z810,Z2034,Z3568,Z810⟩,⟨(R u85 Z1105 85),Z2366,Z3786,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1544,(R u63 Z2814 63),Z4026⟩,⟨Z500,(R (R Z1839 u44 44) u52 52),(R u124 Z3309 124),Z500⟩,⟨Z920,(R u57 Z2074 57),Z3619,Z920⟩,⟨Z1182,Z2464,Z3841,Z1182⟩⟩,⟨⟨Z153,Z1606,Z2900,Z4106⟩,⟨(R (R Z564 u91 91) u107 107),(R u101 Z1889 101),Z3341,(R (R Z564 u91 91) u107 107)⟩,⟨(R u51 (R u27 Z956 27) 51),(R (R Z2167 u105 105) u122 122),Z3690,(R u51 (R u27 Z956 27) 51)⟩,⟨Z1223,(R (R Z2562 u52 52) u58 58),Z3884,Z1223⟩⟩,⟨⟨Z181,Z1712,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z181⟩,⟨(R (R Z665 u69 69) u78 78),(R u37 Z1970 37),Z3488,(R (R Z665 u69 69) u78 78)⟩,⟨(R Z1037 u92 92),(R Z2271 u107 107),Z3746,(R Z1037 u92 92)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3922,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1507,(R Z2777 u53 53),Z3964⟩,⟨Z462,Z1765,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z462⟩,⟨Z820,Z2045,Z3574,Z820⟩,⟨(R u85 Z1111 85),(R Z2379 u78 78),Z3792,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u63 Z1557 63),Z2842,Z4041⟩,⟨Z512,Z1850,Z3318,Z512⟩,⟨Z927,Z2117,Z3639,Z927⟩,⟨Z1199,Z2481,Z3868,Z1199⟩⟩,⟨⟨Z158,(R (R Z1628 u28 28) u64 64),Z2907,Z4120⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1906 37),Z3432,(R (R Z589 u28 28) u44 44)⟩,⟨Z990,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3710,Z990⟩,⟨Z1228,Z2579,(R (R Z3896 u14 14) u78 78),Z1228⟩⟩,⟨⟨Z185,Z1727,(R u63 (R u57 Z3117 57) 63),Z185⟩,⟨Z775,(R u101 Z1997 101),Z3510,Z775⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2329,Z3760,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R u124 Z2687 124),Z3929,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1518,Z2794,Z3972⟩,⟨Z475,(R u51 (R u43 Z1782 43) 51),(R u63 (R (R Z3237 u47 47) u59 59) 63),Z475⟩,⟨Z883,Z2053,Z3579,Z883⟩,⟨(R u21 Z1144 21),(R (R Z2434 u107 107) u127 127),Z3827,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u63 Z1562 63),Z2869,Z4067⟩,⟨(R u27 Z520 27),Z1865,Z3325,(R u27 Z520 27)⟩,⟨(R Z934 u81 81),(R (R Z2141 u44 44) u58 58),Z3654,(R Z934 u81 81)⟩,⟨Z1203,Z2486,Z3876,Z1203⟩⟩,⟨⟨Z162,Z1646,(R u57 Z2923 57),Z4139⟩,⟨(R Z612 u92 92),(R u37 Z1913 37),Z3439,(R Z612 u92 92)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u124 Z2261 124),Z3716,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u57 Z1245 57),(R (R Z2589 u113 113) u122 122),Z3903,(R u57 Z1245 57)⟩⟩,⟨⟨Z190,(R Z1734 u33 33),Z3166,Z190⟩,⟨Z787,Z2022,Z3521,Z787⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2340,Z3764,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u27 Z1352 27),(R u124 Z2691 124),Z3938,(R u27 Z1352 27)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1533,(R Z2804 u117 117),Z4019⟩,⟨Z488,(R (R (R Z1817 u97 97) u107 107) u115 115),Z3305,Z488⟩,⟨Z899,Z2060,Z3615,Z899⟩,⟨(R u85 Z1166 85),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3832,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u63 (R u27 Z1572 27) 63),(R (R Z2884 u52 52) u64 64),Z4075⟩,⟨(R u43 (R u27 Z531 27) 43),Z1870,Z3333,(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z944 27),Z2158,Z3665,(R u27 Z944 27)⟩,⟨Z1217,Z2547,Z3880,Z1217⟩⟩,⟨⟨Z175,(R Z1654 u92 92),(R u57 Z2927 57),Z175⟩,⟨(R Z617 u92 92),(R u101 Z1936 101),Z3465,(R Z617 u92 92)⟩,⟨Z1027,(R u124 Z2266 124),Z3722,Z1027⟩,⟨Z1294,(R u51 Z2613 51),Z3914,Z1294⟩⟩,⟨⟨Z343,Z1752,(R Z3183 u58 58),Z343⟩,⟨Z797,Z2029,Z3551,Z797⟩,⟨(R u21 Z1081 21),(R Z2353 u14 14),Z3780,(R u21 Z1081 21)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2753,(R (R Z3946 u14 14) u78 78),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1481 85),Z2770,(R (R Z3957 u14 14) u78 78)⟩,⟨Z429,(R Z1760 u97 97),(R (R Z3205 u122 122) u125 125),Z429⟩,⟨Z811,Z2042,Z3569,Z811⟩,⟨(R u85 Z1106 85),Z2367,Z3787,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1550 u78 78),(R u63 Z2815 63),Z4030⟩,⟨Z501,(R (R Z1842 u44 44) u52 52),Z3310,Z501⟩,⟨Z922,(R u57 (R u43 Z2076 43) 57),Z3620,Z922⟩,⟨Z1188,Z2469,Z3854,Z1188⟩⟩,⟨⟨Z155,Z1608,Z2901,Z4110⟩,⟨Z565,(R u101 Z1891 101),Z3351,Z565⟩,⟨Z968,(R (R Z2168 u105 105) u122 122),Z3696,Z968⟩,⟨Z1225,(R (R Z2563 u52 52) u58 58),Z3885,Z1225⟩⟩,⟨⟨Z182,Z1723,(R u63 (R u57 Z3106 57) 63),Z182⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1985 101),Z3495,(R (R Z669 u69 69) u78 78)⟩,⟨(R Z1039 u92 92),(R Z2299 u47 47),Z3756,(R Z1039 u92 92)⟩,⟨(R Z1313 u58 58),(R u124 Z2684 124),Z3923,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨Z35,Z1511,Z2790,Z3966⟩,⟨Z469,(R u43 Z1770 43),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z469⟩,⟨Z821,Z2048,Z3575,Z821⟩,⟨(R u21 Z1130 21),(R Z2380 u78 78),Z3810,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u27 Z1558 27),Z2859,Z4042⟩,⟨(R u27 Z515 27),Z1851,Z3319,(R u27 Z515 27)⟩,⟨Z929,Z2135,Z3641,Z929⟩,⟨Z1200,Z2482,Z3873,Z1200⟩⟩,⟨⟨Z159,(R (R Z1629 u28 28) u64 64),Z2909,Z4122⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1907 37),Z3433,(R (R Z590 u28 28) u44 44)⟩,⟨Z992,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3712,Z992⟩,⟨Z1232,Z2580,Z3897,Z1232⟩⟩,⟨⟨Z186,Z1728,(R u63 (R u57 Z3118 57) 63),Z186⟩,⟨Z777,Z2011,Z3512,Z777⟩,⟨(R u85 Z1060 85),Z2330,Z3761,(R u85 Z1060 85)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R u124 Z2688 124),Z3931,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1521 u14 14),Z2797,Z3973⟩,⟨Z479,(R u43 Z1783 43),(R u124 Z3301 124),Z479⟩,⟨Z894,Z2054,Z3598,Z894⟩,⟨(R u85 Z1156 85),Z2435,Z3828,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u63 Z1563 63),(R (R Z2880 u52 52) u64 64),Z4068⟩,⟨(R u43 Z521 43),Z1866,Z3327,(R u43 Z521 43)⟩,⟨Z936,(R Z2142 u58 58),Z3656,Z936⟩,⟨Z1206,Z2487,Z3877,Z1206⟩⟩,⟨⟨Z163,Z1647,(R u57 Z2924 57),Z4144⟩,⟨(R Z614 u92 92),(R u101 Z1932 101),Z3441,(R Z614 u92 92)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u124 Z2263 124),Z3718,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2591 u113 113) u122 122),Z3906,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z1735 u33 33),(R (R Z3179 u58 58) u64 64),(R (R Z297 u69 69) u78 78)⟩,⟨Z794,Z2024,Z3524,Z794⟩,⟨(R u21 Z1077 21),Z2341,Z3775,(R u21 Z1077 21)⟩,⟨(R u27 Z1355 27),Z2692,(R (R Z3940 u14 14) u78 78),(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1537,Z2806,Z4022⟩,⟨Z489,Z1818,Z3306,Z489⟩,⟨Z901,Z2061,Z3616,Z901⟩,⟨(R u85 Z1168 85),(R (R Z2459 u47 47) u64 64),Z3833,(R u85 Z1168 85)⟩⟩,⟨⟨Z141,Z1582,(R (R Z2885 u52 52) u64 64),Z4077⟩,⟨(R u43 (R u27 Z532 27) 43),(R u37 Z1875 37),Z3335,(R u43 (R u27 Z532 27) 43)⟩,⟨(R u51 (R u27 Z945 27) 51),Z2161,Z3666,(R u51 (R u27 Z945 27) 51)⟩,⟨Z1219,Z2548,Z3881,Z1219⟩⟩,⟨⟨Z176,(R Z1655 u92 92),(R u57 Z2928 57),Z176⟩,⟨Z618,(R u101 Z1937 101),Z3470,Z618⟩,⟨Z1028,Z2267,Z3724,Z1028⟩,⟨Z1296,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3916,Z1296⟩⟩,⟨⟨Z401,Z1753,(R (R Z3184 u58 58) u64 64),Z401⟩,⟨(R Z798 u14 14),Z2030,Z3563,(R Z798 u14 14)⟩,⟨(R u21 Z1083 21),Z2356,Z3782,(R u21 Z1083 21)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2764,(R (R Z3949 u14 14) u78 78),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1500,Z2771,(R (R Z3959 u14 14) u78 78)⟩,⟨(R u65 Z437 65),(R Z1761 u97 97),(R (R Z3206 u122 122) u125 125),(R u65 Z437 65)⟩,⟨Z812,Z2043,Z3570,Z812⟩,⟨(R u85 Z1107 85),Z2369,Z3789,(R u85 Z1107 85)⟩⟩,⟨⟨Z87,Z1553,(R u63 (R u51 Z2823 51) 63),Z4035⟩,⟨Z505,(R (R Z1843 u44 44) u52 52),(R Z3314 u127 127),Z505⟩,⟨Z923,(R u57 (R u43 Z2080 43) 57),Z3632,Z923⟩,⟨Z1191,Z2471,Z3861,Z1191⟩⟩,⟨⟨Z156,Z1609,Z2905,Z4115⟩,⟨Z566,(R u101 Z1895 101),Z3403,Z566⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3707,(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨Z1226,(R (R Z2565 u52 52) u58 58),Z3886,Z1226⟩⟩,⟨⟨Z183,Z1724,(R u57 Z3111 57),Z183⟩,⟨(R Z747 u47 47),(R u101 Z1995 101),Z3508,(R Z747 u47 47)⟩,⟨(R Z1040 u92 92),(R u101 Z2304 101),Z3758,(R Z1040 u92 92)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2685,Z3925,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1513,Z2792,Z3969⟩,⟨Z473,(R u51 (R u43 Z1773 43) 51),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z473⟩,⟨Z822,Z2049,Z3577,Z822⟩,⟨(R u21 Z1131 21),Z2412,Z3823,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u27 Z1559 27),Z2862,Z4046⟩,⟨(R u27 Z518 27),Z1860,Z3321,(R u27 Z518 27)⟩,⟨(R Z930 u81 81),(R (R Z2138 u44 44) u58 58),Z3652,(R Z930 u81 81)⟩,⟨Z1201,Z2483,Z3874,Z1201⟩⟩,⟨⟨Z160,(R Z1630 u64 64),Z2910,Z4133⟩,⟨Z600,(R u37 Z1910 37),Z3436,Z600⟩,⟨Z995,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3713,Z995⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2583,Z3900,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z187,Z1729,(R u57 Z3124 57),Z187⟩,⟨Z784,Z2016,Z3515,Z784⟩,⟨(R u85 Z1062 85),Z2332,Z3762,(R u85 Z1062 85)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2689,Z3932,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1527,(R Z2802 u117 117),Z3977⟩,⟨(R Z480 u14 14),(R u51 (R u43 Z1785 43) 51),(R u124 Z3302 124),(R Z480 u14 14)⟩,⟨Z897,Z2055,Z3613,Z897⟩,⟨(R u85 Z1157 85),Z2450,Z3829,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u63 (R u27 Z1566 27) 63),(R (R Z2881 u52 52) u64 64),Z4070⟩,⟨(R u43 (R u27 Z522 27) 43),Z1868,Z3328,(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z941 27),Z2154,Z3658,(R u27 Z941 27)⟩,⟨Z1213,(R u57 (R u51 Z2490 51) 57),Z3878,Z1213⟩⟩,⟨⟨Z172,Z1648,(R u57 Z2925 57),Z4146⟩,⟨(R Z615 u92 92),(R u101 Z1933 101),Z3447,(R Z615 u92 92)⟩,⟨Z1018,Z2264,Z3719,Z1018⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2593 u122 122),Z3907,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1749,(R (R Z3180 u58 58) u64 64),(R (R Z298 u69 69) u78 78)⟩,⟨Z795,Z2025,Z3525,Z795⟩,⟨(R u21 Z1078 21),Z2343,Z3776,(R u21 Z1078 21)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u124 Z2693 124),(R (R Z3943 u14 14) u78 78),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1539,(R u63 (R u51 Z2811 51) 63),Z4023⟩,⟨Z495,Z1822,(R u124 Z3307 124),Z495⟩,⟨Z903,(R u57 (R u43 Z2067 43) 57),Z3617,Z903⟩,⟨(R u85 Z1170 85),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3835,(R u85 Z1170 85)⟩⟩,⟨⟨Z150,Z1587,Z2898,Z4103⟩,⟨Z539,(R u37 Z1879 37),Z3337,Z539⟩,⟨(R u51 Z946 51),(R (R Z2164 u105 105) u122 122),Z3668,(R u51 Z946 51)⟩,⟨Z1221,Z2551,Z3882,Z1221⟩⟩,⟨⟨Z177,(R Z1657 u92 92),(R (R (R u57 Z2929 57) u58 58) u59 59),Z177⟩,⟨(R (R Z639 u5 5) u14 14),(R u101 Z1939 101),Z3471,(R (R Z639 u5 5) u14 14)⟩,⟨Z1031,(R u124 Z2268 124),Z3735,Z1031⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R (R u51 Z2616 51) u52 52) u59 59),(R (R Z3918 u14 14) u78 78),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z404,Z1754,Z3199,Z404⟩,⟨Z808,Z2031,Z3564,Z808⟩,⟨(R u21 Z1085 21),Z2358,Z3783,(R u21 Z1085 21)⟩,⟨(R (R u27 Z1367 27) u59 59),Z2766,(R (R Z3950 u14 14) u78 78),(R (R u27 Z1367 27) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
