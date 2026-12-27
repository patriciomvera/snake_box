import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2543612 : Store4 := (node (node (node (node (node (lf 286725) (lf 12819243183) (lf 53332690001951) (lf 3506559)) (node (lf 112711552868493) (lf 12819341499) (lf 1925347) (lf 123155906297886)) (node (lf 118209782145171) (lf 56630687948871) (lf 17249050813) (lf 123157516910646)) (node (lf 10773096719422698307588) (lf 62128917192721) (lf 3375413) (lf 10773096719422698307588))) (node (node (lf 4630585349) (lf 7583703057) (lf 122610245099679) (lf 131951059927056)) (node (lf 1543675923) (lf 139100906021045) (lf 69826572574799) (lf 13422362659)) (node (lf 101165338640520) (lf 44535120453641) (lf 1153061708313116862) (lf 1925315)) (node (lf 100616656707719) (lf 8855446076609772716176) (lf 3375433) (lf 100616656707719))) (node (node (lf 10134610055) (lf 103916265447589) (lf 129757540286628) (lf 126454038577176)) (node (lf 86321931657349) (lf 69823216672799) (lf 1657386792661942320) (lf 17046683683)) (node (lf 846763051944411276) (lf 1794243) (lf 3162371) (lf 139651399532616)) (node (lf 12416589993) (lf 1540282755446259734) (lf 3318163) (lf 12416589993))) (node (node (lf 110511187370119) (lf 855785096552530070) (lf 16175128745) (lf 123155772080156)) (node (lf 47832447000599) (lf 581699) (lf 17249018041) (lf 12080144436)) (node (lf 237585) (lf 14027448519) (lf 3178773) (lf 131956831289446)) (node (lf 1417261) (lf 1794205) (lf 3539313) (lf 1417261)))) (node (node (node (lf 1106053) (lf 16040452263) (lf 69825364418591) (lf 86871082516496)) (node (lf 113810124972175) (lf 12550824091) (lf 68727060930605) (lf 136350046027806)) (node (lf 118209782145159) (lf 113812943986823) (lf 69826438225983) (lf 136351656640566)) (node (lf 12148088997) (lf 114912858284177) (lf 3424567) (lf 12148088997))) (node (node (lf 11074084997) (lf 132503030800529) (lf 140202699579551) (lf 85772107743256)) (node (lf 12013723795) (lf 851282596235411612) (lf 140203907735783) (lf 15033172003)) (node (lf 120407194837147) (lf 1477224663142154248) (lf 141304359002337) (lf 16644595832)) (node (lf 127005875298439) (lf 14698602707) (lf 3162443) (lf 127005875298439))) (node (node (lf 13355901063) (lf 846777897163571348) (lf 196819494158374) (lf 138548666662936)) (node (lf 10268876933) (lf 105015642808479) (lf 2056419) (lf 11274838056)) (node (lf 999886538786652302) (lf 7315497029) (lf 3252619) (lf 131955757547606)) (node (lf 385059) (lf 122060220711062) (lf 3424615) (lf 385059))) (node (node (lf 92919001325701) (lf 101717107974313) (lf 1974441) (lf 136349911810076)) (node (lf 84023517438318590189256710) (lf 1859779) (lf 16980598971) (lf 123157382692916)) (node (lf 794649) (lf 14966972615) (lf 3178789) (lf 16108052592)) (node (lf 11879686309) (lf 1843357) (lf 3449251) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 8781505959783715618958) (lf 123710025195679) (lf 98965710602256)) (node (lf 927837191354310790) (lf 4094124061) (lf 16980484301) (lf 11275624488)) (node (lf 1677910025) (lf 118211393151111) (lf 1720444884026638398) (lf 13423370312)) (node (lf 12148056197) (lf 123709085556937) (lf 3350935) (lf 12148056197))) (node (node (lf 11074183301) (lf 12282405043) (lf 6510338129) (lf 92369177608216)) (node (lf 29139004497941) (lf 8523341883) (lf 140203773452463) (lf 1925155)) (node (lf 981886983952629915) (lf 12175328519692063703106) (lf 141304224751857) (lf 17047249022)) (node (lf 1384489) (lf 1613973) (lf 3178833) (lf 1384489))) (node (node (lf 40134925950981) (lf 1499191) (lf 15503777959) (lf 10940022812)) (node (lf 12147990677) (lf 860289795624386718) (lf 1859763) (lf 123156577386536)) (node (lf 2080612377) (lf 1941709) (lf 3350935) (lf 126458870415456)) (node (lf 1532077) (lf 1827035) (lf 3309933) (lf 1532077))) (node (node (lf 110512261243017) (lf 136901614297241) (lf 16712081609) (lf 10940039198)) (node (lf 87421443301511) (lf 1646789) (lf 2072701) (lf 131953475846196)) (node (lf 319523) (lf 16040714383) (lf 3408169) (lf 17046683755)) (node (lf 11611185293) (lf 1679517) (lf 3187075) (lf 11611185293)))) (node (node (node (lf 1597587) (lf 3288703017) (lf 140202833862863) (lf 117657408552976)) (node (lf 7674638247921714299016) (lf 8389107765) (lf 1957999) (lf 12215148598)) (node (lf 828746454143238280) (lf 8486430125394151096454) (lf 140204578824415) (lf 15033983072)) (node (lf 56628540153895) (lf 132505178546321) (lf 3522881) (lf 56628540153895))) (node (node (lf 4764917767) (lf 6863008549520194945170) (lf 140752589668560) (lf 13087473688)) (node (lf 99516071190675) (lf 8523341871) (lf 9372026984762365821102) (lf 16643981347)) (node (lf 4093878299) (lf 1925325) (lf 1157564759124410608) (lf 15772221512)) (node (lf 1333091880732508168) (lf 188022797295686) (lf 3490135) (lf 1333091880732508168))) (node (node (lf 79791760533807327459983364) (lf 1396149973036613654) (lf 2040039) (lf 10469531676)) (node (lf 47830433718291) (lf 516145) (lf 991285) (lf 136350717116456)) (node (lf 253969) (lf 6376005711) (lf 3383707) (lf 136354475212896)) (node (lf 1925295) (lf 16846119067) (lf 3408241) (lf 1925295))) (node (node (lf 95117487743109) (lf 136901614182553) (lf 893035) (lf 10603749406)) (node (lf 118207768879239) (lf 1613957) (lf 141304224768189) (lf 12214362166)) (node (lf 1859747) (lf 62127843418185) (lf 3522857) (lf 139654083887216)) (node (lf 15906218125) (lf 1826911) (lf 3359103) (lf 15906218125))))) (node (node (node (node (lf 155655) (lf 16040468655) (lf 69825498701855) (lf 3539327)) (node (lf 918828892453707908) (lf 16845873339) (lf 2056427) (lf 126454441230366)) (node (lf 100615985488007) (lf 56630687883271) (lf 16980484285) (lf 126456051843126)) (node (lf 10773132750418740527108) (lf 101553310987325458780586000) (lf 3391797) (lf 10773132750418740527108))) (node (node (lf 4630814725) (lf 132503030849681) (lf 140202699612319) (lf 136349106503696)) (node (lf 10134659219) (lf 103915996946589) (lf 69826572574767) (lf 13423108168)) (node (lf 101165338624136) (lf 1477224663142154308) (lf 1148555359906676926) (lf 16107044931)) (node (lf 127005875314855) (lf 1761491) (lf 3424585) (lf 127005875314855))) (node (node (lf 11208351879) (lf 103916265447573) (lf 1892455) (lf 15771828248)) (node (lf 99516339658901) (lf 105015911309471) (lf 1657386792527724592) (lf 17046986878)) (node (lf 6375596055) (lf 1053962173398220994) (lf 3187075) (lf 123159664394326)) (node (lf 11879653513) (lf 122060220809414) (lf 3490145) (lf 11879653513))) (node (node (lf 110512261111943) (lf 828762948696850582) (lf 16711999689) (lf 126454307012636)) (node (lf 47832446984211) (lf 1614019) (lf 17181909176) (lf 13087703092)) (node (lf 6509797393) (lf 14966989007) (lf 3326229) (lf 136354877866086)) (node (lf 7315267629) (lf 16980336797) (lf 3252619) (lf 7315267629)))) (node (node (node (lf 1204357) (lf 12819226767) (lf 105784551419033653416149022) (lf 9663963152)) (node (lf 96217938911367) (lf 16845856923) (lf 13429788191944845393964) (lf 138549069316126)) (node (lf 7895918115861830975622) (lf 127008023060679) (lf 210015244632158) (lf 138550679928886)) (node (lf 99517413499013) (lf 132506252353743) (lf 3473719) (lf 99517413499013))) (node (node (lf 13221568645) (lf 797232803100295312) (lf 140202699514015) (lf 86871619387416)) (node (lf 14161240211) (lf 1135011022429847708) (lf 140203907735759) (lf 15033720928)) (node (lf 102815008776339) (lf 1477224663142137864) (lf 141304358969585) (lf 16912449603)) (node (lf 8486322024707362447522) (lf 14430134419) (lf 3195211) (lf 8486322024707362447522))) (node (node (lf 13356032135) (lf 828761849185206420) (lf 1612349146650951718) (lf 139648178307096)) (node (lf 12147957909) (lf 140200551833775) (lf 2056403) (lf 13087604776)) (node (lf 999903581552459926) (lf 1712333) (lf 3293443) (lf 136353804124246)) (node (lf 10994736881380318609442) (lf 999917328870719638) (lf 3457383) (lf 10994736881380318609442))) (node (node (lf 110511187370117) (lf 101717107974297) (lf 2040009) (lf 138548935098396)) (node (lf 87421443301523) (lf 1613893) (lf 17114816731) (lf 126455917625396)) (node (lf 794641) (lf 16040714439) (lf 3227941) (lf 16644923512)) (node (lf 12685025453) (lf 15101173917) (lf 3473785) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 1450033) (lf 123710025162959) (lf 9664225296)) (node (lf 1187857) (lf 8389107771) (lf 16980484269) (lf 12080021539)) (node (lf 1261021641035644936) (lf 127007486173319) (lf 1720444884026638398) (lf 14362001475)) (node (lf 6641602578041397330052) (lf 123709085556881) (lf 3375425) (lf 6641602578041397330052))) (node (node (lf 13221798021) (lf 12550840499) (lf 193520556818512) (lf 98966247473176)) (node (lf 10182728842672787832836) (lf 4228309039) (lf 131407143362735) (lf 1925283)) (node (lf 981886983818403986) (lf 1695949) (lf 141304224751841) (lf 117661166649416)) (node (lf 10920688686960707141640) (lf 14094467220) (lf 3359063) (lf 10920688686960707141640))) (node (node (lf 40134926016521) (lf 170428463505446) (lf 131407143297191) (lf 92369446043676)) (node (lf 12147925125) (lf 1144019321196298414) (lf 1728691) (lf 126455112319016)) (node (lf 253981) (lf 1679501) (lf 3482023) (lf 15033262176)) (node (lf 1925293) (lf 2056411) (lf 3211631) (lf 1925293))) (node (node (lf 7379454313395251101828) (lf 101716973658265) (lf 16174882985) (lf 92369580261406)) (node (lf 100615985504407) (lf 13490495621) (lf 8389500989) (lf 136351522422836)) (node (lf 1351843) (lf 8781650092566125265038) (lf 3424553) (lf 17047576702)) (node (lf 15906218149) (lf 2072733) (lf 3219847) (lf 15906218149)))) (node (node (node (lf 873787397950718084) (lf 3288670225) (lf 123710025097375) (lf 123154966773776)) (node (lf 936845489248256140) (lf 4094009373) (lf 69826572574823) (lf 1597475)) (node (lf 84122707067016) (lf 8486466154191170060422) (lf 1153061709118554334) (lf 15435874371)) (node (lf 56628540203047) (lf 132506252353681) (lf 3547567) (lf 56628540203047))) (node (node (lf 10134560903) (lf 1482805) (lf 1892579) (lf 109961363914776)) (node (lf 10268876947) (lf 8523341855) (lf 1974385) (lf 16644333688)) (node (lf 12684861595) (lf 1695939) (lf 1157564759124345056) (lf 131954818023496)) (node (lf 1333091880732491784) (lf 188022797295638) (lf 3539287) (lf 1333091880732491784))) (node (node (lf 84122371432583) (lf 101717107859607) (lf 1892553) (lf 13087506460)) (node (lf 30238650343447) (lf 175926021685296) (lf 1024053) (lf 138549740404776)) (node (lf 794655) (lf 5302181903) (lf 3178761) (lf 138553498501216)) (node (lf 1532067) (lf 1843419) (lf 3441009) (lf 1532067))) (node (node (lf 112709673787525) (lf 833265998702641304) (lf 909419) (lf 13087522846)) (node (lf 118209782161559) (lf 1630279) (lf 16980599021) (lf 13087719478)) (node (lf 1351717) (lf 62128917192777) (lf 3162411) (lf 138555109113976)) (node (lf 1433647) (lf 53332690034775) (lf 3383707) (lf 1433647))))) (node (node (node (node (lf 286727) (lf 12819226791) (lf 69825364451415) (lf 83572547584016)) (node (lf 87420906365063) (lf 12819325083) (lf 1941613) (lf 15771877406)) (node (lf 118208171532423) (lf 118211393167559) (lf 1153060609606910140) (lf 15772074038)) (node (lf 99517413531813) (lf 123709085573321) (lf 3473717) (lf 99517413531813))) (node (node (lf 9463472261) (lf 97318390276241) (lf 140202699579599) (lf 138548129792016)) (node (lf 12013707411) (lf 139100905971885) (lf 110621361578709332567638062) (lf 14362001443)) (node (lf 87421711769747) (lf 12101424440460528091144) (lf 141304359002361) (lf 16107724912)) (node (lf 127005875364007) (lf 1794259) (lf 3457353) (lf 127005875364007))) (node (node (lf 13355835527) (lf 101716973625493) (lf 196819964190790) (lf 131951596797976)) (node (lf 10537345173) (lf 140200551866551) (lf 17248952497) (lf 98967321215016)) (node (lf 87421577519247) (lf 5436448837) (lf 3195139) (lf 126458199326806)) (node (lf 6789194545579406164104) (lf 122060220809366) (lf 3514795) (lf 6789194545579406164104))) (node (node (lf 84122371432581) (lf 855785096552431766) (lf 2040049) (lf 15771861020)) (node (lf 47832447049751) (lf 1630403) (lf 17114833147) (lf 109963242962996)) (node (lf 794653) (lf 16040730831) (lf 3293463) (lf 138553901154406)) (node (lf 4094009381) (lf 1843405) (lf 3375481) (lf 4094009381)))) (node (node (node (lf 1335429) (lf 16040583343) (lf 123710025195735) (lf 10939924496)) (node (lf 113810124955783) (lf 9224227824150620029082) (lf 16980517101) (lf 139648580960286)) (node (lf 7896026205551422750854) (lf 118210990497927) (lf 210015244632126) (lf 139650191573046)) (node (lf 12148121765) (lf 123709085573265) (lf 3506487) (lf 12148121765))) (node (node (lf 10000375941) (lf 1080961229026328744) (lf 8265145767599913156766) (lf 10200834072)) (node (lf 7748434236364146507923) (lf 1564735) (lf 140203907735727) (lf 15435874339)) (node (lf 120407194820755) (lf 13490512069) (lf 141304358969569) (lf 16913031292)) (node (lf 8486285992611741450374) (lf 1728661) (lf 3293515) (lf 8486285992611741450374))) (node (node (lf 7305658333200028598407) (lf 846776247694688404) (lf 16040911047) (lf 86871887822876)) (node (lf 99516339626117) (lf 140200551833759) (lf 2056371) (lf 109962437656616)) (node (lf 999903581552459918) (lf 15906513101) (lf 3318163) (lf 138552827412566)) (node (lf 1433773) (lf 1794139) (lf 3506535) (lf 1433773))) (node (node (lf 92919001391241) (lf 136901614297269) (lf 2039977) (lf 139648446742556)) (node (lf 100615582834835) (lf 1459208065340948484) (lf 17114816699) (lf 12080472116)) (node (lf 1335331) (lf 13893165199) (lf 3162407) (lf 16912449643)) (node (lf 11879686285) (lf 16980385949) (lf 3506553) (lf 11879686285)))) (node (node (node (lf 1597575) (lf 62125695688745) (lf 140202833862871) (lf 13087408144)) (node (lf 792713258540826760) (lf 4094074925) (lf 15906480301) (lf 12080930868)) (node (lf 101715094462613) (lf 127008023044231) (lf 141304358985919) (lf 14362894422)) (node (lf 1368103) (lf 132505178579089) (lf 3440961) (lf 1368103))) (node (node (lf 7231862348606289805445) (lf 12148170899) (lf 15101321425) (lf 100065759117336)) (node (lf 10182836931262867980292) (lf 4228309023) (lf 140203773255855) (lf 16107044899)) (node (lf 981886983952621714) (lf 1679555) (lf 141304224686305) (lf 123158724870216)) (node (lf 1333091880732508196) (lf 1761367) (lf 3424599) (lf 1333091880732508196))) (node (node (lf 40134926082057) (lf 170428463505430) (lf 1071983720075411622) (lf 98966515908636)) (node (lf 6641530511650192507012) (lf 1144019321196232862) (lf 137454121795762) (lf 15771959336)) (node (lf 253977) (lf 15906480269) (lf 3514795) (lf 15772418144)) (node (lf 1433763) (lf 1794203) (lf 3342703) (lf 1433763))) (node (node (lf 7379454317793297612932) (lf 136901614280873) (lf 1117024664419893416) (lf 98966650126366)) (node (lf 118208171548823) (lf 1679557) (lf 208915598770236) (lf 138550545711156)) (node (lf 1368227) (lf 1712209) (lf 3457321) (lf 136355548954736)) (node (lf 12684992653) (lf 16980222109) (lf 3391869) (lf 12684992653)))) (node (node (node (lf 1089541) (lf 7583703081) (lf 140202833862815) (lf 126453501706256)) (node (lf 936845489248256136) (lf 8389107741) (lf 62129856897103) (lf 1335363)) (node (lf 101165338640532) (lf 8486466157489704943750) (lf 1153061709118554302) (lf 15436636262)) (node (lf 88859811120685952352403462) (lf 8855446076609906966728) (lf 3178821) (lf 88859811120685952352403462))) (node (node (lf 11208302727) (lf 1387141674136010772) (lf 1941669) (lf 117657945423896)) (node (lf 99516339626131) (lf 69823216705591) (lf 1657386792662171728) (lf 16912449571)) (node (lf 10537312397) (lf 1794255) (lf 1157564758855909600) (lf 136352864600136)) (node (lf 97318121824393) (lf 188022327394326) (lf 3440987) (lf 97318121824393))) (node (node (lf 92918464454791) (lf 105015642742935) (lf 1892521) (lf 109961632350236)) (node (lf 47830836387863) (lf 1597507) (lf 2039929) (lf 139649252048936)) (node (lf 237593) (lf 7449862223) (lf 3211529) (lf 139653010145376)) (node (lf 1925307) (lf 15101288605) (lf 3457393) (lf 1925307))) (node (node (lf 95118293082253) (lf 1116994424628740264) (lf 1941739) (lf 109961766567966)) (node (lf 100615985488019) (lf 47834058006599) (lf 139105067180221) (lf 109963377180726)) (node (lf 29140078370853) (lf 53331750363153) (lf 3244331) (lf 139654620758136)) (node (lf 7449468967) (lf 53332690001999) (lf 3441023) (lf 7449468967))))) (node (node (node (node (lf 9518817198302440767492) (lf 11745419407) (lf 69825364418639) (lf 85771570872336)) (node (lf 96217938927759) (lf 16845889723) (lf 68727060930637) (lf 131951999451166)) (node (lf 118209782210711) (lf 127007486189767) (lf 2089087) (lf 131953610063926)) (node (lf 99517145063557) (lf 132505178595529) (lf 3359031) (lf 99517145063557))) (node (node (lf 10000343173) (lf 132503030833297) (lf 122609976598687) (lf 139647641436176)) (node (lf 10403111059) (lf 139100905971869) (lf 110621361574202983892762670) (lf 14362632278)) (node (lf 102815008792731) (lf 1477220814650114056) (lf 141304359002353) (lf 16643981379)) (node (lf 127005338427527) (lf 1728659) (lf 3490121) (lf 127005338427527))) (node (node (lf 11208417415) (lf 846777897163571364) (lf 196819964190758) (lf 136349643374616)) (node (lf 99516071190661) (lf 140200551866527) (lf 16174948529) (lf 100066832859176)) (node (lf 105014031999119) (lf 7315529805) (lf 3227907) (lf 15772336214)) (node (lf 385069) (lf 118211594469526) (lf 3359079) (lf 385069))) (node (node (lf 92918464454789) (lf 855784546461073558) (lf 1974473) (lf 131951865233436)) (node (lf 47832446984199) (lf 1728707) (lf 16980599003) (lf 117659824472116)) (node (lf 204817) (lf 14027448463) (lf 3522841) (lf 139653412798566)) (node (lf 7315234853) (lf 2072801) (lf 3424633) (lf 7315234853)))) (node (node (node (lf 1597573) (lf 16040452239) (lf 140202833862875) (lf 92368640737296)) (node (lf 113811198828687) (lf 1548349) (lf 139104396091565) (lf 11274616867)) (node (lf 1253401) (lf 127008023109831) (lf 210015244501054) (lf 13422362691)) (node (lf 11611185285) (lf 132505178595473) (lf 3522871) (lf 11611185285))) (node (node (lf 13221601413) (lf 1080961229026328720) (lf 1843297) (lf 10939990040)) (node (lf 1220629) (lf 4228341815) (lf 140203773452495) (lf 15436374118)) (node (lf 981871590655615122) (lf 936859236700815496) (lf 141304358904033) (lf 17046683715)) (node (lf 8486322024707295297670) (lf 14161584277) (lf 3359055) (lf 8486322024707295297670))) (node (node (lf 1122313) (lf 846777897163456660) (lf 16040911015) (lf 10469269532)) (node (lf 10537312389) (lf 140200551768223) (lf 1859795) (lf 117659019165736)) (node (lf 999903581552427150) (lf 1679557) (lf 3326211) (lf 139652339056726)) (node (lf 1417379) (lf 190221820583962) (lf 3539303) (lf 1417379))) (node (node (lf 110511187435657) (lf 101717107875993) (lf 1646761) (lf 10603487262)) (node (lf 118207768879251) (lf 13758963909) (lf 9372081034554964132026) (lf 15772057652)) (node (lf 303139) (lf 16040845519) (lf 3375401) (lf 16913358972)) (node (lf 12684992677) (lf 2072781) (lf 3539321) (lf 12684992677)))) (node (node (node (lf 1335443) (lf 7583703087) (lf 123710025162911) (lf 109960827043856)) (node (lf 936828446616682632) (lf 4094074909) (lf 9298240007368015970476) (lf 12214255651)) (node (lf 101715094462601) (lf 7896134315035445444742) (lf 141304358756543) (lf 15033172035)) (node (lf 30239321546759) (lf 123709085524113) (lf 3473729) (lf 30239321546759))) (node (node (lf 2617434119) (lf 12282388627) (lf 17248821457) (lf 10201096216)) (node (lf 86321931657363) (lf 8523341879) (lf 8855513644349823500462) (lf 16107462768)) (node (lf 1286173) (lf 1794253) (lf 141303956250849) (lf 126457259802696)) (node (lf 1333088032240467976) (lf 52232641372183) (lf 3473751) (lf 1333088032240467976))) (node (node (lf 79790579942186610048679940) (lf 170427993604118) (lf 1974503) (lf 100066027552796)) (node (lf 1237015) (lf 516157) (lf 1024121) (lf 131952670539816)) (node (lf 6509813785) (lf 1695823) (lf 3547567) (lf 131956428636256)) (node (lf 1532079) (lf 16846151899) (lf 3375473) (lf 1532079))) (node (node (lf 86321394720901) (lf 136901614280857) (lf 1925227) (lf 100066161770526)) (node (lf 100615582834823) (lf 13758931077) (lf 17249050875) (lf 139650057355316)) (node (lf 1466531) (lf 62127843434569) (lf 3506473) (lf 138554572243056)) (node (lf 15906349229) (lf 1135030266031079580) (lf 3416479) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 62125695639569) (lf 140202699612375) (lf 15771762704)) (node (lf 936845489248239752) (lf 103916399665309) (lf 62129856897071) (lf 1597603)) (node (lf 828746454143238280) (lf 1646665) (lf 1153061709118423230) (lf 1925187)) (node (lf 100617059377319) (lf 8855446076609906933904) (lf 3342661) (lf 100617059377319))) (node (node (lf 13355786375) (lf 103915996995749) (lf 1613989) (lf 123155503644696)) (node (lf 12147925139) (lf 69823216672815) (lf 1657386792662171696) (lf 16912769148)) (node (lf 12684861581) (lf 1925327) (lf 1157563659344281824) (lf 138551887888456)) (node (lf 11879653543) (lf 1540282755446259734) (lf 3211615) (lf 11879653543))) (node (node (lf 92919001325703) (lf 855785096552530086) (lf 16175128777) (lf 117658213859356)) (node (lf 47830433718279) (lf 565315) (lf 3080313) (lf 100067638165556)) (node (lf 6509797401) (lf 100949364644900102929432590) (lf 3326217) (lf 15772467302)) (node (lf 1053944579064430754) (lf 2072795) (lf 3482023) (lf 1053944579064430754))) (node (node (lf 112710479126669) (lf 1116994424628641944) (lf 1958123) (lf 117658348077086)) (node (lf 118208171532435) (lf 56630687899719) (lf 17249050861) (lf 117659958689846)) (node (lf 29139809902597) (lf 62127843385361) (lf 3309867) (lf 139654889193596)) (node (lf 11879702695) (lf 69825498701911) (lf 3473791) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9823c0c2ff0771 0xb0428747838462 0x1e1e21283c28f0b 0x16843c4c5fb0b65) (w 0x154c2e584488f17 0x6641df85538b6e 0x17ec2c345b785fe 0x17d62fb85f48b0f)) (q (w 0x146a3c6c49b0a19 0x10441a1478f8996 0x39412a47918836 0x1e5607a83c48f27) (w 0x6a3cbc5fb0bf1 0xeca3ccc0eb01e2 0x16aa3cdc0d305e6 0x9dc36c479d8be6))) (q (q (w 0x10a41e2479f84e6 0x1b9c33a86f70746 0x1e8e16682648f43 0x170a3d2c2cd04c1) (w 0x9e437945c38b8a 0x14123cfc79f0d8a 0xadc28747a789ca 0x1eae2fd85928f53)) (q (w 0x19523d6c5870b25 0x32c36247af8196 0x1ece2fd85d68f63 0x15342b247b58b8e) (w 0x159606586f48a9b 0x16b23dbc0cb0ded 0x72c198857f0b82 0x2fc11a82488f73)))) (q (q (q (w 0x1ef605f801a8f77 0x6a1adc35b0771 0x10a43ca47bf861a 0x1ebe06287ae8f2b) (w 0x1f06362826f0dbd 0x1f04139826b0d8d 0x7a60f481de8f83 0x6a3e1c5f70b05)) (q (w 0x922394c6bb0e52 0x77a3e2c0d1054e 0x1eac2fc42c5858a 0x1efe17287be8f57) (w 0x16542f3c5e90bcd 0x1f2620b83c88f8f 0x98a3e5c5fb0b8d 0x15fc0e547cd89a6))) (q (q (w 0x1f3e20e84388aff 0x6a2fcc7b30bf1 0x3bc33dc6710cf6 0x19fa3d9c0f501f2) (w 0x1ecc35387150f32 0x5dc13186988f33 0x3b400d47b382ea 0x1f46398870d01ee)) (q (w 0xeca3dec0d30f79 0xe8c1e247d385e2 0x18cc13686348fab 0x9c413b86de8faf) (w 0x136c32447d78fae 0x1f6e15b82528fb3 0x160e2c185f70ae1 0x18aa060c0c10245))))) (q (q (q (q (w 0x16e41dc45f782b6 0xffc129858d0aaa 0x17a42da4555856e 0xee43eec5fd0b6b) (w 0x15642d983b88fbf 0x16ce2f485a28ab3 0x16223f0c4e50a35 0x94c2c4c5fd0bd2)) (q (w 0xa940ef47e38a1e 0x15ce2f485728fcb 0x92a3f2c2a10fc9 0xa1416947e78462) (w 0x153a3f4c14f0292 0x8d4056454f8aa2 0xb0c0f781de8aa3 0x8c43c1824b0492))) (q (q (w 0x16e62e285b88fd7 0xadc3f147ed8b1a 0x100c16087e28fdf 0x1fce27681de8fe3) (w 0x169a3f6c7ed04ad 0x15de2bb85a78b8a 0xdec2e2c1b90652 0x155c2b347f5843a)) (q (w 0x15242a380068acf 0x1526093814a8a8f 0x15e23fbc231048d 0x155c2c745798aae) (w 0x163e156850c8aaf 0x1fda3fcc37b0651 0x9b43f347fb831a 0x1ffe1bd83228ffb)))) (q (q (q (w 0x148a2bec57d0395 0x77a400c253055a 0x1772401c2a3053e 0x14ac3bb45dd8bbe) (w 0x14c43bc48058a4a 0x922402c8050efe 0x7bc12448078062 0x16962ef85a49013)) (q (w 0xe061bd83810c2d 0x1e0a405c26d0fed 0x1504003480d84da 0x177c2ba45418a86) (w 0x15d63f683bc8a87 0xd0a3f6c4830fe5 0xad412c47f38252 0x2046272851c901f))) (q (q (w 0xaaa409c2ad04b1 0x148a40ac1f70506 0x136c3854817859a 0x206e03e809a9033) (w 0x20761e280d704ad 0x207e1d3823709a9 0x148a410c1250159 0x19404b4823858e)) (q (w 0x209e2fd856e904b 0x1352414c2b504a5 0x16fa144c28b0512 0x252145c3310f3a) (w 0x13b441145bf840e 0x1c603881228f3b 0xaaa411c0d70779 0xdb43f9482b83de)))))) (q (q (q (q (q (w 0xb943c8814f0296 0x20b626d877e8fe7 0x20be0ae83e90cd9 0x143a418c3a30765) (w 0x982419c4090576 0x24241ac27101e6 0x1540dc4837840e 0x20ee043809c9073)) (q (w 0x130241ec49b0a15 0x20fe28585f98bf2 0x42a420c5e90bf9 0x77a085c00b0012) (w 0x104c1e148438962 0x8c4403880a908b 0x4041d583c6900f 0x21261d183c6908f))) (q (q (w 0x147a425c3a50265 0x12c131484d883a 0xb943de484f8092 0x21462f485da8f7b) (w 0x1f3413082050359 0x10143dc485389a6 0xd1c24482bd057e 0x12fc286850b06b2)) (q (w 0x17a42eb85fd0982 0x112c2e385c90bf6 0x130215ec49b0332 0xf409042bf8bae) (w 0x48c014824a90ab 0x10243c24857818e 0x17a42fe85128f0b 0x32c12545138b92)))) (q (q (q (w 0x216e289844690b3 0x1722190c3210981 0x1e4433a48419082 0x172a3c8c6e30dde) (w 0x105c21c45cb8bbe 0x171e41385c68bbf 0x5d40ff80f70359 0x1152413c25f04c2)) (q (w 0x1024345485d85f6 0x47242fc74d0efe 0x20aa430c121004e 0x20ae12582490502) (w 0xa3c431c0cb0491 0x219e061824e90cb 0x8422d1c8510b45 0x1e242f24211810e))) (q (q (w 0x21a6093828c90a3 0x21ae0138029049d 0x141242ac04710a9 0x14143b7486d891a) (w 0x7a610081e890df 0x92a438c0cb0765 0xe8c43844d189a2 0x153e2a7800690e7)) (q (w 0xcaa43ac4150791 0x6a4131487780a6 0x1c1c072868690f3 0x21f6043814e90f7) (w 0xb1243fc28105a9 0x75c15542c58596 0x220e0c8824a9103 0x98a442c20904bd))))) (q (q (q (q (w 0x8161188783040a 0x126c26085a30651 0x81443f45a386fe 0x2024125487f8f06) (w 0x221e20a83c49013 0x43600580090219 0x148a444c49b097d 0x1882445c2ad0932)) (q (w 0x1662446c21d0436 0xb143c145998b36 0x223e17f84488b37 0x102441987dd0775) (w 0x8143f5887e8fbb 0xdca3f5c2310492 0x10c04a487f8112 0x11c12f4891807a))) (q (q (w 0x126c289844a9127 0x17a42e4451385fe 0x1c2c14e86568b93 0x1cfc14e865c8bd3) (w 0x8c407987a4912b 0x225e204850e8f4b 0x6aa41bc043106d 0x5dc11c41ab82ea)) (q (w 0x13be24184ee8473 0x12da18ec2e50639 0xb9418c44b788fe 0xc5e17283168633) (w 0x6b20d7c175035d 0xb9418d41ad82ea 0x12e623f84b88637 0x64a24bc47d092d)))) (q (q (q (w 0x13f440a419382e6 0x1e9613587a489fb 0x122a0f4c17303d1 0x5c40ce448b88f2) (w 0xbb616f82ec833b 0x129a252c47b0949 0x5bc0c044a788f6 0x60e0b781828303)) (q (w 0x201a3e8c6c30fa1 0x394407480784da 0xd6e203835a901f 0x1a2a5c54b000d) (w 0x15ec0e540078a8a 0x15162d483308397 0xcc22bdc5ab0661 0x16bc1af43318b5a))) (q (q (w 0xf3e2de83ce86bf 0x15b21afc5fb06bd 0x17c40e5456d8be2 0x15162f885448397) (w 0x15ea003c5f3000d 0x178c2b5457b8be6 0x152e2e0854a8ad7 0x157a198c5c10661)) (q (w 0x16442b1455f8b22 0x1646390801a8ac7 0x6a19dc33b0035 0xb8c00d42e785ce) (w 0x16a634d801a85c7 0x6a16ec2dd0035 0xba400d42e585ca 0xcd619a801a85d3))))))) (q (q (q (q (q (q (w 0x6a1a0c3410035 0x1c4400d45ab8d96 0x16be396801a8b5b 0x6a2dec7310035) (w 0x1c5400d45c18e4a 0x17c637d801a8bc7 0x6a2f9c71d0035 0x1c6400d45fb8c72)) (q (w 0x1a6e371801a8c73 0x6a30ac6150035 0x641a1401b8cb6 0x196e34f83428033) (w 0xd0a007c00f0685 0x1acc32d4015802a 0x164635985908687 0xb722d4c16d0b51))) (q (q (w 0x5e417442dd8d3a 0x16ae34885aa85d3 0x16ba2d6c6a30b59 0x1b0c2de45af8d7e) (w 0x170635b85c08b7b 0x17c22f1c6a70bc5 0x1abc2f945f18d32 0x17ee31785fa8be7)) (q (w 0x1a6a31cc6ab0c71 0x183430a465b8d2a 0x6e328801a8c1b 0x185614b82990cd5) (w 0x3c00a80190e51 0x3b417146998ed6 0xad43c9469b81ee 0x180c2ab82548d3f)))) (q (q (q (w 0x39416087850d47 0x1b8e16282608d97 0x1bee37282ff0dd5 0x1c46378849b0dd5) (w 0x195238ac1870495 0x25238cc299053a 0x91a38ec2010416 0x139428f40318062)) (q (w 0x1c9611988688e43 0x1cb623c847b097d 0x1cc60b8816f0369 0x8d41d580ff0159) (w 0x122a056c0bd024a 0x17aa198c3310ba2 0x10a4390448b8a86 0x1e1620f86988ba3))) (q (q (w 0x111a185c30b0785 0x66422448158936 0x2266184832e90d3 0x95a44dc3050f0d) (w 0x542de4197832e 0x44a44ec773001e 0x5c440e40b5816a 0x1e5c28741138746)) (q (w 0x934118827e8a1f 0x15142d8481d849e 0x84616482108b63 0x1c8244fc5270fc1) (w 0xe422448a1859a 0x10a43454039806e 0x1540db48a38efe 0x229e2f584de914b))))) (q (q (q (q (w 0xb8a454c0550651 0x12a429f48ab8066 0x6ea456c51f0a46 0x17b2245c4df0916) (w 0x5cc45548af8b4e 0x22c63e384de9157 0xfda459c0db04ad 0x1e9a45ac3b3069e)) (q (w 0x26a45bc2a5091e 0x189245cc089071e 0x99a45dc60707e6 0x6417248bd832a) (w 0x148c12e83ca917f 0x3c00a85e29183 0xf2a461c7470032 0x1a62462c2fb0746))) (q (q (w 0xe8c18548c787de 0x232618283c28617 0x1412465c4990a15 0x14ac27148cd89d2) (w 0x1f942478504919f 0xadc12a448f83be 0x234e2ab85ce91a3 0x227246ac55704a5)) (q (w 0x19f244ec7730032 0x1e9a46bc7410852 0xd841ce48d98a4a 0x5dc0b9824691b7) (w 0x237e266824a91bb 0x6a470c315078d 0x22fa471c0d101a6 0x26a45fc305061a)))) (q (q (q (w 0xe8c3cd48e58446 0x238e05f88e291cf 0x922474c0bf0765 0x23a417240318062) (w 0x239c1d1830d065a 0xcb610684b6861b 0x2362475c7210fc2 0xf4c27748ed86a2)) (q (w 0x23c61d582e691df 0x23ce06888030491 0x138a47ac2050fc9 0xec412648f78a62) (w 0x36c15a82548763 0xacc0cd825281b7 0xb7c191870e91f3 0x9404d48fb85c2))) (q (q (w 0xe8c26a48fd813a 0x240620f83c291ff 0xc62481c499088d 0x13ba226c44d06d6) (w 0x20a482c515050e 0x9604d809d004a 0x138a483c0d704c9 0x14b427149098a66)) (q (w 0xd4c09e80829217 0x25c04e81ed005a 0x3ac07885aa805b 0xac2698870827b) (w 0xbfc2d1435390ae 0x98c01e811e8b47 0x24361f9865290af 0x48a487c0fb0789)))))) (q (q (q (q (q (w 0x1f341e3491180ca 0x184173491381f6 0x245e1b48318922b 0xeac48cc3c7078a) (w 0x16c07881209237 0x247e24d8510923b 0x248608e803b0245 0x112a491c07d013d)) (q (w 0x7fc04a49258f6a 0x8344424927810e 0x8c4449880c910b 0x24a642084469127) (w 0x992495c0470359 0xd6c1af492d832a 0xbf63c484a105fa 0xca21adc7890779))) (q (q (w 0x2104286435f8b42 0x1fee15187fa925f 0x144a498c0cd1105 0x2122289c2bb0812) (w 0x5c412948498212 0x24d607083bc9267 0x135249bc5870bc9 0x1a406049398876)) (q (w 0x92411a88aa8183 0x12b429048ab849e 0x1484107814e895b 0x24f626c87269277) (w 0x24fe16f82e10ffd 0x148a428c85109bd 0x644126494189ca 0x9cc0c4824e9287)))) (q (q (q (w 0x251e2f284de928b 0x46a4a4c3a30f29 0x22bc193494b80ca 0x253e1f3872a929b) (w 0x254600c800f05b9 0x253a13ec27d0245 0xd9c0a7494f89ae 0xb8419349538872)) (q (w 0xb84434495585be 0x22be45784de92af 0x14824aac05512aa 0x10ac2904959883a) (w 0x24bc222495b8956 0x179c26f492f8936 0x257e1c6843892bb 0x25861e28369078d))) (q (q (w 0x1c824b1c06d0231 0xd3c1d949658a4a 0x25a626d86e092cf 0x25ae38d89570d91) (w 0x11124b6c30f0f0d 0xb8449748419082 0x25be22c871a925f 0x210441e4971925e)) (q (w 0x138a420c2e10936 0xadc4b849738a6e 0x136c39549718e46 0x25de1d183c292eb) (w 0x25e61e180490789 0x16843e5895712dd 0x25f623686c892f7 0x25fe08283110791))))) (q (q (q (q (w 0x24ba4c0c3a312f1 0x11c1e3492f856e 0x210620488409307 0xcb628d832d0a3d) (w 0x1ea24c2c27909c5 0x22bc49f498787fe 0x24fe1788830915f 0x1a7a4c4c3110795)) (q (w 0x544a8498b8f5a 0x233624688cc92a3 0x125a4a8c71f12a1 0xe9c3e9498d83f2) (w 0x264615b82da931f 0x264e1b183650a41 0x138a4cac3a31089 0x1f3c33c499784ee))) (q (q (w 0x173c2ab86f91052 0x25f437c819912ae 0x173e4a787270e5e 0x26664a7846d0e4d) (w 0x25bc37c892f0b9d 0x1c8a2e7c94f0e4e 0x1c9c2e7892f88ca 0x7dc24b45cf929e)) (q (w 0x14dc4b8872e92df 0x1c9c37c85cf0a5a 0xea44bc45cf929e 0x14c4bd832492e3) (w 0xe343878613064b 0xb7c1708951070a 0x1c9c2e783db06ea 0x1b224a8c6f9129e)))) (q (q (q (w 0x23ea4a8c9511332 0x16522e6c5cd0b4e 0xb84192497b8b66 0x1be423686c905be) (w 0x1c3c1ba894f0e4e 0x25441c986130722 0x17344ab42df8b9e 0xdec37c84590e36)) (q (w 0xb7c38b846b0e1e 0x87426042e192fa 0x1e043c588fa864b 0x11222e6c70f06f6) (w 0xadc28645cf8f96 0xb86170892e8c27 0x27a2aac1990aa9 0x255a03fc39500fe))) (q (q (w 0x1b2438d85e50f96 0x1be4234845709be 0xe5639182e10e4e 0x1f2c237845b12d5) (w 0x22bc38784df0bca 0x1c9c16f8717072a 0xf0a16fc6f905c2 0xea41e242e18632)) (q (w 0x1b2607d87d4872b 0x1b8237cc23704c5 0x1c3e1358271127a 0x17323c5c0bb131d) (w 0x149438b872f07fe 0x3dc42b48af9212 0x1c5c20085cc90af 0x19e4420872f1216)))))))) (q (q (q (q (q (q (q (w 0x1c4c42b885301e6 0x1a741d984d30746 0x4822e6c71b05be 0x3dc33cc849007e) (w 0x1c4c45789748e5f 0x32c16e86e10e5e 0x138c2e680bb0192 0x11ac391871b05be)) (q (w 0x1736232846d08b2 0x8c406588f50491 0x135c26c872b0dc2 0x1c9c16f871f0d3a) (w 0x1f3401e88528e27 0x1734389471b823e 0x32411888828e27 0xb7416f84d90dc2))) (q (q (w 0xb7c38980f701da 0xb7c38785cd0e4e 0x173629284e285bb 0x1c3e01e803f1225) (w 0x1c4e08e80cb12d1 0xb7c389826b12d1 0x20242cd87ea8e27 0x1b84118826b0196)) (q (w 0xb7c38f869d09b2 0xfcc0b286588e47 0x1c9c13889090e2e 0x1c4c39582df0e46) (w 0x196417c869a8cb3 0xb7616e82df0d3a 0x19660c480b90495 0x99a34dc4150a35)))) (q (q (q (w 0x6243f3469d859a 0x255431b471384d2 0xb1c392472385ba 0x77c3f688030e4b) (w 0x23c2393c2270446 0x1cae1e483c5062a 0x21fa3f3c2030971 0x56c30448418712)) (q (w 0x5a42fb487f82d6 0x5400c85fa8bef 0x1542457c643001e 0x4ca47ac3a7017e) (w 0xe4400a4285850a 0xb1440848fb870a 0x161c07082549227 0x24f61f98666925f))) (q (q (w 0x522480c3a91201 0x1254220494f850a 0x39c0cb818092a3 0x15fc2be854b0ad6) (w 0x83c1b884b68303 0x25561ff83ba832f 0x87422485c70e61 0x119435686b505fe)) (q (w 0x23c24abc17108b2 0x3d43ca891d10c2 0x19bc3f8869691e3 0x1fc60b880f501f6) (w 0x25a6358816d0fd5 0x25a44b5c4db0d25 0x1f54352496984e2 0xadc3f183f907fe))))) (q (q (q (q (w 0x141c0b889690d2e 0xcae2bb832a8fc7 0x150c0d9804f0235 0x1a5c10e87db0b16) (w 0x5c413c82710d1e 0x1a3a2bbc11d02de 0x88410e860b00da 0x14c42bb86b48443)) (q (w 0x1f8e05787e30d7a 0x25aa4b4c0af0239 0x149435e896904ee 0x1ab23f1c7e30d82) (w 0x15dc360496988b2 0x1aa429b852d0d6a 0xb6a2bbc0af0fc6 0x25d62c387e38b26))) (q (q (w 0x1a9433785130d41 0x5c407d80f308d6 0x155c301878c8a27 0x263e3ed82b712fb) (w 0x116435685130d2e 0x14b435a86c102e2 0x1fbc34b45138a6e 0xffc0ad866f01e6)) (q (w 0x6ca3f7c7f10d4a 0x1a42c5868f0a86 0x3ac34b85a904ae 0x35c0b7817101e6) (w 0x1aa20d9c03b009e 0x19bc28987f182b6 0x1fbc36041b38366 0x1ad429b852b0d52)))) (q (q (q (w 0x6ce0b881b30442 0x88634982770245 0x1494289c6bd09b6 0x16342dc89550d82) (w 0x144a3f7c17104ae 0x1a943f786a90a66 0x35c07980f50d2e 0x14cc3f845138366)) (q (w 0x144c33784db0d7a 0x2bc2bb81b30442 0x8863cb88328367 0x193a289c49b0d59) (w 0x3342d447ef82ba 0x574337864f0206 0x111a3f8c0a302aa 0x1a8410e88390b8e))) (q (q (w 0x126c389846b0d1e 0x1ad429686c102e2 0x9b427189690a6e 0x266613684e28b8f) (w 0x171c4cdc1690d51 0x11ac35045c78fe2 0x5b440187ee8fe3 0x171c13682050d62)) (q (w 0x16a40f888908fdf 0xb0c05e81df03d2 0x59c337864f0c16 0x1ac40b6815502ba) (w 0x924403824704c6 0x9b410282310fde 0x223a0f8c5c7101a 0x56c33745c782e2)))))) (q (q (q (q (q (w 0x1fbe0f8862d0f4a 0x9b43f7890b0d51 0x19bc15688348fdf 0x17fc419850d100f) (w 0x5c424d84470b96 0x17fc2c7880c906b 0x111c35285cb01f6 0x1164356849b106a)) (q (w 0x5c427185370d6a 0x7c4316826d0462 0x201a2c7c7ef0d82 0x17fc41e850d0806) (w 0x5c424d84470b96 0x201c23286b4900f 0x1aa40f8862d0462 0x1fbc36086ad0b1e))) (q (q (w 0x205435641f188b2 0x119c22d858f8d6a 0x10fc43847ef82e2 0x5bc0b888a4900f) (w 0x1174234858e902b 0x1fbc35088150d1e 0x1f2c2f7857902e2 0x34c38a458f8bca)) (q (w 0x1fbe26b86b88e2b 0x594327483583e2 0x1af411887c5111f 0x229613487c5906a) (w 0x1f16316826b0f89 0x22dc48989030d59 0x87435a852708be 0x1f2c40a87310d42)))) (q (q (q (w 0x137c2f785e50af2 0x1af4358816d02e2 0x1f14452868f106a 0x137a0b6c1f10d72) (w 0x1f140b686c10b1e 0x1af20b6c1f10d72 0x5b4354883507ce 0x37606e87dc82db)) (q (w 0x7c613482310e29 0x1cc222fc39b0139 0x172c223458f843a 0x134c12546b18b16) (w 0x1f162c389468e2b 0x1543f848358fb6 0x204436048a5836e 0x24cc24c849b055a))) (q (q (w 0x5a431648b7888e 0xf9c35484e304ee 0x5b415b86969207 0x19bc15685d09227) (w 0x22ce0b888b31266 0x162254c4a91021 0x129410d85d50abe 0x112418081b70e62)) (q (w 0x40b885c7088e 0x15e40e4816f000a 0x62f287cb0bde 0x1f2c2e384730d41) (w 0x384000868f0bca 0xad433785d10d4a 0x95c15686c10976 0x5b434b85ef0aae))))) (q (q (q (q (w 0x240c35c84df02e2 0x137c49b89328003 0x240c35c8001000b 0x12000c16d0d2e) (w 0x435684a9055a 0x1a5c48186b90d82 0x5c43ed400182da 0x5b434b80010f8a)) (q (w 0x1ae2000c9030d72 0x1ad2002c90309be 0x17bc2bc80010b1e 0xa9c4474001800a) (w 0x6de1f386a9000b 0x1a3c0db80cb1289 0x22cc35240018002 0x1f6c12b86c101c2))) (q (q (w 0x431687c502e2 0x240c35c816d0d2e 0x1ad42c7868e8003 0x137c35c853104ea) (w 0x162c2c385430bca 0x126c49441b78002 0xadc4b481710f1a 0x5b434b86c10a7a)) (q (w 0x72625d800107ce 0x2143528429029d 0x2fc31685a901c2 0x62412780cb01a6) (w 0x35c347860b0cde 0x163c0b582ad056a 0x155c2bc893304ae 0x149435c84df0bde)))) (q (q (q (w 0x5b434b81710392 0x1400083e70d52 0x44a002c3e70d52 0x18b407086a50852) (w 0x15e42c7868f04e6 0xad426f866f0bde 0x244c36085250d72 0x140db893304ae)) (q (w 0x40b6869702e2 0x1ae441a86c0800b 0x1435a85310a4e 0x40b6869702e2) (w 0x1b0417d88748003 0x95c3ed844901ae 0x160b885870f96 0x1ab4002856f1149))) (q (q (w 0x1a5c0b7817108b2 0x18b413a868f02da 0x9dc316899b04ee 0x44e2c4850c800b) (w 0x1a5c0b887db056e 0x118c35041b782da 0x111c26086ad06f6 0x15bc2bc87cb0bc2)) (q (w 0x233c35a821d0e62 0x1a3a0e4c00502e2 0x7260e4827588da 0x10a429184cb0789) (w 0xab415a80d70cde 0x15bc2c3893304ae 0x11b4347821d0e62 0x1a5c0b881c90932))))))) (q (q (q (q (q (q (w 0x233c35a416d82da 0x242c354800502da 0x119429d416d800a 0x10bc000800509c6) (w 0x144c35a41c982da 0x1aa4271853708b2 0x5b436081b70392 0xfe441e4005800a)) (q (w 0x11ac4ab86a082db 0x9d400286a5036f 0x7261bd8432800b 0x435e80050fdd) (w 0x1ae2002c96b0003 0xbec411430189b2 0x1296138890888e7 0x12a614b83f30c9d))) (q (q (w 0x6de23681b70d1d 0x12a600084a90d25 0x434981b70601 0x144e00286bc836f) (w 0xdec02a832b1029 0xbac1f486a90fe2 0x2bc05883b30c9e 0x119435a80010d26)) (q (w 0x2c60db86a50746 0x5bc05884a90479 0x434980050d7a 0x119410e86b4800b) (w 0x142c285430e62 0x15dc271400584ea 0x6dc352827101f6 0x1a5a058c0050c5a)))) (q (q (q (w 0x2c435681b3116e 0x1f2c2c28459047a 0x1cc42b785430b0e 0x11b4347821d052e) (w 0x5bc0b883f30c9e 0x119435a80010d26 0x1628980050c5a 0xc02058c39b0871)) (q (w 0x60008693000a 0x2632002c2dd0c6d 0x9b4449416f86aa 0x6ce139865882e3) (w 0xcc20dbc0111235 0x101c17e427588f2 0xe84199839e85bb 0x6ce11a81b285fb))) (q (q (w 0x1f8216ec37705b9 0x66412b43018a52 0xcc617f84448657 0x16f21cfc5590bc9) (w 0xef21d0c0f901de 0x38c12b444585fe 0x144e06389108953 0x15663b784d70ed5)) (q (w 0x100e20184010e9d 0x100c33f83ff0d19 0x157e26b875a8807 0x210a2bbc4d70e99) (w 0x1f822c7c45508fe 0x78c13a45a98a4a 0xf220f1c4bd0982 0x14422e3c0470096))))) (q (q (q (q (w 0x39412c45d18bf2 0x101428545d58582 0xe4c1c6800e8a17 0x182e29488a08bf3) (w 0x150215ec0010579 0x400345418002 0x153e000854e800f 0x152a2a3c0010a8d)) (q (w 0x42bf454b8002 0x15f6000857c8aff 0x1ee20e5c0010395 0x40c0462d8002) (w 0x6062a0855a8003 0x18e22adc37b0981 0x1d5400c800f002a 0x193e1ef88ae8c6f))) (q (q (w 0x81232cc95d0bb5 0x2ac425466f84d6 0x31c13588828157 0x15ce2b985fc8d1f) (w 0x1412349c19510b9 0x1dba34bc47d0906 0x1a9634b86a189ae 0x1ce2354c1210c85)) (q (w 0x136437746ad80aa 0x48405181228d6b 0x3b407b85908d73 0x1b060cc82528d7b) (w 0x1cc641c846b0e71 0x110c26e82f108e9 0x1af411c84d48f73 0x48406580c9075e)))) (q (q (q (w 0x1cc432181230d72 0x13c22087b90ed6 0x120c0da81b902f6 0x1b54240847d03ba) (w 0xd1c2d88382875f 0x130428583ff080e 0x11dc24d88890776 0xe8c17043478e3e)) (q (w 0x231422543839302 0x16c6244862c880f 0x6e235ec1ad04bd 0x24ac13047318332) (w 0x8c435e47b984be 0x120c47f46bd82e2 0x1d7a3f7c2310902 0x8c435a47f188b2))) (q (q (w 0x208e1f98664902b 0x210e03b82f90069 0x1a12425c2f90881 0x9ac42c485d82b6) (w 0x115c11648758462 0x17ba447c1d903a6 0x1174447489391aa 0x1f363e683c4911f)) (q (w 0x22863b482290c3d 0x187c114878d0ed1 0x223c3c6875e914b 0x1d7a459c2b70f2e) (w 0x22963cb888f114a 0x84c1ad82ff068d 0x223c3af87970f12 0x120c20a8522868f)))))) (q (q (q (q (q (w 0x120c34d48b788fe 0x1e243c0469b88fe 0x92c06182aa918b 0x6643ed4247848e) (w 0x23fe2f78557119f 0x2172481c0d712a9 0xab4129485d859a 0x60402c49118e0a)) (q (w 0xc0c07383bc80b3 0xc0e13884e28303 0x6c4489c4650459 0x244248dc1d903a6) (w 0x1d7c42e87050332 0x137c2f78557111e 0x11fc241851c90bb 0x246c3b5885d1223))) (q (q (w 0x217423786d490bb 0x130c279876e9237 0x8a43b4837b0d2e 0xb6c147816b0c3e) (w 0x16642ee8911055a 0x1ce426f85ef0bd6 0x217436a82131236 0x1a5e05b859089e7)) (q (w 0x1b54279846d0ed5 0x3042c844f390ba 0x1a1433286b9123a 0x5a40ad81650c86) (w 0x8bc11681c30382 0x13cc26281d303b2 0x13ce2b5857c8183 0x15ae2c880cb1241)))) (q (q (q (w 0x1d5429685290ab1 0x31c2b545598182 0x15ae09186b50366 0xfb61f6815d0cc9) (w 0x7042b586430d42 0x15ae06087550386 0x146c1fc88510771 0x1d1c17f847f0906)) (q (w 0x1ce4447875f0d36 0x74c2b5822d08ce 0x3043aa855903b2 0x9c40aa86428ad7) (w 0x107434282d109c6 0x15ac3b5851d0a36 0x120c06087550ab2 0x3060ee81d908fe))) (q (q (w 0x11b40ec81d31225 0x15ae0b486a88ab3 0x1f540e184170eaa 0x30441a87728387) (w 0x1b540cc85590ed6 0x70e447875f0386 0x1a6e0cc87c504b1 0x179445981671141)) (q (w 0x190c34d86d509be 0x1d7c0e180d701ea 0x3043b982b7111e 0x224a0e1c5590ed6) (w 0x187c11486d50332 0x179445981590ed2 0x1dcc15b888f0ebe 0x15643b584df0182))))) (q (q (q (q (w 0x156426f876a8d37 0x70c0e086d511fe 0x223c3af869b0d0a 0x6ea0e1c0c10ee6) (w 0xa64437469b80aa 0x1aa623e8483051e 0x1f1626c87ef0ddd 0x15643b581c30e0a)) (q (w 0x84c43282da8387 0x1fbe2ac876b1162 0x5ec0dd84670d59 0x22943fb86d5045a) (w 0x15e416d8167051e 0x137c2f785e50b32 0x99415687ef0c86 0x1dac10981d903a6))) (q (q (w 0x1ab606087730ab2 0x21ac1cb8077012d 0x1ce433287550c3e 0x5740b48167051e) (w 0x16643c482db088a 0x164426f85ef0bca 0x3cc08180fd0c86 0x97c15682d5028e)) (q (w 0x7740ec86ad01ae 0x1dac447875f0426 0x70c3a380c10ab2 0xffc21c875483bb) (w 0xeee06b83bb07f2 0xab416d828f0d49 0x131410983bb04ce 0x74c0e0822d098e)))) (q (q (q (w 0x1e242f7859903b2 0x1d1c0ee84df0bca 0x1dcc2ac876b0386 0x15643b586b50182) (w 0x137c45285e483bb 0x7641178093045a 0x1dcc2ac876b03a6 0x1c1415b82138182)) (q (w 0x11a4060877303ba 0x131647f84de8777 0x77438283bb0daa 0x15643b5888f0ebe) (w 0x1c120eec0c10ee6 0x1b5426f88ff102a 0x15643b5888f0ebe 0x7760ee80c10ee6))) (q (q (w 0x241c38243bb88d2 0x24c15682b7068e 0xeec3b4822f0426 0x137c2f285eb0bba) (w 0x15643b581d903a6 0x70c3a380c10ee6 0x6b2049c1dd0382 0x260a060c03d037a)) (q (w 0x9740d741bd8096 0x105445b88870b8e 0xe8c049888f03b2 0x10a407d85f68383) (w 0x6bc18c88c1078e 0x76423f8483037a 0xe8c4478093067e 0x17920d7c1c10eaa))))))))) (q (q (q (q (q (q (q (q (w 0x24c0ca84df0b9e 0x6542e741bd85fe 0x223c3af82ff0126 0x1ce40d78747128e) (w 0x1d7c0de8738835f 0x1f6c38241bd911e 0x17bc2ab8093032a 0x6bc3b984df0f8a)) (q (w 0xcba0d7c1bd0e8e 0x8ac1cc80c105e2 0x6b402581d3045a 0x223c04981d9035e) (w 0xc62049c093037e 0x127c316404b8096 0x24c2ac876a8183 0x161c10e87e28127))) (q (q (w 0x6f626d86ee835f 0x11fc241841d0a35 0x7061fc8382837f 0x70e1bd83ff0865) (w 0x1da20e9c46d0da9 0x13c2b541dd88ca 0x6642db87f501ae 0x1acc478874705fe)) (q (w 0x5a432184590ebe 0x56c34281d30e72 0x774235816b0c3e 0x8ae42a81ac8427) (w 0x6c40ec80f30f46 0x51c090422f83a6 0xfe40278523013a 0x11fc24182130fea)))) (q (q (q (w 0x12ec19c839d0126 0xbfc19f842f03ba 0x5ac30f88f10e8e 0x66423587390d66) (w 0x56c342822f0e0a 0x1d7c0e981690c86 0x218434b409388b2 0x190c07a891d023a)) (q (w 0x1a140b5861f02d2 0x84e0b2866502b6 0x126c2ad88c50bad 0x74c10e84590ebe) (w 0xffc235873903ba 0x24c3b982130e8e 0x24c48587548127 0x6fe29681be8427))) (q (q (w 0x384117c6a30f51 0x105c08387cc84bb 0xbac19382ff0e8e 0x6640bd87050882) (w 0x16cc41c81bb032a 0x11f430185fd0af2 0x6f219cc0550902 0x74c0d884590d7a)) (q (w 0xab415b870503b2 0x24243b783390f1a 0x1dcc0e981dd043a 0x1d540aa8685037e) (w 0x1ce422c875f0126 0x1f7c41e433988d6 0x1be42c8434785fe 0x168c30f891d035a))))) (q (q (q (q (w 0x3cc0908861009e 0x1c141a384090d0a 0x11dc0ec82ff057a 0x7663af81b10e3e) (w 0xaf60d88199075d 0x484430870f0b21 0xaf438280fb036e 0x12ec41e86030af2)) (q (w 0x11ac0e981dd043a 0xce432184590ebe 0xcfc0e082130ee6 0x1ce20e0c45908d6) (w 0x116410e846b03b2 0x24243b781c10e8e 0x24c3aa83390c86 0x7740e982130ee6))) (q (q (w 0x6fc0aa86848127 0x6fe3b981690eaa 0x164c2c386c10fe1 0x87435481c185b6) (w 0x9dc38286d50dde 0x6fc321827104f2 0x1dcc28e82ad03ba 0x24c270847f0906)) (q (w 0x74e4be86c0837f 0x190c0b483ed0ea9 0x1e342b9883883b3 0x84e10e82b70332) (w 0xaf63c687ab05b5 0x84c382826d0379 0x1d7c321846b0e72 0x1dbc23686d508b2)))) (q (q (q (w 0x6fc04981dd03b2 0x1160228318837b 0x11943b4821d0381 0x1b5437782b70d52) (w 0x9c413c82770e0a 0x24c27081bf037a 0x1a841f387548127 0xb6a0dec0930ed6)) (q (w 0x37c2a741bf843a 0x9a43c140d981b2 0x41c20b87d481bf 0x137c28785e48383) (w 0x776015812283b3 0x84e13281950895 0x208a19cc7971079 0x1dac35081bd02ca))) (q (q (w 0x158405940938126 0x22f40da40b38a82 0xd741ac84c0837b 0xd6620e860a867f) (w 0x195c336869d0c99 0xe66135826286bb 0xe76324826b0e15 0x8f21d7c2310731)) (q (w 0x13214ac17d052a 0x140c220404d810a 0x10e02181ac8777 0xfb60bb817504bd) (w 0x77a23bc0e30779 0x24c40141df8126 0x11fe04987f288fb 0xb120f4c09303d1)))))) (q (q (q (q (q (w 0x24c3f242c58126 0x120e04987ea8903 0x1b8a263c0930b35 0x24c007450f8126) (w 0x560498014801f 0x123a00cc0930031 0x24c479448f8126 0x153e04988be8a83)) (q (w 0x23ea2acc0930e4d 0x24c2fc45618126 0x129c10a84c28127 0x3ac2d74215897a) (w 0x111606b8444897b 0x19b22b5c00f0cb5 0x15ce32b864d0f4a 0x1c04118826b0491))) (q (q (w 0x166e10e84c28b23 0x16ba159c2b30afd 0x1584007857f8032 0x15aa2d1c391070a) (w 0x4722b5c019002a 0x642d545b381ae 0xb3c25645cf801e 0x17e616781de895b)) (q (w 0x3c4046894f029d 0x3c00a857e811b 0x5dc0b9824a8aff 0x187e0cb814e8c17) (w 0x1482321c2cf1275 0x6841cc4665859e 0xb2416181de8733 0x6400a801a8d0b)))) (q (q (q (w 0x3342fd4697801e 0xe6234ec629017a 0x10ac31b43998462 0x542e746a18846) (w 0x1a8e156814e8b9f 0x1a9607e81030c71 0x1aa6208841b0ad5 0x1526342854903bd)) (q (w 0x12fa109c2ad0425 0x79c26144a38946 0x1ab6079811c83cf 0x1ace08180fd0e51) (w 0x6a35ac16f0069 0x12942d746bd81fa 0x20aa252c0f701da 0x1ca236ac2490902))) (q (q (w 0x1a62371c0eb01e2 0x1c92377c38d0726 0x24d237cc1df0fda 0x106c34c45538aa6) (w 0x1c7e21186988e0b 0x17c2392c2a710cd 0x11f4127472781d6 0x6140ef40c38186)) (q (w 0x1ce6124824f0466 0x66e24f819b088d 0x6224fc4870b61 0x148a2d8c3dd07d6) (w 0x106434c4747896a 0x10ac38f4755881e 0x1d5c48587788e3f 0x1da607585c08ebf))))) (q (q (q (q (w 0x12f210bc2170945 0x65c29144a381e2 0x3c43934197829e 0x3c407585bc897b) (w 0x1dae42782e48e4f 0xd7e17f835b06bd 0x1a623b7c3ff068d 0xb2413347738716)) (q (w 0x1eae07682628f47 0x2042159c2af0565 0x247a3e2c4b1059e 0xdbc39047df8576) (w 0x156a28ec4e50a3a 0x22c0ef47218bba 0x1ac635882568117 0x6400780150b59))) (q (q (w 0x1f9620d89528fc7 0x24b23f5c2231075 0x19823f6c1b50d0a 0xb1c2fc47ef82ba) (w 0x155617f85548bf3 0x247a3f8c4b71021 0x1fc22c4c6c10b12 0x6943d147f18a3a)) (q (w 0xb7425082be8f47 0x127406042bf86ee 0x3cc30f88168183 0x8c434742dd859a) (w 0x128607984bc893b 0x1be202cc00500b1 0x237439c44bd88fa 0x236008808c8c3f)))) (q (q (q (w 0x30223cc479093d 0x182c24140c188f6 0x1a3e30586d4893f 0x123a046c33d0119) (w 0x1ed4223448f858e 0x1b5624d885a888f 0x99a37cc46b0e81 0x10443824739899a)) (q (w 0x1a1443e85488e0b 0x94c46984488a93 0x4a6094814a8f6b 0x1fce0b281690c51) (w 0x1992401c1990fe9 0x1c7e35d84bd0e3e 0x1d1e21582cf0e8d 0x14822ddc8d50b75))) (q (q (w 0x120430f48158402 0x20861d388208c3f 0x1982411c3f30cb9 0x20ee0ae883587e6) (w 0x18a2427c3e70eb1 0x216e0b2885187e6 0x194242ec8cb0421 0x5d4131486587e6)) (q (w 0x136437b486782ee 0x21f60d281de90df 0x14d629a85270eb9 0x106c443c089029d) (w 0x124417a8440911f 0x228626c86e89127 0x77a452c3df118d 0xfbc34b48b38402))))))) (q (q (q (q (q (q (w 0x5a433048b787be 0xfbc2b548bd87e6 0xf3e20283ce917f 0x1ba245ec15d1179) (w 0x6417148c182d2 0xbe417a8343002a 0x231e1f3853c918b 0x2465c3f30ca9)) (q (w 0x612882df02fa 0x19b216fc4af1189 0x10ac2d448d387e6 0x22fe1ef88be91ab) (w 0xae017802b012d 0x25a017c0050165 0x136439440b3810a 0x6ec2c1823c91bb))) (q (q (w 0x48408e804f015e 0x23c605d85c08b07 0x1102097c12f0519 0xe9426a428d8762) (w 0x394070862a8763 0xb1c166823891e7 0x15d60cc8574858f 0xab412a48fb85fe)) (q (w 0x22761f7889c920f 0x18da256c42b0959 0x154a488c3df07de 0x11522a9c19905fe) (w 0x69e25981a70626 0xb9a189c3f90f01 0x1e0436649138686 0x246e11180248f03)))) (q (q (q (w 0x57c320491f839a 0x12b424749298cc6 0x92247c4e512b6 0xe3c111809b03ea) (w 0x193445d8481011e 0x5ac32a8865116e 0xfcc278815b02ca 0x247c0ef44ad87de)) (q (w 0xa341c78089031a 0x219445b864d1176 0x56c0b2816b0caa 0x21b446684c9099a) (w 0xfcc1f784d9095a 0x1a02256c48d09e2 0x1aac247892b82a6 0xfcc48886611142))) (q (q (w 0x88c0ef448f895a 0x186c1c7891e8447 0x54c340808f02c2 0x244433088a10902) (w 0x12b435583f307de 0x186c1c7891a925b 0x20cc340808f02c2 0x137c0ef85e50f2e)) (q (w 0x1364374828d031a 0xfcc1f789110cc2 0x21b446684c9099a 0x1aac247875d125a) (w 0x2432246c48d095a 0x240c08d448f82ca 0x2241ba806f005a 0x10cc326865d0c52))))) (q (q (q (q (w 0xfcc45d88b70386 0x12b6037832e8867 0x199624084b50cc9 0x1ac2436c1651279) (w 0x123443646b18332 0x59426c88ca919b 0x15f41bd81e69207 0x12a400f854700b2)) (q (w 0x6643988181036a 0x7ec3e282af0cc6 0x194432681df0ae6 0xa94150866d0c52) (w 0x5940ad890307e6 0x155c0b4800502d6 0xb6c2f287890af2 0x1cb414785ef0b32))) (q (q (w 0x87426f85eb0bba 0x1e8c19c866283cf 0x195c240823101e6 0x240c1f986510c9a) (w 0x79c4c883ff0bca 0x87426f85ef0b32 0xa3c0ad8165121a 0x5a40b28851119a)) (q (w 0x8b4101881483cf 0xce60b2865283f7 0x7ec2cd83750049 0x1e9c21584850926) (w 0x22ec336864d0112 0x13c41f983ef116e 0x123c0ad816502d6 0x123426f85eb0bba)))) (q (q (q (w 0x10ca012c8cd03ce 0x56c0b5816902ca 0x17942f687890b86 0x233401283ff09be) (w 0x1994450402589e2 0x19840a986810856 0x1aac3ae83f31222 0x9445041e7804a)) (q (w 0x18fc079866e83f7 0x1c0415d815d0d02 0x1204458899105b6 0x79c14786ab03f6) (w 0x1b442468757043a 0x79e0128835004a 0x12643f0842b1255 0x8742f585dd097e))) (q (q (w 0x12343ab86d109be 0x198448887a7090a 0x940f3875d07e6 0x10ce24d86b083f7) (w 0x38412b8693077d 0x142449743bf8876 0x121425f8499077e 0x17943c485ef0aae)) (q (w 0x1d4426f85eb0bba 0x120a1dfc0e10866 0x10ce065826b01e6 0x1cd417883070959) (w 0x186c1e7862d06f2 0xa6c14881610272 0x17bc2f3859905b6 0xdd41ab87530e2e)))))) (q (q (q (q (q (w 0x166c444875109be 0x18fc32c821d042e 0x121410e82b7077e 0x85e06585908273) (w 0x85c148c15d0c7d 0x3ac0a741398272 0xcec30d871d011e 0x584027868107f2)) (q (w 0x6ec41987a9034e 0x23fc2bc87970ea2 0x137c35585ef0bca 0x15e40de408f8522) (w 0x1a042f786850d4a 0x85c31f80dd09be 0x77c041808f0e02 0xa340bd818d0322))) (q (q (w 0x141426484cd09d2 0x1ba41f789110272 0x79c355813709b2 0x12343ab821d03f6) (w 0x9441a80250da2 0x23e02d8118804b 0xef209cc087123d 0x14417640d981b2)) (q (w 0x69e1bd87f90646 0x85425381c704e9 0x16742e981a705fe 0x78c23d85450af6) (w 0x17b42d3872306f6 0x69e26f85eb0bba 0x5ec220843b08e9 0x130c0dd82eb090a)))) (q (q (q (w 0xc7c10f805310ee 0xffc29388d2837b 0xbfc22b8662838f 0x137c2f287890772) (w 0x16b20f1c16507e6 0x78c41141e780ca 0x59449e846702ca 0x7b43a3822c83c7)) (q (w 0xe24037809d012e 0x22ec326865d0112 0x13940e483f3116e 0x13c40f184bb0a7a) (w 0x170c217802509ba 0x5940ad84df0bda 0x5a442d41e382d6 0x5a40f1885083f7))) (q (q (w 0x65440941e382ca 0x198c21d84550a46 0x195c17d83b705fe 0x12641a488170646) (w 0x199c192859b034e 0x17bc2ab86530c9a 0x17ac2ee85ed0b4e 0xff41ff83f909be)) (q (w 0x139427883f307f6 0x78c21881c70a7a 0x9426e815b02ca 0x12a402c41a7885e) (w 0x198c0c087310332 0xcec1838657003a 0x22dc4208817011a 0x874192878b0932))))) (q (q (q (q (w 0x1934333865d0c0e 0x15e42ab86530ca2 0x17742f287890bde 0xfcc27284df0bd6) (w 0x13740e3853d034e 0x56c0b4842f004a 0x10c41fc816b02ca 0x5a40b2885103c6)) (q (w 0x16600a82e6803b 0x258a0d3c0c911e1 0x195c303864d01e6 0x78e234801c838f) (w 0x8561cf82ff0ec1 0x85210fc45d0cc5 0x78c26f801d08ba 0x137c2f685c30392))) (q (q (w 0xfcc237865c8393 0x7260e4801d02ca 0x15c2ae8477000d 0x60419183290042) (w 0x87a003c00505fe 0x1e242d3800707e6 0x5ac26f85e50bda 0x43c00e81b102ca)) (q (w 0x71a003c1c90862 0x5940b587af07e6 0x6c400384d90f82 0x1e0e48401003a) (w 0x208c03882731195 0x7426c81650f5e 0xb9a003c1fb000e 0x131429a401d801e)))) (q (q (q (w 0x1d4401286d10e02 0x2282010c3e7000e 0x1aac2194057800e 0x1c600380250a4e) (w 0x1c40c0c8bd0c7d 0x137c2f282210d02 0x15c00380250a6a 0x11d4010c3e70042)) (q (w 0x126c198407189ba 0x1c1f386d0838f 0xb74016827c8393 0x10ac044806f0712) (w 0x54c0b086810c36 0xd94400402d89ba 0xc242c3832f06c6 0x6d431c856f00c2))) (q (q (w 0x133c146817b0322 0x85c438819909a6 0x198410e853d005a 0x244427f850109ee) (w 0x18fc178878b07e6 0x940e4807109ba 0x20ec00380210eae 0x40c1334021800e)) (q (w 0x861f38020805b 0x84038c3e70ea1 0xd6c4a34021800e 0x78e06985fa8393) (w 0x244210ac2f90c71 0x71c3ae421f8e8e 0x1f2c0a98681043e 0x198426684df0bca)))))))) (q (q (q (q (q (q (q (w 0x1d5c1f9824b0c3e 0x62406582730e6a 0x18fc374846f08d2 0x1c01084d90d56) (w 0x1c41d402187ce 0x1c038802107ce 0x1c610e869a8043 0xb9a016c1a90059)) (q (w 0x135440f820501ee 0x8c413584f90902 0x10ec3808217093a 0x8d410a42178d56) (w 0x6341468441011a 0x1a843a3879d03be 0x14f4257869f0d02 0x13fc28084f708ae))) (q (q (w 0x85c1f983ef1222 0x1aac010843b09ba 0x17bc2ab8057004a 0x1c0c0800709be) (w 0x212a003c02108ba 0xf9c00340218322 0x9615b8588800f 0x48a02bc76f0c89)) (q (w 0x1943b44181809e 0x24740d38123023a 0x8560ae8668834f 0x824229836b096d) (w 0x148426587390796 0xfe428842098a3e 0x85e13287cd055a 0x87e3ad85370eed)))) (q (q (q (w 0x1d92110c4db0db5 0x161c360827d88b2 0x14a4475428d8b26 0x5dc0bc84d48523) (w 0x59c0aa860882f3 0xb7620988c88537 0x10ec22a817510f9 0xd8400a831882eb)) (q (w 0xc8e209895e860f 0xcc6084810105c5 0xd2611886b304cd 0x1ac30480eb0c19) (w 0x3ac0f3406f80de 0x2484037867d0c2e 0xa12037c123023a 0xf0a0f3c3d507d2))) (q (q (w 0x52a1abc2e505ce 0xb4c0998343084e 0x73c155894907be 0xd3c17181db03aa) (w 0x135c2d7413381ea 0x19ec09982a706b7 0x6f2099c5e302b6 0x1ebc12441bd86fe)) (q (w 0xa9e11d828f053a 0xaf21bfc9250ab5 0x136c32d439f843a 0xefe26d86be876f) (w 0x5cc0bb81cf048d 0x1afc1db824783b6 0x44c36043cf8b9a 0x5c1e74113856e))))) (q (q (q (q (w 0x5e21e7c013001a 0x136c35f84e50746 0x4c1e782770cb6 0x1eca0bcc017001a) (w 0x3400b85f104e2 0x5c2f880fb0026 0x91a1e7c013001a 0x13c426d869504ee)) (q (w 0x5dc13b8858848f 0x1c842c543fb82e6 0x17cc360821d0936 0x5c23684590b56) (w 0x1adc15b8013001a 0x1b0c48488f70d56 0x5c00680130b5a 0xc8422543fd879e))) (q (q (w 0x150c2e585dd0372 0x126c0cc86c10b16 0x1adc10e84590be6 0x16ac1e786c3056e) (w 0x5c009800d04f2 0x91c35f83fd08ca 0x5c23585ad02f2 0xb520bcc013001a)) (q (w 0x9c41f688670942 0x4c00680170be2 0x1aea123c1db03aa 0x11b435d42d588ca) (w 0xc840e985aa8643 0x4c2838247056e 0xb5435b8017001a 0xa6416d41d38d76)))) (q (q (q (w 0x1afc18985a8848f 0xbfc2258499048e 0x16e42c9846b0b5a 0x162c2c685870b96) (w 0x16f40bc86a70d82 0x1aec1fd865b03a6 0x3400b821d0332 0x5e616a86b70026)) (q (w 0xefc189c5250fe1 0xb540ea8179055a 0x196c0e985bd0886 0x5c31786bb07f6) (w 0x1a420bcc013001a 0x5e635d817908da 0x17c41df82710b99 0x196c0e985bd02f2))) (q (q (w 0x3400986bb07f6 0x1aba0bcc62f002e 0x5e635d817908b2 0x74e00384d70d7d) (w 0x5e20eac28b0815 0x245c1e341d383a6 0xa2e1d180fb0d92 0x1aac1f383e90555)) (q (w 0x21c4126826b0266 0x136434a80cb10b2 0x5cc0bb81cf0746 0x3400b85e303b6) (w 0x124422041338026 0x5e40e9813282e7 0xd8418c41338c5e 0x14844a0853e82ef)))))) (q (q (q (q (q (w 0x73e0b4813282f3 0x1aaa0e9c4d70e51 0x6a0e7c1cf07d2 0x5c09981cf02ba) (w 0x152200bc013001a 0x3d43e441cf820e 0xb5600b835683b7 0x1ea4301855711a1)) (q (w 0xf1c06b80fb0be2 0x16f433d8155115e 0xb541fc8415082e 0xcd419d82e50682) (w 0xf1a16ac01705ce 0x1e6400b82e705ca 0x18dc0b4815b115e 0xcd419d834105aa))) (q (q (w 0x17ca16ac3b5002e 0x11ac46e432188b2 0xcd419d83410fc6 0x136c2d74357802e) (w 0x1c1ad43bf87ce 0x1a621e7c72906b7 0xd043f184d708d6 0xfee00b83350676)) (q (w 0x238c2fd815f0c6d 0x16bc1d9887107ce 0xd0417382e307f6 0x196c00b83350676) (w 0x75c3dc435786ae 0x242c26a890509de 0x17c413682311332 0x16ac17484430aa6)))) (q (q (q (w 0x17ec23683e70642 0xd5c17182e710e2 0xcd419d82d51186 0x5d21fdc0170682) (w 0x5a431b43fd910a 0xb8c43885fb07f6 0xd0419a833b05ce 0xede1db83fb802e)) (q (w 0xefe1fd83bf0cb5 0x230c2de876f0641 0xcec1df863705aa 0xd5c00b8341066a) (w 0xd5e0b485fa8643 0xc4c0eb82390606 0x1164196842d058e 0x16bc272852509aa))) (q (q (w 0xefc31b8321076e 0xb9c17484bb07f6 0xd0419a833b05aa 0xb5446183cf002e) (w 0x5c1a0833b066a 0x23620d808c8473 0x25e2163c41312f1 0xf6400c42e9881a)) (q (w 0xc8621d830f09aa 0x8440e845712dd 0xd0621d87130322 0xede12084fd0881) (w 0xa2647a83a70511 0x77c0ba84b31149 0x231a1dfc6bb09d2 0x10f44528505095e))))) (q (q (q (q (w 0x1ca40d4845508ae 0x64421d83bf103e 0x62413f8241031a 0x1aec342834884ff) (w 0xec627583b08693 0x1c1dfc4d70c91 0xfee06483b2879f 0x178a1ccc0f70731)) (q (w 0x178a205c0ed01ee 0x178a20bc06500b6 0xeca216c05f00d2 0x10f61278431887e) (w 0x10fe1d389210b79 0x35c39384030b6d 0x64421f88068807 0x10fe37b87b704ee))) (q (q (w 0x10c2229c82f0eb9 0x11643b344778746 0x120e0b4864a88f7 0x192c229877d087e) (w 0x20b221fc77d087e 0x192c0ae866d07e6 0x27c1b38094891b 0x129e26d8804891f)) (q (w 0x12b606480290245 0x100e3a784030fa1 0x12de0cc87f5094d 0x12dc386871b0861) (w 0xbfc201811f009e 0x11643b386c30df2 0x12de3a786dd095a 0xda429d83d11139)))) (q (q (q (w 0xe8c1e387d508ca 0xa5c2c144f78742 0x100c062821d0cda 0x119437c84b70ef2) (w 0x13dc22c876702f6 0x138c21786dd095a 0xe417f80e88807 0xe611e80a10892)) (q (w 0xa6414b88d30efd 0x141426584308143 0x8f405784db0efe 0x7cc0f780a102f6) (w 0x6d2050c23b0326 0x11943bc80af843a 0x66405085850a86 0x1b740bd84590ece))) (q (q (w 0x66401c86f88143 0xa5c46940398dba 0x20a4159854d0072 0x161c3e5825304ae) (w 0x6d42b8856f0f86 0x1dc43bc853b043a 0xe636e8199021e 0x10bc01c84bb094d)) (q (w 0x64c0f080a108f6 0x9c4386823b02f6 0x23ec23d40398806 0x1b7437c811b01ae) (w 0xe8c3a782710e1a 0xa401980c90766 0x1d72019c4030072 0xce416803307ce))))))) (q (q (q (q (q (q (w 0x123201cc21d048d 0x10fc236877d0066 0x57433640338efa 0xcc325886f01a2) (w 0xf6c1f283068143 0x13643db40e98872 0x28623b80330142 0xf1c1e883691189)) (q (w 0x1dfa0c9c3a30e56 0xdbc1e441ef89ae 0xf8400741f386d6 0xc3c422423d87e2) (w 0x28c0538140848f 0x4d61ea8134814f 0x7ba12bc3a711d1 0xcc050874f000e))) (q (q (w 0x2861a282ec8067 0x23120f7c40d0729 0xbcc1fd42ed8842 0xf56138811c868b) (w 0x100e2e6890b0eb5 0x100c3ae89090efd 0x6642dd83c0887f 0xbfc07284090db6)) (q (w 0x7760ee83b281cb 0xf062fe85c9038d 0x48402d81610c49 0x16bc25280c50cd6) (w 0x112648480c90176 0x2424217821f09c5 0x87414682da843f 0xfa410f86db0c2a)))) (q (q (q (w 0x10bc21f82b708da 0x54c345421f9212 0xfa433586ad051b 0x242410f870b0892) (w 0x3ec33c828a843f 0x2a42188858887f 0x21c408e892105c6 0xe9c49082e68893)) (q (w 0x1c540ee44498892 0x1bd42b28449095a 0x77648486bf043e 0x3a10fc0ef078d) (w 0xf0c1ef854f060a 0xaf2224c3a307de 0x5843084477856e 0xf941ed856b071a))) (q (q (w 0x87423b86f70f9e 0x15aa23dc4590dd6 0x1aa421c838b07b6 0x138423d86f107ca) (w 0x13743cf86550e32 0x1bd408787d707d2 0x13cc0c1447b87ce 0x7c0f288f90526)) (q (w 0x17d40dc81b509ea 0x17842ec85570af2 0x7960cc821d0b36 0x60c2b4819b0395) (w 0x1f2c0dc81b5003e 0x8742f085d70af2 0xe342b5401f8332 0xb5c36041838726))))) (q (q (q (q (w 0x14c0dc856f0b0e 0x11ac37281830c22 0x7c19280c1079a 0x87437686e10526) (w 0x256200fc3750332 0xc9415686750932 0x165c2f082db02b2 0x14c0dc85430af2)) (q (w 0xf740c140c1843a 0x11ac37280c10c22 0x122400f84770dee 0x1bb41ba81e5090e) (w 0x11643758199043a 0x106436a86f6803f 0xfe43c8856b056a 0x7c21c83eb07ba))) (q (q (w 0x1b7c22c86eb0332 0xb6c00fc7190606 0x1b1410e85870b26 0x30623286f1130a) (w 0x1e3c22683110659 0x10541e283c90996 0x203c12c86e701ae 0x1b140cc82b50182)) (q (w 0x1bac18186df130a 0x306235846508b2 0x242c060847b0ce9 0x1bdc00f84768183) (w 0x2614362821d0182 0x116437583030dbe 0x1bd200fc4650de2 0x7e00f80c187ce)))) (q (q (q (w 0x233c0c1c46d0d89 0xadc3c686030aae 0x14b437b85370de2 0xf043c6419b803e) (w 0x9940798674836b 0x6540da82ad0576 0xae41588478836b 0x12fc3c6850b06ee)) (q (w 0x172c2eb85ff064a 0x1bec0da844b0f96 0x1b9424d84430dc2 0x10fc37341b5843a) (w 0x11ac23686c5036a 0x110c0cd86df0fae 0x1bdc29b86f1021e 0x7c29986f50a5a))) (q (q (w 0x66e1f5856a803f 0x7c0dac4590dd5 0x2461078090803f 0x104c0e5c3e50ad5) (w 0x3e4077865a83cb 0xa4e23286f0841f 0x1b92158c15f0ca9 0x59432a42b988d6)) (q (w 0xdde10e85d085af 0xb5e16b83f30de9 0x30616b80c10dd1 0xb1c1e181770871) (w 0xc8c0cd41778826 0x57432a419b87ba 0x66c0b3861085af 0x66e00f863305ae)))))) (q (q (q (q (q (w 0x15ac18884e110a5 0x7bc188c3c50792 0x19d408383eb0872 0xdd40ae865502aa) (w 0x1a54012883f0dbe 0x12ec388801f0c66 0x7be362821d0dd6 0xfac21c83cd0621)) (q (w 0x121c1ba81d5020e 0x12fc260833f0dbe 0x1a542ff85dd119e 0x30421786ed0dc2) (w 0x1bac25d8711076a 0x19d40f786c5043a 0xf241f5847e83ab 0xab415b86df020e))) (q (q (w 0x180c2ab81d483df 0x19d437581ef0f1a 0x55400f863305ae 0x1bd20eac01f0c66) (w 0x109c17641ef89ae 0x9761ff825c85db 0x1352188c1370f5d 0x28c05283c507ae)) (q (w 0x64c05484d4814b 0xe8c05283b307a6 0x22fc0f740a58876 0x91c1ed81ca8153) (w 0x2c05241938746 0x24044b88318814b 0x2a64b080a88397 0xfea048c3710121)))) (q (q (q (w 0x83e10782f90746 0xd941b0878f0f0d 0xc8e07a83948633 0xe0a19fc5f90299) (w 0x1e321b8c33d081a 0x13c406043838f2e 0xa4620a8290872b 0x227a035c06b1229)) (q (w 0x98a1e0c4ab084a 0x7ba1e1c2370202 0xf9c0f74395872a 0xf3617c883083df) (w 0x2a610783a30151 0x83c1da815b0f41 0x2a4379801f0dd2 0x1e7c01281b487af))) (q (q (w 0x14ec18184e30dbe 0x1f541fc84f10de2 0xf5c283801f041e 0x119405486f30182) (w 0x2302054c0a90de6 0x6d605486330336 0x13c40da81930a75 0x7520c9c0c10a0e)) (q (w 0x6d429d86f108da 0x64c28380c109e2 0x64c20681e48327 0x30427885070a76) (w 0x28c17240c1836a 0x28e4bb89810faa 0xac2060c4650181 0x18cc26b86f507e6))))) (q (q (q (w 0x1ba406086f30152 0x30606086f303de 0x66a0c9c4eb0659 0x18cc37988c10a5a) (w 0x2a606086f70152 0x1922060c20d0971 0x22ca0cdc6db04f2 0x191a0dac28103d6)) (q (w 0x99a0eac63d079e 0x8e42e041e5841a 0x137a106c19103df 0x13ba107c055129a) (w 0xa1c24a8491058a 0xbdc0b94287866e 0x18120b9c191001e 0x167a158c631037a))) (q (q (w 0x22a401180a101b2 0x15e43c485a70d36 0x137c2f785e50bda 0x1daa06cc21d041e) (w 0x8c424e826b0f56 0xf5e0aa868885ef 0x10fe22c83fb8c8e 0x18f43a5820f0e65)) (w 0x3f4172444d8d9e 0x63434282670092 0x23cc2310322 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(2,548888),(3,16979533911),(7,119860593524869),(10,119860593524871),(11,163),(12,119860593524883),(13,702641815212294172),(14,65894242622850079749456006),(15,1121520014354227252),(16,129757540163717),(18,4685981958111276490793),(21,936857034120347781),(22,8523251546600273862791),(23,1033125766064871882756),(24,846777897163571333),(25,17047003262),(28,11806479219254102499369),(33,1035923583082487951),(34,1035941177416278159),(37,1035941177416278183),(38,59847953106111429574983815),(43,594257162724064806676216750104),(44,65894242622850079749456004),(53,7785431311701242953865),(55,6789090951236795219984),(56,10920981438528873594905),(63,8892253978219175354504),(69,6862963503626974257287),(70,8301967165713808564359),(71,6789090952341408063623),(72,131402243891334),(73,1013429776952729733),(80,178126320082948),(81,999917325649092740),(82,1040451924875559059),(83,846763051743076492),(84,118209580564532),(85,116010960257179),(86,968373436358566035),(87,1333127614860410916),(88,1153054010859307153),(89,7674561686727914750087),(90,5679758047641222033877368202919940),(96,1144046262788145343),(97,55617266207344130883035289),(108,299615644871528409885370032153),(109,170427993546777),(110,69824827088921),(111,855784546662424726),(114,41874089626512513956416921353924829215),(116,9445768917363543572679),(133,963857191877664901),(134,963870386419851397),(137,572017632728244265),(148,8191340761509711290518),(151,5071142200200959281524266887250066),(153,1335320),(154,102265185853586),(156,72845455396146612872118417),(158,6198822165229935296552),(182,1720497661725778023),(183,138554573168781),(184,1121500773102297223),(185,9335070434673412186245),(186,8781690619463804051628),(187,77379738971038301327843528),(188,77078171666487937311948990),(192,101165338624009),(193,136901277679656),(201,77380661375804228358594766),(203,631424986754742959875395149974),(205,9298280511169976664088),(206,10847144912193109417990),(211,8855265905133464199280),(213,1035927981531660455),(214,1035923583082487942),(215,1400681610680434729),(217,99517144965267),(218,105016045478050),(219,1035946125218201747),(222,61151141169391593414429231465720258577),(223,1441214007326769193),(224,123709488029855),(225,12987079847173117632585),(227,13208440776058034905161),(228,66526292525078),(229,77077507502626044510847176),(231,549710363957796167558068674705),(233,1116972980930379901),(234,136353804386328),(236,69827109306430),(237,1013428126947205273),(238,1121520014622662780),(239,102266259734690),(241,6678405983749633261592),(242,8818367923833254756502),(243,123707877187730),(244,105015844151461),(247,131951194325124),(248,100617462030469),(249,131406069620886),(253,16979787873),(258,828762948898250902),(260,633902377990552206066352316566),(262,1080963427445391494),(263,4464440867097980248089),(264,71937838568131166416920721),(265,886420685468218481171663208511),(266,136349911810073),(267,945851176566060885467527635054),(271,968389381894381715),(272,138549739823144),(273,8892168410377017901201),(277,8486331031906617188505),(279,572008833883758614),(284,80273342496881),(286,13825712261),(291,1040455223410835663),(299,13154820243),(302,4685909891718998056985),(314,37480722203628425615786028),(318,138555176222822),(319,5132063717806129992538476302762104),(322,981889732597473426),(323,9261332990826642858146),(324,1017916332270862483),(325,8486470657789723353222),(326,138549069316125),(328,77078356133924276428005582),(329,136901278171188),(330,1387137825308483604),(333,10604380185),(339,6789217068524472606781),(344,500950148459655933251004439846603320795160),(345,1819512527802261548),(348,136901277843508),(350,4685981958109129048112),(351,4685981949314176983088),(354,1148522920622260386),(355,1013428127752904839),(362,118207298977924),(363,98966515908633),(366,1013428127752904905),(367,1148549312122929349),(368,69521425950599287018160262),(369,887298196832829572),(370,896305396087570564),(371,950348591616016516),(372,1013430327111729287),(374,122609976516767),(379,7342628399585154056345),(382,1080987069898621072),(384,1148557009174143198),(385,140754199961753),(387,8486484173537817460935),(389,127008492937417),(390,968384434159394978),(392,86321931657268),(393,77078356174462170967818414),(395,963883583378350214),(396,9445881505704490705103),(397,1035945575462789254),(398,1035945575865442438),(400,571993285661201328016884719763),(401,999919528229200025),(402,1657386792661942313),(405,1396172513025007638),(406,77380661420845722727334094),(408,7932987261437885997188),(410,923326993851793540),(412,92369446510632),(413,932334193106534532),(415,77077212129509543949582478),(416,5111781308202699674036213438906501),(417,119860593524899),(418,115462211051653),(419,4685981958111276752969),(420,614073574520292050723610329208),(425,828761847507263621),(427,684627416702812257),(428,1148557008301383839),(429,657599221734514775),(430,440756830163169145189180882972),(431,3800421136337113104392),(440,1035951624051941576),(443,38387564232372776082063401),(447,279807698139001512914401493030),(448,900799097895395409),(449,1860056472676524094),(458,12080586804),(460,824258248953766023),(462,9297992278594801811480),(463,4685981958109129048105),(464,9371914347487110922366),(471,824258248752439446),(472,140202900938930),(475,75868433991948740660207772),(477,1139534963693559972),(479,138548666638360),(480,1148557009375387855),(481,968375087236694163),(486,14429618309),(487,83571004596248),(490,1121496922798080148),(491,136350046027801),(502,104465954168995),(509,136350046290040),(510,571988146840934169516193472684),(513,1148554806526181472),(515,108207052178234428816678950),(517,7896030706402270937174),(523,7895895594564756512854),(534,7895967656007152246870),(536,14094213268),(537,9371770247692936274073),(542,945859288190328980),(543,127004197453944),(546,1540314092601532489),(547,202867278143526),(548,1139532765945471138),(550,614082944396352316800686932036),(553,139646433230873),(559,8892344050210917433480),(569,188029844250711),(571,4685981958108994789424),(572,60150811849401582230978719),(574,851279847053607069),(576,1139514621721690274),(577,139648178307169),(581,544961945942654984),(583,932341889620869256),(587,1135039063399170220),(590,100617461899397),(591,9371774752393350267028),(592,716156463525953590),(593,9297875169613139968124),(596,1396163716931960851),(604,1144046262788145326),(606,77075699505508196780597405),(610,572023680042197033),(611,77075810226509984157679766),(616,1022418282630906004),(631,1144052860663316666),(647,77075810226508334890238102),(649,828761847507329157),(654,1153061709319626942),(672,6789217068525882196125),(673,3481897),(677,1823994134176776196),(680,7748447747163028619411),(681,3800421132487614603289),(682,38387195238940657974698025),(683,3547447),(684,631422264494694302494345109649),(685,13577312605487772540976),(687,138553498476640),(688,1013429776953188487),(689,3350805),(691,3547417),(694,3186983),(697,54709649410832983379918876),(698,3800421130838347161622),(699,138552827387990),(700,3547433),(703,1135026966690889852),(707,3383607),(711,631419243840446821342454792354),(716,3547457),(721,9298172442926567202940),(722,3481929),(723,3514697),(725,756685010740740136),(726,900800198816596040),(727,1134987379439861884),(728,123708883837075),(729,101165338624023),(730,3449175),(731,31133308234815862091358230),(735,6494042135699504857224),(737,3514721),(738,24181209932205710035435528),(739,122060220457095),(740,3449191),(741,3481959),(742,140204713124024),(743,981897982156013608),(746,11437553330685045162015),(750,3481969),(751,1153045214095081631),(753,963850593599782998),(756,1135007172124975158),(763,10604445793),(764,1148522919883980959),(765,684627416702812184),(773,101167217795220),(774,657604719426961424),(777,210015244632119),(795,1008926177124515936),(796,1008886589873487968),(801,9445881505701805940886),(807,1139523969113849880),(823,824258249356419222),(829,711649014467035166),(834,860288145685758111),(839,57732997103667068974366868),(843,981897982155915292),(844,1117012568181407864),(845,10920801280799883427865),(846,6678405983748827086872),(847,170430141227039),(849,999886538518151231),(850,8264965591174996852832),(854,828762947421675668),(856,495452587550908438),(857,9150409306713055330424),(858,623994324093648022934819766405),(860,101165338615944),(862,55314223014629288371585052),(864,1396172513494884393),(869,69824827285535),(881,9150301217023463555192),(887,9150598490336890331256),(893,8486403092793753395252),(898,9150598493085333971064),(903,7932928714642126086279),(906,950360688592978068),(911,42540468493656437207782447438632296568),(913,66525352976425),(914,9334881263145278742681),(916,1116972980930379896),(917,8523395679379461947524),(919,968375087236587655),(931,1148555357825917087),(938,9408956494009484279928),(943,9187559513781452013664),(951,4685981958111478079561),(953,74962293160180313788874872),(960,103370537031341646814044200),(961,855785096552554646),(962,77078171589914098054824056),(963,1148536116574019782),(964,3383639),(965,13490135187),(966,1720444884228038718),(967,1153061708313116883),(969,1396163717401862175),(970,1148536116573626521),(971,3383679),(972,689133764974657566),(973,115462211281029),(974,1148548761762881695),(975,833250051756556328),(978,1148518522441425049),(982,2629943),(983,84122639171612),(984,756688860037414952),(986,463909248687333414),(988,69520245219352135872135336),(989,103366442524819),(990,896315842521899142),(991,7933005284632488460420),(995,3088705),(997,3383655),(999,1153061707440586911),(1001,14094508180),(1002,14899929238),(1003,1121498015665127448),(1004,138548666081304),(1005,170432825581606),(1006,69824827088918),(1007,14093884491596093440031),(1008,1153061709319880926),(1010,9445746389467654250646),(1011,1144046262788145329),(1012,76774980719648479999344782),(1013,8892267488468435869832),(1014,49185168260547003370952711881441484836),(1015,123155772080153),(1017,10470228065),(1018,34155733401264832295256072),(1019,846777897297813668),(1021,828762948898234525),(1022,1121496924677243028),(1023,12101573072442572193860),(1025,279805582297348170387500113928),(1028,828761849185280148),(1029,1121499673590669476),(1030,1121500773102297238),(1031,1396163716931960863),(1032,1153061709319880894),(1036,138550679355445),(1037,7674638263315883761806),(1039,137454121574547),(1040,6567757048903082606739),(1042,7674534665130284777605),(1043,569509848836932697064733999257),(1044,170427993604127),(1045,76169374120719644240347284),(1046,139654889193525),(1048,14430011540),(1051,113260906135695),(1052,10920801280799883444249),(1054,1720444884228038750),(1057,6051239202691822452869),(1059,118210789040275),(1060,118210789040263),(1062,9445881521098324426911),(1063,139104864895072),(1066,101166278189191),(1067,6789226075723727536263),(1068,828761849185206425),(1070,7748333607848509722282904150597726),(1071,9372081014208897974367),(1072,101165338640517),(1073,846777897163571353),(1074,16979877916),(1075,101167352012950),(1076,1612345296145539113),(1077,846777897163235461),(1078,139104327958625),(1080,115461875736729),(1081,118210654806169),(1082,100617461989529),(1084,8523224525002509566087),(1085,8855256897381701705751),(1087,10604380257),(1088,1135011021691650204),(1089,828761849185075333),(1090,1076461478293684399),(1091,8191286718314182787217),(1092,13577375657532561612848),(1093,1148555358832025663),(1094,131951059410985),(1095,8301967182756440096913),(1096,792725353370058887),(1097,139103389196452),(1098,1135017067729715261),(1099,1720444882482872351),(1100,7674777890300112208007),(1101,1148536116574019785),(1105,9298163434072474353694),(1107,3473529),(1108,12101424440460527869977),(1109,7268863942938726662278),(1110,631425591586668718407550746814),(1111,981897982155882520),(1114,9298167939327006572692),(1116,8892262985418564313228),(1120,123157382332441),(1121,981902380337037398),(1122,14631420101),(1128,170432825581590),(1130,9408979025202767323295),(1131,8228216240753963761694),(1132,1148557009912430780),(1133,8855446076609772716231),(1134,1116972980930379829),(1135,1130504673687797908),(1136,1040449725516660871),(1137,99515802632220),(1138,8892267488467496321164),(1139,118210990350469),(1142,1148557009912176828),(1143,139654890217658),(1145,711652309847171095),(1146,99516138307731),(1148,170431214968879),(1149,3800421132487614603286),(1150,936845489248256133),(1152,140202431144134),(1155,170437120548886),(1156,139104932864184),(1157,140204444491960),(1158,139099495530524),(1159,999917328870596761),(1161,65894242622850078675615876),(1164,8486470663288422318214),(1166,828749752879423623),(1168,101165338624135),(1169,7674638263315883761800),(1171,6457112614357020278920),(1172,1035913686403563617),(1173,123155906297885),(1176,828761849185149061),(1180,137454457340082),(1183,14430052500),(1185,846776247694557317),(1186,846776247090618516),(1188,140202162249881),(1189,689133216293068933),(1192,1017926228882333860),(1198,3448953),(1200,118211594543254),(1202,1148557009912316094),(1203,14094540948),(1206,1148544913002610895),(1207,1135039063399170237),(1208,122060489285767),(1209,136905372737720),(1210,170978219360304),(1211,14899929286),(1212,122060220809351),(1213,2695489),(1215,999917328669073543),(1216,14899929223),(1219,1720444883154165815),(1220,8191322758109539254407),(1221,176477455179807),(1223,572019281995685926),(1225,1153061706366836926),(1226,123709488226502),(1227,140754199945369),(1228,140754199961781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543612,get4 s2543612 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543612 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c23dc4d70eed 0x1d2422b84590eea 0x225c36e447f88ae 0x1e5c16d821d0ce6) (w 0x137c2f785e50b32 0xab416282c907f6 0x7241fd4487839a 0x5c17b82fb08b2)) (q (w 0x8c4228826701ae 0xbe41dd83408393 0xccc0e480fd05ca 0x90c1208049062e) (w 0x10ec243825f04ce 0x117422c845b0462 0x11fc00b845105ee 0x3f40e443bb851e))) (q (q (w 0xc5c199834105ca 0x97c13382430092 0xbdc22c845b0462 0x5c1dd848108a2) (w 0x137c3e382da8393 0xb6c4bd8326862f 0x191c36c873d00aa 0x5743294327862e)) (q (w 0xc9c10e86310903 0x6340fb844105d6 0x724156828103be 0x10ec14783bb08fa) (w 0xbec22e845908b6 0x11fc00b845105ee 0xa0626b86da8393 0x87436c8327800e)))) (q (q (q (w 0xeee23f845d08b2 0x137c2f2878908e5 0x192414e862888e7 0x36644a872301b2) (w 0x11e40dd81110c55 0x364068824d02f6 0xc5c1de83b90286 0xc9c2398267055a)) (q (w 0x17bc2f285790f12 0x116c118800709be 0x114417b82fb08ba 0xeec0e4847f002e) (w 0xbdc23c843e81b3 0x852088c01708a2 0x191c088824d01a2 0x116411881c901b2))) (q (q (w 0x36600b845105ee 0xc01b815d0169 0x158c25f81fd033a 0x16742cf84850ada) (w 0x5ec01180a10882 0x177441c869b1152 0x17ac2b385790b4e 0xbac26f85ef0bda)) (q (w 0x1ccc226821d00aa 0x364367863d0e96 0x8ec21d844304a2 0xbec22e845908b6) (w 0x11fc00b845105ee 0xf4c1a8800e8007 0x11e409840238042 0xbd4143844107e2))))) (q (q (q (q (w 0xa24133832107b2 0x8c172810111ea 0xc5418783a309aa 0x8c421d84510006) (w 0x8e4238003802e 0x93427d835112dd 0x30201bc1910042 0x1154133836f0a32)) (q (w 0x28608481a90796 0xb5201bc0d3006d 0x135405080370046 0x115c118843b0746) (w 0xa9412640238006 0x6940f24037831a 0x5c11881df02ea 0x57430340a18006))) (q (q (w 0xac431d40b582ce 0x150c2d285dd016a 0x85432340d9914e 0x1dd206cc0d90223) (w 0x10dc04f80d908f6 0x12bc21585210a7e 0x110409888c5059a 0xa8c0f581f500ea)) (q (w 0x93413584ef03ee 0x2840c68809006e 0x8c447a828907b2 0x117422c845708b6) (w 0x207c05f80110016 0xf3c31e40d98876 0x50e14d81d48263 0x67614183fd03bd)))) (q (q (q (w 0x5c11887bb1012 0x10ec40f80bf0006 0x139c4498018834b 0x77c2c784b311de) (w 0xc12d8455002e 0x10ec40f828301b2 0x2520ddc1a50482 0x1d40dd81eb03ea)) (q (w 0x96c22a80910016 0x44001843b034a 0x36407680fd0286 0x116c22c845d0046) (w 0x366218824c8123 0x2fc1d382310122 0x50e276858e8123 0x696277833d0971))) (q (q (w 0x11540d284eb05bd 0xedc01082e30352 0x63412682a303ee 0x8c421d81cd03a2) (w 0x2440018457002e 0x8c447784d4834b 0xa0c06c41bb8876 0xc00b81430376)) (q (w 0x36621d823109aa 0x5d4141820d0499 0x69406c844f0352 0x1354048800308ae) (w 0x230a06cc43b0462 0x5d40ef84b307de 0x139c2748037000e 0x8c001801701b2)))))) (q (q (q (q (q (w 0x36621d823109aa 0x77c44984b30d31 0x13a401b827f02ea 0x5c118843b09ce) (w 0xde22c826b0006 0xcdc34483410691 0x113c25884ef02aa 0xc00b817503be)) (q (w 0xd220a1c4590c8e 0x64421f87290352 0x6940a18283049a 0x116413580d9006e) (w 0x10ec11884d50122 0x20240ce8248806f 0x8c421d84d5006e 0x25ba01bc003002e))) (q (q (w 0x16206cc2ab07e2 0x110406c81731126 0xe9446280170482 0x1d3406e864880b3) (w 0x1c433e40d989ae 0x36433986870c56 0xfbc26f85ef0af2 0xb9c0818015087e)) (q (w 0x9340bd81910066 0x2214259826b00b2 0x5d405081df0962 0x117422d82310876) (w 0x8c0018457002e 0x16601b83a50122 0x19fc00384d70d15 0x50e1a8844080e3)))) (q (q (q (w 0x1c401181550261 0x50a0b9c43f0046 0xb9c0c882f50876 0xdc0488231005a) (w 0x6344a84175802e 0xb407b8172833b 0x115425c82c504ce 0x115c00b82310352)) (q (w 0x1640eb83330006 0x69621d82f5033a 0x12740b9868502e9 0x5c01b81a505ce) (w 0x10ec17a819d0122 0xb4121812e806f 0x12e427682c504be 0x6a400b823103ae))) (q (q (w 0x18ac06c864a825f 0x3743be40d98536 0x3643a586470d12 0x224c1a683550132) (w 0x10444282450882 0x77c3f381030076 0x1154097858f0142 0x32c06883350352)) (q (w 0x1164118803701a6 0x8c0018457002e 0x67419b83330122 0x30201bc43b05ea) (w 0x114a04cc0150762 0x1de43a0832506f6 0x137c2f585dd0dba 0x17943cb850d0143))))) (q (q (q (q (w 0xfa433440c189be 0x3040b4815d0eb2 0x8c41568099095e 0x126401b845708ba) (w 0xc21d81a908aa 0x1c204cc45b08b2 0xf5c05080c10576 0x55432640718932)) (q (w 0x117422b80708143 0x8c001843b08aa 0x264016845b08b2 0x52016c2310352) (w 0x752038c4af0762 0x1c40118459005a 0xdc00181a908aa 0x21e2001c43b0462))) (q (q (w 0x8c4001826b01ee 0x124c15080588007 0x6440108341049a 0xc0f780d3093a) (w 0x115c118843b006e 0x127a001c09108b2 0x8e11888090a1e 0x1a02016c4db0ef5)) (q (w 0x266201bc61b02b2 0x32419d40598a5a 0xf942e740718176 0x2fc0f1409187b6) (w 0x2ee3d284328133 0x6a047c0f1011d 0xf9434c40c187d2 0x3ec20540d987b6)))) (q (q (q (w 0x4be210832281bb 0xba204cc0cb0131 0xeac10f41738752 0x676212831882eb) (w 0x8a0d2c0cf1085 0x6c40de40238c16 0x6ee00b82c48353 0x7ba0dec38b06e5)) (q (w 0x73444041c9801e 0x77e29787ce83ab 0x25e20f1c4db0ec9 0xd2c2ef41e5882a) (w 0x8361cd88e483fb 0x8560e881d70459 0x35c079832b0e15 0x13ac1a5857e843f))) (q (q (w 0x1f943bf87cf109a 0x1d92116c2ad056e 0xd941b086c108aa 0x13ac485857f0336) (w 0x15fa121c10f0992 0x90c28d836507b6 0x65420e87cf0696 0x1ca116c22d04a6)) (q (w 0x52408d81e70016 0xe343f2808d00e2 0x10d41a5857f06ce 0x9e435f83db0b46) (w 0x54c33541e783ba 0x916345824387d2 0x10e2133c3e50afd 0xf6c2bf819d833a))))))) (q (q (q (q (q (q (w 0x9fe20a852d07ca 0x19aa141c46d0db5 0xa260ae828787d2 0xa8620c840f04cd) (w 0x6c434580e504f9 0xa843bf82b70506 0x104420d826681cb 0x9f2072c0e504cf)) (q (w 0xe2c3bb42a18aa6 0x112c1f2849b0afe 0x162c2e583db0872 0x1d940cc82ff0d82) (w 0x39414184e108b2 0xa2432440e5856e 0x77415086488513 0x8b2072c28301ca))) (q (q (w 0xa0c34f868b043e 0xfa40f3421f8a5a 0x12643c741e78f9e 0xbfc22582f90766) (w 0x11ac485873f022a 0x79c07880eb0b5e 0x172c1418199083a 0x1c2c13e821f0b16)) (q (w 0x9fc3a68303048a 0x177c1b0857e822b 0x4be0ed812f03fa 0x39613880e50e15) (w 0x1dfc2d1873f03ba 0xf6c097874d022a 0x4bc1338438825f 0x1f7c2388776825f)))) (q (q (q (w 0x155c30184630eca 0x217c07287930e7e 0x4543bf82c10e9a 0x9c4385812f0d16) (w 0x91c0bb40e583ba 0x11ac1ed83e50afe 0x263a072c0e50746 0x13840ee41158332)) (q (w 0x57433540e581ca 0x3960728288825f 0x5de27584230a3d 0x7763b2876f0e7d) (w 0x1a2a0f3c3530945 0xd4c251821f82b6 0x16ba116c11d0246 0x223a122c06500b6))) (q (q (w 0x15fc095813905a6 0xf6c1d3855107ca 0x9ac1cd824503be 0x584143412b8236) (w 0xa3c0c6824c84cf 0xab429c82db0bf2 0xe3420d888f0872 0x95c2a8812d118a)) (q (w 0x189412283a7046a 0x8744ae859504ce 0x9cc36d86bf0eee 0x32c13b877b0236) (w 0x32c1f4812a84fb 0x4ac13386248257 0x77c468877e8257 0x155c13386250736))))) (q (q (q (q (w 0x4ac06b84df0bde 0x9dc3bd810f073a 0x15e42d381a88257 0x137c2ed85ef0bda) (w 0x6a63bb877b12ba 0x133c0c886b50041 0x128c06582f30f36 0x99e095827d022e)) (q (w 0x1e41d980ab067d 0x20940158539042a 0x106c0448439013a 0xfa41ed857f0126) (w 0x1cfc0d4862507ca 0x9f4251811704ce 0x9cc36d86bf0256 0x19ac14682770196))) (q (q (w 0x1ed2015c75b07d2 0x90c3ad412b8332 0x48c0f3811c8353 0x1a2a015c02b0196) (w 0x8b2015c02b0352 0xaa0d4c02b0196 0xbe425141e782b6 0xecc2698942842b)) (q (w 0x1a2c25180cb042a 0x1ec1fb421583ce 0xecc01a83a5027e 0x9040b5862505f2) (w 0x32c08b84a3042a 0x1a2c0d4802b085e 0x49445a407b83ce 0x4b61d38551025a)))) (q (q (q (w 0x91409fc16b0c49 0x1a2c03d811b025a 0xac21780cb03ce 0x1ee11882628057) (w 0x7c31983e905ad 0x4b61138222803f 0x2302054c4dd0151 0x1ebc09141a9803e)) (q (w 0x7c374804f02ca 0x1baa0f3c1a90c66 0x46c06b845911f6 0x79c3eb81650f5e) (w 0x13c23586e50306 0x2a4373801f0dd2 0x200a0c1c1a90c66 0x7c37486eb0df6))) (q (q (w 0x1e7c0c180a90dce 0x6a43eb84dd0c66 0xa4c15c8459063e 0x1e24222811c83cf) (w 0x60c1bd83290b42 0x1bec375801f0dd2 0x2a437381e708b2 0x18cc3d782b9063e)) (q (w 0x1ba40b282930352 0xe54379401f803e 0xcf40c9401f803e 0x1161b680448153) (w 0x520c1c4db003d 0x8a0b9c173058e 0x10943c2419384d6 0x79e07c88e08353)))))) (q (q (q (q (q (w 0x7ba10ac997003d 0x107c054422381d6 0x90626d80e4845b 0x7a121c8ab1061) (w 0x4040f741f183e2 0xc144ca42458212 0x9f626b857e84cf 0x9fe01e803b04c9)) (q (w 0x1cfa141c3e70aed 0xac324428789ae 0xa4e0038742851b 0x4a2150c3e90cad) (w 0x3943ad41298846 0x2362158c4db054b 0x136c3a642b9890a 0x3b403282388583))) (q (q (w 0x3141ea81231242 0x4d609a81408473 0x472163c4db0d15 0x3e40f742238446) (w 0xb561f4862885a7 0x1caa0c1c9970305 0xa3c4ba42d385a6 0x48c446886b04aa)) (q (w 0x3c40f780c70a26 0x60a063c0d701d6 0x90c00f41838a5a 0xb4c077872a8487) (w 0x2474289822284ab 0x32e065801e8447 0x53604382cf0299 0x5340a0807d0979)))) (q (q (q (w 0xb3e14e81be8283 0xe441c285610039 0xb4e0078912803b 0x20a16bc29d0cbd) (w 0x20e04e809703da 0xf740e4c0150391 0x7220f6c3eb0b62 0x34400f41c98032)) (q (w 0xb4e00a82d281a3 0xb6e47683d10391 0xb7e1f183f50391 0xba61ef83ef0391) (w 0xbce1d580ff0789 0x1ec2057c199015d 0x3a44bb42f789b6 0x103c05440e988b2))) (q (q (w 0xdac3f040a988b2 0x7a182c4250f0e 0x10ac44340318062 0xc5e20c8090862b) (w 0x1d604e88fd00e9 0xa0218cc3f30db5 0xbe42d5428187ce 0x5cc4b080ef063f)) (q (w 0xe8c1d989670122 0x5a4318432185ee 0xc9e1f883388647 0xbde19182f70db5) (w 0x72a191c80d003d 0x265a0e5c33d083e 0x173a194c01f0a56 0xc7a195c3d1084e))))) (q (q (q (q (w 0xcac3ea898101fe 0x20c4193815b0ce6 0x8d400f431f85ee 0xc9e1388856846b) (w 0x4f2195c15b0ce5 0x7c3cf811d0a26 0xbdc19584dd0442 0x5a4318816b0c1e)) (q (w 0x886151801e827b 0x7a0c5c18b003d 0x9dc00f4185830a 0x92e125801e84ef) (w 0x7a151c783003d 0x9b400f42498492 0x936126801e84db 0x352127c24f003d))) (q (q (w 0x33400f40d58476 0x2f605e801e819b 0x7a05cc0b9003d 0x34c00f40bf817e) (w 0x9ce139801e81a7 0x7a0c3c187003d 0x9ac00f426984d2 0x8c6118801e84d7)) (q (w 0x7a154c23b0551 0x8cc00f423f847e 0xa7e14f801e8467 0x7a0c4c189003d) (w 0x64400f418d831a 0x8ee11d827a8323 0x7a13dc7f7003d 0x11f400f42f79016)))) (q (q (q (w 0xcd63fe801e8657 0x7a19ec7a5003d 0x21cc00f433f90e2 0xd26404801e8683) (w 0x7a1a6c82b003d 0x81400f4351898e 0xd56441801e840b 0x7a1b0c4d1003d)) (q (w 0x150400f40ad815a 0xdb6471801e86cf 0x7a0b8c171003d 0x1fec00f430d861a) (w 0xe164a2801e86df 0x7a1c8c931003d 0x239c00f439590b2 0x6ce0d9801e873b))) (q (q (w 0x7a1d4c559003d 0x1ef400f43ab8a26 0xede337801e8763 0x7a1dcc49d003d) (w 0xebc00f40df81be 0xeee24f801e875f 0x7a1dec69d003d 0x1a3c00f43d3897a)) (q (w 0xf662b9801e87af 0x7a061c0c3003d 0x1c7c00f43dd8e4a 0x86010801e87d7) (w 0x7a153c2a7003d 0x10f400f43fd90c6 0xe661cc801e8817 0x7a12bc257003d)))))))) (q (q (q (q (q (q (q (w 0xc00f440f8f76 0x16602c801e8007 0x7a011c023003d 0x26400f40bb8176) (w 0x1ee03d801e8133 0x7a015c02b003d 0x1c5400f441191be 0xd4e1a9801e8833)) (q (w 0x7a211c875003d 0x64c00f428d851a 0x31e063801e8327 0x7a111c223003d) (w 0xfc40e4401f8282 0xf9c3a1414187c2 0xa0e14187428867 0x39221ac8550bc5))) (q (q (w 0xa7c126443787ce 0x1f2c434429f8466 0xbd411f8142887b 0x7c0a6832a8287) (w 0x5361d1889a803f 0xf6c1d182dd0391 0x9f406c423f87ca 0xf9411f847104ce)) (q (w 0x67206cc3e707b6 0x2dc20b419d882a 0x1d211fc11d0242 0xfa432f42678736) (w 0xb76235873284fb 0x9c435681590cfd 0x1f6c0c1874e887f 0x6640dc856f0b0e)))) (q (q (q (w 0xf9c3a6843f0dfe 0x13c22c87450436 0x1a420b86190d9e 0x2e0058743004e) (w 0x1d3426d82770245 0x10bc00580c907ce 0x1d244c7874e8017 0x1bfc0cc89731216)) (q (w 0x32622c87450606 0x32413b83e70581 0xc441dd40c98d9e 0x10d20c1c29905ae) (w 0xab41308265046e 0x3741388183057a 0x87424d81130dfe 0x14dc3a6874f0e92))) (q (q (w 0x1b3c06485330a5a 0x1d2c00584590e8a 0x1d2a005c74b08da 0x43443040c988da) (w 0x60e2988214821b 0xc920dcc4650e95 0xb743a542378936 0x19fc079823e857b)) (q (w 0x5ac0ad865f0c32 0x9c4005874302ca 0x111c2ad423f8e96 0x6640058743057a) (w 0x8fc37f84590e8a 0x1b3c3a4821d0e96 0xae426142d78192 0xaf40df837b051e))))) (q (q (q (q (w 0x162c2c385dd0b26 0x126440882ad0d82 0x1d143a4821d05ae 0x1b3c005874308b2) (w 0x149411f86ff0192 0x1d2c232874b0e9e 0x263c23287488573 0x8fc37f81990572)) (q (w 0x1b3c3a584590e8a 0x1d2211fc2c10192 0x56c3cc41b98372 0xaf60b2865e8573) (w 0x9dc16bc11d0622 0x1d2c0058743047e 0x31c08682b885bb 0x12ec11f827705ba))) (q (q (w 0x1b3c0dc800b0e86 0x31e06486ff0e96 0xeac064c16b0c31 0x2c3a1823f04ee) (w 0x1e6416b410d8e96 0x1d0c06382b5021a 0x1d2c11f82770016 0x32c011400b8dfe)) (q (w 0x9dc005810d01ba 0x135c005c74b047e 0x31e11a88208047 0x376005815b0505) (w 0x186410d80530915 0x178c3e9808f0e66 0x103c0bd819109a6 0x2c065824f0492)))) (q (q (q (w 0x1e64065811c811f 0x1e6408e410d8322 0x8428185768373 0x23c08683610372) (w 0x23e33f80cb0016 0x7dc086c503092d 0x92c0a1802108d2 0x47a0a1c18906c2)) (q (w 0x6cc21681430f32 0x32c04786cf070a 0x3143e9408f81ba 0x11040fc803481bb) (w 0x5943344035831e 0xf9c1f987590287 0x11ac26c818f805a 0x84086824c8367))) (q (q (w 0xb9401a81b30322 0x134c199830900e2 0x1ac233832f099e 0xd6178878b002e) (w 0xc7402483ad0235 0xbc4197845b0746 0x1e2c01a801700d6 0x1261a583f6806b)) (q (w 0x1ae26c846b0059 0x1d6431181630cd1 0x188a038c3f309b2 0x1c2086c75902d6) (w 0x11ac23382e90712 0x5c01a801d00d6 0xaa035c78b074a 0x1bfa038c00709ae)))))) (q (q (q (q (q (w 0x1d3c135849b0226 0x23c36787450e92 0x324149407180e2 0x1c428d853f000e) (w 0xe241b1845b021a 0x11ac169838706ca 0x74237806b0696 0x132c1d283a3006a)) (q (w 0x72200ec78b002e 0xf6c1f285611132 0x1e2c0f7806105e2 0xcfa01ac01d068a) (w 0x1ae178801d09b2 0x188a016c2e90059 0x19a4016838902c6 0x1ac19f846b0eb2))) (q (q (w 0xbc400e80dd006a 0x11ac184802c806b 0x1840358035065e 0xbc419f878b03de) (w 0x76233801d068a 0x157a016c3e70525 0x2fc0f740358526 0x186233893f073a)) (q (w 0x932035c18b0499 0x1dc45c4071831a 0x135c18c40bf8752 0x3760b286d08193) (w 0x32606486530502 0xf9c1f983390da1 0x32423286d8821b 0x58e18282e88237)))) (q (q (q (w 0x1b440c5c3e90901 0x18c20d9c10d063e 0x1b4436d81b30642 0x1b320d9c10d063e) (w 0x17f42e4846b038e 0x6cc36786c70c26 0x1b6422c86d30936 0x62c31841b98192)) (q (w 0x6e426d86910176 0x2441c584388317 0x1b640c586d70a6e 0x584307418b8192) (w 0x194c0488439071a 0x62c36e852d07d2 0x1b6421b80c90db2 0x54c32940918192))) (q (q (w 0x246048867307d2 0x1b4409e890d01ba 0x24606486d90122 0x17f42da846b0f01) (w 0x1b4c08d86d7107a 0xfe40d986cf08b2 0x1b7406486d90122 0x4f43688091062e)) (q (w 0x24606486d9021a 0xdc2064c18d05ed 0x103434c40dd88b2 0x19c02e8728821b) (w 0xbe4198405d8122 0x259c1ef88af12c2 0x2641d1862f1062 0x193a08dc3cf0c7a))))) (q (q (q (q (w 0x4241d1896712c2 0x46e1e7863d0236 0x3441f387f30c7d 0x135c323411b8236) (w 0x62e25882d0827b 0x137400581690c79 0xfd4154418d8866 0x7340eb82db0392)) (q (w 0xc4c28e896502ee 0x2420bbc52508b2 0x134c12441898312 0x2e411a824a8367) (w 0x3bc07c87288373 0xfc0d983c6838f 0xf4a01fc0f9023e 0x6ce3f583a91246))) (q (q (w 0x7ba0e6c46d0121 0x75e49081230052 0x2420fbc4d70cd1 0x6642e2405f80be) (w 0x116407781b683f3 0x8fe3b7870281df 0x18da140c01d0df9 0xcaa141c4270842)) (q (w 0x8c41f6825f033e 0x19404a42a984d2 0x3b4103867b00ee 0xaa4413825f01ee) (w 0x88419581bb06a2 0xff4135833d0462 0xcf4304826b0462 0x4cc283825107b2)))) (q (q (q (w 0x1dc01489268377 0xcd41a485fb07a6 0xc8c12f83bd01fa 0xb34118826d02e2) (w 0xc541f888ae8573 0x8f2168c2cd0252 0x8f2108c211096a 0xa404b42d38856)) (q (w 0x14fc09d8993049a 0x7c0a2823d017e 0x17ec03b800705a6 0x40c07e863d077a) (w 0xae432382d1020e 0x17dc30287f3059a 0x5940ad816b0376 0x7e0998231085e))) (q (q (w 0x8c401881d50f71 0xa3402c813c8053 0x4ee00f863f06b2 0xb520a2c38d03d9) (w 0x18fc09d862b02a6 0x29c09a413b803e 0x29e0e8822100fa 0x9ac11881850729)) (q (w 0x8a441b845e826b 0x1b40f786390676 0xd4412f80ed03e2 0x4cc1188135058a) (w 0xe64135833d003e 0x56433d406d8276 0x2e40c941358c1a 0xcf40f8813501da))))))) (q (q (q (q (q (q (w 0x1b609d806d0732 0x2e61db822b075d 0xeac33d413584d6 0x182409a80f701da) (w 0x9ac19e816102a6 0x19ea0c2c06d0276 0x4d407b80ed0772 0x3dc0604135867a)) (q (w 0x48c060c35301da 0x4ec0c2826b0f5e 0x97c2df87b88377 0x29c03282c5104e) (w 0x186c31c831100ee 0x3dc07681bb0cc2 0x9ac19e81330462 0x1b40c2813502b2))) (q (q (w 0x1b405c801f0276 0x10a00fc13b04d6 0xb340a780df010e 0x2d4326835d083a) (w 0x554283823104a2 0x10e1f4801f02ba 0x4a418a83f10c6d 0x198430d8681059a)) (q (w 0x5540b481670086 0xe42021c01f02ba 0x1b6352823104b6 0xea4101853f0a41) (w 0x8c412f826d0422 0xcac03540a7859a 0xa4c16980a707a6 0x1b412f826d0eb2)))) (q (q (q (w 0x33416686ab0462 0x186c34081070d4a 0x10c1f4806b8cc2 0x59c0b4815502ba) (w 0x1640fb406d803e 0x1b432683590cd6 0x5540ae804300d6 0x7e00f816702d2)) (q (w 0x7a021c4d70519 0x54c315401f8006 0x284314405982ba 0x55431f405980b2) (w 0x1932035c5f70d02 0x18fa036c16502b6 0x1822050c7f30fde 0x193433d816100ca))) (q (q (w 0x6c0328606814f 0x3b4053815302b2 0x32c08e89210246 0x32c356401b84d6) (w 0x64a00dc26b0036 0x9ac060801b0622 0xc44091801b026e 0x19ea00dc26b0036)) (q (w 0xda053c63902b6 0x3b405383ab10fe 0x6c13580f301ee 0xde13583ba8037) (w 0x6e065801b0325 0x29e30281690c35 0x2e60b3816b0c7d 0x41c433820506cd))))) (q (q (q (q (w 0x6c1f4806b0462 0x4c40b480348183 0x3061f4801b0182 0x18e417b81e91121) (w 0x33405e832b00fa 0x98c10286850586 0x1aac3ac83230776 0xdbc34240bd8462)) (q (w 0x5a409986470646 0x1ac060801f017a 0x2f600d80b9014e 0x3361de83550bf5) (w 0x1a9206fc1370462 0x3f406f81690722 0x8c403580bd0206 0x8340a240bd8036))) (q (q (w 0x37e043807711fa 0x1acc0f7847104cd 0x40c0cf81ff01be 0xb2412f808701fa) (w 0x8c41b340878462 0x21e043801701bf 0x3b631781550ce1 0x30405e808701be)) (q (w 0x34412440df8036 0xec03a41298462 0x1a1c1cd8471013a 0x8042368091073e) (w 0x1a3400d82ad0416 0x4d622c8683003e 0x1d402a837506bd 0x40433f846b0cfa)))) (q (q (q (w 0x116434180d70cf6 0x37404940558122 0x15447e810b072e 0x97c15481ff040e) (w 0xa3c195813502e2 0x3b411881550252 0x30405e808707f6 0x25cc32240558036)) (q (w 0xef4124828f073e 0x116432081370462 0xdda03ac0910576 0xdd41cd86450936) (w 0x24e04886410c96 0x102404982010139 0xec0b880df0c7a 0x116403a81090082))) (q (q (w 0x18ac32582bb07f6 0x30405e808700aa 0xfec236801f0036 0x2f4060801b010e) (w 0x40c07e80cc8077 0x8c430281590c56 0x10601d81370036 0x40c07e83910c19)) (q (w 0xec02081670536 0x3441dd403b8462 0x9ea01dc03b003e 0x1a5c040809b03d2) (w 0x4414281490836 0xb0c00986850206 0xf41314011810a 0x8c400883370106)))))) (q (q (q (q (q (w 0x4604281030012 0x199c26f83830bc9 0x7d404d403d8736 0x21401e801103d6) (w 0x57405a866d0cc6 0x4c34282ad0142 0x40c1188879003e 0x4600d803b00b2)) (q (w 0x4401ec1c10261 0x6c01d80590142 0x191414e839e8023 0x10632586290c82) (w 0x199c1cf828f0191 0x1040ae866d0cc6 0x2424048853701ca 0x44413181a109c6))) (q (q (w 0x7c15686850022 0x8c443c80130142 0x6c01d80590206 0xec02c81030546) (w 0x1c32f40118036 0x4c08382a28027 0xec02c84d70cd6 0xd32020c15d0036)) (q (w 0x1040e0801306da 0x28402c823102ba 0xf4008801b0076 0x6c01d80a100b2) (w 0x15604c83ba8083 0x264484834d0051 0x17ec0f884590462 0x16400f805501fa)))) (q (q (q (w 0x10408880110142 0x199a02ac01b0076 0x1e4013809f0736 0x1a141eb81b5073e) (w 0xa414781d5055a 0x198c32882310062 0x8140d640278122 0x9a014c23104c6)) (q (w 0x116401486bd08b2 0x2d4336890908da 0x104088805502ba 0xec02c80a10022) (w 0x442008c01b003e 0x6c008826d09ae 0x19ac0e08012804f 0x444050815d004e))) (q (q (w 0xf400d801104da 0x9b400d80a10222 0x9b409e40138022 0xa32013c01b0022) (w 0x6c32380270236 0x4a013c01104da 0xc3a8402987d2 0x1a8a001c7570936)) (q (w 0xb7c28682830112 0x1d64149810707ea 0x29c00980030abe 0x17943cb801b02ce) (w 0x1d6400f875d09be 0x9c0b4802904da 0x4b442e40038022 0x654126829f0656))))) (q (q (q (q (w 0x1e5c34d883902f6 0x137c2f785e50af2 0x8c406884670e6a 0x1d6435582690122) (w 0x59c053801304da 0xa400f875d0036 0xc01381690022 0xc416c81d88063)) (q (w 0xa43ac801f0eba 0x9c0b4801104da 0x22e41fa8636803f 0xf8c0e7807d044e) (w 0x1aac13687590526 0x4c00f83f90abe 0x1d6400d8167014e 0x5a4008826d0052))) (q (q (w 0x162001c003004e 0x6c001806b07d2 0x107c21281c88007 0x103420983428023) (w 0x83c17d89768027 0x24417582f50026 0x1ca4171813308d2 0x3642d681ef08ca)) (q (w 0x6e23281ee8027 0x4c2f1835b0d76 0x57c432401385c6 0x4cc35f80130c72) (w 0x6c39484d705c6 0x7bc23288dc8027 0xb9c009833f0037 0xfcc06a4013802e)))) (q (q (q (w 0x11a4048401f8766 0x18e40098356804f 0x2a2009c5af07ce 0x109c4bf40298a5a) (w 0xee05c80a68063 0xd4a01ec459036d 0x11641964041822e 0x1d6138823880ab)) (q (w 0x952040c0d901d1 0x11644564083802e 0x21e14c82a6810b 0x2fa049c45902f1) (w 0x5fc000400d801a 0x26613c80908003 0x24204dc2250121 0x1a4048409d88c2))) (q (q (w 0x19e033809080d3 0x242031c0630121 0x9bc048409f830e 0x2a61348090814f) (w 0x24205ac1a30121 0x9cc04840b98342 0x2460e28090817b 0x6b205fc1b10355)) (q (w 0x6c423a40c18362 0x1ce0d880728193 0x74a066c1b10475 0x4e00981ef08ca) (w 0x356118826b07f9 0x43204ec09d03dd 0x3dc00940df8826 0x4a072c6b90242))))))))) (q (q (q (q (q (q (q (q (w 0x4a072c0e504fe 0xf6c0e440e9816e 0x47438780e881db 0x3a643080fb0242) (w 0x3c607880eb0025 0x12c132851709c5 0x3ec4878271078e 0x302025c96108b2)) (q (w 0x73416585170b8e 0x9c4181826304c2 0xe207bc45901f6 0xe615a88290f5a) (w 0x3d402a81f30a35 0x33c05140558852 0x33e1f982a48147 0x1ca000c2af0001))) (q (q (w 0x88c490812306a6 0x203a039c0c50d02 0x3f60cc82b5035e 0xa3c04384d30815) (w 0x4a080c0fd010f 0x40e26983a7064e 0x12a447c8001015d 0x16142c3854304a6)) (q (w 0x1b02000c1990b02 0x1a040bb82ad035e 0x1d4414b875702a6 0xe8c0b140af88b2) (w 0x72c18689008217 0x186a086c3a3116a 0x3f4340822302c2 0x4463ab829d0196)))) (q (q (q (w 0xd340ea80c104bd 0x1c0411880d5064e 0x100c08687430222 0x9dc19487510a4a) (w 0x19843558459042a 0x252449540c18196 0x65420340d58cc2 0x1e5c41e821707f2)) (q (w 0xd02086c49b0f96 0x40c218411185f2 0x40e1dc80cb0846 0x92a08bc3a31231) (w 0x46e05e82350312 0x494093808b0025 0x1ca045c14b029e 0x32c06084030202))) (q (q (w 0x7422c875104ee 0x1ce2328757039a 0x1982060c4db0805 0x136c3ad80cf015e) (w 0x1ce0e6846500e6 0x1c0413880c10205 0x35c3ee407380e6 0x32c05d80370d02)) (q (w 0x2be039875d0d56 0x32c08e80d711f5 0x73413b80af0e02 0x11643a8801d0e6a) (w 0xbfc15b812a815f 0x1fb205dc4590ea2 0x3060f0817d0432 0x9d2067c4db015d))))) (q (q (q (q (w 0x126c44484c106f2 0x1f2c10983828203 0x30408041258936 0x3cc092856f0bae) (w 0xafc20484050d02 0x14c43ab821d068e 0x9c4067875b0606 0x1d7405780bb0e02)) (q (w 0x7439a82ff00e6 0x1c5c22c8751039a 0xed401a40af8d56 0x4a01ac0af0eb2) (w 0x3e00780150032 0x5620a81e505c1 0x661d8896701d9 0x6a05dc3e5001d))) (q (q (w 0x92a00dc05f00d2 0x42403d4069813e 0x1d0a05cc0a90172 0x41c10440c1806a) (w 0x3a067c429059a 0x2f404740ed80fe 0x3ce060863e811f 0x40609180eb0035)) (q (w 0x4261e482fb0879 0x674148412581ae 0xab40cb41278a52 0x222c3584129837e) (w 0x137c2f7855704b2 0x62c28d412d8332 0x2162668233010a 0x4b2038c22100e1)))) (q (q (q (w 0x13340384125824a 0x218407240718a36 0x3403280ec81cb 0x140401f8242801b) (w 0x35c483403f8196 0x136405e803e80cb 0x10a076c4dd0a7e 0xd041a781c9060a)) (q (w 0x72c08783a309b2 0x4422440ed81da 0x3b2096c01707de 0x4144c440ed803a) (w 0x4c61f980a0820b 0x4ce07684dd0a7e 0x7ea09ac1690c75 0x26c40d413b81da))) (q (q (w 0x146c04483650bf2 0x51600b832d0a3e 0x5a4076813b077d 0x514272855e8277) (w 0x1a0421480a10076 0x4ec380863f01b6 0x3b426f85ef0aae 0x18c197403b8266)) (q (w 0x50402487bf03de 0xbbc00b839d04ae 0x14fc11684d90392 0xa2c053872e8093) (w 0xec09980cf00d6 0x53426e80488077 0x3a01dc03b025a 0xfbc1e0804987be)))))) (q (q (q (q (q (w 0x8c4054806880c7 0x13640214069848a 0x25dc1b58301014f 0x33e1d1803b002a) (w 0xc041f484d7025d 0xec00a897706d6 0x18200ac0cf0746 0xe8c00a897909b2)) (q (w 0xe8c4b682e8802b 0x27e04f83948077 0x33e26c82e90085 0x2f40418085013d) (w 0x20e01d853f1292 0x155c04980650795 0x33c2f784af061e 0x1374041863509be))) (q (q (w 0x19626c80150746 0x36c340408382d2 0x17bc04185570e02 0x157a041c06509be) (w 0x196174806502d2 0x19c03c809b0129 0x3fc1b9809d05fa 0x12bc08281470bf2)) (q (w 0x20c00b830f0796 0xc2c03284af0126 0x1a2032c3a3002a 0xf0c03d801301a6) (w 0x19e05a80a90172 0x7944bb82470031 0x19c03280170746 0x56013801509b2)))) (q (q (q (w 0x1ffc38381250ec1 0x25dc1a082fb05d6 0x137c2f685a70bca 0xa342728131002a) (w 0xa3200cc16909b2 0x640b484d90076 0x18c0b4828c8033 0x1b200cc4d90032)) (q (w 0x1cfc09a894907e6 0x6626c80030032 0xe8c00c897900c1 0x35200cc4d709b2) (w 0x157c00c813107e6 0x136c33540198032 0xbac10780428077 0xec41f382fb1062))) (q (q (w 0xe8c4bb81e509b2 0xa1c00b80150032 0x5600c83e701b2 0x661d180cb12cd) (w 0x107c00783ef014d 0x1932021c015084a 0x3c0af815707e2 0x10a420f84250086)) (q (w 0xfc43304061802a 0x184340804302a2 0x107c0078429082a 0x3a00ac015084a) (w 0x41c3154043871e 0x18e1bd823680c3 0x22a030c0fb00c1 0x5c03b807d0bf2))))) (q (q (q (q (w 0x3ec13880e880cb 0x3dc269804a80cf 0x1a6235804b81f6 0x2122036c1ff017d) (w 0x138c06682e906d2 0x14cc176806a80ef 0x454033870080d7 0xe341c9800e80cf)) (q (w 0x11dc15d867680f3 0xe203dc21d073e 0x71c4b040398332 0xfc41f0800e80fb) (w 0x21600b833a8107 0x30a045c0170751 0x5c0524093802e 0x26e00b81b2812b))) (q (q (w 0xba200bc0170145 0x175a04ec3a312c2 0x27e24d84c1021a 0x48408e80b70035) (w 0x28e22c81e28037 0x17ea052c1cd031d 0xbcc4c08017079a 0x10bc05085f70852)) (q (w 0xc60188084802f 0x272050c5250215 0x4540ad863500c2 0x18632284590c82) (w 0x5a403080a10c95 0x63c05281690fb2 0x29e158818e80c3 0x2a608381550d01)))) (q (q (q (w 0x2403b806b003d 0x2a43ea803d022e 0x1d5c3ae81150e02 0xf9c1d184590ea2) (w 0x7e20980ba8013 0x63c03080090561 0xf9c1584009814a 0x63c03080090c7e)) (q (w 0x2405080a68013 0x2582004c18f00c2 0x198a01ec08501f2 0x11641f9806182ca) (w 0x228a035c45903c6 0x3d43ea809d09b6 0x1ac08a815b0d1a 0x1e5c0b687d480d7))) (q (q (w 0x18c33b85d701ea 0x1164386870302b6 0x2584174853a80c7 0x1ac03180fb0606) (w 0xab407240638746 0x9c40868593037e 0x1984380829701f6 0x1d443ae8067022a)) (q (w 0x18e22c80ef00c6 0x76c2ef81fd060d 0x1ae1f3824080cf 0x1ac0314077831e) (w 0x18e0c78009014a 0x1d5c26d886d0eed 0x1d6a031c06300ee 0xb1a03bc6810072))))))) (q (q (q (q (q (q (w 0x28c03b894902b6 0x206203bc0a11292 0x12e03b80a10096 0x1de29684150101) (w 0x2524343404b8096 0x1dc025875702b6 0x2940c7800900c6 0x247443085ac8097)) (q (w 0x18e0ad83810cfa 0x27c031806b0e69 0x45437e80fb04e2 0x116439b80ef0e82) (w 0x1cfa031c73b043a 0x15409485250532 0x1e5408484cb0b26 0x56c33e88d701ea))) (q (q (w 0x141c39d84590e6e 0x1cfa02ac0690dfa 0x19c33e81270072 0x1bf402a87350a5a) (w 0x1cec03181cb00d2 0x24052804b0e6e 0x63c235818f08b2 0x1dca004c18f08ca)) (q (w 0xe60ef83e507b6 0x2c2025c2ff03f1 0x15629783e50eaa 0x198c336876f0cb9) (w 0x1fbc07940638cce 0x136c0ee877680cf 0x24160818f08b2 0x15c4944069905a)))) (q (q (q (w 0x240c6806302be 0x18ea02bc18f08b2 0x634031805702be 0x120c0c784590012) (w 0x240ae80f280af 0x15e02b806b8cc2 0x63c02b82b100d2 0x2c0b2806280af)) (q (w 0xd40c784590012 0x15e00480570016 0xdfc24c88d505d1 0x264326821d0332) (w 0x195c27182ff02b6 0xc0c0b286670cc6 0x63402b85250fe6 0x15e0c784590012))) (q (q (w 0x15c031c1650cb9 0xea02bc00900ce 0xee035805702ca 0x63a02bc01d0c91) (w 0x190201dc03b08d6 0x743224067803a 0x63c21b803a80d3 0x1e43e7403b89b6)) (q (w 0x1de005863c80d7 0xea03cc18d0e99 0xfcc3bb408187e6 0x2040b482a4810b) (w 0x40400d4099831e 0x19240cd80c5043e 0xec04c80f30102 0x4aa00dc009031e))))) (q (q (q (q (w 0xbc2a582950566 0x12c071800100a2 0xbfc002821d01ce 0x1d409f400186f6) (w 0x1d9417f85750e16 0xf54385400588b2 0x4dc00280d70002 0x3143b684590eca)) (q (w 0x15c39f40018c92 0x26407980810002 0x63c03c803b0036 0x10dc01d80850012) (w 0x63c23284db031e 0x160b980128003 0x197a004c3ef0091 0x200dc66d002a))) (q (q (w 0x7433e400189b2 0x195c2628662805f 0x401583f302ca 0xec1d089608077) (w 0x5401580090746 0x4e43f440498002 0x115c024802680a3 0xf2013c0010222)) (q (w 0x4441d180cb0236 0x13143a8403d8002 0x115c01387010eba 0x2401e801507ce) (w 0x4a013c0010056 0x1260f3830f02ea 0xed401d81650035 0x6e000802b07e6)))) (q (q (q (w 0x1d743ab81150ea1 0xf9c013801b0e02 0xac0048049007a 0x400a83a30222) (w 0x6c07d80368037 0x5600080cb002a 0xfa00dc0010305 0x1f4000821504ee)) (q (w 0xe8c0888009002a 0xaf2004c0010056 0xac016800707e6 0x50a003c0010012) (w 0x405e818907ba 0x50a00ac1cd109e 0x6e00d802787e6 0xb639d80250e6d))) (q (q (w 0x1a0c0b582230c39 0xffc01685550d96 0x4081402d8002 0xa0411f8706806f) (w 0x116413b802d006e 0x74065801b004e 0x93a00ac001002a 0x8542e680330a02)) (q (w 0x32c00a802704ee 0x302005c0010016 0x24003800b07ce 0x1922003c0010056) (w 0xa22004c00702d2 0x26004875b000e 0x1c00483e70261 0x2606983cc800f)))))) (q (q (q (q (q (w 0x25c2005c4570ec5 0x6e4007801307a2 0x5605e803d0222 0x6e000808f0c79) (w 0x6400081890029 0x6c09e80158002 0x174311401b800e 0x8bc06b816b0232)) (q (w 0x2f41ff82b709ae 0x32c05e81b90002 0x4f40008189000e 0x47a013c01b000e) (w 0x4c02f8091008e 0x8cc15582f903d6 0x92c1f481b9067e 0x32c05e824f0832))) (q (q (w 0x40c4800709e2 0x9c079813d0057 0x6e00d83b5000e 0x19a41d189610105) (w 0x408881c702ca 0x1a013c00709ae 0x9c011402d89ae 0x1244624027800e)) (q (w 0xe8c0f38013012a 0xce00081110682 0x54c31180510d11 0xc1c022877502c2) (w 0xf6c1e481150cd2 0x37c0e3876307d2 0x44401984d70eb2 0x7428382510032)))) (q (q (q (w 0x1c0118001000e 0x31a011c0270036 0x6440d240278002 0x70c3ba40338002) (w 0x170c2aa876308ae 0x261c26b86010e7a 0x188a01bc007003a 0x6f4044803b82c2)) (q (w 0x1a24382808d0636 0x12641f4866902a6 0x3c1da87630226 0x74016845707b6) (w 0xf601b803507ca 0x1c1421c86ef0075 0xfa433481530d12 0x13c4016803d0a72))) (q (q (w 0xf941ed80070a0e 0x6c0118037006a 0x20a00dc007027a 0x32c20880930e8e) (w 0x1a240a180238002 0x304016877d02b6 0x62400a802b017a 0x10a00ac0010036)) (q (w 0x4c02d809b00fe 0x22c00680f1004e 0x3600083e10196 0x145405582351271) (w 0x252c18a81490026 0x12bc3ce80890196 0x71c1e2402b8002 0xe8c00c81110352))))) (q (q (q (q (w 0x30201ac00100ee 0x19a201bc3b502b6 0x1541f48775059e 0xad44c581590c46) (w 0xde00380370efa 0xdf4029821b0095 0x188c00681428077 0x1cf4005877d0076)) (q (w 0xed406080370d12 0x236c026400b803a 0x2fc05983f1001b 0x50201ec64300ca) (w 0x9c009803d0856 0x188c02780330dc6 0x944221803b0096 0x19a4278853f0196))) (q (q (w 0x7439e837b02ca 0x87400383b50182 0xfaa01ec0010eea 0xccc21584af00e2) (w 0x19a401e87630106 0x304005853f02ca 0x1df4065800709e2 0x401b8689076a)) (q (w 0x7422180c88017 0x5bc412401d8072 0x1f3c01586e30042 0x58431186ef0112) (w 0x23400e87630876 0x1c1434c83e90cd2 0x2c1ed83e50072 0x1df401a80370d12)))) (q (q (q (w 0x1c2788015005a 0x1c09e80010036 0x2600080088017 0xb43ac81690015) (w 0x19a40ae800a802b 0x2e016801507d2 0xb400580030e11 0x14ec10a400b8002)) (q (w 0x260200ac0010c96 0x3bc00c80130022 0x119400540118002 0x190408a86448037) (w 0x1429d401d8c6a 0x7410a80ef0032 0x1c27885070036 0x11ac1d1800908b2))) (q (q (w 0x16000800b039a 0x5400880170c7d 0x11ac004800709e2 0x16005800508ca) (w 0x3bc008c2f300b1 0xfa400f89810026 0x24235800501ba 0x1600584dd00ee)) (q (w 0x405680310105 0x5740aa86610d02 0x4a00ac00902d2 0xfa400f89810022) (w 0x11ac087801501ba 0x2a004c00b0012 0x11ac0054011839a 0x1d0c0ae827c802b)))))))) (q (q (q (q (q (w 0x16002800902d2 0x175431d827700dd 0x2600081990aaa 0x190413b85b3045d) (w 0xadc22c80d10012 0x180c2ab83ff02d6 0x18a004c001130e 0x116400480610aaa)) (q (w 0x2401280688013 0x188200bc00b07fe 0x54c34381a702c2 0x45413b83e90cce) (w 0x116400b80f3003a 0x4400283b50016 0x3c200bc0010036 0x1a0c08e81230082))) (q (q (w 0x9dc1f4866302a6 0x190400480cb015e 0x2c22c801700ce 0x260008011000a) (w 0x180c3c680150e75 0x154c0cc82590aae 0xfa4331401781c2 0x5c00cc75102ba)) (q (w 0xadc12e800b08b2 0x44002801b0012 0x88c0b586168013 0x9dc04380fd005e) (w 0x431d873b0196 0x1a1c20085b6802f 0x4310822310f6 0x740c087f4803b)))) (q (q (q (w 0xec17f819904ee 0x1b4006401f8002 0x1164032848f012e 0xcc00980890856) (w 0x23cc3fa8027009e 0x3c322864b0c0a 0x3441f883e1003e 0xec17f842f0332)) (q (w 0x1c00b88fb01ae 0x44004801b002a 0x3600080050016 0x47c00e804f0fe9) (w 0xbfc0cc80cb04ee 0x18a2007c0010076 0x35c006800f02ca 0x1c00a801711f6))) (q (q (w 0x6c008800b000a 0x189c111868c801b 0x19b414e816101fa 0x9dc48583e90ebe) (w 0x400580070196 0x1814035862a801f 0x18a414e816101fa 0x192c296802907d2)) (q (w 0x34079800f0c8a 0x141da800b000e 0x36004801b0022 0x8c08e80eb03ad) (w 0x56c34181650cc6 0x32c13b890b00e6 0x6c00686410ece 0x24002800b08b2))))) (q (q (q (w 0x360b480098002 0x1cd41f4815d0cb9 0x242a9800d002a 0x62007c011000a) (w 0x11640078009001a 0x64401140098016 0x4740ad86770942 0x10bc29d81650cae)) (q (w 0x32c3eb800709e2 0x6c0058635042a 0x1282006c0010012 0x1ec08e81230082) (w 0x242c1f4870d0bd2 0x6c383800d01e6 0x13c431a87d70196 0x4400283b5000e))) (q (w 0x2c22c80090e06 0x1e0b480058002 0x1c380815d0541 0x40018009000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h59 h64 h96 h106 h108 h110 h114 h116 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543612 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1157 85),Z2389,Z3885⟩,⟨Z289,(R u85 Z1475 85),(R u101 (R u85 Z2745 85) 101),Z3972⟩,⟨Z554,Z1782,(R u110 Z3200 110),Z4056⟩,⟨(R Z906 u50 50),Z2031,Z3563,(R Z906 u50 50)⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1202 32),Z2421,Z3914⟩,⟨(R u1 Z408 1),Z1533,Z2814,Z3993⟩,⟨(R (R Z616 u80 80) u108 108),Z1825,(R Z3262 u123 123),Z4094⟩,⟨Z970,Z2063,Z3652,Z970⟩⟩,⟨⟨(R u65 Z125 65),Z1325,(R (R u114 Z2592 114) u122 122),Z3933⟩,⟨Z496,Z1572,(R (R Z2884 u52 52) u64 64),Z4015⟩,⟨(R Z718 u80 80),(R u101 Z1898 101),Z3317,Z4113⟩,⟨(R u116 Z1033 116),(R (R Z2196 u41 41) u59 59),Z3756,(R u116 Z1033 116)⟩⟩,⟨⟨Z176,(R Z1390 u123 123),(R u116 Z2680 116),Z3952⟩,⟨Z522,(R u37 (R u1 Z1672 1) 37),(R u116 Z3096 116),Z4036⟩,⟨(R u32 (R u16 Z791 16) 32),(R u101 Z1985 101),Z3412,Z4150⟩,⟨Z1076,(R u110 (R u106 Z2362 106) 110),Z3832,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1168 85),Z2401,Z3897⟩,⟨Z335,(R u85 Z1490 85),Z2768,Z3978⟩,⟨Z558,Z1798,Z3231,Z4062⟩,⟨(R u114 Z924 114),Z2044,Z3575,(R u114 Z924 114)⟩⟩,⟨⟨(R u65 Z64 65),Z1227,Z2427,Z3918⟩,⟨(R u65 Z446 65),(R Z1547 u96 96),Z2837,Z3999⟩,⟨Z648,(R (R Z1843 u44 44) u52 52),Z3293,Z4098⟩,⟨Z982,(R u121 Z2102 121),Z3661,Z982⟩⟩,⟨⟨(R u65 Z129 65),(R Z1337 u122 122),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3938⟩,⟨(R u106 Z500 106),Z1596,(R u121 Z2939 121),Z4020⟩,⟨(R Z772 u80 80),(R u37 Z1911 37),Z3322,Z4129⟩,⟨(R u21 Z1049 21),(R (R Z2221 u108 108) u123 123),Z3787,(R u21 Z1049 21)⟩⟩,⟨⟨Z181,Z1422,(R u116 (R u114 Z2686 114) 116),Z3958⟩,⟨Z534,(R u101 (R u65 Z1704 65) 101),(R u121 Z3138 121),Z4041⟩,⟨(R u32 (R u16 Z796 16) 32),(R u101 Z1995 101),Z3488,Z4155⟩,⟨(R u85 Z1103 85),(R u110 (R u106 Z2368 106) 110),Z3861,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1180,Z2412,Z3901⟩,⟨(R Z352 u69 69),(R u32 Z1503 32),(R u114 Z2796 114),Z3982⟩,⟨(R u16 Z570 16),Z1809,(R (R Z3236 u59 59) u64 64),Z4080⟩,⟨(R u114 Z929 114),Z2048,Z3613,(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1265 121),(R u16 Z2444 16),Z3922⟩,⟨Z471,(R u32 Z1557 32),Z2850,Z4006⟩,⟨(R Z668 u69 69),(R u37 (R Z1888 u5 5) 37),Z3301,Z4102⟩,⟨Z989,(R u110 (R u106 Z2161 106) 110),Z3689,Z989⟩⟩,⟨⟨Z157,Z1341,(R u116 Z2630 116),Z3942⟩,⟨(R u106 Z504 106),(R Z1600 u96 96),(R u121 Z2943 121),Z4025⟩,⟨(R u16 Z778 16),(R u110 (R u101 Z1939 101) 110),Z3328,Z4134⟩,⟨(R u85 Z1062 85),(R u110 (R u101 Z2304 101) 110),Z3816,(R u85 Z1062 85)⟩⟩,⟨⟨Z187,Z1430,(R u116 Z2690 116),Z3962⟩,⟨Z543,(R u114 (R u106 Z1752 106) 114),Z3158,Z4046⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z2000 101),Z3509,Z4160⟩,⟨(R u85 Z1108 85),(R u110 (R u106 Z2373 106) 110),Z3866,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1193 32),Z2416,Z3908⟩,⟨Z402,(R u32 Z1513 32),Z2806,Z3986⟩,⟨(R Z612 u80 80),Z1814,Z3251,Z4086⟩,⟨Z945,Z2056,Z3619,Z945⟩⟩,⟨⟨(R u1 Z103 1),Z1282,(R (R Z2486 u80 80) u108 108),Z3927⟩,⟨Z488,(R u32 Z1562 32),Z2856,Z4011⟩,⟨(R u16 Z674 16),(R u101 Z1892 101),(R Z3312 u96 96),Z4109⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3722,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z163,(R (R Z1366 u28 28) u59 59),(R u116 (R u114 Z2675 114) 116),Z3947⟩,⟨Z516,(R u32 (R u16 Z1614 16) 32),(R u58 (R u57 Z2950 57) 58),Z4031⟩,⟨(R u32 (R u16 Z785 16) 32),(R u37 Z1960 37),Z3341,Z4138⟩,⟨(R u85 Z1068 85),(R u101 Z2322 101),Z3827,(R u85 Z1068 85)⟩⟩,⟨⟨Z285,Z1440,(R u37 (R u21 Z2710 21) 37),Z3967⟩,⟨Z547,(R u114 (R u106 Z1758 106) 114),Z3188,Z4051⟩,⟨(R u85 (R u65 Z875 65) 85),Z2023,Z3515,Z4164⟩,⟨(R u85 Z1112 85),Z2382,Z3880,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1159 85),Z2392,Z3886⟩,⟨(R Z298 u69 69),(R u85 Z1482 85),(R u101 (R u85 Z2746 85) 101),Z3974⟩,⟨Z555,Z1785,(R u110 Z3204 110),Z4058⟩,⟨(R Z908 u50 50),Z2033,Z3564,(R Z908 u50 50)⟩⟩,⟨⟨(R u1 Z45 1),Z1218,Z2424,Z3915⟩,⟨(R u65 Z434 65),Z1543,Z2815,Z3994⟩,⟨(R (R Z617 u80 80) u108 108),(R (R Z1839 u44 44) u52 52),(R Z3263 u123 123),Z4095⟩,⟨Z971,(R u121 (R u106 Z2093 106) 121),Z3654,Z971⟩⟩,⟨⟨(R u65 Z126 65),Z1326,Z2594,Z3935⟩,⟨Z497,Z1591,(R (R Z2885 u52 52) u64 64),Z4016⟩,⟨(R u16 Z731 16),(R u101 (R Z1904 u69 69) 101),Z3318,Z4124⟩,⟨(R u116 Z1034 116),(R (R Z2217 u108 108) u123 123),Z3762,(R u116 Z1034 116)⟩⟩,⟨⟨Z177,(R Z1391 u123 123),(R u116 Z2681 116),Z3954⟩,⟨Z528,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4037⟩,⟨(R u16 Z792 16),(R u101 Z1986 101),Z3420,Z4151⟩,⟨(R u21 Z1080 21),(R u110 Z2365 110),Z3854,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1169 85),Z2404,Z3898⟩,⟨Z343,(R u85 Z1493 85),(R Z2778 u50 50),Z3979⟩,⟨Z560,Z1799,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4063⟩,⟨Z926,Z2045,Z3577,Z926⟩⟩,⟨⟨(R u65 Z65 65),(R Z1229 u96 96),Z2428,Z3919⟩,⟨(R u65 Z450 65),(R Z1550 u96 96),Z2840,Z4000⟩,⟨Z656,(R (R Z1844 u44 44) u52 52),Z3295,Z4099⟩,⟨Z984,(R u121 Z2106 121),Z3663,Z984⟩⟩,⟨⟨(R u65 Z130 65),(R Z1338 u122 122),(R (R Z2619 u52 52) u59 59),Z3939⟩,⟨(R u106 Z501 106),Z1597,(R u121 Z2940 121),Z4021⟩,⟨(R Z773 u80 80),(R u110 (R u101 Z1933 101) 110),Z3325,Z4130⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2222 u123 123),Z3789,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z182,Z1423,(R u116 (R u114 Z2687 114) 116),Z3959⟩,⟨Z539,Z1712,(R u121 Z3143 121),Z4043⟩,⟨(R u32 (R u16 Z797 16) 32),(R u101 Z1996 101),Z3491,Z4157⟩,⟨(R u85 Z1104 85),(R u110 Z2370 110),Z3862,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1182,Z2413,Z3904⟩,⟨Z353,(R u32 Z1504 32),(R u114 Z2797 114),Z3983⟩,⟨(R (R Z589 u28 28) u44 44),Z1810,(R (R Z3237 u59 59) u61 61),Z4083⟩,⟨Z930,Z2052,Z3614,Z930⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3923⟩,⟨(R Z481 u42 42),(R u32 Z1558 32),Z2851,Z4008⟩,⟨(R Z669 u69 69),(R u101 Z1889 101),Z3302,Z4104⟩,⟨(R Z1010 u28 28),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3716,(R Z1010 u28 28)⟩⟩,⟨⟨Z160,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2639,Z3943⟩,⟨(R u106 Z505 106),(R Z1601 u96 96),(R u121 Z2944 121),Z4027⟩,⟨(R u32 (R u16 Z780 16) 32),(R u110 (R u101 Z1940 101) 110),Z3335,Z4135⟩,⟨(R u85 Z1064 85),(R u110 (R u101 Z2310 101) 110),Z3820,(R u85 Z1064 85)⟩⟩,⟨⟨Z190,Z1434,(R u116 Z2692 116),Z3963⟩,⟨Z544,(R u106 Z1753 106),(R u58 Z3176 58),Z4047⟩,⟨(R u85 (R u65 Z862 65) 85),Z2009,Z3510,Z4161⟩,⟨(R u85 Z1109 85),(R u110 (R u106 Z2374 106) 110),Z3868,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1199 32),Z2417,Z3909⟩,⟨(R Z403 u80 80),(R u32 Z1514 32),Z2811,Z3990⟩,⟨(R (R Z613 u80 80) u108 108),Z1815,(R Z3258 u123 123),Z4089⟩,⟨Z954,Z2057,Z3620,Z954⟩⟩,⟨⟨(R u65 Z116 65),Z1288,(R u121 (R u114 Z2516 114) 121),Z3928⟩,⟨(R u106 Z489 106),(R u32 Z1563 32),Z2859,Z4012⟩,⟨(R u110 Z707 110),(R u101 Z1894 101),(R Z3314 u96 96),Z4110⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3724,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z172,Z1375,(R u116 (R u114 Z2676 114) 116),Z3948⟩,⟨Z518,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u58 (R u57 Z2953 57) 58),Z4032⟩,⟨(R u32 (R u16 Z787 16) 32),(R u37 Z1971 37),Z3351,Z4139⟩,⟨(R u85 Z1069 85),(R u110 (R u106 Z2356 106) 110),Z3828,(R u85 Z1069 85)⟩⟩,⟨⟨Z286,(R Z1441 u96 96),(R u37 (R u21 Z2716 21) 37),Z3968⟩,⟨Z548,Z1765,(R u110 Z3192 110),Z4052⟩,⟨Z883,Z2028,Z3517,Z4165⟩,⟨Z1129,Z2383,Z3881,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1166 85),Z2394,Z3895⟩,⟨Z331,(R u85 Z1487 85),Z2753,Z3976⟩,⟨Z556,Z1796,(R Z3206 u122 122),Z4060⟩,⟨Z920,Z2042,Z3568,Z920⟩⟩,⟨⟨(R u65 Z62 65),Z1220,Z2425,Z3916⟩,⟨(R u65 Z440 65),Z1544,Z2830,Z3997⟩,⟨Z645,(R Z1841 u52 52),Z3291,Z4096⟩,⟨Z980,(R u121 (R u106 Z2096 106) 121),Z3656,Z980⟩⟩,⟨⟨(R u65 Z127 65),Z1328,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3936⟩,⟨(R u106 Z498 106),Z1592,(R u116 Z2903 116),Z4017⟩,⟨Z761,(R u37 Z1906 37),Z3319,Z4126⟩,⟨Z1036,(R (R Z2219 u108 108) u123 123),Z3763,Z1036⟩⟩,⟨⟨Z178,(R Z1392 u123 123),(R u116 (R u114 Z2684 114) 116),Z3956⟩,⟨Z531,(R u101 (R u65 Z1698 65) 101),(R u121 Z3132 121),Z4038⟩,⟨(R u32 (R u16 Z793 16) 32),(R u101 Z1987 101),Z3428,Z4152⟩,⟨(R u21 Z1081 21),(R u110 (R u106 Z2366 106) 110),Z3858,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1170 85),Z2409,Z3899⟩,⟨Z344,Z1496,(R u114 Z2790 114),Z3980⟩,⟨Z564,Z1800,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4064⟩,⟨(R u114 Z927 114),Z2046,Z3578,(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1230 u96 96),Z2430,Z3920⟩,⟨Z455,Z1553,Z2841,Z4003⟩,⟨Z657,(R u116 Z1847 116),Z3296,Z4100⟩,⟨Z985,(R u110 (R u106 Z2150 106) 110),Z3668,Z985⟩⟩,⟨⟨Z139,(R Z1339 u122 122),(R u116 Z2626 116),Z3940⟩,⟨Z502,Z1598,(R u121 Z2941 121),Z4022⟩,⟨(R Z774 u80 80),(R u101 Z1934 101),Z3326,Z4131⟩,⟨(R u85 Z1060 85),Z2276,Z3791,(R u85 Z1060 85)⟩⟩,⟨⟨Z184,Z1424,(R u116 (R u114 Z2688 114) 116),Z3960⟩,⟨Z541,(R (R Z1737 u42 42) u50 50),(R u121 Z3144 121),Z4044⟩,⟨Z830,(R u101 Z1997 101),Z3498,Z4158⟩,⟨(R u85 Z1105 85),(R u110 Z2371 110),Z3863,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1189,Z2414,Z3905⟩,⟨(R Z400 u80 80),(R u32 Z1511 32),(R u114 Z2798 114),Z3984⟩,⟨Z594,Z1811,Z3241,Z4084⟩,⟨Z936,Z2053,Z3616,Z936⟩⟩,⟨⟨Z87,(R u121 Z1271 121),(R u110 Z2463 110),Z3924⟩,⟨(R Z484 u42 42),(R u32 Z1559 32),Z2852,Z4009⟩,⟨(R Z670 u69 69),(R u101 Z1890 101),Z3304,Z4105⟩,⟨(R (R Z1011 u28 28) u52 52),Z2170,Z3719,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z161,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2646 u123 123),Z3944⟩,⟨Z506,(R Z1603 u96 96),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4029⟩,⟨(R u32 (R u16 Z783 16) 32),(R u101 Z1941 101),Z3337,Z4136⟩,⟨(R u85 Z1065 85),(R u110 (R u101 Z2311 101) 110),Z3825,(R u85 Z1065 85)⟩⟩,⟨⟨Z191,Z1435,(R u116 Z2698 116),Z3964⟩,⟨Z545,(R u114 (R u106 Z1755 106) 114),(R (R (R Z3182 u46 46) u61 61) u64 64),Z4048⟩,⟨(R u85 (R u65 Z868 65) 85),Z2011,Z3512,Z4162⟩,⟨(R u85 Z1110 85),(R u110 Z2375 110),Z3874,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1200 32),Z2418,Z3911⟩,⟨(R Z404 u80 80),(R u32 Z1516 32),Z2812,Z3991⟩,⟨(R (R Z614 u80 80) u108 108),Z1817,(R Z3259 u123 123),Z4090⟩,⟨Z962,Z2058,Z3632,Z962⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1309 u25 25) u28 28),(R u116 (R u114 Z2580 114) 116),Z3930⟩,⟨Z491,Z1566,(R (R Z2880 u52 52) u64 64),Z4013⟩,⟨(R u110 Z715 110),(R u101 Z1895 101),(R Z3315 u96 96),Z4111⟩,⟨Z1021,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3737,Z1021⟩⟩,⟨⟨Z173,Z1384,(R u116 (R u114 Z2677 114) 116),Z3949⟩,⟨Z519,Z1659,Z3052,Z4033⟩,⟨(R u32 (R u16 Z789 16) 32),(R u37 Z1972 37),Z3352,Z4140⟩,⟨(R u85 Z1073 85),(R u110 Z2359 110),Z3829,(R u85 Z1073 85)⟩⟩,⟨⟨Z287,(R Z1442 u96 96),(R u101 (R u85 Z2736 85) 101),Z3969⟩,⟨Z550,Z1770,Z3193,Z4053⟩,⟨Z894,Z2029,Z3521,Z4166⟩,⟨(R u21 Z1142 21),Z2387,Z3883,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1167 85),Z2399,Z3896⟩,⟨Z334,(R u85 Z1488 85),Z2767,Z3977⟩,⟨Z557,Z1797,Z3211,Z4061⟩,⟨Z923,Z2043,Z3572,Z923⟩⟩,⟨⟨(R u65 Z63 65),Z1224,Z2426,Z3917⟩,⟨(R u65 Z443 65),Z1545,Z2832,Z3998⟩,⟨Z647,(R (R Z1842 u44 44) u52 52),Z3292,Z4097⟩,⟨Z981,(R u121 (R u106 Z2100 106) 121),Z3658,Z981⟩⟩,⟨⟨(R u65 Z128 65),(R Z1336 u122 122),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3937⟩,⟨Z499,Z1595,(R u116 Z2904 116),Z4018⟩,⟨Z767,(R u37 Z1908 37),Z3321,Z4128⟩,⟨(R u21 Z1044 21),(R (R Z2220 u108 108) u123 123),Z3784,(R u21 Z1044 21)⟩⟩,⟨⟨Z179,(R Z1393 u123 123),(R u116 (R u114 Z2685 114) 116),Z3957⟩,⟨Z532,(R u101 (R u65 Z1703 65) 101),(R u121 Z3137 121),Z4040⟩,⟨(R u32 (R u16 Z794 16) 32),(R u101 Z1988 101),Z3439,Z4153⟩,⟨(R u21 Z1083 21),(R u110 (R u106 Z2367 106) 110),Z3860,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1171 85),Z2411,Z3900⟩,⟨Z346,Z1500,Z2794,Z3981⟩,⟨Z565,Z1808,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4079⟩,⟨(R u114 Z928 114),Z2047,Z3579,(R u114 Z928 114)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1232 u96 96),Z2435,Z3921⟩,⟨Z459,(R u32 Z1554 32),Z2849,Z4004⟩,⟨(R Z666 u69 69),(R Z1866 u108 108),Z3298,Z4101⟩,⟨Z988,(R u106 Z2152 106),Z3680,Z988⟩⟩,⟨⟨Z141,(R Z1340 u122 122),(R u116 Z2627 116),Z3941⟩,⟨(R u106 Z503 106),Z1599,(R u121 Z2942 121),Z4024⟩,⟨(R Z775 u80 80),(R u110 (R u101 Z1936 101) 110),Z3327,Z4132⟩,⟨(R u85 Z1061 85),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3792,(R u85 Z1061 85)⟩⟩,⟨⟨Z185,Z1428,(R u116 (R u114 Z2689 114) 116),Z3961⟩,⟨Z542,(R u106 Z1749 106),Z3155,Z4045⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1998 101),Z3508,Z4159⟩,⟨(R u85 Z1107 85),(R u110 (R u106 Z2372 106) 110),Z3864,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1191 32),Z2415,Z3906⟩,⟨(R Z401 u80 80),(R u32 Z1512 32),Z2803,Z3985⟩,⟨Z599,Z1813,Z3247,Z4085⟩,⟨Z944,Z2055,Z3617,Z944⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1277 121),(R u110 Z2475 110),Z3926⟩,⟨Z486,(R u32 Z1560 32),Z2855,Z4010⟩,⟨Z671,(R u101 Z1891 101),Z3307,Z4107⟩,⟨(R (R Z1013 u28 28) u52 52),Z2188,Z3721,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z162,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u116 (R u114 Z2674 114) 116),Z3945⟩,⟨Z512,(R u32 (R u16 Z1609 16) 32),(R u58 (R u57 Z2947 57) 58),Z4030⟩,⟨(R u16 Z784 16),Z1958,Z3339,Z4137⟩,⟨(R u85 Z1066 85),(R u101 Z2316 101),Z3826,(R u85 Z1066 85)⟩⟩,⟨⟨Z284,Z1436,Z2700,Z3965⟩,⟨Z546,(R u114 Z1757 114),(R u110 Z3187 110),Z4049⟩,⟨(R u85 (R u65 Z873 65) 85),Z2017,Z3514,Z4163⟩,⟨(R u85 Z1111 85),(R u110 Z2379 110),Z3875,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1201,Z2420,Z3913⟩,⟨(R Z405 u80 80),Z1532,Z2813,Z3992⟩,⟨(R Z615 u108 108),Z1818,(R Z3260 u123 123),Z4092⟩,⟨Z967,Z2062,Z3641,Z967⟩⟩,⟨⟨(R u65 Z118 65),Z1319,(R u116 (R u114 Z2583 114) 116),Z3931⟩,⟨(R u106 Z495 106),Z1571,(R (R Z2881 u52 52) u64 64),Z4014⟩,⟨(R u110 Z717 110),(R u101 Z1896 101),(R Z3316 u96 96),Z4112⟩,⟨(R u116 Z1022 116),(R (R Z2195 u44 44) u59 59),Z3752,(R u116 Z1022 116)⟩⟩,⟨⟨Z175,(R Z1389 u123 123),(R u116 Z2679 116),Z3951⟩,⟨Z521,(R u37 (R u1 Z1666 1) 37),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4034⟩,⟨(R u16 Z790 16),Z1983,Z3359,Z4149⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u110 (R u106 Z2361 106) 110),Z3830,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z288,(R Z1445 u96 96),(R u101 (R u85 Z2742 85) 101),Z3971⟩,⟨Z551,Z1773,(R u110 Z3198 110),Z4055⟩,⟨Z897,Z2030,Z3524,Z4167⟩,⟨(R u85 Z1156 85),Z2388,Z3884,(R u85 Z1156 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
