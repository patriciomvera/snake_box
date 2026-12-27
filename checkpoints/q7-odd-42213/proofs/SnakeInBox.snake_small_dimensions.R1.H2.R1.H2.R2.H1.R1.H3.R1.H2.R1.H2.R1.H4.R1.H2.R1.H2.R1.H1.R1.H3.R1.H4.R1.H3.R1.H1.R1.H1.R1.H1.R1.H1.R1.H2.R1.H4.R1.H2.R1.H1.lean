import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449566) (lf 57349) (lf 57349)) (lf 7315267629) (lf 14966989007) (lf 2056437)) (node (node (lf 95667176464518) (lf 117659958689846) (lf 95667176464518) (lf 95667176464518)) (lf 33538661834773) (lf 9224371956933029675162) (lf 2089087)) (node (node (lf 102814874558611) (lf 126459138850916) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860085) (lf 59930162520133) (lf 3260711)) (node (lf 8412490009117514285188) (lf 125908377182341) (lf 68727060930661) (lf 3260783))) (node (node (node (lf 1335443) (lf 14362632278) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 132506252353741) (lf 16980549861)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424645268) (lf 123709890977949) (lf 141304358904033)) (node (node (lf 8117414155484147122316) (lf 139654083887216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971869) (lf 9003074085041038983332) (lf 3277119)) (node (lf 100616656707719) (lf 114912455614661) (lf 139104127590573) (lf 98965710602256))) (node (node (node (lf 13221798021) (lf 17046683683) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 9003002017000365523092) (lf 8523849851)) (node (node (lf 10537312389) (lf 1925320) (lf 10537312389) (lf 10537312389)) (lf 9076653869361651925158) (lf 53332690001951) (lf 3227913)) (node (lf 794641) (lf 69823216705591) (lf 9076870068535266164902) (lf 3195211)) (node (lf 468400752277372936) (lf 1794253) (lf 132507192058031) (lf 92369446043676))) (node (node (node (lf 1122313) (lf 13087703092) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 1745097) (lf 68727731888189)) (node (node (lf 10256632915856606773254) (lf 125358687682646) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4228341787) (lf 1843297) (lf 3244315)) (node (lf 55528088969221) (lf 565315) (lf 132506789404841) (lf 3293535)) (node (lf 385059) (lf 15906513101) (lf 141303419363565) (lf 1335326)))) (node (node (node (node (lf 286727) (lf 12080021539) (lf 286727) (lf 286727)) (lf 7315365933) (lf 16040845519) (lf 2056439)) (node (node (lf 2951695233922430500872) (lf 12214689846) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 32988906012692) (lf 68725718605909) (lf 69827176546366)) (node (node (lf 119859250946194) (lf 138553766936676) (lf 119859250946194) (lf 119859250946194)) (lf 8389107765) (lf 57731139018789) (lf 3195179)) (node (lf 56628003282983) (lf 1630279) (lf 68726792429645) (lf 3252619))) (node (node (node (lf 1409359877) (lf 15302156388) (lf 1409359877) (lf 1409359877)) (lf 7449468967) (lf 14698586323) (lf 16443547829)) (node (node (lf 1220629) (lf 1597547) (lf 1220629) (lf 1220629)) (lf 30239992635415) (lf 139103322218701) (lf 3162371)) (node (lf 6375596059) (lf 1135011022429847708) (lf 61029808365639) (lf 3195205)) (node (lf 127005875364007) (lf 8560226109437932765320) (lf 69826572574823) (lf 116557896908816))) (node (node (node (lf 2617434119) (lf 11274838056) (lf 2617434119) (lf 2617434119)) (lf 7583703087) (lf 6308945942) (lf 8523833403)) (node (node (lf 14295408773) (lf 17047289982) (lf 14295408773) (lf 14295408773)) (lf 9076653868811560468630) (lf 69825364451359) (lf 3178773)) (node (lf 319523) (lf 69823216672799) (lf 57731273498665) (lf 3342667)) (node (lf 128104447402149) (lf 1053962173398220994) (lf 140203773452495) (lf 13423050780))) (node (node (node (lf 11342520455) (lf 123157382692916) (lf 11342520455) (lf 11342520455)) (lf 3557187603) (lf 2040009) (lf 68727664771132)) (node (node (lf 12282159239) (lf 131955757547606) (lf 12282159239) (lf 12282159239)) (lf 12685107355) (lf 6510321745) (lf 3244321)) (node (lf 88255274378863047984037892) (lf 1630403) (lf 136904835899593) (lf 3195235)) (node (lf 876603) (lf 15906611405) (lf 141303419117745) (lf 548894)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 62128917192781) (lf 2056419)) (node (node (lf 1204243) (lf 139650191573046) (lf 1204243) (lf 1204243)) (lf 103916265447589) (lf 53332555767837) (lf 9445881521099734106334)) (node (node (lf 51131384569883) (lf 138553901154406) (lf 51131384569883) (lf 51131384569883)) (lf 68723570810925) (lf 468429893160960036) (lf 3326251)) (node (lf 56628540203047) (lf 127007486189767) (lf 110016824868412175078228012) (lf 3277179))) (node (node (node (lf 4630683653) (lf 1335403) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 14698569875) (lf 17114783975)) (node (node (lf 46732801187861) (lf 17046683715) (lf 46732801187861) (lf 46732801187861)) (lf 30239925518358) (lf 139103053652125) (lf 3252619)) (node (lf 253981) (lf 8523341883) (lf 495453140528414758) (lf 3342661)) (node (lf 8486285992611741450374) (lf 647235) (lf 69826438291535) (lf 126453501706256))) (node (node (node (lf 11208302727) (lf 123156577386536) (lf 11208302727) (lf 11208302727)) (lf 7583703085) (lf 14430150857) (lf 16980599003)) (node (node (lf 117110136283269) (lf 126458065109076) (lf 117110136283269) (lf 117110136283269)) (lf 12416639145) (lf 69825364353055) (lf 3326229)) (node (lf 1368227) (lf 140200551833775) (lf 66528037642341) (lf 3195229)) (node (lf 8560081976655523119240) (lf 7315529805) (lf 9372026984762365821102) (lf 125354795368476))) (node (node (node (lf 11342585993) (lf 131953475846196) (lf 11342585993) (lf 11342585993)) (lf 92484965266054652776169490) (lf 6241869851) (lf 141304224653501)) (node (node (lf 963870385950048390) (lf 125359358771296) (lf 963870385950048390) (lf 963870385950048390)) (lf 12550824091) (lf 17248821469) (lf 3195173)) (node (lf 125905692598437) (lf 55531042086981) (lf 909419) (lf 3178861)) (node (lf 1532077) (lf 6376005711) (lf 9445818464107209818288) (lf 14362001438)))) (node (node (node (node (lf 1597573) (lf 1638563) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 132505178595529) (lf 1859763)) (node (node (lf 3422740499) (lf 14228676692) (lf 3422740499) (lf 3422740499)) (lf 9002857885867424759972) (lf 51132995575837) (lf 9445881518900173848766)) (node (node (lf 121508719730843) (lf 16912449643) (lf 121508719730843) (lf 121508719730843)) (lf 139100906021045) (lf 9003074085041039229092) (lf 3195197)) (node (lf 88859811120685952352403462) (lf 127007486173319) (lf 139104396091597) (lf 9663922192))) (node (node (node (lf 11074117765) (lf 16643981347) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 6174711876) (lf 16577781943)) (node (node (lf 12147925139) (lf 15034024032) (lf 12147925139) (lf 12147925139)) (lf 135802102669479) (lf 1826911) (lf 3326211)) (node (lf 794655) (lf 4228243487) (lf 9076870068535266394310) (lf 3260743)) (node (lf 57727649128485) (lf 876635) (lf 110621361578709332567638062) (lf 139647641436176))) (node (node (node (lf 11208417415) (lf 131952670539816) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 1761481) (lf 16846119099)) (node (node (lf 47832446984211) (lf 136353669906516) (lf 47832446984211) (lf 47832446984211)) (lf 4228358203) (lf 140202833862863) (lf 3293463)) (node (lf 29140078370853) (lf 516157) (lf 132506789404901) (lf 3342685)) (node (lf 385069) (lf 7315628109) (lf 508967238281003088) (lf 136349911810076))) (node (node (node (lf 9887797112474236461060) (lf 12214362166) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12550856883) (lf 16846135515) (lf 9445872513900345000124)) (node (node (lf 1515657) (lf 131956428636256) (lf 1515657) (lf 1515657)) (lf 4094124085) (lf 106993846205060452603936802) (lf 3326245)) (node (lf 99517413499013) (lf 125908377215173) (lf 1958123) (lf 3342701)) (node (lf 1053944579064430754) (lf 5302181903) (lf 1007667) (lf 876574))))) (node (node (node (node (node (lf 155653) (lf 17046683678) (lf 155653) (lf 155653)) (lf 4094009381) (lf 16040730831) (lf 2007267)) (node (node (lf 113261375774854) (lf 123157516910646) (lf 113261375774854) (lf 113261375774854)) (lf 29140480991253) (lf 1810525) (lf 69827243532351)) (node (node (lf 120407060603027) (lf 15301697636) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860061) (lf 59930162520101) (lf 3309863)) (node (lf 1368103) (lf 7822338331541218279556) (lf 62129722662957) (lf 3285391))) (node (node (node (lf 1597587) (lf 15033172003) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 132506252353737) (lf 16980549845)) (node (node (lf 14161207443) (lf 15302418532) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 139103053766869) (lf 141304224686305)) (node (node (lf 990895282651824268) (lf 138555109113976) (lf 990895282651824268) (lf 990895282651824268)) (lf 139100905906333) (lf 1892455) (lf 3326271)) (node (lf 127005875314855) (lf 13490512069) (lf 8855504637150434525356) (lf 100065222246416))) (node (node (node (lf 7231862348606289805445) (lf 17046986878) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719401) (lf 1761367) (lf 8389615707)) (node (node (lf 12147990677) (lf 16107765872) (lf 12147990677) (lf 12147990677)) (lf 9076653869361651925142) (lf 69825498701855) (lf 3293449)) (node (lf 1297089471254331408) (lf 69823216705567) (lf 9076870067985174806694) (lf 3244363)) (node (lf 468400752277356552) (lf 1695939) (lf 140203907735759) (lf 98966515908636))) (node (node (node (lf 1188959098322862084) (lf 13423247412) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1466419) (lf 2040021) (lf 68726792364093)) (node (node (lf 10256777031044682629126) (lf 126458199326806) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8254906427) (lf 53332690051153) (lf 3326235)) (node (lf 55528894341157) (lf 581699) (lf 128108608430249) (lf 3318163)) (node (lf 483375) (lf 14832738501) (lf 132507192107217) (lf 11274616862)))) (node (node (node (node (lf 548871) (lf 12080930868) (lf 548871) (lf 548871)) (lf 3984766962290204639244) (lf 8781650092566125265038) (lf 2023651)) (node (node (lf 792713258540826760) (lf 131953610063926) (lf 792713258540826760) (lf 792713258540826760)) (lf 29140413874196) (lf 51133398294557) (lf 69827176415294)) (node (node (lf 1286173) (lf 139653278580836) (lf 1286173) (lf 1286173)) (lf 8389107757) (lf 59930162274341) (lf 3244331)) (node (lf 30239321546759) (lf 56630687948871) (lf 68726792429613) (lf 3187075))) (node (node (node (lf 2483101701) (lf 15435874339) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 14295916691) (lf 16443416757)) (node (node (lf 46731190509587) (lf 16107724912) (lf 46731190509587) (lf 46731190509587)) (lf 34638307581975) (lf 123709890863261) (lf 3187075)) (node (lf 4228112407) (lf 1564735) (lf 56631493189671) (lf 3227973)) (node (lf 127005338427527) (lf 647245) (lf 62129856897071) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 13087604776) (lf 4764917767) (lf 4764917767)) (lf 3288703017) (lf 5839044630) (lf 8255135803)) (node (node (lf 14295670933) (lf 117661971955796) (lf 14295670933) (lf 14295670933)) (lf 101717107974313) (lf 69825364418639) (lf 3227925)) (node (lf 417827) (lf 69823216607263) (lf 66528037642343) (lf 3178833)) (node (lf 101716705222823) (lf 1679437) (lf 140203773452463) (lf 116558702215196))) (node (node (node (lf 110512261111943) (lf 125356405981236) (lf 110512261111943) (lf 110512261111943)) (lf 3959873587) (lf 1117015867253227720) (lf 563017030879117372)) (node (node (lf 14429642887) (lf 136353804124246) (lf 14429642887) (lf 14429642887)) (lf 16845873339) (lf 53332622934096) (lf 3293473)) (node (lf 88255274414891845003001860) (lf 1728707) (lf 128108474212521) (lf 3228003)) (node (lf 10994736881380318609442) (lf 15906480269) (lf 9445818464107210014928) (lf 1597470)))) (node (node (node (node (lf 1106053) (lf 1335363) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 12396644407632502292496) (lf 2056403)) (node (node (lf 1543675923) (lf 1638467) (lf 1543675923) (lf 1543675923)) (lf 101716973625493) (lf 68725987057741) (lf 9445881521099734106302)) (node (node (lf 4093878293) (lf 139653412798566) (lf 4093878293) (lf 4093878293)) (lf 68723570745373) (lf 486444291670442020) (lf 3227955)) (node (lf 56628540137479) (lf 127008023060679) (lf 139104396091621) (lf 3309947))) (node (node (node (lf 4630814725) (lf 1925283) (lf 4630814725) (lf 4630814725)) (lf 11879702671) (lf 8043744303020015894674) (lf 17114783959)) (node (node (lf 46732801122309) (lf 17047249022) (lf 46732801122309) (lf 46732801122309)) (lf 34088551759894) (lf 9298167940976811344076) (lf 3260675)) (node (lf 6509813789) (lf 4228309039) (lf 468430992672604198) (lf 3162439)) (node (lf 8486322024707295297670) (lf 745551) (lf 69826438291503) (lf 15771762704))) (node (node (node (lf 13355786375) (lf 125355600674856) (lf 13355786375) (lf 13355786375)) (lf 3288670225) (lf 1761493) (lf 16980598971)) (node (node (lf 1237015) (lf 14227955796) (lf 1237015) (lf 1237015)) (lf 12416622761) (lf 105785658228184424664121374) (lf 3211543)) (node (lf 1466531) (lf 105015844192430) (lf 62129454227497) (lf 3244381)) (node (lf 8560118005452542083208) (lf 6241755205) (lf 1974385) (lf 126454307012636))) (node (node (node (lf 13490069641) (lf 136351522422836) (lf 13490069641) (lf 13490069641)) (lf 12282405043) (lf 8255168603) (lf 139104127525053)) (node (node (lf 1237141) (lf 126458870415456) (lf 1237141) (lf 1237141)) (lf 16845856923) (lf 1153045214564942032) (lf 3227941)) (node (lf 99517145063557) (lf 55531042021381) (lf 876643) (lf 3195245)) (node (lf 1925293) (lf 7449747535) (lf 9445818464106941382832) (lf 15033171998)))) (node (node (node (node (lf 1204359) (lf 14227767331) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 132506252353743) (lf 9224480056518695862450)) (node (node (lf 225194276496244755) (lf 14362001475) (lf 225194276496244755) (lf 225194276496244755)) (lf 9002857885867424759956) (lf 68725718556701) (lf 9408965512754617893054)) (node (node (lf 846763051944411276) (lf 17046683755) (lf 846763051944411276) (lf 846763051944411276)) (lf 139100906021021) (lf 8707908163813707907236) (lf 3309885)) (node (lf 100617059377319) (lf 127008023044231) (lf 139104396091565) (lf 9663963152))) (node (node (node (lf 13221601413) (lf 16644333688) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 6174711828) (lf 16577650871)) (node (node (lf 14295408787) (lf 15302459492) (lf 14295408787) (lf 14295408787)) (lf 105015642742935) (lf 53332690034775) (lf 3350935)) (node (lf 237585) (lf 8523341871) (lf 9076870068535266394278) (lf 3293511)) (node (lf 216195324652584968) (lf 12175328519692063703106) (lf 110621361574202983892762670) (lf 10469228572))) (node (node (node (lf 13355901063) (lf 138549740404776) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 2040023) (lf 9372081034554964132026)) (node (node (lf 47830836371463) (lf 138552693194836) (lf 47830836371463) (lf 47830836371463)) (lf 4094124083) (lf 140202699612375) (lf 3326231)) (node (lf 55528357437477) (lf 516145) (lf 128108608659657) (lf 3211615)) (node (lf 368675) (lf 6241755149) (lf 508967238281003056) (lf 138548935098396))) (node (node (node (lf 86321394720901) (lf 13087719478) (lf 86321394720901) (lf 86321394720901)) (lf 12282388627) (lf 14832853147) (lf 9445872513899808129212)) (node (node (lf 101165137297544) (lf 136354475212896) (lf 101165137297544) (lf 101165137297544)) (lf 4094124061) (lf 15504023779) (lf 3162407)) (node (lf 125906229502117) (lf 125907571875973) (lf 1925347) (lf 3162479)) (node (lf 1417261) (lf 7449862223) (lf 811059) (lf 1925150))))) (node (node (node (node (node (lf 286725) (lf 11274616867) (lf 286725) (lf 286725)) (lf 3020201997) (lf 14966972615) (lf 2007251)) (node (node (lf 3288473609) (lf 125356540198966) (lf 3288473609) (lf 3288473609)) (lf 33538661720085) (lf 53332555817045) (lf 69826438225983)) (node (node (lf 120409073885339) (lf 15772450916) (lf 120409073885339) (lf 120409073885339)) (lf 4094074925) (lf 55531981545509) (lf 3326247)) (node (lf 30239724216359) (lf 8412634141899923931268) (lf 68727060930637) (lf 3309935))) (node (node (node (lf 873787397950718084) (lf 15033720928) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 132505178546321) (lf 16980549813)) (node (node (lf 14161240211) (lf 15436636262) (lf 14161240211) (lf 14161240211)) (lf 34638307680295) (lf 139103053766813) (lf 1157564759124410592)) (node (node (lf 2080595991) (lf 139654620758136) (lf 2080595991) (lf 2080595991)) (lf 851282596235411612) (lf 61029942616135) (lf 3350935)) (node (lf 127004935774343) (lf 15638012103) (lf 9298240007368015970476) (lf 13087408144))) (node (node (node (lf 1543577607) (lf 98967321215016) (lf 1543577607) (lf 1543577607)) (lf 26941189333009) (lf 52232641372183) (lf 8389615675)) (node (node (lf 14295474325) (lf 16644636792) (lf 14295474325) (lf 14295474325)) (lf 9076626847213796245654) (lf 69825364451415) (lf 3326217)) (node (lf 1335331) (lf 34638307647519) (lf 1908841) (lf 3260747)) (node (lf 97318121824421) (lf 1794255) (lf 140203907735727) (lf 100066027552796))) (node (node (node (lf 1188972292462395396) (lf 116560312827956) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 3691421747) (lf 1843401) (lf 68727664902236)) (node (node (lf 12282159251) (lf 14362173526) (lf 12282159251) (lf 12282159251)) (lf 4501284810151336230938) (lf 6510338141) (lf 3178785)) (node (lf 55528894275589) (lf 811075) (lf 132506789388489) (lf 3342687)) (node (lf 876591) (lf 15906480325) (lf 132507192107185) (lf 12080021534)))) (node (node (node (node (lf 286739) (lf 12214255651) (lf 286739) (lf 286739)) (lf 11879686309) (lf 1712209) (lf 2023635)) (node (node (lf 936845489248256140) (lf 136351656640566) (lf 936845489248256140) (lf 936845489248256140)) (lf 32988905898004) (lf 53332555767885) (lf 69826371108926)) (node (node (lf 1946378261) (lf 15435915366) (lf 1946378261) (lf 1946378261)) (lf 8389107741) (lf 486445941139456068) (lf 3260715)) (node (lf 56628540153895) (lf 56630687883271) (lf 110016382146554406048989228) (lf 3195259))) (node (node (node (lf 4630585349) (lf 15436374118) (lf 4630585349) (lf 4630585349)) (lf 4058562945784431820814) (lf 14698602707) (lf 9298276040562678857908)) (node (node (lf 46732801122323) (lf 16644595832) (lf 46732801122323) (lf 46732801122323)) (lf 34088551858214) (lf 139103322218653) (lf 3195139)) (node (lf 6375596055) (lf 4228341815) (lf 61029808136231) (lf 3260741)) (node (lf 127005875298439) (lf 745549) (lf 69826572574799) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 13423149096) (lf 4765048839) (lf 4765048839)) (lf 26941055115281) (lf 122609976533143) (lf 114248139091603012690067514)) (node (node (lf 99516339626117) (lf 123159530176596) (lf 99516339626117) (lf 99516339626117)) (lf 12416639157) (lf 52232641437727) (lf 3277077)) (node (lf 811043) (lf 96114251522628260181950494) (lf 62129454243881) (lf 3342673)) (node (lf 6789194545579406164104) (lf 5436448837) (lf 131407143362735) (lf 117658213859356))) (node (node (node (lf 9731907717) (lf 126455917625396) (lf 9731907717) (lf 9731907717)) (lf 3691405331) (lf 6376104027) (lf 68726725247036)) (node (node (lf 14429905047) (lf 138552827412566) (lf 14429905047) (lf 14429905047)) (lf 12819325083) (lf 15101321437) (lf 3326241)) (node (lf 88255274414894044026257412) (lf 1859779) (lf 132506789159081) (lf 3309923)) (node (lf 1433773) (lf 1695823) (lf 9445818464107210014896) (lf 1638430)))) (node (node (node (node (lf 1204357) (lf 1597603) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 12396716465226540220432) (lf 2056371)) (node (node (lf 3422724115) (lf 1638595) (lf 3422724115) (lf 3422724115)) (lf 103915996881045) (lf 68725987057693) (lf 9445881521099733975230)) (node (node (lf 6241361941) (lf 16107044971) (lf 6241361941) (lf 6241361941)) (lf 95509714816837451367415836) (lf 486445941139210276) (lf 3277107)) (node (lf 88858040197222780681601030) (lf 127007083520135) (lf 132507057823949) (lf 3342715))) (node (node (node (lf 11074084997) (lf 16107044899) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 1744981) (lf 17114783927)) (node (node (lf 10182836931262867980292) (lf 14228717652) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 105015777091751) (lf 8265136760400524181660) (lf 3293443)) (node (lf 253969) (lf 4228309023) (lf 495453140528185382) (lf 3211591)) (node (lf 1384489) (lf 876623) (lf 110621361578709332567834702) (lf 136349106503696))) (node (node (node (lf 10134610055) (lf 126455112319016) (lf 10134610055) (lf 10134610055)) (lf 7583703081) (lf 15101255881) (lf 17114816731)) (node (node (lf 30238650327059) (lf 15772319828) (lf 30238650327059) (lf 30238650327059)) (lf 16711622837) (lf 140202833862875) (lf 3227927)) (node (lf 1859747) (lf 139650796044462) (lf 66527500738601) (lf 3277149)) (node (lf 8560118009301034123400) (lf 7315497029) (lf 62129856946225) (lf 10469859356))) (node (node (node (lf 110512261177481) (lf 138550545711156) (lf 110512261177481) (lf 110512261177481)) (lf 12550840499) (lf 549490837760466970) (lf 9445872513900345131228)) (node (node (lf 1237129) (lf 15033262176) (lf 1237129) (lf 1237129)) (lf 9224227824150620029082) (lf 1859683) (lf 3260709)) (node (lf 125906229469349) (lf 11953940561512599404548) (lf 1007723) (lf 3244397)) (node (lf 1532079) (lf 6375989319) (lf 9445818463007429755056) (lf 15301640222)))) (node (node (node (node (lf 1335431) (lf 14228414548) (lf 1335431) (lf 1335431)) (lf 8707709976289488437388) (lf 123709085556937) (lf 16712114405)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 9002839869819446395028) (lf 105181121531399715726917660) (lf 141304359002353)) (node (node (lf 990895282651873428) (lf 17047576702) (lf 990895282651873428) (lf 990895282651873428)) (lf 103915996946589) (lf 9003056068993060733092) (lf 3162431)) (node (lf 96218610196615) (lf 7896134315035445444742) (lf 132507057627309) (lf 10939924496))) (node (node (node (lf 11074183301) (lf 16912449571) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 5704810516) (lf 2039929)) (node (node (lf 99516339626131) (lf 15436677222) (lf 99516339626131) (lf 99516339626131)) (lf 135801968320663) (lf 53332690001999) (lf 3178761)) (node (lf 6509797393) (lf 8523341855) (lf 8781695141208057757862) (lf 3342663)) (node (lf 468400752277372964) (lf 1695949) (lf 140203907735783) (lf 10469269532))) (node (node (node (lf 13356032135) (lf 139649252048936) (lf 13356032135) (lf 13356032135)) (lf 97318390276241) (lf 15101239497) (lf 2072701)) (node (node (lf 47832447049751) (lf 139652204838996) (lf 47832447049751) (lf 47832447049751)) (lf 8254890043) (lf 140202699579599) (lf 3162395)) (node (lf 29139809902597) (lf 499761) (lf 128108608659625) (lf 3244383)) (node (lf 483373) (lf 14027432133) (lf 508967238012370992) (lf 139648446742556))) (node (node (node (lf 95118293082253) (lf 13423263798) (lf 95118293082253) (lf 95118293082253)) (lf 12550824083) (lf 14967070931) (lf 9335178535360133824700)) (node (node (lf 10404368998033204142098) (lf 138553498501216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389107771) (lf 8634112179769926238370) (lf 3211559)) (node (lf 125906229436549) (lf 125908377247941) (lf 2056427) (lf 3211631)) (node (lf 3288703013) (lf 6375989263) (lf 8188084274) (lf 16107044894))))) (node (node (node (node (node (lf 155655) (lf 11275624488) (lf 155655) (lf 155655)) (lf 7315234853) (lf 16040714439) (lf 2007219)) (node (node (lf 5435957257) (lf 126456051843126) (lf 5435957257) (lf 5435957257)) (lf 32988906012708) (lf 68725987057755) (lf 69827176546398)) (node (node (lf 102265051635858) (lf 131956697071716) (lf 102265051635858) (lf 102265051635858)) (lf 4094074909) (lf 59930430971973) (lf 3162411)) (node (lf 25841275035655) (lf 8412670172895966150788) (lf 68727060930605) (lf 3342703))) (node (node (node (lf 1089541) (lf 15301640227) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 132506252353681) (lf 16443547861)) (node (node (lf 7748434236364146507923) (lf 876611) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638307680279) (lf 139103322218709) (lf 1157563659344281824)) (node (node (lf 4228112411) (lf 139654889193596) (lf 4228112411) (lf 4228112411)) (lf 1135011022429913260) (lf 57731273252903) (lf 3178821)) (node (lf 100617059360903) (lf 13490495625) (lf 1957999) (lf 13422952464))) (node (node (node (lf 4764803079) (lf 100066832859176) (lf 4764803079) (lf 4764803079)) (lf 3288719377) (lf 6308945990) (lf 8523833435)) (node (node (lf 12147925125) (lf 16913072252) (lf 12147925125) (lf 12147925125)) (lf 9076653869361651826838) (lf 52232909938719) (lf 3244301)) (node (lf 303139) (lf 69823216672815) (lf 66527500755045) (lf 3293515)) (node (lf 92919941079177) (lf 1794243) (lf 132507191861423) (lf 13087506460))) (node (node (node (lf 9731907719) (lf 117659824472116) (lf 9731907719) (lf 9731907719)) (lf 3959857203) (lf 2040033) (lf 68727664902204)) (node (node (lf 14429642899) (lf 15772336214) (lf 14429642899) (lf 14429642899)) (lf 12819341499) (lf 6510338129) (lf 3211553)) (node (lf 88253503491431971867082756) (lf 1614019) (lf 132506789388457) (lf 3162467)) (node (lf 483363) (lf 13758931085) (lf 141303419347153) (lf 12214255646)))) (node (node (node (node (lf 548883) (lf 12215148598) (lf 548883) (lf 548883)) (lf 12685025453) (lf 62128917192783) (lf 2023603)) (node (node (lf 936845489248256136) (lf 138550679928886) (lf 936845489248256136) (lf 936845489248256136)) (lf 101716973740197) (lf 68725987057749) (lf 140204578824383)) (node (node (lf 33537051025429) (lf 131956831289446) (lf 33537051025429) (lf 33537051025429)) (lf 33538661785629) (lf 486445941139456036) (lf 3309867)) (node (lf 56627600613383) (lf 12027736546106338197510) (lf 110016824881924623630434348) (lf 3219847))) (node (node (node (lf 2483200005) (lf 1925155) (lf 2483200005) (lf 2483200005)) (lf 11879702695) (lf 14430134419) (lf 16712130743)) (node (node (lf 46731190509573) (lf 16913031292) (lf 46731190509573) (lf 46731190509573)) (lf 34088551858198) (lf 139103053717709) (lf 3227907)) (node (lf 6375858207) (lf 4228341791) (lf 495453140528414790) (lf 3293509)) (node (lf 6715398561535624495238) (lf 876621) (lf 69826572574767) (lf 125353990062096))) (node (node (node (lf 10134560903) (lf 117659019165736) (lf 10134560903) (lf 10134560903)) (lf 62125695672361) (lf 9076798001593970114710) (lf 17114833147)) (node (node (lf 117110136348821) (lf 125358553464916) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297269) (lf 69825364418591) (lf 3293461)) (node (lf 1351843) (lf 140200551866551) (lf 66527500754985) (lf 3178845)) (node (lf 8560118009301034123428) (lf 6241787981) (lf 8855513644349823500462) (lf 123155772080156))) (node (node (node (lf 11342520453) (lf 12080472116) (lf 11342520453) (lf 11342520453)) (lf 3959840787) (lf 8255152219) (lf 139105067180221)) (node (node (lf 118209782145171) (lf 139652339056726) (lf 118209782145171) (lf 118209782145171)) (lf 16845889723) (lf 15101305041) (lf 3178789)) (node (lf 99517413531813) (lf 1613893) (lf 893035) (lf 3342691)) (node (lf 1417379) (lf 5436465223) (lf 8892402629997261095088) (lf 14227767326)))) (node (node (node (node (lf 1335429) (lf 1638435) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 123709085573321) (lf 1859795)) (node (node (lf 1812127763) (lf 14227767363) (lf 1812127763) (lf 1812127763)) (lf 6936804533563976614036) (lf 68725718556749) (lf 9445881521099197104318)) (node (node (lf 6241624093) (lf 16108052592) (lf 6241624093) (lf 6241624093)) (lf 103916399665309) (lf 9003074085041039229124) (lf 3309875)) (node (lf 88859811084653856798556166) (lf 127008023109831) (lf 132507057823917) (lf 85771570872336))) (node (node (node (lf 13221568645) (lf 16107462768) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 51132995510293) (lf 16577781975)) (node (node (lf 10537312403) (lf 14362935382) (lf 10537312403) (lf 10537312403)) (lf 101717107859607) (lf 9298154428528259072156) (lf 3318163)) (node (lf 6509813777) (lf 8523341879) (lf 131407143297191) (lf 3227975)) (node (lf 26940786663461) (lf 745539) (lf 110620845065368920025317422) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 11275165736) (lf 11208351879) (lf 11208351879)) (lf 7583703057) (lf 1843415) (lf 17114816699)) (node (node (lf 47830836371475) (lf 131955623329876) (lf 47830836371475) (lf 47830836371475)) (lf 1116994424628740264) (lf 140202833862871) (lf 3277079)) (node (lf 1351717) (lf 4228358193) (lf 66528037642281) (lf 3293533)) (node (lf 8560118009301034107016) (lf 5167947789) (lf 62129722695729) (lf 131951865233436))) (node (node (node (lf 13490266249) (lf 139650057355316) (lf 13490266249) (lf 13490266249)) (lf 12148170899) (lf 14967087323) (lf 9445872513900345131196)) (node (node (lf 1515669) (lf 15772418144) (lf 1515669) (lf 1515669)) (lf 1548349) (lf 6913040483) (lf 3309861)) (node (lf 125905424130181) (lf 125907840344261) (lf 1941739) (lf 3309933)) (node (lf 1532067) (lf 7449731143) (lf 1007715) (lf 15435874334)))) (node (node (node (node (lf 1597575) (lf 14362001443) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 132505178579145) (lf 16712114357)) (node (node (lf 14161191059) (lf 15033172035) (lf 14161191059) (lf 14161191059)) (lf 9002857884217955877012) (lf 139103322218715) (lf 141304359002337)) (node (node (lf 990895282651873420) (lf 138554572243056) (lf 990895282651873420) (lf 990895282651873420)) (lf 139100905971885) (lf 9003074083391570215076) (lf 3211583)) (node (lf 127005338443943) (lf 8486466154191170060422) (lf 139104127590605) (lf 92368640737296))) (node (node (node (lf 13221666949) (lf 16912769148) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 117112149942421) (lf 2056315)) (node (node (lf 117110136283283) (lf 1638507) (lf 117110136283283) (lf 117110136283283)) (lf 7010591510958326464662) (lf 69825498701911) (lf 3211529)) (node (lf 794653) (lf 34638576148511) (lf 9076843046387410583718) (lf 3162443)) (node (lf 468396903785332744) (lf 1679555) (lf 132507192058063) (lf 10940022812))) (node (node (node (lf 7305658333200028598407) (lf 100067638165556) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833321) (lf 1843413) (lf 68727732019293)) (node (node (lf 47832446984199) (lf 123159664394326) (lf 47832446984199) (lf 47832446984199)) (lf 4228341811) (lf 1008928926708973774) (lf 3195163)) (node (lf 55528894308389) (lf 4161241136) (lf 132506789404873) (lf 3277151)) (node (lf 876589) (lf 14832771277) (lf 508966138500743216) (lf 286750))) (node (node (node (lf 918828891648401540) (lf 116560447045686) (lf 918828891648401540) (lf 918828891648401540)) (lf 1482805) (lf 14698569883) (lf 9445872510601273245884)) (node (node (lf 10404369013426501156891) (lf 139653010145376) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33539064504349) (lf 1876069) (lf 3227943)) (node (lf 6641602578041397330052) (lf 125907840311429) (lf 1941613) (lf 3244399)) (node (lf 4094042157) (lf 14027448519) (lf 2023669) (lf 16643981342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111a326c5750c99 0x222a494c38b097a 0xb1a495c8870a96 0xa8215fc2bf0c1e) (w 0xc7414bc2970c0e 0xb0a0bcc0cd02f2 0x5cc14b42a184e6 0x190434542c7819a)) (q (w 0x46a497c349125b 0xea2498c213042a 0x180433d49338ac6 0x8ec164467b8cfe) (w 0xc8c0fc83510d26 0x148233fc67b0636 0x14ea28dc51b0c06 0x1a42290c60f0c32))) (q (q (w 0xaba49ac60d0c26 0x24e634589378bf2 0x37449dc265055d 0x188c3278674927b) (w 0x24fe32086688c47 0x3744a0c4cf0891 0x8dc15a81b29287 0x1c063c18700928b)) (q (w 0x21c443a859310d5 0x236c2c988ce928f 0x13dc297494991ae 0x253623488b49297) (w 0x119c45c494f88c6 0x1194462495188d2 0x25444aac8fb12a7 0x25663c7874092af)))) (q (q (q (w 0x19e24adc64f0cf1 0x257634f864f063e 0x257e45c84611199 0x2586232845f1169) (w 0x116446f496392be 0x119445b49659172 0x25944b4c45712cf 0x25b62c9851692d7)) (q (w 0x25be464846511fd 0x25c63f684650fe5 0x1a2a4b9c64f0ced 0x1a7c4ad4975866e) (w 0x25e62a388f092ef 0x38236fc78f0dbd 0x32c3e5497b8da6 0x183c14d497d8f86))) (q (q (w 0x1f2423287ce92ff 0x260e132828a9303 0x1b624c2c5930cf5 0x1d8c3a346b78d6e) (w 0x1b660f583bb0e1e 0xa6a4c3c5c503f1 0x262e05f898984ee 0x1c424c6c16f052d)) (q (w 0xb0a388c1eb0d76 0x68415f498f8c6a 0x264e0d0805e9323 0x19e24cac5fb0a21) (w 0x7e24cbc3210c4a 0x1e2436a49998ca6 0x30c06288649337 0xb4442f40c592fa))))) (q (q (q (q (w 0xb34423497d908a 0x1f124bec97d05a6 0x1d724cec7c105a2 0x1b6a36ac6d50f12) (w 0x1d7607086db8d76 0x924cfc20d03f1 0x2222456c83b115a 0x19ea4d0c85705a2)) (q (w 0x924d1c4b10b32 0xc8414d49a584f6 0x26a61a781f8934f 0x26ae0a7815103a5) (w 0x20da4d6c57f0cf5 0xb124d7c9ab0ada 0x1c3c0f549b18c6a 0x158c0d281d48e1f))) (q (q (w 0x26d625689969367 0x18e41ca89a50589 0x181c33a49a58346 0x40c240467f8cfe) (w 0x97c0eb41038862 0x166c12f85f4936f 0x1f843f580249373 0x1fc407580e70fd7)) (q (w 0x9cc31289a681cf 0x3a4072802481d7 0x186a4d3c8b31122 0x4fc3e649bb88f2) (w 0x26fe09887f0937b 0x4e43f849c18f9a 0x271619b82ac9387 0x14724e3c15f050d)))) (q (q (q (w 0x196430d49c986f2 0xeec4ac877c9397 0x1a424e6c5b712b3 0x1e2435749cf8c9e) (w 0x16924e8c0110e16 0x274e28b851d042e 0x275618c831f03f1 0xa1a4ebc033037d)) (q (w 0x1e243a149d984ca 0x2776139829c93b7 0x145a4efc4bf088d 0xbdc14d49e18b3e) (w 0x27962fd82ac93c7 0x7e24f3c2650559 0x20a4f4c31b0646 0x57c28840838472))) (q (q (w 0x1ae635d86b893d7 0x186a35dc277014d 0x9e430d49ed8caa 0x10e41b7851693df) (w 0x262605e898893e3 0x154c4f9c15f0379 0x27de13c81f893eb 0x279a4fcc6410cc9)) (q (w 0x194430d49fb866e 0x27fe058843a93fb 0xc241444a018922 0xffc2ce83c89407) (w 0xffe1b485f30bda 0x16762f982110bd5 0x72e11781cb035d 0x199a502c65703f1)))))) (q (q (q (q (q (w 0x1abc0084a078b0e 0x10b44e546af8d62 0x282638887868d63 0xb0a505c3d50cc9) (w 0x28360a881a913ee 0x186a507c2730531 0x7e4506827905de 0x7e2508c1a902a2)) (q (w 0x27440f54a13833e 0x28560bd8a0e93a3 0x186a167c2cf13b9 0x1c2c0f549dd84fa) (w 0x285e2fb850c8e17 0x7e23a1c7430775 0x27d250cc31d062e 0x84c14d49f584aa))) (q (q (w 0x28762d085189437 0x1a2a50fc36f0879 0x288e4e28a218bf2 0x1aa635586a90021) (w 0x2812355c4c10fc9 0x10c430d4a058afa 0x289e1b78438944b 0x1f92514c33d0fe1)) (q (w 0xcd41594a2b867a 0x28be3278692945b 0x28220e5c1510395 0x1a2c11585b70662) (w 0x4e44014a098d0e 0x28ce13282b09463 0x199a51ac3810a39 0x1f40464a378612)))) (q (q (q (w 0x28e626087e6811b 0x28ee14485f90cd1 0x200236ec78b0db9 0x9ec30d4a3d8982) (w 0x4fc3e14a3f8856 0x290e09c88009483 0xd52522ca010fa1 0x4e43f141018202)) (q (w 0x292609c87ec948f 0x2922525c1390ff9 0x4e43f34a4d88d2 0x29460588288949f) (w 0x186a529c33d0d15 0x200a178c2f305e2 0x18407d4a5581ba 0x296611c808a94af))) (q (q (w 0x1fba52dc0d30895 0x4e43f24a5d8272 0x298609f87ca94bf 0x25d2531c57f0cd9) (w 0x1462532c4bf0c82 0x2542533c51d07ca 0xcd41af4951949a 0x29ae19a87f294d3)) (q (w 0x1fca536c0dd0fe5 0x294a537c7cf0262 0x17ec2874a53899e 0x126c21d4a718516) (w 0x17b253ac0b114e7 0x1f9a53bc5f307c2 0x7c41aa4a79899e 0x13ec29f4a7b83da))))) (q (q (q (q (w 0x29fe2e581f894fb 0xb12394c78f0e51 0xa5a540c05b00ba 0x101c2e84a8382ae) (w 0x16c42d986d8950b 0x16ce27d853a8b63 0x6c2497c4cf125d 0xb0c0a8822f01d2)) (q (w 0x16043334a878582 0x169c1c485429513 0x249c26788009517 0xa5a547c8ed151b) (w 0x6a41604a918186 0x2a562d385389527 0x19da54bc54f1179 0x8c44cf4a998b26))) (q (q (w 0x2a6e029853e933f 0x24b42678a730f75 0x180c30c8298953b 0x2a86318853e953f) (w 0x2a8e30186190539 0x42552c6370a85 0x18c429d46b98d72 0x156431b853e954f)) (q (w 0x15544834aa989f6 0x6b41624aab8aae 0x2abe26787ee955b 0x2ac644580dd0ff9) (w 0x26a21aac2e706a9 0x5f414e49a986a2 0x8ec1604ab38c52 0x193c1a88693156b)))) (q (q (q (w 0x8dc1624ab78c6a 0x17ca55cc2730542 0x2ae40fc4abb8836 0x14c255ec6090ca6) (w 0x18e45494abf89ee 0x2b0631c82a09527 0xd561508ab906a9 0xafa50dca1b0539)) (q (w 0x2b0e34681830656 0x186a541c2f71505 0x26a41504ac585d6 0x2b2627b8532958f) (w 0xa6a565c64114a5 0x2b1a1aac27306aa 0x2adc4ea4ac78c6a 0xddc28b4ab784e6))) (q (q (w 0xe2454a4acd8b2a 0x2b3e3208688952b 0x1a6434a85c51409 0xeec4ed872a95a3) (w 0x155c46149db86ea 0x200406e888e95a7 0x19d4308851e95ab 0x1a5c304869895af)) (q (w 0xe410a81808d2f 0x20e02b80828d33 0x196a34cc14f0d31 0x15e42e7457d8afa) (w 0x13f61b684fc8b9f 0x10ca1cec3690739 0xd9c1c3443386d6 0xe0e1b38382870f))))))) (q (q (q (q (q (q (w 0x6ba1c2c3670709 0x5440d941af82a2 0x6c60a881b08367 0x17421cfc369073d) (w 0x15dc2d145d18af2 0x15de2bb85a48b47 0x5fa0c0c14f0301 0x5444a2417f829e)) (q (w 0xb3e30f82ce8b4b 0x2a1232dc14f133d 0x15bc2c849458af2 0x163e2b7858e8b23) (w 0x6522c6c56f0b19 0x5240cc41958292 0x65e0a481968333 0xdd2138c14b04e1))) (q (q (w 0xd8c1c7437586c2 0x59e0a38166871f 0x16ea2dcc5710b71 0x15c42da45bb8ae2) (w 0x16de2b885b68b6b 0x5a227cc57309f1 0x51c0b64169828e 0x5ae0a3816a82db)) (q (w 0x26ca4aec62512b9 0x210c4d3406b80d6 0x269e31389c8933f 0x28d24d9c6211439) (w 0x37451646278c4e 0x28763108ad69393 0xffa506c6391419 0xda44d241f383e6)))) (q (q (q (w 0x16c62b885b087ff 0x19fa4d2c6391421 0x1ad4008467f8c9e 0x1ab635680108d6b) (w 0x7aa008c6b30021 0x1c240f546b38e0e 0x7ae38681ea8e0f 0x9c2384c71304e1)) (q (w 0x1c5c138470d8e2a 0x1c4e39f83ba84e3 0xeea38ac7410775 0x1d1c1dd47178e8a) (w 0xeee3a483ba8e7f 0x13e23a0c76b09f1 0x1da427c47458ede 0x1d263b684f88e8f))) (q (q (w 0x193227cc76709f1 0x1e5432647678f22 0x1dae3c6864c8ed3 0x1c72326c7930c99) (w 0x1e2c37d471d8f16 0x1cce3c587328df7 0x1aca3b6c78b0ef5 0x1e2c38946b38f16)) (q (w 0x13e63c584f88e27 0x1c62378c78f0de1 0x1e3c3a847198f1e 0x1dbe3c787728ea3) (w 0x1c1a356c78f0d59 0x1e3c38a47078f1e 0x1d1e3c787468e2b 0x1b023b5c78f0ed5))))) (q (q (q (q (w 0x1e2436546c18f12 0x1bce3c486f28d97 0x1caa37fc7890dfd 0x1e2439b472b8f12) (w 0x1c263c487088e6f 0x1bd23a0c7890e81 0x1e0c3c046f58f06 0x1cb63c1872c8ee7)) (q (w 0x4239cc7830e71 0x1e0c0f540118f06 0x1c5e3c1871683d7 0x1b3a361c7630d85) (w 0x1d8c37546cf8ec6 0x1cbe3b1872e8dd7 0x1d5a39dc7630e75 0x1d8c3b047578ec6))) (q (q (w 0x1ad63b186b48ec3 0x1c8a39fc7630e7d 0x1c9437c47238e4a 0x1b8e39286e28df3) (w 0x1b12382c7250e09 0x1c9436846c58e4a 0x1bb639286ec8da3 0x921e1c3c30049)) (q (w 0xd9c012436b86d6 0x1c96408802486cf 0x923b1c8a90049 0xdb4012436986d2) (w 0xefe1df802486db 0x921e3c3c70049 0x228c012477b9096 0x1e0e44a80248f03)))) (q (q (q (w 0x923c4c8990049 0x22cc012478b915e 0x1e3e45580248f1b 0x923c8c89d0049) (w 0x2294012479390f6 0x204645080248f2b 0x92425c8610049 0x1f1c01247a58f4a)) (q (w 0x8e01183c8804b 0xf223e3c8150791 0x7c1e440198032 0xf2641987c6803f) (w 0x1c9227ec15509f9 0x20c43b14725828a 0xdb60aa836c8ec7 0x1d223a2c14d0e89))) (q (q (w 0x53427c4749829a 0x1d1e0a6874689f3 0x1dea3a0c14d0e81 0x20a43c0477b900e) (w 0x1e0e40c87828f03 0x1e2a3c4c81d0f11 0x210c3c6478b907e 0x1e3e41b878e8f1b)) (q (w 0x1e4a3c8c8210f21 0x20b43ca4793901e 0x1f1e41288108f2b 0x1e92408c80b1095) (w 0x1efc012479d8f3a 0x1e9650682be804b 0x29c233fc6350cfd 0x15fc28f481582be)))))) (q (q (q (q (q (w 0x57c28a48338cda 0x57c4ca82869097 0xc1c18487da90c3 0x22562aa88ba90f7) (w 0x2266134826713a1 0x2276146828902ba 0x286c450c0350301 0x3941b348a3853a)) (q (w 0x37415748a581d2 0x14fa455c3351153 0x22ce0d188af8c72 0x17d4329825f0649) (w 0x18842c9867b0cea 0x10842f549958ace 0x2b0c55f4a0d8b2a 0x86433c4a118b52))) (q (q (w 0xca414d4a2d8b46 0x28d630a86571436 0x263a538c2650511 0x16f42f64a859352) (w 0xd4a56bc5611587 0x193c4e78695047e 0x1334263873e86a7 0x2b6e13288aa95b3)) (q (w 0x9cc56ec1730539 0x15444354adf8c4a 0x15444904ae190e2 0x15444454ae39216) (w 0x154445d4ae5910a 0x28d63008a3495cf 0x2ba62a38551121d 0x196a516ca2d0ce9)))) (q (q (q (w 0x7540e982c1069e 0x18d42de85610a42 0x68c29d4aeb8346 0x159c27d8aed8b7a) (w 0x1a640914aef8c6a 0x17dc3324af1852e 0x8444cc4af38a1e 0x2742108c67b0cf2)) (q (w 0x1a524ccc189031e 0x85c0c04af58c9e 0x185414c829b007a 0x14c201ec67b0cf2) (w 0x60627b85a9031a 0x103e20784110775 0x2afa04bc09701f9 0x15c42ed4411831a))) (q (q (w 0x51c0de4af78ade 0x1ddc2c84af98292 0x139421d45918e7e 0x2bf613682ae95f7) (w 0x6f257fc4850871 0x2bd2580c5050332 0x120c4d64b038c66 0x2c1e2d385dc960b)) (q (w 0x19e2584c5010bf9 0xcf43ff4b0b8ca6 0x2c3e19a87f0961b 0xab2588c3e90cf1) (w 0x62c1584b138bf2 0x6400f878c962b 0x120c21d4b17923a 0x2c6e1a1868a9633))))) (q (q (q (q (w 0x51c0a6850f104d 0x2c7e084811e963b 0x15bc2ba86671231 0x2c8e3208a889643) (w 0x19a2592c5750cc9 0x2ca61818b278c8a 0x2cae11182250d11 0x1a32596c3610871)) (q (w 0x1a22597c223044a 0x163a598c5750ae2 0x2cce2b787130ee2 0x2c4c5954b358402) (w 0x1452589c2230442 0x8042c74b378062 0x2cee34e89ce9673 0x16f44e74b3d8b7a))) (q (q (w 0x2d062b9850e967f 0x14ca5a1c69d1605 0x8841594b458bf6 0x15bc5924b478446) (w 0x2d2627b85fc964b 0x2d2e0a48147037d 0x10e25a6c1ff0cd9 0xbf45934b4f86e2)) (q (w 0x2d4e025853296a3 0x2d561128221157d 0x2d4a5abc4f70a1d 0x16f42f94b538092) (w 0x2cde0b08b3696b3 0x2d6e1e983d90a29 0x2d7614f86150cf1 0x15bc59c87110ef1)))) (q (q (q (w 0x15d42b8868696bf 0xcc4324868a96c3 0x2d961ec850c96c7 0x17ba5aec62516b9) (w 0xe4c29c4b67884a 0x1ff25b4c5bd0abe 0x13dc5a94b6b8d3a 0x2db619087ba96a7)) (q (w 0x2d025b7c4250751 0x140c2fe4b418ade 0x285c33345038cbe 0x2dc60208366942f) (w 0x1e025b9c02f037d 0x2dd600c8023003e 0x2d325bbc3d50775 0x16f43534b4d8402))) (q (q (w 0x1a2a5bcc6950d36 0x53c5b84b7b8656 0x14560ab851496e3 0x19b25bec3cd0871) (w 0x15cc2864b7f8a16 0x19243444b818ade 0x2e162e189ce9707 0x189418f859b12e5)) (q (w 0x2e2601187ea970f 0x256e312869d12b5 0x87603e859b0439 0x14ea5c5c6430cd1) (w 0x1c3a5c6c55f0b7a 0x14ea5c7c2430496 0x2e1a5c8c5c10352 0x7c3c84b938d3a)))))))) (q (q (q (q (q (q (q (w 0x239e47380230032 0x1a52390c7210699 0x193c34e8b871352 0x43e0878474970f) (w 0x152420883f70a65 0x29da5cac18d09ee 0x7e25cbc55f0b7a 0x194c29f85390476)) (q (w 0x19ec33c859b0c22 0x2e6e32986769733 0x2dc25cec5c10a81 0xc845ae4b9f803e) (w 0x24740118b169743 0x2c5e2d3868c923b 0x1a6a5d1c4830871 0x53c14c4ba5880e))) (q (q (w 0x185414e4ba782a6 0x113c30b853e9753 0x2eb6247888e9757 0x1e3a5d7c48f0871) (w 0x2ec648b8023003e 0x24e25d9c6430cc9 0x15ec27e4939866e 0x15ee320868689fb)) (q (w 0x12be2cc84af0c45 0x33e0678a190535 0x1dda311c3e50709 0x2ed62c683750e5e) (w 0x2ede21d82090062 0xab25dcc1b303a1 0xac25ddc3330322 0x18cc5b441938326)))) (q (q (q (w 0x2bb62b08aec96d3 0x17dc34d85a70a61 0xe725dec6690c7e 0x113602d8405089a) (w 0x16325dfc0a10211 0x3825e0c6b30ee2 0xa6a5e1c0110dae 0x18d45174bc58186)) (q (w 0x2f263518674978f 0x2ab25e5c5930ce9 0x160450b4aad8c72 0x2a6e0288a9a979b) (w 0x21625e7c3091799 0x1a325e8c8530aa2 0x3742244bd38b52 0x2f5e551851c97ab))) (q (q (w 0x2f66354872706e9 0xa6a5edc3f7071d 0x5ec28c4bdd8c56 0x13ec28c4bdf8b2e) (w 0x2ad611f8ab497c3 0x6c25f1c4090b9d 0x2ad45024be580b2 0x2f9e4d486970d2a)) (q (w 0x286a5f4c4230be9 0xc7450a4beb8152 0x2fb6236843a942b 0x2fbe0a4814b0559) (w 0x1fa25f8c1390fd1 0x2fce1b1844b01ba 0x226a5fac1eb0ecd 0x13ca5fbcbf308ae))))) (q (q (q (q (w 0x2fee3518bf9884e 0x21e45f88bf7113d 0xe461c8853890f3 0xa5a5f8c6310b92) (w 0x1a425fbc2d302ea 0x2ffe3188bfd8b7a 0x1a5a600c41b0031 0x17f2601c5c309b2)) (q (w 0x1bcc0b44c058c82 0xb5616a829a980f 0xb52604c07101f5 0xbb434a42d58c3e) (w 0xc245444c0b85e6 0x303e26787e8981b 0x1472608c5930a31 0xcdc1574c138706))) (q (q (w 0xcdc3464c1584ca 0x2f2e3108bca982f 0xe5427d81a51541 0x306e13285fc9833) (w 0x10f260ec1750539 0x8d42f54c1f8152 0x2e6e2c98b9a9843 0x15da611c2310be1)) (q (w 0x13ec28e4c258436 0x2a663108a98984f 0x1202614c33706bd 0x1a5a615c4d50caa) (w 0x1502616c4010806 0x281a617c6370726 0x9542ee4a078616 0x30ce184866c9863)))) (q (q (q (w 0xa1a61ac363088d 0x13043f44c378612 0x30e619089848fd3 0x30ee32783211531) (w 0xb1261ec1570a35 0x68c0e94c3f84f6 0x310e195835e9883 0x382622c3630895)) (q (w 0x2c1d884d30daa 0x21e415183b7001e 0xd8c2258447025a 0x227c22b889b0d02) (w 0x1164449400b8fd2 0x226c0058446801f 0x111a005c363001e 0x226a1d8c363181e))) (q (q (w 0x2c45883b1001e 0x3e35189848017 0x193c2c9869d0ce9 0x68c16243b18c42) (w 0x32c315829c876f 0x1fa6241867c8dab 0x9cc449c6290539 0x5d405c829c981f)) (q (w 0x13645c24c478c52 0x3126171835e970b 0xa6a625c6ff0331 0x5d46074c4d8596) (w 0x8c3c44c4f8596 0x235646a801f0032 0x314605c80c70f11 0xac4196809313a1)))))) (q (q (q (q (q (w 0x17424e8c2ad1776 0x9d414c4c53846a 0x96c2f64c5582ea 0x315e33d89e90b82) (w 0x31660cf825b03a9 0x14e262dc6390581 0x11b41dd4c5d8c62 0x18e44f74c5f87b2)) (q (w 0x16f4318854093df 0xd041a386d898c3 0x3196020817e98c7 0x1e62633c4fb1165) (w 0x1ae2634c1410272 0x2f1a635c0ad0166 0xb9c0fc4bc79352 0x19e433a821918db))) (q (q (w 0x245c00c8bb098df 0x226644c8288922f 0x286a5d8c3110cd1 0x1cc2354c71818e) (w 0xcc5e14c7381f6 0xa24146826504d2 0xe4c53e4bc3886e 0x2b4c555854f121e)) (q (w 0x15746334a7d8a8a 0x140c1038bc098cf 0x2f06334866707b2 0x1bcc06f8b1502d1) (w 0x2c56387870b0d6a 0x112463584730ed1 0x31d629585fd0512 0x125c63bc2070cd9)))) (q (q (q (w 0x31ac35a83bb0e1e 0xa2414380b3015a 0x17f423983f518ea 0x31d6224844b0a56) (w 0x31d4182830917e9 0x112c29585fd08e6 0x31dc1434bf58892 0x1342254c758622)) (q (w 0xe3a63cc0df0562 0x13043ef4c7b87de 0x208a63fc44918fb 0x52c61b4c8188ce) (w 0x1cfc3264c83828e 0x321e09c87de990b 0x4e44114c819902 0x201462788269913))) (q (q (w 0x2be2645c54f0a8e 0x3943924c8d84aa 0x1c940638ab2991f 0x324613980e901ca) (w 0x10ea649c1310f79 0x160458e4beb97d6 0x20ac2d48530992b 0x1104241893e992f)) (q (w 0x18ac065829b05ee 0x5340a585fc9933 0x34456e4c9b8c82 0x26a416040d18c56) (w 0x51414e8a1b0392 0xb2c31a8273105e 0x327609f88228393 0x18c2dc876d0d79))))) (q (q (q (q (w 0x14cc3b6c25307ee 0x20ac57c81bf0a62 0x140a485d30abe 0x7840a681470012) (w 0x323441a4c9f8a8a 0x326e64d8545193e 0x15b44138c951069 0x151464d88050ad6)) (q (w 0x31c0d08724992b 0x32446278c47058a 0x325440b4c9b84e6 0x205c2b18c96992b) (w 0x325e2a2814d0292 0xb1264fc56d102d 0x31c39281a101d2 0x9cc31a81c90172))) (q (q (w 0xb2c64a883d0c4a 0x72464b88408393 0x205a0e4cc9f106a 0x2be412a88350aca) (w 0x325e0e488050a8a 0x18c2c7876f0d7d 0x209c58e851107aa 0x9541298c97193f)) (q (w 0x140a48af9037e 0x76c0a681470012 0x15140e48805192a 0x240028c9e8393) (w 0x76e0ed814d028e 0x2b7e16580c715bd 0x2c72647c0e9191d 0x20f4241867d0afe)))) (q (q (q (w 0x209c2a38a9d0876 0x74c195829502ea 0x1c940d08069057e 0x2e406180c71036) (w 0x320441c80a90196 0x18242ff82cb0392 0x18ec40f86351082 0x3ea54ec6391056)) (q (w 0xb2c40b8b1d80ee 0x31c56e4a9d953a 0x9cc2ff8a9d191e 0x12e45de4a9d8596) (w 0x1ef4420849b0892 0x66c2a38a191282 0x20f417b882b0576 0x206c14b8c4103a6))) (q (q (w 0x31c0b9806f15be 0x323c40f87df01a2 0x5140a480d301da 0x209c0e48273105e) (w 0x20e41658a9d1936 0x83c6364add9902 0x5cc037829703ae 0x205a5dec82f028a)) (q (w 0xca410781d700ee 0xa5c3128a1905ce 0x7244178145053a 0x9cc56e82a11572) (w 0x29a636c2cb153a 0x7e417683550c0a 0x1c94636816f158e 0x7244178145177a))))))) (q (q (q (q (q (q (w 0xb140d082a11572 0xb2c54e827315ba 0x31b60638724977b 0x6845de8c958172) (w 0x9cc54e8add058a 0x25043ef4a9d8596 0x18d442082bf01a6 0x6fa56ec63b103e)) (q (w 0x51c0a482bd14ae 0x20ac6458a9d100a 0xaf664088390c72 0x24b441e80eb1925) (w 0x2b7419587df099e 0x18ec420881f057a 0x250442042bd8c6a 0x9543b64a5786a2))) (q (q (w 0x2be40df85310a66 0x2400281491282 0x20ac0f0814d028e 0x155452b82c10352) (w 0x3b440f8c91104e 0x201455c80d30fbe 0x9cc6408839153a 0x12e422442bd857a)) (q (w 0x16ce0d485b28edb 0x150404e805b18d9 0x18e40d48ab51572 0x295e15e81c904e6) (w 0x17a56ecb67102d 0x6fc29980610712 0x323c39282bf047a 0x51c0a480b9018e)))) (q (q (q (w 0x20ac2a782bd029a 0x2014640883914ae 0x69c64a4725953a 0x2aa20d3c2bd0e4a) (w 0x29f440b88270726 0x69a15ec5570aaa 0x27f401141a7859a 0x145c5b88377085e)) (q (w 0x208a392c5930a32 0x1a1c22a87df0986 0x16fc392883d0c82 0x6b429c88410b4e) (w 0x20bc15e839316d2 0x155441384fb0c72 0x20d440b854f1056 0x301442042bd8aae))) (q (q (w 0x1c960a6814b0b7a 0x5340a5863f0bf9 0x1a8463e882294af 0x190425c8841126a) (w 0x295c30d85fd088e 0x52c39285390712 0x20ac27d8639029a 0x207c2ab88350a9e)) (q (w 0x15544138629057a 0x20e40e48a9d100a 0x10e215ec2731902 0x206c32987258fd2) (w 0x5ec1b7837903f2 0x27542c985190a2e 0x20bc0a282bd107a 0x13ec0e48629034e))))) (q (q (q (q (w 0x153c4158555104e 0x20142ab8835102e 0x5166408839153a 0x3274047c427011d) (w 0x95412988350f36 0x325406180570f7a 0x6fc0308af90482 0x20140a281470292)) (q (w 0xb3413982c5153a 0x5240df806101f6 0x2a744028145028e 0x164c41341a7859a) (w 0x15fc2328b570d4a 0x1e6c21285f30bde 0x169c2d4883504a6 0x21044158531102e))) (q (q (w 0x5340d386350c72 0x320457c82410392 0x20140a281470292 0x169c56e41a7953a) (w 0xaf60a681490a62 0x16f42f686a11911 0x1e6c42082bd1056 0x9541298941106a)) (q (w 0x207c287857f0482 0x324407688270fbe 0x51c16681a701a6 0x51457c81c9029a) (w 0x2da20a2ca9d100a 0x155c64641a789f6 0xaf60bd89b28393 0x1a962de8631145d)))) (q (q (q (w 0x1e1c3f4c6c500c5 0x6fc57c85b904a6 0x153c29885330716 0x2fbc19a87de8a67) (w 0x14ca0a2c145101a 0x51c00480050292 0x1e6a002c1e1029a 0xe0a0f0c4250282)) (q (w 0x12fc343453387ca 0x123c21d47df8c82 0x21062c68666905f 0xe724a0c19f1739) (w 0x3ea52bc53b080e 0x202253ec0e900d2 0x22ca54ec1451906 0x119440b4a5794ae))) (q (q (w 0x26b617b89ac9553 0x2b761f5821b0b45 0x2d9e07d80d318fd 0x11aa5cec81700ee) (w 0x208a5dec0fb00ee 0xe9c28b4b9d973a 0x20ac310859309f6 0x153c4138817106a)) (q (w 0x6fc2a285550aae 0x2d9c0a3814900c2 0x2a7441e8b9d100a 0xe3a1d3c8231072) (w 0x1dac00288278e6a 0x112425f83f50976 0x2a740f380090896 0x1d743b440058392)))))) (q (q (q (q (q (w 0x2425f84c10976 0x19f2004c1e7001a 0xf9c1c386210b26 0x10e424181230076) (w 0x76a006c43506de 0x15945a58af904a6 0x7841c483a90a8a 0x11ac0028009088e)) (q (w 0x208c21a8a9d0886 0x1641c81c9106a 0x94c40b80730f35 0x3400280610376) (w 0x52415181c9106a 0x17f431f8a9d107a 0x51c14382f7029a 0x20244118a010f7a))) (q (q (w 0x52c41c8aa9028a 0x5141d3880505ae 0xd645f740059552 0xa1c00282d1101a) (w 0x2aa40a58147074e 0xa2a002c1451012 0x51440481470296 0x1664080050152)) (q (w 0x1440d8461102d 0x2631c85b2800b 0xe0a0a2c2f71609 0x166c33d41478082) (w 0x321c22b88228293 0x1d22002c005103e 0xd943a0414b86ca 0x6ee1b28744829b)))) (q (q (q (w 0x1d1a0e4c36509f1 0xfac61241db86ca 0x79e34e86a483c3 0x2b221b2c0cb18a1) (w 0x151c55f43878a8e 0x13e62a38b52874f 0x28522d9c63115d9 0x18845cd46a58c52)) (q (w 0x1d1634e8c3a8e83 0x317a3a3c56118b1 0x18a462a47498ade 0x1e6e1698c468ebb) (w 0x29f23dec5611281 0x15340c0480585a2 0x20263278a348303 0x2d3a406c54716ad))) (q (q (w 0x15bc2c84817892e 0x206e31a8b868b23 0xf2067c62b019d 0x18d45f3403d8c4a) (w 0x208e3188b78903f 0x1502415c56118ad 0x1e6a29ec53d0c16 0x1524208454184ee)) (q (w 0x1e6e1e78b7c8823 0x240241ac49716f9 0x1ec241cc54f0aaa 0x260a3d8c7af0a8e) (w 0x12341dd483d82be 0x13dc4f54941890a 0x28562568c3893d7 0x213251ac023173d))))) (q (q (q (q (w 0x151c4f54a7d952e 0x19ec56e8122953b 0x172426c86909553 0xa2a564c6010bfe) (w 0x145ec4add82ca 0x2be634f89ce95db 0x19d2582c6a117f1 0x6341584b4b9632)) (q (w 0x2d9e1f2867a96a7 0xab20a3c3e3028d 0x14c25bcc2d905b6 0x24145ba49e593ca) (w 0x193c31a861a96eb 0x166c18f867a96fb 0x127c2548b74970f 0x8646378ad09737))) (q (q (w 0x2dd426a89cf0b8a 0x2e6c4bb86750b32 0x193c4148905170a 0x2e6e0248534920b) (w 0x74a5cec2d31789 0x21725cfc0690342 0x1d6c2694bd98aaa 0x22c448d8be78e2a)) (q (w 0xeec244843897df 0x1435c8aed17f3 0x36413682b0980b 0x125c5058438984b) (w 0x30e611485ba9417 0x1435486c90169 0x311e1698bbc9877 0x5b2628c1fd02d9)))) (q (q (q (w 0x13044774c558dde 0x12fc4014c578986 0x230a62bcc570fe2 0x13dc4794ae795ce) (w 0x317e07287c698b3 0x31b63cc813d0f75 0x31b409981370f2d 0x15e62bc8a7e826f)) (q (w 0x1e723cbc6310a86 0x1ecc00f80190046 0x36406f8c3a8f67 0x108425584f294ff) (w 0x88411485dc98db 0x1774100859098fb 0x9cc6264c7f8bb2 0x32061858668989b))) (q (q (w 0xabc156804901c5 0x191c262868681c7 0x321e49b86889907 0x1b62644c73d071d) (w 0x322e00284c50996 0x28b651685a10ce9 0x16c2504c0051411 0x1444e45b1800a)) (q (w 0x26660028998913b 0x42354c0050d51 0x143564011800a 0x1ae600286b88d5b) (w 0x1ad2357c0050d5d 0x1438746b5800a 0x1c4600287108e1f 0x1aca385c0050e15))))))))) (q (q (q (q (q (q (q (q (w 0x1438346b3800a 0x7ae00281ea8e0f 0x2e3a36cc0050db1 0x145af4b8f800a) (w 0x2fd60028bf496bf 0x318a4e8c00513a1 0x145e14c63800a 0x226600288989787)) (q (w 0x31aa5e0c0051781 0x1458a4c6b800a 0x2c5623b84de800b 0x65a646c309127d) (w 0x221a647c6b50e06 0x223a648c8850a8e 0x1ad43874c9385a2 0x325e29082c4992b))) (q (q (w 0x13ec0d1855d0a75 0xb140cd81f89937 0x327630486150ca6 0x85e10b820d0bdd) (w 0x1bda64fc6a90d79 0x1a32650c1690d6a 0x11bc6424ca38996 0x1a32642c5fd0876)) (q (w 0x1d9e2fe8767097e 0x8c00c801f0f8d 0x107c2f54ca591ee 0x1ae41dd4ca78b32) (w 0x2d9a655c3ef1953 0xd40e74b6787c6 0x158c29d4cad83aa 0x48a657c6190c1e)))) (q (q (q (w 0x284a658c21b0432 0x32ce29e8a1382a2 0x328265ac2cd1571 0x32de1438289005e) (w 0x16b434383f10bb1 0x25ee356897a8b5b 0x283a65cc163050d 0x24c61d4a0f8596)) (q (w 0x12f425d87429977 0x32fe11285b6997b 0xafc542819b13ed 0x31c1668ab293ef) (w 0x330e4d4869a9983 0xeda528c30714a1 0xb2c06843b78c72 0x331631c8c9a81a3))) (q (q (w 0x14ea029c0530739 0x17429c4cc78ab2 0x1cdc1c74cc98a76 0x3b41624ccb8e86) (w 0x333e0c689e6999b 0x1b62668c0df1951 0x6340e04cd38b0e 0xb045f282c299ab)) (q (w 0x335e318869297cb 0x145a644c6b91911 0x1122632c51918ca 0x11941ce4cd981b2) (w 0x3376166829c99b7 0x11223fdc1390ff5 0x9cc1604cdf8256 0x338e22282b299c3))))) (q (q (q (q (w 0x339610182090a1d 0x339e13382691331 0x2d160c68b451389 0x1b62674c6b90e79) (w 0x33b617e8ceb8616 0x18a677c15d0385 0x37c2254c9f993e 0x1bcc3854cf1871a)) (q (w 0x190c244866499e7 0x33de4cc81bc99eb 0xcdc5a28ce31445 0x1c443c34b45831a) (w 0x33e6241812299c7 0x1fec47b84651181 0x230632086668ff7 0xa1a47bc1570519))) (q (q (w 0x1acc3b84cfb84ce 0x33fe29681be99fb 0x34060ad824b0385 0x340e0b083730a21) (w 0x34160c7838d070d 0x17f2683c02f0a21 0xfbc2234d098e12 0x1c2c0c586ae9a17)) (q (w 0x343e12a85de9a1b 0x1992688c25506bd 0xa82689c64308da 0x16c1ce4d158596) (w 0xc2c128835e9a2f 0x346e07e82e49a33 0x3fa68ec04d0d71 0x1c1c37e42e185c2)))) (q (q (q (w 0x34861e785de9a3f 0x65a691c5810bb1 0xcc43874d1f9a3e 0x13e42254d258676) (w 0x349e03f812289f3 0x311a694c3f70775 0x17dc2984d2b8186 0x34be0c68c249a5b)) (q (w 0x2f52698c18b1875 0x37c3574d338982 0x34de0db89e69a6b 0x4436b4d3986be) (w 0x60c4f340e381c6 0x2cc3574d3b8656 0x34fe1fb85dc9a7b 0xe3c023804d0381))) (q (q (w 0xfec1f885dc9a83 0x35160258cba9a87 0x351e0058449088e 0x176c3cd85831915) (w 0xcc419d86850bba 0x24c2254d4995ee 0x1b4439b80b51a82 0x352e00583bb0e86)) (q (w 0x353601481610385 0x320c2fe85af1601 0x1c5438280990c8e 0x350439a873d0d5a) (w 0x34fa2d7c04b06c2 0x111c57b85af1a16 0x2c06665844a8b5f 0xd7a685c0330385)))))) (q (q (q (q (q (w 0xfd422541138226 0x33a66748c7a9a7f 0x10e26a7c0df0d71 0xe342254d5195da) (w 0xdd423684389aa7 0x112a6aac7310776 0xe346abc1c1008a 0x3494651418f831e)) (q (w 0xd841ba89db0e5e 0xb7c16d835e9ab3 0x2d9421c4d5b84e2 0x1c342fe4b6586e2) (w 0x24126aec57503d2 0x242448586250c6a 0x16e2482c88511e2 0x6dc55f838707ee))) (q (q (w 0x1de43c38b39101a 0x12b45d04d5f96aa 0xdd45fc4ba18d46 0x16e42984bf98e62) (w 0x111c1fb857a9ac3 0xe3427c4d638996 0x1c5c3aa849c89f3 0x16f431889ce9acb)) (q (w 0x2cfe31c8b3e9acf 0x111a6b4c3b30939 0x32fc5c14d6b98f6 0x35be69284cb1adb) (w 0x15cc6ae4d718e16 0x1dfc6b6870a9ae7 0x2d942fb86888eff 0x35b63c383bb197e)))) (q (q (q (w 0x1df42fd8b650e29 0x2e0c32485b705ca 0x35b4371871101fa 0x2e2e2448b8a81fb) (w 0xeea07ec0fd17cd 0x35b635c8941169e 0x104461285711951 0xb7c1384d75831a)) (q (w 0x70c110819885bf 0x1340df4d77837e 0x35ee3a7849c9af3 0x35f60b681dd04e1) (w 0x35fe33e863f0d0d 0x23fc49086a31429 0x1d144484a159216 0x360644287c51116))) (q (q (w 0x1dc4420c6451081 0x360e24487130db2 0x6626c2c6450ccd 0x31440b681c103b2) (w 0x182429f4d879aee 0x362e3828d769b13 0x36363898d831af5 0x1a22420c2fd1081)) (q (w 0x6fc6c7c6490a5a 0x1bdc6288b8f06b6 0x80c341835e9b23 0x356c295816d0bfa) (w 0x1bdc6c881c10386 0x80e1fa86b51912 0x32226c8c64d0bf9 0xcdc5a282b30316))))) (q (q (q (q (w 0x311622583f5188a 0x63466a8c51037d 0x364e35a8c890dee 0x36564938a150fb9) (w 0x1fec40d87450f7d 0x6fc62881c09b2f 0x366e0168aec9b33 0xb1431c86351225)) (q (w 0x15bc2ba8a369b3b 0x3686183828c9b3f 0x14b43464da382be 0x369e01188109b4b) (w 0x1b626d4c3b90939 0xd8c2bd8b6107ee 0x36b61c586d89b57 0xeea6d7c6b504e1))) (q (q (w 0x131426586411416 0x6400f8da69b63 0x1a342378d289b4f 0x1ad4694cd250d16) (w 0x24b41158daa9b67 0x16bc2db4dab8af6 0xe3c39d8785171e 0x25ec04c85fd09ee)) (q (w 0x320c4ba8a530676 0x12c0058b630d16 0x112423783b3088e 0x34922d7c37307a6) (w 0x45c031835f1a02 0x1cfc3628b8f0276 0x35ec5b1800b0776 0x1fda6bdc00b0e26)))) (q (q (q (w 0xb3413982c30c72 0x36de0ad81bc9b6b 0x1c0c6948b8f0332 0x36d43f34d2996c6) (w 0x328c1958337067a 0x34c6bd83f70716 0x1124223804b07a6 0x2d241c74db986e6)) (q (w 0x1d0c35c87370132 0x15ec32083f70776 0x28ac6514b498096 0x2d246dc8d7b07ee) (w 0x10ec1e9800b0b5e 0xdcc22484470096 0x9546af45af887a 0x26435a86b91ab6))) (q (q (w 0xd7a5a4c4f70bfa 0x7641138315862a 0x94c0de819903c6 0x1b142828d7700c6) (w 0x1cf42fe87190e0a 0x32241c780990e6a 0x1c66025800b1692 0xc525a4c3d3088e)) (q (w 0x9ac5c781bd02b6 0x13dc0c685fd054e 0x36435a8c890e36 0x111c025800b1692) (w 0xecc237848b0912 0x2afa153c3730892 0x2cd42dc880d036e 0xb8c1af831584aa))))))) (q (q (q (q (q (q (w 0x17f464281e305f6 0x2641c7849d09ee 0x1ae439b874f0efa 0xeec3a187130e2a) (w 0x12c21d83d30016 0xf217dc43d06e6 0xb3431c8cb513aa 0x1fec44889131086)) (q (w 0x36740a88ac6807b 0x1c6e3fd82cd04e6 0x1c6c59ac46510f9 0x1c6c3e24b4992ba) (w 0x193c4ae89b51ab7 0x1aa406b88030d3e 0x120c069849d0e9e 0x36e635189209af7))) (q (q (w 0xf66188b49007a 0x1d3c5a4c1310939 0xf440080d70d52 0xf4c24180d30016) (w 0x13fc22484470096 0x1fb201ec2a706e6 0x36f65ea8dbb88ca 0xe2c1fb83ef007a)) (q (w 0x10ec21e82a705f6 0xf622384490b5e 0x286c0d680b90f8d 0x9cc38d8d9d18e2) (w 0x31c647988ff059a 0x31c44418bd50fe5 0xf447e862518e3 0x112406982fb0716)))) (q (q (q (w 0x10f42d782a7088e 0x1194431403d8876 0xf46dfc86905f7 0x6241158abe807b) (w 0x19845c7835f069a 0x26406b85fd0c8a 0xeec39f87230d72 0x1c8e02584f70716)) (q (w 0x30c55fc31d15e1 0x21f43e482cd0e36 0x2c391896f08ca 0x13fc1e9848301a6) (w 0x11242238dbd06e6 0x1c8a6e0c2a705f6 0x1c8e025838b1aea 0x16f429c860318e1))) (q (q (w 0x18c469188f90abe 0x332c47983ef07ee 0x21a445c88ff0e46 0xa9c01e8a731b82) (w 0xf4c069800b0b5e 0x111c02583890876 0xf621e83730892 0x446ae8d751911)) (q (w 0xee42b985fd0132 0xdcc01e8575076a 0x10ec21e83d30016 0xf622484470096) (w 0x320c1c785290bf9 0x18a153c3b308de 0x12741c58d870276 0x1b143a982a713b6))))) (q (q (q (q (w 0x1cac37d87330df2 0xdd404c87270e62 0x12c1e9800b15da 0x15942fa45af888e) (w 0x33fc66547238b26 0xfdc4ed802d0066 0x3aa638c4890af6 0x16ba67fc0c3059a)) (q (w 0xf4c0058aed01b2 0x16be22484470096 0x36b258bcb170a79 0x1c2c3848199054e) (w 0x1a32691c7070dfa 0x348c19b8b4517b6 0x2d8c1258b8f0e76 0xcc0e181bf0442))) (q (q (w 0x2c2d78003005a 0x1124223804b07a6 0x12c1e9800b18e2 0x25da2d7c449088e) (w 0x276c245880316da 0x18941e984830716 0x18c09d8d7a96db 0x2db41c78d870766)) (q (w 0x36406b88010fca 0x1bec005804b15da 0x1b1437c87270e66 0x1fcc1e983750e62) (w 0xf4c0058aed01ae 0xb344d84b6d8096 0x2f6c6c0888e97b7 0x193c5e54c719b2a)))) (q (q (q (w 0x21c46aec69f1a47 0x35ee43a887710d6 0x122c2fe826318e1 0x4c40704c7188de) (w 0x1d3c4cd8dad893a 0x1d3e00587130e86 0x6ea4cdcd7b10d1 0x35ee0df852b1b16)) (q (w 0x1c0c3a886b71b59 0x1d3c1c58d770dfa 0x12c0698d7b18e2 0x70c12a81bf0306) (w 0x17f439d814a8e9f 0x1d461d9846f071e 0x23e4638c55b18c1 0x23c445c88ff11e6))) (q (q (w 0x2f540c68d7b9b76 0x60c12a899b0e9e 0xb401981c3037e 0x120c2248b6d0006) (w 0x16bc223838907a6 0x89c0b681bc8e9f 0x2e3c1af834d03b2 0x1be42fe86450cc2)) (q (w 0x1cc4397871d0392 0xe2c04c80d70e4e 0xf4c4ed8aed06ea 0xbf46c6471d8096) (w 0x36125b6c4890db2 0x21043834d8b85fa 0x35dc37e876f8ede 0x92c12a8b6d0716)))))) (q (q (q (q (q (w 0xcc0e181bf0442 0x1c74420c3d3005a 0x2bb238ec4890096 0x275e6cd818d13ae) (w 0x6fc0c18c311af5 0x332c01983ef07ee 0x3646cd89d715da 0x29cc244871d17aa)) (q (w 0xf4c00585af0e9e 0x12c1c4843b087a 0x16be01e8449088e 0x1cc437d86f91b0d) (w 0x2a8238ec3750e4e 0x2bda3a7c55b09f6 0xaa44444aa184aa 0xa6c0ab82cd037e))) (q (q (w 0x199c06182f7053e 0x348c48c8a730faa 0x246c55089150d42 0x10ec241844916c2) (w 0x17f413186290ade 0x2646cd85750ae6 0x23d443789030bfa 0xf42d785750ae6)) (q (w 0x10ec21e83d30016 0xf622484470096 0x328a2d7c6b91b65 0x90c36c83f706b6) (w 0x62436c4af796c6 0x312c3854d7b8716 0xfdc651833b1897 0x2bdc0e08d7b1996)))) (q (q (q (w 0x6fa6c3cb631a02 0xd04155870f02b6 0x25041fb8ca3068e 0x361c06c86b90d6a) (w 0x121422484470096 0x2bde1258af69b0f 0x1b146c6c14100c5 0x36b6005838b1282)) (q (w 0x18c36286c31a51 0xfdc65181410676 0x111c0258dad1996 0x2c6c384850892) (w 0x36b66db870a9a53 0x2141a383410556 0x1abc4a083f71946 0x34a406c8c9f0d72))) (q (q (w 0x111c025800b1b0e 0x2161b983d30892 0x1cfc66587850629 0x33fc44843158486) (w 0x265c6ad43418fba 0xd1e1a0869d1726 0x20041a087fd0c9e 0xc5449481391a53)) (q (w 0x31226adc00b04aa 0x1c64624c64d05ba 0x34a238cc00b0e7e 0xfbc1fb81391862) (w 0x34c6ad87191252 0x6dc28747198096 0x9ac17282ad0bee 0x34a65c7835b06ba))))) (q (q (q (q (w 0x1c3c1af82dd0bf9 0x61415582a90a0a 0x163c69481c10386 0x50464f8d299a02) (w 0xfbc1fb80971862 0x1ad43bc89410dc2 0x2f5406c86b90d5e 0xf4c241800b0e32)) (q (w 0x121422484470096 0x2141b98491091e 0xc070408594be 0x1b864a089db0db6) (w 0xfdc0df82ab1945 0x366c5768ccb0066 0x1c6602580d913ae 0x12141e9800b0dc1))) (q (q (w 0x1c743f487308dc3 0xb4685471d86ea 0x1b8449481410e3a 0x1c640258af70272) (w 0x112422383d3090a 0x4e437047198016 0x360467f87ba8e3b 0xfdc09c8c311002)) (q (w 0x123c025871d07de 0x156c1d447e98922 0x244c4908073084a 0x2bde48588c90f72) (w 0x1a7469189970fa1 0x1d3c4874d0b8c9e 0x24423a7c9071186 0x24244638c7198e2)))) (q (q (q (w 0x60c57b874f1a16 0x70c0df8c3104a6 0x332c01983ef07ee 0x3644eb8d9b15da) (w 0xdbc241800b0fd2 0x1214025838907a6 0x145a3f4c491091e 0x30c427d855b128e)) (q (w 0x24a41f783f710da 0x356e43a886b0c42 0x332c38e800313ad 0x1fa44318d5b13b6) (w 0xdbc00580850e32 0x1124223804b07a6 0x6fa042c48f090a 0xaa40ab8b411b36))) (q (q (w 0x98c04c8889053e 0x189467f80c30642 0x21bc48c87d50bfa 0x124404285750ae6) (w 0xf4c025803d091e 0x112421d843d088e 0xfdc6bf403d8016 0x1c663fd8abc810b)) (q (w 0xb0a3f4c1ad0a7d 0x2af6304863f16f6 0x19ec5ae857f0a29 0x122c24c8ca88a2b) (w 0xa45b94b5d815e 0xa401781c296e7 0x92c6718cbe96f7 0x2d746a38b7b04aa)))))))) (q (q (q (q (q (q (q (w 0x1a3451183f70452 0x24c0058b45066e 0x2d8422484470096 0xb344474ca996c6) (w 0x35dc19e8da49ab7 0x1c2c35b86ff01c2 0x6fc121824b171e 0x24c014802f16f6)) (q (w 0x45465d4d878096 0x2d845b18ca91b0e 0x111c025803d0016 0x1a7c4da4ca98892) (w 0x369632788830f8a 0x36946d9c27317b5 0x36cc4934db78682 0x340c5b64dc1911e))) (q (q (w 0x2f6c1c5852b1236 0x60c16682731b3a 0x2cd44414d9d892e 0x36dc6e08d9d1b87) (w 0x90c12a824b0306 0xa40178b7b037e 0x1124069800b1a8e 0x14526cec115088e)) (q (w 0x248450a83210d46 0x23e228ac8ff0fba 0x1eec190897712b6 0x17f228ac6250a2a) (w 0x318250ac5750ae6 0x23e445c8db78abe 0x6344018dbb11e6 0x2dec0df82550306)))) (q (q (q (w 0xe246a38029005e 0x37166ce8bd5088e 0x32a601e8ca9022a 0x1b6c6858d5f068d) (w 0x193c06980e10ffa 0x12c04981390682 0xd1e0698dc104aa 0x25ea36dc27f1951)) (q (w 0x111c0258ca98262 0x2e3c0894d5f8016 0x357c5b08b63066e 0xc465d80930d6a) (w 0x12c00586db0872 0x9fc01e8449088e 0x916122870a8db7 0x357e0ac83050519))) (q (q (w 0xa340e183571441 0x288601680330516 0xc140de82290e15 0xcf41af868d050a) (w 0x1abc35a897b171e 0x371e00580b3015a 0x357c1e98a210b5d 0xc1461445af887a)) (q (w 0x1abc35a870b171e 0x361c6548cba9443 0x2d8c049804b0016 0x361c5ea87e49b0f) (w 0x111c36d803d10de 0x7fc14646db8892 0x192458d4d8782b2 0x361c597870a9637))))) (q (q (q (q (w 0xfdc32383ba9b0f 0x366a6e4c68d0d16 0xa340e185fb19ca 0xd2c38581590516) (w 0x339658d8d871b92 0x1a3432383f71ac9 0x1cbc1ba4d878d16 0x37366c38d251b97)) (q (w 0x57c5764dcf94a2 0x12c06c89831ba3 0x10f41e98449088e 0x57c6e64dd38876) (w 0x16bc134828b14a2 0x111c025800b1abe 0xf4c5b0865d0892 0x16ba6e6c43b087a))) (q (q (w 0x2c21d8dcd0006 0x2d8422484470096 0x37565b18dc69b9b 0x2d8c4fd81851441) (w 0x1124223804b0016 0x1b6c05680b316c2 0x2d846e68dd51443 0x1124223804b0db6)) (q (w 0xa34104858e9b9b 0x374a6eac15f102a 0x33926e9c98302ba 0x1abc21d843d07a6) (w 0x1124223804b0d72 0x111c025800b12f6 0x5144304ce58892 0x33920a2c4391096)))) (q (q (q (w 0x57c1b9828b04d2 0x373c223484b887a 0x2d8421d843d07a6 0x12241808daa9b9f) (w 0x339413482891b9e 0x2c0ae815f02b2 0x10ec21e83d3088e 0x9a42d74ce596c2)) (q (w 0x2d8467285af8516 0x1124223804b0016 0x15ec48c4ce58876 0x2c6c6e34dab8ae2) (w 0x2cc056897b1b56 0x111c672800b0096 0x28846e94ce58892 0x2c36d8dcd19ca))) (q (q (w 0x2bc099897a8db7 0x35da099c0930016 0x1b5c38a87011252 0x4ac3464a218da6) (w 0x4ac6e44ce58a5a 0x33946bb87051b57 0x2bfc2468a2101c2 0xc401781bf0872)) (q (w 0x2c0998d470052 0x24c223804b16c2 0x60420a41338892 0xfbc1e68aed18f6) (w 0x1d3421c84eb027a 0x32ec35c84910e7a 0x24c223804b0016 0x32fa09ec1330892)))))) (q (q (q (q (q (w 0x1c4439f824f0f0a 0x1a2c6e483f70c92 0xaac0c6848d0d1a 0x6fc21c8aff165e) (w 0xa4018802f16f6 0x2c01e8133027a 0x1b6c5b084470892 0x4f649489da8267)) (q (w 0x60632482d90d15 0x12342428b611995 0xb641fb8d5885b3 0x2c0ae8159027a) (w 0x10f422484470096 0x10ec425848d090a 0x2c21d85af16c2 0x1124223804b16c2))) (q (q (w 0x2d842468daa827b 0x4ac1e68dc885b3 0xb6421c84eb0b5f 0x2cc0568c6b12f6) (w 0x12c5b0800b027a 0x322209ec449088e 0xcdc667868d07ee 0x4f406c8dd30166)) (q (w 0x111c025800b0266 0x23e2099c6db0892 0x13ec62e413d92ee 0x374236dc5590b7a) (w 0x12c1e9800b02ba 0x4d464f81c29097 0x25ec35a8b8f1443 0x70a597c04b0016)))) (q (q (q (w 0x99c597802d06ba 0x212e425828b051a 0x1124223843b087a 0x176c09e892099cb) (w 0x15fc2c987510a52 0x120c3fa86210a3e 0x11bc2fe84f506de 0xbdc0af81571002)) (q (w 0xdd209ec2430612 0xf4c24e87550e5a 0x1c2c39583748ea3 0xc243a8813d1ab3) (w 0x57c1e98a5105f2 0xe2c0e4413d82b2 0x17f41ba89db0e4e 0x36ae1e987510cc2))) (q (q (w 0x35c145813d0511 0x10f4672800304d2 0x1124223804b0876 0x2c841848918827b) (w 0x2a8448a86a11a46 0x23d448d88151206 0x10ec241813d0ade 0x327a09ec133007a)) (q (w 0x1ad45c781c1026a 0xcbc1724ce58016 0x17f40a5852b19ca 0x2b435a846f08e2) (w 0xa0c0af80b30016 0x26646724d23850a 0x119445d4ce58016 0x23e26e6c8f11b8f))))) (q (q (q (q (w 0x36a26e7c8c308ca 0x12243a14da9875e 0x9341224dd1892e 0x23c425687d0848b) (w 0x22e425687c8849b 0x164c2b2851a9ba7 0x23e425687d69baf 0x2e3c1058ce49bb3)) (q (w 0x2c35a82670502 0x88464f81be9bb7 0x2c357870b048a 0x33ee1808cfa848b) (w 0xcbe19783390e15 0xc0e32283030cd5 0x6626eecab70535 0x2e3c0de835f0672))) (q (q (w 0xb926efc2670502 0x3224696c5b91a5a 0x6dc1218b8f024a 0xcbc24e835f0756) (w 0x56414182851a46 0x24c05986b50d5e 0x31ac3ac8da90f0e 0x348e058804b0016)) (q (w 0x28826b4c3ab1ad1 0x99c1724a218016 0x92c5c7832f05f2 0x1abc23784711442) (w 0x33da238c00b0d6a 0xa1c18282f9171e 0x12741ed83d91bb6 0x32246d486b508e2)))) (q (q (q (w 0x34421edc00b1ad2 0x5641428d23065e 0x25ec0588da907b6 0x2cc63587590d5e) (w 0x11c600580930096 0x16341af8d85171d 0x33de32e8b21065e 0x33dc0ac8ddf050d)) (q (w 0xfbc1fb838b1862 0x2e2c24b8b210776 0x25ec238865d0612 0x31ac3bc86b50d5e) (w 0x12c05986ad0dfa 0xf6a238c00b0126 0x11c40af88610612 0x1d644bd80b1086e))) (q (q (w 0x24c02580b318d6 0x49469643db8016 0xd7c0f181b704aa 0xa0c142832f19ca) (w 0x2c04986af02b2 0x11c617c8b2e824b 0x32240928ddb050e 0xeac1d783d507ae)) (q (w 0x24c059897b15da 0x12c0058c6b0f0e 0x99c5c78a20824b 0x57c5a08471050e) (w 0x25ec1ed8439024a 0x24c02580b30d6a 0x9140de41258016 0x4921d7c00b1332))))))) (q (q (q (q (q (q (w 0x1124223813d0266 0x2c6548d46824b 0x1124223804b0126 0x10e46ce8dbe87b7) (w 0x4f409983db0062 0x6143854125824a 0xf4c576413d837a 0x27421edc43b087a)) (q (w 0x35a46a84471831a 0xb743b449998756 0x12b43dd42dd88de 0x5744c1446f9002) (w 0x20f41ed49d18166 0x2e3c09e483d93a2 0x994143830505f2 0x1ae43ac8998965f))) (q (q (w 0x28540ac84709333 0x2c44cc8c8904ca 0x2de41224ca98016 0x32a40de828703fe) (w 0x2c4cc8c89031a 0x7fe0588265142a 0x7fc654c15f165d 0x1abc35a8265142a)) (q (w 0xccc38541ff8016 0x94c2fe835f05c6 0x56423881430296 0x28540058b2f0612) (w 0x1ad4672c6e904ca 0x32a4058800b0d5e 0x1abc35a883d03fe 0x2c1328a1513a2)))) (q (q (q (w 0x7fe06f80dd01b2 0x327a654c1150871 0xeac6c98cf78276 0x36408a843915da) (w 0x1042691c00b01be 0x1ae43c38c890b72 0xab417185fc9a5b 0x9ac0db85051aa3)) (q (w 0x32245aa8d2c9b27 0x3676155835e9a5b 0x11246a38d23088d 0x112422381ff007a) (w 0x190c0874d23824a 0x3352087c49b1716 0x37c6a38c8919ee 0x7fc01e800b01b2))) (q (q (w 0x33de0928449088e 0xaac199832d1b59 0x33dc1da8da98226 0xf46a38d230d5e) (w 0x36406f844703fe 0x33de00581250892 0x17543858d931019 0x10445aa824f0ae2)) (q (w 0x34b63578c891a5a 0x95464f810d1a51 0x1ae43bc86b504a6 0xdc469683b50016) (w 0x7fc01e8d471a46 0x36406f84470266 0x33dc00581250892 0x7fc01e8d471952))))) (q (q (q (q (w 0x4360928449088e 0x126c59286af1b51 0x112406c800b01be 0x17e43324ca99a8e) (w 0x2ca45c78ca899ef 0x348c086849b164a 0x3640058d470d6a 0x111c0ff803d01be)) (q (w 0x1f92086c1250892 0x10e405780dd1b8a 0x7fc01e810d0062 0x4940998449088e) (w 0x4961d88914821b 0x246c48189191542 0x240c092891883ff 0x7243b341259236))) (q (q (w 0x1c9c39682f906b2 0x24a41fb83750512 0x212c38e800304d2 0x121422484470096) (w 0x20f2396c437091a 0x1cb23b3c04b01b2 0x1124005876703fe 0x7fe21b8483088e)) (q (w 0x1cb65768d9b19dd 0x2cbc0e082851b39 0x4e40a0897b193e 0x24c05986b50d5e) (w 0x1124223804b0016 0xa0c510897a8ecf 0x2c3b38a1504ca 0x112404984470096)))) (q (q (q (w 0x34dc4bd47678166 0xbe409c835b050e 0x2cc35a8b8f04ce 0x111c025800b0126) (w 0x11243b38255024a 0x4960ff843d0906 0x2cc57683cd09d5 0x49421d84390126)) (q (w 0x1124223804b0016 0x2fe2092c133021a 0x2cc63583ef079a 0x10ec21c8b2509d6) (w 0x111c0258125091e 0x496086800b0892 0x21ac43a83b110e1 0x342c3a741ff90ee))) (q (q (w 0x13ec6c4800c8e9f 0x248457b83210ab6 0x1f7448588c91226 0x31c4484400d8e9e) (w 0x3449388c7123e 0xe240ff8347031a 0x111c12982550306 0xa401781c3037e)) (q (w 0x2a409984491a8e 0x1244247848d0906 0x36092803d021a 0x10e4018813f1a8d) (w 0x111c0188d448267 0x7fe00584490872 0x49401e800d0265 0x31f46ea400d821a)))))) (q (q (q (q (q (w 0x1cf43bc89f318f6 0x1ad41d7870f048a 0x82413482670d72 0xa34246848f06e6) (w 0x10ec21e88150516 0x4960af8b410016 0x1abc597813912f5 0x1124223804b0d6a)) (q (w 0x49405980ad0016 0x2d0422384490096 0x496006810d02be 0xaac04b835d05c9) (w 0x1b7437d819901ba 0x12c59c8b5f0ee2 0x13dc12a82010442 0x2cdc0df85fb0bee))) (q (q (w 0xa40178d4d1a06 0x121424684911a8e 0x49401e800d021a 0x43204bc4470892) (w 0x49401e80970266 0xdcc0878caa812f 0x2c9421c81ff09d6 0x12c04b848f102e)) (q (w 0x2c2248093088e 0x49401e800d021a 0x5746d0849c801b 0xeec38b86b90eaa) (w 0x1fd426680d701b6 0x26a457a403d9206 0x20dc44585a10c6a 0x18843278bcb0cea)))) (q (q (q (w 0x1a7447c40978ff6 0x43e04b810d8d3e 0xf624184b9007a 0x23f4092c465118d) (w 0xf6005803d0333 0x2d221a3c267171d 0x240c3fa87170eaa 0xfd40cc8483021e)) (q (w 0x12e4005803d0896 0x10f421d83d317da 0x1fd45b58096807b 0x120c25c88010df7) (w 0xd1c14547678982 0xc000815d0e5a 0x1d9c01e472d93b6 0x23dc50e403d8876))) (q (q (w 0x3c351876785ee 0x1d9c4c2483d8b26 0x1cfc39647678b26 0x248441e88ff097a) (w 0xf448d89271216 0x2fb424183d306de 0xf6005843b087a 0x130408680971b99)) (q (w 0x1cb625c84830df6 0x17142f189e90cf5 0x93431a8af909e6 0x20a444289070fa2) (w 0x9363fd810d11e2 0x2b444e782e7130d 0x145c0a782130c16 0x164c31085651bae))))) (q (q (q (q (w 0x212e3fd864f1532 0x2c41b784b91ba6 0x43412680971bb2 0x1fb247bc0b10972) (w 0x12e44c3c69d1096 0x13043fa87fd06de 0x1cb6396843911ee 0x23de0928a3d11f9)) (q (w 0x1cb6006803d0e5a 0x2f2420d86511239 0x12b43518c6d09e6 0x288462b88fe9443) (w 0x24843ee86210b26 0x2c439689271216 0x3425c8443007a 0x12f43ab8d68807b))) (q (q (w 0x163c59983070eee 0x2fb46af828d16b6 0x163e0af843b102a 0x112c396c0471af1) (w 0x131c1dd8c6b01b6 0xdc44b88757899a 0x4340a2815f0016 0x1fda510c15f1682)) (q (w 0x28f634e87e7167e 0xdc465e86af1a0a 0x2d0425c869d028a 0x13043fe84c102be) (w 0x2b4059800b1442 0x288602281be828b 0x342c7814511ed 0x119446441458016)))) (q (q (q (w 0x112c0248a2091ef 0x12ec6b6872d8e5a 0x51447b88ff097a 0x2d042c780b3015a) (w 0x34005803d02be 0x29441a3835e807b 0x34943aa849d060e 0x24620a2c73f0e2e)) (q (w 0x23d44818915107a 0x120c1b783d3028a 0xd1e21d843d1abe 0x50a41ec0b313b5) (w 0x34941af8a2184a6 0x5fa57bc159050a 0xc8c328841b0032 0x3c50e8bcb09e6))) (w 0x22ec6e987c90b26 0x1fcc3fd86a308ca 0x20f41b783cb001f 0x2876058827f0016))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,8781695141208258961583),(5,67),(6,50779349004306307181355049),(7,344405802820562816406312344820173425066012),(8,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(30,228690688427122666068460429588181329289257),(41,963883583378350217),(53,8523301086745796616327),(65,13825794191),(66,5132053815797784654234914101256263),(70,7674638263315883761806),(71,8892344050210917433480),(75,633902378470199081030495633462),(98,81919253839900),(103,579420320474669516182225436829),(104,7859137233649826865285),(113,1744450652739608897727085804568580),(115,83021986971678),(117,9334881264245931221140),(126,25332446211635229059608784967674326020988454198888013437348765657035822039058),(128,9371806272641328963731),(129,9224371956933029240979),(134,1157565308946219104),(135,631425893043243271323900444726),(137,34088081924117),(146,16913277052),(153,29319919527919615060901909),(155,10470162529),(158,8032096677768601368518669711515684),(162,11602052036812027008790799112392498975529406660649),(163,995412079304810661),(164,9445872508950931800237),(165,222108194734179),(166,218259904036963),(179,10773132750418941878276),(180,10773348923201055662084),(181,10773348927599102173188),(182,10773348927599370608644),(188,828761848849604741),(191,810742502202318980),(192,69825297096763),(199,3837386685925183266823),(201,463901001544548359),(202,10846928735012546469894),(203,10847144907794660253702),(204,16912449632),(211,9408924972111030313161),(215,819750800968704134),(216,1035923583082487942),(217,1035927981531652230),(221,224307217989731),(228,213861857525859),(229,833265998501306502),(237,216060880781411),(240,138554573168781),(243,1148557009375518910),(245,1806001728584532012),(249,633898146676441616215547707565),(255,28413151353713248478396437),(257,95042366073926827641492945171945894679644106693591044),(264,5192923329947815094563755007525026),(267,8892402627796626940069),(270,626470504595802700874704461969),(290,17614380458364770611592071022116913156),(294,5172640915508016937386378323738652),(312,14905230450026009223186),(331,846777897163456660),(336,9076653869361651949718),(339,807175292440344976820114178054),(350,9335097462319832539309),(351,855785096552431766),(355,6936804533563372576901),(359,1121496924677243028),(362,1121499673456427156),(364,67793203891239154089839961206641909783),(366,15053110685878018875453),(367,14905252968024146075666),(368,10404369016175280226331),(376,9076897086833086128283),(381,15100969012),(385,563009333223710749),(394,94295721614519905073462063883724923224359065864183814),(407,1783483730783207455),(416,9372085499664435429404),(419,1416266118771907774626274841846302207778299924),(425,77380661434359819607163062),(426,628947897897719350262158770324),(434,99515802632276),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(442,1459221259950268420),(449,954875284611965060),(450,1026932878649892996),(451,544992186539229222),(455,1468229558850871302),(456,74357719601440902302261449),(462,963883583378350214),(463,1035945575462789254),(467,544996034964398118),(471,17614380569782094230370428678681182212),(472,1148557009375502556),(475,8523224525002509721750),(477,15053020595190753755202),(479,923326993851793540),(481,932334193106534532),(483,986377388634980484),(484,119860593524899),(493,30226281734106831722168324),(511,4685734330490177342700902465847428),(519,123314603042287727034376258),(520,495452590638030889),(537,981902380739747986),(550,122608969900183),(567,1013431420514975772),(568,17614360195764021198591595849390800900),(599,9445881522748665798861),(636,544992186539368455),(638,15436906723),(641,4612176966318350024741),(650,344402312765356416809316633671402074128412),(653,1062977070777794724),(656,1071984270166614182),(665,1067469673342738564),(670,1071984270166769830),(672,125906229469331),(699,1135039063399170220),(700,9408915964908889538722),(701,69827377872990),(702,1144052860663316666),(710,13429734148748914294828),(711,168798665294347158082962161649568843112468),(712,307042076661112988414421516332),(718,9445818464106941382829),(721,1080994217999302828),(722,1035932930072174726),(726,4686022496006420889679),(727,67793203913522074354191896891502092311),(728,314470321470415540720478142508),(729,9408924972110828724393),(730,13503584177088541540430),(731,13503521126143398363182),(732,13503584177088541343790),(733,13503584176538181550126),(743,1080995317645164718),(744,1144046262788145326),(785,1067478469435760772),(787,8560320698775009263749),(806,14905536733288342437946),(813,1053947328648847525),(829,1153060608667254972),(831,42540468506035234244706733728592011414),(843,1153061708313116862),(844,125355601207437),(850,8449437548707872874653),(852,1751936540138848260),(853,810701265616691252),(854,1769950938648330244),(855,1787965337157812228),(856,74357940935341591244529842),(857,1751958533056086060),(858,1823994134176776196),(859,3318039),(860,1842008532686258180),(861,7748447747163028619411),(864,3252489),(865,3318025),(866,3350793),(869,3252501),(871,3318037),(872,3350805),(874,959367887847833764),(876,262470492037476332793191841836),(877,1148550411634647238),(878,3186971),(879,3219739),(880,144296340892049234050952912657769606340614),(881,3350811),(885,3318049),(886,3350817),(888,3219749),(889,3252517),(890,3285285),(892,3350821),(893,631425892784979787718278430750),(895,3252519),(896,3285287),(898,3350823),(899,1769972931565568044),(900,14646976032994075500562),(901,1783483730447679532),(902,14757656497436332810258),(903,1819512527466643500),(904,1842030525603495980),(905,14352044320389790793794),(906,14499618272979467206722),(907,14794766178158820032578),(908,626473526762809314453939830934),(909,77075773324009688204820582),(910,17614299425298978765985462970919084038),(912,120897230824728158263427102),(913,77380587593330982452273328),(914,76473782561670214143615044),(916,3219781),(917,3252549),(918,468422192754098183),(919,3318085),(921,3187015),(923,3252551),(924,3285319),(925,3318087),(927,14942340130748496445506),(928,9445872508951535780027),(929,14610298737421724516418),(930,9408979020804116619421),(931,8892371076208741654664),(932,15053034108739421585474),(935,42374274360027383113533367601272225820),(936,307039356430458420304583819268),(939,1182081068773109366956366222642902766570430485),(942,8449455565305607004329),(944,3318111),(945,80273342496875),(947,633901773564567414845756317716),(948,15053110685878018850874),(949,14499708363666732302394),(950,14965989398),(951,973058653942719962284544081964),(953,3285359),(957,756685010740740136),(959,65799361934703608568514365931156521004),(960,1026900988382969956),(961,109960961769604),(964,954843394345042004),(965,1134987379439861884),(966,1143994578694602878),(967,1080944183911415920),(968,963850593599782998),(969,819735405523927094),(970,1035908187637710950),(971,631419243840446821342454792354),(973,5704917069),(974,657604719426961424),(978,70730683699002957085638806),(984,8486529173794392449040),(985,981897982155816976),(990,9076883578782177681577),(995,1008886589873487968),(1007,572025879535558743),(1012,74357498236005667501957255),(1013,80273342496798),(1021,235),(1026,100616656552071),(1028,9408969982265559056532),(1030,544994935452770340),(1032,810728206269186100),(1034,3984965149811403989012),(1035,68726255427661),(1037,631425893486019173392735183010),(1039,5192928278685214803058177340702882),(1041,631425591586668718407550746814),(1043,1765467134257324038),(1045,42540427911505465998566319173846450333),(1047,68725986992148),(1049,604183958513249628683049336892),(1050,68725181653069),(1052,1035953266741813289),(1054,17614299407965400106087485633599021077),(1056,6277751591327182541103339121138895837612671171173093302386693),(1061,633902378470253128074449723588),(1072,3837377668281373466665),(1084,1491011),(1085,138548934582325),(1097,8449437547608159846548),(1098,1026930674324283433),(1100,2150098844208105591415719610859524),(1102,2150098844208105591415721020260358),(1104,1026915284316102793),(1105,604183654732200676539210301577),(1106,887309742778802308),(1108,391847256133091359),(1109,47832447205407),(1110,1116972980930379896),(1111,8560329705973257527462),(1113,8560329705973257527465),(1120,69827377856572),(1130,981901280825409620),(1139,981902380337037398),(1147,17047494782),(1154,5192893614549213188733273004310582),(1163,1080983771162443888),(1166,1144034165945630846),(1172,56631359103055),(1173,8855473083358559150134),(1174,69827377741886),(1175,572025877991710751),(1176,779213455781740692),(1177,69823140833611887920095368),(1178,1153061708313116883),(1179,67624126308374),(1180,69825297047574),(1181,34088551882774),(1182,391847256133115935),(1183,69827377725500),(1184,123314344747336099095494722),(1185,69824827285535),(1186,1144046262788087982),(1187,8744567407048492089396),(1188,8744711522236567945300),(1189,495453140528439366),(1190,16711843924),(1191,2039892),(1192,249),(1193,16644841592),(1194,16643981408),(1195,983136),(1196,13540387581146570522690),(1197,9408979020803512697013),(1198,9408979012007419617453),(1199,15033172052),(1200,1843284),(1201,786516),(1202,15033172054),(1203,15101247574),(1204,1843286),(1205,786518),(1206,76473561187228334476247236),(1207,17046683744),(1208,786462),(1209,9445881522748867313852),(1210,69827176415287),(1211,9408979022453115945148),(1212,8412724170455587283040),(1213,19949268407121976427069444),(1214,101708449873960),(1215,9113790554088039424148),(1216,10469769244),(1217,30240126828564),(1218,9445872508951536042172),(1219,77078356138427326098079774),(1220,9002857885867424587923),(1221,9002970478057333629075),(1222,6936804533563641110676),(1223,9408695262688423854230),(1224,7010591510957722353799),(1225,59848580340445931772117127),(1226,5192923329040936262423041348542620),(1227,9445872513898734067869),(1228,20605062413336741328394044425954705412),(1229,544748023596587993776440213556),(1230,833251696594714652),(1231,1143997327339405366),(1232,101712006660136),(1233,9445872508949925167261),(1234,40546200527283798821560506453423612054),(1235,8560320698775009566884),(1236,9408893424920318804130),(1237,1044936279962443912),(1238,1153060607592603709),(1239,7416419872882348327024),(1240,9408668240540568174742),(1241,9335097462319832473764),(1242,9445872513899069612189),(1243,72846340749789059542712456),(1244,77380587593332631719485609),(1245,74357940935342691024781490),(1246,117658213949526),(1247,14362001437),(1248,14362574934),(1249,14362091606),(1250,69822679760934),(1251,454896551270432809),(1252,47832447107103),(1253,74357940935341590908985522),(1254,2271904730338006202848682145497134),(1255,9445881522749001547998),(1256,382836208453361669),(1257,5111771407403575510474127448834244),(1258,9335106447525834768546),(1259,17282053281004062463399841271317151750),(1260,32989040255012),(1261,262473514794756239832709087236),(1262,75566940623001156505264275),(1263,69825498636358),(1264,76473561146694288360972484),(1265,9002839869819446263869),(1266,4058752127206357917734),(1267,34088551882790),(1268,9335106447525364908189),(1269,3837386693623106936873),(1270,77078097897519443577815218),(1271,75566866777478066511241399),(1272,73753182904656193364131925),(1273,3837377660034230853670),(1274,508962286787174438),(1275,5172593862300327173842513933123734),(1276,69827377856604),(1277,69822679785510),(1278,76473634987712128990462130),(1279,50583239565341),(1280,53332018634781),(1281,68723033915412),(1282,1148555905367113890),(1283,68727664943149),(1284,314473646348532946167048814636),(1285,68727664713805),(1286,77380144857964065217847501),(1287,9002857885317668872356),(1288,3732416498465690024694163004235870),(1289,8634116660276118233255),(1290,876594),(1291,4612172464368527114300),(1292,8633927506343123763357),(1293,9002839869819446468756),(1294,189339092437319541539407423673633335297288169945546773),(1295,13221142548),(1296,10625756958961715888156),(1297,572008833883758630),(1298,75566940623001157109170323),(1299,13221199957),(1300,117656267702335),(1301,98964569841716),(1302,633901773896676373163666931885),(1303,9445881522749001547966),(1304,17046683745),(1305,30240126844950),(1306,8634058124478226407589),(1307,68727664902197),(1308,819708464871432246),(1309,563000534983155732),(1310,77078356138423469753155614),(1311,75566940623001156706558099),(1312,98966516277300),(1313,16912449633),(1314,8412417914135516979253),(1315,11275083816),(1316,1638497),(1317,16107044961),(1318,2039905),(1319,12214607926),(1320,46732801359901),(1321,69827176357919),(1322,1143983580423577623),(1323,40878466961410820634091620507504132230),(1324,6494042135699504857224),(1325,10134151238),(1326,14227873876),(1327,12080390196),(1328,116558702321748),(1329,130300517253180),(1330,572025878663061559),(1331,9003056068993060806820),(1332,32989040214047),(1333,123151745278007),(1334,1008859098928046103),(1335,15033663584),(1336,32989040254996),(1337,68725181227028),(1338,68725181423645),(1339,9445818464106941358256),(1340,819724957545848886),(1341,17047216301),(1342,1035937876733272169),(1343,215421516141055859897210675204),(1344,9076694401758298259591),(1345,828761847171096613),(1346,631420148985217471730276384918),(1347,609136019573626447386241278120),(1348,563017031214735420),(1349,9076838540034976899143),(1350,1144052852139483223),(1351,1144052858179518559),(1352,846777897163456669),(1353,8523251547150365376687),(1354,9076843046387409870919),(1355,1035937873579024425),(1356,9445872513900143747260),(1357,9076843046387410083975),(1358,4464575992129231691817),(1359,1022420481855627428),(1360,62129588469801),(1361,1022418282630906004),(1362,8781690634858913120422),(1363,9408911461862038323366),(1364,633901773527669423098173825172),(1365,1080989263015518249),(1366,8523224525002509566087),(1367,954832946366963796),(1368,1080963973643952151),(1369,8449437547608159715461),(1370,9076874545743393079471),(1371,5192928284428055190603983178080418),(1372,9076626847213997645974),(1373,77380144857964064949264560),(1374,75866884406893704238850142),(1375,564567155623429275735309918356),(1376,8523251547150365401238),(1377,77380661380311127192035504),(1378,74357940935336641697374386),(1379,631420148985217473379543826582),(1380,9445881518349948297423),(1381,69827377684511),(1382,73753367372096930460573897),(1383,69827377872958),(1384,633902378211998707192077582498),(1385,1080973869852729385),(1386,1135007169977704471),(1387,77380661380311127124476073),(1388,122407650373614628820762655),(1389,47832447229983),(1390,454892702778163205),(1391,1139511323186765957),(1392,8855464075059792781364),(1393,9372026978707803414633),(1394,8855464076159304409142),(1395,1080989268317249641),(1396,1080990362527146085),(1397,631422266450292380783674204296),(1398,30225949706249592599789572),(1399,9408924972111030050985),(1400,564567155771016743521914953876),(1401,4612172464368527310884),(1402,9445881522749001416894),(1403,549944159728213305896503757414328155996181),(1404,9408979023553500029150),(1405,53332689985556),(1406,34088551628819),(1407,53332421550148),(1408,2150187984959132308635026756648966),(1409,9445881522747390746814),(1410,9408924968812025708689),(1411,1076422440328495152),(1412,549499084701474866),(1413,9445872510600199241915),(1414,136347965653055),(1415,117653516050487),(1416,77380587633871627382005948),(1417,69822679752751),(1418,1008928926910300366),(1419,70126220825214540153864254),(1420,14831755284),(1421,69825297080351),(1422,905324691513852052),(1423,66498963705999737037668492),(1424,16912310332),(1425,572025879736918076),(1426,8389484636),(1427,68725651243067),(1428,68725651234845),(1429,69827176046639),(1430,6174711875),(1431,1000375239309907258634586628132),(1432,8523702334),(1434,15100985398),(1435,3984965149810598518789),(1437,9408979023553701462238),(1438,9408979023553701404894),(1440,58830852235300),(1441,9408979020803647135934),(1442,4685941425714160394281),(1443,30239858483222),(1445,77380587633871627313913876),(1446,68725651152941),(1447,55531511914573),(1448,8389361723),(1449,463901001544704022),(1450,468430992873758767),(1451,486445941273698340),(1452,77380661380308928101482672),(1453,468429892825489444),(1454,2150165700526935801809428260470790),(1455,307042983687456031321362907180),(1456,8523702366),(1457,8523595835),(1458,468429893161099341),(1459,1153060606586691772),(1460,9408924972110828986569),(1462,11419230527675137635129038203120503164924198223900),(1463,72846340826363998915141768),(1464,108312969494662),(1465,468396903785209861),(1466,1026940575633997924),(1467,123314455468331288261861442),(1468,33539064520742),(1469,468400752277233669),(1470,77078356151936474907336882),(1471,4612140932571918204965),(1472,58830852235332),(1473,69826370846779),(1474,77380661434359820882550991),(1475,9445872508950931742893),(1476,70730204155725626502840350),(1477,68725584339004),(1478,77078097884011393944461478),(1479,1819512527466668073),(1480,74357830281905344559374511),(1481,1148557009375109293),(1482,463926292258414633),(1483,77380661380308376600780976),(1484,2854839792045954126928880629707672437950742690),(1485,4058752127206894526471),(1486,9002857884217955917981),(1487,8560118013149324804231),(1488,76473450434678256271859860),(1489,14831755332),(1490,77078245480477032680317118),(1491,1098981675520925859),(1492,9261364504478491115668),(1493,609136625549340423124380074134),(1494,9297978721614351212598),(1495,68725986992196),(1496,563017029805056045),(1497,68726725247067),(1498,33853944789819434383802372),(1499,277331515718272872864387997757),(1500,4706088535477877643381044008779910),(1501,56628540227631),(1502,614085967227608363418852180116),(1503,119859250946199),(1504,2535603291679878364981591949033509),(1505,1886474563802689492889026859032582),(1506,9002857885867424759965),(1507,633902378470239620021729198242),(1508,76473782561672966145056988),(1509,9445872513900143747292),(1510,4612194982366663966780),(1511,4612194982366663966773),(1512,8855464068462723014696),(1513,572019281996005438),(1514,51682885427231),(1515,604184865318294815096062640276),(1516,9371702663459204046949),(1517,9408663735841429176470),(1518,7859159753297432559764),(1519,73753367372096930460377261),(1520,9003074085041173471396),(1521,1080995317645303982),(1522,609136019573626447386241253544),(1523,2555846082366163931527589801771038),(1524,77380144848956865694474416),(1525,73751264213560905471590485),(1526,52232909922324),(1527,628911624662493794067850821662),(1528,9408884439714182586569),(1529,5839020087),(1530,11510507473687174853929569284694967027631380414470),(1531,1031427680908943508),(1533,9335137992517187502225),(1534,77380661420849022000488670),(1535,9445881521099398504670),(1536,72846414721437680799416453),(1537,9445881516150522241214),(1538,20771337617170997999964174930765987844),(1539,14647165178680061501444),(1540,828755250236260497),(1541,9445881518899099820187),(1542,563017031214735413),(1543,8449437548707872800916),(1544,76473561187228334476247204),(1545,4949482416688578056024804088381572),(1546,69822679785494),(1547,69826371108919),(1548,77077581330140232613699719),(1549,67076786413621),(1550,73752924434039987816964244),(1551,9999917124),(1552,77380144848956864553427119),(1553,77380144857966262831538351),(1554,47832447107091),(1555,9003056070092773687460),(1556,69823015346224),(1557,9408852908469007302810),(1558,1153061706366836926),(1559,8781695141207319584934),(1560,508967238012370985),(1561,68726725247029),(1562,6308945987),(1563,68723033915428),(1564,13503584176538181550119),(1565,19949194611137382822494212),(1566,1062977070777794597),(1567,9076626847212990808211),(1568,70126220762173494038659208),(1569,12818284592),(1570,2576123539907131699975269262704644),(1571,614085967227608361769584738452),(1572,14905536733288342437936),(1573,262474118076966323544475885574),(1574,9002857885317668872340),(1575,1031424932129874068),(1576,10773348927599706152964),(1577,1144046262788145329),(1578,14315123789751604518916),(1579,139652338819167),(1580,1035951066376331360),(1581,8523251547150365376678),(1582,9408911461862038323398),(1583,8264965586775809491040),(1584,9408924972660920205478),(1585,2576128490155799620174094440783916),(1586,604186074354943536044875022504),(1587,1040457421293019305),(1588,1179745),(1589,15089819494550180372486),(1590,9445818456959444689053),(1591,5192923331761572821935160869372066),(1593,614085967227608363417577095313),(1594,563000534513369133),(1595,563000534983090213),(1596,47832447205383),(1598,508963937866604583),(1599,20605326119329653072614739004164243522),(1600,68727664771117),(1601,69826371084375),(1602,171522918112265731708899511823562497736724),(1603,572017629976780822),(1604,30830486412040401280090116),(1605,2576128491667288936085707345477676),(1606,69827377725493),(1607,252559716987521837668862312452),(1608,8486529194685113376822),(1609,1135008822265348150),(1610,262463237744553761983627837444),(1611,609138438975003848568770707606),(1612,527425932573054203882028130429),(1613,9076870067985376010409),(1614,5132071146352543551684886922543254),(1616,247607956756593339174915981316),(1617,572017631654699070),(1618,1008926177124515936),(1619,77380587593335931865243849),(1622,8560118009301034123397),(1623,8781690621112601616550),(1624,1067474069576982676),(1625,589330189420618157237992784041),(1626,1107986125795221654),(1627,2028404386586195586886435954900998),(1628,454896551270432813),(1629,19949194611138482535448580),(1630,119687567288493311217205314),(1631,13503521126143398363185),(1632,1031424932129947781),(1633,5172633493308538258687149508755618),(1634,1071983720276615337),(1635,74357830308926942525276326),(1636,9076870068535266394247),(1637,262474119257666047147430658054),(1638,9076766459352336187558),(1639,463904850171043881),(1640,17614096576439607659654618920056406020),(1641,20771479616327491572077834781940203566),(1642,3837386668332997222408),(1643,9445881521099197178046),(1644,51682885427219),(1645,1013427577728589958),(1646,9002835366219819024532),(1647,51682885492767),(1648,9076653869361651949734),(1649,1652879341253935148),(1650,302344864238084695661921593046913666859889721352437764),(1651,2150190453584401461496005454520324),(1652,30830597092504843537399812),(1653,2535563670948496279326199804018734),(1654,309517049676330112222436499502),(1656,56630687752199),(1657,1319612968828518444),(1658,68726725238869),(1659,68726725247027),(1660,846763051541692509),(1661,68723436593188),(1662,1643872141999194156),(1663,139100503318685),(1664,468429889603969032),(1665,3837377684775725506565),(1666,4464575992130506661895),(1667,3837377684774584492037),(1668,119990389043690583664001042),(1670,17613609726801645310645872814238875652),(1671,508966138500743209),(1672,62126568210473),(1673,68726725271643),(1674,9076653868811761819798),(1675,963883583378350231),(1676,68727060545581),(1677,46857761528237877659098425386554589202),(1678,15089756444154457636868),(1679,262474118076930293647676858374),(1680,4169450606598961078320),(1682,1819524075560099884),(1683,544755279439118144215819878532),(1685,614085967227608361769584795798),(1687,463918594066292755),(1688,1338775222962880103470760982626308),(1689,53332152868895),(1690,119989097627488584571437060),(1692,2287666511357753499685),(1693,105014568083509),(1694,119989023840511190087385094),(1695,52232641437718),(1696,98531291680769657035685929),(1697,508963938873499696),(1700,21103786602892809174683443593094881328),(1701,9683608124917716708961022406055656844847667650564),(1702,3837377657284981858309),(1703,123615875086332472095555588),(1704,441385202766725158),(1705,56630687481863),(1706,8275485591804860788177345702281220),(1707,31435281358727548951117831),(1708,262473514278206863475046973444),(1709,1135008823070654518),(1710,9408979020804116979932),(1711,29140078370836),(1712,7423673909680171626895559952285734),(1713,69827377684559),(1714,2515281263158786803703400460992540),(1715,9445881522748665946334),(1716,12839492374438441771036),(1717,12027736554903505084422),(1719,549957119701187067130858567274130766700588),(1720,4505289598187145591626515121654805337720864812),(1721,1801498678444589074),(1722,140213118500505720982149428001397092171780),(1723,727940178934492589958258294790),(1725,144296839210555928168030771995941166981159),(1726,8194816467083355486296141260275716),(1727,626471413061253009550160543838),(1728,626452672681483754541674840092),(1729,1393949039022843942170654325664417659606122540),(1730,68726724984891),(1731,172884047579944536523232365190066219761692),(1733,8389492795),(1734,1189003628543787012),(1735,4685936904520669290535),(1736,122106156919084357356306482),(1738,628928248499448756126874337308),(1739,631425893485996655394598330396),(1740,722988418703555085364703068164),(1743,8389484597),(1744,29139474292756),(1745,454892702174257172),(1746,77078355872688551347273756),(1747,8634058124478226268212),(1749,9683563515261041362980145776082603870209303609348),(1751,163425616602537183589726994436),(1752,1010197460063806521014512951362),(1753,1148518522441482390),(1754,7010587006257307893790),(1755,9408924972109151125670),(1756,9482770507295383076976),(1757,1843230),(1758,123701367070775),(1759,12080382004),(1760,76169005104756330836492342),(1761,12214599734),(1763,15302664292),(1764,1010197459362776192571587182654),(1765,1824012829767278596),(1766,15301640288),(1767,16107044960),(1768,119688268305299409180672066),(1769,1139532215182163996),(1771,9335137994714801275044),(1774,348491518001460445971937963226163825623188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106c5e586510f65 0x1a8c5fd84f30f5e 0x13cc60083828f67 0x37345e5865108ca) (w 0x12e421a86a3001e 0x10e4241827f001a 0x35941e587f30ff6 0x12e43fc8a1d0872)) (q (w 0x132c1a380b1099e 0xf400684bf098a 0x3426787fd0016 0x404053400f807a) (w 0x110c0078a8e8203 0x3e01e800d0d02 0x1ae41dd8b5b169d 0x2d0439680b3015a))) (q (q (w 0x132c007815f0b1e 0x34005803d098a 0x241c04b8920801f 0x25c126403d923e) (w 0xd1e097835e849b 0x35940a2830709a6 0x1c542ef875b09c6 0x2fb46af83d30b22)) (q (w 0x350c550843b087a 0xf542ef414584aa 0x276c50ec3cd0b1f 0x131c0598d431667) (w 0x35941ec8d209673 0x131c59c8439167f 0x310a59cc0b11a86 0x25dc31a869505ee)))) (q (q (q (w 0x95440187e70c9e 0x2d263f9846f0c42 0x2d243f9869f1005 0x2d263fa80b10972) (w 0x2cfe6a1846d167d 0x2c59c8b491001 0x163c1dd4b4984aa 0xf542c8458f881e)) (q (w 0x1cb40ac84e70bbe 0x350c550858f18d6 0x2d3e25d814504aa 0x2d3c5b5c4e50871) (w 0x1644182835e969f 0x30c42ef868507aa 0x1cb2342c2551a86 0x1cfc3768c6b15ee))) (q (q (w 0x131434283cd0776 0x2ce459f8b490872 0x350c0a280b1169e 0x3400582551542) (w 0x5441604145801e 0x9a435c468582a6 0x205414583730e92 0x2d260af843b087a)) (q (w 0xfd4266897b0895 0xa2c5a4837304d2 0x2d260af800b087a 0x160c1d7c267075d) (w 0x13dc40684730bfa 0x112c1fa8c890776 0x2d041b8875712f6 0x2d2463580ad0166))))) (q (q (q (q (w 0x2fe60af872d0016 0x2d6c2368cbd0939 0x1abc3ac8bf90872 0x2c405980ad18d6) (w 0x57c5a0872d1692 0x34005800f028a 0x51606c809a801f 0x31e44e8811107b6)) (q (w 0x2fe621d82650512 0x1d44600c4bd13b5 0x10f45f683d317f2 0x99450a89d10876) (w 0x1d944cc84d28ea3 0x6ec2fe8af708e6 0x22ac597815908e2 0x1ad463580b1142a))) (q (q (w 0x2b435486e50d5e 0x2c1328c790ea2 0xb8c3b446e593a2 0x279c29a81bb0bfa) (w 0x1b9400642e384ca 0x6dc1af46e5801e 0x16d422582e30556 0x5641428471071e)) (q (w 0x1cf435a8b4f165e 0x12f425d84bf0f0e 0x2b43578a1518d6 0x99463c89d10ea2) (w 0xb8e2de8cd6836f 0x3400581b70dc9 0x1abc59741b7801e 0x57c4c180ad0d6a)))) (q (q (q (w 0x274450a8c79036e 0x3e005800f04ca 0x6de1dd8d430b19 0x1aa435c82430ee2) (w 0xa340ae8d5f113a 0x1aca238c28904d2 0x16340e087710486 0x112c61880450092)) (q (w 0x276c1fa83f107f6 0x99c33384710b6b 0xa24590815d0bf2 0x19741848d5f051a) (w 0x10ec21e8bed092e 0xf5457644718016 0xa042fc84370cd6 0x2b405982830e5a))) (q (q (w 0x25ec69f46e58016 0x1cb435787571ba2 0x125c00580ad0166 0x1b9421c8b210ea3) (w 0x11c432e82830502 0x19b41ea81b68503 0x2d445c78b8b18ea 0x6de3bc8a150612)) (q (w 0x331a372c4730bf9 0x1de631884fb0b7a 0x2c63586b5036d 0x10dc14080ad0166) (w 0xf542da478788e2 0xa145a88b8b0cda 0x10dc3c3872d02b2 0x11c40598281142a)))))) (q (q (q (q (q (w 0x16d6005800d001e 0x13343c3c0e10895 0x441dd86d707ea 0x2b4059800b18d6) (w 0x90c12a8d828023 0x4bc269489d892e 0x1d6c44e835f1a4a 0x11b4247873f0e2a)) (q (w 0x1bac0a1489d892e 0x5343ba46eb8e1e 0x26662fe87758b1a 0x90c37586451b0a) (w 0x70429a825315ef 0x112c61880450092 0xfd41f883fb099a 0x123c50a800b113a))) (q (q (w 0x1dd43334b2f892e 0x2cbc00847758bfa 0x125c3a88159050a 0x28542da843908da) (w 0x29d400684710502 0x162c1d74281801e 0x322427b880d0bfa 0x25ec1d984730896)) (q (w 0x2cc05687570022 0x205c5a0872d1692 0x34005828102be 0x3645764281801e) (w 0x123c24b8dab0896 0x10ec21e8bed0512 0x31e450a89d114ea 0x63429a43af84ca)))) (q (q (q (w 0x37442668ce48767 0x1ad450a8a75091e 0x31e41d780ad0d5e 0x11c64e8800b04ca) (w 0x1ad423881b70871 0x2c1d780ad18d6 0x31e44e8800f001a 0x279a0dbc28104ca)) (q (w 0x1c3c0c289f30446 0x2b418083110d6a 0x6dc0af8983050e 0x9944e88a1518f2) (w 0x3e005800f0502 0x3842698d8f0895 0x1d6c369849d0262 0x35dc38b87550e2a))) (q (q (w 0x6fc005873f0e06 0xb413882df09ca 0x1c9c1ba80030066 0x2fb4005873f0e26) (w 0x6de21d843d07a6 0xb4138c7011aed 0x3844bd86d70066 0x1334225852f0132)) (q (w 0x2c0db83f507f6 0x35f20dbc43d0bf6 0x43968dcb0dee 0x10f41e981b7000e) (w 0x3a43e341b78876 0x3c0db800c8503 0xb7e26787f8836f 0x20c425c881b1236))))) (q (q (q (q (w 0x2a8448a43af8ff6 0x11c648c8889075e 0x127648a881b1235 0x3c006847110dd) (w 0x4c426941b7836e 0xf4c38a8d650eb6 0x1bec12a8b3e88e3 0x120c25c800b0682)) (q (w 0x224416687188b6b 0xf45c38bcb1086 0x36e447f403d812e 0x1fd4618803d021a) (w 0x112c3f2880101a6 0xfd41f883fb099a 0x120c25c800b08e2 0x14b46928b82807b))) (q (q (w 0x6fc225824b171e 0xb40708d770386 0x276c38180030066 0x132c39f87150da6) (w 0x3c005803d099e 0x345f681b7142a 0xf621d843d07a6 0x1bda238c00113b5)) (q (w 0x366437dc3750e5e 0xfd422580450092 0x44ed87178002 0x2fb41e9803d0e33) (w 0x2c50a843b087a 0x2bec0db800f001a 0xcac089403d801a 0x95457a8b3f036f)))) (q (q (q (w 0x217c4cd869f0c6a 0x12e443b886910de 0xe346a0472f8906 0x1cb406d8c510896) (w 0x1cd405580af16ba 0x1cfc38a8d650dee 0x936086824c8ea3 0xebc48a47559b2a)) (q (w 0x12643a88889075f 0x120c25c800b0eaa 0x2cfa3aac4cd08da 0x9543a887578932) (w 0x11b426687551542 0x200a3a8c00b0e5e 0x16d2087c7f5021e 0x1d440878aa1022a))) (q (q (w 0x120c25c800b0e5e 0x394074878a8b6b 0x2acc50d814f158e 0x356c3148273181e) (w 0x21d4484888f124e 0x2e146d3472f8ff6 0x266c438849f0952 0x1fec43488770d3e)) (q (w 0xf3410485908ea3 0x954618835f0bb6 0x1a4419585a70ea2 0x193c34f86350d2a) (w 0x164643b886910be 0x1fec418849d1111 0x133401889da893b 0x212c40c4751898e))))))) (q (q (q (q (q (q (w 0x1d563fd89051036 0x1d5441b82cd1bb9 0x1fec086862504e6 0x21f4425888a8eab) (w 0x25bc0868755110a 0xdbc054872f0972 0x95450e87508eab 0x131c2c887551542)) (q (w 0x10e425c800b099a 0x1646054872f0b6a 0x1ff42e183c91035 0x1f9c3fd8635139e) (w 0x43c08687f30952 0x16d6054872f0fca 0x200c2da849f0fe5 0x43e054872f021e))) (q (q (w 0x18d434a81b70f75 0x26d43f3869f0c9e 0x200c32787f30d3e 0x16443f2810f04aa) (w 0x43e054872f0972 0x6de5bd800b1665 0x6dc21c8115167d 0x133c3f2459184aa)) (q (w 0x276a397c10f0b6b 0x203601887558016 0x303c482c1570e59 0x240c16680951b5e) (w 0x2a400581e9142a 0x4ec3d98dce9337 0x145a3d9ccff0f76 0x18c10149f38c22)))) (q (q (q (w 0x25ec35e813b0896 0x2ac0ab872d0d52 0x2c16687bb053a 0x266c13984cf0152) (w 0x189425c87b3095a 0xc44cd880d0796 0x1fcc26784c50996 0x80e26787e7099e)) (q (w 0x1eec3d9c0ab16b9 0x33fc14e81570e5a 0x9cc31280a9059a 0x1f9c1d784390016) (w 0x43c26584cf0406 0x2a842c842038e5e 0x132c262800b0406 0x43c2678801021e))) (q (q (w 0x43e01e800f001a 0x80e3fa8d970ff9 0x80c0dbc255036d 0x12e44cd813f0682) (w 0x12ec25f84bd0982 0x6dc6c042038062 0x12f41018889027e 0x1aac5b584bb097e)) (q (w 0xf408784c11002 0x332a01ec00f001a 0x13344e4844b031a 0x1c643f2810f81ba) (w 0x10f41e98bed10de 0x1a0c2fe41b78876 0x6de00581b68407 0x2a841d7c7791229))))) (q (q (q (q (w 0x43c48689031236 0x27240c1818b031a 0x10ec21e83d317da 0x172c57c4591899e) (w 0x20dc48789d50c62 0x193c33c87f51796 0x23e2341c7fb0c4a 0x43434188f11796)) (q (w 0x156428b46838c9e 0x248427d85930e5f 0x1894341890b1226 0x287412a8d42943b) (w 0x12e41fa83fb0766 0x2a846ae8914943b 0x2fbc5f3890311ea 0x36457e4b2f943a))) (q (q (w 0x9546b78b8e95fb 0xcc01681c30496 0x1cfc1dd87850d72 0x2bf459884cb0e32) (w 0xdbc5978337168a 0x9b41018afc965f 0xe3c154844a8407 0x1ae4019802d037e)) (q (w 0x132c0a582030bfa 0xcc01681be9663 0x6da599cc250d72 0xf4c2418bed165e) (w 0x2c2c8843b087a 0x6de00585911002 0x9545bd81131875 0x1de44384b2f8016)))) (q (q (q (w 0x2d26435887710da 0x240c48d83af1219 0x2d3e0188c88875f 0x120c3d9874f1b29) (w 0x2d241d78b4f0872 0x60c0c5818d165e 0x2c19a89c915fa 0x6dc06e844b0712)) (q (w 0x247a1d7c4cd099e 0x2cbc488874f8ef2 0x2bf40c1818b031a 0x242454783351392) (w 0xebe0db8443075e 0x62c023c0471b31 0x62c023844a9693 0x11e37886ad01be))) (q (q (w 0x3c01e83af0fc9 0x6341c74b5d801a 0x2d2459987331707 0x35541ba86f90e4e) (w 0x1eea1dcc3ad0772 0x2c1dc4b498156 0x37c57643b98062 0xeb41dc844b0126)) (q (w 0xc4007800d0016 0x30945c1844a8773 0x11c39c800701b2 0xee4269875b0ebe) (w 0xc4007800d0016 0x7c00c8b888773 0x2e0e3fd84a9093e 0xee41f68a1d0fe6)))))) (q (q (q (q (q (w 0xf41d781b706de 0xee65ae800d001e 0x2a8412a875717cd 0xccc6b0475788da) (w 0x63415882b30bf6 0x2fbc24c8d94943b 0x1dcc3ab8a1d0d06 0xfd422284d30ebe)) (q (w 0x1dce23684830972 0x1d6c02380af0a29 0x120c05484d30eae 0x1dcc225809308da) (w 0x6dc00583af0872 0x30c434188028a2b 0x14541f883fb0766 0xee421c84830ee6))) (q (q (w 0xf41d784b90016 0xee65ae800d001e 0x145619b8afd1889 0x32fc6b885750d11) (w 0x1ad408982430496 0x37c53f8b2f0d5e 0xc4023877d0a2a 0xcdc57e84cb0016)) (q (w 0x92c3834683968a 0x16dc61d877d16f6 0x6142b88b2f0f66 0xacc643826b0316) (w 0x16de19b800b055e 0x5342fe86490dd5 0x94c1548a150efe 0x2dec0df82430496)))) (q (q (q (w 0x45453f8029005e 0x10e42db80df165e 0xcdc57e8b450d06 0xebc0db800b0996) (w 0x6dc1dc8800836f 0x34007803d075e 0xebe27d872e836f 0x19fa0fcc7fb03f1)) (q (w 0x1fec3d243b98ff6 0x19fe3fd89a48c93 0x2862397c7fb13d1 0x1fec4e947578ff6) (w 0x196e3fd865a8ee7 0x27523bfc7fb1351 0x1fec55b47a58ff6 0x26963fd8ac68f67))) (q (q (w 0x2baa4d4c7fb1509 0x1fec00c49d38ff6 0x8463fd82108033 0x8a00fc7fb003d) (w 0x1fec40d40238ff6 0x27563fd8b989037 0x207a067c7fb019d 0x1fec637481f8ff6)) (q (w 0x28663fd8bc693d3 0x28d2415c7fb1055 0x1fec6614a1d8ff6 0x2a163fd8cb2946b) (w 0x27da509c7fb1425 0x1fec64e49f78ff6 0x2ade13585fc8ff7 0x2b1e0da865d036d))))) (q (q (q (q (w 0x2d2575c26b1aa1 0x30ea597cc2516e6 0x2e260058b5d827e 0xd6c6a04b998062) (w 0x37c0c5844b0566 0x3c02387351732 0x12f432e803d0016 0xc456381b5001a)) (q (w 0x76c3b585fc8e6b 0x2bf4225832d104e 0x1cd400380d9012a 0x12fc25e865d007a) (w 0x6d40068ac70976 0x24543188b3c83b7 0x1cd648d8aa1121a 0x3456381db16d5))) (q (q (w 0x6d40068afb036a 0x2dcc5ae41db958e 0x12344eb476b8016 0x33c43b5843b087a) (w 0x2b1c0ed818d184a 0x2c007865d007a 0x2c9448c41db836a 0x1b3437a816c8ed7)) (q (w 0x275e103816c904f 0x1c32140c0e50501 0x1bd40e485fd05b6 0x344c5c589d70dde) (w 0xf4592880d08e6 0x1cb40038031086e 0x6d4006800f0e2e 0x1c9c0e485fc85b7)))) (q (q (q (w 0x11cc6028375012a 0xf4005800d101a 0x72616d8031036a 0x1c36005809312f5) (w 0x1c9e437899b1111 0xb6c0e4870d1a7d 0x3c0188727001a 0x1146cc41c9836a)) (q (w 0x350416dc44b0092 0x112a4cdc72d18a2 0x266c3868ac7871e 0x1d6c3af86f10e72) (w 0xeb41ea89f909a6 0x3c00681c90756 0xc421b81b5007a 0x20dc3bc882c8393))) (q (q (w 0x266e0a888291086 0x1c4c37a83f505b5 0x2d439386c90d9a 0xb6e00580070002) (w 0x112c57dc3f51995 0x1e1a59ec00b0e1a 0x1c0c38a86b707ea 0xa40178d770dfa)) (q (w 0xb6c0058b3d0006 0x1a241278cbe8e2b 0x9ac1528b7b1916 0x1e1410185fd1876) (w 0x1cfc0a6818b030a 0x125c6e886d1165e 0x3c6d886410936 0x6d4006846d0016)))))))) (q (q (q (q (q (q (q (w 0x93e3228ab68407 0x1cb40c786f518a1 0x3c05a8c3b0d9a 0x112a0c7c1b50016) (w 0xeac1fa87170e1a 0x1cdc0c68b30854b 0x6440847179666 0x1cfc38c87168f0f)) (q (w 0x2c0078db11ba2 0x6d400684cb098a 0x350238bc4970c82 0x1c1c3998ab78312) (w 0x18c22586bf0d7a 0x1cb40de81c30e1a 0x112c55b81c09663 0x2d4003809300c6))) (q (q (w 0x1ccc35986c30d9e 0x2cc40b686ef0dee 0x4fc0a0830b06ba 0x3c40683d50cda) (w 0x3425d84bd0982 0x123c5a881db0ed6 0x1b0e5d78031036a 0x2e6237bcd2f031d)) (q (w 0x1cce57e82b30316 0x300255bca0b0db1 0xd643364b318976 0x29fc3998b3107aa) (w 0x1dac01886c3027e 0x3c006848f175e 0x1b0e0da81db0016 0x19b41ea871915d9)))) (q (q (q (w 0xc3439384391716 0x3405580af0936 0x1cce0da800b001e 0x1c1c0b681890379) (w 0x1bc45c7866d0616 0x2f9c3ad876107aa 0x3c00681c909a6 0xc45a886c30016)) (q (w 0xa6a378c1b50872 0x220c3148273059a 0x209c05a476191e2 0x2cd2413c0070e5a) (w 0x371c314829b04e6 0x2cf61668b349663 0x36fc05487611662 0x1d441ea866d05ee))) (q (q (w 0x1b0c005800f001a 0x6f23a8c1b50872 0x1be438889d70486 0x112c2fe8d550a56) (w 0x344c04980951902 0x1bc40c783ad08e6 0x3c00687510392 0x2d4439986c30016)) (q (w 0x7260da84390062 0xc40e484cd0549 0x6d4007800d0872 0x227412583468393) (w 0x6f4295814a854b 0x19845c7816d0bfa 0x1bcc15282fd0616 0xfd46e88be70e7e))))) (q (q (q (q (w 0x30ec65d80950896 0x11b4361800b001e 0xd1e24b81b5001a 0x1b4e070876f0da5) (w 0x2db41fa84cd0896 0x2dec121824b04aa 0x125c16d83470006 0x3c00681c908da)) (q (w 0x1ccc36181b50016 0x98c16689e28393 0x240c4448b210c52 0x3c0e4886f142a) (w 0x72605481b503b6 0x275c08982ab0379 0x1ad422586ef171e 0x134c63c83f50d52))) (q (q (w 0x19a4336875b0bf2 0x2ca418680471716 0x2ac05781310936 0x6d4005800f001a) (w 0x134a023c1c90d86 0x1c2c3af814d0dca 0x254612818503d6 0x112c1fa88271876)) (q (w 0x2f9a372c00b14fe 0xc2c5c5866d07aa 0x1bdc5a886c30dca 0xc453f844b07ea) (w 0x2c023800f0872 0x1b960da800d0392 0xcd44e48afd1a61 0x3c21c80310dca)))) (q (q (q (w 0x11c0e481b50016 0x27241fa8be68dcb 0xd1c53f818b0896 0x724361800b001e) (w 0x6d4006846d008e 0x17f21a3c6e5092e 0xbf4330870b029a 0x112c0a6c2a915ee)) (q (w 0x6345b683f5099a 0x90c125825304aa 0x125c1a38b7b16e6 0x2c00680470dca) (w 0x11e0e486c3036a 0x5f46368b051a4d 0xa7c35087d502f6 0x2454241849b05ee))) (q (q (w 0x2c9459082630c52 0x240c47a8aa11236 0x3c023886f142a 0x6d40ed800d0972) (w 0x6f2023c6c30152 0x94c1858a071782 0x18c19d83311a4a 0x14ac2948d99159e)) (q (w 0x32ec04a844b0bfa 0x132c39f82db031e 0x190450584cf0e2a 0x1be400784c50e66) (w 0x2c0238db10d8a 0x2db20c7c1b5001a 0x2dec121824b04aa 0x2c4068439031e)))))) (q (q (q (q (q (w 0x3426584c50d86 0x6d402386411416 0xd5c5bd418f8e66 0x15c43938b21159e) (w 0x6d40ed800f031e 0x15c4101418f808e 0x1a0c5a286890872 0x132c320818f066e)) (q (w 0x6d4007800d008e 0x17f46e5814a808f 0x6246ac414b8cc2 0x25ec04c814b0a6a) (w 0x2f9c1fa83fb0896 0xc2c17e800b0e32 0x52c26689da8297 0x94c375414b8016))) (q (q (w 0x1bec0b6418f8486 0x89c625416d837a 0x19140c7835f02da 0x2ed4333416d8eea) (w 0x5b60b6852f0bee 0xd3438f872906e9 0x7740ec824b06be 0x30c44bd809902da)) (q (w 0xfd41f883fb0896 0x5b6005871917ce 0x52c0b684cd0549 0x2fb421e800b001e) (w 0x125c539882f001a 0x52e0da80470876 0x9545b684cd0da5 0x70c22582430496)))) (q (q (q (w 0xc019802d1082 0x10f438c8a73105e 0x11c5f6843b092e 0x6d4005800d001e) (w 0x52c26589da82db 0x2fb421e800b02da 0x11c21d8497001a 0xbdc5e2414b836a)) (q (w 0x1f541318629059a 0x285448188891642 0x76c007814b10de 0x52e0da804714e6) (w 0xf6a0b6c3330e1d 0x112c06c800f0e32 0x10f438b8be707ea 0x125c2c8882f17da))) (q (q (w 0x3400580470876 0x5320e4c14b036a 0x6fc121824b04a6 0x724019802d0386) (w 0xfec22583b31862 0x1c5c5f383f507e2 0x29cc4178bed087a 0x52c2c8843b092e)) (q (w 0x6d4005800d008e 0x11c0a585910ff2 0x11e0da800d0016 0x6d4023813f036d) (w 0x10e448c880c8297 0x3425d84bd0876 0x6d402381db036e 0x156c2de8c5c829b))))) (q (q (q (q (w 0xf5468788c7123e 0xe2427d814d079a 0x29fc37b844b1222 0x3c21d84390062) (w 0x249c484803d0016 0x6d400681b7097e 0x5360a5804703b6 0x30e44888c7f0e9d)) (q (w 0x249c4848183031a 0x6fe48c873f0f0a 0x2cbc21e87191665 0x12344a086d1037e) (w 0x12ec0a5814d09c6 0x24640db84bd097e 0x340ed8047007a 0xf60da800b001e))) (q (q (w 0x11e5798a830cd9 0x52e6bd8b550379 0x112c1fa8ccb0db2 0x142c2c5872d1976) (w 0x2e2c334866d0c8a 0x6d4005800f001a 0xf421c8373102e 0x17f404a8c3a829b)) (q (w 0x344c28585010e5a 0x2b3a0dbc00b08e6 0x2cac0de8229044e 0x13dc6bb41bf8c82) (w 0x4014802f1a06 0x52c38741c9816a 0x197c2c585fd04de 0x2c220a5c4f70a1e)))) (q (q (q (w 0x36340e041d98cbe 0x352c38880070312 0x1b2c5c7830b016a 0x2d441b9814d0d82) (w 0x20bc65e83bb0e7e 0x12f425d848f175e 0x205c005800f001a 0x7020c4c1b5007a)) (q (w 0x2e3c031c13500c6 0x1d0c39f8be70d82 0x112c1fa8ccb1af6 0x76e00580070126) (w 0x2e3c1fa81871aad 0x1b2436787130d66 0x61e00580b51876 0x76c3208b0913f1))) (q (q (w 0xc2c0db8187012a 0x10e45a8814d06e6 0x205c007800d0876 0x5360c481b5007a) (w 0x1d5c0dbcab51469 0xa7414b8601063a 0x18d413982cd0186 0x21a447f88830f9e)) (q (w 0x35ec03141db904a 0x1d0c360873f171e 0x142c6c5800b1996 0x112c665814b02b6) (w 0x2c39f8be701ae 0x2bc2031c00708da 0x1f943dd80c3167a 0x17dc33382f7036a))))))) (q (q (q (q (q (q (w 0x1f92101c4ff0a1e 0xd7c1958b351b6a 0x17f43228661031e 0x252c101815b0a0a) (w 0x1fcc069809903b2 0xfd41fd84cd0896 0x205c006800f00c6 0x5342418189036a)) (q (w 0x2e3a031c03d06e6 0x112c2858d411b16 0x1abc06d8d050e5a 0x1d0c39f8be70e6e) (w 0x63e6c2818e8407 0xbf43308d090e15 0x14142858243031e 0x1143968d010382))) (q (q (w 0x1334225897b0092 0xdcc031820307ea 0xf440b800b001e 0x340a6846d0312) (w 0x140c2864063836a 0x63e66584f70296 0x25422583f50e7e 0xa9623680070126)) (q (w 0x72636586ff0391 0x38401482710dad 0xa6005872d1876 0x1240228a210381) (w 0x252c014802f1876 0xfd41fd84cd0896 0xa940e486e91ba2 0x2c0078063087a)))) (q (q (q (w 0x5340c4803d102e 0x332a014c1b5001a 0x18e003873f0296 0x2640ec8ced0ccd) (w 0x19040df80630896 0x2642d88b0080c7 0x34942fe868904de 0x1904031815b0a0a)) (q (w 0xf440b84cb0e7e 0x6d4005800d08da 0x63c2254063800e 0x18c21e8093012a) (w 0x205c265873f000e 0xa40a6846d007a 0x18e0da800d0016 0x17f433382fd0e11))) (q (q (w 0x1abc39685050a16 0x18c0e4843d06e6 0xa426586410e86 0x3c006814d08da) (w 0x6d401e88170016 0x6f4113870a8053 0x1cb412286af0226 0x2ac057850b0b16)) (q (w 0x2ca453984390cda 0x2c014849b061a 0x2a443ea4029807a 0xb340ab849b05ee) (w 0x22245a08b251642 0x6d4007802910de 0x2f9a014c65d007a 0x18e63186d9067e))))) (q (q (q (q (w 0x3094225818d15f5 0x205c005800701b2 0x34236803d0052 0x22a407e4099836a) (w 0x6d4005800d00c6 0x3f601e8029102e 0x93c09ec2450279 0x2c35785010b16)) (q (w 0x2c357813c8297 0x17dc189866a827b 0x52c181850f027a 0x2bc1868b7f0e5a) (w 0x10ec21c814d0156 0x52a0a6c03d0052 0x4f20a5c50b0e5a 0x17dc33382fd0616))) (q (q (w 0x8b209ec72d0a1e 0xff41fd81850666 0x1ad46e8870b171e 0xfd410141898d5e) (w 0x62406f85150896 0x4f40ad8505049e 0x205c00583730296 0x11b4247803d0052)) (q (w 0x53404c81b5001a 0x1b7c68d8706827b 0x112c15581430dce 0x90c12980fd07ea) (w 0x30ec4558d4d16e6 0x144439685fb09ee 0x11b4247800b001e 0x26424d81b5001a)))) (q (q (q (w 0x197c014813d087a 0x198c01e85810b16 0x9ac0c340fd829a 0x162c07e802f0a06) (w 0x342368817001e 0x53404c849b036a 0xf4014813d087a 0xbf418581868053)) (q (w 0x10f40148a17166e 0x11b424d8099027a 0x6d4007800d029a 0x23d2014c03d102e) (w 0x123c45f809988ca 0x3372014c029164a 0x35d456340fd84e6 0x1c3a09ec00701b2))) (q (q (w 0xacc0ad8d410446 0x1cb4682844b04d6 0x1abc06f8c790316 0x32f439f8737027a) (w 0x35d209ec4bd0976 0x2e546828b651a06 0x52e01e800b09ee 0x168a0a6ccff0fcd)) (q (w 0x256c33e83eb1962 0x31242fe41878246 0x25418a8ccb09ee 0x1cfc3868b990896) (w 0x4fc05a41898016 0x32f43658189000e 0x10ec21c837306e2 0xa401e800b001e)))))) (q (q (q (q (q (w 0x12ec25f84bd0982 0x1eea0c4c1b5001a 0x62424887e5029a 0x1304014800f1002) (w 0x4f20a6c1b5001a 0x3421c837306e2 0x5340da803d0016 0x4f60da800d09ca)) (q (w 0x53609e80290331 0x62600c80230f25 0xa6c14e814f0f65 0x1a7c3f38273059a) (w 0x63e31287f31006 0xa6c51a8ab50f49 0xb3431a864f1436 0x220c41288ff04e6))) (q (q (w 0x53c40f41bf8c4a 0x9cc1668a1b053a 0x3425c869f166a 0x18940da843b0152) (w 0xa7448286ae8393 0xd0413982cd0156 0x1d0c0df81c91122 0x18940c784cd098e)) (q (w 0x4f400684b90016 0xdc41b9843b0152 0x53401e81b50872 0x6d409e800f1b7e) (w 0x6d40068a79031f 0x1cb45a486ae8393 0x33fc166829d02ae 0xdcc31281c904e6)))) (q (q (q (w 0xdc42658743099e 0x2a3c00584c50872 0x10ec054818f0d02 0x6d40068029007a) (w 0x63c26787e50886 0x63e0da800f001a 0x1fcc67f81310f9d 0x3cc5ed41c99106)) (q (w 0x207c0a78151053a 0x9cc312869f12ba 0x2cd44b781d9859a 0x63c241814d0392) (w 0x6d400684b9027a 0x6d409e800f1b7e 0x1a040148a8c829b 0x7260a681b5001a))) (q (q (w 0x9546a4811706bd 0x1f145d0888a822f 0x10f468780a901fa 0xdc43cd83d902ae) (w 0x3f63128d6516b6 0xf400581170019 0x11943d34117836a 0x4ec08b87fd17f6)) (q (w 0x12e400587f301fa 0x120c09e8029007a 0x132c267818f08da 0x7240a681b5001a) (w 0x3c0a684cf0fca 0x272207ec1b5001a 0x52c5f38ccb0316 0xdc407e813d0016))))) (q (q (q (q (w 0x341fa803d0872 0x8c3c54117836a 0x63e2638800829b 0xa40da800d022e) (w 0x72456a844a8393 0x72601480fd0546 0xccc19681eb0ebd 0x29fc45582af09a6)) (q (w 0x5840ad843d0bf6 0x35945ad837116ca 0xa401e800b001e 0x3423680fd027a) (w 0x13344004161836a 0x17ec68186ae8407 0x27244558afd0316 0x12644008743066a))) (q (q (w 0x724236820302c2 0xa401e800b001a 0x61a0e4c0fd036a 0x61e190864f0c4a) (w 0x64011801f0f29 0x91609e8970845b 0x37426381170895 0x3f40da800d048a)) (q (w 0x62c24c810e822f 0x2c26689c902c2 0x3408b846d01fa 0x18c41a9410f836a) (w 0x1a7c4bb83190fee 0x1fcc40181618c4a 0x11b40a5810f027a 0xa8c0e481170906)))) (q (q (q (w 0x6d400684b901fa 0x6d4007810f0fca 0xdc46688514821f 0x131401e800b06e6) (w 0xcdc57e800d0996 0x45e07e81b5021e 0x359453f802f16b5 0x10e421e85b7022a)) (q (w 0xcdc5a28afd022e 0x3f408784c50996 0x2c007800d027a 0x3f6014803d036a) (w 0x2a8439a84110939 0x15c401e800d0972 0x24640da800f10de 0x3f416f802901fa))) (q (q (w 0x1aba006c1b5001a 0x112c05780ab071a 0x3e40b843b0e86 0x11a014c01d0fd5) (w 0x99463c403d8b02 0x2f5a07ecc6b008f 0x5d42b3810f8c52 0x8c00f8786822f)) (q (w 0x53c4498828827b 0x7f42c7414b82a6 0x11c1438c6b196e 0x62e056800d04ca) (w 0x159c0b885970a35 0x2a8c17b88328393 0x9160ba8629052e 0x93e1d583ad09a5))))))))) (q (q (q (q (q (q (q (q (w 0x9be00c80230ef5 0x9c631287b31899 0xa96307827506a5 0xaae13886250536) (w 0x188457c85e31551 0x193c33c867b0bfe 0xedc2e742db89e6 0x19ec20185e301e6)) (q (w 0x17fc4bf40f389e6 0x1c42b68b6e8607 0xdbc3d1887d0627 0xcc62c5866c862b) (w 0x1c3c40685fd0c9a 0xcb41ac81970a56 0x9b457e8c250666 0x1b2c37f80b5000e))) (q (q (w 0x12ec25e8cbd0e7e 0x22ea1a3c13f0062 0xdbc1b887af0626 0x5cc03d80428627) (w 0x201463487eb00e2 0x2441a387bb062a 0xc4c65e86cb016a 0x311c069844b0712)) (q (w 0x4fc0a087e3022e 0x34221843504fe 0xdbc59680a90982 0x1a9c21d84390062) (w 0x5a2021c4e10c7a 0x31d4379834d8a16 0xf542fc8cbd050e 0xd5e184866d0cd2)))) (q (q (q (w 0x112a1d5c85b108a 0x3f41d9ca7f068e 0x13041dd87e707d7 0xc459684bb097a) (w 0x223a1fec13f0872 0x24da201c85f1866 0x1276505866d06b2 0xc4596887514fe)) (q (w 0x2002271c43907aa 0x100c271c4e31866 0x10e426083fd07aa 0x354c3fb43fd827e) (w 0xf544e980d30022 0x31a4619807118e6 0xff415187e51002 0x110c21a80430756))) (q (q (w 0x2a425d84c1001a 0x10ec21c8031165a 0x10e270863d0d4e 0xc41d9c13f0765) (w 0xd6453f893687fb 0xf54505866d027e 0xb4c4be885b07fa 0x10e40188b2d04fe)) (q (w 0xa1c285858c8a2b 0xc2433485f918ea 0xb444be8c930806 0x1cfc3bb813f07d6) (w 0xeac25d84bd0776 0x2cb421d80310a2a 0x138a294c00d0872 0x138e1ea8403027e))))) (q (q (q (q (w 0x14541d582d10a52 0x18f435385d30086 0x2cb426084e1001a 0x10e21d84390062) (w 0x130429ac00d0fc5 0x341d987e68b23 0x10e40188b2d0982 0x22121d9c27f0876)) (q (w 0x12722d1c88f048a 0x43a24ec43907aa 0x242446381750ad6 0x34c2d1849d021f) (w 0x10d41d98371188e 0x2a4270863d0886 0x164421c836f0876 0x207c0b789b68767))) (q (q (w 0x1ff403b89af0ada 0x20043fa803d0fda 0x16441d98273189e 0x10ec05484c10972) (w 0x17e414340438086 0x161c33481690767 0x100c44583090b02 0xfae1f5885f111e)) (q (w 0x2d3c199832d17e9 0x1646225893b0562 0x10c3f283571001 0xc459684c1001a) (w 0x1272021c43b0872 0x3428a435794fe 0x4fc1f5449d8876 0xeec29486f30ba6)))) (q (q (q (w 0x12ec25e800d197a 0x10ec21c8031165a 0x2b42c843eb893a 0xd740c5452984ca) (w 0xfaa0c5c0fd0b1e 0x10e4260849d09c6 0x242a1f5c0430876 0x14541fe8371048a)) (q (w 0xdbc59680a904fe 0x916493885d0872 0x21dc07e8b771865 0xfac4938891048a) (w 0x2cb421c843b001a 0x315a122c4bd0976 0x110c16680438086 0x5043dc43eb848a))) (q (q (w 0xb44221804287fb 0xc412283eb0756 0x3421d8439165a 0x1b4457e80b48087) (w 0x2f9c1dd83350262 0xeae03887a6848b 0x14d462380fb08ca 0x112c0698a7f0276)) (q (w 0x110c21a83f5099a 0xc4054827f0c7a 0x21321f5c43b0872 0xccc159449d88ca) (w 0x30ec364804d0d66 0x1c440dd44e3816a 0x17f419985010a56 0x138c04a8afd184a)))))) (q (q (q (q (q (w 0x32041868a7f0896 0x9142398d131716 0x2d446e183eb048b 0xc413f88790086) (w 0x112a1f5c43b0872 0x3744e48afd1a3a 0x14565f383bb066a 0xfac4478203031e)) (q (w 0x10e401888790086 0xc341ab418f8876 0x10e41ea80310cda 0x21e42d1810f0407) (w 0xdc41b780a904fe 0x80c423410f8872 0x9fc43c810f10b6 0x43e21d800d031e))) (q (q (w 0x91400684cd0fc5 0x10c006897d05a6 0x10e4018827f10f2 0x63e5a8810f0876) (w 0xbdc14f86190a39 0x211c0ba86290ad6 0x80c442887d0cda 0x340c7837107aa)) (q (w 0x10ec054827f10f2 0x309a0c7c43906de 0xb4c42d43578aba 0x43e006810f031e) (w 0x53600c801f0299 0x146c297855d110d 0x20f444283f507f6 0x17dc14381570a16)))) (q (q (q (w 0x15fc3348b8b0bf2 0x211c42f84030612 0xdbc21d8879001a 0x32da0c7c10f0872) (w 0xc2463a82870a16 0x2b402382651866 0x1f921f5c4390876 0x63c1f58245099a)) (q (w 0xc443c8043001a 0x43c5a8843b0872 0x100c6198202831f 0x10ec43c818f07aa) (w 0xd7a087c10f0872 0x63e1438cb703fa 0xccc101c52b032d 0x91622282af0562))) (q (q (w 0x100e17c83050e1d 0x43e021810f0331 0x34295c49d10a1 0x26a22c7c0430a6b) (w 0x5cc0b783c701d2 0x3c35781db0122 0x10644798ca5071a 0x15b41d489d3083e)) (q (w 0x209445c88f900ee 0x10e41b78b2d0546 0xe24166827304fe 0x5c0bc881e8833) (w 0x1f2404888050f06 0x9cc13f80a9016a 0x20245fe88bc8b23 0x1a842c8810b001e))))) (q (q (q (q (w 0x1b4420c84651186 0xfd422283bb0e86 0xc459680430972 0xb3401e858f0872) (w 0x43c31a843b0152 0x106623288bc801f 0x2f6c0c1838711e6 0x3c22580d3076e)) (q (w 0xb342c782730086 0x3e021896f021e 0x3c3fa84cd1019 0x10e4054858f189e) (w 0x371a007c10f0876 0xbdc3b0829b0c52 0x3c1b883d50cda 0x10ec05482a30086))) (q (q (w 0x43c16682730872 0x43e2638970801f 0x19a2007c043001e 0xece28583878766) (w 0x11166df8c330612 0x163e021800f1b7d 0x31d414386fb02d1 0xc241ea86690bf2)) (q (w 0x3c222858f1866 0x3421d84390062 0x2a421d400f8086 0x10c0078198888b) (w 0x159c2c9851a801f 0x9141968d908087 0x1c04a8afd0896 0x91600580b514fe)))) (q (q (q (w 0x9fc32e800d027e 0x1cfc21d8031001e 0x1bfc36584bb097a 0x2c21c8371197a) (w 0x2e622c7c4c10fce 0xd6c57e82b3009a 0x139c1a383d50bbe 0x29fc3a2844b10b2)) (q (w 0x2c13f800f0f82 0x217421d84390062 0x211c09f800d10a6 0x1f121a3c58f001a) (w 0x2fdc19084e7827e 0xc845fb4591910a 0x16de48387d70b47 0x177c2db81170625))) (q (q (w 0xf341ea814106b6 0xdbc0548afd13b6 0x29fc225838905a6 0x10e4018800b04fe) (w 0xd6c10541178876 0x5ac14d84e305ee 0x9ac15983d507ae 0x1344ed86f504c6)) (q (w 0x2d45cc86cd18f2 0x3453f844b022e 0x2a4005862504fe 0xb4c21d84390062) (w 0x163c1a38591027e 0x12f425d843b0152 0x131c28a4117801e 0x2cd40df416b899a))))))) (q (q (q (q (q (q (w 0x1fcc5c181608627 0x252c40183ed0972 0x5861fa83fb099a 0xd1e0a9814f0539) (w 0xc4c0b0810f0a29 0x2c00784b90152 0x10ec1b88373022e 0xa9414e410f8872)) (q (w 0x11140b0c1750c4a 0x220c4be88850d3e 0x9fc0068891108e 0x138e09887e287af) (w 0x193c34f89b50f82 0x1456006885d10a2 0x58455186710a3d 0xb4c312817517ee))) (q (q (w 0x1f4409887f482c3 0x584478869f136a 0x22ac401451f8c9e 0x5d414e82630b1f) (w 0x1454169851f1216 0xdbc05486250972 0x43c1eb843b0872 0x43e00784b9022e)) (q (w 0x45e3278635036d 0x286c1a387a518ae 0x110c21d80a90536 0xb3413986250972) (w 0x1a7c5f5881e836f 0x34403885d10a2 0xf5e16682730c4a 0x6fc1a3869f04e1)))) (q (q (q (w 0xb3422282a30c4a 0x43c0db896f07ae 0x212a087c00f0972 0x3f412241b78d3a) (w 0x1cfc1dd86cb0dfe 0x6fe25d84bd197a 0x42c0df83710fe9 0xc443c865d001a)) (q (w 0x28e4260843b0872 0x4fc0df4245801e 0x3c32e800d06e2 0x10ec21c803110f2) (w 0xf5c522886a87af 0x9160878a39048a 0x31cc02380d30a51 0x10d416b88450f3e))) (q (q (w 0x2a443c863d0886 0x30ea1ebc14109c2 0xd6c57e82b3009a 0xea421288710bbe) (w 0x1dc2b5844b0712 0x14564318a7f0f42 0x14a43f681b71561 0xf5c28a80470316)) (q (w 0x6fc1e683d50282 0x197425c800d0216 0x10e4018836f10f2 0x12ec25e84c10876) (w 0x13fc007810f1472 0x6dc3eb41bf848a 0x290450087c90316 0x28e412284ff037e))))) (q (q (q (q (w 0x3c25c84bd0976 0x10ec21c836f10f2 0x6fe6e1818b821e 0x119447c8d6711e5) (w 0xfd41fd894b048b 0x9121ebc10d0972 0x2f9c23985fd09ee 0x22ac25c810d07ae)) (q (w 0x65c575870a848b 0x252c12482510a02 0xfc41fd8d430bb2 0x8a42ed43d787ea) (w 0x1c2c199824913ce 0x141414382f9060a 0x2f9c23985fd0a02 0x65a1ebc26507ae))) (q (q (w 0x2bac1fa83fb1296 0x11cc3268be703c6 0xb6a0f1c7030bfa 0x43412288b91ba6) (w 0x141414382f707ae 0x197425c800d03c6 0x1abc08580a9001e 0x1c0c07e8765049e)) (q (w 0x10e401880470d6a 0x22ac21d80ad10f2 0x1fd40c581bf04ca 0x43c6df82651156) (w 0x1f920f1c1bf0316 0x916435837102d6 0x99405888ab0f75 0xc443c81e3048a)))) (q (q (q (w 0x62c087843b0872 0x43c6df41e3837e 0x93c57642458316 0x99405687651156) (w 0x13fc12280fd008e 0x21e40c581bf03c6 0x62e21d84390062 0x21dc44882650b1d)) (q (w 0x1ff20c5c18b021e 0x261c3fe41bf947a 0x78e1b783710fea 0x273c22585a71735) (w 0x1ff40df869d071a 0x12e43f281e30022 0x12ec26086350546 0x14fa0dfc4390876))) (q (q (w 0x1dfc1c48c5b0c32 0x26ac069820d0896 0x158c62080fb03aa 0x1fb43fb80770346) (w 0xdd4168863509f2 0xa8c65e80110e56 0xc4054800b0976 0x13043f1843b0872)) (q (w 0xaec0ea41e3801a 0x169c1208c730d36 0x177c63480770ad6 0xf543fa87ed0bb2) (w 0xb440f18371079a 0x10e40df87e50fc6 0x1384260843b0152 0x3431e8443086a)))))) (q (q (q (q (q (w 0x6fe31a864f0972 0x2fa20f1c72f05b5 0x166c12f88630ada 0x21a440588710efe) (w 0x916086800d108a 0x268c33d84a51949 0x1dfc2e1872f0b36 0x43441288f90f9e)) (q (w 0x1194461424f86a2 0x252c1c6801087af 0x22f46e9824d06e2 0x131c1eb85bd08ca) (w 0x10e4058824f12e2 0x2bd42d382450876 0x18d4151810d139e 0x3c087818b037e))) (q (q (w 0x6fc6df42458972 0x11ce007810f0316 0x14f42068241160d 0x68c2b18933195a) (w 0x5dc12081d689f3 0xdc44788b390ad6 0x13e4479838d0022 0x39422587c70712)) (q (w 0x1dc40280fb01a6 0xb443f984c71172 0x2c151800d10a2 0x1faa27cc36f0152) (w 0xb6c3978021002e 0x1f8c3dd846f100a 0x1a7c57a83510cba 0x5c3c1446f8c6a)))) (q (q (q (w 0xb6c39785018042 0x20142328dd30f92 0x1a7c57a83510a56 0x10e423980b109f2) (w 0x6fc122843b0152 0x197425c800d0c6a 0x3e0c5810f001e 0x110c0078c5712dd)) (q (w 0x1e92087c4e5001f 0x168c0c34117822e 0x62e0878970830f 0x6fe130856d03a9) (w 0x104c5038c7d0db1 0x1c423581bf11f2 0x60c13581350f5a 0xcd449b89c91156))) (q (q (w 0x23f424b87130e96 0x10d43e780c3030e 0x11b4241863d0886 0x214416984cd10f2) (w 0x61e44180dd001a 0x1dc0ba856b03a5 0x10f41b988b911e2 0x27240b58183015e)) (q (w 0x220c16981870932 0x43c007800d10a2 0xd5a0b5c18b10f2 0x1b620c3c62902ea) (w 0x332c46181911a32 0x4d43d38b05009a 0x112c4e488ab04d6 0x3742368465066a))))) (q (q (q (q (w 0x120c2668497166a 0x21e40c5816b0972 0x8c46164245801e 0x6741f081cd003e) (w 0x12e418942db9856 0x13cc03482da8627 0x31c14a8793020e 0xd4c30683130172)) (q (w 0x42c33a83190f4a 0x18946d2869f12ee 0x25f4407888f0c9e 0x120c25c800d108e) (w 0x9140b5810f001e 0x265c09887c085b7 0x3442d864f0d3e 0x22ea189c00f0906))) (q (q (w 0x11941c188c702c2 0x30ec0548b65004e 0x10f4225804d0bf6 0xcd44e488ab15fa) (w 0x10d46b283cb07a6 0xc4c09880dd10f2 0x13340b5824505b6 0x3c23684b90316)) (q (w 0xa044d24161821e 0x5ae412816f02e6 0x1894507831f022d 0x5ac0ed849b11fa) (w 0x12e40068851104a 0x9cc151810f001e 0x2afa08bc161059a 0x3424e418b8d4a)))) (q (q (q (w 0x1dfc3ab898c83b7 0xb1c3c1424586a2 0xb04072819b0eae 0x18d413982451a2a) (w 0x119440285010186 0x2f6a16dc2cd0186 0x11943e443138342 0x3c24d81db05b6)) (q (w 0x6621f0c11702c2 0x58408b83e103b2 0x3c24184b9021e 0x45c3558868822f) (w 0x66634f81e282c3 0x45e08b82fb02c1 0x2be439780f30331 0x1a541a889e90c0e))) (q (q (w 0xb4431a869f0c9e 0x58626687f281e7 0x29c41a2831100c5 0x18e1dd80fd127a) (w 0x1f1a0f1c0e91321 0x23e217dc0b70182 0x319c4e988f1179a 0xe3445c88f300ee)) (q (w 0x31ac06d844b0712 0x2144168889f086e 0x11c21f0c00d091e 0xcc33386af0a16) (w 0xa2414685f904d2 0x18c44183e1087a 0x11b46e88be70776 0x123c184889f092e)))))))) (q (q (q (w 0x7e21f0c117001e 0xf82238c25b04be 0x586007848f02c2 0x1abc57e82e10289) (w 0x3f4145843d0066 0xb86371804704ca 0x9a414482f91909 0x10f41b984f70d5e)) (q (w 0x2d945ff8c5887c3 0x193c47c824d021a 0x1f41918122821b 0x95c2d387ad146a) (w 0x2a40868b3f0bb2 0x193c4128483087a 0xf4c1e783d90c6a 0x12e43f984cd1aca))) (q (q (w 0x1f3c007800b08da 0x43c0b088fd1106 0x43608787f30262 0xf4c3b28c6b0879) (w 0x9362368be709a6 0x35a43ac82e10ea5 0x936023846d049a 0x2944132800b1156)) (w 0x584087810d04ca 0x86c117001e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,8781695141208258961583),(5,67),(6,544992735355641897),(7,311997463817137342027762688085),(8,17614197995917986568899581996653780998),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(20,89619996639262),(30,455616643811156761033868877916),(33,9335137994714465509540),(35,47832447229959),(41,963883583378350217),(49,11419163611827416477215396582628688936174583455775),(53,8523301086745796616327),(65,13825794191),(66,5132053815797784654234914101256263),(70,7674638263315883761806),(71,8892344050210917433480),(75,633902378470199081030495633462),(76,13489758304),(98,81919253839900),(103,64382089111547529435299997),(104,7859137233649826865285),(113,1744450652739608897727085804568580),(115,83021986971678),(117,9334881264245931221140),(121,5172640914601323059109800831107229),(126,123615875171906914477318165),(128,5152252031876799858599500044206227),(129,9224371956933029240979),(134,5172569084154403715835102082293845),(135,311997463817137343127475642453),(137,34088081924117),(139,5172326446394993095448576505061428),(146,16913277052),(153,29319919527919615060901909),(155,10470162529),(158,981897982156111924),(162,3209981194294503047187),(163,995412079304810661),(164,9445872508950931800237),(165,828761848178442340),(166,1135026966690889852),(179,10773132750418941878276),(180,10773348923201055662084),(181,631417126670668436806405759072),(182,14905446627756328017964),(188,828761848849604741),(191,810742502202318980),(192,69825297096763),(195,1040457421158785193),(196,8043708269823003770934),(197,544749234625593171526932471956),(199,2028404387190916764624879892971526),(201,463901001544548359),(202,10846928735012546469894),(203,10847144907794660253702),(204,5172640914601323059104852558979220),(211,9408924972111030313161),(215,819750800968704134),(216,1035923583082487942),(217,1035927981531652230),(219,77078356138427326098120900),(221,224307217989731),(223,72845197051654290325774472),(228,1085493417432424617),(229,833265998501306502),(236,77078356066365883635130549),(237,8301791504434129985621),(240,138554573168781),(241,855785096552456327),(243,1148557009375518910),(245,1806001728584532012),(249,633898146676441616215547707565),(252,102266259734690),(255,28413151353713248478396437),(257,88859700516782703827542022),(264,633901773675207329297907171490),(267,8892402627796626940069),(270,626470504595802700874704461969),(278,1035947774888738918),(290,5172487397643522999219932435292308),(294,11510708184478845616975316262607903598647741497372),(295,5172640918832637084132904761294876),(311,8043708269822064246824),(312,5192928284426210489173364251574420),(320,1008906931979452512),(331,846777897163456660),(336,9076653869361651949718),(338,77380661434346622783234227),(339,807175292440344976820114178054),(341,42540468506031001307075497059574628500),(350,9335097462319832539309),(351,855785096552431766),(355,6936804533563372576901),(359,1121496924677243028),(362,1121499673456427156),(364,67793203891239154089839961206641909783),(365,9408852888125491716253),(366,15053110685878018875453),(367,69826169790551),(369,9445881521099398504638),(376,9076897086833086128283),(381,1008892638194090080),(385,1112492474403037332),(393,77075773324012988014968967),(394,72845086362182642303418384),(407,1783483730783207455),(408,563005484933021741),(416,9372085499664435429404),(419,1098979476296196244),(422,88255606532848564664836100),(425,77380661434359819607163062),(426,628947897897719350262158770324),(427,9003051565391419875492),(434,99515802632276),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(442,1459221259950268420),(449,954875284611965060),(450,1026932878649892996),(451,563000534983155748),(455,1468229558850871302),(456,74357719601440902302261449),(462,963883583378350214),(463,1035945575462789254),(467,544996034964398118),(469,109962505297936),(471,9003096605238333579460),(472,1148557009375502556),(473,37782953708079374922121269),(475,8523224525002509721750),(476,5192928284428129117191315299475606),(477,15053020595190753755202),(479,923326993851793540),(481,932334193106534532),(483,986377388634980484),(484,119860593524899),(491,16107970672),(493,30226281734106831722168324),(496,36264914492018204440254753431783131680017729355782),(501,309512818325312516277162909736),(510,139647641436257),(511,4685734330490177342700902465847428),(513,1819512527668027438),(519,123314603042287727034376258),(520,495452590638030889),(524,15436882022),(537,981902380739747986),(546,9999974485),(550,122608969900183),(567,5172640914601322892457364506787868),(568,1085469776657326242),(590,15100870696),(599,9445881522748665798861),(625,11274616861),(627,100066027905078),(638,15436906723),(640,13423108230),(641,4612176966318350024741),(653,1062977070777794724),(656,1071984270166614182),(661,11275075624),(665,1067469673342738564),(666,6198651001502368981077),(670,1071984270166769830),(672,125906229469331),(699,1135039063399170220),(700,9408915964908889538722),(701,69827377872990),(702,1144052860663316666),(710,13429734148748914294828),(718,9445818464106941382829),(722,1035932930072174726),(726,4686022496006420889679),(727,67793203913522074354191896891502092311),(728,314470321470415540720478142508),(729,9408924972110828724393),(730,810717758291107892),(732,13503584177088541343790),(733,13503584176538181550126),(744,1144046262788145326),(785,1067478469435760772),(787,8560320698775009263749),(804,8523251547150365327510),(813,105015844151461),(829,1153060608667254972),(831,4949479939901214698630587385962646),(834,1107989974287311011),(843,1153061708313116862),(844,125355601207437),(852,1751936540138848260),(854,1769950938648330244),(855,1787965337157812228),(856,74357940935341591244529842),(857,1751958533056086060),(858,1823994134176776196),(859,3318039),(860,1842008532686258180),(861,7748447747163028619411),(869,3252501),(872,3350805),(874,959367887847833764),(876,262470492037476332793191841836),(877,1148550411634647238),(878,3186971),(880,144296340892049234050952912657769606340614),(886,3350817),(889,3252517),(890,3285285),(896,3285287),(898,3350823),(899,1769972931565568044),(901,1783483730447679532),(902,1992383480595245744132),(903,1819512527466643500),(904,1842030525603495980),(905,14352044320389790793794),(909,77075773324009688204820582),(910,17614299425298978765985462970919084038),(912,120897230824728158263427102),(913,77380587593330982452273328),(914,76473782561670214143615044),(919,1139514621251829917),(924,3285319),(925,3318087),(927,14942340130748496445506),(928,9445872508951535780027),(929,14610298737421724516418),(930,9408979020804116619421),(931,8892371076208741654664),(932,15053034108739421585474),(938,32040223973969267557703684),(939,851279847053607069),(942,8449455565305607004329),(945,80273342496875),(947,633901773564567414845756317716),(948,15053110685878018850874),(949,16912310364),(950,14965989398),(953,623995533130310267332200071364),(956,1148550411634647206),(957,756685010740740136),(959,1148522920622260386),(960,1026900988382969956),(961,109960961769604),(964,954843394345042004),(965,1134987379439861884),(966,1143994578694602878),(967,1080944183911415920),(968,963850593599782998),(969,819735405523927094),(970,1035908187637710950),(971,631419243840446821342454792354),(974,657604719426961424),(978,1139514621721690274),(984,8486529173794392449040),(985,633902378470018916152197423266),(990,9076883578782177681577),(995,1008886589873487968),(1007,572025879535558743),(1012,74357498236005667501957255),(1013,80273342496798),(1021,626473526762809309505936179350),(1026,100616656552071),(1030,32040223973969267557703701),(1032,810728206269186100),(1034,3984965149811403989012),(1035,68726255427661),(1037,77078356138423475190014114),(1041,631425591586668718407550746814),(1045,5192923329041194566386265514852509),(1047,68725986992148),(1050,68725181653069),(1052,1035953266741813289),(1072,3837377668281373466665),(1084,1491011),(1085,138548934582325),(1098,1026930674324283433),(1100,2150098844208105591415719610859524),(1104,1026915284316102793),(1105,604183654732200676539210301577),(1106,887309742778802308),(1109,47832447205407),(1110,1116972980930379896),(1111,8560329705973257527462),(1113,8560329705973257527465),(1120,69827377856572),(1130,981901280825409620),(1139,981902380337037398),(1147,17047494782),(1163,1080983771162443888),(1166,1144034165945630846),(1172,56631359103055),(1173,8855473083358559150134),(1174,69827377741886),(1175,572025877991710751),(1176,779213455781740692),(1177,69823140833611887920095368),(1178,1153061708313116883),(1179,67624126308374),(1180,69825297047574),(1181,34088551882774),(1182,391847256133115935),(1183,69827377725500),(1184,123314344747336099095494722),(1185,69824827285535),(1186,1144046262788087982),(1187,8744567407048492089396),(1188,8744711522236567945300),(1190,16711843924),(1191,2039892),(1192,249),(1193,16644841592),(1194,16643981408),(1195,983136),(1196,13540387581146570522690),(1199,15033172052),(1200,1843284),(1201,786516),(1202,15033172054),(1203,15101247574),(1204,1843286),(1205,786518),(1206,76473561187228334476247236),(1207,17046683744),(1208,786462),(1209,9445881522748867313852),(1210,69827176415287),(1211,9408979022453115945148),(1212,8412724170455587283040),(1213,19949268407121976427069444),(1214,101708449873960),(1216,10469769244),(1217,30240126828564),(1218,9445872508951536042172),(1220,9002857885867424587923),(1221,9002970478057333629075),(1223,9408695262688423854230),(1225,59848580340445931772117127),(1226,5192923329040936262423041348542620),(1227,9445872513898734067869),(1228,302091223530431626903634198572),(1229,734156016010969188),(1230,833251696594714652),(1231,1143997327339405366),(1232,101712006660136),(1233,9445872508949925167261),(1234,77075810226509984157679766),(1235,8560320698775009566884),(1236,77075810226508334890238102),(1237,1044936279962443912),(1238,1153060607592603709),(1239,7416419872882348327024),(1240,9408668240540568174742),(1241,9335097462319832473764),(1242,9445872513899069612189),(1244,77380587593332631719485609),(1245,74357940935342691024781490),(1246,117658213949526),(1247,14362001437),(1248,14362574934),(1249,14362091606),(1250,69822679760934),(1251,454896551270432809),(1252,47832447107103),(1253,74357940935341590908985522),(1254,2271904730338006202848682145497134),(1255,9445881522749001547998),(1256,382836208453361669),(1258,348491185552484634634799332257669102141602),(1259,10773389486384832880644),(1260,32989040255012),(1261,262473514794756239832709087236),(1262,75566940623001156505264275),(1263,69825498636358),(1264,76473561146694288360972484),(1266,4058752127206357917734),(1267,34088551882790),(1268,633901773896676362166604251298),(1269,3837386693623106936873),(1270,77078097897519443577815218),(1271,75566866777478066511241399),(1272,73753182904656193364131925),(1273,9261364533069216522436),(1274,508962286787174438),(1275,631406850801201707510618407062),(1276,69827377856604),(1277,69822679785510),(1278,76473634987712128990462130),(1279,50583239565341),(1280,53332018634781),(1281,68723033915412),(1282,1148555905367113890),(1283,68727664943149),(1284,314473646348532946167048814636),(1285,68727664713805),(1286,77380144857964065217847501),(1287,9002857885317668872356),(1288,3732416498465690024694163004235870),(1289,1040433780048076967),(1290,876594),(1291,4612172464368527114300),(1292,77380661434355418943291554),(1293,9002839869819446468756),(1294,981897982156251301),(1295,13221142548),(1297,572008833883758630),(1298,75566940623001157109170323),(1299,13221199957),(1300,117656267702335),(1301,98964569841716),(1302,633901773896676373163666931885),(1303,9445881522749001547966),(1304,17046683745),(1305,30240126844950),(1306,631424986976139917556459077794),(1307,68727664902197),(1309,563000534983155732),(1311,75566940623001156706558099),(1312,98966516277300),(1313,16912449633),(1315,11275083816),(1316,1638497),(1317,16107044961),(1318,2039905),(1319,12214607926),(1320,46732801359901),(1321,69827176357919),(1322,1143983580423577623),(1323,40878466961410820634091620507504132230),(1324,6494042135699504857224),(1325,10134151238),(1326,14227873876),(1327,12080390196),(1328,116558702321748),(1329,130300517253180),(1330,572025878663061559),(1331,9003056068993060806820),(1332,32989040214047),(1333,123151745278007),(1334,1008859098928046103),(1335,15033663584),(1336,32989040254996),(1337,68725181227028),(1338,68725181423645),(1339,9445818464106941358256),(1341,17047216301),(1342,1035937876733272169),(1343,215421516141055859897210675204),(1344,9076694401758298259591),(1346,71939646596761015184359593),(1347,609136019573626447386241278120),(1348,563017031214735420),(1349,9076838540034976899143),(1352,846777897163456669),(1353,8523251547150365376687),(1354,9076843046387409870919),(1355,1035937873579024425),(1356,9445872513900143747260),(1357,9076843046387410083975),(1358,4464575992129231691817),(1359,1022420481855627428),(1361,1022418282630906004),(1362,8781690634858913120422),(1363,9408911461862038323366),(1364,633901773527669423098173825172),(1365,1080989263015518249),(1366,8523224525002509566087),(1367,954832946366963796),(1368,1080963973643952151),(1369,8449437547608159715461),(1371,20771662150581448313653463905917583404),(1372,9076626847213997645974),(1373,77380144857964064949264560),(1374,75866884406893704238850142),(1376,8523251547150365401238),(1377,77380661380311127192035504),(1378,74357940935336641697374386),(1380,9445881518349948297423),(1381,69827377684511),(1382,73753367372096930460573897),(1383,69827377872958),(1384,633902378211998707192077582498),(1385,1080973869852729385),(1387,77380661380311127124476073),(1388,122407650373614628820762655),(1389,47832447229983),(1390,454892702778163205),(1391,1139511323186765957),(1392,8855464075059792781364),(1393,9372026978707803414633),(1394,8855464076159304409142),(1395,1080989268317249641),(1396,1080990362527146085),(1398,30225949706249592599789572),(1399,9408924972111030050985),(1400,564567155771016743521914953876),(1402,9445881522749001416894),(1406,47832917008403),(1407,53332421550148),(1409,9445881522747390746814),(1410,9408924968812025708689),(1413,9445872510600199241915),(1414,136347965653055),(1415,117653516050487),(1416,77380587633871627382005948),(1417,69822679752751),(1418,1008928926910300366),(1419,70126220825214540153864254),(1420,14831755284),(1421,69825297080351),(1422,905324691513852052),(1423,66498963705999737037668492),(1424,16912310332),(1425,572025879736918076),(1426,8389484636),(1427,68725651243067),(1429,69827176046639),(1434,15100985398),(1437,9408979023553701462238),(1440,58830852235300),(1441,9408979020803647135934),(1442,4685941425714160394281),(1443,30239858483222),(1445,77380587633871627313913876),(1446,68725651152941),(1447,252563344687448504474666156038),(1448,8389361723),(1449,463901001544704022),(1451,486445941273698340),(1452,77380661380308928101482672),(1455,307042983687456031321362907180),(1456,8523702366),(1457,8523595835),(1458,468429893161099341),(1459,1153060606586691772),(1460,9408924972110828986569),(1464,108312969494662),(1466,1026940575633997924),(1468,33539064520742),(1469,468400752277233669),(1470,77078356151936474907336882),(1472,58830852235332),(1474,77380661434359820882550991),(1475,9445872508950931742893),(1476,3578902549026356379652),(1477,68725584339004),(1478,77078097884011393944461478),(1480,74357830281905344559374511),(1481,1148557009375109293),(1482,463926292258414633),(1483,77380661380308376600780976),(1486,9002857884217955917981),(1487,8560118013149324804231),(1489,14831755332),(1490,77078245480477032680317118),(1491,1098981675520925859),(1492,9261364504478491115668),(1493,609136625549340423124380074134),(1494,9297978721614351212598),(1495,68725986992196),(1496,563017029805056045),(1497,68726725247067),(1498,33853944789819434383802372),(1499,277331515718272872864387997757),(1500,4706088535477877643381044008779910),(1501,56628540227631),(1502,614085967227608363418852180116),(1503,119859250946199),(1505,1886474563802689492889026859032582),(1508,76473782561672966145056988),(1509,9445872513900143747292),(1511,4612194982366663966773),(1512,8855464068462723014696),(1513,572019281996005438),(1514,51682885427231),(1516,9371702663459204046949),(1518,7859159753297432559764),(1519,73753367372096930460377261),(1520,9003074085041173471396),(1521,1080995317645303982),(1522,609136019573626447386241253544),(1523,2555846082366163931527589801771038),(1528,9408884439714182586569),(1529,5839020087),(1535,9445881521099398504670),(1537,9445881516150522241214),(1539,14647165178680061501444),(1540,828755250236260497),(1541,9445881518899099820187),(1542,563017031214735413),(1543,8449437548707872800916),(1544,76473561187228334476247204),(1545,4949482416688578056024804088381572),(1546,69822679785494),(1547,69826371108919),(1548,77077581330140232613699719),(1549,67076786413621),(1550,73752924434039987816964244),(1551,9999917124),(1552,77380144848956864553427119),(1553,77380144857966262831538351),(1554,47832447107091),(1555,9003056070092773687460),(1556,69823015346224),(1557,9408852908469007302810),(1559,8781695141207319584934),(1561,68726725247029),(1562,6308945987),(1563,68723033915428),(1566,1062977070777794597),(1567,9076626847212990808211),(1568,70126220762173494038659208),(1575,1031424932129874068),(1577,1144046262788145329),(1578,14315123789751604518916),(1579,139652338819167),(1581,8523251547150365376678),(1582,9408911461862038323398),(1583,8264965586775809491040),(1584,9408924972660920205478),(1586,604186074354943536044875022504),(1587,1040457421293019305),(1588,1179745),(1589,15089819494550180372486),(1593,614085967227608363417577095313),(1594,563000534513369133),(1595,563000534983090213),(1596,47832447205383),(1600,68727664771117),(1601,69826371084375),(1604,30830486412040401280090116),(1606,69827377725493),(1607,252559716987521837668862312452),(1608,8486529194685113376822),(1610,262463237744553761983627837444),(1611,609138438975003848568770707606),(1612,527425932573054203882028130429),(1613,9076870067985376010409),(1616,247607956756593339174915981316),(1617,572017631654699070),(1618,1008926177124515936),(1619,77380587593335931865243849),(1623,8781690621112601616550),(1624,1067474069576982676),(1626,1107986125795221654),(1627,2028404386586195586886435954900998),(1628,454896551270432813),(1631,13503521126143398363185),(1632,1031424932129947781),(1634,1071983720276615337),(1636,9076870068535266394247),(1637,262474119257666047147430658054),(1638,9076766459352336187558),(1639,463904850171043881),(1641,20771479616327491572077834781940203566),(1642,3837386668332997222408),(1644,51682885427219),(1645,1013427577728589958),(1647,51682885492767),(1648,9076653869361651949734),(1649,1652879341253935148),(1651,2150190453584401461496005454520324),(1652,30830597092504843537399812),(1653,2535563670948496279326199804018734),(1657,1319612968828518444),(1658,68726725238869),(1659,68726725247027),(1660,846763051541692509),(1661,68723436593188),(1662,1643872141999194156),(1663,139100503318685),(1667,3837377684774584492037),(1670,17613609726801645310645872814238875652),(1671,508966138500743209),(1672,62126568210473),(1674,9076653868811761819798),(1675,963883583378350231),(1676,68727060545581),(1679,262474118076930293647676858374),(1682,1819524075560099884),(1685,614085967227608361769584795798),(1689,53332152868895),(1690,119989097627488584571437060),(1692,2287666511357753499685),(1693,105014568083509),(1694,119989023840511190087385094),(1703,123615875086332472095555588),(1711,29140078370836),(1713,69827377684559),(1714,2515281263158786803703400460992540),(1717,12027736554903505084422),(1721,1801498678444589074),(1727,626471413061253009550160543838),(1731,172884047579944536523232365190066219761692),(1733,8389492795),(1734,1189003628543787012),(1743,8389484597),(1744,29139474292756),(1745,454892702174257172),(1751,163425616602537183589726994436),(1753,1148518522441482390),(1755,9408924972109151125670),(1757,1843230),(1758,123701367070775),(1759,12080382004),(1760,76169005104756330836492342),(1763,15302664292),(1764,1010197459362776192571587182654),(1766,15301640288),(1768,119688268305299409180672066),(1769,1139532215182163996),(1771,9335137994714801275044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4320b0c6ef02d1 0x36ec08642e1966a 0x2f3c63388ba879f 0xe241c688c3117a) (w 0x36c3d3844b160a 0x127421b801108ca 0x120c2368135092e 0x276a008c00d0972)) (q (w 0x17e401986670a16 0x4421e8289051a 0x125c18483cf099a 0x45c086800b08da) (w 0x3ca008c2e1001e 0x1f8c05b80c10052 0x662014c80108de 0x216c34f8af506a2))) (q (q (w 0x3ca060c635100e 0x201423288c70a02 0xf4c21e80a90182 0x4401484cd1aca) (w 0x120c25c800d05c2 0x43400584e108da 0x4342708981001e 0xa600684e28023)) (q (w 0x14bc06983b70fed 0x2f9c1fa83fb0896 0xa459a82d10262 0x126452882630bf6) (w 0x3c236800b0022 0x4608684e1022e 0x21e423684cd00c5 0x285a014c4970546)))) (q (q (q (w 0xa46dd40638a06 0x4408684e1001e 0x80c2fe4029822e 0x3f435687690dfa) (w 0xf4c21e80b3015a 0xac42258345067e 0x133406e893d1aca 0x11b40068029049a)) (q (w 0x11c08684e1001e 0x44151887904ca 0x14140b44029822e 0x1aa43b486ef0bfa) (w 0x44418781450d72 0xa2421e803305fe 0xa4058849b1306 0xa8c023826510f2))) (q (q (w 0x11b400681170022 0x5d4507400f801e 0x43c4b740118c52 0x2cc386400f801e) (w 0x20bc060c1390053 0x36e22484470096 0x111c02580c10875 0x4cc21d410d8892)) (q (w 0x4462b683a8821f 0x10ec08bc0a91779 0x138431e8443086a 0x5163bf89f68267) (w 0x4ca0ccc59b0771 0x17f2099c44901a6 0x80e35c850505ba 0x1e92126c03307b6))))) (q (q (q (q (w 0x19dc2fa82dd846a 0x18942cc841f194e 0x11c42e285f085c3 0x19dc1ef83190f4a) (w 0x189432785990cea 0x10f4126898285ff 0x80a126c26514e2 0x10f4145828915ba)) (q (w 0x58c128820a8407 0x192c38583050b06 0x2eec27b80790bfa 0xeec13286c7082a) (w 0x1abc576874d1912 0x31ac1e683ef021a 0x4fc0a080930062 0x10ec2758439021e))) (q (q (w 0x1124223804b0016 0x30c1228d1480f3 0x223c3ed88750c6a 0x43e4be885b107e) (w 0x211c3e08cff1089 0x18f42218d2a82c7 0x1a740cc420b89c2 0x10d41058a5e8333)) (q (w 0x5bc507420b81a6 0x1efc4d28625063e 0x58c10587c50f86 0x43e069897d021e) (w 0x82e270863d1a55 0xea40a084250f41 0x110c10587e484a3 0x43c06e84350fc6)))) (q (q (q (w 0x34c03c8491091e 0x1eec006800f0892 0x1124006810f01ba 0x3c03c8491091e) (w 0xd6c0cb89e6821f 0x290a105c5dd0492 0xc3e0078079091e 0xc5219fc00d148d)) (q (w 0x12c06043158282 0xc5444540c1888e 0x5140cc8a4a862b 0x11ac1688077135e) (w 0x10d4060843d062a 0x34c270863d0886 0x79a0ccc4470712 0x1fdc18acdb71a76))) (q (q (w 0x11ac06e82a31562 0x93463589411252 0x110c21a819901b2 0x120c1c484e10c7a) (w 0x111c224804b091e 0x2c0078079021e 0x1b820ccc33f061e 0xfdc665874307c2)) (q (w 0x13a45e1835d0bba 0x1214025800b0272 0xd1621e848d091e 0x43c22384490182) (w 0xea6007819900f2 0x1bf449483f70415 0x31ac3568941081e 0xea406c824d0166)))))) (q (q (q (q (q (w 0x123c242800d0332 0x43c22384490096 0x666005800f00f2 0x166c0eb82130cf5) (w 0xea634e856d04be 0x5141d483450fad 0x3406087c5133a 0x1efc187848301a6)) (q (w 0x12440cc87c900ee 0x1e408784470892 0x1f5a19fc33f001e 0xfdc3e983150416) (w 0x250437e892907de 0x9340598c6b0d5a 0x6643e4833f01b2 0x123c248810f061e))) (q (q (w 0x111c1c4804b00f2 0x3c006800b0892 0x21a462788f0821f 0x5444d8880e8333) (w 0x4c4386420b82a6 0xc3e3218474849b 0x93621d80af0499 0xccc08982210559)) (q (w 0x2bb42c5870b049a 0x19b433483d50bf2 0x7fc057830d0d5e 0x10ec21c8b510126) (w 0x1124223804b0016 0x214469587ce8227 0x7fe31e8443086a 0x119443e82db0f91)))) (q (q (q (w 0x2694061818a849b 0x93410588470f82 0x9cc189424d801a 0x344be824c85b7) (w 0x93624d848301a6 0x934189c0dd1b75 0x1124069800d03fe 0x44e6df81130936)) (q (w 0x26940b5831f0531 0x1894169882504e6 0x5ac536888282d7 0x214447e844901a6) (w 0x1894463416b801a 0x21f413989a51436 0x25f423280d30416 0xc4c2248445001a))) (q (q (w 0x43c089816b0892 0x7fe0878dbf001e 0x34c55c89e90541 0x18d432786250d3e) (w 0x201c423885b0892 0x15b42f9424d801a 0x6843c543158846 0x1a7c138887c867f)) (q (w 0x120c1268465118e 0x5ac22480d30416 0x3c087811303fe 0x3702138c00d12fa) (w 0x111a19fc88f067e 0x8cc02f83458712 0x1e4c034819d039a 0x25dc3d982950f4a))))) (q (q (q (q (w 0x31c19f86250d3e 0x34c10582710172 0x344be824d0892 0x44c0ff816b0906) (w 0x5ac6de800f021e 0x36fc007810f0226 0xcc1ed405f821e 0x5ae17d8bbc8227)) (q (w 0x18f40ffc435022d 0x142c1ed423381a6 0x17e413480330cce 0x936144828d087a) (w 0x8ce44182d10465 0x8140fe80890285 0xfe465b80650113 0x2f0c6e8806307de))) (q (q (w 0x99406e83eb050e 0x1abc35f86e70466 0x93404980b30d5a 0x227c2218a750612) (w 0x816025800d10a2 0x34c31e844303fd 0x34428888305a2 0xa2c101811283ff)) (q (w 0x19f2119c43d0876 0x1884138c5a10646 0xf8424588f10f9e 0x14c42d5870b0db2) (w 0xb1447981830716 0x98c2fd8267076e 0x1dc1d488f90466 0x7ec31a864f113e)))) (q (q (q (w 0xb440698825028a 0x35c1e984831106 0x7fc21d843d0fe6 0x111c025820511fa) (w 0x43c224800d10a2 0x43c45c800f00be 0x8161828cb883ff 0x3c2248a6d03fd)) (q (w 0x32c41dc41ff821e 0x302217dc4ad0d3e 0x119443e87a705a2 0x34c3868135093a) (w 0x22465b433f8152 0x374403183ef07f2 0x3741f582871786 0x1b9c032833f04ca))) (q (q (w 0x2cc35686af0d7e 0x29d4184824d015a 0x18e025800b001a 0x1f22032c1350f6d) (w 0x3ec038806505f6 0x21f4168820b028a 0x34386849d08ca 0x2c4054806301a6)) (q (w 0x17b2032c04b0166 0x2262b085bd04be 0x7fc223831300c9 0x43c02f800f0892) (w 0x93600f826e80cb 0x622137c10f0a69 0x2dc58f4189803e 0xbec191821b09aa))))))) (q (q (q (q (q (q (w 0xb0c1a783b901e6 0x36ec06b823304c6 0x51431a869f0016 0x119443e82d10416) (w 0x34c21d8483024a 0x2de02584650f92 0xe2c16883b71179 0x1abc232874310fa)) (q (w 0x98c134828d0066 0x2dc52883070916 0x12c069800b04de 0x3c224844700c6) (w 0x10ec1e9810f03fe 0x2de02f8065087a 0x80c01983051941 0x99406c89830512))) (q (q (w 0x19421d843d016e 0x1124223804b00c6 0x43c02f81ff0016 0x4ca02fc00f001a) (w 0x9cc1db4063891e 0x3c031896e80cb 0x3402f885d05a6 0x3c52a8448816f)) (q (w 0x1e44b740f380be 0x1442087c05f001e 0x244c27b810f086e 0x242c4cf815700ca) (w 0x9cc6278adf053a 0x249c31280f31122 0x217416980a9016e 0x2de21d800d00be)))) (q (q (q (w 0x249a087c0d30891 0xb4c03184910682 0x3cc4b7800d10ba 0x2de05b805f001e) (w 0x112407980c112dd 0x3c02f80b710ee 0x1d0c1f0871c81e7 0xf4c02588b10716)) (q (w 0x49621d8485087a 0x7fe1db86191165 0x36c09242038ac6 0xb44101891301e6) (w 0x111c1c488c91122 0x2dc43b844901a6 0x17c006885d001e 0x8ca06dc05f12de))) (q (q (w 0x99406c82890612 0x111c02588b101b6 0x17c05b88770892 0x65a007c0f3001e) (w 0x158c459405f844e 0xbd40fc40b78f2a 0x251c2b385ec81b7 0x65a079c87110d6)) (q (w 0x18e465a41258452 0x86e39d838e8417 0x1f8a113c1970e06 0x8ce006800f099e) (w 0x14b41148705032d 0xcdc3468a231b92 0x1234247885b02c6 0x34424813f00f2))))) (q (q (q (q (w 0x3c22484470096 0x14b4114822680f3 0xcdc3468a2307ee 0x1124223804b001a) (w 0x1e42954163801e 0x1e0a03cc00d0466 0x1f4a05bc36d016e 0xa7a075c91101d6)) (q (w 0x12fc4b842278eae 0x2ef2119c00f099e 0x664441426f89c2 0x6646278b348333) (w 0xc468341999b9a 0x6645b283bb0d72 0x17dc323868d07ee 0x1e44b88a53067a))) (q (q (w 0x24c223804b06c6 0x9bc00782330892 0x34c31e8443086a 0x1e416982330892) (w 0x35c35c8dc885f7 0x6641b98971067a 0xf4c223804b06c6 0xbec21d843d04de)) (q (w 0x34c31e8443086a 0xb4c00782330892 0x4c46c340d780f2 0xd8c4b88acb067a) (w 0x6661e9800f088e 0x1f5c33e85e70221 0x8f45e987a513d2 0x264c3e98abd0656)))) (q (q (q (w 0x80c139862503c6 0x1efc3ed802500ee 0x4fc03187c90f8a 0x10f4241836f0332) (w 0x30c05c80c70876 0x1e416980d70152 0x111c1c4844901a6 0x309a031c00f0466)) (q (w 0x58c031407982ea 0x16d400740638466 0x251464d40d780c6 0x218a088c63918ce) (w 0x34422897d163a 0x112421e80a901a6 0x21a20ccc06301ae 0x211421b84650266))) (q (q (w 0x15b41284133801a 0x21a403b8a1110e2 0x80c436836f08ca 0x25f422480d30712) (w 0x211442f844710c6 0x18c06b8199001a 0x1194434871d001e 0x21b41c581330876)) (q (w 0xe24069897d0406 0x111c43184490096 0x18c006884510be 0x1f9206bc0d70332) (w 0x18c06b81339286 0x2cac1af4063801e 0x81c019834c81af 0x6661848667051a)))))) (q (q (q (q (q (w 0x2b405986af1ba1 0x662128c43d0872 0x190421b8dd10de6 0x12c2bd83f704a2) (w 0x32520ccc00b088e 0x2ec40c080ad0166 0x8ac0cc893f0876 0x1124223857b0096)) (q (w 0x34320892d0016 0x6661198063001e 0x94609a83ab01f5 0x2cc025870d08ca) (w 0x34c21e84470152 0xb4411980630892 0x54c1db882c84df 0x7fe2b081fe85f7))) (q (q (w 0x112406981170879 0x8cc31e8443086a 0x2cd4137c26f05a2 0x1124060843c8627) (w 0x18c13783131106 0x1ae416c40c18466 0x2b4059804b12f6 0x2c224843d088e)) (q (w 0x9be1198063001e 0xd8409883071785 0x38413482a685b3 0xe2c35b873b0e7e) (w 0x119418288bd1a4a 0xcf415f8bc30346 0xd8416c8d870656 0x34c16884e107a6)))) (q (q (q (w 0x3c22484470096 0x3040cc823300c6 0x164c31089f281c3 0x80a134cbcb0ace) (w 0x16c4346420387fe 0x4e45e142a79a4a 0x359439f82a7060a 0x5aa153c3d306c2)) (q (w 0x1f3c6c3832b03c6 0x18f42218435090a 0xe2c153416b85a2 0xd6414441e38096) (w 0x1a1c34682a78bf2 0x5ac0f18ccb07ee 0x10dc1b08b6305b2 0x111c02580d307a6))) (q (q (w 0x8cc031800f0892 0x38607080c10332 0x4e434683591785 0x5ae0f18ccb07ee) (w 0x5aa0f1c0e11669 0x12141e9836116c6 0x111c0b5c04b0922 0x3c0f188830892)) (q (w 0x3040cc823300c6 0x94401440c181c2 0x34c23284470096 0x2a416882330892) (w 0x38603180c10876 0x112421d80d3022d 0x38431e8443086a 0x386060823305a2))))) (q (q (q (q (w 0x21f4232810d1105 0x18c06080e10466 0x9ba070c1db0183 0x111c007848f02d6) (w 0x38442882330892 0x43600680c100c6 0x13ac63585af0051 0x214408684390876)) (q (w 0x2124031800f01c2 0x30422484470096 0x1a32007c233001a 0x58a031c9e7024a) (w 0x36ba007c00f0466 0x240c048850d06e6 0xbdc16380110ec6 0x15bc24d86670faa))) (q (q (w 0x229c2b981e90aea 0x2432048c88910de 0xe241c6890318ce 0x1a1a060c44b1682) (w 0x3c2b8857505be 0x68c298890c81c3 0x4362b985710306 0x1ce40ca8531071d)) (q (w 0x24448c41178e02 0x10ec24181d901d2 0x23d408b8d73012a 0x34c3fc844b0982) (w 0x15d42fe810d058a 0x15cc2b881e5076a 0x246c31a800d10ae 0x2224166827301c2)))) (q (q (q (w 0x24625c800f10de 0xb140b380d30181 0x46b9810d0dea 0x215c0ef8091000e) (w 0x38448d8635001a 0x21bc44482cd04e6 0x4341624091801e 0x3c42b844901a6)) (q (w 0xb340488095801a 0x21bc444863504e6 0x24600780e11236 0x10f448180a91839) (w 0x130404c40c19702 0x38600788bf0ff2 0x2e0406086291205 0x199424780988183))) (q (q (w 0x1e204cc5750ade 0xdcc48c89030c4a 0x22fc64485630132 0x304298836f121a) (w 0x17f413182a9088e 0x15d422480d901be 0x229c2b98571076a 0x21bc04880e105a6)) (q (w 0x1e6006800f10ae 0x1a1c04a86351235 0x2224131857101c2 0x15cc2ba85fd04ca) (w 0x9944d0800f00f2 0x3c2b985750bfa 0x14ea006c079001a 0x83c3bf400f928a)))))))) (q (q (q (q (q (q (q (w 0x1e631a82c1039a 0x119c048c00d12a5 0x26652f8868812b 0x119c060c13910d1) (w 0x14c0ea40e18fca 0x45e0b889b2821b 0x14ea03ac075037d 0x4e43ff41258b82)) (q (w 0x340b3c8fb02c7 0x171c2f840918122 0x5ae3d2867304b6 0x2f2a0cac3211521) (w 0x159c28c41998d46 0x16840fc41bf8b26 0x76e4d981f883b3 0x76a0efc3e30705))) (q (q (w 0x8bc3d2875d153e 0x15ac0edc1d303ae 0x22e20f1c17500ee 0x25604a81e59492) (w 0x23c40f4c1390fe9 0x30c3ab82968467 0x244234809484a3 0x23cc09f87d28123)) (q (w 0x9be2d48c16812b 0x76e0ba89ab03b5 0x14ca154c04d1911 0xb1e28e8519007e) (w 0x7e216cc33b1259 0xa6c14b827502de 0x1fca189c75705bf 0x1614669433f9286)))) (q (q (q (w 0x128425580228683 0x177c1f985da869b 0xe3656587fe8717 0xdb20b5c41b02d5) (w 0x76c0df806f00d2 0xea60ba85410ace 0xeae2ca83770a35 0x17140ea82370d2d)) (q (w 0xaac18c87a508e2 0x171407942ab85a6 0x202c18d872f08e2 0x4f2079c5d30cba) (w 0x249209ec49f0952 0x11c408643b5871a 0x7fc13c8521080e 0x35a086c1a3076e))) (q (q (w 0x13844ab40d78676 0xcee2d3853c83ff 0x10f21dcc5c90739 0x182c28e40338066) (w 0xfd415443cf8bfe 0xaa622584490562 0x22e21f0cacb0fe5 0x123c64643eb88d2)) (q (w 0xfe6540836887df 0x1fca1ffca4311f9 0x8bc0d9440f95b6 0x107e67e858c882b) (w 0x13aa197cc07065d 0x106c02944459ad6 0x23cc09c87f688df 0x11d6526895688e7))))) (q (q (q (q (w 0xf6a19dc3890675 0x14821edc28b0066 0x122e62d82790af2 0x276a24cc56b1831) (w 0x10ec001849d891a 0x1bba266c3db087a 0x5a424280ff0dba 0x36404d830505f2)) (q (w 0xa24145843b0006 0x26e500826507b6 0x18a07fc0010939 0x27ec4ef868d0a5a) (w 0x5b6196816c80c7 0x18840cc8611037d 0xf6c0b887fa87b7 0x127631085931792))) (q (q (w 0x134e33a80b11631 0x194420d84211439 0x6641ed899504d2 0x10f4089828c8333) (w 0x1ef439789d48227 0x13a645587ec89c7 0x1f7227cc4c10fed 0x6fc41b45038162)) (q (w 0xcdc6674505829e 0xa344d688148a1b 0x79c2cd877e8a23 0x147e2df85ea8a2b) (w 0x14a61bd817d0a39 0x10ec2228c6b0e79 0x21442aa88f0888b 0x14ce3108c108a5f)))) (q (q (q (w 0x55440385551052 0x2f4229ac545029e 0x2b4c42645759556 0x1f042ab87d68af3) (w 0x163e5ec890a8b17 0x164642e85571241 0x168e40385571335 0x16a647c855111e1)) (q (w 0x16be40c80771355 0x21122d8c5cb0a75 0x2d3a2dac86b0aaa 0x155c42245b787ee) (w 0x12c67445c790e2 0x11242758093015e 0x124425f843b13be 0x21542ab890e815f))) (q (q (w 0xdec0bb83568b9f 0x200c62b8bd48bb3 0x18444f845dd8886 0x164c4c28a990906) (w 0x8d400445e38c42 0x3e007853e8bcf 0x1c8a2f8c09d0c91 0x14d441b45fd8846)) (q (w 0x1e0a29ac557036a 0x181e0118019003e 0x344c185090879 0x241c2a589008a13) (w 0x191e24187668c87 0x16c2044c59b0111 0x16c631881f91426 0x23ea325c37713c1)))))) (q (q (q (q (q (w 0x16fc48e464d88ca 0x83c2f646618b7a 0x18e464b46638b36 0x180408284808cd7) (w 0x16fc1c844818c0a 0x19c611785ec8723 0x1cbc19185c51431 0x1a0e2a48b568ce7)) (q (w 0x1462338c23b0ce1 0x19f234dcc65041a 0xcea352c651094a 0x2b6c3fa433b8306) (w 0x2e440fc46a9910a 0x220a355c6110ca6 0x250c3fa433f867e 0x62420085ea8d6f))) (q (q (w 0x12c425283530b8a 0x22443e2872f0636 0x2f8218dc593101e 0x11a43c144018ab2) (w 0x28642e5872e8d73 0x28c447f46bf8646 0x1b0e35a84028d83 0x10f20ecc65303b1)) (q (w 0x3fe266843b01fe 0x12c62cf84b10ce9 0x1cbc33c81d90cf5 0x28b4173832483b3) (w 0x1f92192c64f12ee 0x12b40ec44cd9a66 0x1b162e5800883b3 0x11d64ab847502c5)))) (q (q (q (w 0x10ca363c159050d 0xbd4052c0a508fe 0x34217ac27913de 0x9cc66040d184e6) (w 0x196165806488ff 0x2e7a1d5c5650755 0x1a7c5c246cd85a2 0x1b4e2a489ea8d9f)) (q (w 0x14120dfc621037d 0x18a4294450582aa 0x17f635185fc8a53 0xe4236bc6391721) (w 0x188425843918abe 0x1b761008b5e8963 0x33521b0c36115d9 0x18d451a46df8a9e))) (q (q (w 0x1b9631b8baa8dc7 0x3222373c00b12f5 0x1a0438d46e986c6 0xbfe34e82fe8dd7) (w 0xc4a0f1c2d303c5 0xb4c1d44313868e 0xb7e5d382de8753 0x762339c69d0ce5)) (q (w 0x15540de41d98c42 0x1bce1b18cca8de3 0x912152c2730549 0x15bc1a042458596) (w 0x1bd630a8abc8683 0x432079c69d01e5 0x1a8c0b5410d8ac2 0x1bde5b08a0882d7))))) (q (q (q (q (w 0xaa2271c56109c5 0xc844c442a997e6 0x188428246f98c4a 0xea631083a88a0b) (w 0xf2079c32101e5 0x250c3f6403d8aa2 0x1bfe09c87ba8df7 0x293c4414701827e)) (q (w 0x4342038d168e0b 0x19f2086ccc518ce 0x1c26241836f13e6 0x1e92386c56512d9) (w 0x10845b385eb0b82 0x100428b817d0706 0x1a8c312855909f6 0x2c444b947158b26))) (q (q (w 0x15362a681bc8e2f 0x16c22ddcce30b75 0x2e740b7861904ea 0x1c663128321032a) (w 0x1a3216ec2dd0bd5 0x3743f6471b952a 0x150c22686e28e3b 0x6a42e5855b0592)) (q (w 0x13ec17a81f90d8a 0x1de238fc77f0c6a 0x11dc34b4723846e 0xb842f684b50462) (w 0x1d145e585930aca 0x193c54c87a50b8a 0x140c43b42e18d3a 0x21b405887d2896b)))) (q (q (q (w 0xb7e3d282de8a07 0x2132393c2790e3d 0x15543fa4729912a 0x2152396c7e30e57) (w 0x1cce41c88530a8e 0x151421e87090875 0x23ca384c475001a 0x1f4239ac8510a9e)) (q (w 0x14bc09f87c10aaa 0x153c42c4737801a 0x1e9438f47398a96 0x164432785a30d8a) (w 0xaf427f82730c4a 0x15d439c85cf09f6 0x155c47c471f8a8a 0x153c489473d90a2))) (q (q (w 0x155c3f1473f90ba 0x14d440347438ffa 0x14ec30186768a6b 0x1dfc15a859b0cc6) (w 0x193c34e81e70b7a 0xa4153459b8c72 0xfdc09c86870d1a 0x12fc22489df0096)) (q (w 0x123424286f2854f 0x198e224804b088a 0x19de25f89df054e 0x240c33b84650a5d) (w 0x1ca439985230016 0x1d3623a800d0b6a 0x19dc3a7c46510a1 0x163c3a6855510ae))))))) (q (q (q (q (q (q (w 0xa8c16685b50b36 0x148c00585350a8a 0x11d400687290e66 0x12e45ea88848e9b) (w 0x1ccc327869d17fe 0x25f23a8c475001a 0x12e43a8855517aa 0x193c34e8bff0e5a)) (q (w 0xb5c13f800d0e66 0x1d4623a863d0e9a 0x277c511833b0d19 0x1adc442433b897e) (w 0x25f44a1872c8d6f 0x1d442c786b70aaa 0x18f43a682d704fe 0x10f235bc475001a))) (q (q (w 0x192c48e86a5096a 0x145c1b788c90722 0x342a28c650426 0x164c20084fb08ea) (w 0xfdc37b44b58c42 0x18fc25f89df1afe 0x192c65246f78cfa 0x1cb627d86210722)) (q (w 0x21a405881230f9d 0x178c24186a30dee 0x12d421e80a90872 0x31940fd8213042a) (w 0x14d416686390b36 0xdbc20085230ba6 0x164c31084fb0a2e 0x11d400685450d6e)))) (q (q (q (w 0x19441c8891c842b 0x1884392459b8c12 0xf741c147258b26 0x6ac0e585ef0742) (w 0x7e42e081250a72 0xa4439286090ca6 0x10410a82d7057a 0x13ec200851706de)) (q (w 0x14d42a2863d086a 0x164c3108475001a 0x140c21d40418d6e 0x26720d5c3b10906) (w 0x6ac2a7897d13fe 0xec454c84830ce6 0x1adc29a864f0d3a 0xa8c23a800d0082))) (q (q (w 0x119439a41ab859a 0x2c436890d0cee 0x72e23a800d14fa 0xcf42fc802901fd) (w 0x1494641868d0d0e 0x277c15384490096 0x1d3c07fc00d097e 0x72c2a7885712fa)) (q (w 0xa8c16681ab0e7e 0x29f435b84ff0016 0x6ae23a800d0082 0x108c3d285c50bd5) (w 0x193c34e82e11532 0x16dc38441cb8b26 0xc84346863f0e4a 0x1f4c19b897501b2))))) (q (q (q (q (w 0x4fc2c98621110e 0x12fc22489df0096 0x149460b897c842b 0x12fc4ef82150a9e) (w 0x11d413f800b001a 0x17f416e85e28743 0xe8439a86a30846 0x6ac16b81cb0e7e)) (q (w 0x1adc2c9804114fa 0x14d42a2863d086a 0x7e2020c475001a 0x1a9450e41ab8e4e) (w 0x6ac2d089b30a2e 0x193c27d86210e5e 0x127c04b41ab8d8a 0x25e34f891709aa))) (q (q (w 0x135424f832515e9 0x1a7c04b8557049a 0x6ac2c58a010e7a 0x14d421a844317e2) (w 0x15142bc84fb0c96 0x18e415185750c42 0x342e387390b9e 0x2d8433b409788ea)) (q (w 0x119439e42d7897e 0x171c04b859105ae 0x15e400582a3059a 0x11d400680410e72) (w 0x12e41a28c5c85bb 0x211c2ab888a864b 0x14fc0c189c8868b 0x342a2844b0712)))) (q (q (q (w 0x140e3a183a181ba 0x173c27d85910c62 0x162e1a285750e72 0x11d4006804105ba) (w 0x171e4a187428b6f 0x10416e83450b6e 0x2e22020c475001a 0x10ec22280310126)) (q (w 0x180c4f484830872 0x12c6db8c5d046e 0x112422383630712 0x1ca429185350a8a) (w 0x2ffc25c85bd03ce 0x34399864f0d3a 0x155412642dd88ea 0x14bc36784d516ea))) (q (q (w 0x2ffc3188ca705ba 0x1514327869d0b7a 0x11d400687290e66 0x211c2aa888485bb) (w 0x16de19b833a888b 0x19dc2228cff0b69 0x277c5b083630b6e 0x15142978737097e)) (q (w 0x11d400687330a46 0x11142328728888b 0x11d400682dd0b1e 0x1a6c56184b485bb) (w 0x188423a800d0a8a 0x111616e84fb0b26 0xaf43d286ab0e49 0x164c310851706de)))))) (q (q (q (q (q (w 0x14be27d86d70c72 0x111625a869d0889 0x111410986090e49 0x145c1b7840118ca) (w 0xb742c9862109f6 0x111623a800d0a8a 0x19c45e586090249 0x178c21c87a50906)) (q (w 0x188427d851706de 0xb8445c44b58b26 0x166a170c53511fe 0xc8446487250c96) (w 0x12d4248869d0fba 0xdbc22282e10872 0x151421a84fb0a2e 0x188423a800d0a6a))) (q (q (w 0xd82170c2dd0b26 0x13ac049804b079a 0x6dc25c8449088e 0x10ec21c803106de) (w 0x1cd439f83b10906 0x11d400682e114fa 0x22e20dbc2dd09fe 0x1bdc30486510e5a)) (q (w 0x174c0fd82130e4a 0x10e424184010a46 0x188427d851706de 0x342a282dd0b26) (w 0x212170c475036e 0x12c3e286f30642 0x2bfc2468b610892 0x12fc4ef85b7015e)))) (q (q (q (w 0x120c291800d0a8a 0x21643c84750872 0xc8435283030e59 0x10404281150f9e) (w 0xdbc21e80a90872 0x319429781b70a2e 0x164c31084fb05c2 0x342a2853505ba)) (q (w 0xdbc04240af88ea 0x164c31084fb0a2e 0x151429a82dd0a5e 0x2bc45c8475001a) (w 0x151427d82e118ca 0x164c3108475001a 0x21b2042c1b705ba 0x341fb85250cc6))) (q (q (w 0x186416140af86c6 0x84c39241158c16 0x145c28c8c6506de 0x164c31086f5022a) (w 0x221c2a78846822b 0x1a341958115066e 0xb740208545015e 0x11240698b6113be)) (q (w 0x340428735097e 0x1c22057c475036e 0x182c1aa80a9052a 0x1042a28dd70a2e) (w 0x1a0416e85930c42 0x12fc22480d314fa 0x6dc00680850e6a 0x1f0208ac0af08ea))))) (q (q (q (q (w 0x2a419080eb0a9e 0x4541b7843d0e4a 0xb74020865d0dea 0x12fc22480d3027e) (w 0x6dc00680850e6a 0x211a075c0af08ea 0x8542a78525182e 0x277c1b180af01d6)) (q (w 0x6dc0428735097e 0x21616e8475001a 0x170c116854f0499 0xec42f5849f0952) (w 0x151453e873f0846 0x1982057c6a30b26 0x166c2f58bc9093e 0x1c541bb84230396))) (q (q (w 0x2bc27d84450a2e 0x3429a8545086a 0xb742c9862108ea 0x3192057c0850d46) (w 0x3ae27d84010426 0xcac19e8be50fcd 0xd7c614860b0c32 0x17ac120869b046a)) (q (w 0x3ac53e84230bfa 0x1a8c2c986210a8a 0x30842fe40eb85ee 0x12d43d28a7d0846) (w 0x1a8c05785e301d6 0x151416e8593010a 0x10423a800d0a6a 0x15d427d85028083)))) (q (q (q (w 0x3439c85cf0c62 0x25c1a284750082 0x21623a8041001a 0x342a285b705ad) (w 0x296c32440978016 0x2429f823f0712 0x342a286390352 0x1c6c22340af89f6)) (q (w 0x1d0c075c33d099e 0x16442a281158c72 0x1ce42e784fb010a 0x11d4020800d0aea) (w 0x8562e38344836f 0x1040428591036e 0x162a042c475001a 0x110c21a80850e3e))) (q (q (w 0x21623a800d0082 0x1ce42e784fb0229 0x342a280410aea 0x21410a8475010a) (w 0x10623a800d0082 0x1a740f380890efd 0x11c40f985b0810b 0x16f41928bfe8113)) (q (w 0x1514360864f0d3a 0x1ba208ac475001a 0x137c049803107da 0x120c23b843b0872) (w 0xe2402587bd13d2 0x2ffc25c8449088e 0x554360869d03ce 0x45430586110c06))))))))) (q (q (q (q (q (q (q (q (w 0x45629180410886 0x12a409e89e70311 0x5440d1860313d2 0x318462e87bd0306) (w 0x12e426a84470712 0x2ffc31886cf0656 0x23dc32781e70b7a 0x342a281150d46)) (q (w 0x16ca09ec04108ea 0x244a042c08502aa 0x21b20dbc90b0a8e 0x11ca0f9c86b0a8e) (w 0x51210ac00d0a8e 0x854119424d85a2 0x23ca119c475027a 0x151c20c429592f2))) (q (q (w 0x932161c475001a 0x2b4425c844901a6 0xb7621189b90efe 0x15142a3882d117a) (w 0x1a740208475001a 0xb7445d42e18c6a 0x151431a82e11052 0x340db869d0082)) (q (w 0xb0c35442dd88ea 0x3409e81f305ba 0x1a3209ec23308ea 0x18642d382c90656) (w 0xe24069853f0a7a 0x12fc31c89df0892 0x10e43a485128467 0xa141dd85f706e2)))) (q (q (q (w 0x320c3468ca30d12 0x323c58982291852 0x11c57e80b318d6 0x220c19b89fb0a12) (w 0x21e4291809711ea 0x217c2db8868850b 0x23c42db888485bb 0x342a282dd050a)) (q (w 0xb4406983b6850b 0x133c07584490c32 0x148c2a280970fe6 0xa1404c800d0c72) (w 0x11d409e8041036a 0x180c1c484e28133 0x3ac6e987c9088e 0x20643f68131099e))) (q (q (w 0x1384020854508ca 0x18e423a800d0d46 0x21f2142c099027a 0x4f414284650df6) (w 0x149c4fd40998132 0x240c47880ff13be 0x854005800d1202 0x4f4006809903e6)) (q (w 0xb0c6e3413d88ea 0x1b9a04cc099027a 0x16dc4ef84490096 0x1cbc3ee413d897e) (w 0x1aac47f87251402 0x141431c8aef0dae 0xdbc02081170ba6 0x18842c984fb0a2e))))) (q (q (q (q (w 0x7ce23a800d0a8a 0x120c1d885dd1121 0x71456b42158872 0x1884200869d0ef2) (w 0x85447f42858b26 0x145c1b7887703e6 0x1514310859309f6 0x2641428475001a)) (q (w 0x3ac3f941f38082 0x3ae31c81a30466 0xcfc2a281390279 0x10f405680b301d6) (w 0x432075c00d0a8a 0xb7416888a50406 0x141422181f301d6 0x10420081770ba6))) (q (q (w 0x164c27d851706de 0x342a280990c42 0x12b441540eb88ea 0x1a8c2e985050b26) (w 0x2874211851e821b 0x66424f84a90706 0x5dc07586a3021a 0x10d427d84010a2e)) (q (w 0x10423a800d0a8a 0x3ae04c85930c42 0x224449480fd1281 0x120c1d8891b1226) (w 0x3ac04c843d0872 0x2cc361410d90f2 0x11c5dd8287015a 0x244c44882651306)))) (q (q (q (w 0xc6a09ec8791236 0xec44b982f713b2 0x55c305813d0d3a 0x4341b780430a2e) (w 0x10400685451402 0x3ac04c85930c42 0x19cc37f410d88ea 0x2804518869d12e6)) (q (w 0x26428285930c42 0x1f3a09ec0410ba6 0x1a744b9867309a6 0x188409e88ff0c9e) (w 0x174c04c85050b26 0x103c441413d8082 0x43609e810d0333 0x1a744b980f31481))) (q (q (w 0x13fc086887710d2 0x10404c85930c42 0x10ec370843c81e7 0x112409c804b0052) (w 0x12fc4ef82a716c2 0x55c021410d89fe 0x10f417b836f051a 0x164c31080410e12)) (q (w 0x1a3429284468087 0x23cc3f9833d099e 0x11d400682a3021a 0x149c1148c8e827b) (w 0x12c19b89fb0d1a 0x12fc4ef810d1272 0x2c02081b5001a 0x1b0c0c7410d88ea)))))) (q (q (q (q (q (w 0x27ec13280470322 0x23cc47a8883066e 0x2b4059813d021a 0x1040da800b0086) (w 0x3cc075809909fe 0x1494515868c821b 0x21a425f800d13be 0x11d4075886d01e6)) (q (w 0x4d43dc40eb821a 0x200c46485fd04c2 0x3ce020809901d6 0x1884079864f1695) (w 0x3ac35180990b26 0xec42328dd281e7 0x26407980b111ee 0x2dc2079c0eb09c2))) (q (q (w 0x1274134880501ca 0x174c28284ad07b6 0x13844c082d10d46 0x11c0c7410d8152) (w 0x2cd409ec33704ca 0x2b42f182f7021a 0x3cc00580430162 0x6d423a800d0a8a)) (q (w 0x1a8c04c84ff0082 0x4ec3e1404381d6 0x98412d87a103b2 0x1a8c02188630bfa) (w 0x10404c850501d6 0x1d41fe40438ba6 0x68c04288ff1192 0x11f411640758596)))) (q (q (q (w 0x206c17f8a190812 0x2165c9869d105a 0x2864204847d16e9 0x151c414881b05fe) (w 0x2df434e8b93010a 0x9cc03a84fd036e 0x30c18940758c4a 0x189416f40858e8e)) (q (w 0x12444cb87ba8133 0x3ae34e864f0906 0x12e43d880710555 0x17cc20684eb0282) (w 0xd1c04c825b0b8a 0x3ac21d80a905a6 0x1a7414a8c911a66 0x151403a8115036e))) (q (q (w 0x18940208475001a 0x151411940758086 0x1040d18475001a 0x3ac56f828081d7) (w 0x10c020806500ea 0x1f1403b808481d7 0x342a285b710fa 0x24ca042c2d3027e)) (q (w 0x1ac1ca82110bd2 0x26406380b90f8e 0xb4c03b87470f4a 0x10f41b7843b0906) (w 0x10404288251172 0x11d403a80430c4a 0x16dc43e406b81d6 0xd1c04c874700ee))))) (q (q (q (q (w 0x104006854505a6 0x2a423a80430c4a 0x1dc3a38098810b 0x21441288b905a6) (w 0x104075806b0152 0x1f42035c0750086 0x4fc67f80950a8e 0x10c23a800d052a)) (q (w 0x149c3fb408580d6 0xcdc4a18a2313be 0xa5425f80851922 0x11d4006807500d6) (w 0x1ae02180410752 0x18943d28b0b03f1 0x20a42a3882c80eb 0x22ec2a388bc810b))) (q (q (w 0x210c2de8aa6812b 0x2a12075c15102aa 0x7d42e0874700a6 0x4362a285ae81e7) (w 0x2a142f9831508dd 0x7d412d85c10e8e 0x110c58c8b8700ea 0x43403586a30a8a)) (q (w 0x34020804305a6 0x2aec079407588ea 0x2640f6825b0b82 0x119404a80750152) (w 0x151422182d3021a 0x10c0208475001a 0xdb203ac06b0d46 0x5ac00f80230032)))) (q (q (q (w 0x127c25486111532 0x5d428283db037e 0x10c03586a300ea 0x1ff2021c0410ba6) (w 0x2ba4321406b8aa2 0xa2c1318c5a80eb 0x148c16b8a310efe 0x11942d440f38546)) (q (w 0x2c57080f3022b 0x31040ea820d02ae 0x68c57380770a8a 0xb44086804300ea) (w 0x3ce0208475001a 0x3940748369016d 0x434079806515be 0x1d4291804105a2))) (q (q (w 0x3ce23a800d0086 0x22ac28480470135 0x2b8408a809b84ca 0x2c0208ae7036a) (w 0x3402180f315ca 0x15443eb416b88ea 0x1c6421d84910fa2 0x1d42a285b715c6)) (q (w 0x43402180f315ca 0x34020816b05a6 0x1ac3fa40f388ea 0x3cc08a406b81ba) (w 0x11d4021800d15ce 0x186413c85b081e7 0x5ae0d1877f18b6 0x5ac57180970229))))))) (q (q (q (q (q (q (w 0x74c0ea810d041a 0x148c2a281a305a2 0x2b84573807700ea 0x1544414410d801a) (w 0x15445584115906e 0x2b403a85230552 0x2b9413280f30166 0x345708041021a)) (q (w 0x22ac3fa84750086 0x1040868ae504ca 0x11d4021800d15c2 0x2b94035844a821b) (w 0x2a14657838918b6 0x74c0ea865b046a 0x2640f681f5033e 0x2a408a810d05a6))) (q (q (w 0x2b9c03a807701e6 0x10423a800d0a8a 0x8fc088406b8086 0x18e43dd82c90356) (w 0x319c66284070346 0xa2c2d888768133 0x130404c826304f2 0x53c0ab859f0922)) (q (w 0xd5c28b843b088e 0x112c1b780d30466 0x10c21a8443087a 0x13ec08b81a30c42) (w 0xe2423a800d0a8a 0x266035804118ce 0x2482079c2d71225 0x3cc2a5891501fe)))) (q (q (q (w 0x130422440f3801a 0x93407fc7fd01a6 0x44c17b87090b42 0x24a43aa80030002) (w 0x16bc3108915121e 0x104168800d0a8a 0x10ec242843d07a6 0x13fc151800b01e6)) (q (w 0x623a804300d6 0x112406982710289 0x42a587d309f2 0x188427f80f30c9e) (w 0x16bc00582a300d6 0x104168800d0a8a 0x10c21d84910906 0x152c436400188ea))) (q (q (w 0x264000800390e2 0x623a8043001a 0x44406982fb02d5 0x342a280af0896) (w 0x45c63383890a46 0x11d4006854509f6 0x104168806b0086 0xb4431e8bbc8133)) (q (w 0x10d422180ff015f 0x3ce02084750086 0x152c27c810f015d 0x110c00080a901e6) (w 0x3404c8041086a 0x152c47c400188ea 0x26400080af91e6 0x623a8043001a))))) (q (q (q (q (w 0x186c0c484310f25 0x193c3188bf10932 0x98c43e80971122 0x55c29189830516) (w 0x167c020835702ee 0x13ec21e836f0a2e 0x11d400685450c42 0x133442f40f380d6)) (q (w 0x2772079c00101e6 0x12640c487930862 0x193c3188bf10b62 0x25c2ec864b1122) (w 0x148c310880f10fa 0x1ac02084fb022e 0x25e23a800d0a8a 0x3fe0ee82f9196d))) (q (q (w 0xeb424283750871 0x306c07f810d8ed2 0x11c07e87310376 0x2cc04b85b704ca) (w 0x342a2865d015a 0x1ac27f8041036a 0x148c23a800110f2 0x2894011409781e6)) (q (w 0x2fc424c881104fa 0x18c42d885d90c96 0xb7443b88630c9e 0x45c00086211016) (w 0x1514035804109f6 0x1fca079c475001a 0x25c0cc410f9156 0x306a04bc00101e6)))) (q (q (q (w 0xeb428e876909ea 0xa1c1b7836102ae 0x25042018439027a 0x342a289291776) (w 0x1ad427f826501fe 0x3ce04d80ad0166 0x43419b84bf00c5 0x1bf407981bb1836)) (q (w 0x3f407f86ad0e62 0x13fc04d80ad0166 0x2bc1328a15008e 0x21e404b80031256) (w 0x11d4006865d0002 0x18840218041036a 0x10c1eb800180d6 0x18c2a5841880c7))) (q (q (w 0x11d400680990002 0x99423284e880c7 0x25e0318001166a 0x21dc31883a10fc9) (w 0x13ec04b885f0266 0x25e23a806300d6 0x22ac20c854b0ff9 0x25c001892b04ca)) (q (w 0x18c0008043001a 0x287c0c3400188ea 0xe020806b0002 0x52c037806906cd) (w 0x2a42a082d303b6 0x342a281870006 0x1ac27f804108ea 0x152c45e40038002)))))) (q (q (q (q (q (w 0x16bc0f180639186 0x342a2800305a6 0x1ac021804108ea 0x57c28840018002) (w 0x13ec2ad89a68007 0x10e0f587208083 0x295a035c23103f1 0x143a04bc1a30c72)) (q (w 0x12b43e540998dba 0xf741c2409b894e 0x3ce1338288815f 0xf2400f802306cd) (w 0x1207ec38106fa 0x21e4132815f02b2 0x40c01140058546 0x40e33989a281ff))) (q (q (w 0x1faa086ca8b088d 0x44b141118262 0x436086868c8227 0x2ee05d80c90f8d) (w 0x50a064c4651169 0x250c3f741178dda 0x4f631084008267 0x271a0a1c265138d)) (q (w 0x10141ce414585ee 0x5ae26a8bfe8297 0x1dfa0c4c76d0d29 0x2e542dc41998b3a) (w 0x7920d5c77d0822 0x118443141bb88c2 0x7660658440837f 0x353a0edc06701f5)))) (q (q (q (w 0x1bca0eecc3519b2 0x78e22384490096 0x1fb20f5c4611191 0x36469a41f388c2) (w 0x84639d87028407 0x1f5a10ac5470fe9 0x6ea116c7d30a96 0x27243f941bb88be)) (q (w 0x1ad410181928463 0x64e196816d0e16 0x4ae095812f0891 0x68c165863919c1) (w 0x80e5868924825f 0x59438382f9050d 0x8140cb8c8f0dfa 0x279c57e82af01be))) (q (q (w 0x29640e640df84ca 0x1ec0b9825104b2 0x5961698071002e 0x65e47a81390ff1) (w 0x65a102c48f0cd1 0x14c20cbc8e508ae 0x8ce2b985710a9e 0x163211ac1851a19)) (q (w 0x154c2ed425987aa 0x182c3b942698b02 0x4c43e542718bfe 0x6ec000878884fb) (w 0x239c00088d48503 0x17241cb8c5c850b 0x1b6c0a58696854f 0xdc0e8414b8d42))))) (q (q (q (q (w 0x1de2155c1770a3a 0x1b1a161c6db00ba 0xba419442cb8622 0x4e43f541198232) (w 0x2204000887e85af 0xb7e52e88cc85bb 0x1fba170c30906bd 0x44af42fb9596)) (q (w 0x5440aa853e85ff 0x208431b83930607 0x1a0c10081bc8627 0x544552415b82b6) (w 0xcd43f0431582aa 0x5c00e86b88637 0x4f2192c83b0042 0x115c412413d8b26))) (q (q (w 0xc6e18d87928653 0x202c062862b053d 0x54c17b8309061a 0x8400b8789029e) (w 0x4e419440c5803a 0x7428041538fc2 0x1dec12a82688653 0x157c2b18781106e)) (q (w 0x7400b80210ab6 0xcfe230878884d3 0x9a41898345801a 0x9a600e80170042) (w 0xb4456783370f25 0x45440380eb0b5e 0x5c01084ff0aaa 0x1f82075c545003a)))) (q (q (q (w 0xb844084115867a 0x16bc0e882d30482 0x8456785a300ee 0x5440a7801d002e) (w 0x20b4134854501d6 0x16bc168831a8627 0x3ac18981150b46 0x5c01082690a8a)) (q (w 0x3ae194882d003a 0x20fc14084590f21 0x5c01085a701d6 0xc52075c329003a) (w 0x16244ac42698726 0xd7c3338a89197e 0x132c26280410f02 0x344968789018a))) (q (q (w 0xc4c4188813029e 0x20fc320882d022a 0x5c010801d0502 0x20fc49787e0822b) (w 0x7413488210502 0xc4e41680170042 0x1e4a08ac5450229 0x45429d86390626)) (q (w 0x54400e80170042 0x20b4134882102aa 0x14ec1d28542822b 0x3ac08a878d0c62) (w 0x5540a8882d0652 0x3ae00e80170042 0x5c01085450689 0xb442d74115803a)))))))) (q (q (q (q (q (q (w 0x57c13288070f26 0x9a600e80170042 0xbc0c98cf918e9 0x27641af87bf015a) (w 0x29d453882651776 0xc9c3c9807f0612 0xb4412082611022 0x1dc2d781d105a6)) (q (w 0x2143c788070756 0x2074006854b0a9e 0x5440a781ef08c2 0x148c418881303ee) (w 0x84140883f01d6 0x21608a801d002e 0x153c40380f70b5d 0x9a414640f7801a))) (q (q (w 0x269c40887810512 0x3dc3c480c506ca 0x53c08a80850152 0xa0441f80eb02aa) (w 0x1e0c00e80170042 0xc9400e80170042 0x3160188ce6810b 0x3ae3f581350f39)) (q (w 0x3de327869d1531 0x7400b81530f21 0x2cc071401d8042 0x72071c265015a) (w 0x2b469e401d810a 0x5540a78a66810b 0x54e2438bb2822b 0xf1c22b82d71949)))) (q (q (q (w 0x55600e83bf0786 0x15142a5853f0f29 0x64e00e836906da 0x39c22b84c31949) (w 0xf0c1b483c7089e 0x7be221836b077e 0x14fc29c823b0ba1 0x15443b98b7483ef)) (q (w 0x2dd211dc5d30a8a 0x9a62a8823b0c52 0xc4e2b4861d0ee5 0x11a445685570689) (w 0xefc1e1815511ce 0xf1c303801d078e 0xc5600e83bf0786 0xf0c1e384610c0d))) (q (q (w 0x1faa18dc01d077e 0x1e4c13282b101ba 0x152c0c980b70306 0xc4c13888ad0122) (w 0xd9c1b685d316ea 0xc543bd860706d2 0xc6c14288e70f12 0xf0c1df83c702aa)) (q (w 0x18b411d40b7803a 0xd9c1b688ad0122 0x554142878911ce 0x741e183bf078e) (w 0x181c05b84ff08d2 0xefc1e3831b04fe 0x24205bc01d0786 0x55447380b70a8a))))) (q (q (q (q (w 0x741df83c3078e 0xcfa05bc31b0f12 0x2dc40882690122 0x239c140836d06ce) (w 0x181c35c88ad02aa 0x741df83c3078e 0x960888024816f 0x3172088c62b03b1)) (q (w 0x184432a86570112 0x1a845ff85bd0ac2 0x2e406387908113 0x76607482da8327) (w 0x8ee07280e90f21 0x1e42134c0cb17b9 0x249a138c06900de 0x28ca140c001091e))) (q (q (w 0x165428b42db831a 0xc5612a854c8627 0x46a192c4fb115d 0x422050c09d0142) (w 0x99461b432988f6 0x7ae0f588dc867f 0x10f421d836f0c8d 0xd5e3508b58868b)) (q (w 0xd8e2ca85670be9 0x1a321b2c23f03f1 0x8641b2437d89ca 0xd9617385f50be6) (w 0x22a1c0c26b0469 0x178433c408b80da 0x18cc59d43858cfa 0x33aa1d0c5c309ba)))) (q (q (q (w 0x1a2c2bd822b0302 0x1a7425741818c82 0x27a411f89ce8457 0x1aa1d2c64f0d2a) (w 0x8fc2e843a985da 0x2e40bd8c0e8757 0xe0a1dbc2cd0dd6 0x11c201dc03b07ce)) (q (w 0xf262f986910cae 0xf3607480e50f11 0x1ae173820f00d5 0x83e30185ff1719) (w 0x954170812b0fdd 0x14f422682c88257 0x18e42b081a30a42 0xe742028ba487a7))) (q (q (w 0x18e41ca87e887af 0x11e41c8814c872b 0x5ec22083e90aee 0x10ac05f8a3f0a2e) (w 0x18a431c83790082 0x13ec1ca85290f16 0xf6e21889ba8083 0xdbc10c8c1f053d)) (q (w 0x13ec0bd851d0a32 0x10446d862904e6 0x10c44e543dd8ab6 0xe4436b814d03f2) (w 0x53631c883f0aee 0xad43bf83ab0a75 0x9cc31c82f50536 0xa44173864887cf)))))) (q (q (q (w 0x10bc04f80a307ce 0xfa613986390c36 0x9cc14d82b70d75 0xfb414985f087db) (w 0x281417985d10a76 0xfa430982eb05de 0xb22179c63903f2 0x15f411f861b0146)) (q (w 0x7d40d486c50012 0xddc2ca851d05e6 0x20fc0a683bd0782 0x10431482730c72) (w 0x13ec1ca85290f16 0xb22020c3dd0ab6 0x18e40d48009047e 0xe7456683e6829b))) (q (w 0xb2420382e70046 0x9cc27d8639115e 0x7c4010801b0c52 0x27c217842b0c26) (w 0x11fc4310146 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,633901772789241148365995319316),(2,17614035657403322253988199937570127876),(4,8781695141208258961583),(5,67),(6,66527433515093),(7,628947897750361596845895303334),(8,1031427681043259561),(12,119860593524869),(14,163),(15,119860593524871),(17,119860593524883),(18,85771705958532),(20,25691666153878105062809606),(25,46731727372293),(29,116561655931021),(30,455616643811156765432519368796),(32,623993417178071022209441636476),(33,311992928758686608703401328670),(35,47832447229959),(41,963883583378350217),(47,10847144917140509089798),(49,1080990367828877417),(50,1040432131384615062),(53,105016045478050),(58,1080990369707925609),(60,42372976196676532995588376372647837832),(65,13825794191),(66,14647097636781151133702),(68,77077913371531361771659426),(69,792713258540826757),(70,7674638263315883761806),(71,8892344050210917433480),(72,6980034645),(74,1035953272043544681),(75,574474002033391393988452622470),(76,20605305822063862181305002000046735396),(77,1139534415614607388),(80,846763051743076492),(82,117661972979867),(87,1026935627428962436),(91,80273342496881),(93,1008923424519667808),(96,123157382332447),(98,17614360203194986091019809019274780693),(100,15101231188),(103,64382089111547529435299997),(104,959367338091946117),(107,69827176136751),(109,619027450555899340452879679642),(111,17614340000019892293831591029203386408),(112,16711581748),(113,1744497695670285838739836405719046),(115,83021986971678),(117,80274013601924),(121,32989308690452),(123,1148557009375502524),(126,1031444175731146949),(127,75566055071188231870718099),(128,5152252031876799858599500044206227),(129,633902378470253114877692625053),(134,609136323133165828765366542398),(135,1008859098928046130),(136,990909030104334517),(137,16979329111),(138,1099005867796832419),(139,1842025026166161424),(140,1135028614817218715),(146,74357830281905344559308966),(149,64077680634548365933584425),(151,1040435979809628329),(153,954832945830068279),(155,10470162529),(158,1139543212379906212),(161,454896551404675113),(162,851235858467405865),(163,995412079304810661),(164,9445872508950931800237),(165,42374031015687956116926990357118828678),(166,70126220964835477874401430),(169,68726725288027),(170,118207298977924),(173,3837386693621563334694),(176,14315123785353289572356),(177,16643981409),(178,815244451823886469),(179,16644833400),(180,10773348923201055662084),(181,77380661420846272550281435),(182,1819512527802261548),(188,828761848849604741),(191,810742502202318980),(192,2576175536713586101950408737439805),(195,1040457421158785193),(196,77380661420849018576756758),(197,544749234625593171526932471956),(199,2028404387190916764624879892971526),(201,963869836059918422),(202,1139511872942538909),(203,876630),(204,5192928280801425499380663983726754),(211,9408924972111030313161),(213,970583076095590595141503926313),(215,819750800968704134),(216,1035923583082487942),(217,1035927981531652230),(219,9371981942711529709673),(221,213),(223,14295662644),(228,1085493417432424617),(229,5172640919437395312998133433540770),(236,1148518522441506951),(237,828744804741554311),(238,15089860038491833032708),(239,995412079304810628),(240,138554573168781),(241,32040297778966558713430092),(242,1835208),(243,1148557009375518910),(244,15301640289),(245,17046683732),(247,4990022472861493840098500797259871),(249,1744926),(251,628947897750361596845895565510),(252,102266259734690),(255,1843320),(257,139654620708927),(258,563017030140862524),(261,1040432131384664214),(263,9408942992007232037030),(264,2679079),(266,1026887242541228062),(267,8892402627796626940069),(269,1824013929413140486),(270,626470504595802700874704461969),(275,604169449632427742867517317268),(277,1148557009375371469),(278,8855473069064907989020),(280,1008859098928046118),(281,544994385696464934),(282,2150098843603716459575852614696964),(285,963870935705747542),(287,39715392465099925828926489065032040595),(290,631407152995754114171500994708),(294,9408663730893022838934),(295,5172640918832637084132904761294876),(296,6789217066326187851933),(300,13429734148748914237484),(308,959370087072440498),(311,572019281996005431),(312,963863238788849750),(318,116558702215199),(320,9371513496330056687701),(322,9335034403677772824780),(330,8486529217774857560160),(331,846777897163456660),(336,9076653869361651949718),(338,9445881522747390468275),(339,9408884439714182652111),(340,30830818381367338189602820),(341,604184865318429918686031954053),(350,9335097462319832539309),(351,855785096552431766),(353,1148550411634647175),(355,604184865318429938479321612437),(357,562979093835259945),(359,1121496924677243028),(362,1121499673456427156),(363,80273342496865),(364,69827377741871),(365,463901001746030614),(366,1139528367697477686),(367,15034122324),(368,68723637919792),(369,9445881521099398504638),(376,9076897086833086128283),(378,41543324348218522390642658449754120375),(381,954832948380229716),(383,139103254085719),(385,1108013067185733795),(391,563001636642578458),(393,73753367372096930460573892),(394,508963385493471268),(397,117107787350148),(402,8560329707622524969126),(404,121508518387858),(407,262473513798478917671705632772),(408,563005484933021741),(413,70126220505421030774784055),(415,68723168157732),(416,309519165997544756919495245870),(418,77380587593330974196670484),(419,1098979476296196244),(422,1013431426018943123),(425,77380661434359819607163062),(426,628947897897719350262158770324),(427,77077913376038260135559344),(432,3689691126247949647876),(433,77380144817418472820965545),(434,633898146454972586095898132642),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(442,1459221259950268420),(446,572017632325902398),(448,2150098842696874520912291057254404),(449,954875284611965060),(450,76473782561672966346342588),(451,563000534983155748),(453,508966138500735024),(454,1116962534965837911),(455,1468229558850871302),(456,9076883578784056991945),(458,8560329705973458854023),(462,963883583378350214),(463,1035945575462789254),(464,1148557009375387855),(466,633902378470275654318923940002),(467,544996034964398118),(468,860284847150874779),(469,1144046262788145343),(471,9003096605238333579460),(472,1148557009375502556),(473,37782953708079374922121269),(474,1144050653183541335),(475,77077470433476616540807270),(476,77077839584549018143350918),(477,15053020595190753755202),(479,923326993851793540),(481,932334193106534532),(483,986377388634980484),(484,42540468488705584999613945395241361570),(486,954863736451006548),(487,1112516666678870180),(489,596759038545220537671904321705),(491,631424986976031819071848169606),(493,74357940935342691024519315),(496,1008876143908749399),(501,16711942240),(502,4949427934933773288620487964000403),(503,572025878663045173),(508,609126650177158998776142250116),(511,16913268860),(519,1008859098928046133),(522,1035927981732978822),(527,277331515939669825596911108140),(537,981902380739747986),(569,15436873830),(570,120),(575,125906363785349),(576,9039904516195933970589),(581,5172588922931881048809895034667170),(600,9445872513899338244253),(627,100066027905078),(638,15436906723),(646,572013781216305193),(650,77078356138431724748464290),(653,1062977070777794724),(656,1071984270166614182),(660,8560320698774204096645),(661,11275075624),(665,9335137996365948010660),(672,125906229469331),(699,1135039063399170220),(700,1080973873006977129),(701,69827377872990),(702,1144052860663316666),(718,9445818464106941382829),(722,1035932930072174726),(724,8855464099249048592480),(726,4686022496006420889679),(731,8560329651540653170743),(733,311994441502579288907440308268),(744,1144046262788145326),(755,8560329707621518287023),(771,119860593524936),(785,1067478469435760772),(787,8560320698775009263749),(805,76473561146694288360972489),(806,136352931709024),(813,105015844151461),(821,71939646596753318401589398),(825,77078356138405333248000157),(829,1153060608667254972),(831,4949479939901214698630587385962646),(834,1107989974287311011),(843,1153061708313116862),(844,125355601207437),(853,5132071149981424160061995609325730),(855,1787965337157812228),(856,74357940935341591244529842),(857,1751958533056086060),(860,136898996650116),(863,633902378470208070085325897885),(866,9408884439714383716527),(869,3252501),(870,1044935730206638215),(872,3350805),(873,463926291520200745),(874,959367887847833764),(875,8892375605650314944687),(876,262470492037476332793191841836),(877,1148550411634647238),(879,4464575966839121977352),(881,77078245444448234050519202),(882,70126220933327874010955926),(885,9408663735841026392166),(888,4464566955791106752548),(892,1139511872942481555),(896,1278049),(898,15033876534),(899,1769972931565568044),(901,1783483730447679532),(902,76473561187226685007274180),(903,1819512527466643500),(904,1842030525603495980),(905,14352044320389790793794),(907,77380661434362020106969276),(910,109957001699351),(913,9408924972111030116527),(916,1026930677478531177),(917,1026887242540720158),(928,9445872508951535780027),(930,9408979020804116619421),(938,32040223973969267557703684),(939,851279847053607069),(942,8449455565305607004329),(949,16912310364),(953,623995533130310267332200071364),(956,1148550411634647206),(959,1148522920622260386),(965,1134987379439861884),(966,1143994578694602878),(967,1080944183911415920),(968,963850593599782998),(971,631419243840446821342454792354),(978,1139514621721690274),(995,1008886589873487968),(1007,572025879535558743),(1012,74357498236005667501957255),(1013,80273342496798),(1030,32040223973969267557703701),(1035,68726255427661),(1041,631425591586668718407550746814),(1047,68725986992148),(1050,68725181653069),(1052,1035953266741813289),(1072,3837377668281373466665),(1084,1491011),(1085,138548934582325),(1098,1026930674324283433),(1100,2150098844208105591415719610859524),(1104,1026915284316102793),(1105,604183654732200676539210301577),(1109,47832447205407),(1110,1116972980930379896),(1111,8560329705973257527462),(1120,69827377856572),(1130,981901280825409620),(1139,981902380337037398),(1172,56631359103055),(1173,8855473083358559150134),(1174,69827377741886),(1176,779213455781740692),(1178,1153061708313116883),(1179,67624126308374),(1181,34088551882774),(1183,69827377725500),(1186,1144046262788087982),(1188,8744711522236567945300),(1190,16711843924),(1191,2039892),(1192,249),(1194,16643981408),(1195,983136),(1199,15033172052),(1200,1843284),(1201,786516),(1202,15033172054),(1203,15101247574),(1204,1843286),(1205,786518),(1208,786462),(1209,9445881522748867313852),(1214,101708449873960),(1217,30240126828564),(1221,9002970478057333629075),(1223,9408695262688423854230),(1228,302091223530431626903634198572),(1233,9445872508949925167261),(1234,77075810226509984157679766),(1236,77075810226508334890238102),(1242,9445872513899069612189),(1246,117658213949526),(1247,14362001437),(1248,14362574934),(1249,14362091606),(1250,69822679760934),(1251,454896551270432809),(1252,47832447107103),(1254,2271904730338006202848682145497134),(1256,382836208453361669),(1259,10773389486384832880644),(1260,32989040255012),(1263,69825498636358),(1266,4058752127206357917734),(1267,34088551882790),(1270,77078097897519443577815218),(1274,508962286787174438),(1276,69827377856604),(1277,69822679785510),(1278,76473634987712128990462130),(1280,53332018634781),(1281,68723033915412),(1282,1148555905367113890),(1283,68727664943149),(1285,68727664713805),(1286,77380144857964065217847501),(1293,9002839869819446468756),(1294,981897982156251301),(1297,572008833883758630),(1299,13221199957),(1300,117656267702335),(1303,9445881522749001547966),(1304,17046683745),(1307,68727664902197),(1309,563000534983155732),(1313,16912449633),(1315,11275083816),(1316,1638497),(1319,12214607926),(1324,6494042135699504857224),(1326,14227873876),(1328,116558702321748),(1329,130300517253180),(1330,572025878663061559),(1332,32989040214047),(1333,123151745278007),(1335,15033663584),(1337,68725181227028),(1338,68725181423645),(1339,9445818464106941358256),(1341,17047216301),(1342,1035937876733272169),(1343,215421516141055859897210675204),(1344,9076694401758298259591),(1347,609136019573626447386241278120),(1353,8523251547150365376687),(1355,1035937873579024425),(1357,9076843046387410083975),(1358,4464575992129231691817),(1359,1022420481855627428),(1361,1022418282630906004),(1364,633901773527669423098173825172),(1365,1080989263015518249),(1366,8523224525002509566087),(1367,954832946366963796),(1369,8449437547608159715461),(1371,20771662150581448313653463905917583404),(1376,8523251547150365401238),(1378,74357940935336641697374386),(1380,9445881518349948297423),(1381,69827377684511),(1382,73753367372096930460573897),(1383,69827377872958),(1384,633902378211998707192077582498),(1388,122407650373614628820762655),(1389,47832447229983),(1393,9372026978707803414633),(1394,8855464076159304409142),(1395,1080989268317249641),(1400,564567155771016743521914953876),(1406,47832917008403),(1409,9445881522747390746814),(1410,9408924968812025708689),(1415,117653516050487),(1418,1008928926910300366),(1419,70126220825214540153864254),(1421,69825297080351),(1424,16912310332),(1425,572025879736918076),(1426,8389484636),(1427,68725651243067),(1441,9408979020803647135934),(1442,4685941425714160394281),(1443,30239858483222),(1446,68725651152941),(1448,8389361723),(1449,463901001544704022),(1456,8523702366),(1460,9408924972110828986569),(1464,108312969494662),(1468,33539064520742),(1469,468400752277233669),(1470,77078356151936474907336882),(1477,68725584339004),(1481,1148557009375109293),(1483,77380661380308376600780976),(1489,14831755332),(1492,9261364504478491115668),(1494,9297978721614351212598),(1495,68725986992196),(1498,33853944789819434383802372),(1499,277331515718272872864387997757),(1500,4706088535477877643381044008779910),(1501,56628540227631),(1503,119859250946199),(1519,73753367372096930460377261),(1521,1080995317645303982),(1522,609136019573626447386241253544),(1528,9408884439714182586569),(1535,9445881521099398504670),(1537,9445881516150522241214),(1541,9445881518899099820187),(1542,563017031214735413),(1543,8449437548707872800916),(1545,4949482416688578056024804088381572),(1546,69822679785494),(1553,77380144857966262831538351),(1554,47832447107091),(1556,69823015346224),(1557,9408852908469007302810),(1559,8781695141207319584934),(1561,68726725247029),(1563,68723033915428),(1566,1062977070777794597),(1567,9076626847212990808211),(1577,1144046262788145329),(1578,14315123789751604518916),(1579,139652338819167),(1581,8523251547150365376678),(1583,8264965586775809491040),(1587,1040457421293019305),(1588,1179745),(1593,614085967227608363417577095313),(1594,563000534513369133),(1595,563000534983090213),(1596,47832447205383),(1600,68727664771117),(1608,8486529194685113376822),(1612,527425932573054203882028130429),(1618,1008926177124515936),(1626,1107986125795221654),(1636,9076870068535266394247),(1638,9076766459352336187558),(1639,463904850171043881),(1645,1013427577728589958),(1647,51682885492767),(1651,2150190453584401461496005454520324),(1657,1319612968828518444),(1658,68726725238869),(1659,68726725247027),(1661,68723436593188),(1663,139100503318685),(1671,508966138500743209),(1672,62126568210473),(1674,9076653868811761819798),(1676,68727060545581),(1679,262474118076930293647676858374),(1689,53332152868895),(1692,2287666511357753499685),(1711,29140078370836),(1713,69827377684559),(1733,8389492795),(1734,1189003628543787012),(1743,8389484597),(1744,29139474292756),(1745,454892702174257172),(1753,1148518522441482390),(1758,123701367070775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc17382b50535 0x15dc1c88022856b 0x14641f2838305e7 0x2b0418c82910a3a) (w 0x18a427d863905ea 0x10ac30981f1002a 0x5621880a3085e 0x5415a823f0a75)) (q (w 0x18a427d8639013e 0x8c566839c802b 0xb24203894501de 0x196400d88af0a76) (w 0x5430d8a0505de 0x18a431c84fb04e6 0x7d60f881f50042 0x147428c83e505e5))) (q (q (w 0x2745608293058e 0xbbc0fa83ed017e 0xbc432982eb0cb2 0x18e40f880150c36) (w 0x56314827309f6 0x146410c80b9053d 0x13ec0d481f902f6 0x54010862904e6)) (q (w 0x14642cb83aa817f 0x186c0fc82930d1e 0x27c0a682c9058a 0x843148273013a) (w 0x14ec4578407002a 0x27631c84fb017e 0x5ec28c8219053d 0x1944011409f8c52)))) (q (q (q (w 0xe8c3b941f58c96 0x186c0fa857d0782 0x53407780a3073a 0x27c0fc86c5024a) (w 0x22bc29d8407013a 0x6c0108015017e 0x18a413984fb0c72 0x14a41638ab2802b)) (q (w 0xf0a010c62902fa 0xfe429f81f7035a 0x9cc27d86390042 0x10cc562409d802a) (w 0x165c1e2829f03f2 0x14a428c839d058e 0x28e314801302fa 0x1aac1c281df0a2d))) (q (q (w 0x5342e887a50b26 0x22bc29d805b0732 0x9cc31c8395035a 0x2fe27d82bd0c52) (w 0x2fc2c983670a2d 0x741668021013a 0x54314827309f6 0x2763ef87c68043)) (q (w 0xa7c2bb831903f1 0x1464163837f013e 0x5f429480a30a3a 0x240a881ad06d2) (w 0x13ec31c853b0a72 0x2600a862904e6 0x1dfc05287a501b5 0x845be864f0b96))))) (q (q (q (q (w 0x18a413984fb057a 0xe541c140218012 0x1dcc28c817d16e2 0x186c21983c10aee) (w 0x9cc27d8639140a 0x16f401080150c52 0xe541b340a38012 0x27c28e803f058e)) (q (w 0x18a413984fb02f6 0xb3454040bf802a 0x13ec31c81ad115e 0x133c3f540db84e6) (w 0x1e343c586410d0e 0x169c00a80db0f22 0x2fc05180210012 0x14a41ce402188fe))) (q (q (w 0x534457805b06d2 0x13ec01081a90b9a 0x74004801504e6 0x863148bde8013) (w 0x10a407e8313003d 0x16c16482ef0c36 0x18a41398537073a 0x13ec36b802103f2)) (q (w 0x16fc31c8009003a 0xdac166867e8147 0x6b431484fb02fa 0x1474313836681b7) (w 0x1e2c15b8c9881df 0x7ac5b8859301b6 0x5f41b585bd086a 0x28c29f81ad01de)))) (q (q (q (w 0x843148273002a 0x18e4004801d09f6 0x6b40778b710a2e 0x18a427d80a30a7e) (w 0x18e4004801d002a 0xda40be80ee8043 0x13ec29d8539035a 0x2400e80150c52)) (q (w 0x2dc3c740a38c72 0x18a4077817d016f 0x27c21f851c81b7 0x1a3c3bf861b02f6) (w 0x16c0a682c9128a 0x13ec06d81ad115e 0x7400a862904e6 0x27e05186390012))) (q (q (w 0x164c020845d0139 0xde40f587910a2e 0x842de83950a52 0x10d405185a7013e) (w 0x5431484fb0012 0x1fa2010c4530013 0x15da020c6390736 0x146400c83190b7e)) (q (w 0xfc5b8837f053e 0xfe31484fb06ce 0x55204ec4b903dd 0x1ac401f851d02fa) (w 0xc0c0d480bf03f2 0x9cc31c853f0a72 0x10401080150c52 0x15da01fc4fb0012)))))) (q (q (q (q (q (w 0x186c0d481250cde 0x64358842d03f2 0x1464163837f053e 0x2fc1b4817d0a3a) (w 0x5431482730c72 0xe4c27d80410042 0x56004803f072e 0x5c0a781151825)) (q (w 0x8401f8393002a 0x2631484fb0012 0x2ab200ac42d13f9 0x9cc166801781d2) (w 0x8423f80b68043 0xd52004c0090ab2 0x148c16680e5076e 0x8600486290c72))) (q (q (w 0x9cc50d89a906a9 0x8405c8008807f 0x2f406680b68013 0x10643d82868043) (w 0x27e3d681350fe5 0x15e446240a3826e 0x9340b886cc817b 0x122418740bf8aba)) (q (w 0xfec23689cc819b 0x1a2c34482250baa 0xf6432e8b2106be 0xc2449f8641146e) (w 0x3be13c865a81b7 0x17e1c7821100bd 0x164c1d781470279 0x188434f83a481fb)))) (q (q (q (w 0x8043334115895a 0x8ea092c30b06be 0x18ac4c5413781da 0x536310864a828f) (w 0x17a0a7c06b06c9 0x15940e5404d809a 0x5462a4815a80bf 0x52a01fc347007d)) (q (w 0x2c071414b8586 0x5565b0818081c7 0xd5a0adc2150fed 0xf541b041818846) (w 0xe1c2bf8c3c835b 0xc241b784371866 0x10ec592880c8397 0x2edc21c41df8872))) (q (q (w 0xeb42448b8b19ea 0x1a8432a816a83df 0x282c6b181de82d7 0x7de2a787f683eb) (w 0x80631a877f15a1 0x10e2108c01d0efd 0x122467a81ef0a0e 0x8bc29d41ef801a)) (q (w 0x8563188611140a 0x167420d84210c0d 0x1a842a285bd02d6 0x169415c86948433) (w 0x13540e881d70366 0x4c00c80370caa 0x17d420d84210706 0x97c2cb81c902e2))))) (q (q (q (q (w 0x7b410c8a7d012a 0x1ca20e4c6a10a8a 0x52e2de83d30296 0xd8c13081350f4d) (w 0x2543f686070842 0x136426a814b14fa 0x7422182010422 0x3423281c90d42)) (q (w 0x36f443e414b886a 0x8660a584b908ca 0x1a5c39487231409 0x742de808917fe) (w 0x106c20540898d42 0x16540e28c12845f 0x30aa0e2c5eb0be6 0x714210801f09de))) (q (q (w 0x1a442ff860b045e 0x4c02e805705da 0x8dc0d981f9140a 0x1a8434b8935086a) (w 0x4250804080af 0x2a4091405d84ca 0xbb419381071306 0x5d4431805d1856)) (q (w 0x195434883cf02ae 0x109c00f838300fe 0x1514000841b0842 0x22443e809514fa) (w 0x1a8434b89350296 0x3423281c90432 0x6e009801b086a 0x46a083c05d1855)))) (q (q (q (w 0x10d425b89830152 0x5d4431810709e6 0xe0c03f851d02ae 0x9841d485ff0c16) (w 0x17cc1e4814f0b2a 0x4009801b0bd6 0x21f404a8a7d0a8a 0x1a5c49a814b0112)) (q (w 0x72400e82190d42 0x6e21a800d08ca 0x17cc11e82610101 0x102040c41b0816) (w 0x3fa020c2650002 0x218c1e3804100ba 0x29f40ab817502ee 0x1194303887d012a))) (q (q (w 0x2e8c6154041801a 0xdbc1c182ab0752 0x17fc30580410a3a 0x20430386550d22) (w 0x15c00d839f141a 0x15142218697126a 0x25453e86a1003a 0x10d40e482190112)) (q (w 0x6e00684650296 0x453a8adb1001 0xec09040418f92 0x30ac30b82c70a3a) (w 0xb9c17684a10902 0x218c169875c8077 0x29f42a2803b0082 0x181c0a5887d012a))))))) (q (q (q (q (q (q (w 0xb9c10c80890b86 0x72400d85c503f2 0x34232801d086a 0x2c1403f811e8077) (w 0x5dc431804100ba 0xb9c01d815702ea 0x21f404a8a7d05da 0x742e281f90296)) (q (w 0x22400d85c30c0e 0x119421a81c90432 0x414020403b801a 0x2c43e4404188ca) (w 0x10461584a11306 0x29f40ab817510c6 0x7e40a5887d012a 0x6c2e186070b8a))) (q (q (w 0xec568860d0112 0x7410c84350392 0x106350800d08ca 0xdc2f280131771) (w 0x1041e785190706 0xec56885ff0c16 0x52c350801d0a8a 0x864044809514fa)) (q (w 0x119400684350392 0x13ca00dc01b0b8a 0x86400d86a10842 0x218c0588982806f) (w 0x1f2428d815702ea 0x165401b84ab07c6 0x29f404a887d0036 0x7240a582190112)))) (q (q (q (w 0x11940068545086a 0x218c51381868037 0x2b9c31e80bd14ea 0x2fa01bc49b00c6) (w 0x13ec633809700b6 0xe2438e844a8077 0x2b9c031803b10fa 0x110c2a2801d017a)) (q (w 0x34232801b0c7a 0x15e00c80b68083 0x18a40ba8021044d 0x2f4131826510c6) (w 0xac2010cae70c7a 0x6940cf80210e3a 0x21f4020853f0306 0x231c01b87c90076))) (q (q (w 0x2b9c03184fb0c62 0x110c00e801b017a 0x342a2863d0002 0x2b2c3f6401b88ca) (w 0x6c4648001118e 0x81c4ec401b88ca 0x23ca010c3111182 0x233a01bc8f10da6)) (q (w 0xdec28e403b8002 0x149c15440418ab6 0x40dd88d080bb 0xfcc1f8857a80c7) (w 0x2061eb879680ff 0x226233801b1245 0x2bf422585270099 0x13600680d9184a))))) (q (q (q (q (w 0x23f2044c08907fd 0x2ea204aca4308be 0x115c1ff40978c02 0x25446d808911da) (w 0x2f625f82d8812b 0x2fe1de83c50965 0x6d406cc2a312f9 0x41622b80c081ff)) (q (w 0x414433801b0181 0x3063f280e110e6 0x30606081bf10c9 0x124c27583d10cc9) (w 0x41619986b281c3 0x41e19e812d1259 0xacc1358229156d 0x4945678107055e))) (q (q (w 0x24b426484d10c82 0x79c4714107867a 0x48624888da823f 0x181430682cd007d) (w 0xee0dd803a825b 0xe020a5cd3913b1 0xb3436a414f84da 0x358c0f1418784e6)) (q (w 0x22446d41a5897e 0x446b41b391da 0xc0459341bf8376 0x7261ea8bb4838b) (w 0x31d41c3866d0a16 0x123c51d80b30872 0x6fc48f41e384ca 0x23bc00d88dc8433)))) (q (q (q (w 0x1f3400d87ca844f 0x239c00d88d4845f 0x238c00d88d08477 0x123c24a87ca847b) (w 0x93603188e2847f 0x2382136c2ff11bd 0x17e451b403b8076 0x1f32144c289050f)) (q (w 0x2a4a148c7cb0002 0xca408d429386a2 0xa602580288553 0x280a025c8350db1) (w 0x20bc04442ab84ca 0x12ec22442b58002 0x37e11080de856f 0xa2c071c04901c5))) (q (q (w 0x99419b8c1513f6 0xae600087f08517 0x99415780e30559 0x1b9215ec13901c7) (w 0x30544fd80d30306 0xabc0a782b2858f 0x8d20a7c2a310f2 0xc240a540d581aa)) (q (w 0xb5406042c9866e 0x15e00f805685ab 0xb66255834d0942 0x1f3202bc02300ad) (w 0x107402b42eb8262 0xbb60c6831480af 0x222082c32d0209 0x77a177c00114e6)))))) (q (q (q (q (q (w 0x77e50586650a0e 0x77c2fc805d0561 0xad4026844b0062 0x136247800d175e) (w 0x49c03f80cd0db1 0x13ac07082090696 0x19044fc892d0cd2 0x1762618b1b091e)) (q (w 0x60203fc55f185d 0x308c34940cd8abe 0x30c06041278b8a 0x6061848a3a8187) (w 0x234a0efc2770181 0x45c1dd42098376 0x9de18e80c0822f 0x3020b7c16f0181))) (q (q (w 0xa7406042998532 0x5e60bc80c0853b 0x302150c2a10181 0x32c060429b8536) (w 0xa7e14f80c08197 0x30214bc2970181 0x31c06040b98172 0xbc630f80c0818f)) (q (w 0x302179c6250181 0x18a406042f58c56 0xb4e16980c085ff 0x3020b9c1730181) (w 0x9cc06042cd859a 0xa3e14780c084e7 0x30213ac2750181 0x5d40604303862e)))) (q (q (q (w 0x5ee0bd80c082eb 0x5fa0bec17d0181 0xc84060417f84fe 0xc3e18f80c084ff) (w 0x302188c7570181 0x286c06042cf859e 0xc563d280c08627 0x30218bc3550181)) (q (w 0x2a7c0604319934a 0xc7e55180c0863b 0x302190c8a30181 0x33c06043279726) (w 0xd1e4da80c0819f 0x3021a5caf10181 0x1b5406043518e8a 0xd8660780c086ab))) (q (q (w 0x3021b1c5410181 0x32d406040d181a2 0xd9e23f80c086cb 0x3021b5cd150181) (w 0x1bac060437999fe 0xe066d980c086ff 0x30201ec03d0181 0xa9406043839582)) (q (w 0x19603280c0854b 0x302105c20b0181 0x62c06040118022 0x91612280c08317) (w 0x302128c2510181 0x1be40604195832a 0x17e02f80c0870b 0x302097c12f0181))))) (q (q (q (q (w 0x9a4060416582ca 0x44608880c084d3 0x3020ecc1d90181 0xfc0604147828e) (w 0x2600480c0807f 0x30204bc0970181 0x64c0604187830e 0x30609680c08327)) (q (w 0xa32020c4fb0081 0x1fba019c0b30066 0x105c02b412d8572 0xae6122812e80af) (w 0xc0e13a8303053d 0x16042c38cf313ad 0x31c1698296871f 0x195426d8690872f))) (q (q (w 0x404443998c66 0x17fc307829c8113 0x8be11787d88737 0x145a154c2a90245) (w 0xe761bb85950aca 0xe7e3d581350fe1 0x5821d1c9c311bd 0x2cc15e89d9020a)) (q (w 0x4de1b3813682c3 0xaf6517806b0bd9 0x123c0c081cb175d 0x9cc5a9888086cf) (w 0xa6a1d2c84f04c6 0xe8a1d4c27f0186 0x34c0ed43ab88be 0xcd409a82af0f56)))) (q (q (q (w 0x9cc0ef88810f22 0xa5c14d817d04c6 0x30c17541db85fe 0x76e3f882f703b6) (w 0x4c407d80c30f99 0xbae3f8836304e2 0x3c60c9836101e1 0x734440824114d1)) (q (w 0xbac078805901d2 0x5d41b182710fe2 0x23c46f405983b6 0x1eac120813911d2) (w 0xcd409a835f1a22 0x4c02a804f01ce 0x1f340558a728027 0xc3c13b823511da))) (q (q (w 0xcdc477808103f6 0x2084472832b065a 0x238c13a884f1136 0x98c1588183074a) (w 0xe944718041055e 0x34c4658791004e 0xc7c1cd8097052e 0x4c0c9829d04c6)) (q (w 0x76c02c884f1102 0xa740ef82ff0756 0xbfc44080130326 0x10602c884f03b6) (w 0x1de4476810711dd 0x34443e688e904fe 0x232c44d88e50262 0x77c14d80e7066a)))))))) (q (q (q (q (q (q (q (w 0xbfc020817d0f22 0xeac0ed80130326 0x22040c688e30306 0xacc02c884f026e) (w 0x5f4073833501a6 0x4e09b88810082 0x4c07d8073116d 0x4c06189c08027)) (q (w 0x3840aa4013873e 0x13e531851a8083 0x1a4a02ac52d13bd 0x118453e40598efe) (w 0x25e3508c028103 0x63a055c4c31635 0xbe407940e195fa 0x3c6523852a81cf))) (q (q (w 0xd12083c1fd13b1 0x13441dd41378162 0x12449d41558992 0x31d40b0404993ce) (w 0x586184818104ca 0x2eba0beca650111 0x123c1848c330766 0x112425e804c8327)) (q (w 0x13604482b514fe 0x3c20e6c0491a3d 0x109410b40118022 0xcdc06d41db8abe) (w 0x9c65d6887e842f 0x48611f81210fb5 0x8fe46e800111dd 0x14fa096c1390259)))) (q (q (q (w 0x2372157c53b0772 0x6c44042b386ce 0x23aa175c88310fe 0x3c217cc4571596) (w 0x186414d430f83ae 0x5d4078431f8c06 0x2e40ef829c82eb 0xd8e22b8166868b)) (q (w 0x321d2cbaf0111 0x12fc49643ad8aaa 0x180430a829a8767 0xee62ab800c876f) (w 0x3c21ddc54b0019 0x118443e406980d2 0x74e0e980f0877b 0x8c206fc0df13cd))) (q (q (w 0xb3418c43c18306 0x66c18843c581da 0x3fc13986850582 0x1fac03d808a81ff) (w 0xb0407480e50472 0xc64045c0ff150e 0x9cc13b83110422 0x1fb211cc2cd0c6a)) (q (w 0x56c00687f108b2 0xa6c13482ff0fde 0x1e6416682730472 0x1dfc045415b8186) (w 0xb54189803f0622 0x30c0ad87ff05e2 0x9cc16687bb0f32 0x4e40a0801d0c6a))))) (q (q (q (q (w 0x284154408b827e 0x1f60f8827700fa 0x1f3c04884570f99 0x115c3f840a18f96) (w 0x4c43f987ef0122 0xd5412885450142 0x7b412e816f03ae 0x24603882cd04e6)) (q (w 0x286045813112e1 0x5cc3e782cf045d 0x20c047415b82ca 0x2dc3e383c304c2) (w 0x3440ad408f80e2 0x394050808f018e 0x1dfc1e283190582 0x7431a82730122))) (q (q (w 0x23e0ec82cd0116 0xaec07f822f0145 0x3ec167807901da 0x5cc068806f072e) (w 0xb3431a8273018e 0xbd4117846a80f3 0xfc03b824505e2 0x18d41b582cd01f6)) (q (w 0x24422b80a28123 0x3941b580b9048a 0x76431a807901d6 0x4ec098879880f3) (w 0x1e600e808f00f2 0x258a047c08b12d5 0x22c04789570036 0xb0452c8be4811f)))) (q (q (q (w 0x1f4036877f150e 0x1eb43e380c300f6 0x3a4072808f0f9e 0xb3400e863504e6) (w 0x1e40508971026a 0x119c117407b8116 0x30c06587cf08ae 0xe040d8805101f6)) (q (w 0x1e4050807b06ca 0x1e631a808b059a 0x7e427684f11815 0x5e401c834b0236) (w 0xa4c05b82510622 0x7416680170186 0x1e4004863504e6 0x2efc0f880588073))) (q (q (w 0xc4434c811b076e 0x74061829304a2 0x2431a8273059a 0xe42de816b0d42) (w 0x30c122403980f2 0x1e401c812f003a 0x117c117403981ca 0xe601c89510262)) (q (w 0x1fc400d845f0fdd 0x254401c80598ffe 0xd3c194403981da 0x1a6458a811b1046) (w 0x9441db834b017e 0xa4c15c8311019e 0x7407283790186 0x244a88273059a)))))) (q (q (q (q (q (w 0x1ee01c80ed00f2 0xe403ec70114dd 0x31a404f403980f6 0x12cc1ef808d00f7) (w 0x24c405f847b0106 0x33c128818b0cb6 0x9cc03e83790186 0xe0400e820b00ca)) (q (w 0xdfc0f882cd0706 0x1f603c85230072 0x13c40848ac90699 0x62c01f89310942) (w 0x19431a80c304a2 0x7c400e820b059a 0x162032c52306fe 0x16622b822f0262))) (q (q (w 0x254431a803f05ea 0xe403e8065059a 0x2e4012403f80f2 0x1f4032803f018e) (w 0x1e401c82cd002e 0x119c02c401784e6 0x6c3d4402588be 0x228201cc7ab0f6a)) (q (w 0xbfc1288a7b038e 0xc5c1b282a1058a 0x30c00e82cd04e6 0x24b400d8aae807f) (w 0xc8400983b5044e 0x115c22f82cd04e6 0xe409a87ec80b3 0x119422f846700e2)))) (q (q (q (w 0x29f40e1406588ae 0x164009835b076a 0x55c03280f10642 0xfc2ff86390736) (w 0x9cc233846508ae 0x25406182cd002e 0x3d4030802506f2 0x25ac00d82fa807f)) (q (w 0x2542708017044e 0x117c07d80ed06f2 0xb3401280c3007e 0x1ffc17c8924807f) (w 0xde404a8467007e 0x252012c017004a 0x9b4267833d125a 0x5c09c88ff11be))) (q (q (w 0x112201fc02501da 0xfc3f987f118ae 0x9400b80d301da 0xd9412880a2807f) (w 0x3ec03680350736 0x9400e82cd018e 0x18bc18b4035807e 0x943f9405985e2)) (q (w 0x1b6061870080cb 0x70a03cc70100c9 0x3c404083b306b6 0x1e9c03080710fe2) (w 0xde404a80fb0282 0x10d40f5846108a6 0x33c105818702ae 0xfc03c801d04e6))))) (q (q (q (q (w 0x19403682cd002e 0x19403680590ffe 0x18600b82cd007e 0x4043c6809d1259) (w 0x18ec1b282a10656 0x74139806718e6 0xb3402c80c101f6 0x18403d8379012a)) (q (w 0x5c032806d00f2 0x5e01a803f004a 0x30c07d80731171 0x4c409c807b0f9e) (w 0xb34012803f002e 0xd63278716802f 0x52a01fc1bb05b9 0x4b4136405986ba))) (q (q (w 0x196071843a80c3 0x3c2033c6210e19 0x224104406d8ada 0x15e211805680e7) (w 0x17a03cc2f30751 0x188407e405f88c2 0x206191821c80fb 0x107a041c5710b75)) (q (w 0x2544101408b8ade 0x23e0f78088811b 0xe3a048c3090511 0x18c4157409d8ade) (w 0x28632080d6813f 0x12051c69d0579 0x97c078400582ba 0x2fe0b780f08173)))) (q (q (q (w 0x3c2060c56701e1 0x15ac07840cf8aba 0x35e2b080f081a3 0x3c2075c56301e1) (w 0x96c07840ed84c2 0x1c603880f081fb 0x3c203bc07701e1 0x5cc078406f80de)) (q (w 0x40616880f081ff 0x3c2084c19b01e1 0x67c078411b833a 0x5060d180f0825f) (w 0x3c20adc17101e1 0x684078415d82ee 0x5be16980f082cb 0x3c20b8c1cf01e1))) (q (q (w 0x744078417383aa 0x5de0da81ae81e3 0x30da0bcc1b502fd 0x8dc0bb417f850e) (w 0x9cc1668268830f 0x1f1c22b823a8317 0xefc1e383c305ae 0x22b20cdc31b003a)) (q (w 0x14e20cdc19b0d72 0x2dc2de801d06d2 0x2dc06b878d06da 0x5ca05bc78d0c62) (w 0x1dc0e9419d80ee 0x404666419f8202 0xbd414f41a18c76 0x2e407e81f88347))))))) (q (q (q (q (q (q (w 0x6be2478c328173 0x66a081c69d0205 0x66011801f0032 0x7e0218ad90e1d) (w 0xb1419586190219 0x50422480d3057e 0x3940cd40238c72 0x1ee076807a821b)) (q (w 0x31e06380ff052d 0x3fe187841503a5 0xafc16280ef02e5 0xafc08481f881df) (w 0x6c64d4877f04f2 0x1bc0cd80e5187d 0xf8447e41b580d2 0x23c20e3c44304da))) (q (q (w 0x68c17f88cd075a 0x6141568263053e 0xfac47d829702de 0x61437888f08347) (w 0x55c05f817b0486 0x14fc2a2800c82f7 0x18c4134831f119a 0x6141c488f302de)) (q (w 0x272422581830322 0x7e43f9827501ba 0x209419981a302f6 0x23ec10f81c711fe) (w 0x504107417b87d6 0xa542d485551172 0x233417f800d11e2 0xb34139818b0536)))) (q (q (q (w 0x71c47f83eb11f6 0x5bc03880fa8317 0x2d1c12187ad01a6 0x220a07dc35f0276) (w 0x1f3a09dc18b02f6 0x32c06188cd05de 0xccc07d40cb8152 0xc443e780171106)) (q (w 0x2094065813b05ee 0x37c0c740fb843e 0x1241af8afd1776 0x37e19982650296) (w 0x4ee0a080d702e5 0x5740b28c5f0361 0x304187817302b6 0x4ec47983a711e2))) (q (q (w 0x91c47c87ad00e2 0x90411282210492 0x1fca0a5c101104a 0x52c0bdc35f0672) (w 0x90c0bd414b8612 0xc2406f88830296 0x23f447a889f01f6 0xfac47d844304da)) (q (w 0x3ca06fc1c711fe 0xfd422440f38602 0x344b140fb8896 0x5ee1f588fb0297) (w 0x56c0ae810d0361 0xa5445c8077061e 0x404412814102ca 0x6d40b9410d8a8a))))) (q (q (q (q (w 0x4040bd8545021a 0x23fc1f588fb0c6a 0x1dc45c410d838e 0x5762a2817302b7) (w 0xcfc0ab815b01e1 0x23f42a2815d02de 0x434441844304da 0x55c07c80f082b7)) (q (w 0x434441816f067e 0x3c6221826d11fa 0x3c407cc06d1171 0x2bc2e285ee81e3) (w 0xba408881f90c46 0x2fc07a80a70232 0x10ac0ef814702ea 0x55c05d819b067e))) (q (q (w 0x5c4034807700de 0x233407880f902e6 0x23f4412815b001a 0x110c1f588fb04da) (w 0x43444181c711fe 0x1ec08688830782 0x5641418998814f 0x7ec50286e2815f)) (q (w 0x33ec441808b0352 0x209432f80af067e 0x7c1af40af91e6 0x362c0ac81b9000a) (w 0x111c25c80af02fe 0x1b6c21c8389092e 0x23cc0e585bd0ef2 0x15142aa854f11e2)))) (q (q (q (w 0xc244af800d015a 0x71c47f88f5113e 0x23f405385d301be 0xfac47d844304da) (w 0x60c1188882800b 0x23c447987790012 0x71c47f85550a9e 0x2be1f588fb014e)) (q (w 0x23ec057800d12bd 0x1600280af87d6 0x22a05dc0171105 0x28ec079815f07b2) (w 0xc241468d5f0122 0x174c0538005015e 0x110c13688fd01be 0x23e41dc8962800b))) (q (q (w 0x2461f588fb000a 0xb8400f8cdf0085 0x161c2c28cfb067e 0x33c192401f82fe) (w 0x175c0bd40438282 0x23d444f817f003e 0x1447c80df038e 0x7e221826d11fa)) (q (w 0x40418780d11171 0x1eb403882411106 0x1c600288f904ae 0x1bbc082804901c1) (w 0x994155802f02d2 0x23d444f81fd00e2 0x110c13688fd0612 0x23c4048801f02ae)))))) (q (q (q (q (q (w 0x18fc0698188805f 0x18d40fd8a070362 0x1fcc013832e8093 0x23d407480e50f8e) (w 0x1a545f18692804f 0xafc0f686150282 0x12401381b1131e 0x103c44186350202)) (q (w 0x7c01782e10656 0x71c47f88250122 0x1435388f911fa 0x7e1f5844304da) (w 0xa744418263021d 0x32c0ba816f06c2 0x7e478801f05fe 0x23e400f83b912bd))) (q (q (w 0x7e1f588fb000a 0x23e400f85510295 0x161f588fb000a 0x5c200fc0ef03a5) (w 0x19a013c2c100d6 0xf7c093402f89f6 0x166401a8675062a 0x13f201ac2f30c9e)) (q (w 0x5458182e70e82 0x136c5ff82a506a6 0xc9c1e28035194a 0xe84327882505e6) (w 0x5647e826d0c66 0x271c1d380c51b45 0x23d444f88f1006e 0x233201bc30711e6)))) (q (q (q (w 0xdc1d881370946 0x220c100824f03f6 0x169c19588f3199e 0x136c1cc8b0317fe) (w 0x193c13685d3104a 0x57c09b88f0806f 0x8ac46680b11b42 0x9b41d08037194a)) (q (w 0x220c0a188f08093 0x268c08184b105ee 0xdc65280490f9e 0xe843278825002a) (w 0xc3a00ac8fd04da 0x46c02881f9017e 0x1260c689e4806f 0x852028c1490401))) (q (q (w 0x16f41ab80678b3a 0xde01b817080d7 0x1a4038c06f0335 0x22da053c27b0123) (w 0x1446f40af801a 0x21fc00688808163 0x64c2478160818b 0x34e054882e8197)) (q (w 0x7443e81030f91 0xdc038830e81bf 0x30c128830301fa 0x5bc17f83450182) (w 0x5bc009403782ea 0x115c45b407191c2 0x22d4070c1e50036 0x64c1b3888481df))))) (q (q (q (q (w 0x3ce22c80ee81e3 0x6426d84a500a1 0x1a741d081030ce6 0x3d600689c280a3) (w 0x22207cc00d11be 0x40e47c88e906ce 0x23cc12683671221 0x151403a81030a96)) (q (w 0xf543aa410381f2 0xe940d78d9f1252 0x4e43f88089011e 0x2382019c0330ba6) (w 0xc2404481b301ee 0x151c019810d85ee 0x64c1b389008067 0x2c4019824d1222))) (q (q (w 0x3bc081806d01f2 0x1194077403381e6 0x1b416f803300db 0x1b607980f88067) (w 0x33d41c5804b0bbd 0x9c08483108097 0x9cc06881750022 0x193c1a3401181b2)) (q (w 0x3bc232806c804f 0x74c08d80fe80db 0x36603b816f04a2 0x4126854b11d1) (w 0x742a280d881f3 0x4206cc07502ea 0x1d400e80d90c6a 0x10e41b7804e8023)))) (q (q (q (w 0x126c06cc30d009f 0x3e40d98011045a 0xcc077807502ea 0x46079806d0a8a) (w 0xda03ac54711c1 0xc40264037803a 0x3e604783a5056a 0x324407c807511c5)) (q (w 0xdc081c879052a 0xc3a084c10b0ba6 0x5c08440fd81fa 0x44079806d0066) (w 0x93402f80748213 0x13a02fc01d0002 0x2e413a829905ee 0x2c40b7830f0242))) (q (q (w 0x5d40d9801d00ee 0x40a027c54505fe 0x174c0278295027e 0x44084805f002e) (w 0x3cc036803301de 0x8f42a380708023 0x1b407980110036 0x3bc23282df0066)) (q (w 0xce26d80188023 0x13e1b380891385 0x7a02fcae7015d 0x27c54d805b0202) (w 0x18c427d80cf064a 0x1164070405b8282 0x44075804e80db 0x13e03680e10162))))))))) (q (q (q (q (q (q (q (q (w 0x11c05680b30359 0x22415a83a5035e 0x864474407191c2 0x2b9403885510326) (w 0x1b4058804f01ea 0x834108848a809f 0x1dc080819f02e6 0x13c036c14101d6)) (q (w 0x13e00e801101c2 0x13c038c46501c1 0x1d603e83b0809f 0x1f60a085210341) (w 0xe6400c807b14ed 0x16f41ff83a10d3a 0x22e203dc01101ae 0x21f204fcd9f0196))) (q (q (w 0x16f403d809f00fa 0x110c008804f01ae 0x1454051897280f7 0x1f62de86310d3a) (w 0x22da03dc45900f5 0x2e409d409f8112 0x316c072834f0122 0x50429081010cd6)) (q (w 0x7443e85bd01ae 0xc2405881e30022 0x1ec02785d3013e 0x28e04483a28123) (w 0x78c06b806d01e1 0x24405183090162 0x13c2e98011003a 0x108400c407b80f6)))) (q (q (q (w 0x2ffc308806b054e 0x1ae0b586a109ae 0x74035801b116d 0x334076839e8123) (w 0x1ec035801b0122 0x74008804f01ae 0x7e42e58cc8809f 0xc7c13a80bf016e)) (q (w 0x1e41c28195018e 0x18c4340827f0186 0x289c28e407982de 0x1ee27d817505fe) (w 0x1a7401a83990031 0x33c03d40918742 0x28e048809480f7 0x22e4057c4591491))) (q (q (w 0x1e44de40b788b2 0x2240d9809f01d6 0x2dc0278011003a 0x123c03d805e80f3) (w 0x1ec57280c480bf 0x29fc15b804c813f 0xe9415a8031027e 0x34c01e40b991c2)) (q (w 0x4fc07c403d891e 0xf2063c8e9017f 0x1ec05c80c702de 0x1b443c809f091e) (w 0x7403c848f00be 0x2c405b804f0022 0x4b40d9403d816e 0x29240368a4e80bf))))) (q (q (q (q (w 0x2fa036c011003a 0x1b44e182a310f2 0xf42e980b7009e 0x115c01ec0b70162) (w 0xf601e801b12ce 0x135411d404f85be 0x119401e88b480db 0x2dc1d1403d809e)) (q (w 0x1e622c88b8809f 0x226204fc0ad0875 0x19141024085810a 0x71438540ad8602) (w 0x2e6005809f0d5e 0x53205bc457016d 0x13a05fc4fb0ab6 0x259c063c03d0772))) (q (q (w 0x32e05b803d0772 0x23e42a283671555 0x23a400d800d0112 0x32e01e80b70196) (w 0x12a069c0170e09 0x1b7c2d5802b013a 0x346412a804905da 0x5c52740498aae)) (q (w 0x344417e804881c3 0x9e34f80268093 0x2dc06580171101 0x45a072c03d0772) (w 0x343c1c58835010e 0xcd41ac809d1716 0x124015832d0666 0x155c12a82ed0dbe)))) (q (q (q (w 0xee45878d108093 0x27b450e409d807a 0x146428b828f06ee 0x48c08e81e1014a) (w 0x13ec2ad8bf105b2 0x30c01382ff0026 0x21c20940138c62 0x1c4c0c2874b0382)) (q (w 0x33d4687838b0096 0x4c4708581102e 0x27417b830b05fa 0x6cc02488e3116e) (w 0x226c065810b004e 0x155c07284e111ca 0x2dc1dc80c704aa 0xee44df4013807a))) (q (q (w 0x4c3e6803d016e 0x4e01e83b9016e 0x12f407d81dd0e61 0xc41e5875506ea) (w 0x10e41b782b50ee6 0x13ec004888b011e 0x2aac247890f05fe 0x23e42a2854f0aaa)) (q (w 0x6c00680890002 0x2dc009891511d2 0xb7c000c03d0196 0x1b2024c4570027) (w 0x7408a84b109b2 0x193c009869f0092 0x339c0a2867a8097 0x143c016857f0b06)))))) (q (q (q (q (q (w 0x57c2ab8a9d09ee 0x2aa435f88d0805b 0xc0e180a9005a 0x12c467815f13ea) (w 0x7409887cb0136 0x95434f889711a6 0x18d401e88d70aae 0x9400080130fde)) (q (w 0x9c13e40038026 0xc43f87ef15b6 0x400980491196 0x232a001c00111b6) (w 0x446b80490256 0x4a013c03d0006 0x176a009c027004a 0xfd426380830682))) (q (q (w 0x11241358185031a 0x22ac4e48d190896 0x9542ab833501ba 0xc009887f0fde) (w 0x225c46b80491196 0x60008681007a 0x231a001c11f0365 0xf40008a9703ce)) (q (w 0x20e40f389088027 0x9601e85550002 0xf400081390029 0x9e00080950d3a) (w 0x20043f380510f75 0x1fda016c01d0fe2 0x4fc0164049834e 0x9c04480010fe6)))) (q (q (q (w 0x12e09c8078804f 0x14645c81a711e1 0x12e09c804b0161 0x64c0d781590391) (w 0x28ec0598439070e 0x2212036c309091e 0x7240d74083834e 0x174c036408798ea)) (q (w 0x1fcc013803d0002 0x20c44340278096 0x116444a404b90fa 0x20e185833080db) (w 0x6204dc02701c1 0x343f8409d873a 0x2a60fb803c814b 0x9e013809b0175))) (q (q (w 0x56438583590109 0x6340228233037a 0xa8c43c86df05b6 0x1164e88333065a) (w 0x1143fb81e71001 0xcd41958001007a 0x1240124085804e 0x401e854f0026)) (q (w 0xe8401a80328027 0x254319869d1686 0x400e8013010a 0x4e01383350656) (w 0x2ebc16583d50115 0x961328193035e 0x31da019c10518a9 0x6f401580330616))))) (q (q (q (q (w 0x19b201ac6df031a 0x1262478baf04b2 0x1dac082877106b2 0x1fd2042c65d091e) (w 0x6f40c187f70ef2 0x214185866d040e 0x123c3b58335006a 0xccc00980250cba)) (q (w 0x42e98027065a 0x1c6c64035807a 0x4fc28580b50386 0x10ec5d7866d16f6) (w 0xd6436486bd091e 0x1974247876b020a 0x9424780350106 0x9c19683330026))) (q (q (w 0x1e01e80010ba6 0x1fdc2de807f0fd9 0x2d404982b10306 0xf541ba87310da2) (w 0x19b409f85f90062 0xc2c640882f175e 0x1c2a78555010a 0x174c009848f004a)) (q (w 0xcb419a803d0002 0x112003c0270666 0x6ac01940138a9e 0xce199832d0e0e) (w 0x238409f83510f99 0xac009803302a2 0x153c36f818d037a 0x22400181b311ca)))) (q (q (q (w 0xcac00085d30d02 0x4e0038027007a 0x9c00383350149 0x238c3bc88e08057) (w 0x24c15880fb0306 0xdd439886d1016a 0x17e401883d50eaa 0x2ebc5c5866d027e)) (q (w 0x2141858c81105e 0x1dac015854f0aaa 0x4c32e848f004a 0x174c1968333000e) (w 0x1e013803d0002 0x4e4178031175d 0x1e0038a6b004d 0x22e447881a70161))) (q (q (w 0x153c2aa88f3004f 0x1a015c001007a 0x1c00d896708ae 0x3342af8066800f) (w 0x108c35085bd05c6 0x184432a809c8067 0x1a5441c8a970c02 0x7431984d700d6)) (q (w 0x404b86a1007a 0xcc45b40358a8a 0x742a78035047a 0xb2019c001007a) (w 0x27c11a402d8272 0xa8c43c89e7015a 0xd632e848f0ed6 0x1163bc82c3030d))))))) (q (q (q (q (q (q (w 0x5600a869d11f9 0x115c033c00d009d 0x19e033800d12ce 0x15542a2836703d1) (w 0x19c2a7847280ff 0x1d44634083807a 0x180c03e4085834e 0x21444a890916d2)) (q (w 0x15542a28001003a 0x240364097807a 0x20c028809700fe 0x15542a780010096) (w 0xd7a028c03d00ce 0x15540038001021a 0x144069803d00ce 0x1b6022888480a3))) (q (q (w 0x1cac00081a70fd9 0x282c045407f807a 0xab410f85f919ee 0x1de4161818302ee) (w 0xf2045c2a30ba6 0xc2c045409b8e56 0x60c0d98b79091e 0x1fc04d877901ee)) (q (w 0xd7c09c82f70152 0xac2aa80070002 0x1e028803d00ce 0x153c11e8455152d) (w 0xae0038067007a 0x1b445b80570331 0xac2de806b02d6 0xf42aa8545003a)))) (q (q (q (w 0x6c01980010d42 0x2382028c00700ce 0xac0358045808a 0x6c01980510546) (w 0x19c2a28555000e 0x1e000803d003a 0x122015ca010059 0x2d44359877106ba)) (q (w 0xdc404c402d891e 0x271c43085fb04ce 0x64c070403382be 0x90c0068197005a) (w 0xd7401940498496 0xd411180248067 0x123c5a689d1015a 0x2d34121802c804b))) (q (q (w 0xac004402d891e 0x40d38075111e 0x1f2004c00d0106 0x3140d9802b8c42) (w 0x400e85590012 0x2e5c06f40098106 0x1a741d083990032 0x42de80070482)) (q (w 0x6401989088033 0x174c00480831402 0x1c01e82430002 0x16f4318801d0146) (w 0x22da004c0010106 0x4fc148808103b6 0xc0d987ab0efe 0x741298009018a))))) (q (q (q (q (w 0x148c0038241007a 0x3400080830b7a 0x26000803d002a 0x79c048832b00b1) (w 0x25400cc5bd0c62 0x20c0038001003a 0x344e1803d0012 0x26000803d002a)) (q (w 0x42e980490079 0x53a00ac009000e 0x20bc00980b50126 0x1c2c365835b027e) (w 0x19743b5824316a2 0x54012848f169a 0x1c00085d3007a 0x344b240098012))) (q (q (w 0x25c02540098012 0xf42aa85230002 0x6cc01588e08027 0x400e80131102) (w 0x4e01e85550a8a 0x7404280191211 0x148c0228002802b 0x22400982a3002a)) (q (w 0x242aa80830002 0xb2001c03d000e 0xc32e848f0ed6 0x242aa80010ba6) (w 0x1554013803d000e 0x401e80830012 0x233452e800180e2 0x600089610002)))) (q (q (q (w 0x116c1b1400388a6 0x2600e8314800f 0x14ea009c01d04a1 0x5627d8141019e) (w 0x7a00cc1010045 0x35c0a082c5014e 0x21a00ec1010c72 0x60405984390326)) (q (w 0x117c47d401f891e 0xe34044402382c6 0x1c475802311b2 0x8e23380b0800f) (w 0x244200ac6390029 0x4a41724025849a 0xc041338b1b0686 0xc40140278c82))) (q (q (w 0xc47f402b8fe2 0xfc447402d91be 0xc140838c288067 0xcdc0e689fa806b) (w 0x233c021887e807b 0x60c25c8b16808b 0x12619b89fb058e 0x22dc025c0891169)) (q (w 0x15e0dd812c80a3 0x8fa02cc07311c9 0x446e40678002 0x3ac1c9804880d7) (w 0x740748cda8093 0x1c64b380b080db 0x3032039c00b042d 0x28a406d40758c82)))))) (q (q (q (q (q (w 0x1e4058407d8016 0x25ac22f800480f3 0x3b409a803880ff 0xf3403787ef0276) (w 0x235c1758101003a 0x6c221863d00fe 0x7623a896b000a 0x1cc01cc1130365)) (q (w 0x6ec4b5844300e7 0x1d401c401d803a 0x1fc467896b0886 0x25ac002801b003a) (w 0x117c035401d88ea 0x1423a801b003a 0x179c0b9401d92d6 0x10c007840700a6))) (q (q (w 0x40431c8141002a 0x3e02d84fb019e 0xe600a840700d9 0xe40078c530339) (w 0x4040a08015080e 0x33c27f82eb008a 0x2372007c4750002 0x1fc007800100e6)) (q (w 0x1423a801b003a 0x8f2007c96b0886 0x3c002844308be 0xaa007c47512d6) (w 0x292400740158272 0x3a00ec4610a46 0xae01580398272 0x11d40008a651191)))) (q (q (q (w 0x10c03e88ee8087 0x74291800f0002 0x10e00e805108ea 0x994000801f11b9) (w 0x7e005821708ea 0x23bc006836715c5 0x85c23a800111ba 0x7e005801f0ba6)) (q (w 0x39c01e822906f9 0xcec46580e300ca 0xe419b8035138a 0x7c0d98059047e) (w 0x148c007804301d6 0x11d4132801d0002 0x7c221802a803f 0x2922015c4750a46))) (q (q (w 0x148c007801f0092 0xfbc43f401f8056 0x12fc00e801f0032 0x28c200cc523001e) (w 0x74291800f0002 0x640d9401f88ea 0x6cc03e801f003a 0x4b400f801d0a46)) (q (w 0x6600e8523001e 0x17415a80290891 0x6cc00ec4bf0016 0xb7443f89df1112) (w 0x3c0578018803f 0x154346400f8a46 0xd9c0db40199446 0x3404480b10a8a))))) (q (q (q (q (w 0x6ec00888dd044e 0x277a014c475001e 0x8143f7401d803a 0x19040dd83090272) (w 0x6c06440298052 0x6ec23a80290162 0xae0dd805f0053 0x11940dd80290095)) (q (w 0xa40d9802b04da 0x49438840298376 0x2c19e8155004e 0x81403840278c82) (w 0x23bc32088cb0612 0x11d400781bb0022 0x6ec02f400f8052 0x11940284011801e))) (q (q (w 0x6ec014801111be 0x9c496400f801e 0xc2433483d9067a 0x25aa008c641146e) (w 0xb2013c00f0886 0x2bc007402988ae 0x2924014400f804e 0x55c09e402788b2)) (q (w 0x3c286828b049a 0x232c23a8001047e 0xa605b81b3016e 0xae05b81bb1195) (w 0x23b4015843500c1 0x270a015c969016e 0x117c0274035816e 0x28400887f08073)))) (q (q (q (w 0x89c472802b0612 0x11d401c8001009e 0x2dc0304011816e 0x4400681bb11b6) (w 0x344b0402b88ea 0xbec01584750022 0x340dd800111ba 0x277a008c4750022)) (q (w 0x352015c5390712 0x5e44f3893b03f6 0x27441a480ab06f6 0x232c014802f027a) (w 0x1642ab800b11d2 0x19c008854f004a 0x3c05b81bb0366 0x942a285b708ea))) (q (q (w 0x19c00780110a9e 0x11d405b81bb0366 0xa423280b08053 0x232a014c0b70066) (w 0xe6008854506ce 0x7a01ec0b70376 0x2dc0dd800f0592 0x15141598029007a)) (q (w 0x11d40dd80010022 0xb24113401f8052 0xa400f80b105d6 0x6ec000800f016e) (w 0x694058401f88ea 0x6c04786411416 0x22dc45a88bf1192 0x442a7855700a2)))))))) (q (q (q (q (q (q (w 0x11d40dd8001001e 0x123c05c4029816e 0x8402380b1017a 0x221400d89d10366) (w 0x240c01d88e11216 0x442aa801f119e 0x11d40dd8001001e 0x15a00fc029016e)) (q (w 0xf6c33e4021816e 0xa14109827b0ca2 0xe441bd817916e2 0x6fc4a4802f027a) (w 0x18842aa85570112 0x18e40dd81b3017e 0xa400f84fb072a 0x3c2a780b7004a))) (q (q (w 0x96008854508ea 0x6cc012802112d5 0xe4010c1bb016e 0xaa012c0b70376) (w 0x1f7c27d86390b4e 0x153c2a288dd11a2 0x3c010801f0022 0x9423a81bb0002)) (q (w 0x84008854506ce 0x2c423280288043 0x2c2010c0b70042 0x242c0d9801b003a) (w 0x233c481803b11c2 0x400f82a30042 0x2dc00885550376 0x5c007c475001e)))) (q (q (q (w 0x5e69981f28023 0x3fa00ec00f02dd 0x1f7200fc19b00de 0x6ec52e402181b2) (w 0x1a407e8008804b 0x4f4299801f063a 0x5d417f83450182 0x29942734009801e)) (q (w 0x7c01088dc803f 0xdc00480950242 0x40ba80c1003a 0x2600780350376) (w 0x2d1400ec33b00c5 0x153c00e4021866e 0x6cc19b85650042 0x1440dd844314ca))) (q (q (w 0x7622181bb14ca 0x9c4320808f03e9 0x7443f8033007e 0x174c22181bb09fe) (w 0x3ec10d816c803b 0x112c1858c79126e 0x19943368cf714fe 0xebc15a857f0062)) (q (w 0x10e42a7836f1226 0xa0404a800d027e 0x19c46e88911236 0x21e417f8009003a) (w 0xd40dd80010886 0x6545304009801e 0x110c0dd81b30112 0x76007816f02ea))))) (q (q (q (q (w 0x24ac009812f03a5 0x31400f80d100ee 0x6ec00e8a6510fa 0x3c0b781750886) (w 0xeec03d89128027 0x4c46e89210502 0x4e00781bb0002 0x18c010855b00a1)) (q (w 0x6cc0df826f0aae 0x12fc22181bb14ca 0x21fc1dc888a803b 0x23741dc8920803f) (w 0x24009801f003a 0x58c0dd8001006a 0x3c026400992a2 0x4e004896a801f))) (q (q (w 0x255a00ec00900f1 0x119c446401f8012 0x110c009402185d6 0xa409988ca8053) (w 0x6c009402b8376 0x4e00f801d0056 0x23ea00ec06b11b1 0x4477401f805a)) (q (w 0x6c47f402b91d6 0x744aa802d8002 0x422b88ee805f 0x2400f80130376) (w 0x115c00f40318026 0x4c01888eb0012 0x16002801e8063 0x24009802f0061)))) (q (q (q (w 0x7e22d80138376 0x7c00980090045 0x6ec01480208027 0x4400980091106) (w 0x4e400887e68013 0x12fc19b80188027 0x29940274019809e 0xcdc06b833a803f)) (q (w 0x640dd804f11a2 0x2540df804f0112 0x660278a65009e 0x8600480111109) (w 0x21f2009c0190025 0x22401240198022 0x29941de4023809e 0x96011804f0022))) (q (q (w 0x4444285550189 0x24027844314ca 0x4c011802502c6 0x4a012c4630027) (w 0x5f400c402988d2 0x4c0278029129a 0x7c0114013804a 0x2c8c0a980408033)) (q (w 0x190425f85510b5a 0x24b2005c5810016 0x840058681011a 0x4c0278019097e) (w 0x32005c0790046 0x115c00540138aa2 0x6600584e100e2 0x64005801b12c1)))))) (q (q (q (q (w 0x119c0054007800e 0x115c0154007800e 0x6622f80048017 0x6e22f8a4f0009) (w 0x23ba00ac0150009 0x7aa00fc007004e 0xdcc0074021800e 0xa0409f808f0872)) (q (w 0x242c21a802d0026 0x7c0108009000e 0x3e00388791122 0x3c000845f0029) (w 0x11840004013800e 0x4c69987ed001e 0x1c00780010032 0x1c00780010036))) (q (q (w 0x3c3268163001f 0x2544008800f118a 0x1c4a6801c801f 0xc22888c48027) (w 0x8400980170756 0x145278007000a 0x2584008894f000e 0x140038a308007)) (q (w 0x340054005800e 0x1c492890b0aaa 0x240dd8003001e 0x40b34003800a) (w 0x7fa002c1bb0006 0x1400181bb0002 0xe0f284690003 0x184670001)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h36 h41 h44 h58 h59 h64 h76 h79 h108 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3979 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R u121 Z2931 121)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4055,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1294,Z2325,Z3211⟩,⟨⟨Z650,Z4141,Z650,Z650⟩,Z1507,Z2547,Z3503⟩,⟨Z932,Z1758,Z2764,Z3822⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1130 21),Z2051,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z443 65),Z4086,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1340,Z2359,Z3298⟩,⟨⟨Z722,Z4164,Z722,Z722⟩,Z1545,Z2593,Z3610⟩,⟨Z970,Z1845,Z2797,Z3901⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4015,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2168,(R u57 Z3106 57)⟩,⟨⟨(R u76 Z496 76),(R Z4109 u36 36),(R u76 Z496 76),(R u76 Z496 76)⟩,Z1389,Z2389,Z3353⟩,⟨(R u32 (R u16 Z797 16) 32),Z1566,Z2645,Z3663⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1891 101),Z2839,Z3943⟩⟩,⟨⟨⟨Z141,Z4037,Z141,Z141⟩,Z1227,(R u108 (R u76 Z2264 76) 108),Z3168⟩,⟨⟨(R Z533 u12 12),Z4125,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u21 Z1461 21),Z2435,Z3445⟩,⟨Z899,(R u37 (R u1 Z1666 1) 37),Z2680,Z3755⟩,⟨(R u21 Z1049 21),(R u101 Z1934 101),Z2887,(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3983,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1085 21),(R u101 Z1998 101),(R u121 Z2935 121)⟩,⟨⟨(R Z376 u136 136),Z4059,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2335,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4146,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u32 Z1513 32),Z2557,Z3519⟩,⟨Z943,Z1765,Z2770,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4002,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1142 21),(R u121 Z2096 121),(R u121 Z2981 121)⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,Z1355,Z2369,Z3317⟩,⟨(R u16 Z728 16),(R Z1550 u96 96),Z2606,Z3633⟩,⟨Z980,Z1867,Z2811,Z3907⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4020,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1191 32),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z500 76),(R Z4113 u36 36),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1393,Z2398,Z3412⟩,⟨(R u21 (R u1 Z842 1) 21),Z1572,Z2651,Z3670⟩,⟨Z1019,(R u101 (R Z1904 u69 69) 101),Z2849,(R Z3949 u36 36)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4041,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 Z1245 57),(R u108 (R u76 Z2269 76) 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u76 Z546 76),Z4129,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1481 85),(R u16 Z2450 16),Z3471⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),Z2687,Z3767⟩,⟨(R u21 Z1057 21),(R u101 Z1939 101),Z2905,(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),Z2025,(R u121 Z2939 121)⟩,⟨⟨Z406,Z4064,Z406,Z406⟩,Z1325,Z2342,Z3258⟩,⟨⟨Z681,Z4152,Z681,Z681⟩,Z1518,(R (R Z2565 u58 58) u178 178),Z3525⟩,⟨Z954,Z1797,Z2778,Z3870⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4007,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1157 85),(R u121 Z2109 121),(R u121 Z3036 121)⟩,⟨⟨Z478,Z4101,Z478,Z478⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2375,Z3322⟩,⟨(R u32 (R u16 Z780 16) 32),(R u32 Z1557 32),(R (R Z2616 u59 59) u179 179),Z3641⟩,⟨Z985,(R u37 Z1878 37),Z2823,Z3911⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4025,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1197 32),(R u108 Z2251 108),(R u121 Z3137 121)⟩,⟨⟨Z505,Z4117,Z505,Z505⟩,(R u76 Z1428 76),Z2402,Z3420⟩,⟨(R u85 (R u65 Z868 65) 85),Z1597,Z2658,Z3743⟩,⟨Z1038,(R u37 Z1908 37),Z2856,Z3953⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4046,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1256,(R u37 Z2285 37),Z3199⟩,⟨⟨(R Z564 u79 79),Z4133,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u85 Z1490 85),(R u108 Z2473 108),Z3489⟩,⟨Z922,Z1729,(R u37 (R u21 Z2716 21) 37),Z3810⟩,⟨(R u85 Z1062 85),(R u37 Z1960 37),Z2909,(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3994 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1111 85),Z2043,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z420 1),Z4082,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1336,Z2347,Z3262⟩,⟨⟨Z707,Z4158,Z707,Z707⟩,Z1533,Z2589,Z3599⟩,⟨Z962,Z1810,Z2793,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4011,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z488 76),(R Z4105 u36 36),(R u76 Z488 76),(R u76 Z488 76)⟩,Z1376,Z2382,Z3327⟩,⟨(R u32 (R u16 Z787 16) 32),(R u32 Z1561 32),Z2641,Z3647⟩,⟨Z1002,(R u37 Z1885 37),Z2830,Z3917⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,(R u108 (R u76 Z2258 76) 108),(R u121 Z3150 121)⟩,⟨⟨Z528,Z4121,Z528,Z528⟩,(R u21 Z1449 21),Z2416,Z3428⟩,⟨Z894,(R u32 (R u16 Z1609 16) 32),Z2674,Z3749⟩,⟨(R u21 Z1044 21),(R u37 Z1913 37),(R (R Z2880 u64 64) u184 184),Z3958⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4051,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u121 Z1274 121),(R u101 Z2310 101),Z3207⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4137,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,(R u32 Z1501 32),Z2511,Z3496⟩,⟨Z926,Z1752,(R u101 (R u85 Z2742 85) 101),Z3817⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),(R u57 Z2925 57),(R Z3975 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3980 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1081 21),(R u101 Z1987 101),(R u121 Z2932 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4056,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1296,Z2329,Z3227⟩,⟨⟨Z651,Z4142,Z651,Z651⟩,Z1510,Z2548,Z3505⟩,⟨Z936,Z1760,Z2766,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3999,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1131 21),Z2054,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z447 65),Z4088,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1341,Z2361,Z3304⟩,⟨⟨(R Z723 u80 80),Z4165,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1546,Z2594,Z3612⟩,⟨Z971,(R u108 Z1846 108),Z2802,Z3902⟩⟩,⟨⟨⟨Z87,Z4016,Z87,Z87⟩,(R u32 Z1187 32),Z2170,(R u57 Z3111 57)⟩,⟨⟨(R u76 Z497 76),(R Z4110 u36 36),(R u76 Z497 76),(R u76 Z497 76)⟩,Z1390,Z2392,Z3357⟩,⟨(R u16 (R Z799 u12 12) 16),Z1569,Z2646,Z3665⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1894 101),Z2840,Z3944⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4038 u36 36),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1235,(R u108 (R u76 Z2265 76) 108),Z3178⟩,⟨⟨(R Z534 u12 12),Z4126,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u21 Z1462 21),Z2437,Z3449⟩,⟨Z901,(R u37 (R u1 Z1672 1) 37),Z2683,Z3756⟩,⟨(R u21 Z1050 21),(R u101 Z1936 101),Z2888,(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3984,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1102 u150 150),Z2009,(R u121 Z2936 121)⟩,⟨⟨(R Z400 u80 80),Z4061,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2336,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨Z671,Z4147,Z671,Z671⟩,(R u32 Z1515 32),Z2560,Z3521⟩,⟨Z944,Z1782,Z2771,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4003,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),(R u121 Z2100 121),(R u121 Z2982 121)⟩,⟨⟨Z466,Z4096,Z466,Z466⟩,Z1358,Z2370,Z3318⟩,⟨(R u16 Z730 16),Z1553,Z2610,Z3635⟩,⟨Z981,(R u37 Z1873 37),Z2813,Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4021,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1193 32),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨⟨(R u76 Z501 76),Z4114,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1422,Z2399,Z3415⟩,⟨(R u21 (R u1 Z847 1) 21),Z1573,Z2652,Z3689⟩,⟨Z1020,Z1905,Z2850,Z3950⟩⟩,⟨⟨⟨Z177,Z4042,Z177,Z177⟩,(R u57 Z1248 57),(R u108 Z2270 108),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R u76 Z547 76),Z4130,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1482 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3473⟩,⟨Z907,(R u101 (R u65 Z1703 65) 101),Z2689,Z3769⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),Z2906,(R Z3968 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R Z2033 u36 36),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z408 1),(R Z4079 u36 36),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1328,Z2343,Z3259⟩,⟨⟨(R u16 Z683 16),Z4153,(R u16 Z683 16),(R u16 Z683 16)⟩,Z1520,(R (R Z2566 u58 58) u178 178),Z3557⟩,⟨Z956,Z1799,Z2790,Z3871⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1158 85),Z2112,(R u121 Z3037 121)⟩,⟨⟨Z479,Z4102,Z479,Z479⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2376,Z3323⟩,⟨(R u16 Z781 16),(R u32 Z1558 32),(R (R Z2618 u59 59) u179 179),Z3642⟩,⟨Z988,(R u37 Z1879 37),Z2824,Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1199 32),(R u108 (R u76 Z2253 76) 108),(R u121 Z3138 121)⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,(R u76 Z1434 76),Z2406,Z3424⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1600 u79 79) u96 96),Z2660,Z3745⟩,⟨Z1039,(R u37 Z1910 37),Z2859,Z3954⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4047,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u121 Z1265 121),(R u37 Z2290 37),Z3204⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4134,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R u85 Z1493 85),(R Z2485 u80 80),Z3491⟩,⟨Z923,Z1732,(R u37 (R u21 Z2719 21) 37),Z3811⟩,⟨(R u85 Z1064 85),(R u37 Z1961 37),Z2910,(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1112 85),Z2045,(R u121 Z2945 121)⟩,⟨⟨(R (R Z429 u41 41) u137 137),Z4083,(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,Z1337,Z2348,Z3263⟩,⟨⟨(R Z718 u80 80),Z4160,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1536,Z2590,Z3603⟩,⟨Z967,Z1811,Z2794,Z3898⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨⟨(R u76 Z489 76),(R Z4106 u36 36),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1384,Z2383,Z3328⟩,⟨(R u32 (R u16 Z791 16) 32),(R u32 Z1562 32),Z2642,Z3649⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),Z2832,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4032,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,(R u108 (R u76 Z2259 76) 108),Z3155⟩,⟨⟨Z530,Z4122,Z530,Z530⟩,(R u21 Z1452 21),Z2420,Z3430⟩,⟨Z896,(R u32 (R u16 Z1614 16) 32),Z2676,Z3752⟩,⟨(R u21 Z1045 21),(R u37 Z1914 37),(R (R Z2881 u64 64) u184 184),Z3959⟩⟩,⟨⟨⟨Z284,Z4052,Z284,Z284⟩,(R u121 Z1277 121),(R u101 Z2311 101),Z3208⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4138,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,(R u32 Z1503 32),(R u121 Z2516 121),Z3498⟩,⟨Z927,Z1754,(R u101 (R u85 Z2745 85) 101),Z3818⟩,⟨Z1076,(R u37 Z1972 37),(R u57 Z2927 57),(R Z3976 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3981,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1082 21),(R u101 Z1995 101),(R u121 Z2933 121)⟩,⟨⟨(R u16 Z370 16),Z4057,(R u16 Z370 16),(R u16 Z370 16)⟩,Z1305,Z2330,Z3231⟩,⟨⟨Z654,Z4143,Z654,Z654⟩,(R u32 Z1511 32),Z2551,Z3506⟩,⟨Z941,Z1761,Z2767,Z3824⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4000,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1133 21),Z2056,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z450 65),Z4090,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1352,Z2365,(R Z3313 u96 96)⟩,⟨⟨(R u16 Z725 16),Z4166,(R u16 Z725 16),(R u16 Z725 16)⟩,(R Z1547 u96 96),Z2600,Z3613⟩,⟨Z972,(R u108 Z1852 108),Z2803,Z3905⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4017,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1188,Z2188,(R u57 Z3112 57)⟩,⟨⟨(R u76 Z498 76),(R Z4111 u36 36),(R u76 Z498 76),(R u76 Z498 76)⟩,Z1391,Z2394,Z3359⟩,⟨Z830,Z1570,Z2647,Z3666⟩,⟨Z1016,(R u101 Z1895 101),Z2841,Z3945⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4039,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u57 Z1239 57),(R u108 (R u76 Z2267 76) 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u76 Z541 76),Z4127,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1470 u157 157),(R u16 Z2439 16),Z3469⟩,⟨Z903,(R u37 (R u1 Z1678 1) 37),Z2685,Z3757⟩,⟨(R u21 Z1052 21),(R u101 Z1937 101),Z2889,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3985,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1103 85),Z2011,(R u121 Z2937 121)⟩,⟨⟨(R Z403 u80 80),Z4062,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2340,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u16 Z672 16),Z4148,(R u16 Z672 16),(R u16 Z672 16)⟩,(R u32 Z1516 32),(R (R Z2562 u58 58) u178 178),Z3522⟩,⟨Z945,Z1785,Z2776,Z3867⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4004,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1154 u151 151),(R u121 Z2102 121),Z2998⟩,⟨⟨Z469,Z4098,Z469,Z469⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2371,Z3319⟩,⟨(R u16 Z731 16),(R u32 Z1554 32),Z2613,Z3637⟩,⟨Z982,(R u37 Z1875 37),Z2814,Z3909⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4022 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1194,Z2214,Z3129⟩,⟨⟨Z502,Z4115,Z502,Z502⟩,(R u76 Z1423 76),Z2400,Z3417⟩,⟨(R u21 (R u1 Z849 1) 21),Z1579,Z2654,Z3696⟩,⟨Z1036,(R u37 Z1906 37),Z2851,Z3951⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4043,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1251 57),(R u37 Z2278 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u76 Z548 76),Z4131,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1487 85),(R u108 Z2462 108),Z3475⟩,⟨Z908,(R u101 (R u65 Z1704 65) 101),Z2692,Z3773⟩,⟨(R u85 Z1060 85),Z1958,Z2907,(R (R Z3969 u36 36) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R Z2034 u36 36),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z414 1),(R Z4080 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1331,Z2345,Z3260⟩,⟨⟨(R u16 Z684 16),Z4154,(R u16 Z684 16),(R u16 Z684 16)⟩,Z1525,(R (R Z2567 u58 58) u178 178),Z3559⟩,⟨Z957,Z1801,Z2791,Z3872⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4009,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),Z2117,(R u121 Z3038 121)⟩,⟨⟨(R Z480 u12 12),(R Z4103 u36 36),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1372,Z2377,Z3325⟩,⟨(R u32 (R u16 Z785 16) 32),(R u32 Z1559 32),(R (R Z2619 u59 59) u179 179),Z3644⟩,⟨Z989,(R u37 Z1880 37),Z2827,Z3915⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4027,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1200 32),(R u108 Z2254 108),(R u121 Z3143 121)⟩,⟨⟨Z524,Z4119,Z524,Z524⟩,(R u76 Z1436 76),Z2411,Z3425⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1603 u79 79) u96 96),Z2662,Z3746⟩,⟨Z1040,(R u37 Z1911 37),Z2863,Z3955⟩⟩,⟨⟨⟨Z186,Z4048,Z186,Z186⟩,(R u121 Z1268 121),(R (R Z2299 u41 41) u173 173),Z3205⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4135,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1496,Z2488,Z3493⟩,⟨Z924,(R Z1735 u36 36),(R u37 (R u21 Z2720 21) 37),Z3813⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),Z2911,(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1128,Z2048,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z434 65),Z4084,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1338,Z2353,Z3292⟩,⟨⟨(R Z720 u80 80),Z4161,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1543,Z2591,Z3606⟩,⟨Z968,Z1813,Z2795,Z3899⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4013,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3052⟩,⟨⟨Z491,(R Z4107 u36 36),Z491,Z491⟩,Z1387,Z2387,Z3351⟩,⟨(R u16 Z792 16),(R u32 Z1563 32),Z2643,Z3651⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1889 101),Z2837,Z3941⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4033,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1220,(R u108 Z2260 108),Z3158⟩,⟨⟨Z531,Z4123,Z531,Z531⟩,(R u21 Z1456 21),Z2425,Z3441⟩,⟨Z897,(R u32 (R u16 Z1620 16) 32),Z2677,Z3753⟩,⟨(R u21 Z1046 21),(R u101 Z1932 101),(R (R Z2884 u64 64) u184 184),Z3960⟩⟩,⟨⟨⟨Z287,(R Z4053 u36 36),Z287,Z287⟩,(R u121 Z1280 121),(R u101 Z2313 101),Z3209⟩,⟨⟨(R Z640 u5 5),Z4139,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u32 Z1504 32),Z2537,Z3500⟩,⟨Z929,Z1755,(R u101 (R u85 Z2746 85) 101),Z3820⟩,⟨(R u21 Z1077 21),(R u37 Z1973 37),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),(R Z3977 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R u121 Z2934 121)⟩,⟨⟨(R u16 Z371 16),Z4058,(R u16 Z371 16),(R u16 Z371 16)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2332,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4144,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u32 Z1512 32),Z2553,Z3517⟩,⟨Z942,Z1763,Z2768,Z3825⟩⟩,⟨⟨⟨Z35,Z4001,Z35,Z35⟩,(R u21 Z1140 21),Z2057,(R u121 Z2980 121)⟩,⟨⟨Z455,Z4091,Z455,Z455⟩,Z1353,Z2367,(R Z3316 u96 96)⟩,⟨⟨(R u16 Z727 16),Z4167,(R u16 Z727 16),(R u16 Z727 16)⟩,(R Z1548 u96 96),Z2604,Z3632⟩,⟨Z979,(R u108 Z1859 108),Z2806,(R Z3906 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4018,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1190 32),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z499 76),(R Z4112 u36 36),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1392,Z2395,Z3375⟩,⟨(R u21 (R u1 Z836 1) 21),Z1571,Z2649,Z3668⟩,⟨Z1018,(R u101 Z1898 101),Z2842,Z3948⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4040,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u57 Z1242 57),(R u108 (R u76 Z2268 76) 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u76 Z542 76),Z4128,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u85 Z1475 85),(R u16 Z2444 16),Z3470⟩,⟨Z904,(R u101 (R u65 Z1692 65) 101),Z2686,Z3765⟩,⟨(R u21 Z1053 21),(R u101 Z1938 101),Z2899,(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3986,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1104 85),Z2019,(R u121 Z2938 121)⟩,⟨⟨(R Z404 u80 80),Z4063,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1316,Z2341,Z3252⟩,⟨⟨Z677,Z4150,Z677,Z677⟩,Z1517,(R (R Z2563 u58 58) u178 178),Z3524⟩,⟨Z946,(R Z1788 u36 36),Z2777,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1156 85),(R u121 Z2106 121),(R u121 Z3029 121)⟩,⟨⟨Z477,Z4100,Z477,Z477⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2372,Z3321⟩,⟨(R u16 Z734 16),(R u32 Z1556 32),(R (R Z2615 u59 59) u179 179),Z3639⟩,⟨Z983,(R u37 Z1876 37),Z2815,Z3910⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4024,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1195,Z2222,(R u121 Z3132 121)⟩,⟨⟨Z504,Z4116,Z504,Z504⟩,Z1424,Z2401,Z3418⟩,⟨(R u85 (R u65 Z862 65) 85),Z1592,Z2656,Z3742⟩,⟨Z1037,(R u37 Z1907 37),Z2855,Z3952⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4044,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u57 Z1254 57),(R u37 Z2284 37),Z3193⟩,⟨⟨Z554,Z4132,Z554,Z554⟩,(R u85 Z1488 85),(R u108 Z2472 108),Z3488⟩,⟨Z920,Z1712,(R u37 (R u21 Z2710 21) 37),Z3774⟩,⟨(R u85 Z1061 85),(R u37 Z1959 37),Z2908,(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3993 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),Z2042,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z417 1),Z4081,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1335,Z2346,Z3261⟩,⟨⟨(R u16 Z687 16),Z4155,(R u16 Z687 16),(R u16 Z687 16)⟩,Z1532,Z2588,Z3560⟩,⟨Z959,Z1808,Z2792,Z3896⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4010,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),Z2135,(R u121 Z3039 121)⟩,⟨⟨(R u76 Z486 76),(R Z4104 u36 36),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1375,Z2380,Z3326⟩,⟨(R u16 Z786 16),(R u32 Z1560 32),Z2639,Z3645⟩,⟨Z990,(R u37 Z1882 37),Z2829,Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1202 32),(R u108 (R u76 Z2256 76) 108),(R u121 Z3144 121)⟩,⟨⟨Z525,Z4120,Z525,Z525⟩,(R Z1442 u96 96),Z2414,Z3427⟩,⟨Z883,(R u32 Z1608 32),Z2665,Z3747⟩,⟨Z1041,(R u37 Z1912 37),Z2872,Z3957⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4049,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u121 Z1271 121),(R u101 Z2304 101),Z3206⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4136,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,Z1500,(R u57 Z2490 57),Z3495⟩,⟨Z925,Z1750,(R u101 (R u85 Z2736 85) 101),Z3816⟩,⟨(R u85 Z1069 85),(R u37 Z1970 37),(R u57 Z2923 57),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3997,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1129,Z2049,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z441 65),Z4085,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1339,Z2358,Z3293⟩,⟨⟨(R Z721 u80 80),Z4163,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1544,Z2592,Z3608⟩,⟨Z969,Z1815,Z2796,Z3900⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4014,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),Z2152,Z3105⟩,⟨⟨Z495,(R Z4108 u36 36),Z495,Z495⟩,Z1388,Z2388,Z3352⟩,⟨(R u32 (R u16 Z793 16) 32),Z1565,Z2644,Z3661⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1890 101),Z2838,Z3942⟩⟩,⟨⟨⟨Z139,Z4034,Z139,Z139⟩,Z1221,(R u108 (R u76 Z2262 76) 108),Z3166⟩,⟨⟨Z532,Z4124,Z532,Z532⟩,(R u21 Z1458 21),(R Z2430 u79 79),Z3443⟩,⟨Z898,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2679,Z3754⟩,⟨(R u21 Z1048 21),(R u101 Z1933 101),(R (R Z2885 u64 64) u184 184),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4054,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1288,(R u101 Z2320 101),Z3210⟩,⟨⟨(R Z642 u5 5),Z4140,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1506,Z2541,Z3501⟩,⟨Z930,Z1757,Z2753,Z3821⟩,⟨(R u21 Z1078 21),(R u101 Z1985 101),(R u121 Z2930 121),(R Z3978 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
