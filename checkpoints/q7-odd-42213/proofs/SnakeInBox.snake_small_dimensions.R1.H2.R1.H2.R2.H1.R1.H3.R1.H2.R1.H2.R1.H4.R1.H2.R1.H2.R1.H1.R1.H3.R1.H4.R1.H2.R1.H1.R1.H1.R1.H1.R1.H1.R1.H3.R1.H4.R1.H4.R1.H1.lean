import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2693017 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 103915996946589) (lf 13429734148748914294828) (lf 138548129792016)) (node (lf 7748434236364146507923) (lf 14966972615) (lf 16980549845) (lf 7748434236364146507923)) (node (lf 123705863938193) (lf 136904298930391) (lf 3449251) (lf 123705863938193)) (node (lf 3288719401) (lf 6375989279) (lf 3342667) (lf 3288719401))) (node (node (lf 13221601413) (lf 117111747289221) (lf 7584210991) (lf 1376296)) (node (lf 117110136283283) (lf 1080987069898670284) (lf 8389615707) (lf 117110136283283)) (node (lf 6912548903) (lf 53332555817045) (lf 3424537) (lf 6912548903)) (node (lf 483379) (lf 141302345474209) (lf 3277149) (lf 483379))) (node (node (lf 13355901063) (lf 181425459019852) (lf 141303419363505) (lf 1753174)) (node (lf 5838659603) (lf 51132995624981) (lf 139105067180253) (lf 5838659603)) (node (lf 11342766245) (lf 105181121517887267174711324) (lf 3178801) (lf 11342766245)) (node (lf 12148056213) (lf 1099008066820260004) (lf 3309935) (lf 12148056213))) (node (node (lf 113810124972175) (lf 14832738501) (lf 2056439) (lf 126458199326806)) (node (lf 10478164998020038557708) (lf 1761367) (lf 141304224751857) (lf 10478164998020038557708)) (node (lf 12684992677) (lf 139103053717661) (lf 3408193) (lf 12684992677)) (node (lf 16845856923) (lf 7584145509) (lf 3391869) (lf 16845856923)))) (node (node (node (lf 9798992004) (lf 851282596235411612) (lf 139104396091597) (lf 117658213859356)) (node (lf 46732801122323) (lf 8781650092566125265038) (lf 16443416757) (lf 46732801122323)) (node (lf 10773348923201055662084) (lf 6376104027) (lf 3358983) (lf 10773348923201055662084)) (node (lf 7583703085) (lf 123710025162911) (lf 3342675) (lf 7583703085))) (node (node (lf 1105927) (lf 1630279) (lf 132507192058063) (lf 125355600674856)) (node (lf 117110136283269) (lf 6107603027) (lf 16980599003) (lf 117110136283269)) (node (lf 96218610196615) (lf 68725718605853) (lf 3359007) (lf 96218610196615)) (node (lf 12550824083) (lf 9445746397716005191840) (lf 3375457) (lf 12550824083))) (node (node (lf 1140924421) (lf 14631420108) (lf 9445818464107209818288) (lf 1966192)) (node (lf 118208171532423) (lf 1531270608053633044) (lf 139104127525053) (lf 118208171532423)) (node (lf 483375) (lf 123709890977949) (lf 3391797) (lf 483375)) (node (lf 170427658059798) (lf 1892455) (lf 3359091) (lf 170427658059798))) (node (node (lf 6493974569610265067656) (lf 1695823) (lf 2056419) (lf 125359358771296)) (node (lf 8117414155484147122316) (lf 1540282755446259734) (lf 141304157569248) (lf 8117414155484147122316)) (node (lf 15906218125) (lf 1826911) (lf 3547567) (lf 15906218125)) (node (lf 8389107771) (lf 7584145449) (lf 3539325) (lf 8389107771)))) (node (node (node (lf 4630585349) (lf 2621500) (lf 139104127590573) (lf 131951865233436)) (node (lf 3556941829) (lf 62128917192781) (lf 2039929) (lf 3556941829)) (node (lf 125906229502117) (lf 14832853203) (lf 3293453) (lf 125906229502117)) (node (lf 91882494582086001678942224) (lf 1008928926708908190) (lf 3473749) (lf 91882494582086001678942224))) (node (node (lf 2617368583) (lf 127008023109831) (lf 131957436039342) (lf 116560312827956)) (node (lf 188435) (lf 12470404365078758055954) (lf 2072701) (lf 188435)) (node (lf 95668787273862) (lf 68725987057741) (lf 3309863) (lf 95668787273862)) (node (lf 1387141674136125460) (lf 194620404039779) (lf 3490145) (lf 1387141674136125460))) (node (node (lf 92918464454791) (lf 7315529805) (lf 1007667) (lf 123159530176596)) (node (lf 153933104447496) (lf 121510599237829) (lf 9445872513899808129212) (lf 153933104447496)) (node (lf 1532079) (lf 123709890928845) (lf 3359031) (lf 1532079)) (node (lf 16644473000) (lf 127008828350631) (lf 3408249) (lf 16644473000))) (node (node (lf 1543675923) (lf 5436465167) (lf 1859763) (lf 138553766936676)) (node (lf 122606352326811) (lf 9076798002144061571270) (lf 3227907) (lf 122606352326811)) (node (lf 7449485359) (lf 53332690001999) (lf 3293509) (lf 7449485359)) (node (lf 4094009373) (lf 8120999977) (lf 3441023) (lf 4094009373)))) (node (node (node (lf 4630814725) (lf 55531042086981) (lf 1135037413527748780) (lf 117658348077086)) (node (lf 46732801122309) (lf 132506252353743) (lf 17249018073) (lf 46732801122309)) (node (lf 1026915284316102788) (lf 14698569883) (lf 3358995) (lf 1026915284316102788)) (node (lf 1080961229026328744) (lf 193520556818512) (lf 3408215) (lf 1080961229026328744))) (node (node (lf 11208302727) (lf 117661570228358) (lf 7584194641) (lf 131953475846196)) (node (lf 5838725143) (lf 14698602707) (lf 1711436585126035516) (lf 5838725143)) (node (lf 2751782921) (lf 68725718556701) (lf 3244331) (lf 2751782921)) (node (lf 12148170901) (lf 7315693605) (lf 3309933) (lf 12148170901))) (node (node (lf 9961593105863934074886) (lf 7315628109) (lf 2023669) (lf 136353669906516)) (node (lf 120407194837147) (lf 9003002018649834406036) (lf 25636585582) (lf 120407194837147)) (node (lf 7315267629) (lf 123709890863261) (lf 3522871) (lf 7315267629)) (node (lf 4094124083) (lf 1071983720075411622) (lf 3539321) (lf 4094124083))) (node (node (lf 12013707411) (lf 6375989263) (lf 16712114405) (lf 138555109113976)) (node (lf 8191210140077751713934) (lf 9076798002144061472918) (lf 3318163) (lf 8191210140077751713934)) (node (lf 12819226791) (lf 6376087639) (lf 3195211) (lf 12819226791)) (node (lf 95509714816837451367415836) (lf 68727060930637) (lf 92368640737296) (lf 95509714816837451367415836))))) (node (node (node (node (lf 1106053) (lf 139100905971885) (lf 139104396091621) (lf 92369446043676)) (node (lf 1220629) (lf 16040714439) (lf 16980549813) (lf 1220629)) (node (lf 1351717) (lf 136904298930389) (lf 3457285) (lf 1351717)) (node (lf 3288719377) (lf 105784551419033653416149022) (lf 3178833) (lf 3288719377))) (node (node (lf 11074183301) (lf 125908377182341) (lf 7449927759) (lf 116559507521576)) (node (lf 99516339626117) (lf 1080978823360118928) (lf 8389615675) (lf 99516339626117)) (node (lf 6912598055) (lf 68725987057755) (lf 3490073) (lf 6912598055)) (node (lf 417811) (lf 123709622460577) (lf 3293533) (lf 417811))) (node (node (lf 13356032135) (lf 1695949) (lf 1153054011731837136) (lf 1835104)) (node (lf 5838725143) (lf 46734814781461) (lf 139105067180221) (lf 5838725143)) (node (lf 11879653543) (lf 105181121531399715324264476) (lf 3309873) (lf 11879653543)) (node (lf 9002857884217955877012) (lf 1062975421309026468) (lf 3342703) (lf 9002857884217955877012))) (node (node (lf 927837191354310790) (lf 15906480325) (lf 2023651) (lf 131955757547606)) (node (lf 88521223397525) (lf 1540282755446358086) (lf 141304224751841) (lf 88521223397525)) (node (lf 11611185293) (lf 139103053652125) (lf 3440961) (lf 11611185293)) (node (lf 1548349) (lf 8121016421) (lf 3416479) (lf 1548349)))) (node (node (node (lf 1089541) (lf 12819316910) (lf 139104396091565) (lf 123155772080156)) (node (lf 1946329093) (lf 1712209) (lf 16712130791) (lf 1946329093)) (node (lf 125905692598437) (lf 6376087635) (lf 3383707) (lf 125905692598437)) (node (lf 3288670225) (lf 122610245099679) (lf 3375445) (lf 3288670225))) (node (node (lf 1543577607) (lf 56630687948871) (lf 132507192058031) (lf 131952670539816)) (node (lf 810733704834072708) (lf 5704933395) (lf 16980598971) (lf 810733704834072708)) (node (lf 127005338443943) (lf 53332555767885) (lf 3309861) (lf 127005338443943)) (node (lf 102266662445202) (lf 9445746397716005126304) (lf 3408225) (lf 102266662445202))) (node (node (lf 2751537157) (lf 1679437) (lf 1153054011731607728) (lf 2031736)) (node (lf 86871553228934) (lf 1531274456545656852) (lf 9445872513900345131228) (lf 86871553228934)) (node (lf 163831125229612) (lf 139103053766869) (lf 3424565) (lf 163831125229612)) (node (lf 20804059158) (lf 7449927719) (lf 3391859) (lf 20804059158))) (node (node (lf 7674566190327676371080) (lf 5436465223) (lf 2056403) (lf 126458870415456)) (node (lf 8117414157133615890572) (lf 119311441748167) (lf 3162371) (lf 8117414157133615890572)) (node (lf 8707709976289488437388) (lf 53332690034775) (lf 3178821) (lf 8707709976289488437388)) (node (lf 4094074925) (lf 8121016361) (lf 3359103) (lf 4094074925)))) (node (node (node (lf 1409392645) (lf 2621488) (lf 139104127393965) (lf 136349911810076)) (node (lf 5704425477) (lf 53331750395921) (lf 3080313) (lf 5704425477)) (node (lf 125906229436549) (lf 16846135515) (lf 3244303) (lf 125906229436549)) (node (lf 97318524493969) (lf 1843297) (lf 3490133) (lf 97318524493969))) (node (node (lf 4764917767) (lf 118211393151111) (lf 1974385) (lf 117659824472116)) (node (lf 5838659603) (lf 14430150867) (lf 1711436586065690716) (lf 5838659603)) (node (lf 1384489) (lf 53332555702301) (lf 3424553) (lf 1384489)) (node (lf 1387137825643986964) (lf 15504023779) (lf 3514795) (lf 1387137825643986964))) (node (node (lf 92918464454789) (lf 6241755205) (lf 811059) (lf 125358553464916)) (node (lf 18790662152) (lf 121510330671253) (lf 9335178535360133824700) (lf 18790662152)) (node (lf 12483674284) (lf 139103322218709) (lf 3408183) (lf 12483674284)) (node (lf 2031796) (lf 131407143297191) (lf 3424633) (lf 2031796))) (node (node (lf 5570224147) (lf 6375989319) (lf 1728691) (lf 131956831289446)) (node (lf 122606352326799) (lf 8191327264458147414166) (lf 3252619) (lf 122606352326799)) (node (lf 7449468967) (lf 6510338135) (lf 3227975) (lf 7449468967)) (node (lf 8389107757) (lf 8121098281) (lf 3506559) (lf 8389107757)))) (node (node (node (lf 78582687194285503361908741) (lf 55531042021381) (lf 1957999) (lf 123155906297886)) (node (lf 83418980840616371454885892) (lf 123709085573265) (lf 1153058410315284696) (lf 83418980840616371454885892)) (node (lf 1368103) (lf 16846119067) (lf 3277077) (lf 1368103)) (node (lf 1466419) (lf 193520556802128) (lf 3424599) (lf 1466419))) (node (node (lf 13355786375) (lf 126457663250566) (lf 13577312605488510795824) (lf 136351522422836)) (node (lf 188423) (lf 14430134419) (lf 141304224768237) (lf 188423)) (node (lf 26940786647049) (lf 68725718491165) (lf 3260715) (lf 26940786647049)) (node (lf 103915996995749) (lf 6778560549) (lf 3211631) (lf 103915996995749))) (node (node (lf 9961593105864873598982) (lf 14027432133) (lf 2056437) (lf 138552693194836)) (node (lf 102815008776339) (lf 9002984002601856041108) (lf 25636585566) (lf 102815008776339)) (node (lf 4094009381) (lf 139103322218653) (lf 3277117) (lf 4094009381)) (node (lf 8254890043) (lf 1108012517094375590) (lf 3187075) (lf 8254890043))) (node (node (lf 12013723795) (lf 14027448519) (lf 16712114389) (lf 12013723795)) (node (lf 88521357631633) (lf 9076798001593970114710) (lf 3326211) (lf 88521357631633)) (node (lf 11745419407) (lf 6376087583) (lf 3244363) (lf 11745419407)) (node (lf 103916399665309) (lf 68727060930605) (lf 1179664) (lf 103916399665309))))) (node (node (node (node (lf 1204357) (lf 139100905971869) (lf 132507057823949) (lf 1277980)) (node (lf 1946329107) (lf 16040845519) (lf 16443547861) (lf 1946329107)) (node (lf 55528894308389) (lf 123159866687700) (lf 3514795) (lf 55528894308389)) (node (lf 7583703087) (lf 123710025195735) (lf 3162451) (lf 7583703087))) (node (node (lf 13221666949) (lf 116561924366468) (lf 7449927727) (lf 117659019165736)) (node (lf 117108525670533) (lf 1728595) (lf 1007707) (lf 117108525670533)) (node (lf 6912532487) (lf 53332555816989) (lf 3522841) (lf 6912532487)) (node (lf 12550840499) (lf 9445746397716005191888) (lf 3211615) (lf 12550840499))) (node (node (lf 1122313) (lf 1794253) (lf 1153054011731837104) (lf 1867876)) (node (lf 5838659591) (lf 1531274456545771588) (lf 141304224653533) (lf 5838659591)) (node (lf 11342766217) (lf 123709890978005) (lf 3326257) (lf 11342766217)) (node (lf 20804157478) (lf 1099004218327990436) (lf 3457393) (lf 20804157478))) (node (node (lf 44533509398537) (lf 13758931085) (lf 2023635) (lf 136353804124246)) (node (lf 103914654638229) (lf 1540282755446358038) (lf 141304224686305) (lf 103914654638229)) (node (lf 15906218149) (lf 8265136760400524181660) (lf 3506497) (lf 15906218149)) (node (lf 4094124085) (lf 6913040425) (lf 3441021) (lf 4094124085)))) (node (node (node (lf 1409359877) (lf 21475328048) (lf 132507057627309) (lf 125354795368476)) (node (lf 3557007381) (lf 62128917192783) (lf 16712130775) (lf 3557007381)) (node (lf 125906229469349) (lf 6376087579) (lf 3178761) (lf 125906229469349)) (node (lf 7583703081) (lf 122609976598687) (lf 3391829) (lf 7583703081))) (node (node (lf 2617319431) (lf 56630687883271) (lf 132507191861423) (lf 138549740404776)) (node (lf 1237015) (lf 6107619411) (lf 16846119099) (lf 1237015)) (node (lf 127004935774343) (lf 68725987057749) (lf 3211559) (lf 127004935774343)) (node (lf 1482805) (lf 9445746396616225063072) (lf 3440993) (lf 1482805))) (node (node (lf 2751602697) (lf 5436448837) (lf 1153054011597390000) (lf 2064508)) (node (lf 1543675913) (lf 121510330785989) (lf 9445872513900345131196) (lf 1543675913)) (node (lf 1433773) (lf 121510733455517) (lf 3506485) (lf 1433773)) (node (lf 16711590057) (lf 6912794663) (lf 3252619) (lf 16711590057))) (node (node (lf 7674638247921714299016) (lf 6376005711) (lf 2056371) (lf 131956428636256)) (node (lf 1302559) (lf 122610110881991) (lf 3187075) (lf 1302559)) (node (lf 1433647) (lf 6510338139) (lf 3227973) (lf 1433647)) (node (lf 4094074909) (lf 8121098341) (lf 3383707) (lf 4094074909)))) (node (node (node (lf 2483200005) (lf 21475328048) (lf 1080994217999302828) (lf 1294366)) (node (lf 5704687637) (lf 62128917192721) (lf 17249018103) (lf 5704687637)) (node (lf 810742502202318980) (lf 14967070931) (lf 3293455) (lf 810742502202318980)) (node (lf 132503030849705) (lf 1585320401457348688) (lf 3539285) (lf 132503030849705))) (node (node (lf 4765048839) (lf 127007486173319) (lf 7584211053) (lf 123157382692916)) (node (lf 2080563207) (lf 14698586323) (lf 1711436586065690684) (lf 2080563207)) (node (lf 26940786663433) (lf 68725987057693) (lf 3162411) (lf 26940786663433)) (node (lf 1387141674136010772) (lf 1876069) (lf 3539297) (lf 1387141674136010772))) (node (node (lf 9887797121271134814221) (lf 7315497029) (lf 679987) (lf 126458065109076)) (node (lf 18790645768) (lf 9003002018649834406084) (lf 9445872510601273245884) (lf 18790645768)) (node (lf 3288703013) (lf 123709890928797) (lf 3424567) (lf 3288703013)) (node (lf 2031784) (lf 1108016365720846534) (lf 3449251) (lf 2031784))) (node (node (lf 82814444134824463330082835) (lf 7449731143) (lf 9224480056518695862450) (lf 138553901154406)) (node (lf 8191075032088930599054) (lf 9076798002144061571222) (lf 3260675) (lf 8191075032088930599054)) (node (lf 11879702695) (lf 6510338127) (lf 3342663) (lf 11879702695)) (node (lf 8389107741) (lf 1941613) (lf 3539327) (lf 8389107741)))) (node (node (node (lf 13221568645) (lf 1459221259950268420) (lf 7584211047) (lf 131951999451166)) (node (lf 99516339626131) (lf 132505178595473) (lf 2056315) (lf 99516339626131)) (node (lf 3154452519) (lf 9224371956933029675162) (lf 3375385) (lf 3154452519)) (node (lf 434227) (lf 123709890961617) (lf 3490135) (lf 434227))) (node (node (lf 13355835527) (lf 745549) (lf 141303419363565) (lf 138550545711156)) (node (lf 5838659591) (lf 981902380739747986) (lf 141304224768221) (lf 5838659591)) (node (lf 3288670217) (lf 105181121531399715726983196) (lf 3309867) (lf 3288670217)) (node (lf 12685058213) (lf 130307497435301) (lf 3244399) (lf 12685058213))) (node (node (lf 113809185431687) (lf 14832771277) (lf 2007267) (lf 123159664394326)) (node (lf 981886983952621714) (lf 9003002017000365523092) (lf 25636487262) (lf 981886983952621714)) (node (lf 7315234853) (lf 139103053717709) (lf 3350935) (lf 7315234853)) (node (lf 12819325083) (lf 1108016365720617126) (lf 3219847) (lf 12819325083))) (node (node (lf 12013756563) (lf 14966989007) (lf 16712114357) (lf 12013756563)) (node (lf 123705863954589) (lf 123709622509781) (lf 3350935) (lf 123705863954589)) (node (lf 16040452263) (lf 6376054863) (lf 3260747) (lf 16040452263)) (node (lf 139100906021045) (lf 68726792429645) (lf 117657408552976) (lf 139100906021045))))) (node (node (node (node (lf 1204359) (lf 139100905906333) (lf 132507057823917) (lf 116558702215196)) (node (lf 5704425491) (lf 16040714383) (lf 16443547829) (lf 5704425491)) (node (lf 55528894275589) (lf 136354476007638) (lf 3547567) (lf 55528894275589)) (node (lf 3288703017) (lf 123710025162959) (lf 3227987) (lf 3288703017))) (node (node (lf 13221798021) (lf 125358017388676) (lf 13503521126143398363182) (lf 123156577386536)) (node (lf 117110136348821) (lf 5839167571) (lf 1007675) (lf 117110136348821)) (node (lf 10847144907794660253702) (lf 68725718605909) (lf 3490077) (lf 10847144907794660253702)) (node (lf 12148170899) (lf 8302034753247350751392) (lf 3318163) (lf 12148170899))) (node (node (lf 2751537159) (lf 1794255) (lf 1085498367919390896) (lf 1884262)) (node (lf 118208171532435) (lf 1531274456545771540) (lf 141304224522429) (lf 118208171532435)) (node (lf 792726454291169416) (lf 139103322218715) (lf 3375413) (lf 792726454291169416)) (node (lf 20804157462) (lf 1099008066820014244) (lf 3482023) (lf 20804157462))) (node (node (lf 10035389073414974177288) (lf 15906611405) (lf 2023603) (lf 138552827412566)) (node (lf 8117414157133615939732) (lf 1540278906820018198) (lf 141303956250849) (lf 8117414157133615939732)) (node (lf 15906349229) (lf 9298167940976811278492) (lf 3522881) (lf 15906349229)) (node (lf 4094124061) (lf 8121098343) (lf 3506557) (lf 4094124061)))) (node (node (node (lf 2483101701) (lf 21475328048) (lf 139104127590605) (lf 126454307012636)) (node (lf 5704491029) (lf 53331750412305) (lf 16577781975) (lf 5704491029)) (node (lf 125905424130181) (lf 14967087323) (lf 3211529) (lf 125905424130181)) (node (lf 7583703057) (lf 1008928926708973774) (lf 3424597) (lf 7583703057))) (node (node (lf 4764803079) (lf 1468229558850871302) (lf 131407143362735) (lf 1474612)) (node (lf 2080563219) (lf 5839151123) (lf 138555311210682) (lf 2080563219)) (node (lf 127005338427527) (lf 53332555767837) (lf 3227943) (lf 127005338427527)) (node (lf 1387141674136125476) (lf 6913040483) (lf 3473761) (lf 1387141674136125476))) (node (node (lf 9740061023700435124228) (lf 6241787981) (lf 1007699) (lf 117661971955796)) (node (lf 18790662164) (lf 117112149942421) (lf 9445872513900345000124) (lf 18790662164)) (node (lf 1532077) (lf 139103053766813) (lf 3522869) (lf 1532077)) (node (lf 1474728) (lf 61029808136231) (lf 3375481) (lf 1474728))) (node (node (lf 7674638256168252833928) (lf 7449747535) (lf 1859795) (lf 136354475212896)) (node (lf 1288081172555022350) (lf 119311441649815) (lf 3195139) (lf 1288081172555022350)) (node (lf 3288719399) (lf 53332690034719) (lf 3260741) (lf 3288719399)) (node (lf 8389107765) (lf 7584129065) (lf 3408255) (lf 8389107765)))) (node (node (node (lf 4630683653) (lf 1613893) (lf 1135039063399170220) (lf 116558836432926)) (node (lf 46732801187861) (lf 12396716465226540220432) (lf 16712130777) (lf 46732801187861)) (node (lf 1026919682631073957) (lf 16846151899) (lf 3522833) (lf 1026919682631073957)) (node (lf 132503030833321) (lf 193520556818524) (lf 3359063) (lf 132503030833321))) (node (node (lf 79187223900077411688054791) (lf 127008023044231) (lf 62129856716849) (lf 125356405981236)) (node (lf 253975) (lf 14295916691) (lf 1711436586065559612) (lf 253975)) (node (lf 3288670247) (lf 68725718556749) (lf 3195179) (lf 3288670247)) (node (lf 12148170917) (lf 7315693637) (lf 3309923) (lf 12148170917))) (node (node (lf 918828892453707908) (lf 5167947789) (lf 1666398938913718322) (lf 131955623329876)) (node (lf 87421711769747) (lf 8117540287063797563540) (lf 210014909087838) (lf 87421711769747)) (node (lf 4094042157) (lf 139103322218701) (lf 3506487) (lf 4094042157)) (node (lf 1531963) (lf 1108016365720846502) (lf 3506553) (lf 1531963))) (node (node (lf 10134659219) (lf 7449862223) (lf 16980582645) (lf 136355548954736)) (node (lf 8191210140627843072142) (lf 9076770979996205891734) (lf 3293443) (lf 8191210140627843072142)) (node (lf 16040468655) (lf 6510338079) (lf 3162443) (lf 16040468655)) (node (lf 68723570810909) (lf 68727060930661) (lf 85771570872336) (lf 68723570810909)))) (node (node (node (lf 11074117765) (lf 125908377247941) (lf 7584211023) (lf 138549069316126)) (node (lf 117108525670547) (lf 132506252353741) (lf 1024123) (lf 117108525670547)) (node (lf 2751782919) (lf 1810525) (lf 3408153) (lf 2751782919)) (node (lf 3959857203) (lf 141302345474257) (lf 3539287) (lf 3959857203))) (node (node (lf 11208417415) (lf 745551) (lf 141303419363537) (lf 1736788)) (node (lf 712727) (lf 1744981) (lf 141304224768189) (lf 712727)) (node (lf 10920688686960707141640) (lf 105181121531399715726917660) (lf 3326251) (lf 10920688686960707141640)) (node (lf 12685058197) (lf 1099008066820260036) (lf 3285391) (lf 12685058197))) (node (node (lf 96217938927759) (lf 15906513101) (lf 2007251) (lf 125358687682646)) (node (lf 1286173) (lf 9003002018649834291348) (lf 210014909087838) (lf 1286173)) (node (lf 7315365933) (lf 121510330736797) (lf 3375425) (lf 7315365933)) (node (lf 12550824091) (lf 9076870067985174806694) (lf 3375485) (lf 12550824091))) (node (node (lf 14161240211) (lf 16040730831) (lf 16980549861) (lf 14161240211)) (node (lf 123705863954577) (lf 136903762043093) (lf 3416479) (lf 123705863954577)) (node (lf 1450033) (lf 6376054815) (lf 3293515) (lf 1450033)) (node (lf 139100906021021) (lf 68726792429613) (lf 131951059927056) (lf 139100906021021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9233dc49f09b5 0x113c162467d854e 0x113c26d467f8966 0x135422d84d08d03) (w 0x67404a81b089a3 0x1a0e2f6859689ab 0x1474342c5ed0aa1 0x67406781c70d0f)) (q (w 0x19ea345c0950d13 0x178c2f0468d86ee 0x99413080e88d1f 0x11c02580008d23) (w 0xf0c22e83c68d27 0x119c23883d68787 0x1a5605f80ce878f 0x1b234bc41d09b1))) (q (q (w 0x15e124805700ba 0xb9402ec6830a39 0x136c22881c68d33 0x14142f885570d37) (w 0x1a762cd859d0a02 0x2234fc45505c9 0xb6401286a1813e 0x117c16b46a385aa)) (q (w 0x11ac16c42d785be 0x1a9624084cb05bf 0x8ea353c19d038d 0x1aa617982f5091e) (w 0xb92355c5ed0bd5 0xa9c061837f0d3a 0xbcc23282f88187 0xbe623084ca85e7)))) (q (q (q (w 0x124c2f585ed0b9d 0x1abe2f185608d5b 0x16a22bcc5dd0af1 0xe64358c5eb0bda) (w 0x142c2e484568d67 0x1ad623b849a8b93 0x136a35bc47b0935 0x157c35cc50b0bd6)) (q (w 0x1af62ea854a8d77 0x124a35fc5e30b19 0x151a360c5010ba6 0x16cc2d846c38a16) (w 0x1522362c5650b63 0x127c26b46c78d5e 0x14142a681b28d93 0xe2417a46cb8b26))) (q (q (w 0x1b3e22784d68d9b 0xe6a368c5050be5 0x1b4e2c684ff0b56 0x157a36ac6c10b59) (w 0x174424946d78bda 0x1b6e2c686d989fe 0x1b0610986c10ac5 0x84a36ec3e30cd1)) (q (w 0x1b7e2f5850b0abe 0x714370c6850abd 0x6d2372c2130dc7 0x83610685630d7a) (w 0x6740d986d90a91 0x1b9e2a881c48db3 0x18f2374c19d0365 0x134231ec47d08ee))))) (q (q (q (q (w 0x141429346eb8806 0x11dc24086588a4f 0x14f42d3857e8ddb 0x18ba377c14b0482) (w 0x28400446f188fa 0x52c27e853e8de7 0x1bd615982d88a7f 0x133a37bc68105c5)) (q (w 0xb6237cc2050906 0x92237dc3610902 0x152237ec34d06be 0x102426846ff8bc6) (w 0x1b2c164470186c6 0x1b5e36b85ea8d97 0xb2a36fc6df09b9 0x16cc2c946d38da6))) (q (q (w 0x158c2ea85d28e07 0xb2435f85d08e0b 0x19b2383c2a70926 0x129426d470987c2) (w 0x1c2e22884da894b 0xb22386c34f0491 0x14f40a5470f88aa 0x1c4e1ad86f88e23)) (q (w 0xb9238ac2610491 0x8c432047178d02 0x142c2a881ca8e33 0x84238dc1b10a8e) (w 0x7d40e4871d8dc2 0x181432684750336 0x9241a6834b0626 0x46c16c82db04c2)))) (q (q (q (w 0x1c6a38fc0ad08f6 0x1814317819d03da 0x1dc00480a50152 0x1aa4056871f0106) (w 0x179238dc2b30236 0x7dc25b81b10d7a 0x1a8a35ec08d066a 0x127c35e46a38dfa)) (q (w 0x17542f246bd833a 0x18bc05486f28e3f 0x193416d86bd0de7 0xc3c124835d04c2) (w 0xacc23d86a30c0a 0x4140c6820c8e43 0x5040b58152841b 0x834310812b0286))) (q (q (w 0x12ac25f864903da 0x191435e864d09c2 0x92410f826304ca 0x1e43178475062e) (w 0x20c01280090142 0x181439082d905aa 0x11ec24d871b0d46 0x122c11c863f0566)) (q (w 0x8420b5c3d10086 0x8362a484ff0ac2 0x1a8e0ce84bf8362 0x1b9235ec6c70361) (w 0x1b1e2708663031a 0x4141fa83c10cbd 0x17840d784b90206 0x8442b084ff0a92)))))) (q (q (q (q (q (w 0x1b1c333832d03de 0x127c25b471b833a 0x83610681ae8e43 0x1144354836909b5) (w 0x17ac0e581c5015a 0x84c2af850b0aa2 0x151c28586e68e47 0x1c962af82108dcf)) (q (w 0x1782393c71d0389 0x1af410a47298d5e 0x1cae25684748d7b 0x165c396c37305c5) (w 0x6740d8472f8a16 0x9042bc85ba8e63 0x167437b4733884e 0x155c28085050be2))) (q (q (w 0x1bde1b981c50aaa 0x17c439ac5d50b35 0x114422a84db05c6 0x155237bc3730dee) (w 0x71439bc5f10baa 0x1734278473989b6 0x1cf600085390e77 0xefc1e28165082d)) (q (w 0x7f410181528e7f 0x439d857a8e83 0x88c39f473b8482 0x1d162e6857a8e87) (w 0x1bda397c72f0b15 0xc723a3c11b0452 0xf0206cc0d9069e 0x6740e24749881e)))) (q (q (q (w 0x7fc10381528e97 0x81e1b1870c83ff 0x3dc07a81dd0415 0x77627e84fa81eb) (w 0xb14105c4550389 0x13f6021813089f7 0x14042f8842709b1 0x1ce40e283750aaa)) (q (w 0xb1410b83be8aab 0x1d362d9859c8e1b 0x6dc0e7474f8aae 0x14042f8867a8ea3) (w 0x166e15382e30b36 0x11d23a9c49f0965 0xc561c783150952 0x12ac124841302a5))) (q (q (w 0x7fc26884cf0952 0xc1424d438f840e 0x1d5623c849a8827 0x2540ce81ef097d) (w 0x1d2a3acc6370eaf 0x18bc2ef850b0aa2 0xfdc1e087588eb7 0xcb43ad84b307ea)) (q (w 0x9ec20682488eb3 0x126a206c44b088a 0x84a3adc47b05fe 0x50c098475d831a) (w 0x1ca425a475f82ea 0x6740f787268ec3 0x1d961fd84b48ec7 0x14923b3c7470c81))))) (q (q (q (q (w 0x1d6c31f45258a0e 0x1d9e24587670ed3 0xfd41fb84450c71 0x1db60bf82128ed7) (w 0x112c2d5828b0735 0x1d642f0863909fe 0x1dac24f87598966 0x1bc40e681410286)) (q (w 0xcb41e883d30236 0xf041fa87588ed7 0x127c23c81410286 0xf441e9811b0c6e) (w 0x1d8a3acc76b065a 0x113c16347638236 0x14142f28593096e 0x14162a5854d0a02))) (q (q (w 0x152e0e687630eb1 0x13cc2c9c4f10001 0x14042c782c68eb3 0x12dc0d885e508aa) (w 0x11e41df45058a0a 0xfd41fb865f0ec7 0xa9c39782c68ed7 0x6cc22a82c68e5f)) (q (w 0x19122a4c5490b1a 0x7bc282476f87de 0x1d9c04a832d0ee3 0x127c3b84773893e) (w 0xc6c0404775812a 0x44c23a8009095e 0xc6e0a881b70382 0x11e42588131039e)))) (q (q (q (w 0x112c12f84188eef 0x1ddc1e04779888a 0x1dde24f84b307ea 0x12ca3bdc32d0bc2) (w 0x198a1dbc2c5076e 0xe4c182476b8ed6 0xfdc324477d857e 0x5d43bc877f8c8a)) (q (w 0x1d9c2a58131029a 0x1e061e984b10086 0x1e0e310875d0c91 0x1e1637b875d0c49) (w 0x178427f85610f05 0x5d43bc87810966 0x10c24f8131029a 0x152c19684b107a6))) (q (q (w 0x11440e447798ece 0x13ee2c784fa8f03 0xf142808553042e 0x1dec18d85e509fe) (w 0x1df417782eb0eee 0x126c3bc862f0262 0xcb42a587730de2 0x10c08d848b0ece)) (q (w 0x13ea18dc4b107a2 0x179428585010aa2 0x96c11244fb8bbe 0x1cae15c872a8a97) (w 0x170a3b3c0950ee1 0x15540f981e90a7e 0x111a2aac49f0e4e 0xe6c259828b07ea))))))) (q (q (q (q (q (q (w 0x14042d585e50ee3 0xcb42c6858f09fe 0xb1422a85548b1f 0x127c2c78433065a) (w 0x147405680ce8aab 0x15441b4850b05ea 0x115416181c50e72 0x177c3b842c3854a)) (q (w 0x13ba2f2c32d0b52 0x109c00085bb0bba 0x136c26c80bb06ea 0x142c2a885eb0396) (w 0xb1c04380930bca 0x5d42c785550586 0x122c1e4813102da 0x127c1e980430236))) (q (q (w 0x12c42748433065a 0xb0e18d84990726 0xb0c2aac1cd0c5d 0xb0e196849f0ece) (w 0x179212ac2550965 0xb2a2ddc55f0eda 0x141c2ac45e58106 0x1db609581528ecf)) (q (w 0x153a374c0950dd1 0x86c322454f8a0e 0x1cf639e814a8ee3 0x1dce08182170789) (w 0x9023bbc5390295 0xfbc32447798af6 0x54a3bec6450ef7 0x12da0fdc20103f6)))) (q (q (q (w 0x16342f082c5089e 0x171c2e2420189fe 0x1e1e3af844a8b8b 0x13440de81610229) (w 0x1d8c013822504c2 0x1d460a087508f13 0x45a3c5c40f0f11 0x1df208bc1bd02c2)) (q (w 0x12a4124878b0812 0x504310875108ea 0x1dea3c5c4770916 0x81c1b2825d0886) (w 0x191426684d10952 0x18843c58789022e 0x122c24d82eb0282 0xafc1e883d30726))) (q (q (w 0x188208bc4770462 0x1c3c0d942078efa 0x19240c6872286cb 0x126411880430c42) (w 0x46c08b84e10282 0x1dee04786048e47 0x240138763040d 0xf4402187230576)) (q (w 0x1c8e08b84e10282 0xae4124840f040d 0x1d4439184bb08ea 0x8c41e8848b0282) (w 0x45e08b84e108ee 0x1ba2391c6e30f05 0x46c317819d0dce 0x1d4604a81b28dcf))))) (q (q (q (q (w 0xbd23c1c0b70d15 0xc7c1b484cf0932 0x11b423b839b0732 0x1384324478988e6) (w 0x112c1c786108f17 0x11dc3c4828b0f16 0x54c20686108f1b 0x11d425484ab071e)) (q (w 0x1e2c23b849b05d6 0x16a4109817f0f1a 0x1544056850b0abe 0x71434581e303da) (w 0x4ac08d819d0e4e 0x122c1e983d10462 0x6aa0bfc1cd0c5e 0x1a2c317407d80fa))) (q (q (w 0x13a206c6a9015a 0x13ac354c4ed0a1a 0x147406a878b8002 0x2ec2a8818f0a16) (w 0x1a2c3a586e50162 0x18bc3c6c095033a 0x10c004800b0236 0x8c4021840d0576)) (q (w 0x41c3c6440d8266 0x7123c6c62f0c8a 0x15442f5878f8e16 0xe642d487918a16) (w 0x46c3c686e68f27 0x1e4c14a85fa8dcf 0x9241c5806300da 0x1d2411280210542)))) (q (q (q (w 0x10341b486e7078a 0x50c0a281cd0932 0xf44021811b0726 0x45c23b8231057e) (w 0x5fc219812b0266 0x18140f6872680c7 0x46c317838f033a 0x8c40958063039a)) (q (w 0x158c109406388ee 0x9243a482068287 0x1dba0a2c4330572 0x11d425482490e92) (w 0x188421987230336 0xa8620883c082ff 0x11dc08d848b02fd 0x11dc11883d1028a))) (q (q (w 0x72a08bc063022e 0x142c2a88145816e 0x1e2428385b482ff 0x1c9c0e281e30ab2) (w 0x92425484750336 0x4c40ba84450812 0x13843c3828b0236 0x126c17782eb08ee)) (q (w 0x10c245864909c2 0x11dc11883d107a6 0x1d2c34380d485d7 0x1a1c06942ef812a) (w 0xbaa206c1cb071f 0x147a031c063022e 0x73409841178d7e 0x13b4275800085d7)))))) (q (q (q (q (q (w 0xb0c031864c8a0f 0xb0e19782c680c7 0xb9a2acc6830a8d 0xa9c05f869500ba) (w 0x167436884d68dcf 0x1144396826f0b3b 0x4141b887510732 0x15ac2bd821d0482)) (q (w 0x13ac27884ed09e6 0x11c02580b30002 0x16a406a80cf0592 0xa9c28e85470b16) (w 0x1b46190832b012a 0x166a391c32f072d 0x45c067459b86e6 0x8a42cd476f858e))) (q (q (w 0x71434285ba8b37 0x18ca2ddc39309d2 0x19342cd8757039a 0x15843ae478780c6) (w 0x16342c784ff0cc6 0xcb42288455058e 0x35405886928b1f 0x127c2dd4789819e)) (q (w 0x4c431281750b1e 0xf4c021811b0f0e 0x18c326831b0b36 0x163e2f087208637) (w 0x16ee108856109fe 0xaa43c3c2170589 0x94422382410ed6 0x12ca145c28b07ea)))) (q (q (q (w 0xe6c13c828b0f02 0x15442d68037072e 0x148428585010a12 0x405d80d30a3a) (w 0x13e4278857f0d26 0x52c29c853d09e6 0x17842c781f303d2 0x34a01bc32d0b1a)) (q (w 0x1a4c00082798176 0x52c29c84f309e2 0x158410881f303d2 0x189401b84ff0a3e) (w 0xbac0b681750256 0x18cc18d80870126 0x46c114859b0eae 0x18c1e883d30086))) (q (q (w 0x3c35440378c9a 0x13fc0a585490a6a 0x7940f5818f030a 0x1c9c37285530176) (w 0x1c6c0e282ef0d16 0x8a43978663033a 0x138423b83d10236 0xa3c120428b812a)) (q (w 0x14342bd86d1009e 0x13ac27884ed09e6 0x2cc05e80110002 0x33c06a82c90732) (w 0x142c28e858b0b52 0xa9c1b9872d0b2e 0xc8419580950452 0x3c2c9428b8516))))) (q (q (q (q (w 0x151c29c86e909e6 0x7ac0c2850b0296 0x154405880bb03ca 0xbbc34587270dca) (w 0x1482175c19d038a 0xc6e2b182ef8baa 0x198a1e9c213019e 0x138408d828b05d6)) (q (w 0x8a437b86328517 0x10dc1cd42eb8236 0x13fc2b085ab0426 0x114416384d90b1a) (w 0x1d1c331811b038a 0xcbc01b84e100c6 0x82c2f58551011e 0x4fa105c5510236))) (q (q (w 0x1e24027413f8206 0x13b4279850d09e2 0xa5412085770af6 0x441ba836d0522) (w 0xb2c1cb839b0056 0x162c2d480cf01aa 0x23c105850b0a3a 0x18c3a38663065e)) (q (w 0x4fa105c03709c2 0x38c2fe81c3009a 0x186407b80f901f6 0x14cc0e58145015a) (w 0x142c28083150aa2 0x157c2b187190336 0x634363817b02f2 0x73431281310f0a)))) (q (q (q (w 0x198c1058609040a 0x138414582eb0e8e 0x46c1c9848b0452 0xdc23b83d10086) (w 0x1abc2c640e380c6 0x11dc071841281ef 0x122c15f8063006e 0x1da411c40378726)) (q (w 0x122c01b80430e32 0xbfc32040638e8e 0x193c118816a81c7 0x126408d82290dee) (w 0xb62031c03700c6 0x92207cc083063e 0xe6209fc35d0696 0x88c1e24179886e))) (q (q (w 0x8c417f816a82f7 0x1d1c38c4037806e 0x220b5c0430472 0xdc0b5420b804e) (w 0x5ae1b98396806f 0x7d4145c3350b75 0xde01b806285d7 0x18e28585510391)) (q (w 0x16ea18ac75b0471 0x16a40b5435d83ea 0xf46270844a82d7 0x7860f081df08e9) (w 0x104e12085790b49 0xb9a21bc18b0429 0x3dc10944eb8e9e 0x84c37081ca81ef)))))))) (q (q (q (q (q (q (q (w 0x13c613183c089db 0xb6a279c08f0dcd 0x7d410a44f98566 0x7dc19c850489ff) (w 0x2dc1c7814483ef 0x14061188304871f 0x141624583b307b5 0xbc2284c38705e1)) (q (w 0x17ea285c2b9070a 0xa0c218450d809a 0x108c21286ee8a43 0x14e636185ea8a67) (w 0x12d229ec3590759 0x1c7c2e9454987ee 0x1a0c2e74551896e 0xfae1f586468af3))) (q (q (w 0xf6a266c4030999 0x774000457b8076 0xecc24783da83bb 0x6340c585fe8b1b) (w 0x159e2b485668b1f 0xf522c9c35305b1 0x7d430245978766 0x1d142b6459b8c9a)) (q (w 0x84a2b6c21d0482 0xfcc32445a58ace 0x7c0b181188ba7 0x58e246875a803f) (w 0x1d2203ec1df00f9 0x11fc15041df88fe 0x5ee242817a8543 0x1d0a0fbc09703ed)))) (q (q (q (w 0x13dc00045d5890a 0x13be277800089ef 0x6a000c4f50001 0x146403a401b8a06) (w 0x13d629a814a80eb 0x52a281c5370295 0x15dc120414b8a76 0x14d62be82408a33)) (q (w 0x90229bc57f0481 0x161c15842418b02 0x15de2c482b08a77 0xec2158c5850561) (w 0x172c22b43b18b6e 0x14a62f6852888af 0x115a03ac5ed00e9 0x171c00d44578bc6))) (q (q (w 0x148e2d985228037 0x13d228bc5690a2d 0x176c28c44f58bb6 0xac62ed82b08a33) (w 0x140a277c5dd09dd 0x173429745038bba 0x15a62e685728a5f 0x15ba29dc5cd0a75)) (q (w 0x16fc000456f8b7e 0x52e2df814a8003 0x144229ac5bf0a69 0x169c28a45118b4e) (w 0x15c62d385708a2b 0x13da2b9c5a70b45 0x169c29b44f78b4e 0x15162ae85448a6f))))) (q (q (q (q (w 0x191202bc00300ad 0x1d9c0e3455d87e2 0x8222bfc5f50afb 0x132c22684ab032e) (w 0x82623f840309a2 0x105620a8167099d 0xb6416b826308d6 0x11361a986a50902)) (q (w 0x160624987050421 0x132a1f6c3ed0c89 0x1a7433e4415882a 0xaac154873a8b0b) (w 0x35408b82ca8b0f 0x168e197808f0b13 0x1bfc35f870f0361 0x16ce05887588b4f))) (q (q (w 0x902252c36d0949 0x72a2dbc28d0522 0x22c06a45bf826a 0xdbe1b783968b8f) (w 0x12a41c582b901b1 0xaec063808081b3 0x27406b81a70103 0x21c05d81dc81af)) (q (w 0x172e06a80d30126 0x17360588087019d 0x172c025804703b9 0x1ac41cb45cd8b9a) (w 0x176e190836d094a 0x2c42eec1a3038d 0x178e19082c48bc3 0xc842f5c36d072d)))) (q (q (q (w 0xdbe190836e8bdb 0x17f604380af019d 0x1afc3558681058d 0x18ce1cb85ab0b52) (w 0x133a349c455038d 0x52c2ad46a58956 0x428d414b83f2 0x7e619285ea8003)) (q (w 0xb6228dc37709b9 0x120c1b0855b814e 0x1aa605482d88bd7 0x712357c08509ed) (w 0xa441cd46c388a2 0x11c05a80d28d8f 0x16ce05d85b28da3 0x71a370c5bf01a5))) (q (q (w 0x1aac34d46e7816e 0x16d42d487670d37 0x1c1625184b68def 0x1b0c387c17109b1) (w 0x14642c146c382de 0x5f43a04297852e 0x15162a282408a33 0x1c122c1c16f0395)) (q (w 0x404d470583d2 0x12c04980d48003 0xb2c10c85868137 0x2141a0471b858e) (w 0x14d43ac85a1010e 0x11b4267471f8ef2 0x129c26d446d8386 0x11b6241846c8e4f)))))) (q (q (q (q (q (w 0xdd41cc826f09ad 0x9c613883988e5f 0x9e23a1c1e90421 0x1cc1634279808e) (w 0x148c0674073810e 0xacc05382dc8e8b 0x1d261ba84da8e8f 0xa223a7c4a709b1)) (q (w 0x18414e84290462 0x94433f4289871a 0x16e4200475b849a 0x170c21347698a6e) (w 0x1b442fe873c8b87 0x159c29287430136 0x1bba2fec1870302 0xdbc382875b04da))) (q (q (w 0x16d42f4839b072e 0x61c0c085fd0b2a 0x16942da436f865a 0x1bba2d2c32d072e) (w 0x1cbc259839b04a2 0x17b424f832d03e6 0x6040c387108bfb 0xbec23783d48da3)) (q (w 0x1c1439487428eb7 0x1dae2ae864a8e53 0x8423c0c5670421 0x1e160f386bb8d76) (w 0xb123c4c7270ddd 0x158c108478d8552 0xc6c06a479585de 0x1e5e25584d28637)))) (q (q (q (w 0x79c3ccc4f70da1 0x159c3b382110bc2 0x12c023871b0b2a 0x1a1434d479b811e) (w 0x1e76109855f0d37 0x137c28a85c1084d 0x48408e845100b2 0x3bc0a281c70062)) (q (w 0x147429486850d56 0x54a018c0b701a6 0x12ac1ed83d502fa 0x1344267840b08d2) (w 0x51439b868c80b3 0xdbe1b785a489bf 0xb6416d8261044d 0x169600280a10a2b))) (q (q (w 0xa741b380fb00d5 0x16ea030c24700c2 0x9241a680fb8b36 0xc7c1c984b100c2) (w 0x1934270816280c3 0x9840108061053b 0x2405482d905b6 0xbc402085a50196)) (q (w 0x11f415982ff05ea 0x8c41244061891a 0x133c02c84090952 0x4d40a240cb89a2) (w 0x16962b387670426 0x146c195826f052d 0x16d42fa83970732 0x18541bb85db0b4a))))) (q (q (q (q (w 0xeda14bc04d0866 0x158422a86bf0d1e 0x4f409c82130dca 0xe5a09cc32d093e) (w 0x1a1c2f0413d84da 0x9043ac85cd076f 0x36412445cd8ef2 0x1e6c07b871a8d0f)) (q (w 0x1e6e023804b011e 0xa243cfc3e50c8d 0xcac3cd86050d0e 0xdd41b685cd0496) (w 0xa2628680470096 0x9a426884090d0d 0xcac30285cd040a 0x11c025831f065e))) (q (q (w 0x1d9c2df82128f37 0xe5c06685b50ace 0x3362ed879b0c66 0x4e432684e10512) (w 0x1dac030863f052e 0x116322850d008a 0xa7434685a50be9 0xcbc37c860480c3)) (q (w 0xe5c26d849d063e 0x13842d285b50bea 0x18431f836f0c9a 0x1e62030c3690c2a) (w 0x1d9c3a182130bc2 0x4e633d85f50ace 0xa260258047053a 0x138414480cd0c7d)))) (q (q (q (w 0xda403081390c9a 0x11c025876b008a 0x18621583dc808b 0xb6a066c31b0425) (w 0x84a144c2d90e2a 0x147434281cb026e 0x2b406982ef0ac6 0xacc24682ff05ea)) (q (w 0xa763b08210852f 0xc6e1ba836d0a6d 0xdbe1ba836d0ef1 0x16cc3ac83b701a5) (w 0x1dac14b863e876f 0x68439c4297808a 0xedc1b78777094e 0x103405d821b0432))) (q (q (w 0x86c10c85cc876f 0x24c1fe85cc8a1b 0x127c2c484fb0966 0x103405d850d065a) (w 0xc7c2c444fb8bb6 0x1d6a065c0930196 0x17322c4c4290e32 0x81434380cb0496)) (q (w 0x193430284e10197 0x11f428684fb0b46 0xe3c30a85db091a 0x52a125c40d0176) (w 0x26c2d181a10272 0x14941db8211038a 0x6040c385670ece 0x9bc26e86df0bea))))))) (q (q (q (q (q (q (w 0x162412583750f26 0x2b405d83e50c8e 0x92e24681ad081a 0xe3e214871907b9) (w 0x4e631980930271 0x14342d180cb0c09 0x32e1bb83750c2a 0x14a42d6827101dd)) (q (w 0x2dc069851d05de 0x814380868681df 0xcbc047863284e3 0xbbc0c58142876f) (w 0x2dc07780d30062 0x181413886150063 0x11f427080cb076e 0x32e2ed8433091a))) (q (q (w 0x1a3c2d885fd096d 0x157c2b085650d56 0x127c39481370426 0xe3c065864d065a) (w 0x48408e811f0c8e 0x32e246824b0236 0xbea077c2a90bc5 0x32c322413788de)) (q (w 0x32e02282970ed6 0xb62125c6ab0f1d 0x181214bc2b305fe 0x1384053864d05d6) (w 0xe2c1c681630512 0xbfc159847d0c2a 0xbae2fa84dc8513 0xc431f82890ed5)))) (q (q (q (w 0x32c022843306d2 0xe3e36283968513 0x18141c684e104e1 0xcb4138c6150c9a) (w 0x16a406a8397011e 0xda401887910a3a 0xcb409c440d8866 0xc41b483b704e2)) (q (w 0x103408f843306d2 0x11406582890ed6 0xa4c1cd40318efa 0xbec23783da808b) (w 0x4e634281c68197 0x5f409842718abe 0x50a144c3db07aa 0xc4c257414385de))) (q (q (w 0x103615d8008876f 0x13ee1cb86b109ad 0x1862018c0310c81 0x98c113450d816e) (w 0x8742b885b88a53 0xb1c0af80170802 0xff410c867e82bf 0xe6a1fec68f0d7e)) (q (w 0x48c0e2413d827a 0x16cc09281c88803 0x15c6388877709ee 0x162610d80930595) (w 0x168e1a883450491 0xb6a2d2c4570bdd 0x100c26545ad88f6 0x16fe1fa83c28b73))))) (q (q (q (q (w 0xb9201cc0390af5 0xa0411d457b889e 0x15ac10e45cd85ea 0x4441e045078a0e) (w 0xdc1eb4407880e 0xecc1e0456b87aa 0x17f61d987628bc7 0xacc17b461987ea)) (q (w 0x122c1d9856a8d1b 0x1b1617e86f48d63 0x136237ac35309a1 0xb1a38ac49f0d5a) (w 0xb9a185c3090616 0x15e42494719817e 0x1b6e36d82c48af3 0x124c394c6850b9d))) (q (q (w 0xecc23a475b838e 0x15323b5c4790ec3 0x7b404681b10e8a 0xb5401282d88e8b) (w 0xb2a3c9c47b0f1f 0x1a723ccc08f065e 0x173c249479b86e6 0x1e8e0f185808f43)) (q (w 0x6c23d2c5d90925 0x15e417347a7812e 0x1eae24782f68f53 0x134a3d6c3bd05b9) (w 0x12e23d7c48106c2 0x15f42cf44b98b7e 0x14740ce81388b7f 0x1c4e27187128273)))) (q (q (q (w 0x1ec617a828105ed 0x1ece24682ff05e9 0x1b9a366c3010d99 0x122c24d47b5833a) (w 0x158435f87988f6f 0xc0c2c947b98422 0x7bc2dd47bb88ee 0x9c613882108f7b)) (q (w 0x1d523dfc19d08ad 0x10417a47c18916 0x8cc179404185e2 0xbfc02042338192) (w 0x10c23e1c48d0566 0xf6c1ea812f050a 0xbee06482fa8f8b 0x123418084e70935))) (q (q (w 0xbcc22f87c50f8f 0xf6c01f830105ee 0xf023e4c48d046e 0xfc17b47cb8806) (w 0x1f3e24586b48f9b 0x126a3e8c1bd0781 0x1d6a3ddc7bb08ca 0x11fc2dc475b88a2)) (q (w 0x8dc096858c8b73 0x127c35684da8b1b 0x1f561d983c48fa7 0x132a266c47f0999) (w 0x96c12f82d508d6 0x7cc3b247d78902 0x1f6605f86a68ecb 0x105a3edc0bf038d)))))) (q (q (q (q (q (w 0x138c35a47dd82ce 0x7de24f81f68fbf 0xbaa21dc5c50875 0x1acc26e42eb8ece) (w 0x1ace10286ea8b8b 0x11123f0c3b3077d 0xae417a47e3885a 0x1f9e27286ea8fcb)) (q (w 0x1fa61a9848105a9 0x8423f5c2450721 0x1a7c0e447ed83de 0xbd411b840c8fdf) (w 0x10c2206c48f05e6 0x65422247f182ee 0x1fce26881ff0856 0x9023d4c2a70f51))) (q (q (w 0x1ada3fac2590612 0x9c08a46b78606 0xf043b181610fef 0x100c37584cb08d2) (w 0x127c27d416189c2 0x7fc3cb44fb865a 0x1d9c2ca479782a6 0x72401a82e68ff3)) (q (w 0x17642e787670d06 0xdcc38b47fb818a 0x1e563ca80ce8ffb 0x136026818b0199) (w 0xb92066c5690b79 0x44c11246cf8d9e 0x200608882a08fff 0x892401c2630449)))) (q (q (q (w 0x4ac0304805880a 0x201e141823880c3 0xcac363480987ae 0x9f613e83ac8d8f) (w 0x1cbc135844f0e59 0x203601382249017 0xacc24082fd0b25 0xa5e23d82968b27)) (q (w 0x1d1a3d9c2b30f65 0x122c2b547478912 0x97612e87d68ad7 0x1daa366c48d0d99) (w 0x1224354476b8916 0xff619b83fc8d53 0xf720b0c47902c1 0x9021ecc3d908c6))) (q (q (w 0x1aba1eec3210656 0xd6c359408b8116 0x11b423587ac88c7 0x8141b084cf09a2) (w 0x9c29446af814e 0x11b4268846b05ba 0xd8405382050df2 0xfac31046b38902)) (q (w 0x1f5e08381b28f5b 0x3ac00280fd01b9 0x7e00f811901d2 0x376254834f0df1) (w 0x1fba1a7c26309a1 0x203237cc6850d06 0x17433e47ef84c2 0x7640e2405d819e))))) (q (q (q (q (w 0x203e05f80d083b3 0x80e205820309a1 0xb12408c0b305c9 0x7742838241064e) (w 0xcdc12a82c49027 0x192212ac68f0d7e 0xcd4300481587da 0x9f41d445f78bee)) (q (w 0xa7c1ac83aa84fb 0x15462a884928753 0x8ba300c75b09b1 0xdf437745758aea) (w 0x159c107475b86f2 0xa6c12448178bd2 0x117423782dc8537 0xe6412783969033))) (q (q (w 0x123427086b4849f 0x13dc29881268d6b 0x206e29a85a08a63 0x17d240ec095097d) (w 0x4143c547818f02 0x14aa40fc1b30fae 0x3c084c10909ee 0x2543a8881f0276)) (q (w 0x14ae05f805c8277 0x3a607480f101d5 0x6ca075c261069d 0x1db41ec40f1820a) (w 0x6c400a8108820b 0x2e402e4015835e 0xdc41b5877880bb 0x4260b884268173)))) (q (q (q (w 0x8e21a7c1ed0f4d 0x8a41ec403b8076 0xf5c02183d486d7 0x1de42b4822e86e3) (w 0xbee11b82fa8ad3 0x1a5a3d3c1210e95 0xdec299481f893e 0x1bba299c4d90cf6)) (q (w 0x640da482187f6 0x209605f82e89047 0x1c622bac1dd0ae9 0xefa413c1c908aa) (w 0x1e723fbc3c10fee 0xba23cec373017e 0x1cea414c3730f36 0x1d9c125426d84da))) (q (q (w 0x1c62125c5d90b9e 0x1d9c05f882b8d26 0x20b62e786830bb2 0xd4c24082b30f1d) (w 0x7940f5853e905f 0x128419384b29063 0x1f3602187cc9067 0x137241ac71d0fb1)) (q (w 0x2fc3cd869f0afe 0x1c400a483786e6 0x6743d381b1038e 0x1d2c3b28549024a) (w 0x153c3b3849f03de 0x207c2f7868f0bea 0x1a7c1e7873880e3 0x20dc1b9879b1052))))))))) (q (q (q (q (q (q (q (q (w 0xe3c10a4125817e 0xe3e0cd81c48363 0x19ec34e869f0afd 0x205c2a4457f817e) (w 0x207e1b988248f4f 0x712412c0b1019d 0x108c26b48398342 0x14fc2db44d786ea)) (q (w 0x1ddc08f87589077 0x20fe10b8706907b 0x2fc017802d104d 0x49c281852c904f) (w 0x14b615382548a07 0x72a420c45f05e9 0xcc402248438236 0x21160628758808b))) (q (q (w 0xdf417182750d91 0x14d42d0833e908f 0xc9c25085508a6b 0xffe1ff84b48aa3) (w 0x209c12085e103b9 0x203c18582530436 0x1c6413982c70592 0x86e05f867d054e)) (q (w 0x12d2231c4e508c5 0x442b644a38946 0xc2c17380d104e6 0xb1c16482530cfa) (w 0xf3c0e542e7854e 0x7cc1ff430b8c02 0x203e0f484a287ff 0x8722e4c1db0b91)))) (q (q (q (w 0x94c19f85a10ade 0xcfe29b83b0843b 0xec6321835b0c09 0xefa2b7c4030785) (w 0x3042ee45a188d2 0x17260d085c88bbb 0x83a3fdc19d0ff5 0x6bc00a815582aa)) (q (w 0x7940f58710802b 0x180e0fa8602835f 0x18e2424c0950c69 0x4343ea4639812a) (w 0x17c034484b890e 0x6540cb815280bf 0x86c05f82e680d3 0x86e03b8008832f))) (q (q (w 0x149435f8683032d 0x17642e885cf0ece 0x21362558152832f 0x213e043809303b9) (w 0x1362428c1fb0385 0xa641d548538842 0x11fc2d0485589ca 0xf6a42bc5b90806)) (q (w 0x14841eb48099012 0x216e047860a90b3 0xf5a150c10b0541 0x45c34a485d8856) (w 0x14d208bc2a70592 0x10b422445358432 0x11263a084c9032a 0x217e1b9879b0cf9))))) (q (q (q (q (w 0x1d341734861817e 0x154c2ab86bf0a46 0x1d3627285b885cf 0x105a431c41102a5) (w 0xf02432c3c104c6 0x106c1eb48679006 0x114c2be486989b2 0x15f62a981c688a7)) (q (w 0x200a08bc08f022d 0x961e283c1004a 0x129c0d085a50e9d 0x200e11487188b4b) (w 0x342410c3f91041 0x89439f4827904e 0x112614c844890d7 0x52436c41b07b1))) (q (q (w 0x342437c5670a9e 0xaf43b548718a3e 0x21d620f86ee90e7 0x21de19b83270ddd) (w 0xe6a30cc2170c31 0x122c4044295852a 0x8b4115873a9013 0x21ee114886c90f3)) (q (w 0xb1a43ec18f0425 0x1afc1a782c90a6a 0x6410e45358dfe 0xd3c0d982c9058e) (w 0x71c2a986ff0d7e 0x19f20d9c19d054e 0x14d42be421d8b7e 0x674153837d06f2)))) (q (q (q (w 0x6ce1bc81b2869f 0x11fc3a684690f95 0x1761bf805c8a6b 0x12a414c829f0491) (w 0x872104c74d0412 0x6ca10ec0bf033a 0x85c3ea41b3869e 0x7fc02c434f8206)) (q (w 0x9ec1d5405980c2 0xa1c07a40618502 0xa2207ac42f050a 0x46c282437f900e) (w 0x12a4267457d8452 0xfe01f83da8b7f 0x18823e5c47f0f95 0x15e433e48078ba6))) (q (q (w 0xc7c234870c8af3 0x11fc20186eb099a 0x1c3642c83da8cfb 0x1c1a2bcc0bf0af1) (w 0x1b621ddc6d90776 0xeea1a7c707069e 0xc7c36d43bb812a 0x1b6e20581528db3)) (q (w 0x19aa222c1750889 0x110a43fc66907ca 0x5f4222442d885a 0x111636b870a8887) (w 0x21ea08ac0030229 0x3ac40648818236 0x133423487630782 0x203620184e108ee)))))) (q (q (q (q (q (w 0x21d2441c4f7035d 0x12ac43148758842 0x103c1b184ca90c7 0xfa61f48646910b) (w 0x11c06948878c92 0x222e001837e9113 0x134220ac25f0829 0x218e0ff84cf10c6)) (q (w 0x6ba20ac4150995 0xd6c431488d830a 0x111622284be911f 0x1fe03f83190579) (w 0x20ba18cc19d0d79 0x121c35746bd85fa 0x20be23f88848d5f 0x218a065c48f0195))) (q (q (w 0x11fc447486388fe 0x11262728448910b 0x1aca409c5871025 0x1f4426646af8d5e) (w 0x97c14d46b38806 0x16142fd83690756 0x37407e84d1009a 0x185430283b1040a)) (q (w 0x217c32184e300ba 0x94c2b4404d817e 0x45c3b78121023e 0x14741bc86850396) (w 0x13cc34a852b04e6 0x73c15380bf009a 0x12ac36d404d8c42 0x1760ff84cf09a2)))) (q (q (q (w 0x2fc42f81b30439 0x1340e684b10c5e 0x45e23484d2809b 0xc7c10b85a109a5) (w 0x33606684268367 0x1472026c04d0c95 0x1114108406380c6 0x876430864283ff)) (q (w 0x11b42558165003d 0x1c4c10280dd09a2 0x20c3bd84e306b6 0x7e0e7821d009a) (w 0xda413d80fd0755 0x30c2c283d50c2a 0xd6c2718249085e 0x1cdc0e540c3817e))) (q (q (w 0x191c32481210d2e 0x11a406e80bf0186 0x138c3898461093a 0x134420788850c42) (w 0x138c1ad8463040a 0x73c10e804d0ef6 0x108436f401f803e 0x7e00f864a8187)) (q (w 0x1c640e580350ae9 0x17741538093017e 0x10941758400806b 0x59627087b681bb) (w 0x73402680950c5d 0x61429f401f803e 0x157c00a404d8312 0x1d2c2a986850dfe))))) (q (q (q (q (w 0x13dc0ce8531035e 0x7e00f864a843b 0xb1a129c55d0c41 0x1afc15387070366) (w 0x6ce00f84930ba2 0x137212fc253003d 0xdcc396824b1102 0x92e2e786ab0d06)) (q (w 0x100c23f86d909a5 0x1d7c2a584468537 0x54c215885d025e 0x6f414d84610956) (w 0x85c01381d11002 0xafc1d985e3077e 0x11fc00f8491054e 0x7c3d6825f0806))) (q (q (w 0x1c1c3b981b483a3 0x17642a7809703da 0x74440340978926 0x118442e41d1803e) (w 0x124c153824a84bf 0xd61be803485d7 0x19aa1d5c3e30c8d 0x92c31a43b18dba)) (q (w 0x18bc1dd801e8843 0x17643b387d88777 0x7c1dd86370926 0x1fec0b6821c8777) (w 0xc7c125860b0f2e 0x2642e886bf058a 0x1c1c04b84930112 0xf241da8133054e)))) (q (q (q (w 0x100c1df82170542 0x7c0e883b308fe 0x25c2108492812f 0x25e00f83bb054e) (w 0x1394201835b0fe5 0x8241ab8224843b 0x43c04b84e5043a 0xafc1d985e3077e)) (q (w 0xeec201847f03a2 0x6d4081856e812f 0x6cc16481e3042e 0x153c201847f054e) (w 0x124c2e886bf0bb2 0x5cc29841b3803e 0xcc3a584dd079a 0xa9c1b9872d0d36))) (q (q (w 0x17643b381d10266 0x124c2e786ab0d06 0x220c4374033803e 0x1d2c0ce87fb0246) (w 0x22404c80330cd6 0x124c2ec87670366 0xed40e88133054e 0x18bc00f80970776)) (q (w 0x6743fd80148067 0x124c2ec854f0ace 0x22435f867d03c6 0xa9c24981b30ba2) (w 0xed40e88133003e 0x18bc01984e50776 0xce175801e802b 0x1d9c01ac0350af1))))))) (q (q (q (q (q (q (w 0x124c2e786830bb2 0xce01986428113 0x7c01988610761 0x1c1c430885a8067) (w 0x11a410b829b040a 0xcc08687cb0ade 0x540e8801f054e 0x1d0435281528067)) (q (w 0xeac32240978906 0x10ac40181048133 0x1a0c0e8809702a2 0xb1c18f82030b9e) (w 0x5415385d10d7e 0x7c249803309ca 0xf24044801e820b 0x22600f8099020a))) (q (q (w 0x11a426684490491 0x14d43e5834706ae 0xcc2728089021a 0x133a00ac1d1002a) (w 0x7a019c46908ba 0x191a044c015102a 0x6ce324810587ce 0x7c044847f069d)) (q (w 0x540d9862f012a 0x20fc4254209803e 0x7440448209003e 0x5600a86488113) (w 0x173c34183c90069 0x22424985d90ece 0x41400a4035803e 0x33a00ac01f006a)))) (q (q (q (w 0x30c388401f8d32 0xabc059801e806b 0x7940f58034803f 0x138c35b4035911a) (w 0x27c15b86fa8113 0x2ce215844a813f 0x5ec011c02305ad 0x202c1cc40c38446)) (q (w 0x844446821283a3 0xd1c1ab82488413 0xa6e2ce82e2843b 0xe5a175c48b0111) (w 0x43c0bd434f8daa 0x7c438843b18766 0xdac41643bb83ce 0x1aac30084930836))) (q (q (w 0x2fc3428843017e 0x1b3a210c7a106d7 0x109640f86f91102 0x4e605f81390d29) (w 0x6d2213c8590a09 0x10920aac1eb02aa 0xdcc05f86830d56 0x18d4067851d084b)) (q (w 0x18ec318848b0112 0x5421080bf0272 0xdcc340824a8273 0xc62125c5cf0d56) (w 0x21a20c4c1eb0312 0xc662308469093a 0xf6c1eb82830491 0x12a416e876d043e))))) (q (q (q (q (w 0x1204230846b0956 0x87c12442dd8766 0x1126403864a888b 0xc5205ec0bd1111) (w 0x206413d82270006 0x2174204840307a2 0x1f042264315832a 0x74c32184e30606)) (q (w 0x1c5a1e8c1390106 0xdcc353879b0e6e 0xf4605f83d10813 0x1fcc02c812b0629) (w 0xd8402e842b0916 0x182c0e7847709c2 0x102423b81650606 0x2340e9808307a2))) (q (q (w 0x18fa02cc0bf0272 0x1663178059002a 0x4e61bc82ad05c9 0x17e2156c2af1021) (w 0x18aa18ac18d031e 0x1e821e8c3150b1e 0x14fc2e144098d36 0x117611387e8889b)) (q (w 0x124a231c47f0bc5 0x14a416a424b8496 0x11b624084cb0f26 0x11b224ec4690999) (w 0x11b62308465092e 0x16e442b84a90889 0x111425485b88997 0x1ac42fe842905a2)))) (q (q (q (w 0xb4624081650806 0x54a266c46b05a9 0x12ac15080690fc6 0x16f2279c40308d2) (w 0x1e3c22e452b8a5e 0x132a22ec3530902 0x8d41ef44cb89e6 0x2aa1efc42f025e)) (q (w 0x11a43e844f380ee 0x100c2dc86eb02c2 0x1176235845c82c3 0x133c294846b0fd1) (w 0x11a60df80a90dea 0x11a2294c3e50c41 0x97422e44698902 0x9761a98481082a))) (q (q (w 0x1eea044c4610111 0x133a20ac3030902 0x2261a984810112 0x8422a5c203012d) (w 0xccc1cd455d8776 0x6060c082128adf 0x334117455d8aba 0x1cb41e7817304ea)) (q (w 0x1a0426e870b038a 0x1aac1b987fd018a 0x133a062c6850d06 0xd02066c481099a) (w 0x12c2e3422f9036 0x1aac34181d084eb 0x7c40c3821483a3 0x3060608844842b)))))) (q (q (q (q (q (w 0xba413583250e3d 0x9ae1cc8397049e 0x9ac05c82930add 0x1d64277850f009e) (w 0x2027c00d010a 0x34017804f055e 0x34c06782e505d2 0x124c06285ce8003)) (q (w 0x92c0d9404f8866 0x1474000404f809e 0xdcc21286f70d3a 0x6540594001817e) (w 0x22c1dd40b38a96 0x2e6185882c8117 0x13941a984cb0e99 0x1eb402781b30c86))) (q (q (w 0x65602c80c58132 0x152a027c04f0c85 0x6f40a3424b82a2 0x10ac14c83d90076) (w 0x1db42a580b300d2 0xee27282030496 0x133c019846107ad 0x1db42a5803b0856)) (q (w 0x94c02c82030496 0x1204170881509ca 0xee0278353018a 0x1a634a836b0a39) (w 0x134c059c3bd0385 0x92e3f388068407 0x1d34201844304bd 0x1d0440384e50766)))) (q (q (q (w 0x6541a9803b018a 0x13c1a9824b009e 0x5dc0a3424b8076 0x1db40a98039078e) (w 0x78c1b5872484a7 0x694129800884bf 0x80a129c467034e 0x1a2101c2dd04be)) (q (w 0x94c10140698106 0x120408683530762 0x65442582a1009e 0x31401d83b30496) (w 0x191201dc0c500d2 0x1502027c6470a52 0x20a2034c19109ea 0x1e6c2bd40c5817e))) (q (q (w 0x4961b980bf024a 0x1e6a0cac03b0c95 0x79c3bb82ad0182 0x8542ae821109ee) (w 0x2060c3730302 0x9d40604001835a 0x157c28e80d3005e 0x181421280bf018a)) (q (w 0x1abc00a84b10002 0x190c270804f00b2 0x13a000c207032a 0xec325800105d6) (w 0xbe0f7829c8003 0x165a027c3010fbd 0x138416840c18852 0x65608e883c818b))))) (q (q (q (q (w 0x80e1eb84fd07a9 0x1962125c0150c81 0x116417c425387e2 0x35400882ca84bf) (w 0x1afc2da85250126 0x21ec171426b8b56 0x3406742af8d92 0xac38d400d81a6)) (q (w 0xb462c480cf01aa 0x43c1e2801d028d 0xb8e245859685bb 0xb1c01580110b0d) (w 0xae06780d50596 0xba624480a70d89 0x1b0424987290b05 0x684016873c85d7))) (q (q (w 0x71c0e5800d01a6 0x1d9c2f0852505d6 0x1b0a006c4930bb2 0x14e426c402d8d5a) (w 0xbe624f87a685d7 0xc2e19c82a70edd 0x1eda1a0c0310c49 0x100c23143bb89ce)) (q (w 0xe0e20983828887 0x1eda17cc18d05f1 0x156438c441389d2 0x109e245842688b3) (w 0x8e2174c35505d1 0xc9c25b406180c2 0x6740f7827088c7 0x21c04984f688cf)))) (q (q (q (w 0xf540be84308997 0xd5416a43db87b6 0xe1402044cd88f6 0xa9c22c84d489df) (w 0x13f611880c088b3 0xefa011c0270045 0xe2c3f24405880a 0x8360f7820c8a1f)) (q (w 0xbdc18782810889 0xc3e24782b3081a 0x123c1ea828505e1 0xa0c14282f28a53) (w 0xfe01f828885e7 0x142624782310a11 0x1be03680f300dd 0x58a079c2730ad1))) (q (q (w 0xe92139c1d309c6 0x1f5229cc29909ce 0xe2c222454b88f2 0xadc05082d88717) (w 0x95c28345598912 0x3841658073008e 0x1c0c067827501aa 0x11e04785230a4e)) (q (w 0x1ce0ce808d097d 0xfc4338408d83ea 0x90c123836681c3 0x324063800884af) (w 0xc05540c7881a 0x1fe03f81e08157 0x9e405d811f00c5 0xdcc2bf406388aa)))))))) (q (q (q (q (q (q (q (w 0xf5c021806083c3 0x18624583b305c6 0xf541eb80430ebd 0xbd418b847486cf) (w 0x11d203bc07700f2 0xb6c189830f00f6 0x1214159807705b2 0x13f203bc3b3091e)) (q (w 0x4c06a4079891e 0xbc2009c04900ce 0x19e24682ff0566 0x15b203dc0b70811) (w 0xddc03d4017802e 0xb6e12187ea80f7 0x1a8217ac2370f55 0x86c3d9430f814a))) (q (q (w 0xb6c113421b8f86 0x20606d808085b7 0xa5a055c0070155 0xacc17f87930436) (w 0x86e1d982a081b7 0x8601082650449 0xcf20e8c37303a1 0x92150c343047a)) (q (w 0x59c0e143138382 0x59e24381110782 0x2218bc487080d 0x44c004433d82f6) (w 0x10dc2ff433d867a 0x28c00443438c56 0x11141df409d813a 0x54425740a3890a)))) (q (q (q (w 0x2f43ac43bf8a42 0x1fbc22140bd84ea 0x1d8213ac4030fc2 0x56425a4407890a) (w 0x9220acc1f3041e 0x13ac0e5440986a2 0x59221bc2a7017e 0x6a4040416588ee)) (q (w 0x105627184148103 0x13ba044c4e30111 0xc0c26642b98572 0x101623c840488eb) (w 0x14a20b0c47902c1 0x125423644cd8462 0x109e1d9842688db 0xc2a24ac47f0d65))) (q (q (w 0x5c163430b811e 0x57c3c64017858a 0x8f419385511066 0x174434786bf054e) (w 0x5d4101415f8926 0x9520bac44707ae 0x8042e8425588a2 0x72412a88788403)) (q (w 0xf343b38093010e 0x1ea42ec85d1032e 0x2fc153849302be 0x1afc3c3884a82bf) (w 0x124c0fb85d10c5e 0x6cc40a84910892 0x27442841978672 0x6743178487021a))))) (q (q (q (q (w 0x205424884490336 0x46c09581c5013b 0x124c2ec87670c0a 0x7de0d984910892) (w 0x219212ac33f08ad 0x534243884b021a 0x9540ce809d0c5e 0x11240fb82af06f2)) (q (w 0xf2440a83b3076a 0x12440cb86050366 0x211c24f85d10a5a 0x124c2e786830d56) (w 0x27615380150c9a 0x121c425810d10cd 0x67412a41978766 0xabc1bc81970c5e))) (q (q (w 0x211c04e8003025a 0x173c29686830d56 0xf2424f84930ba2 0x20540d9864d076a) (w 0x124400a82bf0892 0x57c323409d854e 0x193404e84330756 0x12da04ec421002a)) (q (w 0x194a0afc4a10612 0x3020cbc65f002a 0xecc2028249046a 0x1e0426c40c18916) (w 0x1c6407982e483ef 0x155432540f3817e 0x9563ed819d013a 0x14b4025809310e1)))) (q (q (q (w 0x1bba157c5690aea 0x159c347852d02b2 0xabc38c859f0b32 0xde408e8121023e) (w 0xa9c2bf81cb06fa 0x24c068411d817e 0x5640ca40d18096 0xabe0d181a108a2)) (q (w 0xb9600a803b0ca9 0xabe0e382af0395 0x18f423d868b0cb5 0x199c366861e8613) (w 0x2b422f80bf016e 0x16d40e843098612 0x21aa19fc51d0a4a 0xf6c14482430006))) (q (q (w 0xa141ed43ab8766 0x10161b08746850b 0x10860f488170945 0x111e0f481a104e1) (w 0x112634286831055 0x922110c22105ad 0x3f429e43498692 0x117e23c87c688af)) (q (w 0x126a251c8770965 0x742275c47909d2 0x7462af85650b62 0x178a277c70f0425) (w 0xdcc3e944fd890a 0xcdc19387328a0f 0x15c20a4c1490e0a 0xecc18b45218162)))))) (q (q (q (q (q (w 0xdcc34f82708a4f 0x214c3b445298f36 0x19ec26c82770dde 0x154601d86408a7b) (w 0xb1a110c3510441 0x16cc1b7455d865a 0x15be3b386928adb 0x4412680bb04d9)) (q (w 0xe6c06a82ab0552 0xb0c3cc8723019e 0x1764292832f011e 0x175c2d885d10d7e) (w 0x4f4168408f8926 0x9b61338418827b 0x181a0aec15d0369 0x8ba0dac32d066a))) (q (q (w 0xb94330422f849e 0xf0410f84168587 0xb961d984790a96 0x582023c0470ac9) (w 0xd9c225416184ea 0x1fda19ac3a304eb 0x105c11283c10226 0x4bc11c82430e7e)) (q (w 0x80c1eb83d5029a 0x11e40b043678766 0x88c13385fc82c3 0x30e1d980c30baa) (w 0xe8e02c84e30cb9 0x53e3b5814f095d 0x1daa017c49f005d 0xa72188c4ad0622)))) (q (q (q (w 0xab405e4419893e 0x112e06482f4855b 0xa5a23cc1f30a7d 0xc431744ad86c2) (w 0x193402c8640895f 0x1fb436b867a8a7f 0x148c41380f28ae3 0xcdc19386850d06)) (q (w 0x13543ba85470a9a 0x7bc15380bf012a 0x1ffa079c0150c9a 0x1d8c1e0807f0d22) (w 0x10ac21e815303f6 0xecc23e848b062e 0x11dc27187b6862f 0x69c05081c28aeb))) (q (q (w 0xacc17f82d48af3 0x294004457b88f6 0x21d2052c4ad013e 0x1cdc353458383d6) (w 0xbdc1b480ad09ba 0x6a43b542f185e2 0x1411241a98956 0x2b408d80ca800b)) (q (w 0x18217bc6a70e96 0xecc2458275073a 0x11a40e740618f82 0x138c1a984150f82) (w 0x11f40e742758606 0x9741d6439d8776 0xc54107425d86a6 0xc5621e84e8841f))))) (q (q (q (q (w 0x134a234c4f10a95 0xd2c15a84070376 0x34415741bb8952 0x177c28e876701a3) (w 0x1c64224859f0abe 0x1432157c2a7017e 0xf44276434b817e 0x12ae0fa81f687a3)) (q (w 0xd76326835d0c15 0x5aa276c6030c59 0x15ac321416b884a 0x11bc15982390506) (w 0x10962ac80090d52 0x122c354846f0511 0x15640048425039a 0x112c16d857a8513))) (q (q (w 0xc033c2b300ce 0x10960f0864c85b7 0x190c0e683410002 0xa24001806709e3) (w 0xf0425d831480cf 0xb640dc81c10ed6 0xc561d9847d0f6e 0x30621484450181)) (q (w 0x2ce23982cf0165 0x143616b81c10a95 0x13a40fe80b309a5 0x1434167816702a6) (w 0x11ac23982b50182 0xb8c282812f062a 0x11f43db80670766 0x111428640678512)))) (q (q (q (w 0x8dc11a82b509e2 0x13c2059c0670512 0x3061448067046e 0x3041d9831507ad) (w 0xa2403380430166 0x70417240678916 0x109c15a814d05b2 0xcf411a8043088a)) (q (w 0x11f41dd85590766 0xb92059c5750a1a 0xb640e081b9029e 0x12ac30440c188fa) (w 0x2fc1e8412f893e 0xf4202bc057025e 0x3f4080814f8696 0xb3c0b3819900ae))) (q (q (w 0x46c1d380c108e6 0x91c1ef827f0836 0xf6c17185050f8a 0xe42ba864d0166) (w 0xcf4286821f0f92 0x7342ac848b0766 0x2ce23e80670776 0x17d42b3820f0685)) (q (w 0x4640e181e309b2 0x106c3f8814d00da 0xf402183d70e1a 0x11f4245803907b6) (w 0x90c12d82650006 0xb5c239846f044e 0x11f41dd80a70a2a 0x9d4326849f0166))))))) (q (q (q (q (q (q (w 0xf60018067039a 0x1922021c47d0f6d 0x158434786450a92 0x1b624f81f50422) (w 0x1b432640c18c0a 0xf430283bb04ea 0x19c0e680b308fa 0x2084399403d8c5e)) (q (w 0xa740af84d904b2 0x1584355869b0d1e 0x8442dd84470abe 0x78c0fd816d093e) (w 0xf2405f80c104d2 0x1b6326847d0776 0x189432f82f90cc5 0x11f41dd81cd00da))) (q (q (w 0x70c12481e30c9a 0x11cc15a82b30442 0x2435480a90046 0x2cc23e8559007a) (w 0x18bc03381cd04ea 0x18ac1fb829c8047 0x127c3be84ed0c52 0x7341a983550c9a)) (q (w 0xeda01ec47d0776 0x69c101876b02a2 0xecc245800906fe 0xe40cc805680cf) (w 0x122c1d983710836 0x5a4035814e80af 0x3d402b81110782 0x109c143803f0236)))) (q (q (q (w 0xf7c1b88039046a 0xb34222850900ce 0xf41d980c30e7e 0x734245839f0742) (w 0xd441a2847d0776 0x10c1a9864d06aa 0xfe1a0865c807b 0x101a021c1cd040d)) (q (w 0x17f41e082cd036e 0x11f424584bd098a 0x10c3e084e90766 0x6dc1884057807a) (w 0x10f42f180a302a6 0x149c1d9847d0856 0x19c358835c80cf 0x16ea035c257063e))) (q (q (w 0x5ac018862d09da 0x5943db806b06ba 0xf418f847d00ae 0x15e31781cd0046) (w 0x9ec0a6826d02e9 0x1ae21483d50406 0x70c28a80270b59 0x78c035847108de)) (q (w 0xc7c32682490b76 0x1ae23e848b039a 0x190c358842900cd 0xf423e87b700d6) (w 0x19c23e841280cf 0xd84053834d06be 0x18bc011803d00ae 0xd9c445886a8047))))) (q (q (q (q (w 0x1084251403d8766 0x214c3b2841f086a 0x1584355868f09b2 0x63424f875d0abe) (w 0x193431f86210c92 0x15e3178023039a 0xdbc3bc841f0b89 0x10e021862e80cf)) (q (w 0x26c13c86c70e75 0xbbc2d883750bc2 0x158c2b286df0d0a 0x176c109841b0abe) (w 0x18fc321818d0d62 0x10c035c6210c92 0x11f43db805709c6 0x10e31781cd0046))) (q (q (w 0xfc02bc1e10c85 0x188201fc62f0c9a 0xb8432180318062 0x7340b2839d007e) (w 0x185201fc62f0086 0x10f42f18113018e 0x11f43db86b106ee 0x7341ce864306d2)) (q (w 0x7341ce864280db 0x17dc01c806e8167 0xe4404080e90012 0x103405686e08073) (w 0x14942d883970072 0x17d42f9818b0ece 0x98401084dd0dbe 0x13ec3164039844a)))) (q (q (q (w 0x54c39580390c46 0x44c0e081b7037a 0x10fc21e85fd0bc6 0x1ac420d84410856) (w 0xe7403c806d0166 0x1edc0e6848b02ca 0xe629383b308fa 0x4bc2f181c1062d)) (q (w 0x784358841b087a 0xe4326847d0f6e 0x594011862f007e 0xc4c18b406d8086) (w 0xc2c114860b05c6 0x194431380bf055e 0xe4326806d0cba 0x5943db803f0766))) (q (q (w 0x7340118043073a 0x1c62011c62f08fa 0x1d9c39a81cb0afa 0x2fc26c85f50be2) (w 0xe42b785f48073 0xd2201cc0bf09b2 0xd2c07e80e706b2 0x1d9c292868f01a2)) (q (w 0x13642fa85ef0ace 0x127c01c86250c9e 0xfc01c812e807f 0x10a4215815300fe) (w 0x734293848b0836 0x8c1828313093e 0xe6317847d0766 0xecc245833500c1)))))) (q (q (q (q (q (w 0x20142a5403f89ce 0xe400181bd0782 0x584326803f06fe 0x11f424584e7039a) (w 0x8c18283b30c5e 0xfe1d984688073 0x6dc3b583bf0755 0xf412282bd007e)) (q (w 0x7341bf800708fa 0x134201ec48b0766 0x77c2078357037a 0x10bc25482488087) (w 0x21ca030c097099e 0x6f403083470982 0x8942a585fd036e 0xc01e88010086))) (q (q (w 0xecc23e837f000e 0x18fa01ec1cd0916 0xf41b380438496 0x11f424581cd0932) (w 0xe401183050c5e 0xf618086428073 0x8a01cc0230072 0x26c39e4061807a)) (q (w 0x1d0c0c085e104f2 0x1b62b387670a4a 0x17d43b385e10239 0x127c15384d90b4a) (w 0xa40b6813080df 0x5240ac85690eb6 0x1a14347852d0abe 0xf6408d81cb0aa6)))) (q (q (q (w 0xdf424f83c90836 0x17d2014c22906f2 0xa426c806f08a6 0xffc3774029855e) (w 0xdf41bc880f10a6 0x1a3c1fe85f5093e 0x188412a85530ece 0x15fc324877f07de)) (q (w 0x188424f802880df 0x15fc0378433039a 0xa632080bf0c5e 0x1914014824b0c99) (w 0xa631f80610072 0x8c01483030c85 0x109406280008053 0xa431f82ff0c82))) (q (q (w 0x601186490aaa 0xc601480310c5d 0x149c24a842b1099 0x73401883b30d62) (w 0x18bc00a864909c2 0x17d201cc0010052 0x16ec26c81f300da 0x21840004061893e)) (q (w 0x106c030406f8052 0xcb401886210d62 0xa400080390c9a 0x631781cd00de) (w 0x13fa01cc1e10051 0x18fc0c6859b008e 0x425886210c0a 0x6d42aa8031076a))))) (q (q (q (w 0xa4011803901c6 0x9e404d8586808f 0x84c2b182ef002e 0xfe421d85ae802f) (w 0x5a030c6c70522 0x18840c6806101ee 0x1ac420d83b50002 0xe401485550062)) (q (w 0x2ec08f81ca802f 0x1862a985550c42 0x185411b80d70011 0x24c409406f860a) (w 0x2062ae807f810e 0xe52043c1810e21 0x2c403a830d0872 0x1d604384f70346))) (w 0x4bc41b0e9d 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136904700723252),(2,116561924366483),(6,8120533014),(9,10331401704357599756293),(10,16979255381),(11,616563959642302520811437277236),(13,128450877253388956818538501),(15,51682885140499),(16,14228693133),(17,136904701575220),(18,9003042556543971393685),(20,136904700592180),(21,102769025258302657396310036),(22,170432422879279),(23,8389492789),(24,9187519005576879849524),(25,1153060608063275196),(26,1819516378173382709),(27,1121523314164293729),(28,1121523309197582388),(29,139102516093015),(30,136903762042976),(31,9187577554025397723300),(32,9076798002144061571207),(33,16980295892),(34,1585335794821341201),(35,1121523311278268468),(38,224857711657009),(39,1139547611433017559),(43,15033409623),(44,139103724535895),(46,77380587606848379209236637),(47,53199193144132843315757192),(48,228715129110535),(49,5570371591),(51,14610330266468212146252),(52,33852062992223840661471248),(53,75264487748623469748322472),(54,1950127363832774697),(55,4685791281173183748191697618632734),(56,68727060881461),(57,4026966045),(58,2531946060412827605756525707213871236350384833586597511172),(59,571997517233665424539738333316),(60,1085494519158989007),(61,8120967199),(62,12081062043),(63,841837009335653207689404784646),(64,6896328780478113830777872777314310),(67,1819630175210799145),(68,1139547610023633084),(69,274744867983368198),(70,8389042205),(71,66526963736605),(75,25637543995),(76,15436906617),(77,153937332477957),(78,8120885333),(79,1139529467276009619),(81,8707894651365021622478),(82,76473745542069733964357766),(85,98966516703367),(92,115466326014411075037618198),(94,14647975850252555231250),(99,8523395679932774604932),(101,8523395679381877997718),(102,77380587498748243787415740),(107,968373436358566035),(108,1139531116677685405),(109,1121518367771648213),(110,56631157473327),(112,1135032458745421865),(113,136903762026582),(117,1153060606586691772),(119,1531277205727518788),(120,11363649242107862130708),(121,56080932184117),(124,9002984002601855197205),(125,138548935106652),(130,15436030065),(132,13503521126143398363185),(138,810742502202318983),(139,9335151509363719110844),(146,6913007703),(155,9076820523440733208726),(156,188022595969046),(157,51177001973772329043757186844962398214),(158,871612556682206555181035462676),(159,139103053717710),(161,2302000),(162,20804059167),(165,37478951172067865758367772),(170,1441321209106374676),(172,1711543788650840109),(174,11363685274753373151252),(177,140754200223957),(178,1139547611097522392),(179,8449626698792509481108),(188,12987016795678822875185),(189,1031448573777313925),(191,27716272159),(192,21475221545),(196,62125964107796),(202,2140020493476518051844),(203,1139536064413335652),(212,76473745609631424755228819),(215,222105442885678),(216,436900847075950640),(217,16108011641),(221,42041825443646537109557233356562145445),(232,176478126530639),(236,170428396429350),(238,224851335888900),(240,8389402711),(251,8188182588),(252,193520556793885),(255,51681073471508),(256,13909408032113662918716),(260,222122824572981),(261,108312969494662),(262,68723033915428),(266,175924880678941),(269,1139537714687090857),(270,139103322218702),(279,7139715218935050295962471324303388),(281,8191327264457945768071),(288,224306412503116),(295,193520556818509),(297,1117009262599110697),(302,633901773527669425848832401568),(303,1153060609405583580),(309,194069977014277),(312,4026941462),(313,1139534415213011124),(316,18790817799),(318,9445746396616225054880),(322,74357793419942394532192454),(325,68725986787357),(330,1585329197751697425),(331,1121517267924459668),(333,4501501001627026997318),(334,68727664902204),(336,12839492374438441811996),(342,119998506430757941471944733),(344,14351972260597132320786),(348,9076811514592278274183),(353,1139537163924217958),(360,102769025298838902803120148),(363,990910679573102740),(365,41376907169992315957571039317567520903),(366,73752924623188422783451269),(367,9261364524272049627284),(371,11474325221644538396692),(372,1013428127954018461),(373,20737638510),(375,3449113),(376,74356907868128918664757301),(377,1076479072627450006),(378,8523368657784918950023),(379,11438021779274065297461),(381,74357461301979076927676551),(388,1135044011738538108),(391,117108525670534),(396,210023567122598),(397,222657614962764),(415,154487893975119),(423,66526963810396),(434,102770058244436240212721684),(437,227064654274647),(439,217709812637772),(449,29017724957496355706208286),(453,69219231389185426411004063),(455,20805214246),(465,77682819084264536679022688),(468,77380144799411770892746909),(472,1040457422299537541),(481,129757741613220),(483,130857387319462),(489,3221405716),(493,9076879075184429613254),(494,1837521980522930254),(500,15435964457),(501,15436029993),(502,15301812337),(510,1878069770868924493),(511,1711436586065633325),(512,170431214927919),(514,9335020892328060952733),(515,75566940564456010818404530),(516,1013431426824708302),(522,1139547610023633044),(524,8389492796),(534,9445818463005819134127),(539,47834460635174),(545,1139543212379906212),(546,1031444175731146949),(548,227054990180374),(549,8523368657784919023751),(550,33854018585804027250196524),(555,77379554463061318959358109),(556,391859901523525685),(558,76473819383094722090934476),(559,1121528813736173783),(561,14020088513048997437500),(563,8389042198),(566,9335174033409237024981),(570,9187491975735597891741),(572,1842040971165384750),(590,9445872508951536099516),(594,25636380763),(598,9335174015816043831444),(599,1026874047126208553),(604,114856402354971225879183420),(607,32988906012692),(613,222656809050118),(614,8523413694331284504783),(618,169330495422517),(619,1720442134777831503),(623,68725986607135),(629,76171514222287810461434072),(631,210028196741167),(633,810733704968315012),(634,213858904293420),(635,222652312633348),(636,9002984003701568995476),(638,1062976521022120100),(640,8523404687681584226503),(641,30829748429675369062522886),(642,1121523316177813670),(643,68727597703255),(644,8523409190731657134287),(645,9076811514592278274246),(647,9076784491345179041942),(648,3318029),(651,3547409),(652,1139542110049312935),(653,210014103674911),(656,767553956336838364962102632452),(657,3514649),(658,3547417),(659,1085494519158710445),(660,53332152909846),(661,3006759),(662,15385147574503235821645),(663,3252519),(664,30829305680793252013326340),(665,945823973447362953716724760607),(666,9335137994716412084388),(667,222657145061452),(668,75264524615086170844102863),(669,14647120165776485146642),(670,7748189990481018785880279144153132),(671,127007955779708),(674,167681563672652),(677,1121523316177797284),(679,3547445),(680,139102583955577),(682,16711491636),(685,73752592536779443454517405),(691,3547457),(693,1121527164602957921),(694,436901395757719556),(696,8389378101),(697,3318109),(699,15052948535398095282194),(700,9002970478057132163219),(701,1121517267924459716),(704,991292),(705,34156249986663389705224245),(707,3136320334185749331972),(710,1040457422433755271),(713,1139534415213011092),(717,16912711741),(721,123709890928846),(723,15384967400829514850324),(728,3514721),(729,26642407428),(731,1837530776884428881),(732,9445872513900143747292),(733,8389361724),(735,9445872510600199495868),(738,60479649857616),(740,1860040527677202491),(741,224868919058440),(742,609136020532996765652402487430),(745,16107118633),(749,6510305365),(752,2539539),(754,1531305793096949828),(757,9335025395928627847325),(758,193520556793941),(766,1121526065091354820),(768,210014841978902),(780,1121523316177084485),(793,436900847076155412),(796,1080962874132307989),(829,25636610142),(831,114860497212369227316109380),(833,3383639),(834,3383607),(835,9335020888480306946205),(836,3556950036),(837,5704687638),(838,9076770979996407218326),(839,3416445),(845,27716730902),(846,23019110422),(849,4026966036),(851,20804182038),(853,3383679),(856,1121527164602982497),(858,1139547611097399511),(859,1153058410315129045),(860,27716960350),(861,8188051516),(862,1139534415213011077),(863,3416405),(864,991280),(865,210027525054511),(867,1585329197751640141),(869,25692699239112873404039188),(872,222105241526313),(873,3579082728199984545812),(879,7382745136),(881,21542354982),(882,3355836454),(883,20804157471),(884,169330495365156),(886,139104663568468),(887,3320765255823988736044),(888,16712114228),(889,117107988676660),(891,23690199062),(894,121510330744989),(895,3416373),(896,9445872508949925167261),(897,3514709),(900,1080987062784270432),(901,25636356147),(902,9076879075184429351078),(903,210014908588079),(906,8389599342),(910,2547772),(912,208915598639164),(915,25636356155),(917,74357940935341591244529842),(919,1720568579890094159),(920,169328817643540),(921,33854018585810625662386222),(924,67076517937190),(928,139100905971886),(929,21475860539),(930,29140413816854),(932,210014908981327),(933,20804182054),(935,25636487227),(936,1387155418031472676),(937,208915598770268),(938,1153058410315161816),(939,8389304373),(940,218254266122244),(947,3547447),(948,33853944789827131569438764),(949,9224493560170953719986),(952,125350030385157),(954,68725651447861),(955,217707194990636),(956,217709342736460),(961,5704687647),(962,67076518010909),(964,115455884166449796097622060),(965,1475820599486753849348),(967,9003002018649834406021),(968,27716730918),(969,9187469459386929922181),(970,4026712084),(974,6510272560),(975,15435866153),(977,1548409),(978,3539065),(983,9335178530960543547549),(984,9076770979996205965462),(986,20804182047),(988,436895897663012893),(990,8389361717),(991,1878068121400131637),(992,1153058409308528856),(995,1121530463808921815),(997,1139543212245663908),(998,9076770979996205637767),(999,1153060609539760344),(1003,11363649242107861958661),(1006,1135039063399170237),(1007,1139547611433017560),(1008,1099008066954502340),(1016,131957436039345),(1018,1837528577726980174),(1020,2793783),(1028,9187519004480455884934),(1030,9335174030110769184956),(1034,16107995257),(1038,46733271146546),(1041,11363505130768278126597),(1042,18790645779),(1046,25300754502),(1047,9445872513899338244253),(1048,224854221955118),(1049,1711436585126027349),(1050,5838962741),(1051,7382769751),(1052,20804231206),(1053,34155733477832074415423532),(1056,9076901588234093125782),(1060,1008905279020638229),(1063,224855832305670),(1065,210014909112367),(1066,76473450434700800018735264),(1070,9076883578784056729766),(1073,9445872502353861918877),(1078,127006881923183),(1086,21475762193),(1087,1035953273653952553),(1090,9445872502354197463197),(1091,16108011561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693017,get4 s2693017 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693017 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15403a804b0035 0x8f414a80870a22 0x25c04384cb0206 0xfec2fe83c1042e) (w 0x1c0c2f3883307ea 0x184040858b0b22 0x11f42b085ab0bde 0xecc1da80010c5e)) (q (w 0x37c01480310d62 0xe42aa8621008e 0x6e00b82a9047a 0x1a3c07786191065) (w 0xa400b801b0d7e 0x5e01c85550062 0x6e0ca86e3010d 0x1d9c28286e700dd))) (q (q (w 0x25c0a985f502fa 0x18c265801b03ae 0xb2c22a82ab0126 0x85c0138111058a) (w 0xfd41fd85fd0782 0x38c1c9862f08fa 0x188402386b10766 0xe42aa80310d7e)) (q (w 0x1d4c01180290002 0xdd41ca401b8d1e 0x5c146801b0b56 0x18fa00bc0290002) (w 0xcb400b401b81c6 0xa401180390036 0xe4c0358030802f 0x5400084330052)))) (q (q (q (w 0x5e00b82bf0c9a 0x1a6c3ce85a902f1 0xc605f8373106e 0x8c01880170035) (w 0x18bc0e680290002 0xe3409b856a8003 0x1c0412485010852 0x78c0f6860501b2)) (q (w 0x1a2c25f8615015a 0x67424584e10f06 0x16400d809501c6 0xc043218001035a) (w 0x63c09d80d4802f 0x155c37286ff0a46 0xbdc08d80238aa6 0x2540c4819d0196))) (q (q (w 0x1a2c05d80b1015a 0x1d9c28181c48053 0xc6438685f502da 0x9241b184cf0066) (w 0x4cc01480370a02 0x11dc24583c9039e 0x78c04a818901c6 0x36434580bb03ca)) (q (w 0x67440e81ed0c0a 0xc0432180170c92 0x16400d87830c2a 0xa624c8001035a) (w 0x12fc14685370069 0x6742f686c70732 0x6b402c801b012a 0x190c00b86490002))))) (q (q (q (q (w 0xce01483690602 0x84c05d816f0a05 0x56c06780398f22 0x13543a880f10e4e) (w 0x16a42b3854f0d56 0x6741e480330b6a 0x6b402c801b012a 0xce01483690002)) (q (w 0x1c9c0ad80390d35 0x159426a875101e2 0x147429186ff0d56 0x2540ce83c90a3e) (w 0x16400d80330002 0xa41b48001035a 0xecc14286b08067 0xa417680330c8a))) (q (q (w 0x122c1808643002e 0x1e2c0c18776802f 0x35405880bb0b66 0x56c067821303ca) (w 0x13543a880f10fae 0x1a1437f85230abe 0x2540ce85530aae 0x40d680590cbe)) (q (w 0x16c41ee813c8053 0x15941ba86bf05de 0x84c36f85610ac6 0x14c40ee816f02e6) (w 0x1a9c0e285e10176 0x6741e480f10fae 0x6b402c865f012a 0x4d428140338002)))) (q (q (q (w 0x84c06a81eb0d86 0x6740e2821103ca 0x12c400b853e8073 0x1ca00bc001035a) (w 0x454098404783da 0xa0c21785050282 0x101a025c001035a 0x92202ac2b50952)) (q (w 0x6ac02a80a3081e 0x18615b81a880ab 0x21b2031c7f90591 0x2426e87cd046e) (w 0xacc06d878f06d2 0x1ae00b84770916 0x7143b385f50c82 0x40d68059033a))) (q (q (w 0x1be1b08017013e 0xb6a039c0170f9d 0x79425f4075846e 0x2403a86408103) (w 0xe4c00081ad00b2 0xed41b08017013e 0x11bc159880880eb 0x1d400b80030f26)) (q (w 0x18fc037811b06c2 0xc02386048007 0x1d9c3da40038002 0x1ac30d806f8bea) (w 0x29404f83610896 0xe8c15980470c16 0xc31f807309c6 0xe00b8001035a)))))) (q (q (q (q (q (w 0x15ec00480770889 0x4fc2c683b100d7 0xacc1d984cd039e 0x1cc27183a30cd2) (w 0x1d600b8001035a 0x1a22023c0470001 0x29404182f5015a 0x5c023860d095a)) (q (w 0x6b402c865f0566 0x1c02a40478002 0xf6c218823902a2 0x18400440078766) (w 0x10bc3868153025a 0x40d6848b000e 0x86c1d9801702ca 0x4fc03540078762))) (q (q (w 0x1c15984cd0b1a 0xecc35881cf0762 0x40d68075008e 0xe001863f002e) (w 0x46c0e4821700c5 0x141415280ad0a96 0x8c426682f30096 0xecc0018095033a)) (q (w 0x40d681cf0436 0x113c1754007802e 0xfc08186cb0dd2 0xafc0ce8217000a) (w 0xb74004841b012a 0xf6c01b84770fe2 0x122c00186b1000e 0x6b40e7858d0766)))) (q (q (q (w 0x1600b81650002 0xc74355836909b9 0x1dac374807d0a8e 0x131425d81030492) (w 0x142fe854b081e 0xdc16e80090576 0x163400383db0fe2 0xc0b284770916)) (q (w 0x73c358841b0766 0x5c00081ad0f82 0x140c0b6870c800b 0x1d2a003c3c90236) (w 0x2c405d80070046 0x62440e868b03ca 0x73c09980050cc6 0x1640ce848b0766))) (q (q (w 0x25400b8165035a 0xe2002c0030002 0x1bfc35585230ac2 0x2ec01985470a9a) (w 0x2541e4868b0052 0x1e00080050006 0x16cc0ee85b700cd 0x2c42ed87710432)) (q (w 0x113c35c40238176 0x31c365854706d2 0x67400581070fae 0x19c19586d28017) (w 0x2c2d981dd0b6e 0x25432286150046 0x2ec05885db0f06 0x59400086490d16))))) (q (q (q (q (w 0x1c0028003002e 0x160d681ce8007 0xc03984e30c85 0x1d5c00040038c9a) (w 0x99c2bd40078006 0x1dc22282490146 0xacc1d884cd0012 0x18fc2c683b305fe)) (q (w 0x40d681cf000e 0x8341dc84188017 0x194c00081ef033a 0xa5c18f85ba802f) (w 0x2c00b84bf0106 0xc0ce800703de 0x2b423340078002 0x5e0ce881c8017))) (q (q (w 0x2003c0070c81 0x1c00180bf08ce 0x3cc1e681c88003 0x135422c85470d0a) (w 0x193405f819d03de 0x20ec2e24003802a 0x142a003c41d01ba 0x210424d4023891a)) (q (w 0x111416a4029891a 0xde037851a8067 0x18ba01cc2e90c5d 0xe1c29c403f814e) (w 0x100c22287e0808f 0x69c317404b890a 0x16627386b680ab 0x18ba030c1c30c5d)))) (q (q (q (w 0x6fc31740638142 0x1ae054862e80cf 0x18ba037c4830c5d 0x121c31740738912) (w 0x1de0d2862e80eb 0x74a03ec10d0c5d 0x6f43174087835a 0x286102862e812f)) (q (w 0x18ba051c7410c5d 0x35c31740a78bd6 0x2ce28c862e8153 0x18e2060c1ad1091) (w 0x6b427940c3835a 0x31e0d68272818b 0x2aa065c1670c5d 0x101431740ab835a))) (q (q (w 0x35e2bc862e81a3 0x18ba06ec5270c5d 0x156c31740e38376 0x44007836481cf) (w 0x19640008654801f 0x19ec13b83828023 0x1b92074c49f09b2 0x1b1a077c123030a)) (q (w 0xdd418d83dd04d6 0x79441884f7000e 0x2c405d8189035e 0x1a2c2ed8095103a) (w 0x11dc236849a800f 0xacc24280328163 0x7a423c40f185fa 0x1a0c17782ac81e7))))))) (q (q (q (q (q (q (w 0x84407ac55f0ac6 0xccc19283730ef2 0x3dc0e8821081ef 0x7e4127878881ef) (w 0x149419f86ab0b6a 0x4060c082150a3a 0x2f200fc085003d 0x21600f80f50202)) (q (w 0xea207ac49f0a65 0x1bc43e3410181fa 0x5600a864c8207 0x64402d82930025) (w 0x1504289836f03ba 0x4e158853b0aee 0x12e202dc19d0e89 0x10b405141078d1e))) (q (q (w 0xc8c1cb410d898e 0xae411d411186da 0x8e24683010046 0x44e1bd83810481) (w 0x8e00082470045 0xae165824d0055 0x1f7a08ac5e500c1 0x3cc089411d891a)) (q (w 0x133c075845c8227 0x3362408353019a 0x118a075c0f9096d 0x1a3c33f40f98942) (w 0x4cc002411f8d7e 0x25e04b880c800b 0x2c2091c5550c41 0x2c623084970b72)))) (q (q (q (w 0x1a096c2170f71 0x124a003c19d01de 0x13bc07940ef8402 0x11408882410b02) (w 0x1aac2ec8567093e 0x124c2eb85b10b9e 0x1f603e8620808b 0x3ce31f832f0c09)) (q (w 0x221a088c3e10c8d 0x3ac398412f8002 0x182075c6ff0d1e 0x9dc22641318de6) (w 0x4d6228870b09b2 0x190a09bc6ab01d1 0xacc02080090d7a 0x4f623b83088277))) (q (q (w 0x8ca06bc07301ad 0x1cc0734141871a 0x526296801481cf 0x38a098c0730261) (w 0x1324086406f80de 0x3e049800e81c7 0x1882049c1930c41 0x144310405380a6)) (q (w 0x436094862080a3 0x1882094c12b0c41 0x43c310410b8216 0x4ae0a38620821f) (w 0x75208cc1330231 0x55c00641338266 0x2dc0a3c2130422 0x1d403e83c4829f))))) (q (q (q (q (w 0x1a6387806882a3 0x72c0d081730269 0x127c26c83ff038e 0x56e0398060826b) (w 0x1cc20a1c1430b95 0x2c014415f83de 0x1bc409e867b06d2 0x2e18084e70f8e)) (q (w 0x20d2014c301008d 0x1734346404783de 0xecc087817a827b 0x58611184f8821f) (w 0x1d9c34786ab0269 0x4d62ec85d10b9e 0x1b4209ec2b30279 0x4a442e41659072))) (q (q (w 0x38c24e87ca82cf 0x1f41e140e380fa 0x104408583c082d3 0x134120410b88fe) (w 0x5560aa8520809b 0xf0410b84710229 0x4561fa80750786 0x3bc2e88217020d)) (q (w 0x78c08a40ef8926 0x172c03286c0820f 0x1764292828f0482 0x47a08ac2930926) (w 0x1f7208fc3f5042e 0x1dc395416b84c6 0x13dc265882482df 0x10040aa80ce82eb)))) (q (q (q (w 0x14c00440cf833a 0x53c30d405180a2 0x9a412440538ace 0x586242816082ab) (w 0x1163a1804500d1 0x11fc20181170f95 0x21a034c0990c9a 0x67c04040878922)) (q (w 0x1b7c146804c8103 0x2040ff85830b8a 0x1bfc35f800e822f 0xf4c0a185610b66) (w 0x14dc3bc804d0412 0x204195832107ba 0xdd408b400f812a 0x2541958321001e))) (q (q (w 0x1c040aa86ee801f 0x78c2df81e303d6 0x1740b680810d46 0x1362708477012a) (w 0x192c026800f0c91 0x3e18f83210656 0xb84270801b0935 0x192c246800f0dda)) (q (w 0x185414086868037 0x191401b82f1043e 0xacc32383e1083a 0x36c2bd82ff0c92) (w 0x4246801b0c7e 0x3e18f800f0c96 0x2ac09e401b81e6 0xbfc14b8793018a)))))) (q (q (q (q (q (w 0x123400d804d8566 0xc7c007864b0002 0x6e05b8270801f 0x119c2b880910ad9) (w 0x17619881ef0d46 0x17ba00dc19d0035 0x11ec1b484db01d6 0x7bc15980db05fe)) (q (w 0x1743264091893e 0xe341c5400f801e 0x1234000804c80bb 0x58c3e38650809b) (w 0x19a2055c47709c2 0xd400d40c5818e 0x1743ef861b0cda 0x6e1b482ff091a))) (q (q (w 0x6c06387090189 0x432380db0af6 0x6c02786508037 0xa842b980ab091a) (w 0x37c007831f0962 0xda40f781fe8037 0x185c05b8466806b 0x8c124829f08ae)) (q (w 0x1944180802909ce 0xd432640918122 0xd606d82970106 0xd400880710cad) (w 0xc7c00d864d0122 0x3c3214011801e 0xd6180811c8037 0x6e246804f0035)))) (q (q (q (w 0x57c027c1370a8d 0x193406082e101da 0x169c41181dc8107 0x2d405787f50dfe) (w 0x8443ca83810ac2 0x20c30d802f03fe 0x193419b832703de 0x3c008801b0182)) (q (w 0xe941b485708107 0x139c0118249053e 0x1aac29e40298052 0xa2048c55f07f6) (w 0x13c26a40298602 0x13e07682e103de 0x1aac37f815d01e9 0x844040855f0ac2))) (q (q (w 0x7bc061861d005e 0xfdc04840ab80e2 0x25401782110102 0x127c02780ab0ce6) (w 0xa601481ef0002 0x153c3df82c102bd 0x20a017c5f50bde 0x193419383370052)) (q (w 0x3c18f80110036 0x13401a86508023 0x234303401b8c9a 0x193200dc04d0036) (w 0x2a014c643006a 0x117c30683af005e 0xce424f80010c1e 0xbc0388610805f))))) (q (q (q (q (w 0x190c01483390c1e 0x4007831f0036 0x922007c64b0022 0xe2407e810110aa) (w 0x24c02f401189ca 0xbec08780088037 0xbea014c2b3091e 0xe1c078402f891e)) (q (w 0x9342c34035870a 0xb1c165839b0032 0x1bfc35f85b50dd2 0x6604a851f0a4a) (w 0x1ec4287813f0065 0xbfc31f40338566 0x1c323404d8c96 0x192c02686490002))) (q (q (w 0x13632583010c86 0x123405280c90065 0x504004404f88ee 0x2b402d860480bf) (w 0xf843228033009e 0x107424680370c2a 0x11dc32480010c8e 0x1c31f40338c96)) (q (w 0x4323804d0066 0x1912003c6490c96 0x123400383e109d6 0x43238393009a) (w 0x1932003c6490c96 0x1c432340338f7a 0x1f7c32680378002 0x192c3218649091a)))) (q (q (q (w 0xd2003c007009a 0xca026c3870812 0x5a019c2ff0d6a 0x1d5c326880d03c6) (w 0x33a00bc0330c7e 0x159c3b3854f0fae 0xdd400c82d10b2a 0x1a2404086330176)) (q (w 0x191431f8095033a 0x5c01980010c8e 0x5c01e86b4802f 0x1dd400586508033) (w 0x7bc39085df0d56 0x5c01980190c9a 0x1e007864b000e 0x1902005c45b05bd))) (q (q (w 0x2fc02d400f800e 0x191a00bc605001e 0x49432140198002 0x4aa00cc0190067) (w 0x190201ec8630126 0x13e003864b0032 0x97202dc22f072d 0xf2038c0cd01ca)) (q (w 0x11d415183bd00a2 0x97c13e83ad105e 0x394086846108ca 0x1c404488850eaa) (w 0xc0c04f84e306b6 0x19340028415061e 0x18fc3258017009e 0x160038641002a)))))))) (q (q (q (q (q (q (q (w 0x192400280370c95 0x1adc1a980b0800b 0x18fc325864d000a 0x11c0074007809e) (w 0xc0074007800e 0x11c3264003800e 0x3c002800309c2 0x16432140038c96)) (q (w 0x108c115829a800b 0xb0c33a400786fa 0x5e0178008801f 0x42001c0870005) (w 0x1e4025401181b2 0xf60b98732806f 0x11e19b832701d1 0x12e00180a10f5d))) (q (q (w 0x13e0a9800302dd 0x1e40b38151088a 0x1d424783b301ba 0xb4c0ad40518006) (w 0x11c43d1800300d2 0x100c02887cb02d2 0x166001864d00fa 0x15406b84c3080d)) (q (w 0x13f41e2805d0052 0x18540d9848f0766 0x1f403a864300f6 0x6ca014c0030566) (w 0x18c01a813b091e 0xe4c2c9835305fa 0x193402c80030052 0x56a014c64d0aa2)))) (q (q (q (w 0xfc05080a708e6 0x1bc22140358006 0xc201848f006e 0x17400b403787d6) (w 0x174a00bc2b30446 0xa6014864d006e 0x2e1b0800b0095 0xa601485510c99)) (q (w 0x58201bc0030245 0xdc325404b80d6 0x192a02cc02900ab 0x1ad444340298052) (w 0x1934014800105fe 0x1f429a405980b2 0xfc005405d8006 0x19c044400b8006))) (q (q (w 0x191a033c003082a 0x19c00c40338066 0x193401480590c82 0x13f40b583c48033) (w 0x1f400c84b100ea 0x56402240298006 0x127c32384d70d82 0x159c320864300a2)) (q (w 0x1aac2e8868f0bb2 0x192400c84930b9e 0x54406b801680b3 0x1ec1d980290c2a) (w 0xf9c32086430c8e 0xc02c843300fa 0x1d240228212802f 0x1a3c2ec856702b2))))) (q (q (q (q (w 0x124c2e786ab0ba2 0x15c00c4029893e 0x5fc1c14017802e 0xca419d83cb0abe) (w 0x16ec10886bb0846 0x191c302859b03ee 0x19040288039093e 0xc1c980190962)) (q (w 0x12a022c0170c92 0xf3c323404b8006 0x13641b584490396 0x17643b380bf093e) (w 0x14624985cf0d56 0x7da022c0450032 0x12c42cd829d086a 0x643208039093e))) (q (q (w 0x11400c80510006 0x1da200bc64b002e 0x4cc00b404584a2 0x2a402f86fc802f) (w 0x14600182b301ce 0x1442cd828b0c09 0x190c09084df0c2a 0xdc00084b10c8e)) (q (w 0x6400b82ff0096 0xc7c25880fa8097 0x8c01c804d01b6 0xc00b80190096) (w 0xc09180168047 0x8e01186408097 0x39a026c12f002d 0x14232800306aa)))) (q (q (q (w 0x78400b80010066 0x72a002c0230032 0x2fc090859b0e3a 0x8c25880050c8e) (w 0x5c00c804b0002 0x141818032800b 0x1601180170002 0x16002804d0095)) (q (w 0xc07781070ea5 0x66002863e802f 0x1d3c090872f0211 0x844368816503b6) (w 0x642011c5c10426 0x172c0938049083a 0xf7429787590a86 0x764397836f0636))) (q (q (w 0x52c0ed87270e9e 0xc0ab832d0656 0x16dc2a181908097 0xac08a884f0996) (w 0x12c1a7839b06ea 0x23c01681570176 0x17b40a382110bc2 0x14943b385670426)) (q (w 0x1aac2e886bf0bb2 0x124c2eb85b10b9e 0x8a025c0190057 0x26c0ba8213031a) (w 0x1aac2d8804b04f2 0x175c2b387670a4a 0x6424985d90b9e 0xe6c1b680448047)))))) (q (q (q (q (q (w 0x17d4259872f072e 0x7cc03685b50bd2 0x192a022c49f0b76 0x47c1e040238046) (w 0x12e0018075078a 0x13600181230045 0x12c0308553071d 0x1d4012800300ea)) (q (w 0x1812025c003000a 0x78c05083c3025a 0x19344068403012e 0x8c00c8003000a) (w 0xdc196804480a3 0x8c02883b50032 0x444380368033 0x4ba00cc0230032))) (q (q (w 0x64011804d0866 0x8e00180608033 0x18a01fc003007d 0xc03540458006) (w 0x1460018072809b 0x1da02bc00300e9 0xc05040598006 0x18600180a280bf)) (q (w 0x52a031c0030151 0xc05940678006 0x1ae00184ae80d3 0x32a01cc0030071) (w 0xc068406d8006 0x1c6001810280df 0x1f2039c00302a1 0xc09840758006)))) (q (q (q (w 0xe00180e280ef 0xa03cc0190c85 0x139402e821d0532 0x5a001c0790c9a) (w 0x1a3c355814f008e 0x17442e785670d7e 0x1431f84930bb2 0xc32580178032)) (q (w 0x1e422f82e100ea 0xc22f81328007 0x27431f400380f2 0xc023c0050c82) (w 0x14021864c80bb 0x1afc0a4807e8087 0x72c116855305ce 0x15203ec0bf086e))) (q (q (w 0x48403e405580ba 0x18fc32082a7000e 0x191c24f8005076a 0x10c02a864b0002) (w 0x512001c00300ba 0x1c540748277007a 0x1922003c49f09b6 0xf61f980038006)) (q (w 0xdc32581050005 0x54c02c80228087 0x3fc00d80610047 0x21f40a785fb0c2a) (w 0x124c08585d90ace 0x9403c80030c9a 0x98c112801d0042 0x1cc02b80750782))))) (q (q (q (q (w 0x6e02183b3000a 0x8c4094804f0491 0x8624783d507ae 0x8e03481290045) (w 0x8c38681770255 0x6c33c810b0042 0x74012848f006e 0x1d41e08263044a)) (q (w 0xc219800500ae 0x6e02183b300e6 0x3a425a88530225 0xcdc193868f0bea) (w 0x12c39c85530ece 0x46c00b8659038a 0x534036870d0336 0x12c424f84170fba))) (q (q (w 0x1cc1fa82630036 0xecc24780250782 0x15c03a80370086 0xc2198019000a) (w 0x5e01e800585c2 0x1600283e90005 0x5c00280010c95 0xdc3258005808e)) (q (w 0x14097864a802f 0xe0018433002e 0x16325807b0c29 0x1433780530f49) (w 0x1ac014864c800b 0x82c03b40178006 0x106c04c83c7005e 0x1c9c3a7811b06d2)))) (q (q (q (w 0x1b0c0ab806703b2 0x1d9c35582130422 0xacc2ec85cf0ace 0x17c03784930006) (w 0x6625880df00c6 0x22c0c8804901a9 0x13d405d85b30a82 0x55c0f3800d0eee)) (q (w 0x1aac10982110d86 0x173c2b387670a4a 0x1814249800d8bb2 0xc03580170032) (w 0x4a00bc0050c96 0x18fa009c00300d6 0x14ac0844017802e 0x4c2e483af024e))) (q (q (w 0x7643a787270e5e 0x2ec0ab8067094e 0x8442f0802d094a 0x145c35585b1028e) (w 0x342b387670a4a 0x1b042ec85cf0bae 0x199432f80290926 0x14076806b002e)) (q (w 0x22002c6430006 0xfb2004c045009a 0x1632580050006 0x190c001806b0055) (w 0x1940694005800a 0x157c28e83990426 0x192a009c69b0dee 0x9c08c4005800a))))))) (q (q (q (q (q (w 0x6601b8004802f 0x6e00181110c89 0x21fc001806b0031 0xc00c80050002) (w 0x4e41378544800b 0x1a741cc8191049e 0x4c0ab81710dee 0xdcc3ce88370a52)) (q (w 0x1912009c005017e 0x102c00b40198006 0xd84005803505ae 0x2f43bc400b8006) (w 0x5e127801500b6 0x7600180e10cf1 0x61c0f880f70361 0x129c3c2402186e6))) (q (q (w 0x16c425280168047 0x15940e886ab05de 0x1ddc0c0855f0ac6 0x841b9801f0046) (w 0x2a00bc373010a 0x5c309803f060e 0x14170801d0076 0x2c01d86768017)) (q (w 0x2e0098005003a 0x2c3268253032d 0x1400982e1002a 0x141c002400b8006) (w 0x12005c00b0c96 0x2e00580010066 0x1600580310009 0x190a005c3e5006d)))) (q (q (q (w 0xb43604005800a 0x4e24985d90ece 0x53a008c35b0021 0x5630a85d90ace) (w 0x5432680110c09 0xfc42498005001a 0x7a4226400d8032 0x564003823f01f2)) (q (w 0x1a3c1fe86ab0026 0x17442e785670ece 0xe4c24987150bb2 0x1e24f8019000a) (w 0xda416c80410011 0x123c28486bb0b46 0xbf401c80990b36 0x1c31f80510566))) (q (q (w 0x34258849f07c6 0x19040018019000a 0x192c003c003102a 0x16320800500e2) (w 0x19dc000800b0ce5 0x1600c8007000a 0x20b41e7836b001d 0xb8405f86010396)) (q (w 0x173c35585d90ece 0x2fc05c8134800f 0x173c35585d90ece 0x1c00c80050926) (w 0x1632580050926 0x43cf4007806e 0x1600c8007000a 0xe325800307da))))) (w 0xc000801b0009 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h16 h27 h28 h32 h36 h44 h52 h58 h59 h63 h64 h92 h100
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2693017 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1543,(R Z2776 u53 53),Z3916⟩,⟨Z455,(R u101 Z1995 101),(R u121 Z2978 121),Z455⟩,⟨Z818,Z2255,Z3333,Z818⟩,⟨(R u32 Z1187 32),(R u63 Z2402 63),Z3670,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z68 65),Z1756,(R u63 Z2815 63),(R (R Z4022 u36 36) u100 100)⟩,⟨Z495,(R Z2058 u100 100),(R u57 Z3111 57),Z495⟩,⟨(R u27 Z945 27),Z2330,Z3434,(R u27 Z945 27)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2477,Z3746,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2894,(R (R Z4104 u36 36) u100 100)⟩,⟨(R u27 Z528 27),Z2124,Z3192,(R u27 Z528 27)⟩,⟨(R u92 Z1017 92),Z2354,Z3545,(R u92 Z1017 92)⟩,⟨(R u92 Z1328 92),(R Z2589 u116 116),Z3824,(R u92 Z1328 92)⟩⟩,⟨⟨Z335,(R u101 Z1936 101),(R u121 Z2935 121),Z4126⟩,⟨(R Z697 u16 16),Z2170,Z3301,(R Z697 u16 16)⟩,⟨(R u85 Z1107 85),Z2374,Z3615,(R u85 Z1107 85)⟩,⟨(R u85 Z1493 85),(R u52 Z2648 52),Z3874,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1547 u96 96),Z2793,Z3951⟩,⟨Z469,Z2009,(R u121 Z2982 121),Z469⟩,⟨(R Z906 u17 17),(R u37 Z2278 37),Z3340,(R Z906 u17 17)⟩,⟨(R u32 Z1197 32),Z2415,Z3706,(R u32 Z1197 32)⟩⟩,⟨⟨Z88,Z1765,Z2838,Z4026⟩,⟨Z505,(R u57 Z2070 57),(R u121 Z3137 121),Z505⟩,⟨Z968,Z2339,Z3460,Z968⟩,⟨(R u121 Z1280 121),Z2484,Z3758,(R u121 Z1280 121)⟩⟩,⟨⟨(R u12 Z152 12),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2909,(R (R Z4110 u36 36) u100 100)⟩,⟨Z556,(R (R Z2141 u44 44) u58 58),Z3204,Z556⟩,⟨(R u21 Z1050 21),Z2359,Z3564,(R u21 Z1050 21)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2594,Z3833,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨Z400,Z1958,(R u121 Z2939 121),Z4133⟩,⟨Z722,(R (R Z2195 u44 44) u59 59),(R (R Z3314 u96 96) u127 127),Z722⟩,⟨(R u85 Z1112 85),Z2382,Z3620,(R u85 Z1112 85)⟩,⟨(R u32 Z1504 32),(R u52 Z2654 52),Z3879,(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2797,Z3957⟩,⟨(R u12 Z473 12),Z2025,Z3052,(R u12 Z473 12)⟩,⟨Z927,(R u101 Z2307 101),Z3378,Z927⟩,⟨Z1205,(R Z2432 u127 127),Z3712,Z1205⟩⟩,⟨⟨(R u1 Z100 1),Z1808,(R (R Z2856 u117 117) u127 127),Z4039⟩,⟨(R u27 (R u12 Z515 12) 27),(R Z2086 u33 33),Z3158,(R u27 (R u12 Z515 12) 27)⟩,⟨(R (R Z983 u81 81) u91 91),Z2343,Z3505,(R (R Z983 u81 81) u91 91)⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3762,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z173,(R u37 Z1908 37),(R u57 Z2925 57),Z4115⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z2154,Z3208,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u85 Z1066 85),Z2366,Z3572,(R u85 Z1066 85)⟩,⟨(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2636,Z3859,(R (R u92 (R Z1442 u91 91) 92) u96 96)⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1962 37),(R u121 Z2943 121),Z4146⟩,⟨Z754,Z2217,Z3321,Z754⟩,⟨(R u21 Z1133 21),Z2387,Z3639,(R u21 Z1133 21)⟩,⟨(R u32 Z1514 32),(R u52 Z2662 52),Z3883,(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1729,(R Z2804 u117 117),Z3971⟩,⟨Z479,Z2045,(R u92 Z3097 92),Z479⟩,⟨(R Z932 u81 81),(R u101 Z2320 101),Z3401,(R Z932 u81 81)⟩,⟨(R Z1230 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3718,(R Z1230 u96 96)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1813 u97 97) u100 100),(R u52 Z2871 52),Z4046⟩,⟨(R u12 Z519 12),(R u121 Z2102 121),(R (R Z3184 u58 58) u64 64),(R u12 Z519 12)⟩,⟨(R u52 Z999 52),Z2348,Z3521,(R u52 Z999 52)⟩,⟨(R u92 Z1317 92),(R u52 Z2554 52),Z3816,(R u92 Z1317 92)⟩⟩,⟨⟨(R Z323 u5 5),(R u37 Z1913 37),(R u121 Z2930 121),Z4121⟩,⟨Z648,Z2166,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z648⟩,⟨(R u21 Z1080 21),Z2370,Z3579,(R u21 Z1080 21)⟩,⟨(R u21 Z1452 21),(R Z2643 u116 116),Z3864,(R u21 Z1452 21)⟩⟩,⟨⟨(R u65 Z440 65),(R u37 Z1973 37),(R u121 Z2974 121),Z4165⟩,⟨Z776,Z2221,Z3326,Z776⟩,⟨(R u85 Z1166 85),(R u63 Z2394 63),Z3663,(R u85 Z1166 85)⟩,⟨Z1525,Z2767,Z3900,Z1525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1544,Z2790,Z3943⟩,⟨Z459,(R u101 Z1996 101),(R u121 Z2979 121),Z459⟩,⟨Z883,Z2261,Z3334,Z883⟩,⟨(R u32 Z1190 32),Z2404,Z3689,(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z69 65),Z1758,(R u63 Z2823 63),Z4023⟩,⟨Z502,(R Z2060 u100 100),(R u57 Z3112 57),Z502⟩,⟨(R u27 Z954 27),Z2332,Z3437,(R u27 Z954 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2479,Z3747,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1889 101),(R Z2906 u116 116),(R (R Z4105 u36 36) u100 100)⟩,⟨(R u27 Z531 27),Z2126,Z3193,(R u27 Z531 27)⟩,⟨(R u92 Z1020 92),Z2355,Z3550,(R u92 Z1020 92)⟩,⟨Z1339,(R Z2590 u116 116),Z3825,Z1339⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1937 101),(R u121 Z2936 121),Z4129⟩,⟨Z698,(R (R Z2191 u44 44) u59 59),Z3302,Z698⟩,⟨(R u85 Z1108 85),Z2375,Z3616,(R u85 Z1108 85)⟩,⟨Z1500,(R u52 Z2649 52),Z3875,Z1500⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1601 u91 91) u96 96) u127 127),Z2794,Z3952⟩,⟨(R u12 Z470 12),Z2011,(R u121 Z3027 121),(R u12 Z470 12)⟩,⟨Z922,(R u37 Z2287 37),Z3341,Z922⟩,⟨(R u32 Z1199 32),Z2421,Z3707,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z90 1),Z1782,Z2839,Z4030⟩,⟨(R Z506 u76 76),(R u57 Z2074 57),(R u121 Z3138 121),(R Z506 u76 76)⟩,⟨Z969,Z2340,Z3495,Z969⟩,⟨(R (R Z1282 u81 81) u91 91),Z2485,Z3759,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u12 Z155 12),Z1905,(R Z2910 u116 116),(R (R Z4111 u36 36) u100 100)⟩,⟨(R (R Z559 u76 76) u91 91),(R (R Z2143 u44 44) u58 58),Z3205,(R (R Z559 u76 76) u91 91)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2361,Z3566,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u52 Z2601 52),Z3835,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z401,(R u37 Z1959 37),(R u121 Z2940 121),Z4134⟩,⟨Z723,Z2198,Z3317,Z723⟩,⟨Z1128,Z2383,Z3632,Z1128⟩,⟨(R u32 Z1511 32),(R u52 Z2656 52),Z3880,(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2799,Z3958⟩,⟨(R u12 Z474 12),Z2026,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u12 Z474 12)⟩,⟨Z929,(R u101 Z2310 101),Z3385,Z929⟩,⟨Z1214,Z2435,Z3713,Z1214⟩⟩,⟨⟨(R u1 Z103 1),Z1809,Z2859,Z4040⟩,⟨(R u12 Z516 12),(R u121 Z2093 121),(R (R Z3179 u58 58) u64 64),(R u12 Z516 12)⟩,⟨Z989,Z2344,Z3510,Z989⟩,⟨(R (R Z1312 u28 28) u58 58),(R u121 Z2516 121),Z3763,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z179,(R u37 Z1910 37),(R u57 Z2927 57),Z4116⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z2161,Z3209,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2367,Z3574,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),Z2639,Z3860,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96)⟩⟩,⟨⟨(R u1 Z421 1),(R u37 Z1969 37),(R u121 Z2944 121),Z4150⟩,⟨Z759,Z2218,Z3322,Z759⟩,⟨(R u21 Z1142 21),(R u63 Z2388 63),Z3645,(R u21 Z1142 21)⟩,⟨(R u32 Z1515 32),(R u52 Z2665 52),Z3885,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨Z61,Z1732,Z2806,Z3972⟩,⟨Z484,Z2046,(R Z3099 u116 116),Z484⟩,⟨Z936,(R u101 Z2322 101),Z3417,Z936⟩,⟨Z1235,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3719,Z1235⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1814 u97 97) u100 100),(R Z2883 u64 64),Z4047⟩,⟨(R u27 (R u12 Z520 12) 27),(R u121 Z2106 121),Z3186,(R u27 (R u12 Z520 12) 27)⟩,⟨Z1001,Z2349,Z3522,Z1001⟩,⟨Z1319,(R u52 Z2557 52),Z3820,Z1319⟩⟩,⟨⟨(R Z326 u5 5),(R u101 Z1932 101),(R u121 Z2931 121),Z4122⟩,⟨Z656,Z2167,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z656⟩,⟨(R u21 Z1081 21),Z2371,Z3602,(R u21 Z1081 21)⟩,⟨(R u21 Z1456 21),(R Z2644 u116 116),Z3866,(R u21 Z1456 21)⟩⟩,⟨⟨(R u65 Z446 65),(R u101 Z1985 101),(R u121 Z2975 121),(R u65 Z446 65)⟩,⟨Z805,Z2222,Z3327,Z805⟩,⟨(R u85 Z1167 85),(R u63 Z2398 63),Z3665,(R u85 Z1167 85)⟩,⟨Z1532,Z2768,(R (R Z3906 u36 36) u100 100),Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1545,Z2791,(R (R Z3949 u36 36) u100 100)⟩,⟨(R u12 Z460 12),(R u101 Z1998 101),(R u121 Z2980 121),(R u12 Z460 12)⟩,⟨Z898,(R (R Z2271 u76 76) u100 100),Z3337,Z898⟩,⟨(R u32 Z1191 32),Z2409,Z3697,(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1760 u97 97) u100 100),(R u63 Z2824 63),Z4024⟩,⟨Z503,Z2064,(R u63 (R u57 Z3117 57) 63),Z503⟩,⟨(R u27 Z956 27),Z2333,Z3439,(R u27 Z956 27)⟩,⟨(R u121 Z1268 121),Z2482,Z3752,(R u121 Z1268 121)⟩⟩,⟨⟨Z141,(R u101 Z1891 101),(R Z2907 u116 116),(R (R Z4106 u36 36) u100 100)⟩,⟨(R u27 Z532 27),(R (R Z2138 u44 44) u58 58),Z3198,(R u27 Z532 27)⟩,⟨(R u92 Z1023 92),Z2356,Z3551,(R u92 Z1023 92)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R Z2591 u116 116),Z3829,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z372,(R u101 Z1938 101),(R u121 Z2937 121),Z4130⟩,⟨Z709,(R (R Z2193 u44 44) u59 59),Z3304,Z709⟩,⟨(R u85 Z1109 85),Z2377,Z3618,(R u85 Z1109 85)⟩,⟨(R u32 Z1501 32),(R u52 Z2651 52),Z3876,(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z2795,Z3953⟩,⟨(R u12 Z471 12),Z2019,(R u121 Z3028 121),(R u12 Z471 12)⟩,⟨Z924,(R u37 Z2291 37),Z3351,Z924⟩,⟨(R u32 Z1200 32),Z2426,Z3708,(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z91 1),Z1785,Z2842,Z4032⟩,⟨Z512,(R u57 Z2076 57),(R u121 Z3150 121),Z512⟩,⟨Z972,Z2341,Z3500,Z972⟩,⟨Z1288,Z2487,Z3760,Z1288⟩⟩,⟨⟨(R u12 Z158 12),(R u37 Z1906 37),(R Z2911 u116 116),(R (R Z4112 u36 36) u100 100)⟩,⟨(R u12 Z567 12),Z2148,Z3206,(R u12 Z567 12)⟩,⟨(R u85 Z1060 85),Z2362,Z3569,(R u85 Z1060 85)⟩,⟨(R u92 Z1435 92),(R u52 Z2604 52),Z3854,(R u92 Z1435 92)⟩⟩,⟨⟨Z402,(R u37 Z1960 37),(R u121 Z2941 121),Z4137⟩,⟨Z724,Z2201,Z3318,Z724⟩,⟨Z1129,(R u63 Z2385 63),Z3635,Z1129⟩,⟨(R u32 Z1512 32),(R u52 Z2658 52),Z3881,(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2802 u117 117),(R (R Z3969 u36 36) u100 100)⟩,⟨(R u12 Z475 12),Z2031,(R u92 Z3085 92),(R u12 Z475 12)⟩,⟨(R Z930 u81 81),(R u101 Z2313 101),Z3388,(R Z930 u81 81)⟩,⟨Z1215,(R (R Z2456 u44 44) u64 64),Z3715,Z1215⟩⟩,⟨⟨(R u1 Z104 1),Z1810,(R u52 Z2860 52),Z4041⟩,⟨(R u12 Z517 12),(R u121 Z2096 121),(R (R Z3180 u58 58) u64 64),(R u12 Z517 12)⟩,⟨Z995,Z2345,Z3517,Z995⟩,⟨(R (R Z1314 u28 28) u58 58),Z2541,Z3764,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R Z271 u5 5),(R u37 Z1911 37),(R u57 Z2928 57),Z4117⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z2164,Z3210,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1077 21),Z2368,Z3575,(R u21 Z1077 21)⟩,⟨(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),(R Z2641 u116 116),Z3861,(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96)⟩⟩,⟨⟨Z429,(R u37 Z1970 37),(R u121 Z2945 121),Z4152⟩,⟨Z772,Z2219,Z3323,Z772⟩,⟨(R u85 Z1156 85),(R u63 Z2390 63),Z3651,(R u85 Z1156 85)⟩,⟨(R u32 Z1516 32),Z2753,Z3886,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1735 u33 33) u36 36),(R u63 Z2811 63),Z3977⟩,⟨Z491,Z2047,Z3105,Z491⟩,⟨(R u27 Z941 27),Z2325,Z3432,(R u27 Z941 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2472,Z3722,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 Z1875 37),Z2887,Z4048⟩,⟨(R u12 Z521 12),(R Z2112 u97 97),Z3187,(R u12 Z521 12)⟩,⟨(R u52 Z1008 52),Z2352,Z3524,(R u52 Z1008 52)⟩,⟨(R u92 Z1325 92),Z2586,Z3821,(R u92 Z1325 92)⟩⟩,⟨⟨Z333,(R u101 Z1933 101),(R u121 Z2932 121),Z4124⟩,⟨(R Z670 u69 69),Z2168,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R Z670 u69 69)⟩,⟨(R u21 Z1083 21),Z2372,Z3613,(R u21 Z1083 21)⟩,⟨(R u85 Z1487 85),(R Z2645 u116 116),Z3868,(R u85 Z1487 85)⟩⟩,⟨⟨(R u65 Z449 65),(R u101 Z1986 101),(R u121 Z2976 121),(R u65 Z449 65)⟩,⟨Z807,Z2250,Z3328,Z807⟩,⟨(R u85 Z1168 85),(R u63 Z2399 63),Z3666,(R u85 Z1168 85)⟩,⟨Z1533,Z2770,Z3908,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1546,Z2792,Z3950⟩,⟨(R u12 Z463 12),(R u101 Z2000 101),(R u121 Z2981 121),(R u12 Z463 12)⟩,⟨Z903,(R (R Z2274 u76 76) u100 100),Z3339,Z903⟩,⟨(R u32 Z1193 32),Z2413,Z3701,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1761 u97 97) u100 100),(R Z2829 u53 53),Z4025⟩,⟨Z504,(R u57 Z2067 57),(R u63 (R u57 Z3118 57) 63),Z504⟩,⟨(R Z959 u17 17),Z2335,Z3456,(R Z959 u17 17)⟩,⟨(R u121 Z1271 121),Z2483,Z3756,(R u121 Z1271 121)⟩⟩,⟨⟨(R u12 Z149 12),(R u101 Z1895 101),(R Z2908 u116 116),(R (R Z4107 u36 36) u100 100)⟩,⟨Z551,(R (R Z2140 u44 44) u58 58),Z3200,Z551⟩,⟨(R Z1038 u116 116),Z2358,Z3563,(R Z1038 u116 116)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R Z2593 u116 116),Z3830,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R Z375 u16 16),(R u101 Z1939 101),(R u121 Z2938 121),Z4131⟩,⟨Z720,(R (R Z2194 u44 44) u59 59),Z3307,Z720⟩,⟨(R u85 Z1111 85),Z2379,Z3619,(R u85 Z1111 85)⟩,⟨(R u32 Z1503 32),(R u52 Z2652 52),Z3878,(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2796,Z3954⟩,⟨(R u12 Z472 12),Z2020,(R u121 Z3039 121),(R u12 Z472 12)⟩,⟨Z925,(R u101 Z2304 101),Z3352,Z925⟩,⟨(R u32 Z1202 32),(R Z2429 u127 127),Z3710,(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1788 u33 33) u36 36),Z2851,(R (R Z4038 u36 36) u100 100)⟩,⟨(R u12 Z513 12),(R u57 Z2080 57),(R (R Z3155 u117 117) u127 127),(R u12 Z513 12)⟩,⟨Z981,Z2342,Z3501,Z981⟩,⟨(R (R Z1310 u28 28) u58 58),(R u57 Z2490 57),Z3761,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R Z164 u36 36),(R u37 Z1907 37),(R u57 Z2924 57),Z4114⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z2152,Z3207,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1062 85),Z2365,Z3570,(R u85 Z1062 85)⟩,⟨(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),Z2613,Z3858,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96)⟩⟩,⟨⟨Z405,(R u37 Z1961 37),(R u121 Z2942 121),Z4138⟩,⟨(R (R Z749 u16 16) u31 31),Z2205,Z3319,(R (R Z749 u16 16) u31 31)⟩,⟨(R u21 Z1130 21),Z2386,Z3637,(R u21 Z1130 21)⟩,⟨(R u32 Z1513 32),(R u52 Z2660 52),Z3882,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1712,(R Z2803 u117 117),Z3970⟩,⟨Z478,(R Z2034 u36 36),(R u92 Z3088 92),Z478⟩,⟨(R Z931 u81 81),(R u101 Z2316 101),Z3399,(R Z931 u81 81)⟩,⟨Z1221,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3716,Z1221⟩⟩,⟨⟨Z113,Z1811,Z2869,Z4042⟩,⟨(R u27 (R u12 Z518 12) 27),(R u121 Z2100 121),(R (R Z3181 u58 58) u64 64),(R u27 (R u12 Z518 12) 27)⟩,⟨(R u52 Z996 52),Z2346,Z3519,(R u52 Z996 52)⟩,⟨(R u92 Z1316 92),(R u52 Z2553 52),Z3773,(R u92 Z1316 92)⟩⟩,⟨⟨(R Z298 u69 69),(R u37 Z1912 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4120⟩,⟨Z645,Z2165,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z645⟩,⟨(R u21 Z1078 21),Z2369,Z3578,(R u21 Z1078 21)⟩,⟨Z1447,(R Z2642 u116 116),Z3863,Z1447⟩⟩,⟨⟨(R u65 Z434 65),(R u37 Z1972 37),(R u121 Z2973 121),Z4162⟩,⟨Z775,Z2220,Z3325,Z775⟩,⟨(R u85 Z1159 85),(R u63 Z2392 63),Z3661,(R u85 Z1159 85)⟩,⟨Z1519,Z2764,Z3896,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1755,(R u63 Z2814 63),Z3979⟩,⟨Z492,Z2051,(R u63 (R u57 Z3106 57) 63),Z492⟩,⟨(R u27 Z944 27),Z2329,Z3433,(R u27 Z944 27)⟩,⟨(R u57 Z1242 57),Z2475,Z3724,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 Z1879 37),Z2893,(R (R Z4103 u36 36) u100 100)⟩,⟨(R u27 (R u12 Z522 12) 27),Z2117,Z3188,(R u27 (R u12 Z522 12) 27)⟩,⟨(R Z1010 u28 28),Z2353,Z3525,(R Z1010 u28 28)⟩,⟨(R u92 Z1326 92),(R Z2588 u116 116),Z3823,(R u92 Z1326 92)⟩⟩,⟨⟨Z334,(R u101 Z1934 101),(R u121 Z2933 121),Z4125⟩,⟨Z671,Z2169,(R u63 (R (R Z3237 u31 31) u59 59) 63),Z671⟩,⟨(R u21 Z1085 21),Z2373,Z3614,(R u21 Z1085 21)⟩,⟨(R u85 Z1490 85),Z2646,Z3873,(R u85 Z1490 85)⟩⟩,⟨⟨(R u65 Z450 65),(R u101 Z1987 101),(R u121 Z2977 121),(R u65 Z450 65)⟩,⟨Z812,Z2252,Z3331,Z812⟩,⟨Z1182,(R u63 Z2401 63),Z3668,Z1182⟩,⟨Z1536,Z2771,Z3914,Z1536⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
