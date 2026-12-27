import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2648364 : Store4 := (node (node (node (node (node (lf 155655) (lf 1053944579064430754) (lf 972894631594852500) (lf 12080775184)) (node (lf 11745239183) (lf 846777897163456660) (lf 17114603743) (lf 11274838056)) (node (lf 13745371906056) (lf 11732696719070832541742) (lf 139104127590573) (lf 17046683715)) (node (lf 123705863905425) (lf 14564237449) (lf 9445881521099197104318) (lf 123705863905425))) (node (node (lf 11074084997) (lf 15906218125) (lf 14564384981) (lf 92369177608216)) (node (lf 14161207443) (lf 106115288719541) (lf 9445746397716005191888) (lf 14362771542)) (node (lf 14698111123) (lf 17114325167) (lf 62129856716849) (lf 16913186902)) (node (lf 125906229469349) (lf 7315628109) (lf 3293443) (lf 125906229469349))) (node (node (lf 11208417415) (lf 35737416622121) (lf 1810525) (lf 11275624488)) (node (lf 117110136316053) (lf 12819341499) (lf 61029808136231) (lf 126456051843126)) (node (lf 14966595735) (lf 1597507) (lf 17114783975) (lf 15435956326)) (node (lf 96218610196615) (lf 16040730831) (lf 3178813) (lf 96218610196615))) (node (node (lf 92918464454789) (lf 864788446778294416) (lf 16980353237) (lf 1867811)) (node (lf 10268893319) (lf 139101174472885) (lf 7584161895) (lf 1736771)) (node (lf 1319065) (lf 125908377182341) (lf 1153060609606910172) (lf 1319065)) (node (lf 468400752277356552) (lf 15101206733) (lf 3211601) (lf 468400752277356552)))) (node (node (node (lf 1335429) (lf 7315267629) (lf 52232641372183) (lf 13087408144)) (node (lf 927837190414786694) (lf 3691298838) (lf 140202699579599) (lf 123156577386536)) (node (lf 119307280507029) (lf 106115691372719) (lf 1957999) (lf 1867988)) (node (lf 303139) (lf 1044953874094915720) (lf 141304359002305) (lf 303139))) (node (node (lf 11074183301) (lf 7449600047) (lf 14564384921) (lf 10201096216)) (node (lf 151734014066692) (lf 106115288719513) (lf 9445746397715736690848) (lf 1474667)) (node (lf 12684845205) (lf 35738289045536) (lf 508966138500743216) (lf 15033262176)) (node (lf 125905692565637) (lf 14832738501) (lf 3211529) (lf 125905692565637))) (node (node (lf 1122313) (lf 62125695639569) (lf 15101305051) (lf 12215148598)) (node (lf 117110136283269) (lf 16845856923) (lf 495453140528185382) (lf 12885450816)) (node (lf 14966546575) (lf 1630403) (lf 16577781943) (lf 1925232)) (node (lf 127004935774343) (lf 16040845519) (lf 3350935) (lf 127004935774343))) (node (node (lf 11342520453) (lf 12550856883) (lf 69825498701915) (lf 1925155)) (node (lf 118207768879239) (lf 12685058221) (lf 15638257893) (lf 15033172035)) (node (lf 10805780625) (lf 12027736546106338197510) (lf 1153060608667254972) (lf 10805780625)) (node (lf 8560081976655523119240) (lf 1008921229322190992) (lf 3260781) (lf 8560081976655523119240)))) (node (node (node (lf 1335443) (lf 7315365933) (lf 51682885550102) (lf 15302000656)) (node (lf 7674566190327676371080) (lf 101717107859607) (lf 1843297) (lf 11275206696)) (node (lf 7969822190145161576596) (lf 140200686117039) (lf 140203773452495) (lf 1736816)) (node (lf 1466531) (lf 1695949) (lf 141304291885248) (lf 1466531))) (node (node (lf 2617319431) (lf 16040468655) (lf 15101272217) (lf 123155503644696)) (node (lf 12147925139) (lf 101716973658265) (lf 130307497435301) (lf 17047126142)) (node (lf 14832279693) (lf 141300197695665) (lf 2023603) (lf 139653010145376)) (node (lf 8412526040113556504708) (lf 14832738445) (lf 3178789) (lf 8412526040113556504708))) (node (node (lf 9739988966106397196292) (lf 106114751783057) (lf 123709890928845) (lf 1335363)) (node (lf 30238247673863) (lf 106115557187765) (lf 131407143297191) (lf 123158187999296)) (node (lf 999903581619568782) (lf 14295867589) (lf 16980598971) (lf 17047576702)) (node (lf 127005875298439) (lf 62128917192783) (lf 3342663) (lf 127005875298439))) (node (node (lf 11342651529) (lf 99517816152213) (lf 69825364451415) (lf 1335408)) (node (lf 118209782145171) (lf 1564735) (lf 893035) (lf 15435874371)) (node (lf 15100813457) (lf 15503909063) (lf 8523595838) (lf 15100813457)) (node (lf 385069) (lf 14698602707) (lf 3309935) (lf 385069)))) (node (node (node (lf 2483101701) (lf 12684992677) (lf 9076770979996205891734) (lf 16912613392)) (node (lf 1543675923) (lf 9076653869361651925142) (lf 53332622835744) (lf 12886376512)) (node (lf 1269907) (lf 17114325179) (lf 1144045712696983758) (lf 15302574166)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 3187075) (lf 99517413531813))) (node (node (lf 10134560903) (lf 16040583343) (lf 14967087323) (lf 10201464856)) (node (lf 12147957909) (lf 833265998702641304) (lf 1062975421309026468) (lf 14228570166)) (node (lf 990895282853200012) (lf 9445602264933595545760) (lf 1859795) (lf 1867888)) (node (lf 56628540137479) (lf 6376005711) (lf 3195179) (lf 56628540137479))) (node (node (lf 9731907719) (lf 106114751733905) (lf 15101305037) (lf 14362001443)) (node (lf 47832446984199) (lf 139100906021045) (lf 9076843046387410583718) (lf 15772155968)) (node (lf 35736342700049) (lf 14295801989) (lf 141304224768189) (lf 35736342700049)) (node (lf 1384489) (lf 12396716465226540220432) (lf 3260747) (lf 1384489))) (node (node (lf 13758472325) (lf 846777897163571364) (lf 140202833862871) (lf 17046986878)) (node (lf 118209782145159) (lf 69823350956087) (lf 2056427) (lf 917571)) (node (lf 15100813465) (lf 127008023044231) (lf 140204578824383) (lf 15100813465)) (node (lf 1532077) (lf 117112149942421) (lf 83572547584016) (lf 1532077))))) (node (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 990909030104334484) (lf 100065222246416)) (node (lf 13892722831) (lf 1499191) (lf 140202699612375) (lf 13087604776)) (node (lf 17593863946248) (lf 106115691405495) (lf 139104127393965) (lf 17047249022)) (node (lf 123708011454617) (lf 1044953874766020804) (lf 9445881518900173848766) (lf 123708011454617))) (node (node (lf 13221568645) (lf 8707709976289488437388) (lf 119311441764505) (lf 12080840728)) (node (lf 14161240211) (lf 101717107974313) (lf 8302034753247350751392) (lf 15033860192)) (node (lf 14698373275) (lf 1581121) (lf 508967238281003088) (lf 139652339056726)) (node (lf 125905424130181) (lf 14027432133) (lf 3326211) (lf 125905424130181))) (node (node (lf 13355901063) (lf 62126769446957) (lf 191321265094732) (lf 1474595)) (node (lf 12147925125) (lf 16845873339) (lf 60480119693382) (lf 12214730806)) (node (lf 10403111055) (lf 565315) (lf 17114783959) (lf 16913317990)) (node (lf 127005338443943) (lf 14966972615) (lf 3277117) (lf 127005338443943))) (node (node (lf 9731907717) (lf 12282405043) (lf 16980353229) (lf 1867939)) (node (lf 12282175639) (lf 12953559213) (lf 62129454243881) (lf 1736899)) (node (lf 1319057) (lf 1630279) (lf 1153060609606910140) (lf 1319057)) (node (lf 97318121824421) (lf 14027432081) (lf 3178845) (lf 97318121824421)))) (node (node (node (lf 1597573) (lf 4094009381) (lf 6308945990) (lf 14228258832)) (node (lf 44532435656713) (lf 34088551759894) (lf 14967038159) (lf 15302197288)) (node (lf 101715094462601) (lf 12953575607) (lf 69826572574823) (lf 15436775526)) (node (lf 319523) (lf 1044953874766020744) (lf 141304358772929) (lf 319523))) (node (node (lf 13221666949) (lf 11879702695) (lf 15101272277) (lf 13087473688)) (node (lf 10268876947) (lf 101717107875993) (lf 9445746396616225063072) (lf 1925300)) (node (lf 14832328845) (lf 35738154827808) (lf 2056439) (lf 15772418144)) (node (lf 125906229436549) (lf 15906480325) (lf 3227913) (lf 125906229436549))) (node (node (lf 22541666164743) (lf 62126769446929) (lf 139103053766869) (lf 12885426211)) (node (lf 1237015) (lf 9224227824150620029082) (lf 131407277777095) (lf 13087801408)) (node (lf 855771900466610318) (lf 1728707) (lf 16577650871) (lf 2064491)) (node (lf 100617059360903) (lf 16040714383) (lf 3195205) (lf 100617059360903))) (node (node (lf 92919001391241) (lf 12282388627) (lf 53332690001999) (lf 1335403)) (node (lf 118209782161559) (lf 139100905971885) (lf 128108608659625) (lf 15033983072)) (node (lf 12953329817) (lf 14430101703) (lf 2089087) (lf 12953329817)) (node (lf 8560118005452542083208) (lf 14430150867) (lf 3309933) (lf 8560118005452542083208)))) (node (node (node (lf 1597587) (lf 11879686309) (lf 9076798002144061571270) (lf 126453501706256)) (node (lf 7674638256168252850316) (lf 135802505322663) (lf 53332690051153) (lf 16912810024)) (node (lf 7969822186296669536392) (lf 17114341567) (lf 140203773452463) (lf 2064596)) (node (lf 1859747) (lf 1679555) (lf 141304291655872) (lf 1859747))) (node (node (lf 4764917767) (lf 12819226791) (lf 1008925627905638552) (lf 15302066200)) (node (lf 14295408787) (lf 106115288604825) (lf 1062977070778040516) (lf 105565330604086)) (node (lf 846764701211852940) (lf 141300197695649) (lf 2056419) (lf 15436906598)) (node (lf 1368103) (lf 15906480269) (lf 3162407) (lf 1368103))) (node (node (lf 9740061023700435124228) (lf 106114751766697) (lf 139103322218709) (lf 1597603)) (node (lf 47830433718279) (lf 12953559227) (lf 9076870068535266394310) (lf 15302393920)) (node (lf 999903581619536014) (lf 15369609413) (lf 17114816731) (lf 2064496)) (node (lf 6715398561535624495238) (lf 62128917192781) (lf 3162443) (lf 6715398561535624495238))) (node (node (lf 9731940485) (lf 103916265447589) (lf 123710025195735) (lf 2064419)) (node (lf 12282159239) (lf 35738356244535) (lf 909419) (lf 15436636262)) (node (lf 15101075617) (lf 14430036103) (lf 69826371108926) (lf 15101075617)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 3252619) (lf 10994736881380318609442)))) (node (node (node (lf 2483200005) (lf 11611185293) (lf 9076798002144061472918) (lf 139647641436176)) (node (lf 10134659219) (lf 9076626847213796245654) (lf 53332488618016) (lf 1474627)) (node (lf 1532059) (lf 12819292335) (lf 1144045712696983726) (lf 126458199326806)) (node (lf 95119098552453) (lf 1679437) (lf 3195139) (lf 95119098552453))) (node (node (lf 11208302727) (lf 16040452239) (lf 14832853147) (lf 16912678936)) (node (lf 14295441557) (lf 864792845495894168) (lf 1062977070777794724) (lf 117659958689846)) (node (lf 990895282450497676) (lf 9445602264933595480224) (lf 1859763) (lf 2064612)) (node (lf 88859811084653856798556166) (lf 7449747535) (lf 3244331) (lf 88859811084653856798556166))) (node (node (lf 92919001325703) (lf 864788446912544936) (lf 16980386013) (lf 14362632278)) (node (lf 10268893331) (lf 16980091067) (lf 9076870068535266164902) (lf 12885819456)) (node (lf 53328528744465) (lf 15369543813) (lf 141304224653533) (lf 53328528744465)) (node (lf 468400752277372964) (lf 15101206735) (lf 3293515) (lf 468400752277372964))) (node (node (lf 918828891648401540) (lf 846777897163571348) (lf 15101321431) (lf 12080971816)) (node (lf 1253401) (lf 69823350956079) (lf 1941613) (lf 1597552)) (node (lf 12953329809) (lf 8486466157489704943750) (lf 9445881521099734106334) (lf 12953329809)) (node (lf 1433763) (lf 121510330671253) (lf 9663963152) (lf 1433763))))) (node (node (node (node (lf 1106053) (lf 3288703013) (lf 990910679573102740) (lf 105562780467216)) (node (lf 13892706439) (lf 4161200166) (lf 14967070935) (lf 14228455464)) (node (lf 17593863929864) (lf 12953575611) (lf 1067481769849749676) (lf 14363033686)) (node (lf 123708011454609) (lf 972891882010476680) (lf 9408965512754617893054) (lf 123708011454609))) (node (node (lf 11074117765) (lf 4228243495) (lf 15101272279) (lf 100065759117336)) (node (lf 7748434236364146507923) (lf 101717107974297) (lf 9445746397716005191840) (lf 1867956)) (node (lf 10805797013) (lf 35738289143856) (lf 508967238281003056) (lf 15302656096)) (node (lf 99517413499013) (lf 14832771277) (lf 3350935) (lf 99517413499013))) (node (node (lf 13356032135) (lf 35737416572945) (lf 123709890978005) (lf 1474723)) (node (lf 14295408773) (lf 16845889723) (lf 60480119693350) (lf 16912924726)) (node (lf 12819062935) (lf 581699) (lf 17114783927) (lf 139653412798566)) (node (lf 100616656707719) (lf 16040714439) (lf 3211583) (lf 100616656707719))) (node (node (lf 92919001325701) (lf 12550840499) (lf 1826911) (lf 15435874339)) (node (lf 14429659287) (lf 139101174472877) (lf 7047274537) (lf 14362001475)) (node (lf 1581217) (lf 56630687948871) (lf 1153060609606779068) (lf 1581217)) (node (lf 6789194545579406164104) (lf 123709085556881) (lf 3277149) (lf 6789194545579406164104)))) (node (node (node (lf 1335431) (lf 7315234853) (lf 6308945942) (lf 117657408552976)) (node (lf 114910844690577) (lf 105015777091751) (lf 17114587351) (lf 126455112319016)) (node (lf 6789122479188201341064) (lf 140200686117047) (lf 69826572574799) (lf 1736811)) (node (lf 1351843) (lf 1044953874766004360) (lf 141304224555201) (lf 1351843))) (node (node (lf 13221798021) (lf 12819243183) (lf 123709622493337) (lf 14228324376)) (node (lf 99516071190675) (lf 106115288703145) (lf 15504023779) (lf 1474672)) (node (lf 14832607387) (lf 106115557171377) (lf 2023651) (lf 15033303136)) (node (lf 6641602578041397330052) (lf 13758931085) (lf 3326217) (lf 6641602578041397330052))) (node (node (lf 22541666164741) (lf 106114751783081) (lf 14832853205) (lf 12886237248)) (node (lf 30238247673875) (lf 1548349) (lf 131407277777063) (lf 14228652096)) (node (lf 999887088542466190) (lf 1859779) (lf 17114833147) (lf 2064619)) (node (lf 127005875364007) (lf 8781650092566125265038) (lf 3227975) (lf 127005875364007))) (node (node (lf 10268844169) (lf 101716973740181) (lf 69825498701911) (lf 1925283)) (node (lf 12282159251) (lf 16980091061) (lf 15638257833) (lf 1867843)) (node (lf 15100813465) (lf 15503843527) (lf 8523726942) (lf 15100813465)) (node (lf 8560118009301034123400) (lf 14698586323) (lf 3342701) (lf 8560118009301034123400)))) (node (node (node (lf 873787397950718084) (lf 12685025453) (lf 8191327264458147414166) (lf 9664552976)) (node (lf 7674638256168252850312) (lf 7010591510958326464662) (lf 53332622934096) (lf 139649252048936)) (node (lf 7969822190145161576584) (lf 12819325111) (lf 131407143362735) (lf 17047388286)) (node (lf 1351717) (lf 1695939) (lf 141304157438144) (lf 1351717))) (node (node (lf 4765048839) (lf 11745419407) (lf 1794139) (lf 126454038577176)) (node (lf 117110136283283) (lf 864792845495992488) (lf 1062977070778040484) (lf 12214362166)) (node (lf 990879889287708812) (lf 7121298999747529801888) (lf 2056403) (lf 1867883)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 3309863) (lf 30239321546759))) (node (node (lf 84122371432583) (lf 97318390276241) (lf 15101305045) (lf 1736739)) (node (lf 47832447000599) (lf 139101174472891) (lf 9076870068535266394278) (lf 126456722931776)) (node (lf 999903581216882830) (lf 13758931077) (lf 17114816699) (lf 17046683760)) (node (lf 8486285992611741450374) (lf 62128917192721) (lf 3195211) (lf 8486285992611741450374))) (node (node (lf 11611021453) (lf 101716973625493) (lf 15101321435) (lf 2064547)) (node (lf 14429642887) (lf 69823350956091) (lf 1941739) (lf 1925187)) (node (lf 10805780625) (lf 15503777927) (lf 141304358985967) (lf 10805780625)) (node (lf 1433773) (lf 14698569875) (lf 3187075) (lf 1433773)))) (node (node (node (lf 2508919334607006007301) (lf 15906218149) (lf 9076798001593970114710) (lf 10200834072)) (node (lf 10403094675) (lf 9076653869361651826838) (lf 141302345490649) (lf 1597620)) (node (lf 1794203) (lf 140200551833775) (lf 1076488969238724782) (lf 15772336214)) (node (lf 125905692598437) (lf 6241787981) (lf 3227907) (lf 125905692598437))) (node (node (lf 13355786375) (lf 8781505959783715618958) (lf 14698569883) (lf 139648178307096)) (node (lf 99516071190661) (lf 864792845361676440) (lf 1892455) (lf 123157516910646)) (node (lf 990895282853150860) (lf 9445602264933327044768) (lf 1728691) (lf 17047519358)) (node (lf 88859811120685952352403462) (lf 14027448519) (lf 3309867) (lf 88859811120685952352403462))) (node (node (lf 10268778631) (lf 797232803100295312) (lf 139103053717709) (lf 15033172003)) (node (lf 100615582834835) (lf 106115557138605) (lf 9076870067985174806694) (lf 16913006656)) (node (lf 53330676293657) (lf 125908377247941) (lf 141304224653501) (lf 53330676293657)) (node (lf 468396903785332744) (lf 14027448465) (lf 3342667) (lf 468396903785332744))) (node (node (lf 9731956871) (lf 828761849185206420) (lf 140202833862863) (lf 100066832859176)) (node (lf 13745439023113) (lf 69823216705591) (lf 1639370194860736556) (lf 2064451)) (node (lf 15100813457) (lf 14564253893) (lf 9445881521099734106302) (lf 15100813457)) (node (lf 1532079) (lf 990910679573217476) (lf 10939924496) (lf 1532079))))) (node (node (node (node (lf 1204357) (lf 4094042157) (lf 1761367) (lf 9664225296)) (node (lf 13892968591) (lf 4161200150) (lf 17114587355) (lf 117659019165736)) (node (lf 88520954929301) (lf 140200686117051) (lf 1135037413930401964) (lf 15034122336)) (node (lf 1335331) (lf 1044949476048404616) (lf 141304359002337) (lf 1335331))) (node (node (lf 13221601413) (lf 7449468967) (lf 123709622509721) (lf 105563317338136)) (node (lf 1220629) (lf 106115288719529) (lf 9445746397716005126304) (lf 15436513382)) (node (lf 10403094669) (lf 35738289143840) (lf 508967238012370992) (lf 126458870415456)) (node (lf 125906229502117) (lf 15906513101) (lf 3178761) (lf 125906229502117))) (node (node (lf 7305658333200028598407) (lf 62126769446953) (lf 139103322218715) (lf 12214255651)) (node (lf 14295670933) (lf 12550824091) (lf 57181517430822) (lf 139650191573046)) (node (lf 14966546583) (lf 1614019) (lf 16577781975) (lf 917611)) (node (lf 127005875314855) (lf 13893165199) (lf 3326271) (lf 127005875314855))) (node (node (lf 10268778629) (lf 12148170899) (lf 53332690034775) (lf 15436374118)) (node (lf 100615582834823) (lf 16980123837) (lf 7584161833) (lf 14362894422)) (node (lf 1843361) (lf 56630687883271) (lf 1139548160517701820) (lf 1843361)) (node (lf 8560118009301034123428) (lf 15101206673) (lf 3318163) (lf 8560118009301034123428)))) (node (node (node (lf 1597575) (lf 4094009357) (lf 5839044630) (lf 123154966773776)) (node (lf 6493974569610265067656) (lf 105015777091735) (lf 17114587343) (lf 11275165736)) (node (lf 7969714099905612644488) (lf 12953575599) (lf 110621361574202983892762670) (lf 1925332)) (node (lf 1368227) (lf 12175328519692063703106) (lf 141304291885280) (lf 1368227))) (node (node (lf 7231862348606289805445) (lf 11879702671) (lf 14564368537) (lf 117657945423896)) (node (lf 117108257235091) (lf 106115288703129) (lf 130307766132901) (lf 2064564)) (node (lf 12684894357) (lf 141300197728441) (lf 2023635) (lf 16913268832)) (node (lf 8412490009117514285188) (lf 15906611405) (lf 3178773) (lf 8412490009117514285188))) (node (node (lf 22541666230281) (lf 97318524493969) (lf 16980353243) (lf 1597475)) (node (lf 47830433718291) (lf 173726931304492) (lf 131407143526599) (lf 117660629778496)) (node (lf 999903581619568790) (lf 178125984538690) (lf 16980599003) (lf 17046683755)) (node (lf 127005338427527) (lf 1712209) (lf 3293511) (lf 127005338427527))) (node (node (lf 11342585993) (lf 103915996995749) (lf 69825498701903) (lf 917539)) (node (lf 14429642899) (lf 16980091053) (lf 15638241449) (lf 1867971)) (node (lf 12953329809) (lf 13893165191) (lf 8523726910) (lf 12953329809)) (node (lf 8560118009301034107016) (lf 14295916691) (lf 3285391) (lf 8560118009301034107016)))) (node (node (node (lf 1409359877) (lf 15906250925) (lf 9076798002144061571222) (lf 9664593936)) (node (lf 7674638256168252833928) (lf 9076653869361651925158) (lf 53332622934048) (lf 12215287862)) (node (lf 7969822190145161560200) (lf 140200551866551) (lf 140203773255855) (lf 123159664394326)) (node (lf 1315075282931302404) (lf 1794243) (lf 3162371) (lf 1315075282931302404))) (node (node (lf 9597689991) (lf 16040452263) (lf 6376104027) (lf 15771828248)) (node (lf 10268876933) (lf 864792845495992472) (lf 1044961022799544484) (lf 13087719478)) (node (lf 990895282853200020) (lf 9445602264933595545776) (lf 2056371) (lf 1925348)) (node (lf 56628540153895) (lf 5436465223) (lf 3162411) (lf 56628540153895))) (node (node (lf 92918464454791) (lf 106114751766673) (lf 139103322218701) (lf 1736867)) (node (lf 47832446984211) (lf 12685107381) (lf 8781695141208057757862) (lf 12885778496)) (node (lf 1318945) (lf 15369674949) (lf 9372081034554964132026) (lf 17047715966)) (node (lf 8486322024707295297670) (lf 12396644407632502292496) (lf 3244363) (lf 8486322024707295297670))) (node (node (lf 13758505101) (lf 103915996881045) (lf 123710025162959) (lf 17046683683)) (node (lf 14429905047) (lf 35738356211759) (lf 1958123) (lf 1597547)) (node (lf 12953329817) (lf 127007486173319) (lf 141304358887615) (lf 12953329817)) (node (lf 1417379) (lf 8043744303020015894674) (lf 3219847) (lf 1417379)))) (node (node (node (lf 10000343173) (lf 15906349229) (lf 123709622509781) (lf 10939990040)) (node (lf 14161191059) (lf 9076653868811560468630) (lf 141302345441489) (lf 1736884)) (node (lf 14698111123) (lf 17114325175) (lf 1144045712696787118) (lf 14362214486)) (node (lf 99517145063557) (lf 7315529805) (lf 3252619) (lf 99517145063557))) (node (node (lf 11208351879) (lf 1450033) (lf 9224371956933029675162) (lf 11274616867)) (node (lf 117108257235077) (lf 4228358203) (lf 57731273252903) (lf 15302311990)) (node (lf 10805797015) (lf 9445602263833815416992) (lf 1126035161941164210) (lf 15435915366)) (node (lf 100617059377319) (lf 14966989007) (lf 3326251) (lf 100617059377319))) (node (node (lf 11342520455) (lf 864788446912512144) (lf 14832804045) (lf 15033720928)) (node (lf 118207768879251) (lf 12953559221) (lf 1908841) (lf 139650862661696)) (node (lf 53330676293649) (lf 117111747289221) (lf 139104127525053) (lf 53330676293649)) (node (lf 468400752277372936) (lf 123709085573265) (lf 3178833) (lf 468400752277372936))) (node (node (lf 113809185431687) (lf 846776247694688404) (lf 15101321423) (lf 105564391079976)) (node (lf 17593863946260) (lf 69823216672815) (lf 139104127590605) (lf 2064579)) (node (lf 15101075617) (lf 15638143173) (lf 9445881521099733975230) (lf 15101075617)) (node (lf 1532067) (lf 990910679573217428) (lf 92368640737296) (lf 1532067))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d6636084e10d85 0xa5614a85310539 0x30c0d282e90501 0x1d6e1318298853b) (w 0x1d76061819f0501 0xc1e18383110401 0x9ea188c3ad00f5 0x1d7e16f83ad855e)) (q (w 0x1d862a184890825 0x1d8e298853b09a9 0x15ba3b2c0d501fd 0x14d42bd47678a16) (w 0x11d41cc47698a5e 0x14d41ff476b88fe 0x15342b0476d8ac2 0x46405881328edf))) (q (q (w 0x36c07080148ee3 0x1054297841a8ee7 0x106e23b836b082b 0x1dd606483590801) (w 0x19fa3bbc16d0229 0x8023bcc2b1055e 0x4523bdc305061e 0x10bc34f477d82d6)) (q (w 0x15342c485648eff 0x17a62f785e88f03 0x1e023c1c54d0ac9 0x5b4087478585c2) (w 0x10c421787068f0f 0x1e2e27085268f13 0x1e3621884290e2d 0xa623c7c373008d)))) (q (q (q (w 0x1b323c8c545063e 0x13bc2594793885e 0x1e5e1b884d88f2b 0x189a3ccc3710831) (w 0x1de63bc8621055a 0x158a3cdc35107f9 0x1cdc100479d8a9a 0x10523cfc1990342)) (q (w 0x10bc35c47a186e6 0x1e9617c85708f47 0x11a3d3c4790f41 0x161c3c147a98392) (w 0x1eae298827a8f07 0x8023d6c1610219 0xd4420247af84a6 0x110427d85668f63))) (q (q (w 0x1ac406087148f67 0x1ede285878a8f6b 0xe3c2de85e70bb5 0x99c13d47b983e6) (w 0x1ef61b980148f77 0x15923dfc1990501 0x16942df47c185c2 0xfac1ff45bf83e6)) (q (w 0x1f162a282988f87 0x1f1e18581c50529 0xb840cc8307066d 0x1f2e17685648f93) (w 0x1a7a3e6c5510401 0xffa3e7c0b90176 0xaac34b47d188c2 0xa9433e47d38cf6))))) (q (q (q (q (w 0xe2a3e9c7d30562 0x8023eac3890746 0xdcc20c47d78426 0x117c05984048fb3) (w 0x153431e47db86a2 0x1f7e17c83288fbb 0x9ac3f0c1190149 0x9ea3f2c0b30fc7)) (q (w 0x6fc14a47e785da 0x1f9e13187e68fd3 0xc5c10047eb818e 0x9fc29e8402862f) (w 0xa623f6c1a106ae 0x60c34c47ef8616 0xd243de47f18d46 0x1fce23d84148f7b))) (q (q (w 0x1fd6297853d0535 0x7ca3fbc5450535 0x142c2b945bd8b7a 0x13b40e481ec8ff3) (w 0x1ff622d87ca8ff7 0x47e1fa811f087d 0x7ba3ffc50b0985 0x54a400c2530332)) (q (w 0x1b9c3b94803863e 0x1ec23b9c0e50cb6 0x1b408747b188be 0x201e0ab832a900b) (w 0xcaa404c2f90509 0xd5c25b480b8496 0x203e2a6857a901b 0x12cc25b821d0a0d)))) (q (q (q (w 0xb6417582009023 0x2056236840a9027 0x205e08e844f087d 0x12ca40cc2650401) (w 0xbbc100481b89fe 0x16942d142db85b6 0x169613380a48b47 0x9ec18a82190401)) (q (w 0x2076131875b04fa 0x1eea40fc2690a7d 0xbc42b847bb8162 0x208e13482009043) (w 0x181a2aac5550401 0xb8c3bd482582c6 0x209e0b2833f067a 0xa414c3d50931))) (q (q (w 0xcda2cec59f0b3a 0xcea2cfc2330456 0x53a415c2330456 0x13c081482d8236) (w 0x20c606580fe905f 0x63c0e688230531 0x20d613182789067 0xcd241bc1c30401)) (q (w 0x16ec0f9483984b2 0x175e2eb838e8b77 0x80241dc2d10401 0x9fa174c2e905ae) (w 0x47421f483d8a6e 0x21062a98487107f 0x12d2421c21904f5 0x165c00148458a02)))))) (q (q (q (q (q (w 0x4640a745978b32 0x211e18583348b33 0x1552424c0cb0821 0x121c2c2455589f2) (w 0x213606881029097 0xe62427c16f0669 0x9a41654851823a 0x21562a6857c90a7)) (q (w 0x12da42bc5210931 0xc7c2c2485986c2 0x21760b2833490b7 0x101242fc119026d) (w 0x11b434a486186c2 0x2cc3f048638d0e 0x1f961f787e490cb 0x14fa433c11d026d))) (q (q (w 0x222163c2c9058e 0x32c2074089846a 0x21a6122832a8593 0x214241dc2dd1075) (w 0x1dac0a9814f078e 0x11ec25148518692 0xce4128883a90d7 0x84c13c486d867a)) (q (w 0x21be10b85630a6e 0x252438c08702a1 0x142c2b648738102 0x21de03a813c90eb) (w 0x152c07883f30831 0xb843a6883a81e3 0xb4c171820090f3 0xb8e240857e85a7)))) (q (q (q (w 0x9e22e5c5f70b95 0x21ee0fc8265035e 0x21f602180450535 0x135243fc3c50a3d) (w 0x142c2624881895a 0x45c010827c9107 0xf842554885817a 0x13ec2b1488788ae)) (q (w 0x1a74355876a9113 0x9de13b84b88ed7 0x222e08a801f0221 0xcf2446c0b90501) (w 0xb7441d877b0456 0xcfc12b877a911f 0x20411e48918672 0x20ec447877b04a2))) (q (q (w 0xa5a447c89105ba 0x14242b64893839a 0x163422d8564912b 0x22661818200912f) (w 0xa5a44dc11b0595 0xa0244ec545061a 0x4da44fc01f0042 0x142c38548a18236)) (q (w 0x8b43eb48a38e22 0xf601e84d88faf 0x9ec14082650fad 0x30420047d7867e) (w 0x229e29d8278914b 0x14ec13e48a9896a 0x22b62a384dc9157 0xa457c3eb1149))))) (q (q (q (q (w 0x11e420a45a38b46 0x22ce27387389163 0x186a45ac1d10535 0x54a45bc7550492) (w 0x1f404a48b98102 0xc5e18e83169177 0xa5a45ec1ab04f9 0xc742be88bf846e)) (q (w 0xa6a18ec5450a9a 0x8ce131875b0466 0x102a460c5490eb5 0xdd41c548c386c6) (w 0x210e421827c918b 0x1612463c50b0a49 0x91430b48c98a12 0x8ac14a48cb848e))) (q (q (w 0x233e012813c919b 0x1d6a40ec2331039 0xf32468c30d0a8a 0x92438848d38106) (w 0xfc04748d58c16 0x92430848d78076 0x114c1ff48d98e72 0xb9416a820091b7)) (q (w 0xc24466833c91bb 0x237e0118400919b 0x238630282490db5 0x238e13180e30f21) (w 0x155410083190afd 0x14dc27a856291cb 0xb8419c827b0fae 0x160429585828faf)))) (q (q (q (w 0x9410d81ae8b03 0xc4601383108437 0x86a044c03f0111 0x13e42ab421b831a) (w 0x146627b85188aaf 0x14721bdc34906f5 0x13dc28d451d89ee 0xfde1a583f68a37)) (q (w 0x74a20dc4250835 0x63c0eb41d3831e 0x7560c781d483af 0x141228fc4f70a3d) (w 0x13d4283450589ea 0x6be0c681ae8a0f 0x6c20d6c18d0359 0xa8446841b1831a))) (q (q (w 0x234615288e28b07 0x21fa457c423115d 0x2e43af44f789ee 0x13f627884fc8ebf) (w 0x6ea0dec18b0379 0xd0c1a741bb8316 0xd3e1a283688687 0x65a1b4c4f30a1d)) (q (w 0x10943d341978312 0x1e9e07987c68a1f 0x20023e3c05f0ff5 0xbac43747fb855a) (w 0x20ce2a488329003 0x21ea428c16710a1 0x5bc44841ff83fe 0x21ee0b7888e90df))))))) (q (q (q (q (q (q (w 0xa3e4c18d0f91 0x166c00145a18b42 0x166e2db81f28007 0xe3a0f9c5b903e5) (w 0x17541c745b78ba6 0x174e2ec838e8b73 0xe3a2eac5db071d 0x17d42d9438f8bba)) (q (w 0x166e2fa859a8b67 0xa2dbc5f50b6d 0x17dc0f940038bee 0x16e62fb85b883e7) (w 0x17322d5c5f30b55 0x17bc2e945cd8be6 0x173e2f385ce8ba7 0x17522d0c5e70b41))) (q (q (w 0x17242e345d58bce 0x16b62e485ac8b8f 0x521cac3950029 0xd1c00a434b8696) (w 0x17263278014868f 0x522ecc6f70029 0xd2400a43418682 0xd361a680148693)) (q (w 0x521c9c3930029 0x1a0c00a4397872e 0x177637780148bb7 0x522f3c6e30029) (w 0x1bfc00a45ef8d96 0x17d638180148be7 0x522fbc6fb0029 0x1adc00a464f8dce)))) (q (q (q (w 0x1ade37980148d07 0x52315c62b0029 0x1a7400a46cb8dd6 0x5630480148d3b) (w 0xe62009c0130731 0x2c1cc46098ca6 0x3e00783988017 0x17221ccc66d0c11)) (q (w 0x19ac2ec45c9830e 0xd0632883408bb3 0x1e9a1a6c1930699 0x19042ed4609854e) (w 0x177633185dc8bb7 0x17ba2f3c6570bcd 0x19d42f945ef8c9a 0x17d633c85f48be7))) (q (q (w 0x193a2fbc6710bed 0x1924341464f8cb6 0x19ae33386b68ca7 0x1b2a315c61f0c55) (w 0x191434e466d8cbe 0x562fe80148d07 0x1f222fec8330529 0xd641a5469d855a)) (q (w 0x114c1ff840507de 0x210c01081ae8d6f 0x3741a346cb84fa 0x152426c46e381ce) (w 0x1592375c1c70dcf 0x1bce28286ef843e 0xffc20283ab0a6a 0x6c237bc4530eda))))) (q (q (q (q (w 0x13b43e381eb0426 0xc5c3e241b18392 0x1bfe12583288df7 0x1582381c19f04f9) (w 0x13c0f046f38de6 0x95c44c476d8492 0x1e9e19f833904a2 0x9443e3c3090679)) (q (w 0xa6a3d3c7a711ba 0x1f262a580f911ae 0x9e2419c4210801 0x7fc132887f8052) (w 0xce4400822d0402 0x4f20ffc7d7067e 0x874282488f8436 0x159410b87cc9123))) (q (q (w 0x15342bf47cd8ad2 0x7fe17081fe9133 0x9ec014821d035d 0x15a42b2853704f2) (w 0x166c2e082ce91c7 0x95c12882008b37 0x11a6234857084af 0x17061e883d3071d)) (q (w 0x14a2473c0b10bcd 0x226a3d9c49b0f66 0x23ae2a888e984ca 0xcaa476c33b04ae) (w 0x13cc29248ef848e 0x6240ed48f189e2 0xfc440b48f38316 0x29240bc54f090a)))) (q (q (q (w 0x46413383f301de 0x17ac27e48f58162 0x33414345eb8baa 0xa8407b87ee91ef) (w 0x76a3f7c54b04c6 0x123444c48f9837a 0xc4c36348fb8a86 0xa8441a48fd8616)) (q (w 0x240602481e091ff 0xffa481c5510ac9 0x118406389058842 0x178c221490787d6) (w 0x241c38445e38b6e 0x24260b18604920f 0x131a485c4610acd 0x3241a0490d836e))) (q (q (w 0x241c38c490f816a 0x24461b78384920f 0x1e6a3b0c36b0ec1 0x4c2f7479b88ba) (w 0x17d2489c00b001e 0x24563a8800b001e 0x245e0398063012d 0x22ea48cc5891131)) (q (w 0xc4c19d48bb80b2 0x247615083349237 0x2c48fc3dd012d 0x23a490c07300c6) (w 0xa62491c07d00ea 0xc2c48e49258542 0x24260b28908923b 0x245a493c0f50f41)))))) (q (q (q (q (q (w 0x3d43ec492987c6 0x24ae2a185848fb3 0x1e72483c9070e75 0x98c15d492d8b12) (w 0x246a497c28104fe 0x16dc2ef493182ca 0x24ce3a386f907b2 0x24d62a383710825)) (q (w 0x24de13182a104f5 0x2a62cb85af0151 0x7722d7c31f1131 0x24da49cc18b0312) (w 0xb8441a493b85c2 0xbb4497493d8542 0x9fc29b8564927f 0x13ce279856c9283))) (q (q (w 0x1b6a4a1c2f50ae1 0x1d4c3aa89458b12 0x252616f8280928f 0x15b24a5c37109a5) (w 0x253623784990776 0x2a2492c2631249 0xb41a340998132 0x25460e6829e929f)) (q (w 0x21324a9c0b50bb9 0x6c0ee484d8096 0x4c00785dc92ab 0x10841fe49578016) (w 0x256e06485f292b3 0x2576170867510f1 0x257e1f580c70805 0x253a447c88f125d)))) (q (q (q (w 0x119420a494f831a 0x1b6636c891292c3 0x244e065836312c1 0x24fa4b0c0130691) (w 0xbec194493f818e 0x2c007864e92c7 0x123c38ec71d0026 0x259e063893692cb)) (q (w 0x152c1b980f90831 0x25ae2a8856692d3 0xcea4b3c2df12cd 0xfac49a496d82de) (w 0x1cc04949358842 0x1d44009891492df 0x245624687148ea3 0x21ec43682391075))) (q (q (w 0x9e2436c16f10de 0x9f243dc191031a 0xdcc4b049718a6e 0x86c099496186d6) (w 0x3c2fb497384fe 0xa1a4bac7490026 0x8c1c1497785f2 0x21fc13d49798716)) (q (w 0x25ee01c838490ff 0x224a4bec3f30695 0xba413d48938636 0xa8c35f497f818e) (w 0x62c14449818d16 0x2616063827e9307 0xeee1dd83b70985 0x25c03e80730bdd))))) (q (q (q (q (w 0x1842f74987812a 0x6fc14b498980ae 0x263624184129317 0xa524c7c357035d) (w 0xf6c25449918196 0x2424c9c47f0953 0x2f408b41318262 0x114c202499580ce)) (q (w 0x22d62a488b4932f 0x44a01ec03b0079 0x105a4ccc29b0076 0x32c206499b81d6) (w 0x267e0e58294933b 0x14a24d0c58910a9 0x1741a549a387aa 0x269e1ea849a934b))) (q (q (w 0x5a44d4c0e10229 0x8c412e49ab80aa 0x44401c8116935b 0x263e1ac898e935f) (w 0x231a4d8c3cf070d 0x26d627d89b389c2 0x15fa4dbc3ed0805 0x8e445f49b988ca)) (q (w 0x3b407985da917f 0x263e4c784049377 0xc7426683c90a39 0x151418689a11132) (w 0x1040ea44cd913a 0xb9c2308780913b 0x26fe11f8524937b 0xcd24e0c3eb07f9)))) (q (q (q (w 0xff24e1c16f04ae 0x263a4e2c42b06ae 0x107c3e1498f8856 0x27264c7827c938f) (w 0x22f20c2c1850f4d 0x51c09a47a78186 0x25ec20d49cb8282 0xfec228800f07b6)) (q (w 0xa121fdc373088a 0x354207497b8316 0xffa4e7c345139b 0x253a4e8c3fd0056) (w 0x274e140827b04ce 0xd024eac15d01fd 0x8ec0a949d7813a 0x275e05f89d693b3))) (q (q (w 0x1b924edc9cf0dc9 0xd6420249dd939a 0xb9c2b249df818a 0x278e4e6862893c3) (w 0xd14210842f0dca 0x279e1ab86ec93cb 0xd024f4c9e507fd 0x27a64f4809d018a)) (q (w 0x134a4f5c3450591 0x27b62a0851106da 0x1bb24f7c08702a5 0xfbc1a589e510c2) (w 0x275c230865113d2 0xac40d0828093af 0x1ad44eb86e093cb 0x151c4a549d78dfa)))))))) (q (q (q (q (q (q (q (w 0xd1420749f1895a 0x4c005834093e7 0x27de1ab840093eb 0x1e624fcc2e70ad1) (w 0xd1448647998a8e 0x27ee2588402921b 0x16024f7c47f13dd 0x123c2c049fd8902)) (q (w 0x1534172856293ff 0x10943724a018a02 0x12b44064a03939e 0x281e1ab84ba940b) (w 0x11844f483eb13b5 0x275c31486fd0dc2 0xf0c20c49d78d6a 0x57424b43c3882e))) (q (q (w 0x20160b4880493b7 0x1ae0b4806b0219 0x27a61ff83a90801 0x1412504c2450651) (w 0x3d420e4a0b8756 0x283e0b384a4941b 0x28461e784650941 0x278e35a834513c5)) (q (w 0x10bc06084610809 0x1b8434d835713c6 0x20ca4f1c6fd0dda 0x3a419c35707d6) (w 0x10543cd843b0916 0xdcc1ab842107fa 0x1bb437083eb01ea 0x1e6a509c6f50dfa)))) (q (q (q (w 0xa2a50ac3eb0842 0x284c4eb4a178366 0x164a4ebc9e30dca 0x2ec3e84a138ad6) (w 0x286e1f584231433 0x159250ec05d021d 0xfac4ac4a1f8a6a 0x249a4acc9cf0dca)) (q (w 0x128a4e7c47b084a 0x280c35a4a2187c2 0x280c21886289407 0x288e02781049407) (w 0x304512c3570809 0x28a60b684aa944f 0x1a06378890d0d01 0x2b413383f30149))) (q (q (w 0x5b431440a581be 0x27d2486c345139a 0x1a024fac6f5001e 0x1a0626f84e909de) (w 0xd5c4fa83db1221 0x1b84513844508a2 0x884283491180ba 0x28ac34084ba9457)) (q (w 0x28be340838c945b 0x1a0435a4a3187b6 0x14cc223843e9467 0x6ac01784b7145a) (w 0xfc42398341017a 0x28c44fa89d7014a 0x28cc35a8a031222 0xfd423a843e945b))))) (q (q (q (q (w 0x6ac223854f0682 0xdec25684b71022 0x27d45198389145a 0x244451889d70dea) (w 0x28ba1fac6b51406 0x280c35a83f507c2 0x24344f5810e87eb 0xd0405680a50dca)) (q (w 0x24444eb83f506b6 0x27da1fac6b51406 0x2b4370890d87de 0x24441fa80670682) (w 0xfec1fe43f59406 0xd1448789dd07d6 0x1a0440843fb8dea 0x27dc4cb84510a72))) (q (q (w 0x1b841ab83fb080a 0x1ad437a83f50c52 0x11fc25143f59406 0xfd61fa86ec87f7) (w 0x1a6a228c2f90649 0xf042c043f587ea 0x14d42b04681877e 0xe8e1d183a707fa)) (q (w 0x149a09cc0770271 0xfcc3cc46f5848e 0x243e03b80968f33 0x256437e84610dc1) (w 0x1bb435a86e106ae 0x3a406f83408d6b 0x18a4072810e9223 0x1741a049598d6a)))) (q (q (q (w 0x29445789590046 0x125c37281570846 0x1ba44eb83450816 0x1ad431480c107ea) (w 0x24443d0834087eb 0x275c1f580a50eea 0xfd423286b50c52 0x1ad40b08628814b)) (q (w 0xd041f785a48f43 0x534087803700ce 0x1b944f980cb0f42 0x18a406089d7014a) (w 0x10bc1fa84650d6a 0x110435a86290d36 0x10bc51340378dc2 0xfd60658288814b))) (q (q (w 0x108e06084230f85 0x1a6a3d0c3571381 0x1ad431486e10846 0xde4f186e5006e) (w 0x1a6a211c15f0dfd 0x1f0e01b86b5854a 0x12ca457c0bb0801 0x2bc48649118a72)) (q (w 0x256602e8114921b 0x157c48849c181ce 0x30413d88a5080a 0x1bf4370869b04c6) (w 0x26623e1c7c3006e 0x5e4088491181ce 0x25a405f83409333 0x1b841f5890d0802)))))) (q (q (q (q (q (w 0x1fd445749d7806e 0xdc1a284c70366 0x137c1a282c90de2 0x1f0c27489d70dca) (w 0xc7c14f42c98dc2 0xdc35a82c88dcb 0xb2421786e08593 0x1ad61a287fe8593)) (q (w 0x216a3e1c54b053d 0xb2437647ff8a8a 0x216e22983fc8593 0x22be22985870edd) (w 0x9f2164c9e70591 0x2b413e49d784c6 0x10c44cc49dd8342 0xb2616486e093c7))) (q (q (w 0x9ea372c5450dc9 0x6844eb49e78546 0x4c2f349eb8546 0x27ce387800f0016) (w 0x179a474c31911d1 0x25f24fac0ad017a 0x151c20a841706f2 0xde403e87a8882f)) (q (w 0x2ac05b85e686f3 0x68413282788f53 0x1ebe12687ae92fb 0x207a501c549052d) (w 0xbfc3dc481f8a92 0x12b437542fd85fa 0x234e1ee88d285ff 0x25ae10082db12d5)))) (q (q (q (w 0x2c00780130c55 0x161c17146378c6e 0x3a171c5350a5e 0x159a513c3db07c2) (w 0x9de29c853504ee 0x802516c0d5050d 0x15942b0821f0582 0x1d240058974945f)) (q (w 0x150c1f8898c8e93 0x1c4217811692eb 0x28c6036810c931b 0x1840cd825503d1) (w 0x3ac213841480c3 0xbfe27582fe8337 0x28ce11d83cb0a39 0x103251ac3b7069d))) (q (q (w 0x27ac3304a3788da 0x17224f5c4e50c7e 0x172251cc27b0136 0x26c0798a3b8186) (w 0x262e184898a947b 0x19bc441c8830cc9 0x137c0c584e9147f 0x1c0e06487029483)) (q (w 0x23cc521c2470cdd 0x18fc523c64b148b 0x292e12388f29493 0x28e20cdc4790335) (w 0xb7c3254a3990fe 0x1fae15187ea949b 0x1332527c6550ce6 0x23cc123864b0b12))))) (q (q (q (q (w 0x19cc26f82630cde 0x291a266ca4f0c7e 0x18fc26f84cd0542 0x290433044cd949e) (w 0x23ca266c4cd0cee 0x17ec3378a478492 0x19a40c3858d030a 0x224e2a4889294a3)) (q (w 0x294e05680bd0b91 0x7aa52ac30b0c95 0x79a52bc19f003e 0x291431f4a59845a) (w 0x9ec4f58a4f149a 0x27ae2a4866504c6 0x22023bac42f0ee9 0x24ec5244881839a))) (q (q (w 0x198249dca4f0ce6 0x24ec27286651102 0x133413189eb117e 0x224a266ca4f0c7e) (w 0x28f4119493b84c6 0x142c33744cd899a 0x19dc272818b098a 0x24ec33284cd0a8a)) (q (w 0x19ba266ca4f0c7e 0x27ae522893b89ce 0x28f63258a4f0c7e 0x192a266c4cd0542) (w 0x24ec31f49eb93d6 0x2952524ca4f148b 0x4340ba85fb048a 0x124479875b0172)))) (q (q (q (w 0x29240c4818b03ba 0x29361528a4f0c7e 0x15142a48a3f0ced 0x38c524818b149a) (w 0x20ec0798a38947f 0x98c33481870542 0x290c3254a4d899a 0x29244798a4d1487)) (q (w 0x19ca526ca4f0c7e 0xbc44274a5194a2 0x17ec479823f0ae2 0x77451f861d009e) (w 0x18fc52481890316 0x19a441d82a1149e 0x160c33b8187099a 0x19dc528865d08da))) (q (q (w 0x293451e82a10b06 0x160e527863f1492 0xc0c49280f91471 0x20ec47f81a70402) (w 0x19a40c38a430542 0x1334527863f04c6 0x160c32c86610a96 0x2924527863f11e6)) (q (w 0x160e0c58808899b 0x292a41dc4cd0c8e 0x202433b4a3989ce 0x150c23c8898947b) (w 0x20244bd867705e2 0x14f413e4a3f8316 0x192c024877c9487 0xa2451c89390196))))))) (q (q (q (q (q (q (w 0x1334323818b0c7e 0xa2406587768efb 0x62c337877d00e2 0x137c3bbc4cd0c8e) (w 0x13344c186468efb 0x115c28285629273 0x204c52989d29493 0x7ac25b81c30392)) (q (w 0x199403889d3895a 0x19840d0866f09c2 0x1ddc3be8669030e 0x192a3bbc777148a) (w 0x1df62c68587147a 0xac415789eb0c7d 0x1dde218877713d7 0x1334323818b0ef9))) (q (q (w 0xa2406a86588efb 0x18743be818b147e 0x28f626686470eee 0xd8c1b884c70cc9) (w 0x1964212847b082a 0x62c4c180cb01aa 0x133432387770c3a 0x1dde06a8288898f)) (q (w 0x8043d781c303cd 0x199415681a112fa 0x19bc27384e10c7e 0xb8433481870a02) (w 0x6845224a3f89be 0x28fc2b18533096a 0x28f432582e10efa 0x131e33084c709be)))) (q (q (q (w 0x260a3bec1a71089 0x25b42fd4a3d81aa 0x774479804f047e 0x18fc49d81890316) (w 0xbe432582e1055a 0x1874266864705e2 0x626266864712f6 0x23ee4bd82f111f5)) (q (w 0x191c32c81890cee 0x62c30e8777099a 0x6264f584cd0c8e 0x274a49dc2f112f5) (w 0x199433080710342 0x137c27384e10c7e 0x19bc0c48669030e 0x192c170833692db))) (q (q (w 0x6244798a39047e 0x191c4bd82f10cde 0x19524b6c96d099a 0x18fc17689e50182) (w 0xcda32ac66112da 0x61c4be87af1276 0x62426686470cd2 0xcda4b6c66105c2)) (q (w 0x25ec47982f1047e 0xb844b6863f09ce 0x19bc0c484cd0c8e 0x35447d86588313) (w 0x62c40482890cee 0x195430e81890c96 0x159a0c4c4cd0c8e 0xcac22084fb059a))))) (q (q (q (q (w 0xf540af849b0a52 0x13bc45446558496 0x2e403548a98342 0x28e431f89830196) (w 0x133432386550bf6 0x15342c4864b0cde 0x23ee263865d0312 0xa0413d81991031)) (q (w 0xb2a40cc669030e 0x9c42e48201013a 0x19a40c3819f0332 0x132c2688a5692db) (w 0x14f4133841d0b92 0x206640c896d04f2 0x20621bcc05706f1 0x199428983791026))) (q (q (w 0x12342c28509098a 0x187406a86590a86 0x19a40c3818b11f6 0x18fc17889830196) (w 0x19542fd897b1472 0x192c33784cd0c8e 0x19740c4854d0b12 0x133c20e4819898e)) (q (w 0xfcc51d44cf8a7e 0x1722136c26d099e 0x9fc267819f07e6 0x132c2688060899f) (w 0x99420e85c90402 0x9b4267853d04ce 0x199428983791026 0x12342c28509098a)))) (q (q (q (w 0x187406a86590a86 0x19542fd88190562 0x25ec51c82f10c7e 0x192c33789830196) (w 0x61c0c585890a9a 0x197426686470cd2 0x147a030c189098e 0xccc0a9823b0796)) (q (w 0x133432385830c96 0x9b603086770312 0x241c11b8a4109b1 0x101c03086770a3e) (w 0x12b448343798a8e 0x122c1b8840706f2 0x28f430e426d84da 0xde62668647055e))) (q (q (w 0x62c1bc88090c95 0x18433b84cd0c8e 0x196449d826c898f 0x9b62668647098e) (w 0x27c2263c4ad1295 0x196449c80cb04da 0x192c1bc89071482 0x62c26686471012)) (q (w 0x19bc44180610cee 0x9b603086770316 0x59419a88eb0f5d 0xde61708669030e) (w 0x23cc2fd823f109d 0xbc41bc863f148e 0x192c33782e112f6 0x18433b826d0b06)))))) (q (q (q (q (q (w 0x19da030c4cd0c8e 0x28fc454426d9076 0x139c31f8661055a 0x1d8a1bcc2e10cde) (w 0x9e410085130386 0x684334818712fa 0x13640e485c8830f 0x35432c837111ea)) (q (w 0xa240c382b10c3a 0x12dc422855d06b6 0x150425681a1096a 0x138431f86650cc2) (w 0x192c136866f09ce 0x62c03084df06f2 0x1860c484cd0c8e 0x61e28484650b01))) (q (q (w 0x6262c285350839 0x62e1f781190b49 0x19ca035c2b100d5 0x15042bf406180c2) (w 0xde6212841484db 0x25f2265c0cb0839 0x100a168c2ad05a2 0xdd426c44cd86ae)) (q (w 0xe9c25944cf8392 0x172611085048b07 0x1c408645fb8766 0x18fe23085648c3b) (w 0x18fa323c5350805 0x93c439463f8a9a 0x1966038810e8c97 0x110a32ec3bf0955)))) (q (q (q (w 0x11b44ed4443873a 0x19962a488808cc3 0xa52334c2691135 0xcaa337c46d133a) (w 0x37c3cc467382ba 0x1e661f589048cef 0x18a2030c0610c85 0xecc51542c98592)) (q (w 0x190e2c48a008c53 0x1e8240cc0c113e9 0x10bc48647a18842 0x19de21486769077) (w 0x27721d1c3a50745 0x10ac35b484f8562 0x1a762c4869c8d6f 0x17aa0d8c0050361))) (q (q (w 0x16340c245eb89e2 0x22060b18986830b 0x23b2441c8431391 0x7d413048a982ca) (w 0x14b426d425f84be 0x99c427426189ae 0x6c602f81b089af 0x24f226dc2e71151)) (q (w 0x14d44fd484f8332 0x11842b285691282 0x100a454c0c705da 0x15a429a821d1416) (w 0x31c17687cb1282 0x17ec09e48eb88c2 0x203a476c5690bf7 0x6dc14448f38b0e))))) (q (q (q (q (w 0x24161d5856891f7 0x103a486c3e70955 0x15142d74939819e 0x24ee06a81008b5f) (w 0x9b62a6858904d9 0x107239bc73712ad 0xa224a5c54307e2 0x89c1b4495781ae)) (q (w 0x65e1028196844f 0x37e06f80ad0221 0xabc060819f1291 0xda62898260840b) (w 0x4324b6c5130b09 0x3044a4497b81c2 0x5ac4d74949855e 0x14f41338401068e))) (q (q (w 0x81415780c104f6 0xb7c4a4818d085e 0x197632e84a4840b 0xa524a4c45b0acd) (w 0x216a4c1c30b054e 0x98c4f34987883e 0x21c61908870935f 0x10602080450829)) (q (w 0x1c23d80ef082d 0x11c42b640078022 0x27260b8814c882f 0x2a4e9c5d1069d) (w 0x16ba4edc3e507be 0x14e420149dd8b0e 0x12641ce849693cf 0x165e0308596873b)))) (q (q (q (w 0x168a001c0610005 0x1842ce45a380c2 0x168603085a08b3b 0x16fa2dec0610b79) (w 0x1842dd45bf80c2 0x7ce03081f28b77 0x166a3dcc0610f71 0x184054459b80c2)) (q (w 0x26603080988153 0x176a030c06105f9 0x174c2f242fd8166 0x281438d44438886) (w 0x13a426345d38e32 0x71c27584d4898f 0x6fc10045e5895a 0x14ac29b85510536))) (q (q (w 0x27c62cb85a693d7 0x4c005800f0cd9 0xf2431b472b8e56 0x10e431b49f58872) (w 0x15044d088990a22 0x24b43c283af0b12 0x27d444c49fb85c2 0x1e141d785891342)) (q (w 0x26fa4fac2e1125a 0x1312500c63909f6 0xcdc3bc84c5836e 0x162419185091402) (w 0x151431282e1125a 0x18d44fa863909c2 0x123c31b49f593f6 0x16244fa85810872))))))))) (q (q (q (q (q (q (q (q (w 0xb844968785075e 0xea448249f58626 0x27ee29b8560920b 0x2806110821f0279) (w 0x8ca41bc18f106d 0xabc4ca4233854a 0x20d61518834940b 0x28ae23584670bad)) (q (w 0xa5437d81bf1045 0x2f415288bc8df7 0x28e621784049047 0x1c0a51dc359017e) (w 0x32420147038546 0x229629e88a4947b 0x17362eb85cd069d 0x269a2ebc1b703bd))) (q (q (w 0x75414b49a782b6 0xd8c4d84a3f81e6 0xa5c44e82989363 0x98c51f8924913b) (w 0x28fe0d98288924b 0x274a520c36304c1 0x35451b49d38b46 0xa7c1b18848948b)) (q (w 0x1032424c54909ba 0x15044d04a4781ae 0x292e06a89769343 0x43c05b80ab0691) (w 0xfac4c340ab82ea 0x114c1f589d082eb 0x29361318296930f 0x293e032819f03d5)))) (q (q (q (w 0x142404c1b71011 0x36420749f193e2 0x57419440d986ce 0x2946214841486cf) (w 0x96a4c8c2f11321 0x11b424a4a5383b2 0x2496150892494ab 0x295e23d841f0945)) (q (w 0xfbc13580ed10c9 0x296e17a856e90cb 0x102a435c42510d5 0x151c26343b7876e) (w 0x297602783d6898f 0x1e8252fc3e70945 0x34c2d14a6188c2 0x35447d4a63819e))) (q (q (w 0x299e151875a94cb 0x16ea534c0d50819 0x10ac25145ab8b56 0x35401882888b77) (w 0xbec17a85bc8063 0x163422d89f885eb 0x16f6062886085f7 0x13e4176890b0e1d)) (q (w 0x13d63a686ab09ea 0x282227cc2110a51 0x34c08046ab82be 0x56437f404b8096) (w 0x1c3e24089dc8dff 0x54c01f823503a9 0x59c372831f0e9b 0x5c425548618902))))) (q (q (q (q (w 0xbb422d888e93bb 0x223e19180fb02ce 0x1b92136c31304d9 0x27e6362875704c6) (w 0x1b7a48ec2e11239 0x77a504c6b30b5e 0x52a0cbc1dd032e 0x130414541dd8236)) (q (w 0x1c3c3584a6b8ade 0x29b634b86af0d46 0x2152537c2470d59 0x29c62a085130642) (w 0x29ce0a98a330b09 0x1742f94a75863e 0x1fde15287f694ef 0xcfa402c4311009))) (q (q (w 0x23c253cc2e10b1a 0x27d431e48f1848e 0x13624fac6230c76 0x208419c4a7b83a2) (w 0x14ac410829894fb 0x255600b895494ff 0x6e00b801b03c1 0x11a3fbc2630fed)) (q (w 0xb9c3594a8180fa 0x2a1615782809507 0x2462543c54f0ea1 0x1cc248cc545061a) (w 0x63c14b4a898b1a 0x161c3684a8b8322 0x2a2436f4a8d8b12 0x1ffc3594a89951a)))) (q (q (q (w 0x15fa546c54d0b12 0x1322547c545061a 0x153454744c9836e 0x2a3e35886970d32) (w 0x2a3a4f1c0e313c5 0x2a3e35886990b12 0x2a462a0851311e5 0x6b206bc0d7050d)) (q (w 0x91c2944a938a02 0xc1e27a8306952b 0x1dea100c4f50401 0x13d434e477b89ea) (w 0x17f627a85fc8d3b 0x209a40ec4f51039 0x13d416d482789ea 0xba627a82e885b7))) (q (q (w 0xb4a408c4f51021 0x13d442842d389ea 0xc5e27a831690a3 0x2372437c4f510dd) (w 0x13d440948dd89ea 0x239627a88e49027 0x7fa005c4f50015 0x13d426d41ff89ea)) (q (w 0x1f3627a87cc89b7 0x3a12bc4f504ad 0x13d4009400f89ea 0x248627a89208027) (w 0x21b24bfc4f512fd 0x13d44b0486d89ea 0x270e27a89c292c3 0x28ba0c2c4f50309)))))) (q (q (q (q (q (w 0x13d43d74a2f89ea 0x289e27a8a268f5f 0x276a4b5c4f512d5 0x13d441b49db89ea) (w 0x1bee27a86fa906f 0xd3a27ac4f513d5 0x9b435349eb8b9e 0x23e2136c6990d62)) (q (w 0x36c2f948f98416 0x5ac0b98630952f 0x2a6e00586829533 0x1aba54ec0f30529) (w 0x28042824a8f951e 0xece09e85670766 0xeca54fc0130be5 0x1d421d9c2ed0a9a))) (q (q (w 0x19aa550c3e107b6 0x2a8e0058013001e 0x1b6a552c3a70de5 0xd8c2074aa782ca) (w 0x4c0078a9a9553 0xcfc12983069537 0x1ebc19a4aab8672 0x1eba557c77b155b)) (q (w 0xa0413d869d04ca 0x176a34ec2e110f6 0xcf2558c00b0026 0xb9416a83070f5e) (w 0x292219ec5891556 0x1ebc3e682d10aa2 0xb8453c824d1002 0xce418187ae9493)))) (q (q (q (w 0x1ebc3e34aab867e 0xb5655582d511ba 0xb2a3e3c3210401 0x1bec1008269027e) (w 0x1bee039802e827f 0x2a7a555c15f0c35 0x196254fc00b001e 0x3b42ee46598862)) (q (w 0x6440c6827c9567 0x2ade1908580956b 0x141255cc167094d 0x4f42b3807500ee) (w 0x1504190896c9577 0xb6c127808e92db 0x1cc09a813d0286 0x1d408d8200957b))) (q (q (w 0x2afe16d813d026e 0x20d2560c43114bd 0xc541004ac38342 0x5fc16a43158636) (w 0x46c5564ac5854e 0x27d64fa8626955b 0xcdc1268253027d 0x123c36c413f861a)) (q (w 0x93c16d4ac7890e 0xf8c03b8097027a 0x2b2e27f86d89593 0x18aa566c3a7070d) (w 0x12d2567c0b10186 0x3c5584ad18a76 0xc0e18182009563 0x228616d88a10401))))) (q (q (q (q (w 0x255c06b82250375 0x2ab655681368377 0x4dc557c11b155d 0xec412c807a95a7) (w 0x1dec5698133066a 0x5cc35e43b1955e 0x16345244aaf8eca 0xb2c0df82009493)) (q (w 0x27427a877b1306 0x24f433a409d8136 0x71454e44f5831a 0x2b56178815295a7) (w 0x25ea562c58d1589 0xc24181497b80b6 0x292643d8a488607 0x28724e0c4311381))) (q (q (w 0x27ac2da4a1d8862 0x3b4079866c93d7 0x6660cc831495af 0x179256cc813106a) (w 0xbfe2a482ff09ee 0x179618a882d0401 0x135427b831b13b1 0x5e432c49d98dd6)) (q (w 0x584159861c8cb3 0x3fc06586e48c3b 0x2b76071899895b7 0xba56fc4f709a9) (w 0x21e2314c4bb0c52 0x5424c5c2631316 0x6744224ae19466 0x1d743df83b095c7)))) (q (q (q (w 0x155447443b185be 0x15c49147bf8402 0x2236176888c91d3 0x802491c5010401) (w 0x204c4be88a7108a 0x13bc0f581ef0456 0xa02422c1a100e2 0x28a24bec0b905d2)) (q (w 0x28a63798561074e 0x1e7a572c23104c1 0x1e7e13d828104ca 0x9544744ae785d2) (w 0x11ac1b2841091d3 0x112422c801295d3 0x2bb6173869895d7 0x283a577c5170b09))) (q (q (w 0x15044794af188b6 0x115c54d4af38a22 0x38454b4af5888e 0x2bde2848260952f) (w 0x12da57cc05b0bb9 0x21f41a44afb8a5a 0x75e11581d690fb 0x2bf607680f30be5)) (q (w 0x5165568145026d 0x2bfe1e7823f0a4d 0x202a416c3191059 0xc6c14f480b82b2) (w 0xbfe0e382ff1603 0x25257bc36315ed 0x93c1004b038106 0x152417f4b0584aa))))))) (q (q (q (q (q (q (w 0x211e12c884685ff 0x2b22583c24b1345 0x14043ce4ac988c6 0xb542a6813e9613) (w 0xb6c2b2413f854e 0x2c3611687cc9617 0xc1a587c36d09b1 0xb9c3c046438c86)) (q (w 0x15f41e488989623 0x20043bd4b138a9a 0x20ba53cca790672 0x56c5114b1582b6) (w 0xa5c2cf889c962f 0x2c6e1ee83869633 0xc844098b0911c9 0x86c41e48e59132))) (q (q (w 0x2c760ab87649613 0x4320d6c2190359 0x73c26c421980ba 0x12cc54984b6963f) (w 0xd6c0d584b69527 0x188427386389643 0x22ce459868a9647 0x2c9634684e70e81)) (q (w 0x2c9e34a84e70ea9 0x2ca632084e70ce1 0x13524d0c5131341 0x139c33d4b2b8a26) (w 0x20dc0f34b2d8d5a 0xb440d08ae30f5e 0x154442942d1895a 0x20ac57247af8236)))) (q (q (q (w 0xb9418389a09057 0xc2c545430791ba 0x1ce4270873290a7 0x80441b8b2a9343) (w 0xd4c40d48378a82 0x19a633482009037 0x1f1a572c1b315ed 0x116c3c143198632)) (q (w 0x215628e88548f8f 0x2bde1ed847f0941 0x452595c3150bf9 0x11942d74b2f81c6) (w 0x248e2a889229663 0x159c28083150cd1 0x13fc23185608cd3 0x2cd61cf85ea9667))) (q (q (w 0x2bd425288870ed5 0x248c2b44af59326 0x2152491c2db0aca 0x2a942b048559626) (w 0x2cd659a86f4954b 0xed2580c1cd1601 0xd4c23183e300ee 0x25444b54b3789fe)) (q (w 0x2c024a8c549062a 0x10f41fb4b018a92 0x9a440f82cb0146 0xfde05d87a88147) (w 0x1c0a21ec4831295 0x98c411470384c6 0x207e20f89868f53 0x293a411c48f10e1))))) (q (q (q (q (w 0x139c47848718562 0x6060c08ac091e3 0x175a34ec2ad0d39 0xb244f845d789ca) (w 0x261e1a289d29297 0x1efa4c5c2ad1315 0xab452447bf85d2 0x2116158884493a7)) (q (w 0xb524f8cab515cd 0x21ec3cf42d5854e 0x207655a881c8f3f 0xec22e6c3450b99) (w 0x13ac16843b1855a 0x21ee29b8a7e85a3 0x2b22000c0010375 0x162409f41bb80de))) (q (q (w 0xee61dc83b6827f 0x512524c1651559 0x2455e414582ca 0x29fe17687ba949f) (w 0x100c258821d1415 0x9ec29b85670a7a 0xbb4063828108c2 0x22a645488ea8963)) (q (w 0x23a2475c2e113a5 0x5941d848e982c6 0xb4615682d08763 0x293a334c2db0cd1) (w 0x2a4451749d382c6 0x116c47148999132 0x5b44c948e385da 0x282e1b783869327)))) (q (q (q (w 0x293e2a784471451 0x27660e3854913b1 0x2a462958537053d 0x1436286850b130d) (w 0x1792556c2110a49 0x234a45cc3151172 0xb2a55ac48f0a22 0x138c0ed41238246)) (q (w 0x2af608e814e8597 0x2b06247832115dd 0x16762ce8a2b092d 0x2522515c3df094d) (w 0x116c2fd813d1612 0x204c3cf494985da 0x138427286908f3f 0x1a24273872c9593))) (q (q (w 0xa14572857295cf 0x1362572c46d102a 0x51c4024aef9186 0x4dc09e807b0302) (w 0x5b405c82ed08b6 0x111c23a84a48303 0xfee1ed83fa900b 0x14b6296853b0531)) (q (w 0x15ca584c3750691 0x14ec284829f05e2 0xd8c06584d904c2 0x11b42a48815081a) (w 0x27c605c89f09673 0x240e40989030401 0x1a9a59dc5330ac9 0xa5a59ec6ad09c2)))))) (q (q (q (q (q (w 0x157c48181bf14b2 0x12ec57d81930aba 0xa8c13181a1096e 0x1f82481cac305d6) (w 0x28d420547e187de 0x34c20645cf8b9e 0xe8c3b54a358b9e 0x114c0ab84ab094a)) (q (w 0x2a4c014899694b3 0x13a41ab880d0856 0x14f44494b3f895a 0x2d061ef84a29127) (w 0x2d0e225845d1561 0x2d1605983ef0fa1 0x3cc5a3c0591501 0x2c4a5a4c1d106ea))) (q (q (w 0x11b41364b4b861a 0x11b4504426d88ca 0xc1c3c04a0988ca 0x2a4c01488ce969b) (w 0x11842748357101a 0x9443e64029895a 0x2cc43aa4b4f8676 0x2d4e236887a96a3)) (q (w 0x14dc2b185010d49 0xbc406585fd0532 0xcac166836701fe 0x1a5c2a486ad048e) (w 0x125c59886948ac7 0x1bbc3b74b318cc2 0x87c2b046ef8a9a 0x1bbc34a8b530aca)))) (q (q (q (w 0x32c5958b310882 0x158c320867d01fe 0x125a2b1c323057a 0x11b45a84a099412) (w 0x1c042ce4b31892e 0x11b41e989190e9e 0x126c02680cf08ca 0x12c08280ff092e)) (q (w 0x2d322ceca091662 0x2372504c7550ce2 0x5bc5a7832d10e6 0xcb618586710c2e) (w 0x17f45a982e50ac9 0x12641e7830b065a 0x1240658a0908da 0xb9658b810501fe))) (q (q (w 0xcb63228b4d0d61 0x20522d1c5a30b81 0x11b424c83d1130e 0x134067832d10e7) (w 0xb94025810501fe 0x16742208699097a 0x21ba172c67b0ac6 0x2c5c196c6031506)) (q (w 0x1acc33e86490572 0x1a62172c56305ca 0x11842f3456382ba 0x16760088009001a) (w 0xb9c19d87af04ad 0x1674230830b0c16 0x14dc23688488b3b 0x159430d8231039a))))) (q (q (q (q (w 0x2cec5a7833b0f9a 0xc2c32282e7169a 0x56c0ab85630b3a 0x192415c832c8ac7) (w 0x5740ad85630d66 0x119c2d142e585ca 0x126c02680cf0e22 0x12c08280ff092e)) (q (w 0x110423086e10e1a 0x100c1bf89ec865b 0x1a0c06289d10016 0x242c28185931082) (w 0x14dc29e826b03a2 0x14b414c829505de 0xa6615e85490bfa 0xa6e0c8818f0535))) (q (q (w 0x124414c831f0b25 0xb94196869f0533 0xcb633d80ff0196 0x12f435688730d61) (w 0x41407f804d019e 0xcb433d85890096 0xa62025c69705ca 0x100a14cc6cd08c2)) (q (w 0x4f41ac82db1126 0x3b42f78073018a 0x1934230829901e6 0x55c15e86050d9a) (w 0x2d1a14cc15b02ba 0x1a92196c1d106ea 0xb9c34f81570052 0x12e172804b0532)))) (q (q (q (w 0x1a5a14cc26d0819 0x258a025c6230096 0xf9c4ee42418482 0x1cc430d84530856) (w 0xbd4537832885cb 0x80c082804d0b42 0x1a6c34c8a6d1656 0x34c14d867b0d52)) (q (w 0xaf402580cb019e 0x34e07f86970a92 0x1a0a082c1cd1245 0x1d409e80c5065a) (w 0x2cac30087e505de 0x1a64351815908a6 0x12c065829b0d3e 0x15240698157057a))) (q (q (w 0x140e215890c86ff 0x14b603980c50279 0xf9c25184650819 0x1a8c30084530856) (w 0xdfc080804f0d3e 0xdfe06981570096 0x4f4062832d0bb5 0x2cac3f282ef00ea)) (q (w 0x242196c4530c82 0x158e08e814313b6 0x1cc0628049026a 0xcb406589bb0202) (w 0x1a240ac84530bfe 0x12c1bf86850cfe 0x1a5c0698157057a 0xcb6041815281a7)))))))) (q (q (q (q (q (q (q (w 0x115c4f9437f88fe 0x13a44064457888e 0xefc04a459d895a 0x12e22d0c08302a6) (w 0x2a422d1c4ff06ba 0xcec2b287cd039a 0x1a6e02586a28bfb 0x15942fe818f1521)) (q (w 0x1ebe2158af48bfb 0x32c18582e70bf9 0x18022fec58d08a6 0x17f4080804f0a06) (w 0x5cc33d858d08a6 0x17f6069869f0d36 0xcfa34dc3231505 0x2aba3e6c339161a))) (q (q (w 0x163434d87cd02ae 0x1ae415c86bd08a6 0x12c06985fd0c92 0x8b4100404b8c46) (w 0x1bac58084f681a7 0x159459d853709aa 0x2c2215cc1c70a92 0x14f413586eb13a2)) (q (w 0x9c323426b8a76 0x3142fd813d0ace 0x274a2fec45302ce 0x20c415c469b818a) (w 0x57435886610882 0x123c2438a9a8cc3 0x16bc2b283af10e7 0x1986330854d0f3a)))) (q (q (q (w 0xc9c51a824305e9 0x12f423684990656 0x9a456d489382ba 0x2a6c22e86ef0402) (w 0x16bc538848f090e 0x198416688930d62 0x191435186ad02ba 0x1a640e3869f0d52)) (q (w 0x87410b81e88b5f 0x12b40d18858843b 0x20dc57186a48cc3 0x20c4372853b04d2) (w 0x164c32286a302ba 0x9a602585af038e 0x3b42f789890d35 0x9a434c45af81e6))) (q (q (w 0xeac094840284d3 0x1bac11d88510296 0x14ec29e876313f6 0xbbc16d83151602) (w 0xae422981c702ce 0xae638784530c8a 0x1a0c024869b0c01 0x3cc076810102b2)) (q (w 0x180234dc0cb1062 0x17f437f868311d2 0xa7c17f82f1062a 0x1c3c32281c70a92) (w 0x216a17fc7e50d5a 0x276424e876b0756 0x14dc29d853d0ace 0x59c387845305fe))))) (q (q (q (q (w 0x52c09488da85ff 0x1d8c4ec823b093a 0xc544a8853b0a7a 0xbfc2ae82ef05b6) (w 0x114c32281c702ce 0x114c34d82b90e1e 0x9a402586990d3e 0x1cc0b385628253)) (q (w 0x12c27681288477 0x214c183813e8253 0x1ac209fc549054e 0x2b140e386a31672) (w 0xa9c42984ed027e 0x12e02585490252 0x15042c384811131 0x12c34b41298a9a))) (q (q (w 0x29044e6404b8c46 0x35450b856f0a12 0x1a8c22d8128827f 0x9a632280d513aa) (w 0x1a8a15cc58d0f5d 0x3fc0ab82b90532 0x271429a89e08533 0xbfe2c682b988a6)) (q (w 0x1ac2183c0b30d05 0x9a606a826912ee 0x1a6434f80d50531 0x12e0258269097a) (w 0x25ac08d81390a09 0x4e612a824f0402 0x27ca134c0b310bd 0x221c31b429987be)))) (q (q (q (w 0x12e0258622893b 0x28922b1c4611615 0xdf420145fd8856 0x2aa4375469b8dd6) (w 0x14dc44a88488ddf 0x1dae41087638a66 0x1ebe22985351389 0xeac4f384ed15dd)) (q (w 0x208623085610de6 0xe640078013068d 0x2082418c36106ba 0x71c3b58b3909d6) (w 0x158a410c46d0a92 0x11b43b5866f0636 0x20de1ac83468cdf 0x14d443d840301da))) (q (q (w 0x19bc0e881cd0ac6 0x102a2b1c46108da 0x14e4375466f868a 0x13b435b87d106ea) (w 0x6c435b46eb8856 0x279c37748518bfa 0x1ebc47646ef86b2 0x1bda3d7c17f0aca)) (q (w 0x2d3a429c42b167e 0x4f450083110606 0x5144c1431185ce 0x179a0a2c1c7054e) (w 0x4dc09e80730232 0x1a7c32286ea90bf 0x1a5c02580a710a6 0x29c41048538d3e)))))) (q (q (q (q (q (w 0x208634f86970096 0x29c41082bd0ac5 0x1a5c322869f0096 0x1baa2b1c8530d46) (w 0x1bae34f8645014e 0x236c0e880f30fe9 0x1bac15e842b0d6e 0x15ac02580a70b26)) (q (w 0x158c34b86450d3e 0x191405381448ac7 0x51634f846105ce 0xbec2b283110c8d) (w 0x1184173858d02fe 0x22840e6876285f7 0x180403a830b1576 0x55c0ad813d0052))) (q (q (w 0x1a8c136846105ce 0xc8c34f864505f6 0x7343b54311897a 0x1d42fd8abb12d6) (w 0x18040bd813d0052 0x1a8c13683111052 0xb9c230814505f6 0x12c05384bd0d5a)) (q (w 0xc8c34b86450d3e 0xfb441f41458ac6 0x2b92136c4610a9e 0x114c42842fb85f2) (w 0x29c27682fb0d46 0x2a217dc6450d3e 0xa2c06b801b036a 0xbec33d8b2d048e)))) (q (q (q (w 0xa0c01b80d50d5a 0x12c15b869905f2 0x1eba0dac1450506 0x29c23082e70b1a) (w 0x291435142fb8d3e 0x12c0a281b505f6 0x6d61878b4e828b 0x9aa094c4610251)) (q (w 0x1b9429d853d0d36 0x100a135c1c709da 0xa5429e81d1106e 0x2a2c23087e50f8a) (w 0x141217dc31f0a82 0xda416d890b043a 0x1f44266837d06a2 0x13b4230854d0806))) (q (q (w 0x118420187d10702 0x242c2e4813a843b 0x70c1a382db0232 0x8741ac83510362) (w 0x11842a68403099a 0x8761a884028277 0x3b407986ef0d05 0x1914276826b0196)) (q (w 0xbc437f860084d7 0x14441b6858511a6 0x1a0a188c6ad0a82 0x10fc0d883590242) (w 0x2a6c1f684cd0806 0x14b2090c8730622 0x2c54341860102c6 0x32c07680f3059a))))) (q (q (q (q (w 0xaf412382fb0656 0x12c053826b0cf6 0x1a640ae84610d5a 0x1ac409486a3137a) (w 0x6c634f8645028a 0x48429c881b0d49 0x19142a684ed0276 0x4864de869908c2)) (q (w 0x18040b180291575 0x91c19582cd162a 0xadc06a81210cf6 0x1a640ae81b10d2e) (w 0x1a8c3568461137a 0x1a7c02580a70252 0x514358854d0c8a 0x9c01180908097))) (q (q (w 0x486238840c804f 0x188a094c16707f5 0x58c55f413b8096 0x13ec1e78a94828b) (w 0x4ea0d8c5610956 0x92c2ff426b8176 0x8c3c342b7848e 0x233446e87cc85f7)) (q (w 0x4ea188c58d0552 0xbec34143698f9e 0x10b44cb88db07de 0x55c50e42fb8276) (w 0x1f4c17882470652 0xbec0e88911053e 0xa0c1b488db0a7a 0x4ec21686ad0a92)))) (q (q (q (w 0x1a643f8831085f7 0x114c322813b05f6 0xbee09d80e30d46 0x4ea188c07d0121) (w 0xbec15a826b0cb2 0x2ec4cc42b58646 0xad609d842d056a 0x163437b865d1061)) (q (w 0x114c08780230bde 0x236c1f683ef132e 0x10b4087805d085a 0x4ec15a826b02da) (w 0x38451d868284d7 0x4ec135845301b6 0xace159897a84d7 0x1a7c135c26b0d45))) (q (q (w 0x1dac0c78104856b 0x41623684610aca 0xff217dc5451695 0x1fa21b4c44b07da) (w 0x246415388550282 0x506189854505aa 0x1f5a1bec0d51629 0x5ac1c0c2af0182)) (q (w 0xe641f6853e88e3 0x28ba2b1c1910326 0x27822e4c54d0642 0x153c3a4465988c2) (w 0x1bae22586368d37 0x1dbc37983ab0809 0x14d41fe46ef8a9a 0xeb606083ac8ec7))))))) (q (q (q (q (q (q (w 0x1e6a3b5c42b15ed 0x14244ff476f885e 0x10b41f68a188f0f 0x3c1a383fc8f5f) (w 0x2fc05783a30732 0x1bdc2558a4f0a6a 0x114c21681831452 0x1a6e34d86f28f8b)) (q (w 0x241429a842b07f9 0x1a6c35682e10f82 0x60c32e43fd88a6 0x114c3b5469b885a) (w 0x10b40bc865c8ed7 0x73c1bb84dc8f83 0xf6c25043778a2a 0x1a6c3e245158856))) (q (q (w 0x11f456547c588a6 0xe641a547cd915e 0x14d4599800f0fa7 0x20c442d8b450b7a) (w 0x4bc3c147d788a6 0x11f4579412f88a6 0x1fa604283cc88fb 0x26923f8c8a90d49)) (q (w 0x1fd61ff810f07de 0x1fd2410c9bd0da9 0xd1a3fac42f1476 0x1fd420280e101b6) (w 0x1a6241bca3b085e 0x31c311483f9152 0x214e05d883690a3 0x2ec439c461106d)))) (q (q (q (w 0x55c0ae863310f7 0x2ec3fa48938cc6 0x55c48d489582c2 0x2336454813a9133) (w 0x10bc03688c30709 0x243605d840291db 0x55c320887b0c41 0x22a4356491182ba)) (q (w 0x173c01988149237 0x8041018a3705ea 0x1a3433e8849039a 0x21d43d282f10a12) (w 0x14dc2a885710ada 0x126422085651676 0xbd63478641092e 0x1492347c63f0ea9))) (q (q (w 0x1ee62f587b90452 0x173c2cd85b511f1 0x21d440a840d0066 0x23e64de86d89093) (w 0x96a4a8c2ed15d9 0x150436a4963842a 0x14244df833a92d7 0x11942ff858102de)) (q (w 0x25de24d849707aa 0x226411f87870a49 0x15043468ac912ee 0x13ec2208b431626) (w 0x1a54321879d0f02 0x190e32086910cfe 0x186a3c3c9510c7d 0x22663aa88b71346))))) (q (q (q (q (w 0x226445bc16f169d 0x15a427d85010ef6 0x2c9c36f84610cf2 0x1fc44a886430f0e) (w 0x10bc036838c8c87 0x23b61ab88ec8f0f 0x22961d6842f1149 0x159429a83571219)) (q (w 0xa5c0e885f6921b 0x25de2a48303016a 0x23343098667116d 0x21d42b882f1121a) (w 0x246c24b88290882 0x2544321846d0fe2 0x19c423886ac916f 0x11840da892288e3))) (q (q (w 0x11c431c815b0c2e 0x15920dac1570ce2 0xd8c40a44718ec6 0x180c3b1c06d070a) (w 0x110424a83cf07aa 0x11b43d1835708e2 0x1dfc1ab84708f47 0x1d8a40aca7d055e)) (q (w 0xe043bf860106ae 0x12541ea83cf02ae 0x19121c0c46d0882 0x20541c08191075a) (w 0x184a1c0c15708da 0x199c178815b169e 0x55c43a85710c6a 0xeb6236813b08c2)))) (q (q (q (w 0xeb21bbc377001d 0x1fc40da83811152 0x20fc45b89510c86 0xe0628b8ab6836b) (w 0xeb624c83cf11d9 0x6d445488ef0cf5 0x214a321c91b059a 0x191443947638cf2)) (q (w 0x188c0ab877f8f9e 0x6d432188a902ba 0x205621789f68c87 0x110433880e31129) (w 0x11b43d286c3092e 0x22a415e8b52907f 0x1b0c41f8a370196 0x125c22085650f4a))) (q (q (w 0x190c347846d0646 0x21ec31c42bd836a 0x19c415e815702ba 0x22a401442bd836a) (w 0x18fe31f86948053 0x11042928187092d 0x15343ce856509f6 0x11840b08852830f)) (q (w 0x61c45486b08d1f 0x61e123832905e2 0x1f742b2854d0ec5 0x55c0ae84610aca) (w 0x190c0da863f030e 0x27b45a14187857a 0x15345928565095a 0x137c2738b271592)))))) (q (q (q (q (q (w 0xaf432187f1030e 0x244423682f4830f 0x126417c884885eb 0x91c47782410652) (w 0x11b427384f31286 0x41433388528acb 0x18d2082c1570f46 0x142c3d281050052)) (q (w 0x5740ab846d0ada 0x61c17a84610aca 0x1fc40da8643057a 0xa445486a28053) (w 0x41619881168053 0x17ec10d883d1215 0x12c40638333027a 0x245c45d85da830f))) (q (q (w 0x72c54041b582c6 0x85c2ed825b00b2 0xcac166890b0a5a 0x19f43f281b5047e) (w 0xd8c06580d502c6 0x12641e7840b081a 0xc8c2c9854d08c2 0x6d60ae84910052)) (q (w 0x85e23080c70765 0x26ac03e83310129 0x15602a810c84b7 0xaf623085fb1215) (w 0x61a17ac64d0d1d 0x1b4c35282e708c2 0x1d1a0c3c4910052 0x19c4347433391e2)))) (q (q (q (w 0x15b6531840e8acb 0x18440b182170d49 0x164c2a687390caa 0x61c24880290646) (w 0x28ec54941879166 0x4ea308c357014a 0x354346867d12ce 0xeb4310840d10ea)) (q (w 0x1a540c388290bfe 0x1a44203858910c6 0xeb633f84910052 0x181231fc8ed0c35) (w 0x4144b7464391da 0x17d41bd83c7017e 0x20ec036825b070a 0x186c0b58357085e))) (q (q (w 0xd5c3c341058b12 0x1624082861b09d2 0x1b5c2c4874e820b 0x190c2c4863e84b7) (w 0x52c08d82568c7f 0x17d40428059012a 0x23f429682690ea2 0x3541738165166e)) (q (w 0x162431e86790c36 0x242440140858196 0x1b64359848f0106 0x18143138b3701aa) (w 0x32c31f80850b26 0xf542218435081a 0x12444a3825b07a2 0x18fe1e784410cde))))) (q (q (q (q (w 0x5de05d81770fe9 0x35436189670d59 0x32c33881770c72 0x190e05d840482ef) (w 0x1e1e1ab874f885e 0x13a40ca8901070d 0x77a3d1c3570b3a 0x35453181bd009a)) (q (w 0x17443c387a30c6a 0x14842e7834f0b6a 0xd8c019817710ea 0x105c205840d0452) (w 0x25342c9844308d2 0xf3c31f856b09e6 0x19bc24b84990882 0x12440148187075a))) (q (q (w 0xf5408282f482ef 0xb242f1849b079e 0x119c235840701f6 0x416236825b128e) (w 0x29c04a82510289 0x17d407f808300b2 0x2cdc29680850ea2 0x269c24d861b079e)) (q (w 0x9b40b282690bc6 0x19e4380846105ce 0x11b423285890c7a 0x234a042c46708d6) (w 0xd8c0a280950462 0x40c20780a70092 0x2a320dec08301fe 0x32c06a81530aee)))) (q (q (q (w 0x2cdc36c8083037a 0x126c3028909079e 0x178c230826d134e 0x1b2432685930c4e) (w 0x251c12d8105010a 0x1194236846b08ce 0x61c248802902ee 0x1e4c1ab8642810b)) (q (w 0x11b40b087630b12 0x17d41b788d2820b 0x59449082690ea2 0x162444c82e704da) (w 0x6f20bbc46d08ca 0x35447c81bd87ba 0x1814546826d1212 0x5dc32685930c4e))) (q (q (w 0x8fc1248509020a 0x11041d085290a46 0x11b44a383d30936 0x2141cd839d08ca) (w 0xeb40c384910052 0x12cc2ad8610810b 0x137c5928357095a 0x98c1508976820b)) (q (w 0x29143614177926e 0xb84590877d02ee 0x414256813b1646 0x13944a386db164a) (w 0x21426f84e71652 0x61c2488029075a 0xf8c1ee8750810b 0x10bc2308642820b)))))))))) (q (q (q (q (q (w 0x96e0c3817786ae 0x1682164c46d10e9 0x944206800f0196 0x100c0a283ed061e) (w 0x31c35642f588c2 0x2cdc2fb805905ea 0xb9c30b852d04d2 0x19c4236815b08c2)) (q (w 0xa40ab89470c72 0x1ac2187c3570922 0x17d402c82f5018e 0x186c2968269166e) (w 0x18f40ad846105ce 0xa42c481570cf2 0x136217ac3570922 0x100c1ba81cf0a5e))) (q (q (w 0x69c063862b1142 0x1674274813b0356 0x187c31a8269095a 0x4ec35341cf86ae) (w 0x194c58f86c0869f 0x6ac06a83631142 0x102c280818d095e 0xfbc485827f081a)) (q (w 0x279c29785350a7a 0xd3c06389670806 0x55c17382c9039e 0x61c18782f506ae) (w 0x73e230808504b6 0x234c12884e90a35 0x1641b78095070e 0x14b43a885f50106)))) (q (q (q (w 0x186c1348105166e 0x56c23082e704da 0x73c232846d0c7a 0x1244014858906ae) (w 0x96c0428157030e 0x2a3428b8668839f 0x23e42a6864d0d66 0x164c2308ac704da)) (q (w 0x12c434c4251966e 0x181412882830576 0x96c0e7862702b6 0x2140c384910052) (w 0x24cc5318b14810b 0xcaa0e7c747071e 0x242c03b82cd1196 0x1d2441884ff076a))) (q (q (w 0x1b0c2a286691582 0x110c21a840d01aa 0x1d1c31c854d076e 0xa434885930ce2) (w 0x96c19181870922 0x125c220866f073a 0x94624c83cf010a 0x21431081b50bfd)) (q (w 0x126412883d504b6 0x82c2d58050836b 0x13040ef81db0032 0x1461b187a30c6a) (w 0x82c026801b0039 0x7cc0018343041e 0x35418085c50b96 0x14941148051019e))))) (q (q (q (w 0x103420584fb0066 0xca416682bf0ace 0x6d412388f111de 0xf542c9856b0a9a) (w 0x19bc22083cf04a2 0xa424b8499073a 0x21419181870922 0xc7c33e400384b6)) (q (w 0x6f406580d502a6 0x190459b8ab10106 0x58c232826d08c2 0x153434886550bfe) (w 0x61c203862110c6 0x76001825b010a 0x73c122801b162d 0x178c2ef849b07b2))) (w 0xce3a386f90b6e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10847144930335655264275),(1,626462041376871334562788728864),(3,1040455223477985427),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(13,468400752277233669),(14,626462041376871334562318581792),(19,7674732831760427630725),(20,9445872499604613038167),(24,391843405828792327),(25,152463782312142222596237584196572820013081),(27,1491011),(30,9076843046387410083975),(32,999917878961823879),(37,9335092931777203462169),(42,55616491349509745386070151),(48,2576128490155799620174094440783916),(53,6678482547142590365841),(66,9335011860383150039104),(68,113260906021007),(76,297250221199507460),(78,344397826762936658856264029681105669103763),(81,5071174397523272421231499501068471),(82,1031445275242569881),(84,297249121486553092),(85,534850247008244319655849689222),(105,860289795288826018),(107,47832917008403),(108,56630687752199),(111,65289927187903518518485139),(120,972895730301067411),(130,1144034166146474110),(143,1126021967399051411),(144,69825095983126),(145,9224358429639392583858),(148,123709823844559),(151,9408979012006949691541),(152,66800826099900788803485832),(156,5132014196879643602470381626327185),(157,1139537711398584407),(159,70126220505415531538866201),(160,633902378470203568684721840290),(162,9335043388883439091857),(186,1139534415213011140),(187,139103590588569),(192,76472860044292305928265860),(194,76472859994754360032903313),(195,9335079439121337032791),(196,631423777755100336306609701014),(197,959366236499771539),(203,10773366935950163247108),(204,7047480494406002581666),(205,9408852905718818726041),(214,851279296895164548),(215,1026915284316102788),(216,348491185633567224980462000901446343073833),(221,76472122016892924422422673),(222,344402645863515425387439129634921234243606),(233,819750800968704134),(234,1035923583082487942),(235,1035927981732978822),(238,855786744276238478),(249,1769972931565568044),(255,5192923325110599020957758645354656),(256,102266259734690),(258,959372835650085017),(267,9408979013656217297056),(268,6789122479188201341063),(269,125355601207437),(270,990909030104408212),(275,13503584176538181550119),(281,9076622342514455814294),(285,8301732974134400450693),(288,571992889958408224),(299,869296994543485073),(301,9335011860386908217431),(303,105564995911824),(304,1071984270166769830),(308,990909028627644563),(309,9335092949921024442455),(310,139103120875733),(315,626468994951359375908892221589),(330,855785096552431766),(332,8302016734450324963473),(333,1107986675685154966),(334,101167217877125),(345,7121204408760111628423),(346,1139537711398125655),(347,756683909819277361),(348,9445872502354197782721),(350,76473782489599975722582164),(355,1108009767241474203),(357,4169428057811008667684),(360,76473081517817778801025186),(361,106115557081250),(362,77380587377132908953485472),(365,139100905914530),(369,1148557008301613246),(370,77380624540853523803013136),(372,103915996954786),(381,9445881522746383933623),(382,7859069662060277170216),(383,1139536614907355329),(385,869299743725289634),(387,959365686676734084),(392,7674566190327542120583),(394,105015642783906),(395,1148522920622260386),(396,140200551743650),(398,77380661434325732129390767),(406,8191286718314249896081),(409,7181180969),(414,77078355922229801415622816),(416,80273342496835),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(435,436884902143983641),(436,1139531116745236676),(443,74357461319995124302078087),(444,1013431976379072662),(445,1035945575865442438),(446,3579060193706555678737),(447,8301967182756507205777),(448,1153061707239252143),(457,923326993851793540),(458,932334193106534532),(459,986377388634980484),(460,119860593524899),(462,53332622811168),(465,9445872495206566863053),(472,869294245227544724),(473,77078356079875580388180116),(476,5839134799),(477,57181517520975),(481,9076770979996205965462),(506,10133889062),(507,10268876934),(509,1013430876934627488),(510,633901773084934050683180032112),(522,999917878962077846),(523,69826371084375),(525,123709488226454),(529,508960088569397265),(542,1148538315932745878),(545,32039965719553885025697858),(552,571992890830938160),(555,1139534415615656142),(568,77380587498748243787415740),(574,1148557008704381135),(590,5192923324204827137579403676155928),(596,9445746397715736682656),(600,139102516609205),(610,495453140528062505),(611,130857387729111),(612,4058752127206894788649),(613,9076798001593970114583),(614,1031445275242807444),(615,9076843046387410346119),(619,1031423831812808851),(621,77380587377136758049489041),(634,106115154485411),(635,139654017376430),(636,4169432579004164341805),(638,200118431744044),(641,9445746396616023343249),(642,130307430383788),(643,138554371571884),(646,38387564236863727164506116),(647,1148541614467235975),(650,9445746397716005167311),(652,139654017630414),(654,131407076245678),(655,139654017433774),(662,8117526762517664243845),(682,1148555905367113890),(683,1144052860663316666),(689,9224480039474923405475),(690,139102516355184),(694,15089828503949330817028),(704,1153061708313116862),(705,8560320698774741164228),(715,1751936540138848260),(716,999903581619536019),(717,477415099498610732),(718,127008962683044),(719,9445602263833815408807),(721,9335083949870810767524),(722,7748447747163028619411),(726,3350793),(727,5131994387723542453034568886919232),(729,3186983),(732,14499618272979467206722),(733,8302034753247149424800),(734,1031445275444158597),(735,1842030525603495980),(736,123314603042287727034376258),(739,3350847),(740,9445881522747256332450),(742,32040297760945562395926534),(745,8560253137630484283478),(746,14942340130748496445506),(747,463901001410486280),(748,80273342496875),(749,756685010740740136),(750,125354124558468),(753,3911128627875028762690),(754,67102135280663800927486102),(755,116558031536260),(756,3285357),(757,4021795574921199894572),(759,864771401797632064),(761,138548264091780),(762,1143994578694602878),(763,80273342496880),(765,8744783632612264771732),(766,1031448024491663508),(772,106115154387079),(776,626467786025566787826424807577),(782,869287647083937940),(788,623991905946860888497117528197),(789,684627416702812184),(795,981897982155882520),(803,1130524467044843668),(805,7674633757517434462344),(807,963850593599782998),(809,819735405523927094),(810,76473781971626089083576337),(812,1153060609606721729),(814,9445746396616225054880),(816,8560329707623531487365),(818,8781695141208258961583),(820,76473782494107423305220258),(821,1035908187637710950),(822,1008886589873487968),(823,6308945987),(825,436884902009765913),(827,127008022667411),(832,1153061706366836926),(833,98965845491844),(839,139102516428953),(845,77379554481078466382405785),(846,9408978994412616229012),(853,436884902143926289),(858,572019282063188035),(859,9335065928322052685958),(869,68915560935102388437680265),(876,981897982156210240),(881,7268841412844082880644),(882,1148518522240155798),(883,8560329705973257527462),(885,76472712510885858941009944),(887,633902378470194576331089027220),(889,9445872513899271258316),(890,4169459613797343305769),(891,77380587534781988810170516),(893,7231862348606625349765),(895,508942496181723153),(897,959367338091946117),(903,140204712927415),(910,981902380337037398),(917,1008926177124515936),(923,125358956986572),(932,119860593524848),(934,69521425837986203972141206),(935,120960574849177),(936,1144034165945630846),(940,126456051867702),(941,9076653869361651949718),(942,846777897163497605),(943,106115020243097),(944,1148536666665402575),(946,391843406298685460),(947,69826572509246),(948,1153061708313116883),(949,1153060607929000143),(950,4169432557562009690129),(951,1139527817807634585),(952,846776246486589580),(953,84122774044758),(954,959382181498790021),(955,47832447107097),(956,833265441161150488),(957,106115691282594),(958,9335097462319832539309),(959,1139527815794000025),(960,1148557007965921468),(961,1148557008301686972),(962,1148557007965921461),(963,125908847075481),(964,14563876960),(965,508967237945262128),(966,119307280056406),(967,7932847631706153353351),(968,1148519072331612310),(970,1062975421309026473),(971,9076843046387410722982),(972,120960709206164),(973,1139529467276443853),(974,1153061709319864508),(975,76471347307691621823561876),(976,125908847091925),(979,1031425481885761669),(980,1031424932129742981),(981,1112492474403037332),(982,828746454143238280),(983,1139534415481446553),(984,118761551667348),(985,5132068656567198261872026636910624),(986,139648245604478),(987,572019281995890736),(988,153825244228801787184464075399390596300844),(989,103366442524819),(990,968383332164452484),(991,1148517422460141730),(992,9445746396616023728281),(993,7932955736241568268438),(994,77380587534781988608680089),(995,140204712927420),(996,4361173682034490242070852326752391),(997,1153060609606779061),(998,5172640915810359572718915551756352),(999,1253525),(1000,1139529467276443796),(1001,65894242622850078675615876),(1002,1044953874564694152),(1003,633901773121827541580049457358),(1004,1108004270019068039),(1005,118761551667347),(1007,571992890495336480),(1008,959364587232329875),(1009,945856537129287827),(1011,1139511873076895892),(1012,8781650092566125265031),(1013,1139527815995498665),(1014,69219120699700039325655188),(1015,118210453495989),(1016,140754468765909),(1017,1013428677844189334),(1018,66498779121451115710955668),(1019,9408663735840623763606),(1020,572019281996005438),(1021,8560158544446727987336),(1022,1153060609606820021),(1023,1148555359906676919),(1024,9445872477612233072813),(1026,9445872500154771898528),(1027,88515048603696),(1028,572013781887410217),(1029,508942496047505425),(1030,1044961022799683748),(1031,9445881522749001547998),(1032,9298203974172413624516),(1033,1139514621721690274),(1034,1031441426750316692),(1035,16980336855),(1036,99516071190662),(1037,1139538264443338957),(1038,9076626847213997441172),(1039,1139534415213011077),(1040,9408979014755728277568),(1041,1148531716178313370),(1042,10805075984),(1043,1153027619828400290),(1044,508960090515308561),(1045,5192871332535827907674167399800992),(1046,1148539963320828054),(1047,184665178586136593),(1049,125908511531156),(1050,846777347407683748),(1051,8117526748224013148308),(1052,58337681405931763667304593),(1053,125908376821907),(1056,140202498285778),(1057,828761849185280148),(1058,9335083925128846000281),(1059,58337607600940520563802257),(1061,9408965512754617868478),(1062,247720521641435143),(1063,9334921796642577686697),(1064,117108190126104),(1066,77380661434359820144066734),(1067,4169464113549619372064),(1068,8560320698775009263749),(1069,9335065929974743187652),(1070,869299194305118384),(1071,66498742345056558267900038),(1072,77077507516117049700319382),(1074,14295687315),(1075,990912327162527892),(1076,292766963879641105),(1077,1013430876867526816),(1078,9445602261634590720145),(1079,9445602263833815302289),(1080,8560104494653659881605),(1082,69826572509278),(1083,8117414164280642797713),(1084,869298644079460514),(1086,609126650177158998776142250116),(1087,846777897163571333),(1088,62871226962398830050476096),(1089,557139516457641665558668968084),(1090,65288783476258500376731781),(1091,9445872500154570481824),(1092,1153060609606516845),(1093,7969822190145161576581),(1094,1139511872942538905),(1095,626466576951970530032676773913),(1096,130307430383781),(1097,9335079439116572041249),(1099,1139548159779283132),(1101,1126004373065261234),(1102,609136019573626447386241253544),(1103,846777897163235461),(1104,76472675441738631538278548),(1105,126458065313903),(1106,7859195787042723635353),(1107,1022420481855627428),(1108,140754468642997),(1109,1022418282630906004),(1110,8781690634858913120422),(1111,1148557009039925461),(1112,9408852906269715513494),(1114,8523224525002509566087),(1116,67102135271651103980306577),(1118,8449437547608159715461),(1119,9076874545743393079471),(1120,8523251547150365401238),(1121,13355434071),(1122,8560329700476370092167),(1123,4685981960860727042096),(1124,9408965512753543889007),(1125,79169199677481),(1127,8117414159882596286597),(1128,140200014946457),(1129,1071978770998018193),(1130,116557896622121),(1131,6494006103054195196039),(1132,125353989644329),(1133,9335065929974743187604),(1134,1139516821281816738),(1135,7969952822021810364549),(1136,864770297587703849),(1137,77380587534781986662424744),(1138,633902378470275646072586412194),(1139,954862636805177476),(1140,95119098388615),(1141,9335065917328211648672),(1143,508942496047636512),(1144,62129588150313),(1145,9408979023553500029150),(1146,14429888659),(1147,34088551653395),(1149,56628540153878),(1150,106115690905654),(1151,869298094457921700),(1153,76473118411307575621886121),(1154,1153060606586691772),(1155,15302303830),(1156,10805051408),(1157,1139548160517644476),(1159,7674768869354546274440),(1161,972895723387936791),(1162,122609976639614),(1163,936845490254913669),(1164,1148557008100139191),(1166,9334921796642577711264),(1167,7637744768020833730696),(1170,609136019684333933426464112808),(1171,122060287959175),(1172,923334691372802181),(1173,9408965508355497582782),(1174,1148557009039663292),(1175,58035376132517817715196052),(1176,1153061705292939440),(1178,127008492937429),(1179,869298094457921684),(1180,47833453633555),(1181,391843405828882440),(1182,1139516820879220900),(1183,76472417268391341102235800),(1184,77380587498732848476881044),(1186,1157565308946219072),(1188,76472970819332340091977876),(1189,885524789128048197636),(1190,69825498570784),(1191,108312969494662),(1192,16980090944),(1193,8412674663847988084868),(1194,468396903785209861),(1195,47832447107091),(1196,7969822190145161576583),(1197,9298118379386046660742),(1198,106115557138606),(1199,990910129817288885),(1200,8043748802220791185540),(1201,864795044183654568),(1202,9408843900169905340502),(1203,117110941868213),(1204,972895731106373767),(1205,1148553707551244352),(1206,1148555359436914863),(1208,1130504673687797908),(1209,564557484106178380711456882836),(1210,1148538315999994054),(1212,1044953874766020741),(1213,6789163015433339699335),(1214,6789217066326187851929),(1215,7859141737249454276770),(1216,1026922432013189160),(1218,959370086871089316),(1221,74356059200793093166407842),(1222,7859141730651176378516),(1223,68010194880076613185478804),(1224,828762947890700311),(1225,1153045214162182297),(1226,7969822201690503454853),(1227,9335065929974743072916),(1229,74357129233564152391721113),(1230,10134208599),(1231,7010591510958125006983),(1232,15436906601),(1233,4169450606599229276177),(1234,7785255666367503343748),(1235,508960090381033489),(1236,7969822190145161461895),(1238,1076457629264707728),(1239,846777347407683732),(1240,1044942874816946247),(1241,572019282331623472),(1242,1067422938259316784),(1243,990912328840544404),(1244,9445881521099733712991),(1246,140204712829121),(1248,8301863596116787011719),(1249,58337681405932864185581713),(1250,1031448024491663570),(1251,1013430876867567764),(1252,8302034716959037333646),(1253,1004423673317326988),(1254,47833453879321),(1255,15101255815),(1256,990910679573217413),(1258,436884899660742676),(1259,828762948898160788),(1261,1013429776952729733),(1263,120960776315013),(1264,1153060609606779073),(1265,1013411083510292628),(1266,8449455562006065258644),(1268,972894631594926228),(1269,1328617970402385926),(1270,1148545463832297679),(1271,8301967182757513920662),(1272,828761848916811929),(1273,119860996194508),(1274,83571339952152),(1276,9297974255951700541494),(1278,1153061708313141438),(1281,8523251547150365376678),(1282,7969862734087149789317),(1283,1062977070777933988),(1285,8560226112736332939399),(1286,9076798001593970114695),(1287,1153045214564942040),(1288,9445746396616224137297),(1289,141302278127743),(1290,139102651064525),(1293,139102651064473),(1295,1153060607593439420),(1296,8302034753247350726816),(1297,184665178586120209),(1299,123709689569415),(1301,77379554490089513927573649),(1302,47832917008409),(1303,77380587633858430155210914),(1304,6789122479188201341073),(1305,16040902799),(1307,69825498636310),(1308,990909029164458132),(1309,120960574496901),(1310,8117526774614708363397),(1311,11207630870),(1313,950360688592978068),(1314,572010484828921881),(1315,51682885427219),(1316,544751954966973252719281979540),(1317,572004985794387993),(1318,9076653869361651949734),(1320,999917328065044630),(1321,864788446912544809),(1322,572010485164728400),(1323,8302025743299115614368),(1324,77380587521266241924136993),(1325,69826370871355),(1326,831924723608170158328480210953),(1327,8302034753247350358161),(1328,139103590605013),(1330,463918594066292761),(1331,9076653868811761819798),(1332,51682885427225),(1333,4685936904520669257750),(1334,98964503003190),(1337,631424986976103888759909777558),(1338,631424986976103888759440015510),(1339,1134991228535906436),(1340,5192923324203904674262835413663904),(1341,74357498236005667501957255),(1343,139100570427539),(1345,1139514621787897910),(1346,7121289988698641997972),(1347,9372085538152712339582),(1348,1157564200911634496),(1349,1107989974287311011),(1351,999898081778991158),(1352,1130507972356915350),(1354,4169450606598088564777),(1355,138548733993092),(1356,106113677393944),(1357,119860593524916),(1358,855785096552431751),(1359,138553096519884),(1360,1144038015041675390),(1361,1035947774888738918),(1362,9445872513899271258321),(1363,10805444672),(1364,13355376662),(1365,9371594577066536214561),(1366,4169459613796068098093),(1368,981897982156013608),(1369,1026921330488950916),(1370,1148544912465641617),(1372,1153045214564942032),(1374,999919526551486614),(1375,76472675441733133845823633),(1376,1148555360443424943),(1377,1031427681043259561),(1378,9335065917328345866402),(1379,1148540514217754688),(1380,11275149415),(1382,8744801638765108428936),(1383,815235105438089240),(1384,1062977070777655460),(1385,855785096552456327),(1386,999887088273965119),(1387,1008906931979452512),(1388,76471605571119701638324386),(1390,8302007711856162185364),(1391,628947897455209185316324098214),(1392,8818579617206003564698),(1394,70126220505421030774784055),(1395,123156577460320),(1396,463924093772226582),(1397,123709890871443),(1400,1153060607929073880),(1403,1153045214430691535),(1404,8412476490071019692164),(1405,1112516666678870180),(1406,138550747259012),(1407,941349636483694696),(1408,1040432131183337622),(1409,7674777876553801015432),(1410,837766848812695697),(1411,4169450606599229415441),(1412,1040440926202380420),(1415,9076843046387410657446),(1416,140204712886465),(1418,436871705521209361),(1419,436871705521192977),(1420,42540285907390561996526975170991505576),(1421,8560221604188903317640),(1422,725127372453650452),(1424,1044961022799421573),(1426,126455112343654),(1428,11275624553),(1431,7969822202790015082632),(1434,18777576775420702344801039537553113129),(1435,139103590523025),(1438,15436513385),(1440,68010268698602297288294545),(1444,127005875118215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2648364,get4 s2648364 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2648364 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c5430b81630379 0x2b0433440518ce2 0x14406a86c30a8a 0x9b4019839b0e92) (w 0x19c431c854d08c2 0x119419184910b26 0x89a019c46708d6 0xc040ed8525036e)) (q (w 0x82c10885c70be2 0x1ee42e085d503e2 0x22e2028c3d3057e 0x103c48580cb0a02) (w 0xdc3288607104a 0x1ecc32a8051068a 0x164c19482cd0a9a 0xcc12388f111de))) (q (q (w 0x11b42358467003a 0xa412d800308ca 0x21419181870922 0x761ab8a388007) (w 0x14bc1f68ac10c6d 0x118430f84cd028a 0x164c4288b370a9a 0x1244014825b0bf2)) (q (w 0x57c0ae8323030e 0x2072001c0850006 0x9c42664033854a 0x3c1a540518a7e) (w 0x156c02883ef07da 0x206c25989ed1642 0x12b42a0859d0276 0x164c59283570a9a)))) (q (q (q (w 0x1244014825b1592 0x137c0428323030e 0x105a001c0031652 0x13bc1c640518a16) (w 0x2161ab842f00e2 0x1dfa067c5391035 0x1f3c0b0898d0562 0x192c46e41878006)) (q (w 0x148c1d085e2836b 0x1b5c34e86a8839f 0x13044b5858483e3 0xe8436d85230a12) (w 0x126c22085e30f02 0x269c484420b8a9a 0x22a43f68945057a 0x124c4de869908c2))) (q (q (w 0x11ac23382f10416 0x255c47b840f08ca 0x7c44a880a9148e 0x40c05380170062) (w 0x1534141803701fe 0x1fb41d941f181aa 0x1a6423080c70417 0x7c40ab8951137a)) (q (w 0x15ac0c3800313ea 0x83e1ee8b0283e3 0x31c17681630415 0x18e432a85f908c2) (w 0x7c42a680030c46 0x291c054420b830e 0x89e00b8283006e 0x118417687ed0e71))))) (q (q (q (q (w 0x3544ea80a70d5a 0x91600181f10416 0x58c0de81bb1535 0x1914300846104da) (w 0x6f60e7849a8377 0x170426082430f15 0x16cc30a800103e6 0x16a42d385ad02c6)) (q (w 0xbb43f68053057a 0x89417981bb08c2 0x2a44ab88f7081e 0x119423382450caa) (w 0x29c0188017044e 0x82c06a89d50206 0x153401b800303b2 0x1fb2029c28303e2))) (q (q (w 0x6ee23080c705da 0x55c0ae8623042e 0x61c00181f100a6 0x188c3bc84b080a7) (w 0x73e0c3800303b2 0x19e436f83b10d61 0x3fc053840d08da 0x14c00181cf01aa)) (q (w 0x7ce06383b083e3 0x252105ca69039d 0x17d402b807d020a 0x9a413682590a5a) (w 0x1b7c30d82e708c2 0x56c105846508da 0xc0f88157039e 0x284c454405780a6)))) (q (q (q (w 0x102c26086350276 0x11b417c82850ae6 0xc8c02984910c7a 0x22a2082c18700ae) (w 0x41452586b10b26 0x124402980570646 0x13bc1ab838680a7 0x18943f5800280af)) (q (w 0x4160c3862300a6 0x1a6432285890281 0x4ec02980030d2e 0x3142fb4141830e) (w 0x2a9c17382691492 0x19c415386090616 0x14c00186c30db6 0xcd20e7c4970882))) (q (q (w 0xa9c12c816f05ce 0x1b7c36388fd0c36 0x12640e783d510ea 0x5060a080530006) (w 0xc2c0b781b50669 0x20a4309825900de 0xa9c24c83cf0e82 0x50436086d50cce)) (q (w 0x61c09d80530006 0x17c03485f68283 0x2a6c09c890e80d3 0x29cc325848f05b6) (w 0x19bc2218163086a 0x125c22083cf073a 0x12641e885450c8a 0x153432a860100de)))))) (q (q (q (q (q (w 0x103418f80cb0d5a 0x15a0dac6970d52 0x180403781b51186 0xc2a686ad0caa) (w 0xf3c0c3813b00a6 0x1ab20a0c1410932 0x1a9c0a086b110ea 0x6f20a0c1870276)) (q (w 0x2a3a0dac46708d6 0x504236846500a6 0x130c2a688c8839f 0xdc3808545063e) (w 0x19a409c41f1868a 0x58c325809505b6 0x82e1e7806f08c2 0x1ab432a8601036a))) (q (q (w 0x15342c285091466 0x1aa43228545063e 0x73c0f886970d62 0x61c09d80530006) (w 0x6d60a0846d08ca 0x1954309820b0379 0x16142848a330e82 0x151418f854d1042)) (q (w 0x1cfc37886670e8a 0x11ac23381b50d82 0x4ec0a0846508da 0x50602981870006) (w 0x5020dac8750dbd 0x13bc40641bd85da 0x73c29d8984839f 0x50435f81a1037a)))) (q (q (q (w 0x16720dec00300a6 0x82e35f81f18342 0xc0a087eb0379 0x4ec43a86c08283) (w 0x1dec19a82ad0d86 0x1b1c329846d11d2 0x26f4296826904b2 0x1acc541860308c2)) (q (w 0x14c0c380030c92 0x5040ad815d02ae 0x2b1c13641bd820a 0x192c56083e30db2) (w 0x85e03789bd0a9a 0x22041d388e90a09 0x2cc48581390bde 0x2afc33482db018a))) (q (q (w 0x1934302806f042e 0x15342a28461137a 0x56c0ae81570006 0x4e60de81050282) (w 0xb9c15388470c2d 0x57400186db02ae 0x6f4082814102b6 0x186c47e8838842f)) (q (w 0xa9c1738875044b 0xc09c8217036a 0x56c0ae815700a6 0x4e60de81050282) (w 0x118430285af14e5 0x15342a28919063e 0xa9c11241b582ae 0x11b40da86df05ce))))) (q (q (q (q (w 0x211a0dac15708ca 0x1b5430982e7054e 0xc09d81b50272 0x5740ab8053030e) (w 0x6f4082814102b6 0x14e00181bd0fd6 0xe22082c13b0c69 0x1c441d83571612)) (q (w 0x1b4c09cc661085e 0x18e20a0c64d09be 0x61e02984e10aca 0x4e20dac6630d1d) (w 0x6d409cc59d031a 0x1a9c02984df0006 0x2cf2082c187020a 0x14c08280fb0096))) (q (q (w 0x18d410286d48097 0x44f589cc820b 0x5c018846b0152 0x35407f8103081a) (w 0xab445381ce8003 0x1b6c018c1a105c2 0x61e25e84e11342 0x18ca0a0c2050281)) (q (w 0x50430f862705a2 0x2682082c187020a 0xc60c386d50062 0x14142ee805f0ff5) (w 0x1e7406480b508ba 0xb842c4869d0f0a 0x1cf202fc4df0da6 0x14c082805f148a)))) (q (q (q (w 0x7c4018405f8006 0xc402f86be8063 0xc602580530006 0x9841ba80db0691) (w 0x70c43881ed0462 0x10bc038879f0226 0x202fc0c10562 0x17c31989a1097a)) (q (w 0xc0ec89a10cc6 0x18e2000c05309be 0x104202fc63509c2 0x41606a8289097e) (w 0x29c472855d04fd 0x11b44ea87550227 0x12ec270810508ca 0x14ec26f835715f6))) (q (q (w 0x64c422805f01aa 0x14c00181a1039e 0x27540898744820b 0x414534846508da) (w 0x64c422805f01aa 0x73c25d8afb0a76 0x68402984df06ae 0x6842ce80030002)) (q (w 0x1d62000c0030002 0x12c01880010416 0x601b80530006 0xdec00780cf0edd) (w 0x2141b48389077a 0x12e1ab842f00e2 0x17e26f89a100be 0x17c26f81391125))))))) (q (q (q (q (q (q (w 0x14c000803102ba 0x18ca042c4070006 0x17c042813b03e2 0x101c000803102ba) (w 0x178a000c0530006 0xd2a018c497073a 0x2b4c559405f8016 0x7144a9879e810b)) (q (w 0x33e38182a3037e 0x4160c68193039d 0x26841ab89031679 0x402984df0006) (w 0x79c11688128227 0x280c0cc82a3106a 0x6d409d82a304c6 0x71c02984df0cc6))) (q (q (w 0x600180010226 0x167409c81a10275 0x137c08980010273 0x1b62000c00300a6) (w 0x22bc27f87c10f5e 0xb34403400388a6 0x91c2a687830362 0x6c41d18a8680a7)) (q (w 0x44e229865d0956 0xf5c195808b03c1 0x17ac2f08211041a 0x1bd41cf83b90b72) (w 0x142c12384171366 0x2a9409784aa8117 0x114c2a685870dde 0xda457b87d6825f)))) (q (q (q (w 0x19fc2c6868b06ae 0x4344842b08a6 0x161c2e482e28283 0x66613b867a830f) (w 0x2ac415b817107f5 0x66427d84ff1366 0x17f41b481870d2a 0x5043458357138a)) (q (w 0x190434884530856 0x1c920a0c0010d12 0x18c40bb81998002 0x29740f041778002) (w 0x17ac2dc820d0bc2 0x26cc293839f0772 0x1af20dac50b082e 0x5bc351891d14ca))) (q (q (w 0x6d411f82490c1e 0x1ca437486d11512 0xfb442041bd8002 0x1241e78a0a8387) (w 0xd2c0f08a950e56 0x13ec27f83ef07da 0x13340ca81ab095e 0xbb4063893f0ace)) (q (w 0x91c2c9854d0d46 0xa432f81bd0646 0x2b2407d80010e5a 0x5dc0cc846106ae) (w 0x1f1431941bd8282 0x163436941e18da6 0x18ca0f0c1e103db 0x6f421586f70176))))) (q (q (q (q (w 0x1afc37187f483e3 0x202405d81790e9e 0x18cc39e8a3b0cc6 0x5040f081f10b0e) (w 0xff20f0c1bd08a6 0x149a0f8c6db0ed6 0x81628588751422 0x6d446c81730a05)) (q (w 0x1cd436989bd0e7a 0x50400081f10dda 0x2b240de81e108a6 0x288a0f6c1bd03da) (w 0x81408982e502ae 0x29c39c824700a6 0x10ac22980010dee 0x1ab4063888e80a7))) (q (q (w 0x44e0de81e103da 0x44c376808b0e79 0x7b419980530b0e 0x504564800103c2) (w 0xbfc36d4053837a 0x26f400186268117 0x18f434d87508007 0x119443a41138dbe)) (q (w 0x148c1e784a103c3 0xc08981ed8a16 0x2b242b084fb09fe 0x14d4215835706d2) (w 0xe0458453138a 0xc2c6874f0c4d 0x1b6a001c45306ae 0x145436c408b8572)))) (q (q (q (w 0xd5c1b489bd0f9a 0x14d42b084ff0856 0x1b7a089c453138a 0x22c08981ed0cb2) (w 0x10ac564856109f6 0x22e22989c50a6a 0xf9c0b881e10945 0x1b6c0da82490c0a)) (q (w 0x163454486c90dae 0x2b2400080030116 0x1d22001c4530856 0x201c0d8408b95ee) (w 0xb3427f808b048e 0xda456484710ac2 0x271429a842b06ae 0x6f4029800308a6))) (q (q (w 0x1d3c31c408b8282 0x1ed431e411386ae 0x168c0d685668363 0xe141b7800f09fe) (w 0x294341805d144e 0x10ac1ab83691476 0x27141f785390a6a 0x26d413b40a588a6)) (q (w 0x91c0d880a50c46 0x27141ab85fd0226 0xa7a089c00308a6 0xc6c0e581ad81e6) (w 0x19c42de86690bee 0x6c63aa88090d86 0x1fa20f6c6b50369 0x7c6284836f08fe)))))) (q (q (q (q (q (w 0x13fc2fa8525001e 0x1ac413b80c909f6 0x6c412381ed1542 0x22c2c381130666) (w 0x14d429e83ef0006 0x27142fe83690a5e 0x114c215805306ae 0x45648141037a)) (q (w 0x2a8a029c7330007 0x16342b084ff15ee 0x14d4215835706d2 0x1c9c2298053138a) (w 0x7c2045c0010006 0xd2c2928aa3144e 0x9dc06484fb09fe 0x22c36a82470d4e))) (q (q (w 0x27142fe836907de 0x114c215805306ae 0x2c9434686670e82 0xe00080030e4e) (w 0x2bdc40288870e6d 0x114c2c6842b02e6 0x22e369819900a7 0x142c089c2f90add)) (q (w 0x4bc39c873d0283 0x18cc0458177085a 0x6c6064862a825f 0x222c08a80af15f1) (w 0xaac0b680e315ba 0x4bc319842d0d7e 0x273208ac1770006 0x4be06a82f914d6)))) (q (q (q (w 0x297a0bbc31b15b1 0x161c3f841bd82fa 0x7b600087250e7a 0x7c636187eb0d59) (w 0x33c0bb80850529 0x1afc35289810e06 0x4540f6812f0cc6 0x21600181d90116)) (q (w 0x18c4025c4ef0095 0xc0428001080e 0x214203804a819f 0x4a431b404b8006) (w 0x27141b485391036 0x114c215835709de 0x21400180cf0096 0x271429c81ce8097))) (q (q (w 0x1a8a08ac1a1019f 0x1a62094c0010376 0x4a422982ff022a 0x29620bbc003010a) (w 0x6843b286b10b0e 0x10ac2fe80cf014e 0x29b20ddc12908a6 0x114c00081bb022a)) (q (w 0xf9c02b41158252 0x1240ac80c70c02 0x103c08080ff06c6 0x102443a4057814e) (w 0x142c2fe80570986 0x114c08a812f03e2 0x5dc00180850252 0x289c1c6404b8096))))) (q (q (q (q (w 0xfbc0d180690bee 0xd5c4e280cf06d2 0x12c26f84e10856 0xc042812908a6) (w 0xfb41a8800e8007 0x10ac35b87d1132e 0x10ac063816707f6 0x1c9c22986670d4e)) (q (w 0x4fa001c0010006 0x4135404b85f2 0x13b426740578006 0x2522034c5390a5e) (w 0x66402b80c102da 0x33e448827e810b 0xddc40941158ace 0xfb41a881150d6e))) (q (q (w 0x14bc29a853d0a72 0x10ac22988db132e 0x4a60e881ac822b 0xc8c08a818d127d) (w 0x21402b8003018e 0x2932042c08b0332 0x22e0e382a30a92 0x1adc0c78b0f0ac5)) (q (w 0x14d429c806906a2 0x13b446d89970a5e 0x15c04280c70856 0x12e2034c1990006) (w 0x1f7a042c1ab06c2 0x156c0144115848e 0xd5c25980a50c22 0xc2748139095a)))) (q (q (q (w 0xdd458d40a580d2 0xfb41a5803d0e56 0x1332097c52f07de 0x1db4307812f018e) (w 0x2b9c39686310ab6 0x63400080290d12 0x12cc40d8139032a 0x6ac25684e906ae)) (q (w 0x1a4001859d00ae 0xdd41c14001814a 0xda405a834b144e 0x114c215898f138a) (w 0x140402b81ab0002 0x13a40c684b30272 0x1a4256859d06ae 0xf1428e40018006))) (q (q (w 0x2a4420e823709a2 0x15142bf85810a6a 0xa606488bc8007 0xcda02bc15f10d1) (w 0x11fc5a0406983c6 0x3262238a0e814b 0x4be36680010d9d 0x1c5427d88a30a45)) (q (w 0x4ec38881870ac2 0x129c382843f079e 0x195c0b38817023a 0x4e62a784470f96) (w 0x1c120bbc4e10e21 0x5dc385813b084a 0x111c3e580c90272 0x324218826d0a9e)))))))) (q (q (q (q (q (q (q (w 0x6440c9853e8273 0x61e022829e82ef 0x4e20ccc0010bcd 0x111c4f0413988ea) (w 0x7fa0d6c58d0a9e 0x1a7a0ddc2d50542 0x438441c78002 0x163422d89e0839f)) (q (w 0x69c181833883c7 0x7b649e82a105c2 0x8fc38884e50369 0x1a1438686e10676) (w 0x15bc17882e705aa 0x18b438a870b1146 0x12440f6813b0002 0x6d60f1854d0b1a))) (q (q (w 0x16340da81bb038d 0x6ee0008656836b 0x6d60dd81730369 0x167c14b852b112d) (w 0x69c181833704ba 0x24f413182e10b1a 0x238c27a82a1030a 0xe620c2c58d0542)) (q (w 0xb9c0bf89050cba 0x195c20f817508a6 0xd1a0bfc58d0cb6 0x28544b4896101e2) (w 0xfac20f8175103e 0x5fc34f86a1035a 0x3c60d681b5030a 0x6d40d6817f1589)))) (q (q (q (w 0x11dc25440f181e2 0x139c388417f884a 0xd2c42d89f2830b 0xe64009800b068e) (w 0x2704443845b0cba 0x60c0d6858d0862 0x23ca078c0f10552 0x11ec25241ad8a86)) (q (w 0x1634213818308b6 0xe641a38174836b 0x276c4f9800f0026 0x11cc064417587ca) (w 0x109423d8af08193 0x11340e141bb8b1a 0x40c00b80fe8387 0x6e60dc8776802f))) (q (q (w 0x15a42b3854d0b25 0x7b606389c683c7 0x7c6298853d0825 0x7fe1a4834b0825) (w 0x13f2102c2ed0be5 0x1c1a105c5bf0bda 0x71c350420d8002 0x85e2248398838f)) (q (w 0x64e0c9818f1159 0x85a0bbc3eb02ed 0x15340bb421788b2 0x6b623c81ac82ef) (w 0xe620c9c3710325 0x150c0bb42258916 0x2064102827e82ef 0x440c681910c8a))))) (q (q (q (q (w 0x81630f800d0012 0x17ea113c4591441 0x90e231856709fe 0x150c1e383cb0311) (w 0x1214112418982a6 0x644063827c844b 0xf2449a4245831a 0x4142ee41938326)) (q (w 0x32c32988fb0c82 0x89420984150a96 0x28541b581930cd6 0x66432783eb0842) (w 0x41600680110012 0x164c2b3895d0d05 0x153c3d086f30a0a 0x5dc08283990896))) (q (q (w 0x12440fd81f7142a 0x4400481990c9e 0x15f2082c657001a 0x41433a41778b2a) (w 0x64e29a8562820b 0x64a0f6c45503d9 0x10141ff83fb06a2 0x540be84550856)) (q (w 0xb3416f85ef1016 0x6442f380c704fe 0x240088205031a 0x646082865f001a) (w 0x644297842b07fd 0x197c2f380c708aa 0x340088009020a 0x44004800d0d06)))) (q (q (q (w 0x3dc185829e820b 0xf9c43541918a96 0x7de07b88b88327 0x142c0d984dd0cd5) (w 0x194c2b7828b0a12 0xd3420e80cb01ee 0x7ee082834b0692 0x56400a845b0325)) (q (w 0x3943f9419382ae 0x64c31b8225884e 0xe4c1ca8349072e 0x179a0c9c5f3020a) (w 0x57431b85f31436 0xe541cb81930e56 0x10620c9c1050726 0x4141a583490842))) (q (q (w 0x96621085e684a3 0x4142a1848d03fe 0x15cc42b872a83ff 0x19aa12dc46508f6) (w 0x96c20e85470ece 0xbe419482870196 0xe4c1ca8349072e 0x17d40c981050696)) (q (w 0x9442f3419383fe 0x64c329854b01ee 0x151c43a866a8327 0xd2c1a4841904a3) (w 0x119421480e5020a 0x4141a480e514a2 0xe2427785dc84b7 0x9a60828349068e)))))) (q (q (q (q (q (w 0x40405384010bcd 0x23ec2ed82690092 0x32c082834b068e 0x11940828349082a) (w 0x9a60dd85f28203 0x152c32982590201 0x151c335825b0c56 0x8dc28f410184a2)) (q (w 0x241a128c4d909a6 0x9442748683080e 0x4041a683490ad6 0x1b62128c105072a) (w 0xe5c1ca819304d2 0x20d212cc1050726 0x98c4c5829700d2 0x8240304069855a))) (q (q (w 0x1e2c21b83a108de 0x13844d388290a46 0x1861ea815b0a16 0x1a4329886d002a) (w 0x1b641a085d9055a 0x96c31582f10326 0x1cac128866b0202 0xe5c1c9839504b2)) (q (w 0x78420e4069820a 0xd2c1a488fb0196 0x1a42ed81050202 0x155a0f0c2510cd6) (w 0x2c6429f81fd05c2 0x194c13182a1124a 0xd2c1a6806903c2 0xe5c1ca81930db2)))) (q (q (q (w 0xbc42b581050726 0x1b62034c2510202 0xe4c1ca81930fde 0x23ea0f0c105072e) (w 0x21d42ed84650996 0x1544104c9c3055a 0x1842c7801505c2 0xd2c1a483410bb2)) (q (w 0xbc42b581930db2 0x19ac080825b0c56 0xe5412c872b04a2 0x1a408283970726) (w 0xd3429f81e10ca6 0x9a608281010696 0x18417082090029 0x194c13482650b1e))) (q (q (w 0xd042ec806903c2 0x64c36c834b0692 0x96c31582f10ad6 0x1cac128866b0202) (w 0xe5c1c9839504b2 0x7ea030c683020a 0x1194285866b0a8e 0x18603085710ade)) (q (w 0x18603081ff0be9 0x17ca034c0750265 0xe54030871d0332 0x18608283970726) (w 0x2042080c2f11371 0x2f432741938b06 0x1943274199815a 0x35c05441e180b6))))) (q (q (q (q (w 0xc4206bc283006e 0x156413d41fb80b2 0x5ec48f41ff8a6e 0x94612382ca8413) (w 0x96622f844d0015 0x96e1ba8059070d 0xfa2134c4550b75 0xdac005426b877e)) (q (w 0x2dc087426d92c2 0x9c617c87f8816f 0x1072059c0b30805 0x266a13bc0f70a96) (w 0x2b842c242858a96 0x71c530869e854f 0x13a411b84d8838f 0x147c2a38371095a))) (q (q (w 0x71c35242a98a32 0xade03389a4838f 0x2ca0fbc16303ed 0x237a059c35707de) (w 0x31418342b9817e 0x24e03e8092818b 0x15fc5178239101d 0x71c35742bd8a9a)) (q (w 0xb2611c851e838f 0x26c00f80390bcd 0x39c06e85e6803f 0xb0410a80d281cf) (w 0x8561f181fa81a7 0x58c12b830503b9 0x15241ba8a7a83bb 0xc5c16484d48597)))) (q (q (q (w 0x1524051827b051a 0xa442d242d184c6 0xa7a16ac26304f6 0x15240e686650472) (w 0xf1416082d08473 0x12b42a486e7053e 0x14d40fc801104c6 0x28404f83f307de)) (q (w 0xb04146827a85a3 0xeac283428d84c6 0x9cc160c4b7096a 0x12b405188c105b2) (w 0xfcc1f7853503f2 0xb4426a40a18142 0x152404f80a1051a 0x2b7c37340a1895a))) (q (q (w 0x98c050853f0aaa 0x7f40088549095a 0x9d416040a383f2 0x28c16a809b1182) (w 0xb1c2a882c3058a 0x15240fc80a10a7e 0x9fa050c263095a 0x69c25a821f0162)) (q (w 0x98c25681cd0402 0xb22051c0a10022 0x27c14f853f0af2 0x1b9c1e282630136) (w 0x152425680a309aa 0x12d410f827e8137 0x3b411c409f834e 0x28404d809f0402))))))) (q (q (q (q (q (q (w 0x26e13184ad0022 0x26c2f384ad0595 0x28e08286708143 0x2862568b210141) (w 0x63c0e88b210691 0x12b42a484d509a6 0x21641a341058136 0x1842fb41cd896e)) (q (w 0x7360e681ab03f3 0x69c04f83f9096d 0x13dc2bc83170a7e 0x1b9c0218239053e) (w 0x98c25681cd03a2 0x152405080a30136 0x272204dc4e9020a 0x9fa04fc11d08ea))) (q (q (w 0x159a050c1a705d6 0x1524094410588ba 0x21e40d388fe8253 0x30c0fc41cd8606) (w 0x8e607c88b483fb 0x23820fec0b103f9 0x2fc1ca428d9196 0x2d40d840af815e)) (q (w 0xb842c68a78817f 0xabc19a41b182e6 0x1eec2f342c182d6 0x58405c875d12f6) (w 0x38402a40b98562 0x9ec133806080ab 0x74a030c2810356 0xf342a4803f046a)))) (q (q (q (w 0xbea130c4d304c2 0x114c22b42c38b12 0x31606380c4858b 0x264a05fc0c1017d) (w 0x5c41bf42c78862 0xace0b582b28593 0x6220e6c3090399 0xf7c0ba4189891e)) (q (w 0x82e278820a82eb 0x217a121c54d0485 0x114436742cb82c6 0x1d4a168c7230d76) (w 0x1d0a16ac69309ce 0x2ae216cc75309c2 0x7e2171c44908ea 0xbb409e42e58016))) (q (q (w 0xd6c25b42e788b6 0xafc14342eb89d2 0x12b42748796850f 0x2f454242f58a8e) (w 0x85603b821485f7 0x295a17fc0010e15 0x1c2c22d817d02ea 0x1c6c40b82ff0e36)) (q (w 0x1cc173430185fe 0x5f447a81f903fa 0xc0e17f871a82fb 0xc26578830788f6) (w 0x3dc37f82f90d81 0xef411284150c6a 0x59c40b84a31546 0xc0c180861308b6))))) (q (q (q (q (w 0x1b542c387450e82 0x2a8a112c3090b1a 0xc0c112847708e6 0xc1c0b38226844b) (w 0x10941814225844a 0x43424225844a 0x19c05b43018d26 0xc1e27188c6816f)) (q (w 0x9b2184c45513bd 0x112421f430f844e 0x11144e24317823a 0x474153433387da) (w 0x19c53b411d8aa6 0x154c243857e80cf 0xae429e8884854f 0x12ca15cc117152e))) (q (q (w 0x20da19bc353159a 0x5b4060867508aa 0xae408843418e5e 0x62c03342b98182) (w 0x1da2033c0c1021e 0xe942ca8a9f0782 0x1d5c1b18465070a 0xfb451b840f081a)) (q (w 0x3941ac87750e42 0x19c065810b152e 0x12440608675106e 0x58415c8341055e) (w 0x2b443e4067885e 0x152085c263017a 0x19c389418b82d2 0x69e0d3877a80cf)))) (q (q (q (w 0x3a6074842912b1 0x242a15cc46112bd 0x1ec429a853d019e 0xbb42c9842b07fe) (w 0x33e06388a908c2 0x20ca12ec22d04b9 0x22fc44e40c5818a 0xdcc03680aa8683)) (q (w 0x3dc001406d882a 0x1b6214806c8007 0xc22055c16704d1 0x120405543098856) (w 0xc3e212830e8157 0xe2a1a1c2e1038d 0x19d40f9434595fe 0x259c36241f38002))) (q (q (w 0x2d605a895a868f 0x31c14081a7120d 0x69e33a840705be 0x18ec0d38a2d0e41) (w 0x69e1a382f100ce 0x101c48380c71065 0x1d4c3b686188697 0x18ec33a833504ae)) (q (w 0x20bc30c434d80ce 0x6541a6815702f6 0x31c13d828104ca 0xd2c39080d505be) (w 0x19c31d8693034e 0xca0d3c34705aa 0x113443340338a5e 0xd1e02e89a885ab)))))) (q (q (q (q (q (w 0xd1c06dc0db03f1 0xd3e4e781f8869b 0x1c4218bc475062d 0x47c3de43518002) (w 0x7e208fc5530906 0x2de05b810f00ba 0x265406f80e903f1 0x3a61a8875281bf)) (q (w 0x67c30e82b301b5 0x3a438f40db950a 0x10a40b580de81d3 0xd2c388410f855e) (w 0x1bea074c0e9038e 0xa840e342b380c6 0x11401d83848543 0xec01c82948697))) (q (q (w 0x1c4c0f981a686a7 0x19c31d41a78e42 0x7ce0d282fa80cf 0x1c62106c20d0e2d) (w 0x121c55e41cf839e 0xda648381c686b3 0x2a185c30b1539 0x4f21b5c4590892)) (q (w 0x30c473437385d2 0xdde233840c86eb 0x2ad205cc2ed0171 0xf4462437b86da) (w 0x2041908150807b 0x1efc17480688643 0x1a605881190642 0xc8409980750f7d)))) (q (q (q (w 0xdac575834886ff 0xf6c513805e8707 0x2c3e9405f87c2 0xb9600782e4871b) (w 0xe3e22c8aeb0892 0xe32009c01305c9 0x10e400942e5801e 0x113c2318012871b)) (q (w 0xe661f08012872f 0x4f2128c1b704a1 0x2040418963071e 0xac0118027012e) (w 0x71a011c07302c6 0xc1444d402785be 0x1662015c2df04ca 0x594189848d01de))) (q (q (w 0xb7e43f81c681df 0x71a182c48f0659 0x7b40e3432d8ef2 0xe6e06381c683db) (w 0x4960aa812502a5 0x5563b085351581 0x71a1cec48b1561 0x31c1b9426784ce)) (q (w 0xad415681b0818f 0x4203820d0cae 0xb1e16382c4856b 0x23ec18088eb0d3d) (w 0x291410680d502e6 0x1dda1b9c4070e16 0xdcc36681130982 0x1a121b9c70b139a))))) (q (q (q (q (w 0xdcc52282b5030a 0x61402586cc830b 0x22220c2c37309be 0x142410085250aa2) (w 0x11fc1b682611056 0xcec4f9823f07b6 0x8342c681730272 0x291440d877d05e2)) (q (w 0x1c2427484ad027e 0x292c09782e10cae 0xdcc09d8407030a 0x291415a413981f6) (w 0x4ec09c87108277 0x101c1b98a4b025e 0x4ee15781c68273 0x2e600080b9038d))) (q (q (w 0x51403a81fb03f9 0x4e435c831b062a 0x1094218862d0e0a 0x4fe22d81710cae) (w 0x161c24f8715038e 0x129c03e80f502a6 0x11ec40b817502fa 0xa620b9c45b02e2)) (q (w 0x7f4165417587ca 0xb2404f801282fb 0x4fc09c86b901e6 0xf9c21882150c5a) (w 0x5cc382817d00fa 0x71c17687c70e2a 0xb9a04fc45b02e2 0x1dc0fd81c703fa)))) (q (q (q (w 0x5c422d80a50026 0x297c04f847502ea 0x27e0b8845b013e 0x71a052c1a5038d) (w 0x9e40e3413f8ebe 0x5ce13e81c682e3 0x71a0bac29d038d 0x9ec0e3417d8eb6)) (q (w 0x69616e81c6830b 0x71a060c0c1038d 0xa040e3426184fe 0x9ee3b881c684f3) (w 0x71a13ec75d038d 0x2c40e340c38186 0x2b605681c68163 0x71a05ec0bd038d))) (q (q (w 0xab40e3427584ea 0xa0615881c684ff 0x71a0cfc19f038d 0xa940e342998546) (w 0x98e13181c6853b 0x71a137c26f038d 0xb5c0e3426584ca 0x6860d081c68547)) (q (w 0x71a0d5c1ab038d 0xbb40e3427384e6 0xab63f381c6854b 0x71a157c7cb038d) (w 0xba40e342b1903a 0xb5e44f81c6856b 0x71a16ec8d1038d 0x210c0e342e19002))))))))) (q (q (q (q (q (q (q (q (w 0xbb644281c685d3 0x71a19dc8a7038d 0x23d40e3436d9156 0xe8626d81c686e7) (w 0x71a1d1c6cb038d 0x24dc0e343ab925e 0xec64a081c6875b 0x71a1d9c97f038d)) (q (w 0x25cc0e343b58ffa 0xee64ca81c6876f 0x71a1e2c883038d 0x1e9c0e343c793ca) (w 0xf2e4eb81c68793 0x71a1e6c4d7038d 0x1ac0e343d7909e 0xf664d781c680d7))) (q (q (w 0x71a1efc8a9038d 0x28f40e343e9940a 0x8ce11981c687e7 0x71a1fcc7a9038d) (w 0x27e40e343fb94ce 0x10063fb81c687fb 0x71a202cacf038d 0x2b0c0e344098f7e)) (q (w 0x103e3d581c6881b 0x71a208c69d038d 0x22340e3441592fa 0x107625881c68833) (w 0x71a20fc949038d 0x29fc0e344358efa 0x10e659081c6886f 0x71a0c0c181038d)))) (q (q (q (w 0x22940e3408b8116 0x21604281c6887f 0x71a122c245038d 0x7fc0e34443950a) (w 0x7360e681c683ff 0x71a0d8c1b1038d 0x2840e342c18582 0x2fe05f81c68143)) (q (w 0x71a0fec1fd038d 0xa40e3406180c2 0x26e04d81c68053 0x71a173c2e7038d) (w 0xae40e3444592e2 0x111e52181c68573 0x71a17dc2fb038d 0x42c0e340cf819e))) (q (q (w 0x36e06d81c68217 0x71a033c067038d 0x43c0e340df81be 0x6660cc81c6821f) (w 0x71a0d3c1a7038d 0xcc0e3444993e2 0x7ce0f981c68067 0x71a05ac0b5038d)) (q (w 0x1a40e3437586ea 0xdfe1bf81c680d3 0x71a015c02b038d 0x12b417540c7818e) (w 0xbae1ed8398838f 0xe6615a88770811 0x9821edc0630121 0xd3a151c2650546))))) (q (q (q (q (w 0xebc25c434f86e6 0xd7429e826f0806 0xdfc19082b484df 0xd760c183e88643) (w 0xdfe1f584210ec1 0x7e2091c2650245 0x29c58e43e98232 0x4e438a8411067a)) (q (w 0x7e219ec27f0cae 0xf5c30482df013a 0xd0c13f826307b2 0xcf405c862c813b) (w 0x1c1432b809d0d72 0x1f3c4ce8a30813b 0x2e6382816b0276 0x13ec22081ff0acd))) (q (q (w 0xf544d184950f9e 0x139c05c860b11aa 0x1a141a187110276 0x97205cc10f013a) (w 0x21bc19f833905c2 0x195c1a1809d0172 0x1c4c087816b0276 0xd341fb8110813b)) (q (w 0x1e2205cc3b9068e 0x4ec0b580b9013a 0x195c0d8870708da 0x43c382409d8276) (w 0x26c1b4409d813a 0x43e1f883168173 0x3ae14280eb0065 0x20520d8c53102e5)))) (q (q (q (w 0x7fe06081850a7a 0x1b3c01386cf0276 0x98c47d86ba84bb 0x99c3f042858d0e) (w 0xb7e060864f0ee6 0x5a438b80570c19 0x974060811102da 0xb7a0b6c1ff059a)) (q (w 0x15c306816900aa 0x1dcc0b6842d0e2e 0xb3412e80c10356 0x111c40a405583fe) (w 0x141a02ac0c100aa 0xfcc10f81698abe 0x9bc2238361010a 0x5b60d0836d02e6))) (q (q (w 0x7840b687730f59 0x15434383c7079a 0x99c0c240558182 0x45e3e781168183) (w 0x1dcc327805d0f59 0x9e40c281ab04ce 0x1dca0b6c2cd0f9e 0x92c38f41ff8356)) (q (w 0x6cc1fa806a843f 0x8fc10f81e50c1a 0xf2c35d83cd03c2 0x792035c1a10f9e) (w 0x161210fcb05147e 0x79422484810462 0x57c17881b30e2e 0xcac19282d10512)))))) (q (q (q (q (q (w 0x87c30686bb0646 0x7840b6865b0196 0x1aec0d88445079a 0x1f3c0b982650796) (w 0x43210fc06b0342 0x1f3c035821f100e 0x1ae1e681e102da 0x1c6a002c0050ee5)) (q (w 0x32c3278285038e 0x1ac002819902e6 0x140cc817304ce 0x23bc38f400583fe) (w 0x71e035868702da 0x28c20c5c7cf0315 0x6620f0c00502ae 0x62e0e381e10316))) (q (q (w 0x15c3e7878d0221 0x71c0ab818b0c1a 0x14035868702da 0x1743b9810c800b) (w 0x99c22181ab0c9e 0x1b3c3e7813f004e 0x14367816b000a 0x15e05d8814800b)) (q (w 0x6a425c8221005d 0x2140b4826080bb 0xd2400e805d0356 0x14f41c8836f015e) (w 0xadc21783850a72 0x761ab883b0146 0xfb400e845f05c9 0x761ab874f1076)))) (q (q (q (w 0xe241d383bd05c9 0x10bc1ab84ef0f2a 0x28c15b83ed0a72 0x1eda02ec01d1076) (w 0x1c9c3968731051a 0x2aac36f406b8d12 0x4fc035849b14aa 0x1aea035c441079e)) (q (w 0x1c8c14e850b0226 0x97402a871b0e3e 0x1aac306405580d6 0x1654000820d0d0e) (w 0x4fc2ca406b8646 0xbc4035825d0002 0x13a402a857b0b0a 0xf741de83bf0712))) (q (q (w 0x1e1c1d282e50782 0xadc00e805f00ba 0x14d429e83ed07d6 0x20ec1ab80a30a5e) (w 0x83200ec057085e 0xe414f405588a6 0x61a01cc3870076 0xa5201cc0390086)) (q (w 0x102a021c1cd0542 0x4a02bc46b06ca 0x16542c0405d87ba 0x14d41cd821c80bf) (w 0x294130406b88be 0x2be242839c810b 0xbf205dc4610d25 0x1e644e880af124e))))) (q (q (q (q (w 0x1a4c210879b0176 0x1a14180868707d6 0x1b6072806c815f 0x4f205dc553021d) (w 0xaa087c0730186 0x438a402b8aa2 0x2c42088c1bb0e46 0xbaa088c11108b6)) (q (w 0x10c42c684ab100a 0x4fe2c682c70306 0x18bc0b4c0010c59 0x5fc24e413f827e) (w 0x6d454c84250192 0x3262c68491027e 0x44409fc1390e09 0x1dac064c1bb0192))) (q (q (w 0xccc3eb41118b1a 0x163408880530856 0x11fc51540538192 0x4460b4863a8193) (w 0x18bc432894f0571 0x98c05f82610222 0x108431740bf854a 0xf0c37541698222)) (q (w 0x152c0b483ff13d2 0x18bc05f80f907d6 0x2ba05fc8510222 0x3442cb40f9881a) (w 0xfc09240cd819a 0x212c4b28584807f 0x1414e86ba81a3 0xe642ca8380824b)))) (q (q (q (w 0x4ec002871882d3 0x7bc057416d8d9e 0x2c441d7892c82ff 0x68405741838686) (w 0x2b41338172830f 0x62e0d281f282e7 0x3020ccc1ab05f5 0x38410c40c1815a)) (q (w 0x5ac0d0c1f901c3 0x30609d80c10276 0x10fc2c7809d0e29 0x1dec0b5813b0672) (w 0x634060818b005a 0x14dc0c2402d8886 0x30609d8184813b 0xb5c09981470219))) (q (q (w 0x6820a3c1af0436 0xb0410981470332 0xc4c2c2816b01b6 0x110c09d809d081e) (w 0x26b20a3c0c104ce 0xc4c16089c30426 0x110c0c6813b01b6 0x36e0a380c104ca)) (q (w 0x384218835d03f1 0x304133816b0276 0x1f3c01380db005a 0x16e02d80ae805b) (w 0x7e2060c1eb015d 0x121439540db8cee 0xe9400540e18916 0x4cc10480970876))))))) (q (q (q (q (q (q (w 0x1cc1978331027a 0x4ce1cf820a812f 0x2a2c14b81bf0569 0x23a09dc29904c6) (w 0x2040df822b0746 0x5d41e480730812 0x3cc07684050c56 0x15141318791052e)) (q (w 0x1f40ea4147863e 0x12340fb815303ea 0x8dc0bb416b863e 0x1ae22f806b018e) (w 0x5ac317862d0002 0xd64182863700ee 0x8142a28263053e 0x18c04740c7863e))) (q (q (w 0x272a047c08100e6 0x1bea0bbc48f04b2 0x4f41af806304e6 0x62e03982590c6e) (w 0x1a0413080210121 0x62c0b48595025a 0x70c0bb83210286 0x18ac039862d0002)) (q (w 0x3cc076862f080a 0x51c14c80c701ee 0x57c16e85f9063e 0x8140ab82630922) (w 0x18c11d40c78646 0x3cc184862a8287 0x31c318862d01da 0xfec3a6829e828f)))) (q (q (q (w 0x98c240831f028e 0x31c318854502ae 0x98c43040c785ba 0x51c14c8790828f) (w 0x1ac383414784c6 0x5ac395820d00ee 0x1b941ac830507f6 0x51c32f860f063e)) (q (w 0x15140ab832304c6 0x1ae063815d02b2 0xc7c047823100bd 0x102415a808480bf) (w 0x1c1c0bb805f011f 0x30c32f8263041a 0x183c07b8ad700e6 0x4ec13e81f880bf))) (q (q (w 0x1ce18f85450532 0x2c1b583e1094d 0x51c28b808e828f 0x30c004848113fa) (w 0x8f411d825e811f 0x6ac20483b7010e 0x2413080a50042 0x50c12f41478186)) (q (w 0xad4043823d1046 0x21e0048575028e 0x102415a80a50755 0x30c00480871582) (w 0x120408e808f0646 0x182a004c15701f6 0x9a41aa802f00c6 0x1e409e827305d6))))) (q (q (q (q (w 0xa44004800b06d6 0x474061807304c6 0x151407980ed03f2 0x574035805f0902) (w 0xc8c0ab80c702b2 0xfcc3054009863e 0xe8c4a7812d0476 0x14d4222809d02a2)) (q (w 0x22741e487ff046a 0x30c00482970682 0x3cc076807303f2 0x15141318481063e) (w 0x5640ae806b00be 0x261918157018e 0xe62005c3090c59 0x276c011864712da))) (q (q (w 0x1c4c30c84550386 0x4a40fe80a30902 0x1c3c18f808b04c6 0x7e400581590646) (w 0x38c18f812901da 0x2e004815704c6 0x2c04d815d0e49 0x2404d86330012)) (q (w 0x2140fc400b85ba 0x179415a81fd0232 0x1b94240818f029e 0x98c18f81291602) (w 0x8e004800b02ae 0xe6431b845f0c59 0x10140af85f9060a 0xbe0ab83590c62)))) (q (q (q (w 0x43c05283a90565 0x1cac13d866d0186 0x574307830500ea 0x102415a802f02b2) (w 0x2c043728359031e 0x98c011831f0252 0xb74004800b02ae 0xa743e789e28013)) (q (w 0xd4c17483148017 0x8cc20a402384c6 0x2f408680210362 0x3ec102829d02ae) (w 0x1f8c336402181c6 0x1f3c08680330046 0x55c07d8205053a 0x2e01080e30016))) (q (q (w 0x52017c29d1461 0xcc01780230fc6 0x2c0af87cf021a 0x3ec102829d02ae) (w 0x267a005c02101c6 0x6c418d894f01e6 0x9141d988650806 0x14bc13184550736)) (q (w 0x541568712802b 0x8e07983748043 0xc42017c1110c5d 0x52c007812707ca) (w 0xc5c149803b0592 0x3e03e852f0a56 0x1d4019c3e703f5 0x182c0078295062a)))))) (q (q (q (q (q (w 0xdd4017800d02b2 0x152c00a80210046 0x1c4a006c00b02ae 0xbc0ac860b013e) (w 0x4ec1e2400f8016 0x9141d981850636 0x98c00784550736 0x21f41bc400f801a)) (q (w 0xa6c0be831502ea 0x3c07b847b06e6 0x183a006c263001a 0x18c2007c5f902ba) (w 0xb8200ac15902be 0x18ac3e480670b26 0x1d9c396402184c6 0x1cc433682390e4e))) (q (q (w 0x5d403a802102ba 0xa6c0be82f1062a 0x98c2a580f706e6 0x3c00481570646) (w 0x86005800d002a 0xbc0ae820d0e5d 0x36005800d0042 0x2c03380bf0c59)) (q (w 0xe6c05080ce8043 0x1d401981fc8047 0x840ac860b028a 0x2401181f508b6) (w 0x8e131832302ae 0x412017c09f0c15 0x72c0098a9109fe 0xe6c16a88a113de)))) (q (q (q (w 0x3cc22d82a5005e 0x49c019402f862a 0x33c305807d0296 0xc54079802f083e) (w 0x4dc01283e8805f 0xa940fe82e70756 0xc8c011802f08b6 0xa64005800902ae)) (q (w 0x28c0108159001a 0x46405881368047 0x544147814c804b 0x7ec0318394805f) (w 0xbc08c812b0122 0xf9c23f80830192 0x5241ed8392805f 0x8540fe81350232))) (q (q (w 0xe3c00984a700ee 0x55c1f382e3005e 0x8c00685910146 0x8c30c83230012) (w 0x1c92011c02102b2 0x142c017c7270136 0x20c56a40338e5a 0x118c1cb856f01c2)) (q (w 0xa9410681e301ee 0x55c27d80330e5e 0xc8c0058159001e 0x57401180090e62) (w 0x26cc017400b8042 0x2bc39682470016 0x8c00487310532 0x26010815d001a))))) (q (q (q (q (w 0x2e35d80010d71 0x3624184890025 0x852007c015001d 0x85c1c1401582c6) (w 0x8e14e810a8043 0x4e2017c42901bd 0x150c0aa40338002 0x46008806880bf)) (q (w 0xc82034c4870239 0x94c057406b82c6 0x1e612a80ae80e7 0x2ba042c24d015d) (w 0x13bc057408789d6 0x23e27680ae8117 0x2ba048c27f015d 0x1bc057409d849e))) (q (q (w 0x1c603880ae80df 0x2ba032c065015d 0xaac05740a1833e 0x2c614c80ae814b) (w 0x2ba05fc1bf015d 0x72405740c78382 0x33e0ce80ae8193 0x2ba06fc1a3015d)) (q (w 0xa0405740e1838a 0x3b60f380ae81c7 0x2ba082c1e5015d 0x7640e940af83d2) (w 0x4360ec81d48217 0xe2208cc1d90575 0x69a08ec42900e2 0x3840fc41278122)))) (q (q (q (w 0x7e412b89288253 0x3bc41681d10112 0xc7c0b2818902a6 0x14f41b8827681df) (w 0xa52077c0ef0322 0x18a2095c0bf045a 0x43206fc0df06b6 0x16c0fc410d80fa)) (q (w 0x25e40fc412d965e 0x12b415483c1007a 0xdc42a384c709d2 0x4d612c89de807b) (w 0x4d44ba844d023d 0x19dc01e411f86fe 0x5fc0eb80c0826f 0x50e0c383ca8277))) (q (q (w 0x34e14b80d301d9 0x1ae2011c02301d5 0x14e366805301e2 0x88a040c0810219) (w 0x1e6067807500f2 0x33e28080cf0969 0x2b606e80ad0561 0x98c07182ed0259)) (q (w 0x100405e812881bb 0x38c2a280ad0562 0x15142468a74817b 0x123418f800281d7) (w 0x3b610384f88007 0x2b4084810701b9 0x2942a28143017a 0x6241ac8012814b)))))))) (q (q (q (q (q (q (w 0x34c05f82b4815b 0x8943a140bd81f2 0x161c2a683b481a7 0x16071800481bb) (w 0x25403b807f0025 0xb1415e407f8126 0x1cc04284088127 0x9c1898165066a)) (q (w 0xa078c0a30122 0xc7442a40038b16 0x1e62808078820f 0x205c2048ac10025) (w 0x150c1528b3700f2 0x8c0cd41098a9a 0x8e05184790a86 0x7c402f82b504c1))) (q (q (w 0x7f418780130142 0x89c4e780bb069e 0x1094051847902ce 0x38c0bc811680bf) (w 0x2f2050c43100e2 0x2c4131808b030e 0x25404e84088177 0x1bc0fd807d00ea)) (q (w 0x25606f81f880eb 0x105406080c70275 0x2ea04ec07101c6 0x42430540bb8a8a) (w 0x1c4c32b854d0caa 0x1c1c385871109c2 0x17e02f87090d9a 0x22c0c380a50139)))) (q (q (q (w 0x2ba04ec6570e12 0x6cc1b184c1068a 0x2a402489571272 0x3643b280170206) (w 0x61c04584e101aa 0x2ee05d86b8814b 0x1c243708657014a 0x274219862d02ba)) (q (w 0x17c38286cd0e0e 0x98204ec70b0e22 0x149416684fb15a2 0x1304057823f0656) (w 0x1244ab89390366 0x5c08180a70152 0x36406a81870eca 0x4404a40a589c2))) (q (q (w 0x27c03a848103fa 0x56430583e700de 0x284316865702ae 0x29405d40118116) (w 0x1b8432b808b0022 0x1c24050862d0e22 0x17c38286cd013a 0x11409d40118e16)) (q (w 0xf8c02e40458182 0x1dc18980ac80bb 0x3c4008405f82f6 0x4741ad80da8023) (w 0xbd40648371011e 0x161c23e809280eb 0x80203bc4790a82 0xa9c4b6855d0246))))) (q (q (q (q (w 0x10d40098319090e 0x61c40d89ed096a 0x28c0478709095a 0x1c4c008854d0a82) (w 0x2a4404080888023 0x3dc075818902a6 0x2cdc0094081863e 0x12b4274881a8113)) (q (w 0x24e2f484fc811f 0xe7c10882cf0b86 0x24ac284878b0a4a 0x23bc19482f1057e) (w 0x283204ac24709ce 0x25a04ec1f90f7a 0x17c46b406380c6 0x3d402c807d008e))) (q (q (w 0x24c403181f90f7a 0x1ac08d82571386 0x982023c02706e6 0x27202fc0c3119e) (w 0x5405640638146 0x5602381fd01ea 0x9c023c1fd00c1 0x1ae433801280c3)) (q (w 0x153459b800d0129 0xda405c860b0e16 0x101c27380090caa 0x4438887070d72) (w 0x2b2006c7130a9a 0x3dc0b2808101de 0xc34051856b122a 0x1ae400686cd0022)))) (q (q (q (w 0x8e2138022801b 0x182c45880210379 0x13c212850f0836 0x11e43e181b303be) (w 0x2419482f101ee 0x8c316824704c6 0x1c4435c800d09ce 0xc36640218022)) (q (w 0xe00686b90042 0x195448a806d0c15 0x1c4427380a30ad6 0x1c1c389854d0022) (w 0x8441e9820a801b 0x161428485250dea 0x245417882f305ee 0x18b40ae86730652))) (q (q (w 0x15ac389854d001a 0x1c1c001854309ce 0x360088711048e 0x1f3c1b98429016d) (w 0xb4366402182c2 0x52027c00d0047 0x2c5c00ac60b02de 0xc4c2b589150146)) (q (w 0x44383804f0c5a 0x65a036c00d0d9a 0x255406680fd0b62 0x20458a80148103) (w 0x28c38581b700da 0x15ac48a84e70dc2 0x1c1c027862d0626 0x1b3400887110006)))))) (q (q (q (q (q (w 0xcdc009400d801a 0x42c07a803b087a 0x13a425685110a26 0x341b884c705ea) (w 0xa0c203801106d2 0x1314385400d8006 0x1c4c0d680770a12 0xc38884e70146)) (q (w 0x252a001c00d0022 0x9442eb89570032 0x3612381b701b2 0x1c2c1bd839700d5) (w 0x1f3c1528243001a 0x182c16e86b902c2 0x1c14389854d0caa 0xb436680fb0e0e))) (q (q (w 0x4438884e70006 0x170c0498524801b 0xafc2cd82cf0452 0x2b040448708802b) (w 0x1a400a82030812 0xbc405184bd02c6 0x1c3432a860b06ce 0x19cc16687b307a6)) (q (w 0x57427387130a9a 0x44123800d0c5a 0xb2a00ac7070e22 0x2d241bd81fd072e) (w 0xb3430580150e16 0x1c1c12386730caa 0x1c44273800d0c5a 0x1514389854d0022)))) (q (q (q (w 0x60c1c68b108033 0x6436689190586 0xf4c2e640198e26 0x1ecc49c801507a2) (w 0xb3405380a9081e 0x275408c884d002e 0xc8c123815d0ce6 0x1c4c2a686e10e1a)) (q (w 0x6435c80d506ee 0x1c44273800d0c5a 0xc38287070022 0x162418983a0802b) (w 0xdf430580150d9a 0x28c38980190d72 0x3431687070e0a 0x15b2001c0110006))) (q (q (w 0xf441e985c10b9a 0xc06e8712801b 0x13400d893a8007 0x1acc01686248023) (w 0x661cd8260802b 0x47c3de87db04d9 0x28c1bf8421026a 0xfac2a184210826)) (q (w 0x46420e403b8006 0xee246803a809b 0x802027c2ef00f1 0x28c3bd40698146) (w 0x1b6051882680d7 0xb4a03bc0a305b5 0x28c12b40798146 0x226051826c8103))))) (q (q (q (q (w 0xc62049c0a30399 0x28c0ee40958146 0x10e0518042812f 0x594039806b0671) (w 0xbac055407380da 0x1cc0428078813b 0x140403d406d80da 0x2cd4183407389fe)) (q (w 0x146123850b00a2 0x1b203dc2071559 0xc0c3a1406d8b1e 0x14e0298712813f) (w 0x1b3a050c0d30e4d 0x1b1201dc6df0076 0x14c383400b8016 0x2760e1809c8147))) (q (q (w 0x1cba052c0030e29 0x16403f409d813a 0x281a03fc91703f2 0x1c01e40a98116) (w 0xf602e807e800f 0x1322003c425000d 0x1244036407f9226 0x2ae2c983de80db)) (q (w 0x242a056c4910ad6 0xe6c41940af854a 0xc205cc721016f 0x1d4c2858057082e) (w 0x292c005809b013e 0x5743a586fd08da 0x2e4203801d0c76 0x1e440148afc80af)))) (q (q (q (w 0x14cc080402984c6 0x203406b803115f6 0x5c1bb83570116 0x1bf40dc8ae901fe) (w 0x15c3ab815d0e96 0x35424883230b2a 0x61c00e863b0172 0x2ec2ce809e8177)) (q (w 0x2ee05c8407030e 0x166c128800d01d9 0x21341bb819505ee 0x9e41b38287002e) (w 0x46416680ff014e 0x2ec47784e7048e 0x1d2c37e828301aa 0x7431d815d0646))) (q (q (w 0xff2006c7530172 0x6ac0ed8afd0366 0xb3400c8017832a 0xa405888ef048e) (w 0x2c04d826305b2 0x15c3ab8753001a 0x18ec0ae80b9080e 0x7b4390400d803a)) (w 0x12a00cc00d0e5e 0x1d4c0a0809f010e 0x7431d8019080e 0x53))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980287575),(1,2089172),(2,1031441972680376360),(3,1144041314314887383),(4,12281454625),(5,14362787894),(6,1135033014473728065),(7,1008889889078911009),(8,31435281291173554540453893),(9,14631420108),(10,100059853537304),(11,5111734251972657891424951295410217),(12,1135033014473637953),(13,468400752277233669),(14,15369674905),(15,116558367203465),(16,14429659286),(17,14228332608),(18,120958896832659),(19,1581245),(20,76170776203843940961935400),(21,16980123835),(22,1581209),(23,118209849327769),(24,32040113311525821013835808),(25,1139480530552021017),(27,1491011),(28,609136624700673088398527185031),(29,105561572687936),(30,981881486528626833),(31,8191210144475529781383),(32,999917878961823879),(33,1031430429822206102),(34,574473698805677192465142054952),(35,1031427681109983345),(38,9335011873582994358313),(39,1139536611417137192),(40,21103786602893413342404802886255345705),(41,15101231168),(42,1139532216122646624),(45,84121834545192),(46,14631444625),(47,990895284061208709),(48,1031430429889052785),(49,9076798001593969688708),(50,84121834528808),(51,2064408),(52,12483674284),(53,12953575596),(54,9372081002665770491944),(55,9731907624),(56,10268778536),(57,9335119980312466137220),(58,1040457422433624104),(59,16980091054),(60,12953559214),(61,508967238012215341),(63,4381532821854950951183438905155607),(64,106115355779217),(66,106114751782952),(68,119861197504711),(69,15638241320),(71,139103724937421),(72,12953526312),(73,125907034955959),(74,17114325164),(75,869292044929081486),(76,297250221199507460),(77,15504023735),(78,140204645720160),(79,15436791910),(80,15435874400),(81,14227865664),(82,1736830),(84,1062975420436348968),(85,1144053408607150272),(86,1139527816599036001),(87,139105000063189),(88,12416639016),(89,125908847075475),(90,138552760508550),(91,15369691349),(92,138553834774614),(95,100617059360808),(96,8560118003803140194344),(97,1220741),(98,125908511531142),(103,9335097462319832473640),(104,631424986976139913159822000214),(112,100616522227752),(113,12416393256),(115,954863736585379972),(116,112),(124,125906699345960),(130,6789194543930004275240),(131,5192928284428498097112635531518130),(135,990895282853126277),(136,10201260056),(137,69826370871351),(138,4685981937217938202656),(140,864792845495762985),(144,69825095983126),(146,1031441972680376374),(147,138552827977768),(149,6789226075175448133672),(151,139102583783488),(152,66800826099900788803485832),(153,490936893496999980),(155,9371986446866953461913),(156,9335007334242862948377),(157,574473698252265853157117050920),(159,9335016388174046224409),(160,572019281995767863),(161,1031425482019733544),(182,117658012532800),(184,103366442500260),(185,101166076862611),(191,8560118009300698333224),(192,9335065923374921490564),(195,15369281576),(201,9298203974172413665476),(211,138552827977912),(213,15369281669),(231,16980410582),(241,9335115473969160388796),(252,9798992004),(263,932341890627543176),(288,571992889958408224),(301,8560329696077518348423),(304,103366039732372),(305,1499315),(306,1532083),(309,1008928926104912016),(312,4685981958111276572727),(314,12416491669),(336,12953526455),(337,12550701204),(338,2072765),(343,140754468946140),(364,16913317993),(368,1153060605177241773),(373,15101280465),(383,139103656788055),(387,4685981960860659482665),(389,869295895434543239),(406,101709120864280),(409,125909182669013),(413,124807187726500),(417,16980123837),(421,972891881876021383),(424,16979460183),(435,436884902143983641),(436,1867862),(441,1761427),(459,16980353230),(461,1745045),(470,106115490046100),(472,9445872497403912028308),(477,57181517520975),(495,17181941973),(508,125906363555973),(510,1134998375629832246),(524,139100570288281),(526,16980287672),(529,508960088569397265),(538,1139538264443338925),(539,16980050067),(540,127558718603397),(614,1031445275242807444),(646,38387564236863727164506116),(718,127008962683044),(745,8560253137630484283478),(766,1031448024491663508),(803,1130524467044843668),(950,4169432557562009690129),(965,508967237945262128),(967,7932847631706153353351),(985,5132068656567198261872026636910624),(1002,1044953874564694152),(1004,1108004270019068039),(1028,572013781887410217),(1030,1044961022799683748),(1032,9298203974172413624516),(1035,16980336855),(1062,247720521641435143),(1069,9335065929974743187652),(1070,869299194305118384),(1082,69826572509278),(1105,126458065313903),(1129,1071978770998018193),(1143,508942496047636512),(1147,34088551653395),(1149,56628540153878),(1190,69825498570784),(1224,828762947890700311),(1235,508960090381033489),(1240,1044942874816946247),(1243,990912328840544404),(1246,140204712829121),(1254,47833453879321),(1295,1153060607593439420),(1317,572004985794387993),(1321,864788446912544809),(1325,69826370871355),(1330,463918594066292761),(1364,13355376662),(1394,70126220505421030774784055),(1405,1112516666678870180),(1411,4169450606599229415441),(1418,436871705521209361),(1419,436871705521192977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2648364 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xa4025c09d0ead 0xd42864029801a 0x44c4e688f70516 0x91c00880d505f2) (w 0xa43a9804b09ce 0x7431d8019001a 0x3fc07089908023 0xb3405380b5064e)) (q (w 0x2405880f90286 0x6420380110016 0x142014c01d0c76 0x142c10885270776) (w 0x98201ac247060e 0xff400b834b016a 0x5e1ab82630196 0x40c0248aa90709))) (q (q (w 0x23bc1668035002e 0x10ac3a982eb048e 0xb6401483570666 0x2c04d8009013e) (w 0x1cbc00c84070022 0x1bf400e863b001a 0x22c57d87d8801b 0xfac1ab80c50842)) (q (w 0x29943624011830e 0x101c09381a70542 0x7e200bc63b0dba 0x1864266825b07de) (w 0x64c408876d075e 0x65413a81ab0966 0x27c256859d09d2 0x139c0d38357002e)))) (q (q (q (w 0x1b7420381270ea6 0x7431d80b9001a 0xc8c24880aa801b 0x10ac42d40178ad6) (w 0x130c4d885228033 0x25403780d10a12 0x5c3918b070c1a 0x5e000871f09c2)) (q (w 0x4bc1a180910675 0x14e400c8717002e 0x13ec28084ff0a66 0x2a457d85d3101a) (w 0x440c383570116 0x3fa008c00d0002 0x1ca00bc3271322 0x2bc01e853d00be))) (q (q (w 0x191c19884cd027a 0xf7c0598165136e 0xd5c230841d0736 0x6600680ad0686) (w 0x444de82830099 0x400c8723003a 0x7e2014c0b7001a 0x9840d584af0072)) (q (w 0x11841cd80b3015e 0x1ecc1e7835704c6 0x23bc1b382cd05e2 0x1534273815d048e) (w 0xd600087230a8a 0xa840498589020d 0x98c2a28035025e 0x1c8c014800b0136))))) (q (q (q (q (w 0x18bc008871f0032 0x2dc00e800d0002 0x1541cd85fc8017 0x405b800b0e2e) (w 0x143174001801a 0x2e1518068800b 0x4ea006c1250c5d 0x18b2008c1f900ca)) (q (w 0x9aa00cc00101c6 0x1041c587d5011a 0x440bf80c1008a 0x1d40458071005e) (w 0x46214818702e6 0x18b424880050032 0x39401040058002 0x3d402c878e8033))) (q (q (w 0xb84529822b045e 0x205c152803d008e 0xca40ab800f086e 0x18e431e824705f2) (w 0x1403380190232 0xc8c00080030b26 0x1600087050922 0x1431280190019)) (q (w 0xec016863c800b 0x3e0b6862e801b 0x46248832d0021 0x142c43a807f11f5) (w 0xc21481370daa 0xb436d84e70002 0xc00680150022 0x16002800f0002)))) (q (q (q (w 0x18b2006c00300d9 0xbfa002c0050002 0x3e17c880915ca 0x61c00084190e25) (w 0x13a4007401181c6 0x1c4c1a8827105fe 0x1ae438a846d0002 0x400180050022)) (q (w 0x8a002c0050222 0x14000862d0002 0xc5258714800b 0x122c031400f8d72) (w 0x14ac27f80c30026 0xabc0f18a1f0762 0x164c1b98817054a 0xc38984910646))) (q (q (w 0x2a008c1870002 0x20c10781310462 0x58c044805d11a6 0x205c1cb8463009e) (w 0x182c232806f030e 0x442208423092e 0x1c4c17c871102ba 0x45400080030e2a)) (q (w 0xc38287150e22 0x3c35c815d0002 0x32005c001000a 0x21442e400d8122) (w 0x5c4132806b00d2 0x33a007c091030e 0xd0c19d800f0116 0x40c38091001a)))))) (q (q (q (q (w 0x2c5400d8098801b 0x1c4a007c249162e 0x25c01e40118002 0x594009c81701ea) (w 0x484018401580fa 0x1c1406a846d129a 0x182c08781f9002a 0x139c386884d001e)) (q (w 0x1c540b280250e22 0x4a007c3430006 0x9408781f900fa 0x182c09f834302ca) (w 0xc38a800f02b6 0x43668011001a 0xdc002800b0882 0x205c1b9803c801b))) (q (q (w 0xc09c8714801f 0xac040800e8007 0x182c001870502de 0x1b34008800d134e) (w 0x1400580010e22 0xc00086b88007 0x1600087108007 0x2e00180010e0d)) (q (w 0x44a006c1410141 0xc006400f9146 0xc00080a3000a 0x2c2b580068007) (w 0x10e40c040038006 0x12b404784e9086a 0x14c019800f0c5a 0xc382800b0e26)))) (q (q (q (w 0xe00080a50002 0x1ae2003c0010149 0x7e2001c0010006 0x2c40c383f902e6) (w 0x4ac082400b8006 0xfe400580e700b6 0x2fc05881870002 0x5c316400b8006)) (q (w 0xb3403b80bf0016 0x2c40a180a701f2 0x1c4c00080030012 0x7c021400b8002) (w 0x1e404280bf020a 0x3e40c380010d9a 0x2c00180b10286 0xc1c03d81328017))) (q (q (w 0x23bc1208a5b0f16 0xc27182470012 0x14052850b0016 0xc04d80010e16) (w 0x1400086cc800b 0xc2c079803e800b 0x24c0138061075a 0x119400180050542)) (w 0x26c38580e910ea 0x600080070006 0x73c39d400386d2 0x184070002)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h59 h60 h64 h78 h79 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2648364 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 (R Z1075 u69 69) 85),(R Z2167 u122 122),(R Z3901 u26 26)⟩,⟨(R u79 Z334 79),(R Z1340 u122 122),(R u79 Z2418 79),Z4020⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1579 u15 15),Z2797,Z4101⟩,⟨Z821,(R u100 Z1859 100),Z3261,Z821⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1112 85),(R u100 Z2251 100),Z3922⟩,⟨(R u65 Z447 65),Z1421,Z2482,(R Z4040 u26 26)⟩,⟨(R u79 Z657 79),(R u79 Z1599 79),Z2869,(R Z4131 u62 62)⟩,⟨Z924,(R u37 Z1913 37),Z3325,Z924⟩⟩,⟨⟨(R u65 Z128 65),Z1187,Z2329,Z3982⟩,⟨Z501,(R u85 Z1475 85),Z2613,Z4058⟩,⟨(R u79 Z757 79),Z1659,(R u121 Z3036 121),(R Z4150 u120 120)⟩,⟨Z968,(R u101 Z1987 101),Z3598,Z968⟩⟩,⟨⟨Z179,(R Z1234 u120 120),(R u78 Z2374 78),(R Z4001 u50 50)⟩,⟨(R u79 Z543 79),Z1539,(R u60 Z2652 60),(R Z4081 u42 42)⟩,⟨(R u79 (R u78 Z804 78) 79),Z1758,(R Z3205 u122 122),(R u79 (R u78 Z804 78) 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z2048 100),Z3690,(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1080 21),Z2188,Z3905⟩,⟨(R Z349 u69 69),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2425,Z4025⟩,⟨Z595,Z1584,Z2806,(R (R Z4116 u42 42) u50 50)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1868 100),Z3294,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1144 21),(R u100 Z2258 100),Z3926⟩,⟨(R (R (R Z484 u14 14) u26 26) u42 42),Z1426,Z2486,(R Z4044 u26 26)⟩,⟨(R u78 Z703 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2885 u64 64) u184 184),Z4135⟩,⟨Z928,(R u101 Z1936 101),Z3352,Z928⟩⟩,⟨⟨Z141,Z1201,(R u78 Z2359 78),Z3986⟩,⟨Z505,(R u85 Z1493 85),(R (R Z2619 u59 59) u179 179),Z4065⟩,⟨(R u79 Z765 79),(R u101 (R u65 Z1698 65) 101),(R u121 Z3040 121),(R Z4155 u120 120)⟩,⟨Z972,(R u101 Z1998 101),Z3613,Z972⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1274 121),Z2385,Z4006⟩,⟨Z547,(R u78 Z1543 78),(R u100 Z2676 100),Z4085⟩,⟨(R u79 Z808 79),(R Z1788 u36 36),(R Z3210 u122 122),(R u79 Z808 79)⟩,⟨Z1038,(R Z2061 u120 120),Z3814,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1085 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3910 u50 50)⟩,⟨Z401,Z1375,Z2435,(R Z4030 u120 120)⟩,⟨Z614,Z1588,Z2849,(R (R Z4120 u42 42) u120 120)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),(R (R Z3312 u120 120) u124 124),(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1159 85),(R u100 Z2267 100),Z3931⟩,⟨(R u78 Z491 78),Z1434,Z2586,(R Z4049 u26 26)⟩,⟨(R u78 Z715 78),Z1650,(R u121 Z2938 121),Z4140⟩,⟨Z934,(R u101 Z1940 101),Z3488,Z934⟩⟩,⟨⟨(R Z163 u36 36),Z1216,Z2366,Z3991⟩,⟨Z520,Z1527,Z2639,Z4070⟩,⟨(R u79 Z774 79),(R u100 Z1749 100),(R u121 Z3138 121),Z4161⟩,⟨Z982,Z2019,Z3651,Z982⟩⟩,⟨⟨(R u100 Z187 100),Z1322,Z2394,(R Z4010 u120 120)⟩,⟨Z554,Z1553,(R u37 (R u21 Z2710 21) 37),Z4089⟩,⟨(R u79 Z812 79),(R u100 Z1799 100),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u79 Z812 79)⟩,⟨(R u21 Z1044 21),(R u121 Z2102 121),Z3824,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1107 85),Z2220,(R Z3916 u62 62)⟩,⟨(R u1 Z408 1),Z1390,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4035 u26 26)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u79 Z1595 79),(R Z2853 u120 120),(R Z4125 u50 50)⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),Z3318,Z920⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1170 85),(R u101 Z2304 101),(R Z3936 u120 120)⟩,⟨(R u78 Z497 78),(R Z1444 u124 124),(R Z2592 u122 122),(R Z4054 u42 42)⟩,⟨(R u78 Z721 78),Z1655,(R u121 Z2942 121),(R (R Z4144 u50 50) u120 120)⟩,⟨Z956,(R u37 Z1960 37),Z3519,Z956⟩⟩,⟨⟨(R u100 Z174 100),Z1225,(R u78 Z2370 78),Z3997⟩,⟨Z532,Z1533,Z2644,Z4074⟩,⟨Z794,(R u100 Z1753 100),Z3188,Z794⟩,⟨Z989,(R Z2034 u36 36),Z3666,Z989⟩⟩,⟨⟨(R u78 Z291 78),(R Z1336 u122 122),Z2414,Z4016⟩,⟨Z558,Z1560,(R u101 (R u85 Z2746 85) 101),(R Z4095 u120 120)⟩,⟨(R u78 Z816 78),Z1811,Z3252,(R u78 Z816 78)⟩,⟨(R u85 Z1062 85),Z2152,Z3895,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,(R Z2168 u122 122),Z3902⟩,⟨(R u79 Z335 79),Z1341,Z2420,Z4021⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1580,Z2799,Z4102⟩,⟨Z822,(R u100 Z1865 100),Z3262,Z822⟩⟩,⟨⟨(R u65 Z65 65),Z1128,Z2253,(R Z3923 u26 26)⟩,⟨(R u65 Z450 65),Z1422,Z2483,(R Z4041 u26 26)⟩,⟨(R u79 Z660 79),Z1606,(R (R Z2880 u64 64) u184 184),Z4132⟩,⟨Z925,(R u101 Z1932 101),Z3327,Z925⟩⟩,⟨⟨(R u65 Z129 65),Z1197,(R (R (R Z2354 u14 14) u42 42) u62 62),(R Z3983 u26 26)⟩,⟨(R u78 Z502 78),(R u85 Z1482 85),(R (R (R Z2615 u49 49) u59 59) u179 179),(R Z4061 u120 120)⟩,⟨(R u79 Z761 79),(R u37 (R u1 Z1666 1) 37),(R u121 Z3037 121),(R Z4152 u62 62)⟩,⟨Z969,(R u101 Z1995 101),Z3602,Z969⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1265 121),(R u78 Z2375 78),(R Z4002 u50 50)⟩,⟨(R u79 Z544 79),(R u78 Z1540 78),Z2654,(R Z4082 u42 42)⟩,⟨(R u79 (R u78 Z805 78) 79),Z1765,(R Z3206 u122 122),(R u79 (R u78 Z805 78) 79)⟩,⟨Z1016,(R u100 Z2050 100),Z3742,Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1081 21),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R Z3907 u42 42)⟩,⟨Z371,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2426 79),(R Z4026 u50 50)⟩,⟨Z599,(R u79 Z1585 79),Z2811,(R Z4117 u42 42)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1869 100),Z3300,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1156 85),(R u100 Z2260 100),Z3927⟩,⟨(R u78 Z486 78),Z1428,Z2487,(R Z4045 u26 26)⟩,⟨(R u78 Z706 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2935 121),Z4136⟩,⟨Z929,(R u101 Z1937 101),Z3353,Z929⟩⟩,⟨⟨Z149,Z1202,Z2361,Z3987⟩,⟨Z512,Z1496,Z2626,Z4066⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1703 65) 101),(R u121 Z3041 121),(R Z4158 u62 62)⟩,⟨Z979,(R u101 Z2000 101),Z3633,Z979⟩⟩,⟨⟨Z184,(R u121 Z1277 121),Z2387,Z4007⟩,⟨Z548,Z1544,Z2677,Z4086⟩,⟨(R u79 Z809 79),(R u100 Z1796 100),Z3211,(R u79 Z809 79)⟩,⟨Z1039,(R u121 Z2093 121),Z3816,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1103 85),Z2217,Z3911⟩,⟨Z403,Z1385,Z2437,(R Z4032 u62 62)⟩,⟨Z615,(R u79 Z1589 79),Z2850,(R (R Z4122 u42 42) u62 62)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),(R (R Z3315 u120 120) u124 124),(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),(R Z2272 u124 124),(R Z3932 u50 50)⟩,⟨(R u78 Z492 78),Z1437,(R Z2588 u122 122),Z4050⟩,⟨(R u78 Z718 78),Z1651,(R u121 Z2939 121),(R Z4141 u50 50)⟩,⟨Z936,(R u101 Z1941 101),Z3498,Z936⟩⟩,⟨⟨(R Z164 u36 36),Z1219,Z2367,Z3992⟩,⟨Z521,(R u78 Z1529 78),Z2641,(R Z4071 u50 50)⟩,⟨(R u79 Z775 79),(R u100 Z1750 100),(R u121 Z3143 121),(R (R Z4163 u62 62) u120 120)⟩,⟨Z983,Z2025,Z3661,Z983⟩⟩,⟨⟨(R u78 Z284 78),Z1325,Z2409,(R Z4013 u62 62)⟩,⟨(R u79 Z555 79),Z1554,(R u37 (R u21 Z2716 21) 37),Z4090⟩,⟨(R u79 Z813 79),(R u100 Z1800 100),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z813 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),Z3854,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1108 85),Z2221,Z3917⟩,⟨(R u65 Z434 65),Z1391,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4036 u26 26)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u79 Z1596 79),(R Z2854 u120 120),Z4126⟩,⟨Z921,Z1905,Z3319,Z921⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1171 85),(R u101 Z2311 101),(R Z3938 u62 62)⟩,⟨(R u78 Z498 78),(R Z1445 u124 124),(R Z2593 u122 122),Z4055⟩,⟨(R u78 Z722 78),Z1656,(R u121 Z2943 121),(R (R Z4146 u50 50) u62 62)⟩,⟨Z959,(R u37 Z1961 37),Z3521,Z959⟩⟩,⟨⟨Z175,(R Z1230 u120 120),(R u78 Z2371 78),Z3998⟩,⟨(R u79 Z539 79),(R u78 Z1536 78),Z2645,(R Z4075 u120 120)⟩,⟨Z795,(R u100 Z1754 100),Z3198,Z795⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z2042 100),Z3668,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1337 u122 122),(R u79 Z2415 79),(R Z4017 u26 26)⟩,⟨Z565,Z1562,Z2753,(R Z4096 u120 120)⟩,⟨(R u78 Z817 78),Z1817,Z3258,(R u78 Z817 78)⟩,⟨(R u85 Z1065 85),Z2161,Z3898,(R u85 Z1065 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1077 21),(R Z2169 u122 122),Z3903⟩,⟨(R u79 Z344 79),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R u79 Z2421 79),(R Z4023 u42 42)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u79 Z1582 79),(R Z2802 u120 120),(R Z4114 u42 42)⟩,⟨Z823,(R u100 Z1866 100),Z3263,Z823⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1140 21),(R u100 Z2254 100),Z3924⟩,⟨Z455,Z1423,Z2484,(R (R Z4042 u26 26) u50 50)⟩,⟨(R u78 Z698 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2881 u64 64) u184 184),(R Z4133 u50 50)⟩,⟨Z926,(R u101 Z1933 101),Z3328,Z926⟩⟩,⟨⟨(R u65 Z130 65),Z1199,Z2356,(R Z3984 u26 26)⟩,⟨(R u78 Z503 78),(R u85 Z1488 85),(R (R (R Z2616 u49 49) u59 59) u179 179),(R Z4063 u62 62)⟩,⟨(R u79 Z762 79),(R u37 (R u1 Z1672 1) 37),(R u121 Z3038 121),Z4153⟩,⟨Z970,(R u101 Z1996 101),Z3608,Z970⟩⟩,⟨⟨Z181,(R u121 Z1268 121),Z2382,Z4003⟩,⟨(R u79 Z545 79),Z1541,(R u60 Z2656 60),Z4083⟩,⟨(R u79 (R u78 Z806 78) 79),Z1782,(R Z3207 u122 122),(R u79 (R u78 Z806 78) 79)⟩,⟨Z1036,Z2052,Z3746,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1083 21),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3908⟩,⟨Z399,Z1372,(R u79 Z2427 79),Z4027⟩,⟨Z612,Z1586,Z2814,(R Z4118 u42 42)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1870 100),Z3306,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1157 85),Z2262,(R Z3929 u42 42)⟩,⟨Z488,Z1431,(R u121 Z2516 121),(R (R Z4046 u26 26) u120 120)⟩,⟨(R u78 Z707 78),Z1643,(R u121 Z2936 121),(R Z4137 u120 120)⟩,⟨Z930,(R u101 Z1938 101),Z3359,Z930⟩⟩,⟨⟨Z155,Z1213,(R u78 Z2362 78),Z3988⟩,⟨Z515,Z1500,Z2627,(R Z4068 u42 42)⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1704 65) 101),(R u121 Z3132 121),(R Z4159 u62 62)⟩,⟨Z980,Z2009,Z3645,Z980⟩⟩,⟨⟨(R u100 Z185 100),Z1317,Z2388,Z4008⟩,⟨(R u79 Z550 79),(R u78 Z1545 78),(R u100 Z2683 100),(R Z4087 u50 50)⟩,⟨(R u79 Z810 79),(R u100 Z1797 100),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u79 Z810 79)⟩,⟨Z1040,(R u121 Z2096 121),Z3817,Z1040⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1104 85),Z2218,Z3912⟩,⟨Z404,Z1388,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4033⟩,⟨Z616,(R u79 Z1591 79),Z2851,(R Z4123 u42 42)⟩,⟨Z883,(R u101 Z1894 101),(R (R Z3316 u120 120) u124 124),Z883⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),Z2276,Z3933⟩,⟨Z495,(R Z1442 u124 124),(R Z2589 u122 122),Z4051⟩,⟨(R u78 Z719 78),Z1653,(R u121 Z2940 121),(R Z4142 u50 50)⟩,⟨Z944,Z1957,Z3505,Z944⟩⟩,⟨⟨Z172,Z1220,(R u78 Z2368 78),(R Z3995 u42 42)⟩,⟨Z522,Z1530,Z2642,Z4072⟩,⟨(R u79 Z776 79),(R u100 Z1751 100),(R u121 Z3144 121),(R Z4164 u120 120)⟩,⟨Z985,Z2031,Z3663,Z985⟩⟩,⟨⟨(R u78 Z287 78),Z1328,(R u79 Z2412 79),(R Z4014 u62 62)⟩,⟨(R u79 Z556 79),Z1557,(R u101 (R u85 Z2736 85) 101),Z4092⟩,⟨(R u78 Z814 78),(R u100 Z1801 100),Z3239,(R u78 Z814 78)⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),Z3866,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u85 Z1109 85),Z2222,Z3920⟩,⟨(R u65 Z437 65),Z1392,Z2467,(R Z4037 u26 26)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1597,(R Z2855 u120 120),Z4128⟩,⟨Z922,(R u37 Z1907 37),Z3321,Z922⟩⟩,⟨⟨(R u65 Z118 65),Z1180,(R u101 Z2320 101),Z3939⟩,⟨Z499,(R Z1446 u124 124),Z2594,Z4056⟩,⟨(R u78 Z723 78),Z1657,(R u121 Z2944 121),(R Z4147 u50 50)⟩,⟨Z962,(R u101 Z1985 101),Z3524,Z962⟩⟩,⟨⟨(R u100 Z176 100),(R Z1231 u120 120),Z2372,Z3999⟩,⟨Z541,Z1537,Z2646,(R Z4077 u62 62)⟩,⟨Z796,Z1755,Z3199,Z796⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z2044 100),Z3670,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1338 u122 122),Z2416,Z4018⟩,⟨Z567,Z1566,(R (R Z2778 u50 50) u62 62),(R Z4099 u62 62)⟩,⟨(R u78 Z818 78),(R u100 Z1846 100),Z3259,(R u78 Z818 78)⟩,⟨(R u85 Z1066 85),(R Z2164 u122 122),Z3899,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1078 21),Z2170,Z3904⟩,⟨(R u79 Z346 79),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R u79 Z2424 79),Z4024⟩,⟨Z592,Z1583,(R Z2803 u120 120),(R Z4115 u42 42)⟩,⟨Z830,(R u100 Z1867 100),Z3293,Z830⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1142 21),Z2256,Z3925⟩,⟨Z459,Z1425,Z2485,(R Z4043 u26 26)⟩,⟨(R u78 Z702 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2884 u64 64) u184 184),Z4134⟩,⟨Z927,(R u101 Z1934 101),Z3351,Z927⟩⟩,⟨⟨Z139,Z1200,Z2358,Z3985⟩,⟨(R u78 Z504 78),(R u85 Z1490 85),(R (R (R Z2618 u49 49) u59 59) u179 179),Z4064⟩,⟨(R u79 Z763 79),(R u101 (R u65 Z1692 65) 101),(R u121 Z3039 121),(R Z4154 u120 120)⟩,⟨Z971,(R u101 Z1997 101),Z3612,Z971⟩⟩,⟨⟨(R u100 Z182 100),(R u121 Z1271 121),Z2383,Z4004⟩,⟨Z546,(R u78 Z1542 78),(R u60 Z2665 60),Z4084⟩,⟨(R u79 (R u78 Z807 78) 79),Z1785,(R Z3209 u122 122),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1037,(R u100 Z2055 100),Z3756,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1084 21),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3909⟩,⟨Z400,Z1373,(R u79 Z2428 79),Z4028⟩,⟨Z613,(R u79 Z1587 79),Z2832,(R Z4119 u42 42)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),(R (R Z3311 u120 120) u124 124),(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z87,(R u85 Z1158 85),(R u100 Z2264 100),Z3930⟩,⟨Z489,Z1432,Z2580,(R (R Z4048 u26 26) u62 62)⟩,⟨(R u78 Z709 78),Z1645,(R u121 Z2937 121),(R Z4139 u62 62)⟩,⟨Z932,(R u101 Z1939 101),Z3412,Z932⟩⟩,⟨⟨Z158,Z1214,(R u78 Z2365 78),Z3990⟩,⟨Z516,(R (R (R Z1525 u14 14) u26 26) u62 62),Z2632,Z4069⟩,⟨(R u79 Z773 79),(R (R (R Z1733 u36 36) u42 42) u50 50),(R u121 Z3137 121),Z4160⟩,⟨Z981,Z2011,Z3649,Z981⟩⟩,⟨⟨(R u100 Z186 100),Z1319,Z2390,(R Z4009 u120 120)⟩,⟨(R u79 Z551 79),(R u78 Z1546 78),(R u100 Z2689 100),(R Z4088 u50 50)⟩,⟨(R u79 Z811 79),(R u100 Z1798 100),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u79 Z811 79)⟩,⟨Z1041,(R u121 Z2100 121),Z3823,Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1106 85),Z2219,(R Z3914 u120 120)⟩,⟨Z405,Z1389,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4034 u26 26)⟩,⟨Z617,Z1592,Z2852,Z4124⟩,⟨(R (R Z908 u26 26) u50 50),(R u101 Z1898 101),Z3317,(R (R Z908 u26 26) u50 50)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1168 85),(R u37 Z2278 37),Z3935⟩,⟨(R u78 Z496 78),(R Z1443 u124 124),(R Z2591 u122 122),Z4052⟩,⟨(R u78 Z720 78),Z1654,(R u121 Z2941 121),(R Z4143 u50 50)⟩,⟨Z945,(R u37 Z1959 37),Z3517,Z945⟩⟩,⟨⟨Z173,Z1222,Z2369,(R Z3996 u42 42)⟩,⟨Z528,(R u78 Z1532 78),Z2643,Z4073⟩,⟨Z777,(R u100 Z1752 100),Z3155,(R Z4167 u62 62)⟩,⟨Z988,(R Z2033 u36 36),Z3665,Z988⟩⟩,⟨⟨(R u78 Z288 78),Z1331,Z2413,Z4015⟩,⟨(R u79 Z557 79),Z1558,(R u101 (R u85 Z2742 85) 101),Z4093⟩,⟨(R u78 Z815 78),Z1810,Z3246,(R u78 Z815 78)⟩,⟨(R u85 Z1061 85),Z2112,Z3868,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1111 85),Z2250,Z3921⟩,⟨(R u65 Z441 65),Z1393,Z2478,(R (R Z4039 u26 26) u42 42)⟩,⟨(R u78 Z651 78),(R u79 Z1598 79),(R Z2856 u120 120),(R Z4129 u120 120)⟩,⟨Z923,(R u37 Z1908 37),Z3322,Z923⟩⟩,⟨⟨(R u65 Z126 65),Z1182,Z2325,Z3981⟩,⟨Z500,(R u21 Z1449 21),Z2604,(R Z4057 u50 50)⟩,⟨(R u79 Z751 79),Z1658,(R (R u121 Z2945 121) u122 122),Z4148⟩,⟨Z967,(R u101 Z1986 101),Z3525,Z967⟩⟩,⟨⟨(R u100 Z177 100),(R Z1233 u120 120),(R u78 Z2373 78),Z4000⟩,⟨Z542,(R u78 Z1538 78),Z2647,Z4078⟩,⟨Z797,Z1756,Z3204,Z797⟩,⟨(R (R Z1014 u28 28) u148 148),Z2046,Z3689,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z333,(R Z1339 u122 122),(R u79 Z2417 79),Z4019⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1571,Z2796,(R Z4100 u62 62)⟩,⟨(R u78 Z819 78),(R u100 Z1858 100),Z3260,(R u78 Z819 78)⟩,⟨(R u85 Z1069 85),(R Z2166 u122 122),Z3900,(R u85 Z1069 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
