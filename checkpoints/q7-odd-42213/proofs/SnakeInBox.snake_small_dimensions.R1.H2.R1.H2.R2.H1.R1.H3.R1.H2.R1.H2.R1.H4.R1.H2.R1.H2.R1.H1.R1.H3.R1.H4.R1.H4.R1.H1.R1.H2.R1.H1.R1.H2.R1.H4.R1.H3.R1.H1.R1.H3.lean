import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s2518309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772057652) (lf 57349) (lf 57349)) (lf 468400752277372964) (lf 8560262142083443769540) (lf 1007723)) (node (node (lf 13490069641) (lf 126459138850916) (lf 13490069641) (lf 13490069641)) (lf 12819226767) (lf 12396576851988690042896) (lf 7986798679)) (node (lf 1252047976952643590) (lf 35738222026781) (lf 14832853147) (lf 3227943)) (node (lf 2214830097) (lf 1153027620231053472) (lf 123710025179345) (lf 105562780467216))) (node (node (node (lf 2483200005) (lf 13423370312) (lf 2483200005) (lf 2483200005)) (lf 483375) (lf 1695939) (lf 69826438291503)) (node (lf 113259362508934) (lf 12953460911) (lf 8265082710607389065360) (lf 4686022498755334094910)) (node (lf 972865490509791368) (lf 106115557073053) (lf 139103053766869) (lf 3244351)) (node (lf 123708011454621) (lf 55531042021381) (lf 486445941139456068) (lf 10469531676))) (node (node (node (lf 2617319431) (lf 17046683715) (lf 2617319431) (lf 2617319431)) (lf 3020201997) (lf 14832771277) (lf 15906513073)) (node (lf 7674638256168252850316) (lf 1482805) (lf 531476438915366982) (lf 141304224555201)) (node (lf 1286173) (lf 11732696719620923932718) (lf 69825498701915) (lf 3342667)) (node (lf 55528894341157) (lf 56630687899719) (lf 128108608413863) (lf 13422362659))) (node (node (node (lf 40134925950983) (lf 15772319828) (lf 40134925950983) (lf 40134925950983)) (lf 4228259887) (lf 14027448519) (lf 811091)) (node (lf 46732801122309) (lf 12752044182) (lf 15101272279) (lf 3244301)) (node (lf 8117414155484147122316) (lf 35738289143840) (lf 140202833862875) (lf 3342701)) (node (lf 56627600613383) (lf 7896134315035445444742) (lf 7047028777) (lf 125355600674856)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087801408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824421) (lf 8560262142083443769480) (lf 1639370194860933196)) (node (node (lf 9887797121271134789636) (lf 139653278580836) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1450033) (lf 15101206735) (lf 13946306040904549089338)) (node (lf 14429642887) (lf 35738221912093) (lf 53332555817045) (lf 3244331)) (node (lf 6509830161) (lf 581699) (lf 123709890896033) (lf 116557896908816))) (node (node (node (lf 10000343173) (lf 14362894422) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 1925339) (lf 17114718439)) (node (lf 44533509398543) (lf 11879686313) (lf 6107619411) (lf 140754603065534)) (node (lf 118757994430600) (lf 139100905971869) (lf 139103322218709) (lf 3260741)) (node (lf 123708011454609) (lf 117111747322053) (lf 130307497435301) (lf 117658213859356))) (node (node (node (lf 2617434119) (lf 123158724870216) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 13758931085) (lf 1153052362330144976)) (node (lf 1543675923) (lf 33538661720085) (lf 531476438915268630) (lf 3187075)) (node (lf 33537319477269) (lf 17114341567) (lf 6510338135) (lf 3342673)) (node (lf 88255274414894044026257412) (lf 47834057990151) (lf 127558852591782) (lf 15301640227))) (node (node (node (lf 9740205138888510980100) (lf 125358687682646) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3154436111) (lf 14966972615) (lf 2072805)) (node (lf 12147925139) (lf 8254890043) (lf 14564368585) (lf 3227925)) (node (lf 2214780943) (lf 106115691421873) (lf 140202699612375) (lf 3309935)) (node (lf 127005338443943) (lf 1646665) (lf 15638257865) (lf 16912810024)))) (node (node (node (node (lf 1204359) (lf 123158187999296) (lf 1204359) (lf 1204359)) (lf 792726454291169416) (lf 876621) (lf 15906676909)) (node (node (lf 112710479126669) (lf 139653412798566) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605737) (lf 114912724066449) (lf 16980353213)) (node (lf 10805764245) (lf 106115557187765) (lf 53332555767837) (lf 3326257)) (node (lf 53330676293661) (lf 1630403) (lf 9445746397716005126304) (lf 126453501706256))) (node (node (node (lf 13221601413) (lf 15302418532) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 6241787981) (lf 17114718383)) (node (lf 2951623176328392572936) (lf 106114751733905) (lf 51132995510293) (lf 17249067261)) (node (lf 10404369013426366930962) (lf 1564735) (lf 139103322218653) (lf 3227975)) (node (lf 417827) (lf 125907571875973) (lf 61029808365639) (lf 10469859356))) (node (node (node (lf 9597689991) (lf 15772221512) (lf 9597689991) (lf 9597689991)) (lf 11611185293) (lf 5436465223) (lf 1153052362061512880)) (node (lf 84672462880915) (lf 270245118056103956) (lf 999917878962077846) (lf 3260675)) (node (lf 3394471143134332141580) (lf 1144019871287689390) (lf 69825364451415) (lf 3342685)) (node (lf 99517145063557) (lf 98531217821735768159698950) (lf 7047274597) (lf 98967321215016))) (node (node (node (lf 11342520455) (lf 16913186902) (lf 11342520455) (lf 11342520455)) (lf 4058562945784431820814) (lf 14966972559) (lf 1876149)) (node (lf 14295474325) (lf 8254873627) (lf 6376104027) (lf 3293467)) (node (lf 1812127759) (lf 141300197744817) (lf 1144036915530088654) (lf 3219847)) (node (lf 15503581351) (lf 468418346611163204) (lf 15638241449) (lf 13087703092)))) (node (node (node (node (lf 1089541) (lf 15772155968) (lf 1089541) (lf 1089541)) (lf 1044931881915957384) (lf 1695949) (lf 139104127393965)) (node (node (lf 1140973575) (lf 17047576702) (lf 1140973575) (lf 1140973575)) (lf 11215908654132681342992) (lf 15101206729) (lf 572024230805094462)) (node (lf 14563942549) (lf 139100906021021) (lf 12839352759550854397980) (lf 3195197)) (node (lf 12953329821) (lf 55531042054213) (lf 106993846205060452603936802) (lf 10469269532))) (node (node (node (lf 7231862348606289805445) (lf 1597547) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 5167947789) (lf 16040960209)) (node (lf 2951695242168969035784) (lf 7084346957107568115856) (lf 50583239688212) (lf 17249067201)) (node (lf 120409073868947) (lf 69823350956079) (lf 8265136760400524181660) (lf 3195211)) (node (lf 55528357437477) (lf 1630279) (lf 4353927054535982596134) (lf 11274616867))) (node (node (node (lf 11208351879) (lf 123159530176596) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 6375989319) (lf 974899)) (node (lf 46732801122323) (lf 12752044182) (lf 123709622509781) (lf 3178761)) (node (lf 6936696433977169445004) (lf 35738356162593) (lf 6376054863) (lf 3342691)) (node (lf 1026915284316102788) (lf 118210990497927) (lf 7047274537) (lf 109962437656616))) (node (node (node (lf 11342520453) (lf 15033262176) (lf 11342520453) (lf 11342520453)) (lf 16040468655) (lf 53331750412305) (lf 974951)) (node (lf 7822230220957683957892) (lf 12819325083) (lf 6376087635) (lf 3309861)) (node (lf 279240770828025870) (lf 869299194305052832) (lf 436900847076114464) (lf 85771570872336)) (node (lf 26940786663461) (lf 119310502125765) (lf 1925227) (lf 123157382692916))))) (node (node (node (node (node (lf 155653) (lf 16912908340) (lf 155653) (lf 155653)) (lf 468396903785332744) (lf 7969930299079227113608) (lf 1941739)) (node (node (lf 110512261177481) (lf 15301697636) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 123709085573321) (lf 8523833435)) (node (lf 1237139) (lf 33539064504349) (lf 14967070875) (lf 3309863)) (node (lf 4362346525) (lf 1153027620096835744) (lf 141302345490593) (lf 9664225296))) (node (node (node (lf 4630683653) (lf 14227767363) (lf 4630683653) (lf 4630683653)) (lf 483363) (lf 1794255) (lf 69826438094895)) (node (lf 113261375774854) (lf 11879702673) (lf 5839167571) (lf 141304358756543)) (node (lf 118757994446996) (lf 139101174472877) (lf 121510733455517) (lf 3350935)) (node (lf 12953329809) (lf 97926090784102505085681668) (lf 486445941139456036) (lf 13087506460))) (node (node (node (lf 4764803079) (lf 17047249022) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 15906513101) (lf 17248886993)) (node (lf 7674638256168252850312) (lf 33538661834789) (lf 423386199232135190) (lf 17248821441)) (node (lf 33537051025429) (lf 12953575611) (lf 6510338139) (lf 3178833)) (node (lf 55528894275589) (lf 47833655336967) (lf 130857454854342) (lf 14227767331))) (node (node (node (lf 40134925950981) (lf 16913170516) (lf 40134925950981) (lf 40134925950981)) (lf 3288719375) (lf 14966989007) (lf 811059)) (node (lf 10182836931262867980292) (lf 4228358203) (lf 14564384969) (lf 3244303)) (node (lf 8117414157133615890572) (lf 292768064666468384) (lf 123710025162959) (lf 3211631)) (node (lf 10846892702916925472774) (lf 8486430125394151096454) (lf 15638257893) (lf 126455112319016)))) (node (node (node (node (lf 1106053) (lf 109964048269376) (lf 1106053) (lf 1106053)) (lf 92919941079177) (lf 8560262142083443753096) (lf 1639370194860736556)) (node (node (lf 86321394720901) (lf 15435915366) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622121) (lf 123709085573265) (lf 17249050845)) (node (lf 1761431) (lf 33538661785629) (lf 53332555816989) (lf 3309867)) (node (lf 6510092321) (lf 680003) (lf 9445746397716005191888) (lf 117657408552976))) (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 1053962173398220994) (lf 16040911055)) (node (lf 18143082815497) (lf 106114751766673) (lf 5839151123) (lf 140754602934462)) (node (lf 3959660571) (lf 139100905906333) (lf 123709890928797) (lf 3293509)) (node (lf 1008911880453062800) (lf 125907840344261) (lf 1062977070777794724) (lf 123155772080156))) (node (node (node (lf 4764917767) (lf 125357748158536) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 14832738445) (lf 1153052362330144944)) (node (lf 3422740499) (lf 32988906012708) (lf 122610110881991) (lf 3195139)) (node (lf 51129505521685) (lf 140200686117039) (lf 69825498701903) (lf 3178845)) (node (lf 99517413531813) (lf 56630687883271) (lf 1071984270166769830) (lf 15435874339))) (node (node (node (lf 9740205152082650513412) (lf 126458199326806) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 7449468967) (lf 16040714439) (lf 2072789)) (node (lf 14295408787) (lf 4228341811) (lf 15101272265) (lf 3227927)) (node (lf 4228128791) (lf 106115691421857) (lf 140202699579599) (lf 3342703)) (node (lf 11342766215) (lf 44535120453701) (lf 15638257833) (lf 139649252048936)))) (node (node (node (node (lf 1597575) (lf 125357211287616) (lf 1597575) (lf 1597575)) (lf 1044931881915957412) (lf 745551) (lf 16980484301)) (node (node (lf 112710479093893) (lf 2064491) (lf 112710479093893) (lf 112710479093893)) (lf 26941055115281) (lf 15101206733) (lf 1153060608667254972)) (node (lf 10805764233) (lf 106115557187741) (lf 53332555702301) (lf 3277107)) (node (lf 53330676293649) (lf 1613893) (lf 9445746397715736690848) (lf 15771762704))) (node (node (node (lf 11074183301) (lf 15435874371) (lf 11074183301) (lf 11074183301)) (lf 1925307) (lf 7315529805) (lf 140203773452495)) (node (lf 2951695233922430500872) (lf 12953460905) (lf 50583239802948) (lf 141304359002337)) (node (lf 102814874558611) (lf 4362592315) (lf 139103053717709) (lf 3293511)) (node (lf 811043) (lf 8412634141899923931268) (lf 56631493189671) (lf 15771861020))) (node (node (node (lf 10134560903) (lf 16913072200) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 6376005711) (lf 1153051262549885104)) (node (lf 1220629) (lf 32988905898004) (lf 122060287959190) (lf 3293443)) (node (lf 103914654638235) (lf 1581121) (lf 6376087639) (lf 3318163)) (node (lf 125906229469349) (lf 118211393167559) (lf 57731273498697) (lf 105564391079976))) (node (node (node (lf 13490004103) (lf 139652339056726) (lf 13490004103) (lf 13490004103)) (lf 11879702695) (lf 16040714383) (lf 1745077)) (node (lf 12147925125) (lf 4501284810151336230938) (lf 6241869907) (lf 3326235)) (node (lf 4228079639) (lf 141300197744801) (lf 1843297) (lf 3277179)) (node (lf 15503515783) (lf 468414498119122952) (lf 128108474212521) (lf 109963242962996)))) (node (node (node (node (lf 1409359877) (lf 16913006656) (lf 1409359877) (lf 1409359877)) (lf 1044931881915941000) (lf 1679555) (lf 9298226494919463764140)) (node (node (lf 3154255887) (lf 17047715966) (lf 3154255887) (lf 3154255887)) (lf 106114751783081) (lf 123709085524113) (lf 572024230804963390)) (node (lf 14563844233) (lf 106115557138605) (lf 123709890978005) (lf 3244349)) (node (lf 15100813469) (lf 46734143692805) (lf 1876069) (lf 92369446043676))) (node (node (node (lf 1105927) (lf 1925315) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 7315628109) (lf 16040960177)) (node (lf 6493974569610265067656) (lf 3959857203) (lf 990910679573102740) (lf 141304358772929)) (node (lf 119857237680274) (lf 8523358271) (lf 9298154428528259072156) (lf 3244363)) (node (lf 29139809902597) (lf 47834058006599) (lf 4353900032388126785574) (lf 12080021539))) (node (node (node (lf 13355901063) (lf 125358553464916) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 7449731143) (lf 1007715)) (node (lf 29139004465157) (lf 1556646) (lf 119311441764553) (lf 3211529)) (node (lf 8117288054694580748428) (lf 35738221944865) (lf 8523604055) (lf 3178861)) (node (lf 1026919682631049348) (lf 127007083520135) (lf 7047258185) (lf 116559507521576))) (node (node (node (lf 13490004101) (lf 15772418144) (lf 13490004101) (lf 13490004101)) (lf 12819226791) (lf 53331750395977) (lf 974935)) (node (lf 1237015) (lf 104466222637210) (lf 8255135771) (lf 3326245)) (node (lf 423355958903881742) (lf 1153027620231151792) (lf 53332622934048) (lf 9663963152)) (node (lf 22542605918217) (lf 110514274869385) (lf 893035) (lf 125356405981236))))) (node (node (node (node (node (lf 155655) (lf 139650057355316) (lf 155655) (lf 155655)) (lf 468400752277372936) (lf 8560226109437932765320) (lf 1958123)) (node (node (lf 13490266249) (lf 15772450916) (lf 13490266249) (lf 13490266249)) (lf 16040452239) (lf 14027448521) (lf 8523833403)) (node (lf 14429642899) (lf 35738221977645) (lf 122060556427418) (lf 3326247)) (node (lf 6509830173) (lf 1597507) (lf 123709890961617) (lf 13087408144))) (node (node (node (lf 4630814725) (lf 14228676692) (lf 4630814725) (lf 4630814725)) (lf 876603) (lf 1925327) (lf 13503516619794991923246)) (node (lf 9346855575561) (lf 106114751766697) (lf 6107603027) (lf 140203773386943)) (node (lf 118757323341960) (lf 139101174472861) (lf 139103053766813) (lf 3178821)) (node (lf 15100813457) (lf 97926681079912863791333380) (lf 468429893160960036) (lf 109961632350236))) (node (node (node (lf 2617368583) (lf 116561655005256) (lf 2617368583) (lf 2617368583)) (lf 7315365933) (lf 14832738501) (lf 17248886961)) (node (lf 7674638256168252833928) (lf 33538661834773) (lf 531476438915366934) (lf 1157564759124213952)) (node (lf 51129237069845) (lf 140200686117051) (lf 53332690001999) (lf 3211601)) (node (lf 88253503491431971867082756) (lf 56629748359175) (lf 130857454854310) (lf 14362001443))) (node (node (node (lf 40134926016521) (lf 139652204838996) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 16040730831) (lf 679987)) (node (lf 10182981046450943836164) (lf 4094124083) (lf 123709622493385) (lf 3293455)) (node (lf 2214813719) (lf 35738289045536) (lf 140202833862871) (lf 3244399)) (node (lf 10847144907794593103878) (lf 8486466154191170060422) (lf 128108608659657) (lf 11275165736)))) (node (node (node (node (lf 1204357) (lf 116561118134336) (lf 1204357) (lf 1204357)) (lf 128104447402149) (lf 647245) (lf 16980484325)) (node (node (lf 112709673787525) (lf 15772467302) (lf 112709673787525) (lf 112709673787525)) (lf 26941189333009) (lf 123709085556937) (lf 17249050813)) (node (lf 14429642899) (lf 11658630518499585654812) (lf 51133398294557) (lf 3326251)) (node (lf 35736342732817) (lf 811075) (lf 8302034753247350751392) (lf 123154966773776))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 1679437) (lf 16040911023)) (node (lf 26940249612297) (lf 12953460909) (lf 1744981) (lf 1153061708313116862)) (node (lf 6107144219) (lf 7084401006900703232156) (lf 139103322218701) (lf 3342661)) (node (lf 303139) (lf 112713432342661) (lf 1892455) (lf 125354795368476))) (node (node (node (lf 4765048839) (lf 126457259802696) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 8707854109071898083468) (lf 1071986469257216176)) (node (lf 10134659219) (lf 32988906012692) (lf 122609976533143) (lf 3227907)) (node (lf 51129237020685) (lf 17114325179) (lf 6510338127) (lf 3277149)) (node (lf 95119098552453) (lf 98530627489893313900199942) (lf 130857387475110) (lf 876579))) (node (node (node (lf 9731907719) (lf 14362173526) (lf 9731907719) (lf 9731907719)) (lf 7449600047) (lf 13893165199) (lf 2072757)) (node (lf 10537312389) (lf 8254906427) (lf 1008925627905638600) (lf 3244315)) (node (lf 6375612439) (lf 141300197744829) (lf 1008928926708973774) (lf 3252619)) (node (lf 15503532199) (lf 40136939708425) (lf 128108608430249) (lf 105565196386356)))) (node (node (node (node (lf 1597587) (lf 126456722931776) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 876635) (lf 16980484269)) (node (node (lf 918828891648401540) (lf 2064619) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605713) (lf 123709085556881) (lf 2089087)) (node (lf 14563942551) (lf 139101174472891) (lf 51132995575837) (lf 3309875)) (node (lf 10625756967207516209168) (lf 46734412161093) (lf 9445746396616225063072) (lf 16912613392))) (node (node (node (lf 13221666949) (lf 15436636262) (lf 13221666949) (lf 13221666949)) (lf 128655344124076) (lf 6241755205) (lf 140203773452463)) (node (lf 2951695242168969052172) (lf 11879653521) (lf 50583239802900) (lf 141304359002305)) (node (lf 120407060603027) (lf 69823350956091) (lf 121510330736797) (lf 3342663)) (node (lf 1351717) (lf 8412670170696942895236) (lf 61029808136231) (lf 16912711708))) (node (node (node (lf 11208302727) (lf 139651399532616) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 7449747535) (lf 1007735)) (node (lf 29139004465171) (lf 103366241058964) (lf 118761685827734) (lf 3326211)) (node (lf 103914386186381) (lf 35738356260913) (lf 8523604059) (lf 3162467)) (node (lf 125905424130181) (lf 127007486189767) (lf 57731273498665) (lf 11274838056))) (node (node (node (lf 110512261111943) (lf 125359358771296) (lf 110512261111943) (lf 110512261111943)) (lf 12819243183) (lf 1712209) (lf 138553767657652)) (node (lf 14295408773) (lf 12819341499) (lf 8255152219) (lf 3244321)) (node (lf 4228046863) (lf 106115557105825) (lf 53332690051153) (lf 3309947)) (node (lf 1035923583082487942) (lf 468418346611163144) (lf 15638012073) (lf 116560312827956)))) (node (node (node (node (lf 2483101701) (lf 139650862661696) (lf 2483101701) (lf 2483101701)) (lf 385069) (lf 1794253) (lf 1957999)) (node (lf 3154239495) (lf 11879702697) (lf 14027399313) (lf 572024230268092478)) (node (lf 14563942537) (lf 106115557138589) (lf 139103322218715) (lf 3277117)) (node (lf 106113677893777) (lf 55530236715013) (lf 55531981545509) (lf 98966515908636))) (node (node (node (lf 1006706695) (lf 2064451) (lf 1006706695) (lf 1006706695)) (lf 7315267629) (lf 6241755149) (lf 16040927409)) (node (lf 7674566190327676371080) (lf 3557187603) (lf 1761367) (lf 17249050849)) (node (lf 119859250954395) (lf 8523341883) (lf 1826911) (lf 3260747)) (node (lf 55528894308389) (lf 56630151028807) (lf 4353927054535982366758) (lf 12885426211))) (node (node (node (lf 13356032135) (lf 126458065109076) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 5302181903) (lf 1007699)) (node (lf 46731190509573) (lf 1556630) (lf 14564384981) (lf 3293449)) (node (lf 8117414157133615939732) (lf 292768064666468384) (lf 8523604047) (lf 3244397)) (node (lf 1368103) (lf 127008023109831) (lf 7047258153) (lf 117659019165736))) (node (node (node (lf 110512261111941) (lf 16913268832) (lf 110512261111941) (lf 110512261111941)) (lf 11745419407) (lf 53331750363153) (lf 8523800679)) (node (lf 5838659603) (lf 1548349) (lf 4501428942933745877018) (lf 3162407)) (node (lf 423372451980984334) (lf 1153027620231151776) (lf 53332622835744) (lf 92368640737296)) (node (lf 26940786647049) (lf 119311039013063) (lf 909419) (lf 126455917625396))))) (node (node (node (node (node (lf 286739) (lf 12885450816) (lf 286739) (lf 286739)) (lf 468400752277356552) (lf 8560262138234951729288) (lf 1941613)) (node (node (lf 7379454313395251101828) (lf 16913301604) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8781505959783715618958) (lf 114912858284177) (lf 8255135803)) (node (lf 1237127) (lf 35738221977629) (lf 1810525) (lf 3162411)) (node (lf 4362346513) (lf 565315) (lf 141302345474257) (lf 109960827043856))) (node (node (node (lf 9463472261) (lf 14362001475) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318609442) (lf 1794243) (lf 13503584176538449985582)) (node (lf 26939175854089) (lf 97318390276241) (lf 5704933395) (lf 140754603065566)) (node (lf 118757994446984) (lf 103915996946589) (lf 123709890928845) (lf 3227973)) (node (lf 15101075617) (lf 97926681115943859833552900) (lf 486445941139210276) (lf 116558702215196))) (node (node (node (lf 4764852231) (lf 117661166649416) (lf 4764852231) (lf 4764852231)) (lf 3984766962290204639244) (lf 15906480325) (lf 17248690353)) (node (lf 1204243) (lf 29140480991253) (lf 531472590289027094) (lf 3162371)) (node (lf 51131384569883) (lf 12953575599) (lf 69825498701911) (lf 3293521)) (node (lf 88255274378863047984037892) (lf 56630687948871) (lf 1071984270166769830) (lf 15033172003))) (node (node (node (lf 9740061023700435124228) (lf 123159664394326) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228243495) (lf 14027448463) (lf 549504032302579762)) (node (lf 10537312403) (lf 4094124059) (lf 15101272277) (lf 3178773)) (node (lf 4228128795) (lf 35738154827808) (lf 140202833862863) (lf 3285391)) (node (lf 11745435815) (lf 8486466157489704943750) (lf 128108608659625) (lf 15771959336)))) (node (node (node (node (lf 1597573) (lf 117660629778496) (lf 1597573) (lf 1597573)) (lf 128104984289447) (lf 745549) (lf 15906676941)) (node (node (lf 95118293082253) (lf 16913317990) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622097) (lf 14027432137) (lf 141304224653501)) (node (lf 14429642887) (lf 11658617006051033448476) (lf 53332555767885) (lf 3244337)) (node (lf 53328528777233) (lf 1614019) (lf 9445746397716005191840) (lf 125353990062096))) (node (node (node (lf 11074117765) (lf 15301640259) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 5436448837) (lf 17114718415)) (node (lf 44533509398537) (lf 11879686289) (lf 51132995624981) (lf 140203706269886)) (node (lf 6107389979) (lf 9298023808194401697964) (lf 123709890863261) (lf 3211591)) (node (lf 319523) (lf 117111478853765) (lf 61029942616135) (lf 126454307012636))) (node (node (node (lf 2582715319200744800263) (lf 13422649416) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 12684992677) (lf 1695823) (lf 1153052362329948336)) (node (lf 10403111059) (lf 29140413874196) (lf 122060287959238) (lf 3252619)) (node (lf 51131384569877) (lf 17114325167) (lf 8523620447) (lf 3293533)) (node (lf 125905692598437) (lf 98531217785703672605851654) (lf 1908841) (lf 2064419))) (node (node (node (lf 92918464454791) (lf 15772336214) (lf 92918464454791) (lf 92918464454791)) (lf 7449468943) (lf 16040845519) (lf 1876181)) (node (lf 12147990677) (lf 3959840795) (lf 1794139) (lf 3277083)) (node (lf 6375612431) (lf 106115691323553) (lf 1144037465621479630) (lf 3187075)) (node (lf 127004935774343) (lf 44535120437257) (lf 15638241481) (lf 12080144436)))) (node (node (node (node (lf 106662426886276) (lf 12885778496) (lf 106662426886276) (lf 106662426886276)) (lf 1044928033423917192) (lf 12175328519692063703106) (lf 15906480301)) (node (node (lf 918828892453707908) (lf 17046683755) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416572945) (lf 14027432081) (lf 572024230805094494)) (node (lf 10805747849) (lf 103916399665309) (lf 12839366271999406604316) (lf 3178813)) (node (lf 10805813393) (lf 55530505183301) (lf 6913040483) (lf 139647641436176))) (node (node (node (lf 13221798021) (lf 1925187) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 7315497029) (lf 9372022478413690945710)) (node (lf 2951695242168969052168) (lf 12953460881) (lf 46734747664404) (lf 17249067233)) (node (lf 120409073885339) (lf 4362592303) (lf 139103053652125) (lf 3162443)) (node (lf 29140078370853) (lf 8412670172895966150788) (lf 4353927054535982596166) (lf 139648446742556))) (node (node (node (lf 13355786375) (lf 117661971955796) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 5436465167) (lf 974931)) (node (lf 46731190509587) (lf 12819161239) (lf 122060220711062) (lf 3350935)) (node (lf 103914386137229) (lf 35738356260897) (lf 69825364418639) (lf 3309923)) (node (lf 810742502202318980) (lf 127008023060679) (lf 7047274569) (lf 13087604776))) (node (node (node (lf 9731907717) (lf 126458870415456) (lf 9731907717) (lf 9731907717)) (lf 11879702671) (lf 53331750412361) (lf 1040503)) (node (lf 117108525670533) (lf 12685107355) (lf 6241869851) (lf 3178789)) (node (lf 6375858199) (lf 141300197728433) (lf 53332622934096) (lf 3342715)) (node (lf 1384489) (lf 468418346611146760) (lf 1049465172316979368) (lf 117659824472116)))) (node (node (node (node (lf 4630585349) (lf 13422362691) (lf 4630585349) (lf 4630585349)) (lf 483373) (lf 1925325) (lf 69826438291535)) (node (lf 9961593105863934074886) (lf 106114751783057) (lf 15101206673) (lf 572022031244836926)) (node (lf 87970997764232) (lf 139101174472885) (lf 123709890977949) (lf 3326269)) (node (lf 123705863938193) (lf 55531042086981) (lf 57731139018789) (lf 105563585773596))) (node (node (node (lf 1543577607) (lf 2064579) (lf 1543577607) (lf 1543577607)) (lf 4094009381) (lf 14027432133) (lf 17248936113)) (node (lf 7674638247921714299016) (lf 11289668610479358230546) (lf 52232641372183) (lf 17249050817)) (node (lf 119859250946194) (lf 8523341871) (lf 53332690034775) (lf 3293515)) (node (lf 55528088969221) (lf 43435608825863) (lf 131407277777063) (lf 548899))) (node (node (node (lf 1122313) (lf 14227955796) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 7449862223) (lf 1007667)) (node (lf 46732801187861) (lf 1360022) (lf 123709622509769) (lf 3326217)) (node (lf 8117414157133615939724) (lf 35738289143856) (lf 123710025195735) (lf 3309933)) (node (lf 56628003282983) (lf 127008023044231) (lf 57731139051561) (lf 123156577386536))) (node (node (node (lf 11342585993) (lf 139653010145376) (lf 11342585993) (lf 11342585993)) (lf 16040452263) (lf 12396644407632502292552) (lf 8523800663)) (node (lf 5838659591) (lf 35738222026805) (lf 14967087323) (lf 3211559)) (node (lf 1318945) (lf 9445602264933595480224) (lf 53332488618016) (lf 98965710602256)) (node (lf 216195324652584968) (lf 114912455614601) (lf 876643) (lf 12080472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1302344c6010d11 0x1514260489d8782 0x128c262489f878e 0xd141a582349143) (w 0x195c32e869a868b 0x132432b84c29147 0x133a264c5490987 0xf0426148a58ad6)) (q (w 0x1aa413f82e0914f 0xc641958235069e 0xbdc09f48a98d26 0x1312455c15b02c6) (w 0x12d2456c6590cca 0xf4c26848af8946 0x18343fd48b18ac6 0x165c2db48b39006))) (q (q (w 0x22de335881a916b 0x163a45cc4990b15 0x138c43348bb8d76 0x13ac42348bd9092) (w 0x169245ec8bd09c2 0xf5c26a48bf8cc2 0x230e32e86969183 0x2042462c5110971)) (q (w 0x21fa463c80b09d6 0x1342464c85509d6 0xa9411a48cb87b2 0x233e1d484ba919b) (w 0x1652468c2b30705 0x13ac3d548d38932 0x196c2d248d58f4a 0x2366306869291af)))) (q (q (q (w 0x19b446dc66b0fe9 0x237e33b869a91bb 0x105c38587530e7d 0x7ac16f48e1844e) (w 0x2396159837a91c7 0xb52473c3d9002d 0xcc416e48e98396 0x89c36b870c91d7)) (q (w 0x23b60f582d88e1b 0x1692477c4a3096d 0x1db437548f18cc6 0x101c21f84088dd7) (w 0x23d6124823491e7 0x14dc47bc6130d25 0x23ee0f382d891f3 0x1fb247ec34d0469))) (q (q (w 0x239a47fc7f9034e 0x69c40648e78722 0x165c2d2490190b2 0x66c0cc88109207) (w 0x241e3038692920b 0x1a6a465c55f1195 0x183432549098d06 0x243633284b69217)) (q (w 0x862385c70b044d 0x18da0f7c5ed03de 0x7b416f490f88d6 0x13fc222842a9223) (w 0x244e2c9859508d2 0x86a09ac1350a09 0xaa432949158552 0x94c32549178c2a))))) (q (q (q (q (w 0x5a48cc5f50436 0x86248dc1070206 0x247e2fa891d8566 0xe0a48dc8431235) (w 0xb4a490c199064a 0x14d44674923837a 0x249e0408120924b 0x4a2494c081024d)) (q (w 0x1994166492b81da 0x24be19d8364925b 0x1db436649318316 0x24d600487091267) (w 0x105c00489330e75 0x24de3b6873a9267 0x24e633f85470981 0x8d249dc1930afd))) (q (q (w 0x15f218cc3190656 0x1b5c36a493d8a9e 0x12cc33085a08dab 0x24fe0de82008daf) (w 0x2506251867f0981 0x250e28880df0969 0x25160de85df0b49 0x202a4a3c34306f9)) (q (w 0x19224a4c8130732 0x186c126c651049a 0xe64259494b8c92 0x1b3c3668008929b) (w 0x9ec139837a8d9b 0x1eb41cc87a48d9f 0x25462508648929f 0x254e16786650969)))) (q (q (q (w 0x25563f983990ff5 0xed24abc70d0ed5 0x7a411a4959806e 0x2576198869892b7) (w 0x89a49ac935044d 0x1cec20b47098e12 0xc4618882348e77 0xc5e19383170469)) (q (w 0x58a193c90d059d 0x197c34d495f8116 0x258e28784b292c3 0x1b1e36486c70011) (w 0x1b263da85110969 0x1aa24b2c5110af5 0x151c4a049678692 0x189419a89569283))) (q (q (w 0x255e34b869b04da 0x3024b4c08f0181 0x7b43e9496b855e 0x25be28888ae92db) (w 0x2f24b8c5110f69 0x37c4b7497380ee 0x25d6099835092df 0x47a4bbc1850af5)) (q (w 0x22c4b9497980be 0x25ee17b832e92e7 0x131a4bec0850251 0xa5c1b3497f81f6) (w 0xc4618d83109303 0x16324c1c3930975 0x5fc1b0498588c2 0x156c19d869a930f)))))) (q (q (q (q (q (w 0xb3c33185a29313 0x1944221864a9317 0x9f613e80a2931b 0x263e26386610b6d) (w 0xd424c8c4990805 0x133a115c2290456 0x43426a49938abe 0x193c2df8652932b)) (q (w 0x265e2b286aa8b7f 0x225418849998692 0xc8411a499b863e 0x252425b43138626) (w 0x267e2cb85b8933b 0x268602d805d05bd 0x268e30f862111c1 0x7d24d2c6610b75))) (q (q (w 0xb7c16e89a104f6 0xc4a4d3c10b09aa 0x26a61c08383068e 0xa8411a8313128d) (w 0x16524a3c9a9055a 0x12da4d5c52d091a 0x26b61f484a312aa 0x164a4d7c4890b25)) (q (w 0x7d24d8c4890ac6 0xb7413989b3820e 0x1ec49549b585b6 0x21c42ad889a936f) (w 0x13542e082de9373 0x3ec16f45c18216 0x48a4dec1dd1377 0x8d24dfc1270052)))) (q (q (q (w 0xe0c1a18347055a 0xf042dd49c186fa 0x8d24e2c5971387 0xd2416d49c78686) (w 0x272e30e85c29393 0x13024ccc6bb1331 0x21324d2c3c1134a 0x131a4e6c5e10bb2)) (q (w 0x9d447a49cf8782 0x274633d88a091eb 0xe0413cc2790d51 0x110c2ca49d3868a) (w 0x1b5636a80088887 0xfda4eac5e30b91 0x274443849d780ca 0x276607d810b1372))) (q (q (w 0x23f24c4c67f1311 0x9fc16d48fd869e 0xb7413d82de93b7 0x277e1dc84c093bb) (w 0xb624f0c56509a5 0x27960ee89e38662 0xb72139c27305b1 0x165c2dd49e791fa)) (q (w 0x271634089c493d3 0x10224f5c34905b9 0x8d24f6c4990bd2 0x272a4f7c323062a) (w 0x9e44f749cb8772 0xd1c139838084f3 0x27c61ed89ec84e7 0x1c9a4f9c3310d55))))) (q (q (q (q (w 0x24de1d28417126e 0x27d618d82ad0705 0x27de4298399110d 0x766017825103b1) (w 0x18da02cc05904f9 0xe441f3427d8c0a 0xf8e1c883e287cf 0xeda1f0c39107c1)) (q (w 0xe3c1d943b7871e 0xed61c783b48767 0xf9231bc4df1161 0x180c30d43e58722) (w 0x22c6302890e8c37 0x1822487c38f12b1 0x17ec30546098bf6 0x78e0d781e28c17))) (q (q (w 0xafa0f2c1af03c9 0xe1c1d342bf8362 0xe961c383a4874f 0xf421e6c3890799) (w 0xe241e743d18712 0x7160d681c4879f 0xe8a313c5fd0c4d 0x17f431243a3870e)) (q (w 0x16662ff85988c4b 0x7220e3c1ad038d 0x1d40f741c9835a 0x25660cb897283df) (w 0x22724b9c5d31389 0x1a0444f489d8d02 0x24661548918913f 0x9e2489c38f1225)))) (q (q (q (w 0x17f44d1427986ee 0x268e34089ce86ef 0x22369c6d30011 0x1b4400446cb8d96) (w 0x89e38382268013 0xafa368c713057d 0x1cdc20b42bf8e2a 0x1c4e39c84168e0f)) (q (w 0x105a38ac73d082d 0x1d0420b47378e7e 0x1ce63ac8598882f 0x166239ec7570b31) (w 0x1dcc34445998eaa 0x1d063bb86888e7f 0x1bf2344c7750d11 0x1dbc11346fd8ede))) (q (q (w 0x1c1e3b78706844f 0x1c622ccc76f0b31 0x1dc436547198ee2 0x1c4e3b887128d97) (w 0x1c02374c76d0dd1 0x1db439347018eda 0x1cc63b687308e4f 0x22394c7670e51)) (q (w 0x1d9c38a40098ece 0x1b763a986dc8e2b 0x1bc2372c7530dc9 0x1d4c39546f18ea6) (w 0x1cce3a987328e57 0x1d3a3a3c7530e8d 0x1d4c369474f8ea6 0x1cde3a987368da7))))))) (q (q (q (q (q (q (w 0x1bca37dc7230df5 0x1c8c38246f38e46 0x1b7e39186de8e0b 0x1c4238fc7230e3d) (w 0x20ec00b47118e46 0x108621080168e47 0x5a1c7c38f002d 0xe1400b47539072)) (q (w 0xe461c88016870b 0x5a20dc41b002d 0x1f5c00b4427884e 0x1d5e41880168eab) (w 0x5a3acc821002d 0x202400b4767904a 0x1dbe41f80168edb 0x5a3b8c843002d))) (q (q (w 0x20d400b47739052 0x1dde41680168eeb 0x5a3ebc7f1002d 0x1e8c00b47858f0a) (w 0x5600a842a802f 0x10aa007c00f0855 0x6cc39c40138026 0x1ce60d9873c8857)) (q (w 0x9e22ccc1b30b31 0x198c167427986d2 0x1e8e0de898a8e7b 0x1fc608381030ed9) (w 0xb2a404c1bd0b4d 0x20960de882191e2 0x1ed2414c07313e1 0x1774425482d860e)))) (q (q (q (w 0xaec49a48318bc2 0xb340dd8835857a 0xec4205483985a6 0xe3a41dc5ef0932) (w 0xd9a41fc1070206 0x7b42e44843860e 0x183c249864891e3 0x271619d83609317)) (q (w 0x10224e7c0df096d 0x27124f8c4990bea 0x10dc47049f9860e 0x168c2d285fb047a) (w 0x1fcc1e087fc93f7 0x17ac314864a93fb 0x12ac1e186cc93ff 0x1cda255c4c50986))) (q (q (w 0x2152500c5590aa6 0x101a501c8890732 0x40c083883f0722 0x21542ed8888940b) (w 0x216c2ed8844940f 0x159c244858a9413 0x221c2ed88529417 0xb6c1a688f4941b)) (q (w 0x7b42f58219042e 0x283e0f685c491eb 0x284e2f88a118c52 0xe0250ac1bd0595) (w 0x9e64f782790696 0xdf414f82ab138d 0xd1c1c042ab8706 0x9e613c837c8697))))) (q (q (q (q (w 0x58a4e3c65f1429 0x24ca0ecc2d503b2 0x1692499c4a7094a 0x198416a8a17836a) (w 0x286625c84b301a6 0xb3250dc53d09ad 0x78449a490d921a 0x153c2bd493583be)) (q (w 0x287e1988378943b 0x15ea484c5411211 0x14f43534a218a86 0x142420b4a238c3a) (w 0x289e06984b6944b 0x12ca510c5091441 0x15042bd4a298a12 0x241a515c5090a83))) (q (q (w 0x19e42db4a2d8a0e 0x15062858540945f 0x1db2518c30906cd 0x28ce0078013002a) (w 0x1dc251ac39907ed 0x28de44c800f0026 0x1a6a51cc6b50d55 0x1a142a7833d867a)) (q (w 0x4fe09f815e9477 0xeca0afc54d0af9 0xd92018c4490062 0xe1c2594a3d866e) (w 0x99434f4a3f8716 0x290e14c8a4184c2 0x291634c861d0c9d 0x12043a28a210e25)))) (q (q (q (w 0x1c1c3ad860a948f 0x17ec11e84331493 0x29262fd8a489497 0x8c2d34a4d847a) (w 0x12043838742949f 0x294e11e860a94a3 0x8c1d186d50e59 0x136c2694a55870e)) (q (w 0x296635886a694af 0x168a52dc6290d4d 0x1ac43554a5d8bfe 0x29862cb866694bf) (w 0x16ea3a3c7470901 0x97c4cf4a638096 0x165c2d14a6584ca 0x12e41cf893294cf))) (q (q (w 0x16da51fca3f096a 0x1ed222fc45908be 0x298a534c31f063a 0x18a43284a638092) (w 0x29b62cb85a094d7 0x1cea527c1bf149d 0x10ec2d34a6f88ee 0x1c343b04a71886a)) (q (w 0x1a5a539c5fb14a6 0x237a53ac6010bfa 0x207253bc3350d0a 0x226a53cc6b10d7e) (w 0x29e653c881b0d72 0x170a53dc43b0b41 0x18a42f48a7d87ae 0x19e42cb8a6294ff)))))) (q (q (q (q (q (w 0x27a633c89e89503 0xfd252ec5fb14b9 0x115c2be4a8388ee 0x2a1e01b838e950b) (w 0x3c00a80130ead 0x2a2e33c899e9513 0x1274546c5e90809 0x172e31485ca951f)) (q (w 0x28ca548c3310d35 0x153c4324a339032 0x10bc21986d69527 0x2a5e31786a6952b) (w 0xe4254cc1dd05c1 0x185412d4a9b802a 0x1cc439d4a9d811e 0x1abc16b84d6953f))) (q (q (w 0xa2c148870a9543 0x2a9619c83649547 0x2a9e31681f10b89 0x5400780130ee5) (w 0x19f43124aa990de 0x170a555c69b0d3a 0x43c26a4aad8c52 0x1aaa558c3d9155f)) (q (w 0x1a145554ab391fa 0x1c4c4708763066a 0x1a7c32a869c9557 0xab41a286a88cab) (w 0x18a44c6469d8d72 0x18a434e869f8bd2 0x153c44d498d8d72 0x28a62528a28956b)))) (q (q (q (w 0x28de44c8015146d 0x8d255bc5070af5 0x15f255cc2ad0542 0x1a9c44c4abb88fa) (w 0x11f43c44abd8c0a 0x2b0615b8792957f 0x2a6e1e983d91535 0x101a561c3ad0815)) (q (w 0x1002562c8f3076e 0x1002563c409005a 0x18744cf4ac9876e 0xf6408784d09597) (w 0x2b3e0488162959b 0xd9251ec28f1479 0x11dc0af4ad194ca 0x117e22f857c82bf))) (q (q (w 0x16da1e6c04d0799 0x117c569c45508a2 0x2b4619b8ad088bf 0xe241c383f1103d) (w 0x2b5e0f685ca95ab 0x133a56cc5f507ae 0x17ac5084adb8ad2 0x30c01380969423)) (q (w 0x6444b24add8182 0x2b8632e889c95bf 0xf9a571c4830b25 0x3cc0944ae588d2) (w 0xd2413c4ae780f6 0x27bc55c834a84f3 0x1a72574c9c1062a 0xe641f94aeb8c52))))) (q (q (q (q (w 0x2bbe02b83e295db 0x2bc626984d50ac6 0x492579c60f0ca5 0x131257ac2df00aa) (w 0x42c2694af78cba 0x2bee2a484c495f3 0x1aa213cc6b504f1 0x1afc5744afd8d6a)) (q (w 0x2bfe08584d495d3 0x2c0619089d30625 0x134c581c46907c5 0x14f44b24b0589aa) (w 0x27d41a2837c960f 0x2c2e2a489d09613 0x12ea586c54f12c9 0x14c0944ab7956e))) (q (q (w 0x3ec4e84b0f8246 0x2c4e23a84049623 0x2c5636387250749 0x15f258bc0d3115d) (w 0xc841bc4b19830a 0xfdc06989789637 0x15242be4979896e 0x1dc08f4b1d8316)) (q (w 0xa0c4ed4b1f81da 0x2c8634088a093b7 0x2722591c4750c9d 0x90c52449c983e2) (w 0x2c9e1cc85a4964b 0x12e2594c4990ca5 0x12642c94b2b8732 0x13c427c84b4965b)))) (q (q (q (w 0x2cbe03c892a89f3 0x25da598c54715bd 0x137c2c54b338a92 0xebc25d4b358932) (w 0x127c2c84b3781ee 0x2cee4e787a09673 0x2cf61c5838912fd 0x169259fc3d50b85)) (q (w 0x74c16a4b418bba 0x26162b189849687 0x4ea049c0931155 0x61c4974b458336) (w 0x18bc2b386ac968f 0x37c18382cc9693 0xe1c0de8b409697 0xacc4904b41871a))) (q (q (w 0x2d3e0428124969b 0x207a5a8c9e91065 0x2b225a9c8331182 0x9c0904ac9958e) (w 0x13525aac0ed02c6 0x48a5abc4d308d2 0x1fc08f4b59834e 0x2d760c5857a96b7)) (q (w 0x1aaa5afc29706c9 0x16c2694b6185f2 0x62c1b24b63899e 0x2d9e0cd858e96cb) (w 0x1a4a5b4c3d911e5 0x69c2c744438886 0xeac2014b6b8d82 0x232c0094b6d891a)))))))) (q (q (q (q (q (q (q (w 0x15942c548cb8c6e 0x2dc6042840a96df 0x9d43274b738bea 0x20ee03d883a96eb) (w 0x4241ec8b6d1195 0x34c09048cb80e6 0x2dde2af850496db 0x2de61c3838907e5)) (q (w 0x100a5bdc5f50fa9 0x69c2c94b7d80f6 0x2e06242865096ff 0xd825c1c19106c1) (w 0x123c2054b858316 0x20cc48887d4970f 0x20f2419c5d70bc2 0x7b45784b898cd2))) (q (q (w 0x102a5c5c10b05be 0x15242604b8d8932 0x19ec1c58389171f 0x2cf25c9c8271723) (w 0x7b410b4b3d8cf6 0x2e5e0398126972b 0x41c57a4b99820e 0x209c33d84c695eb)) (q (w 0xe2c1c480fb0216 0x2e760c983669737 0x47a5cfc6110b55 0x156c2604ba181a6) (w 0x12dc0d28ba09747 0x23625d2c0650f06 0x9ac3134ba78d7a 0x2a4654882d89753)))) (q (q (q (w 0x7745a8c1ed16a1 0x2eb616386669757 0x20f25d7cb410fa9 0xd2416c4bb18cd6) (w 0x176c2e88b529767 0x2ebe0428bae96a7 0x17c3f78b79103e 0x34c41e81250cda)) (q (w 0xe1c1c58b53096e 0x1fba5a9c8230216 0x2d045dac83d0cda 0x2edc5a887d4976f) (w 0xb7c0ee85db0712 0x2d4c271881f16a3 0x2e44413810b1762 0x2dc25c8cb89105e))) (q (q (w 0x177440f87d50932 0x20ac5c4882f0bb6 0x2ebc4174b719722 0x2e6c0934baf9712) (w 0x2de40578ad4976f 0x201c3c187a11086 0x5fc0d381a50336 0x2ee640f8b911056)) (q (w 0x2e444158baf1719 0x2de402f8bb69777 0x2eec40f8bbd9772 0x289c08f4b7196e2) (w 0x2de45dc8b9b00be 0x13ac411881f0bb6 0x20ac1c3838b09ce 0x2ee65c4882f1722))))) (q (q (q (q (w 0x2dc42e783e91779 0xa5c5bd4bbb9772 0x201c3c187a11086 0x5fc0d381a50336) (w 0x2e444158baf176e 0x207a3d0cbb916e2 0x2cea3d0c7a11776 0x19b441e4b3b8336)) (q (w 0x1e863d08bb496e3 0x2dee01680350249 0xfec0d28b8b010d 0xe144ca81250246) (w 0x2e2e3d0810b16f6 0x210a5c8c05715fd 0x10742b74baf852e 0x2eae1c48baa976f))) (q (q (w 0x2e441fd81a3010d 0x2ee65bd81250246 0x13025ddc18313f1 0x2cf44134bbd8cf6) (w 0x2efe27188c0967b 0x20cc5bc805f1749 0x2ec441183870716 0x2de614b835c9067)) (q (w 0x13ac5d2c085024d 0x2e245a8882e9783 0x2d4633d88270216 0x207c5a9c4e316a5) (w 0x2ec433d882716a2 0x2d4a5a8cb89105e 0x2e4c5c4882f1762 0xe2c59d812296a7)))) (q (q (q (w 0x13ac5d88823070e 0x1fbc5cd8b531056 0xe1c1c58a2716e2 0x2cf2513cbb11046) (w 0xd40058b7b1716 0x2ec45c48a27076a 0x2eac16f4b3b8f42 0x20bc40f85db022a)) (q (w 0x2cf65c48a271676 0xe2c1c4897f023d 0xed401a802d16a2 0x1e845d88b89144e) (w 0x2cf441987d496a3 0x289c40f8b51022a 0x20ce59d84e1104e 0x84423e82b50f05))) (q (q (w 0x207c2ed8bab15aa 0x20bc4878b410faa 0x2e2451383b5005a 0x20cc41587a11762) (w 0x159435343b5976a 0x1e862b38a968f07 0x792417c2ed06bd 0x62c1b348338e02)) (q (w 0x289e12881d6921f 0x4c00780150ecd 0xf1c4a04a9790c2 0x233614d88cc95ab) (w 0x7a60f4829d0431 0xf9a59dc4a3098d 0x1004205846b00ae 0x2d06194879e967b)))))) (q (q (q (q (q (w 0x16dc2dd826b03c5 0xc9435f869296a3 0x36407086d496a7 0x2dde28e8b7696e3) (w 0x2e26241848d0025 0xb325c5c8fd0d51 0x6242be4835906a 0x13842684b9388fa)) (q (w 0x179c47844d18216 0x1aec580837c9737 0x8bc1974b018692 0x11441e7432f8452) (w 0x2ec639b86889757 0xcec09880a902f9 0x1a24377877b125e 0x1e6439b8715032e))) (q (q (w 0x259451084510862 0x199c2608b1d0af6 0x6cc00381b10946 0x19ec3e687bf0446) (w 0x92c10840078a92 0x6bc34089c28447 0x17044d3477b8366 0x1efe2b183e28b83)) (q (w 0xd823e6c10f11c5 0x6b459349c38306 0x19b43e741b38366 0x1abc29e84c4976b) (w 0x12643264bc38cf6 0x2f1e2888976978b 0x14444bbc54f12ed 0x230e46184c49793)))) (q (q (q (w 0xee41eb89e90f95 0x2e440934bcb835e 0x2f3e31486a8979b 0x1ab630e853d0d59) (w 0xc425e8c3eb0aed 0xc4658489f513a6 0x274e0838071023d 0xf9448880fb0991)) (q (w 0x274c1f484bd0772 0x13262eb877a87cb 0x86a3bdc62f1701 0x3ec58549f5839a) (w 0x2c2e27588d29613 0xb2a5c0c5db0365 0x66c3de8799060e 0x1eec0d681b1034e))) (q (q (w 0x2e043e04bd3976a 0x2f4c3348b0b0f92 0x37c3cc4bd38d7a 0x1eec2838531096a) (w 0xbf44834bd5976a 0x25f6275897c920f 0x128c3e78bd517a5 0x1f2c5cd87c897a7)) (q (w 0xf962648b8107ca 0x214264cb09023d 0x13b21f2c3e50f82 0x2c26091811f010a) (w 0x1f221f2c3e50f8d 0x80c2ee8bd58cd2 0x13240d681af00be 0x1f1c3e783e50f72))))) (q (q (q (q (w 0x1c3de41af97a6 0xb3a003c17f0332 0x2ed43dd81ad0362 0x1e6400381af01a6) (w 0x128c5e987c71286 0x1c72003cbb50f76 0x6b618683a50e52 0x27ba0d7c0d31305)) (q (w 0x21409041b18c62 0x1c33587c287cb 0x118c2ca40078f9e 0x1c762a3857a8993) (w 0x14623ccc6830ccd 0x13942ca47b98862 0x11d42be47bb8932 0x1f0446087ca8f7b))) (q (q (w 0x1f023e3c5db0ba2 0x1c3e281b31796 0x1f1408584d50f8e 0x1f0c33487c9000e) (w 0x42c09141b38cd6 0x1f262e889e88f8f 0x23023e5c2fd1459 0x119413e4983820a)) (q (w 0x2f52516c64b0ca6 0x138c3e187c11702 0x1c3e281b309ba 0x18543148b8a800f) (w 0x1f0614489208367 0x164a221c52d0885 0x1f3a3e1c1a5093e 0xc9447c4007800e)))) (q (q (q (w 0x12ec33780308f8b 0x1ce23e7c1630063 0xe342154739871a 0xe361c685988857) (w 0x260a2ccc6b1179d 0x1afc3e2498389c6 0x20a627588288f8b 0x2a2a505c6b71415)) (q (w 0x17445404a8b8ba2 0x20ee275883a9503 0x299a0f4c5eb03d1 0x61c51e4b818ba2) (w 0x232e27188ca947b 0x263a188c6b90621 0x664580498f8d02 0x2cee33d8b3a9603))) (q (q (w 0x2632461c67f1185 0x10c454a498d883e 0x2ed60858bb8952b 0x2b1620380351589) (w 0x2ee62ec85dd1101 0x24cc5b88a250965 0xfcc23d847700c2 0x289600380e107e2)) (q (w 0x2f2e284850f082d 0x2f4e2cb81bd0b49 0x2eb425b4bd58ba2 0x10452489330d06) (w 0xfcc2198243003a 0x16842d287c907e2 0x1c33c85d10b2e 0x25343e58808803b))))))) (q (q (q (q (q (q (w 0x2c52219c5db104a 0x1acc3534b15800e 0x2ce635b8b38975b 0x2f2a5ebc5310f3d) (w 0x1c4a684b716e2 0x2f6e1e085b697b3 0x22145444bdd8b2e 0x159427087c29513)) (q (w 0x4bc0ba82f28f87 0x7ac10b412f8d0e 0x4143b84bdf80e2 0x17743f54be18212) (w 0x4400580f897c7 0x1b1c37380e297cb 0x8e40e44be7800e 0x414074812297d3))) (q (q (w 0x139c0d3812897d7 0x2fbe13f821097db 0x2fc62a7854910e5 0x165c43b4bf38af6) (w 0x6140c4877897eb 0x1684121860a97ef 0x1e125fcc6610b4a 0x1e4c009800f002a)) (q (w 0x1326264858e97f7 0xf3a4c9c3d71325 0x10c42bd4bfd8e6a 0x1c4ab4bff8afa) (w 0xdde003837692af 0x24d241cc0071071 0x1c4fd4935800e 0x1b1e00386c693f7)))) (q (q (q (w 0x1b2a004c0070011 0x1c49946cb800e 0x1b5600386d49267 0x1b4a366c0070d99) (w 0x1c38546d3800e 0x1c36003870c8e17 0x89a384c0070e11 0x1c2554227800e)) (q (w 0x28fe0038a3e8957 0x2382555c0071555 0x1c55148e1800e 0x29560038a549547) (w 0x20d2539c00714e5 0x1c5b84835800e 0x196632c8960800f 0x1c44b0c1eb0431))) (q (q (w 0x300638a874c96e3 0xcec5c247b98f72 0x301627f856e9807 0x2382603c5e514f9) (w 0x2ffc604ca51052a 0x27c0be4c0b8afa 0x303e07f84c4981b 0x179e0f685e70b89)) (q (w 0x304643481bd0fb9 0x304e429847d0f29 0x182a60ac007082d 0x165c5e985a3086e) (w 0x9243264c17837a 0x1b1c36c4c1984a6 0x71c36986f89837 0x1c2438081e2983b))))) (q (q (q (q (w 0x30862ab8654983f 0x199c51f84f51761 0x2ec62a38654947f 0x1dda39fc6670e7e) (w 0x21ec00a800f0026 0x184c24786489847 0x309e36a8416984b 0x194a614c10d09a5)) (q (w 0x30b624c8c2b8c1a 0x2bf2617c1bd059d 0xac10941b18362 0x19e44484afd8432) (w 0x13842ca4c318cee 0x95c0b14c33834e 0x256c2e34c3584b2 0xb340108c1c8b8f))) (q (q (w 0xeec2604c1d8596 0x10aa61bc6770aae 0x30e61e083c3000e 0x30ee114822f0659) (w 0x249a61ec1c10595 0x3245f34c3f89c6 0x310633f890897cf 0x12ea621c395184d)) (q (w 0x31161d780f509d2 0xebc25d80290805 0x1ecc06f84b8988f 0x1945604c498a62) (w 0x6f42ed8289040e 0x312e0f685cc9583 0x2b04626c2b30fcd 0x29f4457886e9583)))) (q (q (q (w 0x314630285ed189f 0x31443f381bd12a5 0x33c04a815898a3 0x4a409187230102) (w 0x37c3d989b7161e 0x25620f822d01a6 0xdc4628850711a5 0xda45608851012a)) (q (w 0x19a444a40cf86de 0x33e067888502b3 0x19242f18a351511 0x2fec250847d00ca) (w 0x180c30287e7056e 0x107c2128c2306e2 0x2262469c8510852 0xacc4694a358692))) (q (q (w 0x2b062f08c4c91a7 0x2252469c85111a6 0x2c3e30185070d26 0x314444285e5189d) (w 0x33c4698095161e 0xda41b8836f0c0a 0x33e02b83e0812b 0x21842f2c66b1129)) (q (w 0x221204ac095189b 0xff42e14c4f8cde 0x173c56088510c92 0x22121fec6030c0a) (w 0x6d40de8ac18b56 0x170c0ee83f90402 0xfe630186050b8a 0x283a628c7e70bd2)))))) (q (q (q (q (q (w 0xa2462886050bda 0x2561b8809507fa 0x2a2446983991891 0x19ac334850710c2) (w 0x10a4212841f0d26 0x21441b483710c06 0x6f41034095812a 0x2252469ca8907fb)) (q (w 0x1742e14095812a 0x2252624c6050b8a 0x314e4008c518cda 0x1cc41e74095812a) (w 0x42c16f4c558e76 0x10942b68abc98af 0x4245e64c598852 0x225433488d298b7))) (q (q (w 0x1764083812700be 0x234e2148425083e 0x1f9c0388107024d 0x22341b7828911a6) (w 0x234e6288801012a 0x4a262ec10305bd 0x3172066c127019a 0x234c39182b303ea)) (q (w 0x1c8a469c0950462 0x214262ec103020e 0x3d4094807b114e 0x26fc07d89d110c2) (w 0x42c44c886f0ab6 0x26fc04a888d0692 0x30521b7c36f11a6 0x31644a08c410796)))) (q (q (q (w 0x12cc44f8a89073e 0x17e445788950cd2 0x128c25e8331106e 0x107c2128c23161e) (w 0x2e8c44c48d38852 0x13ac42883c10692 0x218433c84a311a6 0xadc4a84ba38bca)) (q (w 0x180c212841f0c0a 0x2e8c55484e109c6 0xdc42148425083e 0x200404a888d06d2) (w 0x21ba4a8c36f18a2 0x218427584e311a6 0x5642fb48d38bca 0xdc4159888d11a6))) (q (q (w 0x3144400809506d2 0x15fa04ac95106de 0x1afc44a436f8a22 0x25462a7857691a7) (w 0x1c8a5d1c3930971 0x42c16e4c1581d6 0x3186085812698bf 0x26ce16d89b305b9)) (q (w 0x318e2d680951369 0x318a5f6c0f517d9 0x15b43574c638566 0x319e07a812898cb) (w 0x2ff2634c1a90b29 0x1941fe4bfd8daa 0x17a42f188511512 0x10a4212841f0b9e))))) (q (q (q (q (w 0x31ae08182dc9513 0x2262636c4e910c1 0x130c29e855b0d5e 0x31c6076811e98df) (w 0x81262ecc5d05b9 0x214415b8bfb00ca 0x10a4212841f0512 0x7b42e787e703ba)) (q (w 0x318c446809505b6 0x107e631888d0bd2 0x107c2e183b918dd 0xb7407d810b10de) (w 0x318c44680950c0a 0x107e0c1892e812b 0x2fee08280eb0249 0x128c631c67310c1))) (q (q (w 0x192435e889498df 0xae43028603093e 0x31ce118822d012a 0x2b0263ac6050b85) (w 0x2b0630183930732 0x12dc06c866d1001 0x11dc20b89330daa 0x2b041f8847b1452)) (q (w 0x18c0da84dd10c2 0x1784102820100c2 0x20dc2fc83d710a2 0x25046364c778772) (w 0xee4212886f07c2 0x21840da8ac098db 0x11d426e820107e2 0x214436285e10c92)))) (q (q (q (w 0x226463683d718ee 0x21ec3f382890c06 0x7741dc809518e6 0x2b0630285c51892) (w 0x1abc636c33116c9 0x109430283e10996 0x31de04a88190512 0xfe4637cc6f1001)) (q (w 0x218433788850bba 0x21bc33d84c10946 0x21bc2a4860514fa 0x31245608c7714fa) (w 0x21ec3f382890c0a 0x24c21fcc3b918e6 0x31cc43d8ac18512 0x31de44c80951032))) (q (q (w 0x177410081bd18dd 0x128c430866f110a 0xee433d85490982 0x31be30285c503ba) (w 0x48407680e70721 0x166444a4c79832e 0x1ecc0c883650662 0x81402f810b18f2)) (q (w 0x21bc1eb88510bc2 0x171462481dd18de 0x21ec63a83f918ee 0x2064144860518e6) (w 0x25411682b90fce 0xfe62e082b98462 0x20043d983291129 0x12cc5ec80d7161e))))))))) (q (q (q (q (q (q (q (q (w 0x105c49986d5096e 0x184031847b08ee 0xe641f983f11452 0x138443d84dd10c2) (w 0x20dc2fc83b907f2 0x214432285cf0fce 0xae42f188850bd2 0xbf45878a188653)) (q (w 0xcc4430835f0732 0x6f440082dd0ce6 0x2064144810b0402 0x17340ee8885012a) (w 0x17a442886050652 0xae42e786450bc6 0x318c40043298fce 0x81c1f981bd0732))) (q (q (w 0x309a1fcc8850fce 0x32421884f108a6 0x12cc26084c707e2 0x17e42518399096e) (w 0xfe40318c4d106e 0x10941dc83e10076 0x221442887e70512 0x6f462943f990de)) (q (w 0xfe42e681dd0402 0x1814194886f0cf6 0x17a42e787e70512 0xae615c85e3110a) (w 0x181450743298bd6 0xae615c832907f3 0x3052194c6051895 0xc1461e45c181ea)))) (q (q (q (w 0x283e16484b88c8b 0x25440c818b08bd 0x292250cc2b9111a 0x30f62528c15906e) (w 0x30f450c86bd10f5 0x12e4283843b0d26 0x16942d082c9096e 0x165c2e886790c06)) (q (w 0xc1417e82b9111a 0x20642f28861112a 0x1af43494a19812a 0x31263018c3d8a62) (w 0x28ac1dc83770b6d 0x1e4c44c84010326 0x1a4c15a86b10c8e 0x206433c88370c06))) (q (q (w 0x22342cb85d1012a 0x21441cf83930572 0x11d449d46478732 0x181415a86490f26) (w 0x1a2c04a88190c06 0x21ec27186470a0e 0x28641cc88511892 0x17943d9889510c2)) (q (w 0xbf4183830505fe 0x56444280951032 0x18142b286ae8c8f 0x1a2c19d88988d17) (w 0xd9c198818b10f6 0x2064144864706be 0xcec40c4647812a 0x1adc354468b812a))))) (q (q (q (q (w 0x1814198868b1132 0x1ecc61e88949277 0x24ec1af82fd060e 0x25440c82890c06) (w 0x20641448b649277 0x286649d887b012a 0xcc43458c651131 0x1814323893b1432)) (q (w 0x1b52323c429084a 0x286620b868b81fa 0x168a61ec6711109 0x313a624c23f048a) (w 0x18143c14c4b8ba2 0xbfc182870c8f07 0x3196040840898c7 0x31be15d82bd1269))) (q (q (w 0x2f4a632c4e318c9 0x6ec1034c738732 0x20641448c6c98eb 0x42c2b64c6d812a) (w 0x1abc16c8429084a 0x15b6302857318da 0x1a2636c6b70c91 0xcc43544c1b9836)) (q (w 0x3ec5b64c778c0a 0x2db625189d1096a 0x21ec336893b1001 0x4822b6c8950ada) (w 0xb6a49dc4d515de 0x254119823106a2 0x24d410040958ada 0x2bbe0c383668adb)))) (q (q (q (w 0x262263dc05d155d 0x1741f14c7d8cb6 0x1f9c107864680bb 0x2540ee8289127e) (w 0x22340ac88850ba2 0x1eca04acc530572 0x1b4c38141598a62 0xae62a38576841f)) (q (w 0x259a323c0f10245 0x77454549678c0a 0x3206198890898ff 0x320e2a5861f0d2d) (w 0x1d6a642c3991219 0xa441034c87844e 0xe842d24c898372 0xf2c3e44c8b837e))) (q (q (w 0x842d24c8d83c2 0x59e0b384fc991f 0x1a4a63bc6b318ed 0x16c1f04c9185fa) (w 0xf8635d896680b7 0xbca4b3c6051759 0x143c2bf4c938576 0xce419a870a992b)) (q (w 0x32660c68360992f 0x19a418389231109 0x248e06980ed0f66 0x2a241fa83c11119) (w 0x21443c9829700ca 0x193c23a8499093e 0x180c30286bd0c96 0x16d400e4c9b812a)))))) (q (q (q (q (q (w 0x30dc1cc8bdb12e6 0x2144251888d0b2e 0x126443085eb110a 0x193c33587e70be2) (w 0x181435e8c9b0c96 0x25441b86030bf2 0x225433b8c511002 0x17da00ec87b1032)) (q (w 0x1f9c14b8a890cd2 0x138457881269513 0xcb43494c9d8216 0x17ac64e819b0b12) (w 0x126424f87931512 0x8b435e864b0c9e 0x25430182330c0a 0x21bc62888011032))) (q (q (w 0x7643d8895003a 0x105a119c02d0975 0x1a8436a832d88b6 0x197c01284350a1a) (w 0xb3416984b50982 0x274448680ff01fa 0x20dc2fc855b0946 0x2142350c0df0cee)) (q (w 0x221461983ff190a 0x3e44ca86690d22 0x42c09389bf0246 0x37c350886f09c2) (w 0xe0c19887b305fa 0x200404a83811242 0x19ac43081a718a2 0x21ec00e88950d82)))) (q (q (q (w 0x2af42c0864e803b 0x25430186050d6e 0x5b41b043ff9132 0x741ff458182ee) (w 0x56434943ff90f6 0x56630182fd060e 0x21440428987024d 0x1f9c194888d0782)) (q (w 0x13041dc81591936 0x21844e884a301f6 0x31dc4b3866b0a7a 0x193a0acc67b0d66) (w 0x56444a4329893e 0x226443d88011032 0xf841ff8c51003a 0x56600e889910f6))) (q (q (w 0x56443786b70f05 0x7643d801d1132 0x17840accbc510a1 0x21ec04a86030c0a) (w 0x5621f0c01d0b9e 0x25430186050bae 0x56600e85cf10f6 0x1f9c0ac83f91119)) (q (w 0x7600e85cf07c2 0x12742be81930f25 0x1e4a0acc01d08ea 0x2c221f0c57d08fa) (w 0xe6441243ff81de 0x1e0e32d85b88d43 0x2ffc22ac45511c1 0x195462083051482))))) (q (q (q (q (w 0x300c498818b163a 0x20dc2fc8a770676 0x7444c85470cf6 0xfd243dcc511002) (w 0x2c643d943f580ca 0x1afc327892108ea 0x2543018605112a 0x206400e88990a8e)) (q (w 0x1ac444a487b90f6 0x1a5425e8c5912cf 0x21ee00e857310f6 0x16e24c3c07918e1) (w 0x72544c26704da 0x2a641004b19970a 0x2f1607a8124970b 0x206444c8c030039))) (q (q (w 0x30cc4b386a89867 0x2062619c3310c0a 0x21ba58ccc331632 0x1e4a619c87b18be) (w 0x5fc00e8c3f0312 0x31661988c329883 0x214403f8b930f25 0x740bf8c41023e)) (q (w 0x138c5a74c4181a6 0x1e4c0d18b5a969f 0x15f45a7885108fa 0x2d6e069801d1882) (w 0x5fc0cc89650f65 0x19a44424c41803a 0x196416581bd18e3 0x30cc1a48899112a)))) (q (q (q (w 0x20043f38c591632 0x28d416e4c3398a2 0x31044304a358cb2 0x138c0428a57024e) (w 0x7b402e84d694af 0x2e4c3c9807f0422 0xd242b78a5710a2 0x254214842505ba)) (q (w 0xb440da801d0ae6 0x21ec4378a3516b6 0x30cc628880118b2 0x21ec437810b1632) (w 0x64c61f879285a3 0x2ac251ac01d02fe 0x1cf44a24b1989c6 0x2214619c1bd0732))) (q (q (w 0x1c8c58c88510cd2 0x2184069892301ce 0x117c60a49238fce 0x6f433c85971702) (w 0x19a45df8885111a 0x28d42bd8bff0a12 0x2254182887b10de 0x7416885e510c2)) (q (w 0xa2c5394b1998a6 0xee42e681dd0402 0x1cf42598a250a1e 0x25142d3888d0cc2) (w 0x18140de839918e6 0x221400e88370bf2 0x225417f83050cd2 0x314c16885e510c2))))))) (q (q (q (q (q (q (w 0x248c58c4a258fce 0x1ecc44a887b10de 0x314c16885e5060e 0x42c51288510fce) (w 0x248e40c887b10de 0x3b407387cd0e45 0xc1c3d9887b10de 0x11e447047cd9032)) (q (w 0x14243c98a25947a 0x15ec2be8bff032e 0x138c0428a350242 0x17e600e88370bf2) (w 0x62c3518b0f0af5 0xb7c4ba83e31542 0x181439180d11222 0x7440c84250462))) (q (q (w 0x17c40ed423198ba 0x7ac5b88211106f 0x254116823100e2 0x65c1f0422d8582) (w 0x47a118c01d02fe 0x2144118822d00f2 0x21ec43787cd0bf2 0x1ecc17f830505fa)) (q (w 0xb442f28861060e 0x42c491881918a6 0xe0a116c87b10de 0xbf404a8c4111a6) (w 0x15ba118c22d05a2 0x109457c82d90692 0x137400e85730852 0x2ed40bf8ab687c3)))) (q (q (q (w 0x135463d85c10246 0x8b426e801d07c2 0x21ec437823110c2 0x8c643d886f0216) (w 0x12dc428839918e1 0x15bc4518a57112a 0xde419883491132 0x10a42128b5b1882)) (q (w 0x21ec4378573012a 0x8b411882d105fa 0x664323422d803a 0x42c1168c4c8463) (w 0x22fa116c87b10de 0x259c55e42d18732 0x8b429e854f1132 0x64c5af422d803a))) (q (q (w 0x2d2c332894287c3 0x21bc2a48158884b 0x2234428864d14fa 0x18143f385d90bc2) (w 0x8b42e780950c06 0x2d3c4374159803a 0x1c8c3d9854901ce 0x7540c984250afa)) (q (w 0x11d424e821b0f26 0x21443268801010a 0x17442eb8885187a 0x18141fc8b71111a) (w 0x8b42e780950c06 0x1b320acc159003a 0x234c325442981c2 0x173c04a86030c0a))))) (q (q (q (q (w 0x2560ac8819045a 0x19ec04a80fb15f5 0x21ba00ec01d0946 0x7604a801d0216) (w 0x7443085dd189d 0xfe43f34095845a 0x2184625888d012a 0x7611685cf003a)) (q (w 0xf3c021804d0409 0xd9c1848c96812b 0x13040258be682b3 0xed4251867b13a2) (w 0x6c0df8206845b 0xfe60128206837f 0x30822e0c6b30d55 0xe9449b872b192e))) (q (q (w 0xb941af45e5870e 0x13f22fcc2bf05d6 0x29ec25942ef85de 0x1b443334603873e) (w 0x221a112c601044a 0x116c31346058cda 0x2e040fc899f0f92 0x29943b0876b14a6)) (q (w 0x1b4627a86668c8f 0x267c10081b906ed 0x1c543a685168e47 0x1ece20985168f27) (w 0x8923e6cbab0981 0x142439d47e78bfe 0x13045ff857b08a2 0x2006251867b0afa)))) (q (q (q (w 0x20665e58a950afd 0x105c428c39f0965 0x2d02430c6d51796 0xbbc15f486f863e) (w 0xbac15f42ef8cbe 0x81c12f81e485d7 0x134101487b8406 0x81410e81e4910b)) (q (w 0x223643d8be90392 0x199a44ac70510f5 0x1be444648998d12 0x22fe36586d30dfe) (w 0x234e00f83ed1629 0x29dc551815906c9 0x248e18382d282b3 0x16d432a4967837a))) (q (q (w 0x28d600a87d692eb 0x75a20ac4150a2d 0x7041694a578492 0x13d41964a7b860a) (w 0xcb664b88df0caa 0x19b440d4a7d8da6 0x262455bc7ed1543 0xcc46104abd89ea)) (q (w 0x130457dc45b05ba 0x1b5420b84a30cf6 0x12c07d83b501fa 0xe84251867b0982) (w 0x7940dc8200961f 0x29dc381832d1546 0x1c0e35e8b0a865b 0x2af44e88435161d)))))) (q (q (q (q (q (w 0x2af625184b7096a 0x1b4c36a86470bf1 0x17e62cb86670196 0x874133830f06bd) (w 0xa5c10081e50442 0x1b7c2ce887b00d2 0x1cd433387190e0a 0x2ff41e780cb0e5e)) (q (w 0xc3e02583b50bf2 0x2a8421a867b0982 0x2e240078a34879f 0x66c26485951356) (w 0x20143ce84eb0d66 0xf3c3fc89551006 0x104c27784f50a1a 0x166c28389d10946))) (q (q (w 0xf3e00e83990742 0x267a2fcc3b51431 0x29343138b8103f2 0x12d421a85f88e33) (w 0x128c25b83a10096 0x279e00e89e68bf3 0x28d62f484990801 0x4ac0a38aa306b9)) (q (w 0x1d2c28b818302fa 0xb7436986c70662 0x3ec1da8aa101fa 0x19ec260804b086a) (w 0xf3c1d089d10946 0x12dc1e785f908ba 0x13044e88abd096a 0x21f20a3c4a30cf6)))) (q (q (q (w 0x28d43fe45f98cda 0x13ac50c83b9078e 0xed40a387f912aa 0x130402584350726) (w 0xe842cd89d10cf6 0x12d425b8abd079e 0x1cc3b741478946 0x2b9c091812701d2)) (q (w 0x69c33689f709d6 0x274407d85f9079f 0x23fc3814a198b36 0x28643fc89551006) (w 0x76250cc3530b36 0x51a18ec0ef063a 0x12dc25a85071432 0x2411241478946))) (q (q (w 0x18042ff86670196 0x12dc1da83a1028e 0x128c33d84c10096 0x1c04446414793a2) (w 0x896383873b0dee 0x286610085b503c9 0x29361da80fd1629 0x10ac37b87051119)) (q (w 0x77416f488d871a 0x944de8202957b 0x10d452649bd803e 0x13d41124a4d8096) (w 0x22fc065888d0cce 0xeec1f683c1044b 0x10d41da84a3149a 0x19a43fd488d8096))))) (q (q (q (q (w 0x10aa587c803149b 0x10ae10185b3112a 0x13044e889bd1119 0x309a446c4a30cf6) (w 0x12da44ac39b0776 0x51c25184b5111a 0x26f63348892911b 0x51c4468b199106)) (q (w 0x223636a8a7c828f 0x116c2be83591841 0x29dc14588e108a2 0xf1c0ef88e094fb) (w 0x20ce41987089683 0x315422d8c210672 0x322453e82051682 0x13040258aa114ee))) (q (q (w 0x14244e884a30cf6 0x29f61488a7c96b7 0x1b7c6248b9d00d1 0xf1c3918bcb1682) (w 0x14241da867b0b2e 0x1b7c36e832c8e47 0x30840c9833900d2 0x3154228845b0afa)) (q (w 0x2a8453b8a7d0e46 0x128c33d84c10096 0xed45ad850913a2 0x1ff42f485c8865b) (w 0x322410281dd1682 0x19ec26083b9086a 0x2a3c3bf46dd94ee 0x1ff4228857d0326)))) (q (q (q (w 0x1b7402f872318aa 0x1fb44aa8a7714fa 0x10d41c983b5065a 0x19ec260804b0772) (w 0x166c28489d10946 0x1c62196c3990742 0xa2c39b8c550ed2 0x1b7e2288b1c8dbb)) (q (w 0x1c661da867b0dba 0xc3c34482e9105d 0xc3e36f83b50e6e 0x12c33d8aa10e32) (w 0x1c6617486668d13 0x19ec26084350d11 0x144428489d10946 0x1a2619683990742))) (q (q (w 0x20424e8a8d0ff9 0xa5c36e877f113e 0xc3a36ec3b90cf6 0x1fb44aa86dd0cf6) (w 0xe841cc832d0d12 0x10d41c983b50b36 0x128c33d84c10096 0xc3e288850913a2)) (q (w 0xe6c1dd83ed0449 0x12c21a84a3113a 0xcb600f83f8844b 0xfe640986691035) (w 0x2c7410382970901 0x24dc3a1801f004a 0x142421a83b50e0e 0x8941fc86df0d13)))))))) (q (q (q (q (q (q (q (w 0x19ec26083b5061e 0x2f2a112c9d10946 0x3ec57d804b0d16 0x19ec1da84a30982) (w 0x66418e430f93a2 0x1b7633687b4863b 0x27ac402431d863a 0x166c1d0830f063a)) (q (w 0x14444e8850701f6 0x19c418e430f844a 0x2c3c28887238a0e 0x224a112c225061e) (w 0x1d0e3ff830f8cda 0x12d425b8147044a 0xc7455041478946 0xc760f985c8844b))) (q (q (w 0xb741a183470469 0x1454613482f803a 0x81a53ec0dd0a1a 0x25d2546c01b0042) (w 0x1c24380887b0676 0x2a34101828b0522 0x25d6025801b0042 0x6c0108abd0405)) (q (w 0x274407d822d151f 0x81405a806895f7 0xcdc19981e51546 0x11741dd83c702fa) (w 0x1bfc3f38a7d08a2 0x1b2c36980090db6 0x3740a5814d028a 0x12c06483b515f6)))) (q (q (q (w 0x2744251867b0982 0x18042ff866696b7 0x51c5ad8aa09713 0x1c8e1608723173b) (w 0x48c1dd84eb10a5 0x21f444981a714fa 0x130402587230cda 0x27445ce80fb0192)) (q (w 0x34c1da84a30cf6 0x562391c2c1028e 0x231c5b641598306 0x1304259805f07da) (w 0x105a5b6c4a30cf6 0x56440d4b9d872a 0x12c00486d30fce 0x2744251867b0982))) (q (q (w 0x8c5f3866d076a 0x51c06487230966 0x130402583b50582 0x2ed64e884a30cf6) (w 0x214a146c28d0e11 0x27da60ac87b0782 0x69c09184eb0ce2 0x128c259887d01f6)) (q (w 0x34c5da866d13a2 0x1c8e39182c1028e 0x2ed60db830505a5 0xb4c10383550cb1) (w 0x30f600f8025059e 0xc14100826b0e11 0xcec1af86550592 0x36436686d31546))))) (q (q (q (q (w 0x2232620c3b501c2 0x12dc5da8435187a 0x2f9c3698158911b 0x32402583b512ea) (w 0x51c3ff87ed14ee 0x128c33d84c10e46 0x8ec169415993a2 0x1a1419e4975836e)) (q (w 0x25d45208708867b 0x116c3418416987b 0x234a625c6550d36 0xb4c10386631892) (w 0xcfc38481b7059e 0x10d419e8c3d1896 0x1b5436684b5096e 0x128c33d84c10096))) (q (q (w 0x29d461ec3b513a2 0x1c346254c4d8cf6 0x1e4a627c28b06aa 0x237c32a868308b6) (w 0xf040f2820498a3 0x1cac38083a507da 0x314419c8c970e12 0x313e53b8b4b189e)) (q (w 0x31364e880fd1899 0x204c629c2fd174d 0xe8444682d31022 0x141c62680030376) (w 0x12c1da84b5096e 0x29d44e884a30982 0xc645d34c4d8cf6 0x6dc409870904ba)))) (q (q (q (w 0x2e9e00e8531037a 0x169c41282450619 0xb2c19f865898b3 0x317638d830d0e12) (w 0x127c35e860d0c9d 0x286414482930f02 0xb2a50cc21d0c3a 0x286434b865f18a6)) (q (w 0x2e9c62c881318ba 0x130402584b1067a 0x19ec53a89d10946 0x37c3cf85310e36) (w 0xf04381880a9433 0x2db419e8ba710f6 0x1e7c48285311432 0x274425184c10096))) (q (q (w 0x286606f867b14ea 0x28645d3ca771881 0x1b2c37f86cd14ea 0x19ec260804b01b2) (w 0x313407089d10946 0x30e43cc4a19876a 0x128c1cc8395112a 0x2e9c408479981b2)) (q (w 0x56453a8c4d1432 0x128c33d84c10096 0xe6445f415993a2 0x1f0454648bf8046) (w 0x12cc53e822d0f3a 0x1fcc1dd83c1117e 0x48c08f84eb00be 0x130402580fb076a)))))) (q (q (q (q (q (w 0x34c3ff84a30cf6 0x1f0636089d10192 0x13ac24c85ef0801 0x1fe447f87c08803) (w 0x5641a98723028e 0x2866122860a8f83 0x2e9e0de87a305a6 0x69c4e0c01d1381)) (q (w 0x314e07e8c3c989b 0x1f2c4124c5d93a2 0x2ba23e5c4b31012 0x31de0d38c71803a) (w 0x32161f683c110f5 0x10ca644c0b51835 0x31dc0ac44338732 0xb3c15e8c3c9937))) (q (q (w 0x128c25b81bd0742 0x27440dd8c52993b 0x279432c4c5390f2 0xb3c15e88d30406) (w 0x3ec1da8c9d18a6 0x274433d84c10096 0x12d425b843510f2 0x241457449e58946)) (q (w 0xd4c4f280df0f56 0x5643e08c9b003a 0x564391880282b3 0x12c627881a8e47) (w 0x12dc21a89d10982 0x19ec53a84a3096a 0x6dc61e82bd059a 0x29d41da81bb037a)))) (q (q (q (w 0x223440d47c18cf6 0x29d43e082cf057a 0x19ec260804b076a 0x1f0625184b513a2) (w 0x21ec5a0850d0619 0x1c2411387010e2e 0xaec38bc25f12ea 0xb3c1698203040e)) (q (w 0x130402581bb003e 0x12dc21a89d10cf6 0x31744f2c4a3096a 0x224c1da87c106a6) (w 0xcf4620881a8f83 0x1cea574c04b1126 0xfdc33384310d06 0xeec3cc8c390966))) (q (q (w 0x47c275805f10a6 0x128c43e81a70246 0x38406c86cd01a6 0x3ec0de82c7076a) (w 0x1f04574804b1126 0x19ec25189d10982 0x13ac02f8c149883 0x21f40d38123023e)) (q (w 0x1b2c37f8ae91882 0x1f0406980e101b2 0x130402580fb076a 0x1c8c33d89d10946) (w 0x1c0443d415982b2 0x1c8e10187091682 0x19543e0c16b0af9 0x227c44e85b514a2))))) (q (q (q (q (w 0x312c22887c08b6b 0x1bfc38287130f83 0x1c8c14985b510f6 0x28a4520850f067a) (w 0x8454682030966 0x2f1c116801b0046 0x13040258a75076a 0x51c4e884a30cf6)) (q (w 0x227449b45b582b2 0xb8c34d4705913e 0x9ac32a4a518d0a 0x29041868205192e) (w 0x1cdc470871f07da 0x142453a8bcb18aa 0x6b2546ca510a1e 0x2a3422d83bb0bca))) (q (q (w 0xaf4166870514a2 0xed40dd81b7187a 0x250c4e884c10096 0x32742878509096e) (w 0x19ec53a84a3096a 0x22344f28c3c835b 0x12d40d682cf057a 0x13040258a75076a)) (q (w 0x6b64e884a30cf6 0x29d428787c11795 0x5ac2178c4a8bcb 0x12cc2bd85770f83) (w 0xed40d680070bca 0x19ec260804b14ea 0x5642da89d10946 0x22040d988a882b3)))) (q (q (q (w 0x19a400e88890f5a 0x6ce2f18aac835b 0x1c24551833706bd 0x13d433382bb0586) (w 0x2c541e088950e72 0x6ec0de86cd0da6 0x12c21a83b50946 0x321460d82068587)) (q (w 0x1c2437f8aa3147a 0xed436686cb0da6 0x13dc60645b58096 0xd6c39186e50826) (w 0x97c551829706aa 0x16d400f8203040e 0xb0c16782d30576 0x12c21a83b5176a))) (q (q (w 0x226c4f5881a8587 0x22542868a79035a 0x6ec0de8b150782 0x6b621a8507076a) (w 0x2c543d18c490c15 0x1b2c3b086ff190a 0x12d425b84350daa 0x128c33d84c10096)) (q (w 0xb3c33182d313a2 0x80c38b82068dcb 0xb4c15d86e5003e 0xed416181ad059e) (w 0x12d425b843501f6 0x128c33d84c10096 0xeec1d241ad93a2 0x1d2c3a687070e52))))))) (q (q (q (q (q (q (w 0x1ce2372c4350a2e 0x1c5e1dd83c10e6e 0x814034847f0169 0x1c5c39b889880d3) (w 0x3f40d6474b8776 0x1e8c58c41ad93a2 0x5640a381ad0bf6 0x306c0c3835c835b)) (q (w 0x2a8c3848205066e 0x22361da86d30d9a 0x16cc446833305e5 0x13dc3338c390e72) (w 0x36436984a309ea 0x6dc0de80e1076a 0x223244cc2c9058e 0x1322446c3b5126a))) (q (q (w 0x66c58544c98336 0xbfc27a874093cb 0x1052546c2cb0cce 0x23245ac44158822) (w 0x2e2a556c81d10fe 0x7447e4ae9803a 0xa325a0c2e111fb 0x2c0440b428d8526)) (q (w 0x7443c88970f62 0x21d429887ac96b3 0x2a8c123888c9717 0xed436982bb058a) (w 0x2f5e5eb8810982b 0x2db261ec1951819 0x1e7a170c2e10692 0x2e141a482e1120a)))) (q (q (q (w 0x77410389d101f6 0x306c10142e18402 0x1b34384828d04be 0x29840f24b6d876a) (w 0x21ea530c22105d2 0xcdc3844c419836 0x306c1024c4f8666 0x1c240be809b04d2)) (q (w 0x60c1ae83010286 0x314e1da86cd189e 0x51453e845d02f9 0xfb445f4c5d8296) (w 0x231c51a48bf8782 0x27ac408880b102a 0x7f41fb4c9b8726 0x313c28b835f0862))) (q (q (w 0x37c0db82c91132 0x12c41da80070ea2 0xd7c19b81e4993b 0xaec1628aa30402) (w 0x128c64e8a8d193f 0x30e41e083b5000e 0xed40038751082a 0x1e0c1794a8d81be)) (q (w 0x5945fe8c9d8c4e 0x10340fc828b1546 0x313c28b835f06c2 0x6dc16382c91132) (w 0x32407086d30d9a 0x1c3a884150ed6 0x226606f804b076a 0xd9a3d9c40d0f65))))) (q (q (q (q (w 0x16cc0c38667058a 0xed410382011836 0x313c17f8c929943 0x13dc65082911546) (w 0xed436986cd09ea 0xbfc551856c9927 0x10ec60a82cb060a 0x1b4c6498517087a)) (q (w 0xed43d98bfd082a 0x19ec2518a8d1132 0x1d4436986cd01be 0x38436586ff000e) (w 0x10561da80c90096 0x209453883050c15 0x12c420a81bd1012 0xed402580070ec2))) (q (q (w 0x1a1c551835e882b 0x2e243338895189e 0x32140db82c70592 0x1b342518c39072a) (w 0x38436586ff0da6 0x7e40b28c9c8adb 0x22341af83610442 0x6dc16382c9189e)) (q (w 0x22361da80c90d9a 0x16d618282ff0b69 0x2ff44468c150596 0x103420884370872) (w 0x324070856d162a 0x12c1da80070ed6 0x327c5518ca08823 0x16d4165865f0576)))) (q (q (q (w 0x10440de894d14ba 0x19ec25184150966 0x38436586ff0da6 0x10461da80c90096) (w 0x10c41fb80651879 0xbc428b822105da 0x10563a884f50e82 0x9a6133826902f9)) (q (w 0x804131826102f9 0xd04606456d84d2 0x13dc09845b58ada 0x21ec03281950b6a) (w 0x105433382bb058e 0x13041dd83c11872 0x1b8c39080070946 0x1bfc36686f50dda))) (q (q (w 0x37c1da80e10d96 0x5ac13844158962 0x81460d809b00d2 0x22361da86cb0db6) (w 0x98c130819502f9 0x1c244468263851a 0x1b3437080890dea 0x2c414c488d876a)) (q (w 0x1a40fe847f1133 0x88409782f302d6 0x199c2d985b1111a 0x145c04484f509ee) (w 0x1b6c366870f0dc2 0x12c3d98bfd0d96 0x5ac05a4069876a 0x81460d809b04e2)))))) (q (q (q (q (q (w 0x199c2d88263076a 0x1d0449a87090262 0x12c36686f50dda 0x3224102409b876a) (w 0x16cc0b88165025f 0x12c1da866705e6 0x6540b480b284e3 0x5f405c809e8167)) (q (w 0xbc42dc81fb0166 0x1bd437182710cb6 0xed40258bfd0d9a 0x16cc102409f8442) (w 0xbb405a86671836 0x189c04f816b02ea 0x8841da804b17fa 0x88431385b8813f))) (q (q (w 0x5ac0b282f28173 0x5d40b882f282cb 0x196c14c81650162 0x27c0fc81fd0172) (w 0x10c404dc09b0442 0xb24034840f087a 0x1dac3a481b7058e 0x1ecc5fe86cd0e1e)) (q (w 0x3241da804b0ea2 0x24d45b6820080d3 0x1824123409f876a 0x2c2055c0ab0163) (w 0x306c055817d014a 0x16d2052c3b5040e 0x294055c28d032a 0xb1404f821d0682)))) (q (q (q (w 0x1bd437187210576 0xed45fe8b590d9a 0xa34171817c814b 0x306c10080ad014e) (w 0xb2c333842b0b66 0x145c27a84f7014a 0x1ecc5fe8b590d9a 0x2ac12340a5876a)) (q (w 0xaec1628131013e 0x1bd437686e30e42 0x2ae5ac83b50d9a 0x8ec33385b30401) (w 0x5f2058c30d0e82 0x804056c0ad014e 0x199c21585b31836 0x2e617482e305ce))) (q (q (w 0x10ec05582cb0162 0x1a4052840f087a 0x1d843a887b317fa 0x12c06486cd0e36) (w 0x9a2034cb59076a 0x105403440a58166 0xed406480e1000e 0x19ec26084110096)) (q (w 0x1a606f89d10946 0x1c2413180a50409 0x22433384fb0d0e 0x321444a81b7058e) (w 0xfb41f58c39072a 0x1bd437080df0946 0x38436586ff0d9a 0x2261da80c90096))))) (q (q (w 0x6dc16382c90135 0x2ff4366870f0ed6 0x26e06483b50096 0xed4366871b0161) (w 0x26c05582cb0172 0x10bc21b843917fa 0x22458a840d081e 0x38400380690966)) (w 0x2d641da80c90096 0x128c33d84c10822 0x34c0df13a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089819494550180372486),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(14,235),(24,8117540287063126081677),(44,13825794191),(45,963883583378350231),(46,1035941177416278183),(52,20937450551828230317085603551345188885),(73,544759511306622050728527675525),(74,807168341448865030987638505513),(79,144297005627689582487645614026992335765508),(86,3468267135974072524809),(102,118757994422408),(103,963883583378350217),(151,9500652770471098971102299419267629475015398834180),(154,999920078253432979),(159,544759510679549847462585974924),(163,415979288739577498482359214100),(172,50779570365235191695974441),(175,53331616145440),(179,36875705900513246224834593),(214,50778721769967956357619732),(215,990910679572062229),(216,9408979016953410076861),(217,140203236565190),(223,3837377657284981858309),(226,10773132750418941878276),(227,10773348923201055662084),(228,10773348927599370608644),(236,564567155771003225575670390932),(241,1324083581899038726),(242,1324114368627269638),(244,127005338443912),(247,1040442026653720711),(263,1328598175166021636),(273,6973648475517619568776),(274,8412706189046654173212),(275,1751958533056086060),(277,139650863194285),(278,28412966877247168575610884),(280,972894630453682326),(281,8117540287059636330629),(294,1153052362061512877),(313,1153027619224289430),(316,1148557008905445536),(318,1144045712428351662),(326,14610298719827592028177),(341,9445786914167584981137),(348,572010485164728400),(351,1819486138784964626),(353,723417223406369668183014028033684725027138429403621654546),(360,3837377677628765970468),(368,2843486586229936284675603076786231536368517148),(373,1819488887564034066),(375,1000283964893958988116212998162),(391,1482859),(392,1148546560793419936),(393,1053948428361777309),(395,1053946228801650845),(396,1139539361270186141),(398,127558852591751),(403,382843355278901268),(404,9445804952208077619345),(406,468412297619251205),(407,1135012671898681519),(414,69826907979835),(418,1148546560793501868),(421,1153027619291521184),(439,436895898468089885),(443,314470321470415540720478142508),(450,80273342496835),(454,213861857525859),(455,108311694327940),(456,109411205955716),(465,11953868503918762827780),(466,11953940561512800755716),(467,11953940565911115702276),(473,1026932878649892996),(474,67),(475,1026937276964839556),(486,12027664488512367419431),(487,68917073622161276208324677),(488,12027736550504854511622),(496,436884902143926289),(497,1035941177416278150),(498,7969898756287098962068),(499,1035945575865442438),(506,3837283095438648746001),(508,12885721152),(510,3837377660034230853640),(511,554661822953434477520529629334),(512,1031448023216472260),(520,171519594839424938701577965736615701831701),(523,15053020595190753755202),(525,112709740839044),(527,69823350833181),(528,113809252466820),(530,436895897461628957),(531,120406322233476),(532,119989023840511190087385094),(533,257521754969624567618824372230),(537,633901768398830479986183807017),(545,77380587521266241387331744),(554,2251609936497483573855380341899308),(559,35667149065323536439697440),(597,982960057972650308992139182084),(609,51682885550102),(612,9445746396616225054877),(616,123709958054086),(636,52232909922324),(672,572010485097168925),(694,31435539509557940829028378),(704,52231164887063),(716,140204712976574),(735,9445795942258902958247),(736,1148557008301703358),(739,589330189420618157237992784041),(741,1148545463832068262),(754,67793203943233542471120168365641449495),(755,130857387729065),(764,15033868384),(769,3837377684775725842509),(770,15302303844),(773,200118431744044),(781,1135037413527748780),(786,1648378493358686254),(787,1648386740299874350),(795,1013428127551529110),(802,454899300049502253),(803,8275535114846930514124937401606185),(810,69826371108926),(812,69825297104947),(836,1182081069604079708228341035570928116667260969),(837,15089828501747421724676),(846,1148548762568237233),(847,9445881510651621875888),(848,31435797935129352399659049),(854,1153061705090981983),(867,1751936540138848260),(868,9297861628023502684180),(869,1769950938648330244),(870,1787965337157812228),(871,1153027620096827559),(872,4353873005292334759986),(873,1823994134176776196),(874,1842008532686258180),(875,3984965149814021595204),(878,12147982364),(879,436896997912928321),(882,144296340871766825958790567160883603275780),(884,3252501),(885,3252503),(888,3318043),(889,3350811),(893,3350821),(894,3186983),(896,3252519),(897,1139534415548457120),(898,1182079708474612026951274028812962803644645380),(899,14352044320389790793794),(900,1783483730447679532),(901,1819512527466643500),(902,1842030525603495980),(904,3350833),(905,14499618272979467206722),(906,14794766178158820032578),(907,2150183035919168982243682177048642),(908,4353872999243007352882),(910,572010485164728352),(911,3350845),(913,79328117625517378872391409611159713054468502150250502),(915,3252549),(916,3285317),(917,3318085),(920,3252551),(921,3318087),(923,14942340130748496445506),(924,222108194734179),(925,14610298737421724516418),(926,54429382639636),(927,544471395417747091019680315659323068334130),(928,1837537925454839866),(929,876596),(931,14942227534160608165904),(933,11510641282243914537676879303170476496439434756146),(935,3318109),(937,80273342496875),(938,756685010740740136),(939,1026900988382969956),(940,900800198816596040),(947,954843394345042004),(950,864771401797632064),(951,138548264091780),(952,1143994578694602878),(953,963850593599782998),(954,1035908187637710950),(955,1008886589873487968),(957,9445881511201511907504),(961,4538430527368699109414),(962,657604719426961424),(969,262472305979671133941301526556),(972,11601985134574935873124745452759142838905308618758),(976,140754602959055),(977,3984965149811403989012),(985,1567305453124837404),(988,2150165702038314504837535380291612),(989,9445746396616023679136),(990,114905475432480),(991,69521536667095274670841990),(992,555361926702991462843680771187019614527511),(993,1153061707440644241),(994,139101979811997),(995,118761685516436),(996,56631627399206),(997,5192923287630503966083896024932393),(998,6612357715470792687868834457649158),(999,544758907139040309621623595156),(1003,810728206269186100),(1011,14757926742553046450194),(1016,105563250786368),(1024,980480551227332701892322541600),(1028,3984965149812410720297),(1036,67792777977970753722514664202713972768),(1040,3837377668281373466660),(1042,3837377668281373466665),(1044,127008694149255),(1046,1134992872366907445),(1047,12953419926),(1048,125357748199465),(1049,32040297616812779986280454),(1050,2150098844208105591415719610859524),(1051,8596993480850920480900),(1052,2150098844208105591415721020260358),(1053,125909182521477),(1055,13221683332),(1057,292763116058705949),(1064,454914145604223053),(1072,144296507045541279525348927843585333706756),(1079,1139514621720789020),(1085,88859885123832280323784710),(1090,3837242545447534395399),(1098,144294679154210597108698960016868626284550),(1100,50512286591066231371096169223242743816),(1102,463922444504809545),(1103,463924093772251215),(1104,531476438915391510),(1105,69825297276990),(1106,1148536666665377990),(1107,463922444504735766),(1108,633902378470230612824957362326),(1109,66498963579883003948712076),(1110,51682885394454),(1111,50583374045204),(1112,1144045712428294318),(1113,130304208306228),(1114,4353927054535982620742),(1115,14295760960),(1116,9445746397716005191881),(1117,77077323035185857238147232),(1118,119303454769224),(1119,1159757182711809136869282310201778059092312070),(1120,1040450275608436886),(1121,572017632124526614),(1122,436895897662758932),(1123,977386678698704960),(1124,1144033610820223048),(1125,8634107674520226177159),(1126,1053948428160475305),(1127,8117540287063462060180),(1128,1153027620096778400),(1129,247610980067397176060280905734),(1130,977366887489404956),(1131,553999935549767716),(1132,1153060608197492924),(1133,139100301197364),(1134,16979230772),(1135,69827176415294),(1136,262470492037476332793191841836),(1137,11342626951),(1138,1153027620231151785),(1139,968384434159108228),(1140,846776247359185044),(1141,1228863),(1142,104464947265671),(1143,47834460618772),(1144,127558852591785),(1145,8560262140434176327816),(1146,1148546563343458440),(1147,1153060607593390268),(1148,1153060606586618013),(1149,104465350074518),(1150,17114325164),(1151,810736450055700532),(1152,954851638131720256),(1153,468430992873914404),(1154,88521222914112),(1155,1153060607592603709),(1156,572022030372397118),(1157,9445872507302470000816),(1158,382843355748802580),(1159,53330676514864),(1160,15503532182),(1161,633896030576569881606447734944),(1162,1044930232648499336),(1163,9445872504002324045993),(1164,9445804932963134414984),(1165,139648111247486),(1166,1044941227764793480),(1167,905329639316308104),(1168,1153060605781213341),(1169,292763115253374996),(1170,7969952819276588228756),(1171,7969898751338625532049),(1172,972888031169265809),(1173,972865490979455109),(1174,45633759518740),(1175,69823350833184),(1176,69825498456112),(1177,262468981064678267941168398340),(1178,2150190453584585897409895756611588),(1179,2150183033198643116711202311913476),(1180,572010484829143110),(1181,569517707998561919609278218388),(1182,69825498578976),(1183,3837377660034230853670),(1184,572010484829167686),(1185,436895898602479645),(1186,3726683695789549985833),(1187,1153050160420618397),(1188,8412616123095850721344),(1189,633901471222454571343560704204),(1190,454914145604223049),(1191,8412616103304641421340),(1192,69825498677328),(1193,414377898519330836),(1194,8412616116498780954676),(1195,2576168112700570624422407651729452),(1196,936835043887792261),(1197,8634116660276118233255),(1198,860257356004376686),(1199,66497856775238581375606917),(1200,1044931881915711623),(1201,436895898602676292),(1202,436900846605959197),(1203,3726535066004918345748),(1204,62870636653085369849487502),(1205,7674624745369370738828),(1206,1040437078246555688),(1207,436896998315434013),(1208,1134992874514653269),(1209,463926292795432998),(1210,238717721305751572),(1211,69825498677277),(1212,396186151126862854947030507588),(1213,9298023808193998979227),(1214,1013420428419661972),(1215,680108420758126662),(1216,292766963879641105),(1217,127008023060627),(1218,68010194893611054185111712),(1219,761196308493156485),(1220,69827176357953),(1221,9445804950009323200717),(1222,1148544912331448513),(1223,4058752127208035762198),(1224,8302007721203018006664),(1225,8523409192380991725769),(1226,118761685827731),(1227,1153061707440644286),(1228,140202833797313),(1229,106115557138606),(1230,68916151280401209981665300),(1231,4353927054535982620710),(1232,1630343),(1233,463918595878494230),(1234,35667149065321336745304102),(1235,126458334470312),(1236,9445786914166779674781),(1237,77380587521266241387438240),(1238,68915412937760300121620500),(1239,9445746397715736682656),(1240,9445746394417134690464),(1241,126456589303976),(1242,126456589328552),(1243,972888031169323141),(1244,139654889914463),(1245,1359895),(1246,1876075),(1247,118757994446981),(1248,140750441906336),(1249,35738289143837),(1250,69823350931488),(1251,553998283530739753),(1252,140203236270255),(1253,127558851878983),(1254,126457259827241),(1255,382851052867067933),(1256,51682885672982),(1257,92919471177863),(1258,127008962560166),(1259,3837283095438514528273),(1260,139654889398357),(1261,1958063),(1262,1433750),(1263,896281203341713490),(1264,1148541614534877334),(1265,11141300287),(1266,1153045214430568605),(1267,17114169494),(1268,468430992873930790),(1269,17114341526),(1270,8523409190730717511816),(1271,1139539361538744494),(1272,8302007721203017785480),(1273,140754602934335),(1274,8560081978854747472005),(1275,1135032463845400645),(1276,571992890360987677),(1277,17282012711237326575327518455906025508),(1278,8486403092793753395252),(1279,9445881513402145570985),(1280,14942340133497879494722),(1281,9371972920119111884869),(1282,8560262138231797121156),(1283,1144039663100477545),(1284,1026937276695650388),(1285,1148541614803321039),(1286,138553767559273),(1287,3394583752918373408805),(1288,17114652841),(1289,140203236565161),(1290,454896551270432809),(1291,743151119899574340),(1292,200118431744061),(1293,118210788769887),(1294,69825498677280),(1295,869298093987987519),(1296,53332421550112),(1297,140754602025055),(1298,17614238560735380151424584671998345233),(1299,810740302977540228),(1300,53332421550148),(1301,572010485097603104),(1302,77380624464302782478155950),(1303,495453140528414790),(1304,292760367078309917),(1305,981897982156210240),(1306,8523409190730717511876),(1307,1144034165945630846),(1308,1148557008100139198),(1309,69826908004411),(1310,4362461201),(1311,772466060362903636797883268888490312400651079656644067332),(1312,572022030170726447),(1313,752705931634138946563052240912),(1314,633896634412110201894426558526),(1315,17614238548355979832402798062946484240),(1316,4021795574921199894572),(1317,4021795576570601553969),(1318,139100301328436),(1319,3984965149810598518789),(1320,572022030170824763),(1321,200118431744049),(1322,25390246441303524251942918),(1323,810745250981388420),(1324,140204713033950),(1325,140754603008222),(1326,58830852235300),(1327,140204712902846),(1328,5963320607851264940434859317583878),(1329,4353900032388126400519),(1330,4353900032388327940143),(1331,486445941273698340),(1332,106115557138460),(1333,9445881511203122577584),(1334,486445941273698372),(1335,980480551227314684194674253890),(1336,468429892825489444),(1337,4021732513529488326700),(1338,69826908086366),(1339,69825297129531),(1340,17248010304),(1341,454899300049461268),(1342,2150165700526935801809428260470790),(1343,140203236450505),(1344,56631627014151),(1345,3837359659931050491912),(1346,436900846203305999),(1347,108312969494662),(1348,4353900032388126728239),(1349,60480052568102),(1351,675597121461854213),(1352,6124994642242853322846),(1353,1144030860094988372),(1354,468429892288651341),(1355,981901280825409620),(1356,12751912999),(1357,70730204196258027646017668),(1358,76471494859125663271723153),(1359,12064648055249806393410),(1360,12886384704),(1361,14905446628855839596585),(1362,571992890025566240),(1363,15571148975),(1364,981902380337037398),(1365,21103644601263457654040081686669410348),(1366,76772324235353085985751104),(1367,118761685827719),(1368,118761685852295),(1369,1153061708044681388),(1370,139654888955999),(1371,12885426228),(1372,128655813984433),(1373,436900845800652817),(1374,1228839),(1375,7822068058931142991945),(1376,97315302678593),(1377,70125667467949770584162437),(1378,574473094970082794893888102536),(1379,8560262142083443769477),(1380,574473094970082798742581878982),(1381,8818075149170713075750),(1382,999917878962102407),(1383,66498484090639526938181777),(1384,35667149065325183559393312),(1385,4353900032388126875727),(1386,4685936918815998386255),(1387,1148545463832068265),(1388,1148544913002537129),(1389,1148538315999994054),(1390,515044718053547161499015979150),(1391,436900846606229533),(1392,553999385324347465),(1393,77379554490087314904653984),(1394,1035950524204638342),(1395,972888032578633861),(1396,140754603065516),(1397,1148546563343655089),(1398,3837377677628094857224),(1399,35738154827793),(1400,69521536635570077278847113),(1401,9445777926760882086064),(1402,14496727175),(1403,554007631661555734),(1404,14899937495),(1405,257519941138236344348465922069),(1406,1044931881915957381),(1407,14497276102),(1408,1148546562941001885),(1409,1035950523265114246),(1410,8486475169636828758150),(1411,1004356048922083357),(1412,67707742059738821945376916),(1413,1153045214430568608),(1414,572010484694515741),(1415,12080414772),(1416,83019436843093),(1417,8560194582591139020881),(1418,247610980104290664207699984388),(1419,81919790997589),(1420,876644),(1421,7121298993149721706653),(1422,53332153073729),(1423,720662262109577349),(1424,463922444504834070),(1425,1153052362329686097),(1426,4021795574921199894565),(1427,3837377684775725768740),(1428,9445795942809799827632),(1429,454914145604149268),(1430,9445746397715736633504),(1431,972870438983278725),(1432,4685909891720541642781),(1433,53332488675357),(1434,9445746397716005183689),(1435,8117540287063193264261),(1436,9408852909568585629841),(1437,47834460635158),(1438,591805464962424588981524570308),(1439,1071984270166843593),(1440,140199276626070),(1441,1031427680908943508),(1442,1013429773731586194),(1443,69823350833169),(1444,1153061707440578750),(1445,382841706011574301),(1446,1153060605781155997),(1447,968384432145875092),(1448,727944410248868925175312482310),(1449,1139540462862344349),(1450,66498889919009148548333701),(1451,118761685901462),(1452,567512383363743772),(1453,2109603359617894797932854887391253),(1454,53332622934081),(1455,292768063391268881),(1456,1153061707239088283),(1457,122060287959175),(1458,53330676531248),(1459,9445746397716005191837),(1460,70125667499474967975755911),(1461,9335065933273747882177),(1463,77380661308244735987212496),(1464,127555161366663),(1465,972891882211803305),(1466,9445804952206936891567),(1467,1139534415481462938),(1468,2398355985747239239697),(1469,118760477474949),(1470,7969930299079227113605),(1471,9445746397715736690881),(1472,59380540940324),(1473,436884902144081949),(1474,7010438345131561394212),(1475,8560262140434176311432),(1476,64878367359026),(1477,9335079443514820132892),(1478,8560302678878136598664),(1479,531478088182808646),(1480,118761685328007),(1481,53332622778385),(1482,1044962118485704840),(1483,972888031169265799),(1484,118760745992327),(1485,127008962560169),(1486,1010191111911886874112713859138),(1487,1044961020786090148),(1488,87970997665813),(1489,108308070047764),(1490,972888031773327510),(1491,110016086962603933848379412),(1492,1648386740299874343),(1493,12027736547755672788998),(1494,1148557009174143198),(1495,2398315442904628437009),(1496,572017632325853246),(1497,140200685912214),(1498,292763115857453076),(1499,1144037465621381325),(1500,126459138875433),(1501,69823350874141),(1502,51682885648454),(1503,127008023060630),(1504,1013420428419661974),(1505,9408911438762629283862),(1506,972894627567829125),(1507,53332622876701),(1508,69825498619933),(1509,123314344747336099095494722),(1510,972895727750660231),(1511,140754603008190),(1512,3579091739247060246597),(1513,3837386693623106936873),(1514,463926291520200745),(1515,9335047902374241239068),(1516,144296507045528899218114112860379381407750),(1517,35667370430758769427931209),(1518,35667370430758769629257801),(1519,127554691563655),(1520,1144032512986611838),(1521,1144006672785416293),(1522,954862087519248519),(1523,19949194611138482535448580),(1524,10773348927599706152964),(1525,972895729160028307),(1526,1013427027099844741),(1527,8818336396986193051784),(1528,139652338819167),(1529,1144031959606591520),(1530,1035951066376331360),(1531,85771571437601),(1532,13429698115552707969092),(1533,972895731307405448),(1534,252563344724350999821138575364),(1535,53332622811168),(1536,12876304794493026664514),(1537,69825498456124),(1538,1144037465621504206),(1539,1071983720276877513),(1540,144294679032498808326202026140991415001134),(1541,1182071540700742911102716243291304700766699552),(1543,531476438915366919),(1544,8412679160296561352741),(1545,1135017066924613713),(1547,110016086971624876998492201),(1548,1071984268623061157),(1549,21763099804354644795244548),(1550,2028404386586195586886435954900998),(1551,32038674249289998237229062),(1552,572017631654699070),(1553,1008926177124515936),(1554,9445872507302469804233),(1555,262470492037476332790507159556),(1556,122060287959187),(1557,9445872504003733618864),(1558,77380587552798586946789552),(1559,454892702778335252),(1560,17047535735),(1561,3726625148993387438100),(1562,8744747577974843482260),(1563,572004986935435337),(1565,864795044384989340),(1566,3211674829497327034981408836939529200324444166),(1567,7933005263191206428817),(1568,400189345531952899826192584628656995876868),(1569,17614096571487847391846150224063021060),(1570,120960574890117),(1571,66498890031625530464845957),(1572,468429893160902701),(1573,8275537590727082831315641160974398),(1574,140752589430972),(1575,1783483730917580844),(1576,21103644606216427290403542375573471260),(1577,9683608114025689758213178160007292831768263049220),(1578,2150187984958800258232302042628102),(1579,1761446),(1580,52506615454187398789449212973820444700),(1581,118761685516423),(1582,144295343889902945677129864974373973278726),(1583,1761470),(1584,118761685516424),(1585,15089914069593136472110),(1586,8560257638483816398993),(1587,972894628238917765),(1588,77379554481080115716956305),(1589,1556627),(1590,9408911464061128679632),(1591,2150190453584401461496005454520324),(1592,16980123808),(1593,31435871794169839217975337),(1594,3837161484502867968005),(1595,16980385985),(1596,65289336770478926436827270),(1597,118761685573767),(1598,69825632854081),(1599,91816603738213),(1600,860257355735769179),(1601,4686022498754864357455),(1603,1643872141999194156),(1605,3837377684775725506565),(1606,463926292795170823),(1607,3837377684774584492037),(1608,1153060608667254845),(1610,436895898468458528),(1611,14905541226988472623148),(1612,292768064666312721),(1613,631409267398097506398949122112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518309,get4 s2518309 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518309 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13dc11082e31879 0x29c428b8c5900ca 0xe644a686a110f6 0x1b8c25183bb0782) (w 0x2260de871b0dea 0x12c45e987b317f9 0x1c3a880e101be 0x306c14682e08137)) (q (w 0x3ec55681bd10f6 0x2d64044809b01a6 0x1d4436586ff0822 0x37c07086cd000e) (w 0x1304025815900d2 0xed40d689d10192 0xb82052c4a30cf6 0x6f45c0809f047a))) (q (q (w 0x26c06980fb155a 0x1bfc2088b590112 0x1b3400387510d96 0x56403480df01c2) (w 0x274406484c10096 0x128c33d83b5035a 0x2b460d409b814a 0xb8c173893f0406)) (q (w 0x26c15d82cb14c2 0x104403481bd0112 0x1b3436587510dfe 0xed406f80e1000e) (w 0x12c0d680c902b2 0x2744251867b0982 0x2265ad84b280d3 0x26e1da84a3117e)))) (q (q (q (w 0x313c551830106c1 0xed436986cd18a6 0xa44518409f8306 0x60c3f3809f014b) (w 0x3241da822d0012 0x128c33d84c10096 0x8c044409f93a2 0x6b4064809b013e)) (q (w 0x128c33d84c10096 0x12ca044c06913a2 0x128c1dd88bf14fa 0x27e1da812e8137) (w 0x169a055c1fd1131 0x199c39c80ab0c16 0x9841a0821f05da 0xbac16f81dd013e))) (q (q (w 0x3174228845d078e 0x53428a814b14fa 0x1d8436980fb0962 0x1b3438787210daa) (w 0x8b400487e70136 0x19ec25184c10096 0x27e1da89d10192 0x60405a817102a1)) (q (w 0x199c2d982051836 0x10bc15f8bfd0e82 0x8fc120840d081e 0x1b540e48b15043e) (w 0x12c1da86d30df2 0x9bc0c0817c8157 0x8144cf8c1b04da 0x104c0968bfd126a))))) (q (q (q (q (w 0x2b61da86cd0e12 0xee4058c3c71935 0x2d634386668167 0x2cc20b82ef015a) (w 0x2ac0dc859d073e 0x1f9c36986d501f6 0x128c1da804b0012 0x2ac55e82008157)) (q (w 0x1c22055c0fb155a 0x105c53282ef016a 0x1b4c36686d517fa 0xe7c05880090fce) (w 0x128c11c8be90b3a 0xed436986f90772 0x1d042158666815b 0x1b5415f828d1836))) (q (q (w 0x243f386d30d9a 0x1c3c14c40b1876a 0x10aa059c3b50d9a 0xba40be8667014e) (w 0x6040a882e305ca 0x87c110812b0166 0x2c5420784390162 0x191c64d40a7876a)) (q (w 0x29c1cf83b50daa 0x27c25980ab015a 0x243f3809b155a 0x3ec06983b5045a) (w 0x130402583b90192 0x2a3c4e884a30cf6 0x274407d81ad02b2 0x2c52034c08900d2)))) (q (q (q (w 0x22625a84b7086a 0x1fe204dcb9d0965 0xfac58e409f8bf2 0x1c58c8bca814f) (w 0x2b633488128157 0x128c05380ab096d 0x29e1dd804b076a 0x29c055cbd10965)) (q (w 0x1c6416640a78946 0x1c5c44a82bd0e96 0x27ac40b40b18946 0x2c425b40b3912e) (w 0x14242878bcb000e 0x2ac05ac3bb0946 0x3ec1da80a70166 0x274433d84c10096))) (q (q (w 0xe3439f40a78946 0x1c9439482ff06ae 0x116c1d282cd0afa 0xc15e889f08a2) (w 0x19ec26082c30d12 0x143c28489d10946 0x2ae0538b190962 0x2ce58a88d318e9)) (q (w 0x2e2433387050e71 0x6dc38f830d05d2 0xb34167872d0e56 0x2e600182bd074a) (w 0x1c8c44b8bb3102d 0x80c15d81dd04be 0x2cc0dd8975059e 0x2ac05c8b1511a6)))))) (q (q (q (q (q (w 0x250c07d83b50962 0x128c33d84c10096 0x143c28480a713a2 0x1b340c588008157) (w 0xed406480e10167 0x128c33d84c10096 0x12dc4e88b190173 0x792095c4a30156)) (q (w 0xb1c09882010ada 0xbb40be412d8576 0x4b4333874105e2 0xb1c110873e825b) (w 0x306c102820703ca 0x24096816b0312 0x1b2c37f86cd0dda 0x117439c83b50192))) (q (q (w 0x324369889f08b6 0xed433d84c10096 0xb1c1468c408013 0x1b2c37f86cd0576) (w 0x62414c412d876a 0xbb410f822102fa 0x4b4333874105e2 0x1b4c39c86cd0e1e)) (q (w 0x117400483b50192 0x4ac58c8bcb113e 0x2ac25b80e1000e 0x12c4a183b50a12) (w 0x2744251867b0982 0x31c44094009814e 0x2c5421785768157 0x12d425980c901c2)))) (q (q (q (w 0x130402583b50012 0x29c4e884a30cf6 0x2bea004c15900d2 0x240a380690a22) (w 0x6142178578814f 0x3241da88bf162a 0x8c116804b0046 0x19ec4e884b30982)) (q (w 0x240a380690946 0x19b44024009814e 0x1b543b08ba6814f 0x143c095c3a1057a) (w 0xed425a84b7059e 0x12c059412d837a 0x2744251867b0982 0x286441240b3876a))) (q (q (w 0x1d8428784b11012 0x12c09683b5000e 0x128c33d84c113a2 0x81c323887a825f) (w 0x207447e8b84829b 0x1edc0cc894682a3 0x5445a08165803a 0x305c49f823703ba)) (q (w 0x6242bc8bab015e 0x6f407d814d1836 0x1b2c37f87610e6a 0x56453c83b50096) (w 0x2cc1da80071286 0x12c09680e101b2 0x297433d84c113a2 0x12cc1cf894d037a))))) (q (q (q (q (w 0x242518069025e 0x1d6c37e81e4815f 0x165c12f804b14a6 0x6fc6458a4f0406) (w 0x1444116801b0042 0x51c00480690a1e 0x19ec26089d1015e 0x266c16a40b38946)) (q (w 0xe845e3822c825b 0x2403480b30966 0x2625180af028e 0x145a034c0a71135) (w 0x1b543a681bb1246 0x3f407f84170e2a 0x29e33488830ab2 0x1e54429847507e9))) (q (q (w 0x1adc59c8b0b0b22 0x1e540bb8b78815f 0x5fc0cd81a5105a 0x12fc053887d015e) (w 0x29e283853d076a 0x60c1ae82bb1545 0x145c19883071696 0x1cdc38a874d0d56)) (q (w 0x19a443a88830d66 0x214c1e180b08167 0x21f444384010163 0xee422c80b31126) (w 0xed433d80a7098e 0x12d421a84f90a7a 0x152425184b70726 0x2ce3348888814f)))) (q (q (q (w 0x29e053812f9136 0x18c431c83190d25 0x2e2c0cd8bad0b22 0x7435888750f5a) (w 0x21e429887b0828f 0xe541e18894829b 0x51e334814682a3 0x5662a480df0a7a)) (q (w 0x105c26380ff000d 0x364251839502a2 0x5ae2758b2c82d3 0x5a62ac855302d1) (w 0x16443ca847513ad 0x5a425985071672 0x1adc0cd816b10a6 0x1ed4449853d0946))) (q (q (w 0x152443e417181be 0x19ec0ac817582e2 0x4bc00480a7076a 0x15143a787b2814f) (w 0x182c52483070ebe 0x13e45da82d314e2 0x6f425184b50f46 0x56629889e4825f)) (q (w 0x3fc26380431109 0x154c20b8007032b 0x1f2c1cf84a30ab2 0x29741da84a30d62) (w 0x5d60ba867b037a 0xed4004812f0cf6 0x1f2c0ac8a02835b 0x21820dfc59b0d7a))))))) (q (q (q (q (q (q (w 0x21fc2a2853f032a 0x6b444d87b7037e 0x4bc06f80e101b2 0x19ec05381bd14ba) (w 0x29e00483b50946 0x29e053855b0011 0x4be20b8a7110a1 0x2ac43a81a71025)) (q (w 0x2c405741ad8cd2 0x206c43e81a702d6 0xed40d6889b1126 0x141c21a854914f2) (w 0x128c25a84b709f2 0x5c443e40af8a7a 0x5c60b2881c8163 0x14f41da81470161))) (q (q (w 0x152453c80df02e2 0x1afc40840af815e 0x156c05740b18d7a 0xb3c538812a815f) (w 0x4ae0de84b5096e 0x37c53c817502e1 0x2bc0de81950256 0xed433d8009014e)) (q (w 0x155c09741718946 0x4ac00381710aa2 0x2bc0de8a5d032a 0xed4251867b014e) (w 0xbc51340a78012 0x4ae1a48a38815f 0x21fa097c0ff098d 0x2c043da41718d82)))) (q (q (q (w 0x7444d881b10fa 0x1ad4359881082eb 0x6b40b8881c835b 0x6dc18582d282e3) (w 0x7262ac8416837f 0x7220fdc3490d55 0xfca0e4c3b5000e 0x1fe210ec3c300c2)) (q (w 0xf0c097421f8d7a 0x886083876e825f 0x19c4443422d8206 0x1812123c8030483) (w 0x98e58782470cd2 0x9a640281fb0fd9 0x98a137c0d714f9 0x1ad41344263814e))) (q (q (w 0xfda138c8050fda 0x741a2428d8036 0x8d600e82348533 0x244a15fc01d1151) (w 0x7418c42c3803a 0xb8e00e831685c3 0x252a172c01d0625 0x744d442e7803a)) (q (w 0xbae00e89ee85d3 0x3a176c01d11e9 0x74155400f803a 0x4e00e80128557) (w 0x1a7200ac01d0029 0x7455c42ef803a 0xbce00e831085e3 0x9e2188c01d15d5))))) (q (q (q (q (w 0x744a34279803a 0xc5e00e8a9a8627 0x232a18cc01d1565 0x744664341803a) (w 0xe3600e85c6868b 0x6c21f6c01d12b5 0x10c4146401d803a 0x7dc2a480088363)) (q (w 0x50c0a48178851b 0x6640d387aa8287 0xfd600787d68293 0x252131c1f704c5) (w 0x3fc0a184c704c2 0x1cc4366809d191a 0x27633d873b11c2 0x84645859710f5))) (q (q (w 0x1c0407180010036 0x19b413841438dd2 0x35c2a4855b02ea 0x14f405384a3096a) (w 0x223a200c1f70012 0x9a4336812d1392 0x2adc04f80690d76 0x1b340ca8c8d036a)) (q (w 0xed42ac85530e76 0x4b633d85490a7a 0xe841cf84010ab6 0x98c0fb80a70012) (w 0x12cc25184b501a6 0x9c440142698946 0x1dbc2758ae684e3 0x19b4083810313ee)))) (q (q (q (w 0x4b21e7c1a7079e 0x12dc06980d701ba 0x2a8411283cf0a2a 0x14f4251809f04e2) (w 0x166c13485490a0e 0x7dc00480a704c6 0x4b60fb80090ab6 0x1dba112c26f096d)) (q (w 0x1ed4063819b136e 0x28d20a1c4eb0286 0x3fc44784c70772 0x35c36a8269991a) (w 0x1cec20b8af50286 0x214c2ac855309d6 0x29c004867b10fa 0x34c4a6828d076a))) (q (q (w 0xe7c1d08393096a 0x98c25181f70966 0x2721e7c66d0287 0x35c1ae83090602) (w 0x66c3bf879d052e 0x12642c9817f034a 0x154c27586ab0662 0x20143f986b30ab2)) (q (w 0x29c0a183cf0ff2 0xa34004853d076a 0xe7c1d0894d096a 0x128c0fb812d0966) (w 0x7dc004855b04c6 0x50e081876e813b 0x13ac0cd89b70246 0x5e41998aa28603)))))) (q (q (q (q (q (w 0x1cc42638047012a 0x280439d8c8d01fe 0x145413781450296 0x13ac57a83010f6a) (w 0xed433d84a310a6 0x21f4278812d04c6 0x7dc0048559051a 0x2ce43ca404781a6)) (q (w 0x1ed454a819b13ae 0x11c10e826f0f26 0x98c29e83b50962 0xa3443e84f10a0e) (w 0x11e0fb80090ab2 0x131c03d83b91321 0x1b3406380fd0ede 0x9a204ac4eb0e76))) (q (q (w 0x26844c840c78cf6 0x13ac063809500e6 0xe4c1d0839f13ee 0x226c2ac8047096e) (w 0xed433d84a310fa 0x27427882630b36 0x19b40fb8009051a 0x165c31487fc808f)) (q (w 0x13ac45c40958c06 0x87413789ac818f 0x1e4c06387f312aa 0x1acc2ac8bad012a) (w 0x11c3fc8803100a 0x14f41da80a70946 0x141c14682630b36 0x7dc004809d09e2)))) (q (q (q (w 0x260fb80090ab6 0x1dd2023c0150edd 0x25600780150026 0x7dc053866d0ffd) (w 0x2b2a004c0091126 0x17ac2e5409d83ba 0xc6c14c40a783da 0xdf2063c3810706)) (q (w 0xa6c152899b0532 0xc8414c40c7818e 0xacc096c3810706 0x2142fa8b8c8297) (w 0x9a61dc897e84c7 0x13ac04289f1024a 0x5400983f4851b 0xe0c15282988603))) (q (q (w 0x73c5cf431b86fa 0x12f45f8437d8be2 0x3c00a8754879f 0xa641a2838087eb) (w 0x1ad418d8323062a 0x100618f88d08637 0xc5417583450695 0x18e45d6434b91a2)) (q (w 0x2d42207c5910d26 0x1fc3c3441194c6 0x3c00980468827 0xf9627583e4808f) (w 0x105617f83050e15 0xb5412a86b70631 0x40c3b781d10072 0x2142758af5024a))))) (q (q (q (q (w 0x1fa41c989f7162e 0x29c44740398012 0x27c2215c3b90782 0x12ca217c4eb010a) (w 0x14f4251859b0072 0x9042a4887d1136 0x25f40b488528073 0x34c06f87b50336)) (q (w 0xe440184b50966 0x15243f4883d10fa 0xe6004867b0946 0xe2120c4eb04c5) (w 0x255425942638cda 0x2ca221cc59b0946 0xaa421c843d8bea 0x1fe458788fd0c2a))) (q (q (w 0x10e635880090fa2 0x66c3cd828d0f49 0x21d463f8218851b 0x19a42fa82a910ee) (w 0x212447e8629010a 0x128c0b4828d0fbe 0x187435583b50cf6 0x34c29e86b10d4e)) (q (w 0x1494611445981be 0xb8430a88f90d26 0x1ac43d588fd0c5e 0xf2c0e4447f869e) (w 0x21340a3839f116a 0x154c0b4862902d6 0x12cc06f845908fe 0x1aac30e8439096a)))) (q (q (q (w 0x19ec25186b10d4e 0x98c2a483b50012 0x215201cc53d0072 0x21fc0cd897d02d2) (w 0x34c06f87b717e2 0x210440284b50966 0x12f413180390fd6 0xe6004867b0946)) (q (w 0x1fa443e897d10a5 0xad42fa821882d3 0x98e2a485f88393 0xd3c47e82e311d1) (w 0x88e11182d48797 0xb6c08988fd0396 0x1e4111443985be 0x41c47142238396))) (q (q (w 0x12fe33687e888b3 0x187454544f78012 0x77407d82d71786 0x214275812489f3) (w 0x13ec4b9885289f7 0x7740f6888f09f2 0x10e612384a30872 0x44427cc8e30edd)) (q (w 0x10e4088c0e901e6 0x98e131866d09ee 0x40c47e82230edd 0x223a111c2df05b6) (w 0x10e60ee81ed12e6 0x91c4e981690446 0x11643b741698012 0x5a4111c0e901e6)))))))) (q (q (q (q (q (q (q (w 0x152427b866d04c6 0x1acc170840e82d3 0xee45cd89fc84c7 0x3fc04c8178881f) (w 0x1fca0a2c26f028a 0xaa40a289ad087a 0x243e887ef0c2a 0x1dfc40186690d66)) (q (w 0x5fc0cd81a50f3a 0xd3c13141458ab2 0x9ba0bcc6b30d56 0x128c25b83f10786) (w 0x1fcc4aa81790f3a 0x163c2c884eb08ea 0xcc447e8669028a 0x200c35985590d56))) (q (q (w 0x5a43f785490ff2 0x51601c85070a7a 0x23b20b4c33311c1 0x3b43bb4263820e) (w 0xaa411a43c381ce 0xbfc51f4459853a 0x165c36682bd059a 0x2fd228bc4b70742)) (q (w 0x51c358860314b6 0x14f42ac87930946 0x21f401c83b509e2 0xcdc47045518a92) (w 0xd9c1b082bb0472 0xc1c06f8b4b05a6 0x4ac40885538306 0x14f42ac85510a2a)))) (q (q (q (w 0xed40a2803909e2 0x1e7a2a8c54910fa 0x202a2abc1a70336 0x7ea2b6c8c7174a) (w 0x2f743d745798d76 0x34c0a3828d1422 0x10d45d684b70c3a 0x1e6c2ac87930f6a)) (q (w 0x2433d84a30336 0xed42b984f10a7a 0xa360bc87e8828f 0x10aa2cec17910a5) (w 0x25f42ce83f102f2 0x10d425b80d3051a 0x128c2ac87930862 0x13c4283853d0012))) (q (q (w 0x15440a383b50ae6 0x296c3d7428d8072 0x235433487ad17ba 0x1acc5d6858f0c3a) (w 0x19ec0a3828d0f6a 0x15cc01c85070a7a 0x22e440541478aa2 0xa360d38573118e)) (q (w 0x19a414683e91339 0x14f4251881b0d66 0x51c0a280df0a0e 0xa362a881a70072) (w 0xed4215c5590aa5 0x13c4215828c8b3b 0x51c28a8145076a 0x15e440d428d8072))))) (q (q (q (q (w 0x15e6334899c8857 0x1acc095858f09d6 0x141c29e84a30856 0x51c0a280df0aa2) (w 0x14542ce828d0072 0x51401c84f1028e 0x21448d81268257 0x5164648855165e)) (q (w 0x23420a3cb9b1121 0xd2a146c1a1064a 0x21fc0b8842b834e 0xf3a0b8c81d0a92) (w 0x19b444d43cf8256 0x154a2cec12b0aa3 0x1edc2ac85158a2a 0x21fc42084f10336))) (q (q (w 0x5c42ce8805079e 0x4ac00487eb1136 0xa241ae45538072 0xb2462781870422) (w 0x29c40e08067036a 0x1b3436388890db2 0x224406c81ed1736 0x268c09784b707ee)) (q (w 0x1e4c0a28431086a 0xf3c42084f10f6e 0x246c03c80190aa6 0x201407d84c70772) (w 0x1fac44d81710b3a 0x19ec01c812b0012 0x210427885150946 0x226c0b8859d100a)))) (q (q (q (w 0xe409580090fd6 0x10c421a8978825f 0x21043db8793028a 0x13c4251812f0a2a) (w 0x167440283cf1082 0x243f5889b02e2 0x15642a980390256 0x4ae1528b1a8073)) (q (w 0x4be33d83990169 0xdea0a2c0fb13d5 0x1ed41a482b3003a 0x2142fa840482e3) (w 0xe4c1dc83eb1016 0x11ac353435d88ea 0x1f4a1e7c3e708d2 0x2c22263c00913d6))) (q (q (w 0x34c2bd851582fe 0x15cc25e84ad115e 0x15662928a328aa7 0x274407d8553098d) (w 0x1e6c0cc8278898f 0x4aa2cec7d30fd2 0x1ed41a489e70332 0xc6c0cc81708257)) (q (w 0x274407d812b0d6a 0xafa095c0090b3a 0x279c0b8c6b10c2a 0x1e7c4e8859d81f6) (w 0x141c288812b1036 0x154a095c039098e 0x2f62263c9d101f6 0x2d605a83bb025e)))))) (q (q (q (q (q (w 0x2d2097c61d1169 0xb7205ac67b0946 0x1ed440180ef0796 0x19b43e845538fd2) (w 0x1ac42fa89168b63 0x1dfc23a8b930fe6 0x16ce0bf81970afa 0x3b407388e30fad)) (q (w 0x19b44f385b31612 0x3ec2b984bd095a 0x16cc336879c8b67 0x2407d85530b62) (w 0x4ac5ae851113a2 0x2e0444345538072 0x227c0da81cf1492 0x17d4154888f0436))) (q (q (w 0xed44f3823705da 0x243f48853010a 0x2d4287850901f6 0x19ec26089d10096) (w 0x4ac5ae85530946 0x267a2d8c3b50072 0x166430e87e31532 0x5c43f088fd15d2)) (q (w 0x3ec2d9c6b10cd2 0x1e6c28389d10cf6 0x4ac0048b5d0a22 0x16722dac5b10072) (w 0x4ac5ae89d10a0e 0x1a4a2cec5b10072 0xaa430a821b049e 0x1eb22d8c6b10bea)))) (q (q (q (w 0x101462a85f30a2e 0x15f4400847508a2 0x2e425b83930316 0x21428785090772) (w 0x2d4288859d0f4a 0x19ec26089d10096 0x4ac5ae85530946 0x2d62da83b50072)) (q (w 0xd8a095c24d11f9 0x19c43c7424d94ca 0x19b44fb455380fe 0x13ec25184b30ce2) (w 0x274427b8b1701f6 0x167601c80b50bf2 0x25522dac3930481 0x200c25184b30cd2))) (q (q (w 0x171c58b84fa8b8f 0x243e889d101f6 0xe405a859d0ff2 0x12642fa86508b3b) (w 0xb7c21c88528b8f 0x13dc27d866d048e 0x2d42fc89d101f6 0x19b427c42478072)) (q (w 0x3ec12380e901e6 0x91e01c84f713a2 0x89221cc0850b61 0x143425183bb02a2) (w 0x1ff44b987f2844b 0x27fc16f81dd0872 0x279c30a82a9161e 0x200c35980090fa2))))) (q (q (q (q (w 0x91c4e880fb0ff2 0xe405a859d0a0e 0x13e60128088848f 0x167643b8b9b10e9) (w 0x16c642483c10732 0x1dea2e5cc4f06c1 0x253461188490bea 0x23e443a85070a4a)) (q (w 0x1ac433481710552 0x128c06f87ab0656 0x243ef80fb13ce 0x3ec21c89e682e3) (w 0x21f40b884b50a0e 0x274400487df0946 0x16c401c8247016a 0x243ef8171096e))) (q (q (w 0x19ec260887d0772 0x91c01c89d10946 0x2e6c4474171816a 0x24c3f8443993ee) (w 0x30d44f345b18206 0x158451985b1057e 0x2f5c3cf81790ace 0x155c0ba8279035a)) (q (w 0x2d406980df0b63 0xe02304c171048e 0xa9635d8349054a 0x28cc15f861913cd) (w 0x3b42b385610fe2 0x6b45eb879f02f2 0x155c2d8817504f2 0x1fa40d3827882eb)))) (q (q (q (w 0xbb41e742798fa6 0x21427d8be5085e 0x2c442bc84bd095a 0x128c0d3881b035a) (w 0x15e20d6c00904f2 0xa9440d856d07d2 0x6b44e880fb13ce 0x128c0ba814104f2)) (q (w 0x2d401c86090012 0x2d60b882470582 0xd9c1b08295189d 0x13ac4934175830e) (w 0x1e6c3ec877d0336 0x66c0d28778835b 0x1e6c29885b284f3 0x1eba152c67b0fd2))) (q (q (w 0x13ec3d283c1014e 0x5d2053c3b90336 0xafa0baca3d082a 0xf3e3598531186a) (w 0x1eba2bcc1750f29 0xf3c3d283c11222 0x279c08f807f0af2 0x2415280a707ca)) (q (w 0x1b4c06f80d301f6 0x36402580e10d9a 0xaa432540a7876a 0x1302152c5eb0c52) (w 0x2744251867b014e 0x91c0b880b50072 0x1c2c14780b6814f 0x29ec035845108ba))))))) (q (q (q (q (q (q (w 0x1b3404486db0e76 0xb4c01286cb0da6 0xc1c28682250576 0x1e6c3be80fd1696) (w 0x12d421a804b076a 0x253a035c4a3096e 0xe4c3da86690482 0x2de0cd84a3096e)) (q (w 0x1b340448a7b0b95 0xaf41698151004a 0x2dc5a583070a1a 0x5fc0cd81a500d6) (w 0x12d402583b50012 0xfd2044c4a3096e 0x16cc3cd40b78026 0x29c25a850701f6))) (q (q (w 0x128c33d80090fd2 0x100a147c03913a2 0x1f64040849b09d6 0x5040c1822500d6) (w 0xed400480fd051e 0xe4c25a804b0772 0x19ec26080a7096e 0x2d401c89d10946)) (q (w 0x214a035c24702e2 0x39c09f428f9782 0xf3c19582590ac2 0xb741a682bf02f2) (w 0x141c14789e70d66 0x1e9407d84a3096a 0x220209fc0fb1782 0xe6421c89110cd2)))) (q (q (q (w 0x3ec09f83e90782 0x4fe25184b70772 0x1cec1e389111099 0x54401286cd1782) (w 0xc1c28682bd05a6 0x224035813f1696 0x130402580fb076a 0x5c401c89d10cf6)) (q (w 0x29c25b84b5086a 0x1ae12380b50946 0x1eda044c3430469 0x1ac03440a78a22) (w 0x23245d2885480d3 0x6644a187b6816b 0x309a09fc81d0946 0x2244444889f0742))) (q (q (w 0x13b45b881ef0be6 0x98c093837101fa 0x23443b8804b00e2 0x3b407384b70982) (w 0x144428787b7064a 0x19ec25188af0a12 0x2c24069889b1082 0x21fc4e880fb027e)) (q (w 0x243f5803900d2 0x12b425e806b103a 0xf04488889080d3 0x130400487eb027f) (w 0x3ec05a867b0946 0x15cc0d3803913a2 0x243f5881d00d2 0x9cc175406980d6))))) (q (q (q (q (w 0x51c50140b591a2 0x51e1dc83e90782 0x21520b8c06b0aa1 0x2e443f84fb027e) (w 0x3ec00487eb01a6 0x5c440284c113a2 0x128c33d806900d6 0x2c4c58e40b98072)) (q (w 0x145c444813f8be6 0x210433d83c70e76 0x10d41c9804b0772 0x12d42848855096e) (w 0x224404280b90946 0x19ec26088551222 0x20144e880fb0946 0x1fac01c806902e2))) (q (q (w 0x21fa034c06b0012 0x243f58069085e 0x128c33d84c10772 0x51c03588550072) (w 0x1fac26080b9096e 0x19ec251803900d6 0x12fc3e840398012 0x156c01c40698012)) (q (w 0x2e60f682da80d7 0x171a0a3c6c10801 0x5c615985f5167a 0x26a0f7c6c10519) (w 0x37406b826f0daa 0x131c28886dc8137 0x35e0d385f90332 0x1a2044c3470111)))) (q (q (q (w 0x1b7206bc06b01ae 0x274428880fb07fe 0x12f42568573098e 0x274c0a1882e81bb) (w 0xb540e881cb0cda 0xd1c4ec88fa8287 0x1a540a1831f1336 0x50e03480d70072)) (q (w 0x10e206ec0dd0bf1 0x49c27588530782 0xee407d876f00e2 0x128c4e884b70982) (w 0x3cc06e81470cf6 0x35c0a180d301d2 0x131a06bc06b00d2 0x35c55040dd8a22))) (q (q (w 0x66406e879c81af 0x86206ec7ed11fe 0x1fb20a1c211106e 0x200c03480dd18e2) (w 0x2e62034c0d700d6 0xe6c62140d789d6 0x51e11c836681bb 0x72e42584fb10e9)) (q (w 0x3142123c43107ed 0x26c2598be70362 0x262419d868301ba 0x324260804b0712) (w 0x19ec2518c3713a2 0x26e034806b0072 0x11f44c488d70aa5 0x4940bf80210afa)))))) (q (q (q (q (q (w 0x13b45848be70962 0x26c2b98b3116ba 0xe2407d84bd095a 0x1ac4e884c10096) (w 0x1a425183e909ee 0x314204dc0390cf6 0xe2419d80fd044a 0x14542be41b18096)) (q (w 0x10d41f581b10ae6 0x12b404d88af096e 0x19ec25184c1097a 0x1a403589d101f6) (w 0x130204dc4f70072 0x12dc21a89d10362 0x34c457867b0946 0x12dc1f58b1d0072))) (q (q (w 0x1ac260809b01a6 0x26e33d80690946 0x323a0d8c6710395 0x180c20b86d50046) (w 0x1a0c32a845b0362 0x13dc4c4833b0cb6 0x1304025838901f6 0x32404d867b0946)) (q (w 0xe4034806b13a2 0xbf45a186048397 0x1694054825986c6 0x4c4240865b02fa) (w 0x1bcc3a289890676 0x15f42288bcb0e26 0x2f9c258817f0042 0x2d7428785091612)))) (q (q (q (w 0x3240e585731662 0x3ec53b84bd095a 0x128c260804b0712 0x1a403589d10cf6) (w 0x2a604d84f70072 0xcec07e86d51895 0xe2407d81b10742 0x128c33d84c10096)) (q (w 0x31241b141b1886a 0x18841bb8c0b0397 0x962137c5970caa 0x195413786211816) (w 0x15f42288c550676 0x15cc2848b0902fe 0x22bc25b84350362 0x29dc25e84ad0152))) (q (q (w 0x1304025838901f6 0x1ac4e8867b0946 0x26c27b803900d2 0x6c6336828e8153) (w 0x21d43bb85f316e1 0x10bc3c342599092 0x9641dc81b1034a 0xc241b18289052a)) (q (w 0x1b5462a83a106ee 0x3144625845b0306 0xcec07e86830caa 0xe2407d8a771312) (w 0x19ec25184c10096 0x6c621a803913a2 0x12dc0d88b310db9 0x3bc07480f3115e))))) (q (q (q (q (w 0x13dc04d80a901a6 0xe403484a300d6 0x2a62cb86028137 0x1694198865b11bd) (w 0x7b43fd802105b2 0x8944fe840f17ce 0x26c3e887ef07d2 0x12cc260804b01f6)) (q (w 0x19ec25184b70192 0x2401c806b13a2 0xcec1378a4c8193 0x5fc56a850f0a12) (w 0x13ec08f87fd0ff2 0x3243f980851222 0x29dc00487d10fde 0x274425b80d301f6))) (q (q (w 0x200c25180390966 0x32604d806900d6 0x1fe20d8c40f12a9 0x34c25884fb098e) (w 0x274407d80090fa2 0x12c1d0868a84b3 0xf1c21787f91796 0x3ec1dc89110ffa)) (q (w 0x96445787ef13a2 0x19ec25184c10362 0x1ac06480090fa2 0x4fc3fd42598136) (w 0x21421787f904b2 0x13040d883930772 0x1f4433d80690946 0x1ac064809b0012)))) (q (q (q (w 0x26e055888680d3 0x206a064c6c30625 0x104a09fc6c30d7a 0x9e4218811f07ee) (w 0xcec0ba8c4b00ce 0x223a0d8c4fb076a 0x7b43d7881503de 0xa3c63b880a83df)) (q (w 0x23ac625843107ee 0x6c42ab811f00be 0x1b4c36686d50db6 0x38402584fb0d96) (w 0x130406980d901be 0x128c4e880fb096e 0x1a401c80090cf6 0x15b20d8c3b500d6))) (q (q (w 0x2d62b9828f016a 0x1e3212cc42f1015 0x1eac482819702ea 0x1b4c36686d50bca) (w 0x37c070804b1612 0x12dc26080d301b2 0x12f425689d101f6 0x1a401c867b0946)) (q (w 0x6c60d883b500d6 0x19e6258067048d 0x38402586d50bc9 0x274425b84c101b2) (w 0xe433d84a3076a 0x3142123c06b00d2 0xe1c137cbbb0676 0x13042b98273886a))))))))) (q (q (q (q (q (q (q (q (w 0x2a42146c4a30cf6 0xe1c37281ef0d06 0x3f411241ef8ae6 0xe6c1cc83c103de) (w 0x12c07d83870cf6 0x2d4360856c83df 0x96205ac573051e 0xa340f780b5034e)) (q (w 0x274407d84c10772 0x1a401c867b0946 0x202a0f7c1b100d6 0x9cc01c42258482) (w 0x1ac251867b0982 0x13041f58b1d00d2 0x9ce03584a30cf6 0x542146c57d10ed))) (q (q (w 0xf042ce850901fa 0x7bc0d883870732 0x128c33d84c10772 0x1952184c06b13a2) (w 0xe8664b837186ee 0x1cdc1d083051805 0xe8621a83870f26 0xe821e7c6831311)) (q (w 0x7b414643a1878e 0xcc416682d906ae 0x116c34b86550cbe 0xf3c1d08c5508a2) (w 0xe1c33d8a771776 0x12c07d84350962 0xd5e0cc8c70851b 0x244440a888f0f5e)))) (q (q (q (w 0x1e9435f8b4c879f 0x1e021f2c80b10a6 0x15f4202849d0312 0xe4c408835d0bea) (w 0x1dba1aec0850772 0x31c401987b501ce 0x11d42be817f1612 0x17d410d8b71080a)) (q (w 0xfae3c980850566 0x142443e814918e1 0xf1c1f2835d07d6 0xe4c25e84ad079e) (w 0x5261dc8435070e 0x246446c801903b5 0x105c13e82eb0daa 0x8641e3848503ce))) (q (q (w 0x21410d8877080a 0x3f415989110bea 0x21f440880b11092 0x128c0a489430a1a) (w 0xe4c28382c10d2a 0xee407d8435070e 0x1304184828d0096 0xe433d84a313a2)) (q (w 0x7bc0d8806b00d2 0xe8436f8c548293 0x7be380873a8363 0x10d41c38a770361) (w 0x6c602585110a12 0x13f2146c9111029 0x374625865f02e6 0x12cc1ca8c370f32))))) (q (q (q (q (w 0x1304025800701b2 0x5ce25184b50cf6 0x2d408f81750825 0x1b4c0b987a50336) (w 0x13ec260804b0d9a 0x1ac01c89d101f6 0x364069867b076a 0x128c25a80e101be)) (q (w 0x5d205ac0690292 0x1e34184c6cd0da6 0x13040cb89050096 0x37c0708b090f56) (w 0x131c07d80d301b2 0x12f425689d1115e 0x128c33d8069076a 0xe86242827c86bb))) (q (q (w 0x52403580b506b9 0x5d436d8066816b 0x1b3436986cb0676 0x12dc06c80e1000e) (w 0x1f54034803904e6 0x128c33d84c10096 0x1ac00480b513a2 0x69c63887e880cf)) (q (w 0x2d403387d30293 0xc240d640678012 0x273c06980d901c2 0x5d607d87d5096e) (w 0xe40ba843504dd 0x130402587d500d2 0x1ac4e884a30cf6 0x2d400480670ae6)))) (q (q (q (w 0x69c38187e882eb 0x19c3ec81750fa6 0x19e00480b50a0e 0x66c3ec84eb0245) (w 0x34c06f879b02e6 0x1a401c8067096a 0x274425180fb0faa 0x19e0358009016a)) (q (w 0xb3c166823f038d 0x5445e582bd0df6 0x128c61b839b0732 0x1f4a0a8c4b10a12) (w 0x1fa40a881b106ae 0x13043ea8039048e 0x1e6c03589d10cf6 0x128c03387df1286))) (q (q (w 0x54600480b500d2 0x15ec2bb80070f81 0x1f7c0a884b3096a 0x1f54034803900ce) (w 0x128c33d84c10096 0x1ac00480b513a2 0x19e21883f08073 0x1a6444583310171)) (q (w 0x17f4300867b17b6 0x16e444540698bfe 0x17fc2fe81dd03da 0x220c1cc85a080d7) (w 0x19ec5ed888b1736 0x1f942ff85fd0bf6 0xe205ac0090072 0x1ac16f40b98e86)))))) (q (q (q (q (q (w 0x1f9433d89d101f6 0x21e20a8c0090072 0x3220b9c5490482 0x1a442740c98342) (w 0x66c0bc897d112e 0x15243d88879029a 0x1f9444980d301be 0x14f401c80b90012)) (q (w 0x2d413482de80d3 0x243f284a300d6 0x5ca035c67b0072 0x1f9403484b70726) (w 0x1ac42784a30012 0xb92004c1510072 0x66446882e90536 0x12341d684028073))) (q (q (w 0x1ae21a879280d3 0x86a05ac0cf0431 0x2d7205cc5f5053a 0x127c2ca40cf8a92) (w 0x15c20a8c6bd029b 0x162c1db8469083a 0x1af4120842f0932 0x5cc29683b682e7)) (q (w 0x6741bc41738482 0x1e4038876e82eb 0x147c297801482f3 0x1e7419287ec8343) (w 0x183c1d585aa835b 0x71e27f85388363 0x91e28e852d0601 0xf9a134c3c90981)))) (q (q (q (w 0x9be203840b08c2 0x17cc0ea83b10b55 0x96012890c84e7 0x16ea14dc9a10721) (w 0x100a184c3f30082 0xb0c120435d88da 0x15da161c499085e 0x124c2ca439b8f9a)) (q (w 0xf1e24786528763 0x12d20a5c1990295 0x2e52035c4b700d6 0x13e416943c98bda) (w 0x37c3db43cf921a 0xfd629b855887d7 0x168a1ffc47d13ad 0x11bc3554401837a))) (q (q (w 0xe1c06e44058d52 0xb6c36789b281bb 0xb4c48387a2881f 0x10e63408bda8827) (w 0x23f222ec6150531 0x12062cc846d8c2a 0x192a24dc62b0ca1 0xc44314859908ba)) (q (w 0xe6c003873488bb 0xe6e33d84a3096a 0x5fc1bf863b0b85 0x1144610857d0662) (w 0x14243498c5508b6 0x12c1cd85070a1e 0x151c49c89d10772 0x19a4418437f8946))))) (q (q (q (q (w 0x18b448544bf8fb2 0x1e6c2ee82eb0f5a 0x21d2263c3250b9e 0x183427bc7df0bba) (w 0x173c328864b0932 0x21d40d380aa89f3 0x177463b87de8157 0xed41bf86690156)) (q (w 0x13e2055c0090b9e 0xbc431684c71286 0x12fc055831505d6 0x2442055c0090946) (w 0xe0c0f682190226 0x76a25fc2b306ff 0x84c57e864b0c1a 0xc5417583ed0c5a))) (q (q (w 0xb0415984bf0646 0x13e61a28218898f 0x242e784c70155 0x131e4a188768157) (w 0x1f8c27ec6691771 0x69c26387ae8a1b 0x14341a58039098f 0x2ae00484a30156)) (q (w 0x11741a5cbe31111 0x12fa22ec5cf0cd2 0x18d42e244bf8b9e 0xfb410c808510aa) (w 0xc8c18a82eb068a 0x11762e7845d097e 0x1f8c0a584c70635 0x2ac22e889109fa)))) (q (q (q (w 0x1f42055c0090946 0x19b422ec7fb0bba 0x2ac0048669098f 0x242e7837e89fb) (w 0x13e21bfc4fd0566 0xc7c1f687f3010a 0x13f41bf8323062a 0xdfe05580090b9e)) (q (w 0x13f628881850e39 0x2ac1bf866d0ff9 0xdfe33487e08157 0x68c22084650941) (w 0xe0c329864b034e 0x2204159860d11b2 0x176c1bf85cf097e 0x2d2250c3e90bc2))) (q (q (w 0x18b4328838d08c2 0xc8c1f682b305d6 0x22463540b5862a 0x2d625e80b4871b) (w 0x13e41c0811305b1 0x1834325827f0506 0x2d444082b305d6 0x176c1bf84a1062a)) (q (w 0x173c05583e90bc2 0x220a055c6bf0012 0xa0e2ee80b58cd2 0x1f9404281ed123d) (w 0x213c004888b0506 0x176c05a42838156 0x2ae05580090506 0x19a43d6896510e9))))))) (q (q (q (q (q (q (w 0xe0c0bf81a70ab6 0x2222141c2b31242 0xacc1bd86690692 0x174435f837f0506) (w 0xa0e05580090bb2 0xdfe27c827f0c95 0xd1404282eb0c1a 0xc543cd83e50f5a)) (q (w 0x30b43ef43e5864a 0x21d21f6c7d90fc2 0x9fc2e3864b0c1a 0x2122250c08509f2) (w 0x25bc1f684a10856 0xbac00485cf05e2 0x173c14183e5062a 0x2ac00485d10bb2))) (q (q (w 0xbac1a2837e87cb 0x1fcc3e888b3010a 0xa0c18f831507ca 0x242e885d90b9e) (w 0x22141c6bf0156 0x2ae05582830bae 0x1d62141c66910e9 0xc5600a800f0026)) (q (w 0xc7e477859f05a5 0x5821a2c5dd0159 0x6243cf857b0a0e 0x156c17c88111286) (w 0xcc01b82db044a 0x11643c081db005e 0x2e5410c81c90552 0x166c2e8881503da)))) (q (q (q (w 0x1fb400485cf0946 0x2b4017c80b010a 0x2ac00483450fa6 0x5862ed80ac8067) (w 0xce05580090066 0x86422c82f505b5 0x1f4c2e7808512da 0x20544058033068a)) (q (w 0x72605580090ba2 0xcac14e81e70285 0x22c4324414385c2 0x76e40582590932) (w 0x30ec0ed89431021 0xa342d681430f3e 0x128c30682730fe2 0xcc34a87ed0b9e))) (q (q (w 0x1f4c04281c91026 0x2ac4058009068a 0xcc176881c8067 0x202c1a287d3010a) (w 0xce055800902c2 0xcc40a85d107f1 0xa92019c0ab0012 0x121424d41438c2a)) (q (w 0x123c309865282c3 0xce33680328393 0x17743e985db005d 0x250c3cf402f8012) (w 0xbc04281e905c2 0x29e440588150162 0x17742ed85d10fa6 0x1fb401980090946))))) (q (q (q (q (w 0x19b405580ad0156 0xce30a8234805f 0x2cfa055c1370a09 0x18c457441db8c56) (w 0x299a0f4c2e10656 0x6441b342258baa 0x9ce15d88e084b3 0xb32146c0ed12bd)) (q (w 0x137c4c942a58cb2 0xd162b484d685db 0x6c21bfc4dd15f1 0x1acc3d041b18bde) (w 0xfb635b87c287cb 0x5621fcc4dd17f5 0x17a40ed41598d7a 0x10ae1c5893283b7))) (q (q (w 0x2f7222cc23d14e5 0x177c639449b8d02 0x12fe33e8c828943 0x7a2161c4eb0585) (w 0x1a044d241e98d62 0xe1e1c3893689f3 0x305a286c38918a9 0x29d44ab45158baa)) (q (w 0x5ce27581728a2f 0x12da24dc5d30935 0x11ec52445518732 0x2444235805a8aa7) (w 0x3a02dc5e71736 0x182a235c48d0906 0x272c32a45578ec2 0x162c34882fa8ab3)))) (q (q (q (w 0x8d42118469168a 0x85c05c83e705ae 0x340058b7b0792 0x9040b98917006e) (w 0x2142fa89f10932 0x2e603b8120806f 0x1f620b9c3eb1009 0x17443f142d79062)) (q (w 0x1f821e4cbb90fc2 0x15b641882d70bb6 0x15e625186df1271 0xe6c28785090a19) (w 0x19ec25184c50096 0x176c2f087e08097 0x24e42bc804a8737 0x1eb22bcc4a30a8e))) (q (q (w 0x15e427b81591776 0xf242d683b51106 0x2422e839b05ae 0xc1c18f459d805e) (w 0xcec32a431f81be 0x151c49c85af0b3f 0x16be00485ab8946 0x14f42d8c9df0b85)) (q (w 0x19ec25185b08b67 0x296c29e86290b9e 0x16c600483c90d62 0x29d41c48579098d) (w 0x128c27b85471272 0x241e485ad0736 0x1e6a263c02f0cf6 0x5642ce85dd063e)))))) (q (q (q (q (q (w 0xbc1cd82d708ba 0x242d8834b098e 0x130216bc6690cda 0xc7e19d855b0ab2) (w 0x2c7426084510095 0x21044028bf10bb6 0x128c25e8889112e 0x23f2025c0090cf6)) (q (w 0x50e35885990286 0x296a025c04b10fd 0x12c35886290b66 0x242e7802f0946) (w 0x5ca025c67b0b5a 0x16d4477434b82b2 0xb5c0048a070696 0x13041dc8ad68697))) (q (q (w 0x1af41a58a5b0a7a 0x173c33d84a30096 0xb0a025c2d70012 0x224201bc4eb006e) (w 0x1ff21a5c8890ba2 0x14321cdc7fb0ba2 0x13046078bff08a2 0x15240c58b1d1442)) (q (w 0x176c2e8888b10ee 0x131e004867b0946 0x11d407d891713cd 0x21d42a48b1d098a) (w 0x173c33d84a3098e 0x12c1a586b105ae 0x279a27bc02f0012 0x14f4262850d81f6)))) (q (q (q (w 0x126448b88fd0d56 0x176c2e8884d0ab3 0x242e7867b0946 0x212a2bcc6b105ae) (w 0x15e444085d70ab2 0xb5c2e7867b0946 0x12c004834b0d62 0x128c18f404b89ee)) (q (w 0x242e7867b0697 0x1566017804b09ef 0x131c44085af10e9 0xbe017804b0ab2) (w 0x176c2e880371099 0xb5c00484ad097a 0x212a263c6bd0d2a 0x131c44085d7006e))) (q (q (w 0x1a542ac802f0d7a 0x2425684bd0096 0x2452017c66905ae 0x19b40174037810a) (w 0x176c2e8884c805f 0x212c2eb88808097 0x23f416d404b8096 0x2e3a263c1ed05af)) (q (w 0x66c5f245598772 0x15e61f384fb1782 0x792209c1bd0825 0x7f4169459d8082) (w 0x16be17f8aa283fb 0x21fa2d8c28b1549 0x21ea2d9c6bd0d62 0x3dc0b145b58376))))) (q (q (q (q (w 0x14b454b40f78116 0x156c57b45c78a3a 0x9d411a45cb9312 0x179622c85a284eb) (w 0x179e29485310f4d 0xeca2fcc39111e1 0x197c4c44603887e 0xee430e85cc8c0b)) (q (w 0xb4a304c4c31186 0x81a0a3c305028e 0xe4c4124619852e 0xd8419a8aa28c5b) (w 0x10541b3433586ce 0x18e60f488f88c6b 0x14ce29085330601 0x392262c4a90989))) (q (q (w 0x3961da86c70dce 0x18ee36680ff0955 0x2ffc2be854114dd 0x172e07d85ca8a83) (w 0x1eaa323c1031221 0x6bc169467d9776 0x172a0d7c1bd104a 0x31f42d145cb8cfe)) (q (w 0x216c5048607037a 0x179c58588d90d26 0x1af401782fd060e 0x18163028a148bcf) (w 0x1814343c66910b5 0x172c48887db0bce 0x19ac43287f510b2 0x31c440645e7805e)))) (q (q (q (w 0x179e017866b0bce 0x24040cd8bbb0f4d 0x216443287f50bce 0x29522f3c02f0cd6) (w 0x247a302c2d3057a 0xa6400e4689810a 0x158452d401d8646 0x1a2e24284088533)) (q (w 0x10e2348c7010ec9 0x263a21cc89d0cc2 0x120c2c5469d8d5a 0x1a8613e864e8907) (w 0x31c2356c1a70585 0x30dc28b46c18346 0x11ec289857e8a2f 0x186603286188a27))) (q (q (w 0x1eda0b0c5e902c1 0x6143cf46cb830a 0xa8e15182348d9b 0x1302367c1850f39) (w 0x6b21c4c3890716 0x68c1c041ad90de 0x1b660c188428717 0x18ea36dc6bf0fa5)) (q (w 0x1462255c4ab01fa 0x181441245199802 0x225a302c1bd142a 0x3ec16c463b94ea) (w 0x77445184c30662 0x151c27c889d0782 0x1a5c136862489f3 0x14fc285857a8c4b)))))))) (q (q (q (q (q (q (w 0x51c14588388dbb 0x79c34446df9086 0x1b8619f86548d13 0xe0c1c0828105d5) (w 0x174440942818186 0x175c40546e3902a 0x175c42a46e5902a 0x156c57046e99122)) (q (w 0xc1c4e146ed9312 0x1bd61a182fa8de7 0x21b237cc33906bd 0x225c445884f15b2) (w 0x42c5df46fb8fca 0xd2435c8bce8dfb 0x1f942f0884e8dff 0x1c163148a13180e))) (q (q (w 0x17ec4de84011105 0x6f452e44018bfe 0x28443f245fb9106 0xc3c3ff84018802) (w 0x225c44588830e0a 0x100444b430f90da 0x176c37d44019116 0x1d0a187c30f0bba)) (q (w 0x2f12187c30f0802 0x17642db440180f6 0x1bee2ec8a2e8bff 0x2d2382c4d9099d) (w 0x17f416f81dd1516 0x21b418788930216 0x18044ae8c5e816b 0x2602187c6770bfa)))) (q (q (q (w 0x18ac2e145fd8326 0x21b418780b48c03 0xc3e49684b4816b 0x1064247827d1831) (w 0x1984260470f8452 0x22e238bcad308a6 0x2d8c1f147198a3a 0x37c183890c8e3b)) (q (w 0x1c8433687f68e43 0x211c3d488690732 0x66c3348af9101e 0xbc28e858f16d6) (w 0x27cc43247198e32 0x203446e8bbb0de6 0x2dac0cd866b0f4e 0x1c6638c851d0b1e))) (q (q (w 0x2eba391cc771019 0xaf41e74725831a 0xc8c34943cf8cca 0xbc3fb47298c2a) (w 0x15840fd47398fea 0x19ac017876683f7 0x1d061e984ce8e7f 0x29b2241c5630905)) (q (w 0x1e0c34c47438732 0x1d2633b88728e8b 0x1d062b184df0e81 0x1d2e26f856315c5) (w 0x1d36554802f152d 0x1c623a7c4930601 0x15942e047518abe 0x1d9608680d08b83))))) (q (q (q (q (w 0x1fa23bacc49110d 0x1dd63ba835f0522 0x203a3c1c391099d 0xc1c60147878012) (w 0x263c51184c28f27 0x2f7c03c85f88f33 0x85e32381ed042e 0x17e6017866b10b1)) (q (w 0x1e862b585690601 0x164a39cc66b0e71 0x13c45de47b189c2 0x10d403347b38952) (w 0x1f062b28bac80cf 0x42c1bf8b0309a9 0xef41f847c389ba 0x8c63747cb95a6))) (q (q (w 0x10a606c84288047 0x2aea3e6c4a70969 0x15943d8418f831e 0xf342db46bb8d76) (w 0x14ac25d43cd8b72 0x157c5b145b789ce 0x1f5e0d388ba8f63 0x31a238cc6b30e31)) (q (w 0x1dca3f3c6c3093e 0x9323f8c103020e 0x2bba126c5971512 0x17ac10b4801852e) (w 0x175422f4837836a 0xbc44d45d58b2e 0xb4616884b29083 0x28b2300c3dd0c01)))) (q (q (q (w 0x212e114824904a6 0x119e06284670175 0x3a14fc29f05c9 0x226a291c5350a46) (w 0x2146432884d8cd6 0x15fa430c55f09a5 0x149c1d8486f830a 0x91411e836690f7)) (q (w 0x56c4bd8162847b 0x16de07885b682b7 0x220611d823905a5 0x1aa441c82d06bd) (w 0x17841af82010592 0x2562035c83d1126 0x31e441f83d50146 0x20a4040840b13da))) (q (q (w 0x1ac42984eb0bd2 0x24bc0c38795093e 0x188c1358621111e 0x237c32a88a30d06) (w 0x220c0a0857304ba 0x1452035c28b0676 0x1cdc2cb875f0eea 0x20ec21685d9110e)) (q (w 0xf5c3c18047111e 0x13445668c290c6e 0x15544dc810b10c2 0x20f4449833b0aba) (w 0x14f427587e90d2a 0x260c1a5887084bb 0x17bc33b88290ede 0x295c326434b9076)))))) (q (q (q (q (w 0x195430781b10c3a 0x21c44308637008e 0x223c2ec800913b2 0xb042f7883b0696) (w 0xcec24c84eb0d2a 0x155a1a5c7e904ba 0x196c32285a30e1a 0x29dc46f8659085a)) (q (w 0x218431b804700d6 0x6f400489d910e2 0xcec1a588870bba 0x1a5444984eb04ba) (w 0x61c5af406b8fd2 0xd2e35b8a6a84bb 0x3a28ac617078d 0xc0218bc31707a6))) (q (q (w 0x118e27f84630882 0x24e20e852f0125 0x28a2abc0ed0241 0x6940a64285850a) (w 0x121c1ae8958829b 0xec4180435d80f6 0x121e3a889b1048e 0x200a322c4890e9d)) (q (w 0xf7c557474f8e72 0x4b60cc812c8eeb 0xa7e174829f0555 0x317a174c02f1005) (w 0x1fdc40287838692 0x123c57942e985d2 0xbf44e287ec9107 0x1c7638e8ada910b)))) (q (q (q (w 0x1fd2142c4730509 0x138427387f70012 0xece33783b288e7 0x161c2c28589090d) (w 0x11d44a845858e72 0x161e2c287f90a0e 0x1ad43f6818b0afd 0x11d42c388050d4e)) (q (w 0x11942c287f90a0e 0x11d4437446388c6 0xc04292879d0a0e 0x118c12387f90882) (w 0x11962718af888c7 0x17fa231c4631005 0x118445245858c3a 0xece1d984ba88c3))) (q (q (w 0x321a2c3c66b1005 0x90c524860b0c46 0x236a2c4c5a10b4a 0x296a311c803073e) (w 0x18a461286b58f42 0x21be39c85cf0d62 0x12743bf81891279 0x21420487f908ea)) (w 0x11742e784e3085e 0x21bc402873907ae 0x39b8736 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089819494550180372486),(4,6980034645),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(14,140204712665277),(17,17614360203194986091019809019274780693),(18,3136216737647807332357),(23,16979255381),(24,8117540287063126081677),(25,139104127238318),(27,1044945626079764644),(28,140750441750685),(35,138553096519884),(37,126459139653737),(44,13825794191),(45,1040457422366900393),(46,1035941177416278183),(51,468425493705203782),(52,68010047270111171421732997),(53,623989789293532773633566974005),(68,12953575596),(73,68009641239055373968752773),(74,1035947774888738918),(77,125355063803968),(78,8818295833249102749797),(79,15033172020),(82,292758717542432797),(83,9371648620262064889941),(84,3837386693624248025165),(85,999920078253678749),(86,139101106634816),(87,98967322140813),(88,141304223498304),(89,139654956302436),(90,876630),(91,981897982156013608),(92,7969714098256210960517),(99,9445881489759290073248),(100,15101075613),(102,118757994422408),(103,53332488675393),(107,123708548317319),(110,262470492295739760873408970758),(114,3099179116718851145732),(123,66498779238544706290983045),(136,1135006623242395797),(149,9445881514501724569791),(150,1153061705292841117),(151,8818075149170713075782),(154,999920078253432979),(159,17248821312),(161,140204712976553),(162,17114341399),(163,292763115857379348),(164,123708011511848),(165,1153061705292783773),(166,1153045214430691473),(168,9335065932173967360145),(172,139103322054813),(173,5111711971772587458231506138464396),(175,53331616145440),(176,1153048512093036720),(178,1153061155536617500),(179,36875705900513246224834593),(180,2150158270771006118245676999884844),(181,1153045214564786336),(184,42539961376464455385942970261061509289),(185,9371756723147742289941),(186,7121298999746992775313),(188,138549807693961),(199,436900845800628241),(202,35667148993257142550298631),(208,1013431426018943123),(214,1139514613868953628),(215,544758907138607916221928480809),(216,125907840344228),(217,140203236565190),(223,238715522013962260),(226,10773132750418941878276),(227,8265145769249046364316),(228,9445872504002122948784),(229,257522057164158973076612423712),(236,564567155771003225575670390932),(237,15503843529),(241,1324083581899038726),(242,1324114368627269638),(244,140204712632477),(247,10884056434532395089986),(253,1153061707440677057),(254,2213848006566183337993),(263,1328598175166021636),(267,127558852354212),(270,3837314620635906121735),(271,1157564204535513140),(272,138548599734404),(273,138550613188757),(274,486445391383175204),(275,1751958533056086060),(277,139650863194285),(278,16912670852),(280,972894630453682326),(281,8117540287059636330629),(282,12483674284),(286,59927746158624),(288,123708548612265),(291,9335065932723052249140),(294,292185285143143903719422550048),(300,436884902009765917),(302,35738288988177),(305,12752068743),(308,4353854987594686390279),(311,574473699433001609407595872390),(312,999898081778991156),(313,2150158270771006118239079124811820),(314,105015844151468),(316,123705862881296),(318,1144045712428351662),(320,633901772346920152202669596808),(321,139103254118496),(322,16040190086),(326,8117414157133615865989),(327,9298172415985243570248),(332,1153061707843379419),(333,13355860100),(335,1153027618217631889),(337,102266461061265),(338,4685896367176086364180),(341,1153027620096704657),(348,572010485164728400),(351,77380661434354321914568854),(353,1153045213155238048),(360,31435797966661147733557284),(363,17114169510),(368,139100905914525),(369,103915996954781),(370,106115557081245),(371,77380550686333686760734924),(372,869293692585418804),(373,139101174472878),(374,1040455223679312073),(375,140203706032305),(376,12953534641),(377,140200686035104),(384,981897982156111924),(388,292185285143130397319258210311),(391,414377898989232148),(392,140203236270257),(393,140750441676957),(394,981897982156275784),(395,981902929958609095),(396,140754602934444),(397,1148557006153785504),(398,127558852591751),(399,70126220505432575647039553),(403,382843355278901268),(404,9445804952208077619345),(406,468412297619251205),(407,1135012671898681519),(410,122106193731489567527477280),(414,69826907979835),(416,1031448024156020871),(418,1148538315932745878),(421,9408884439714115485872),(427,16980123805),(430,65289632116567778966773893),(439,436895898468089885),(440,2576121063724932449364843182899244),(443,314470321470415540720478142508),(446,125907236135081),(447,14899929301),(450,80273342496835),(451,262473514794756239832910438404),(452,64877494984771),(453,1153027620231053457),(454,12953419923),(455,108311694327940),(456,109411205955716),(461,9335079432525072638004),(464,9372022476213258363054),(465,11953868503918762827780),(466,11953940561512800755716),(467,11953940565911115702276),(472,9445746396616225038496),(473,66498890031623331374071940),(474,67),(475,1026937276964839556),(481,1008892638194090080),(483,9445795942808457650352),(484,126459139391593),(485,9408699764637844086932),(486,6612357717889013334045957464637512),(487,2028451431934945550567630908325894),(488,12027736550504854511622),(496,436884902143926289),(497,1035941177416278150),(498,140204712927439),(499,1035945575865442438),(501,9371648620261259255829),(502,140202833797265),(506,9335047910077265846336),(508,118211795378312),(510,3837377660034230853640),(511,3837359656632179826705),(512,972894630990495877),(514,140754602811582),(519,9445768899769209946280),(520,727944410248868925175312482327),(521,633901772789241148365995319316),(522,14905446628856040955950),(523,15053020595190753755202),(525,112709740839044),(527,69823350833181),(528,113809252466820),(530,436895897461628957),(531,120406322233476),(532,14647097636781151133702),(533,32039670540121858879045636),(535,123708548628649),(537,633901768398830479986183807017),(540,4058752127208505663561),(542,9445795938959898312873),(545,77380587521266241387331744),(554,2251609936497483573855380341899308),(556,490934144717955118),(559,35667149065323536439697440),(560,1148536666665394383),(561,121510062096436),(562,14899929289),(563,7637744768020833730696),(565,1013429776953188485),(566,140204713025727),(569,1013429225250422836),(575,77078356129417375983075356),(576,140204713025767),(577,77379554481080116186833097),(579,633901772974213054942042914868),(589,495452590638293065),(592,3800484189480675614761),(597,119990241451739539671891972),(607,572024229798355023),(609,51682885550102),(610,531476439183843350),(611,140203236098217),(612,9445746396616225054877),(616,123709958054086),(635,1040401338750115905),(636,4685941425714831745097),(637,1013420428419580052),(638,572010484829167645),(646,17114169367),(649,436891499951816733),(650,9445777913566272553133),(651,21103969179241865334269320676608843820),(652,262471399174598936929398964252),(657,995412629462950021),(665,9335047913926496256052),(672,8032148671856153285989410246230045),(680,454910297112125460),(681,269900248336117322408884977708),(683,7969714102104635801733),(684,896281203543040082),(694,125357748715625),(700,38219868950879570455376065424608534678),(704,52231164887063),(706,8818075148620621463593),(707,14295662644),(708,172881887584471195191372177407473497948218),(716,140204712976574),(718,1324114368627269641),(719,69826371108929),(725,38387269052944049075036225),(727,122105418783588687511167017),(728,571992889958408224),(729,141304223744096),(730,727940178934488086356751859717),(731,123709353918621),(735,9445795942258902958247),(736,1148557008301646014),(739,9335065932723455115348),(741,83021651435585),(746,35667112162827638801768480),(754,257522057164208510473557360676),(755,9372085527155850346583),(764,139103254085719),(765,1026879545892315177),(766,436884902009708561),(767,4353927053985891008553),(768,127558852731087),(769,1026935627428962436),(770,2109620688057955812204622354128902),(772,8523143429417253658646),(773,200118431744044),(780,3837251565841264443409),(781,1135037413527748780),(785,810703463431839796),(786,906210496653208160525018054719),(787,1648386740299874350),(790,7268485594932174037033),(794,122105418783584289129087008),(795,1013428127551529110),(796,1153061709319610525),(797,139645896450142),(802,1013429776953016372),(803,15503532179),(810,69826371108926),(812,69825297104947),(830,8264843976389180268597),(835,139102448812116),(836,110513872036009),(837,8560262141533687955592),(840,3006759),(846,5192928265382676990855906528378902),(847,9445881510651621875888),(848,633902075611559374769184178350),(854,1153045213155434665),(858,77380661335263584166772788),(861,9408852905719489896608),(864,16980123793),(867,1751936540138848260),(868,9297861628023502684180),(869,1144000075715584033),(870,864776896872185889),(871,810733701343641633),(872,4353873005292334759986),(873,1823994134176776196),(874,1842008532686258180),(875,3984965149814021595204),(876,35737685065757),(877,1157564203729944616),(878,436899197472735261),(879,17613609744134317276156616233873211398),(880,69826371108911),(881,1035953271506542656),(882,1035937878343753792),(884,1144040762612105321),(885,3252503),(886,572013783363952705),(888,3318043),(889,35738289086493),(890,106115490078874),(892,571992890830880815),(893,495452590436827177),(894,15503909065),(895,17114652865),(896,3252519),(897,1139534415548457120),(898,1013431976379195590),(899,14352044320389790793794),(900,1783483730447679532),(901,1819512527466643500),(902,1842030525603495980),(903,76775349870719781553152165),(904,3350833),(905,14499618272979467206722),(906,14794766178158820032578),(907,35667149065317488052002886),(908,9408979012007554146520),(910,631418941461512557183219908808),(911,3350845),(912,382843356084346909),(913,1139534415010627648),(914,292763115588919313),(915,3252549),(916,1153060607593291949),(917,3318085),(920,3252551),(921,3318087),(923,14942340130748496445506),(924,139102583685172),(925,14610298737421724516418),(926,54429382639636),(927,1139490979067232343),(928,123709488226505),(929,3984965150914137202761),(930,38387748699819012279222310),(931,14942227534160608165904),(932,139652338999382),(933,9445746393866841956512),(934,9335034403677772824780),(935,14362771508),(936,9445872500154771898583),(937,80273342496875),(938,756685010740740136),(939,1026900988382969956),(940,900800198816596040),(946,118207835963539),(947,954843394345042004),(950,864771401797632064),(951,138548264091780),(952,1143994578694602878),(953,963850593599782998),(954,127008090284167),(955,1008886589873487968),(957,9445881511201511907504),(961,17114521793),(962,657604719426961424),(963,963875880353570880),(969,572010483352510493),(972,77380660763244850986926102),(976,9408843898519966613556),(977,3984965149811403989012),(984,1013430327178879111),(985,51133398310982),(988,2150165702038314504837535380291612),(989,9445746396616023679136),(990,114905475432480),(991,69521536667095274670841990),(992,1148557009174143191),(993,1035946126091026566),(994,139101979811997),(995,118761685516436),(996,56631627399206),(997,35667149065323535231688772),(998,50583239294995),(999,544758907139040309621623595156),(1003,9408852909568586088641),(1011,1013430876934512785),(1016,117657878691926),(1024,35738154770449),(1028,3984965149812410720297),(1036,67792777977970753722514664202713972768),(1040,3837377668281373466660),(1042,3837377668281373466665),(1044,127008694149255),(1046,1134992872366907445),(1047,12953419926),(1048,125357748199465),(1049,32040297616812779986280454),(1050,2150098844208105591415719610859524),(1051,15503532069),(1052,2150098844208105591415721020260358),(1053,125909182521477),(1055,13221683332),(1056,139646433157205),(1057,292763116058705949),(1061,9445877007603427811493),(1062,17047396478),(1064,17046683732),(1072,1013430327178879126),(1085,9445746394417000456352),(1088,29140346839060),(1089,9445777926760680726704),(1090,7084401003598610595872),(1102,463922444504809545),(1104,531476438915391510),(1105,69825297276990),(1107,463922444504735766),(1109,66498963579883003948712076),(1110,51682885394454),(1112,1144045712428294318),(1114,4353927054535982620742),(1115,14295760960),(1118,119303454769224),(1120,1040450275608436886),(1121,572017632124526614),(1122,436895897662758932),(1127,8117540287063462060180),(1133,139100301197364),(1134,16979230772),(1135,69827176415294),(1136,262470492037476332793191841836),(1138,1153027620231151785),(1139,968384434159108228),(1141,1228863),(1143,47834460618772),(1145,8560262140434176327816),(1147,1153060607593390268),(1148,1153060606586618013),(1150,17114325164),(1153,468430992873914404),(1154,88521222914112),(1156,572022030372397118),(1158,382843355748802580),(1159,53330676514864),(1160,15503532182),(1166,1044941227764793480),(1168,1153060605781213341),(1169,292763115253374996),(1170,7969952819276588228756),(1172,972888031169265809),(1173,972865490979455109),(1175,69823350833184),(1176,69825498456112),(1178,2150190453584585897409895756611588),(1181,569517707998561919609278218388),(1182,69825498578976),(1183,3837377660034230853670),(1184,572010484829167686),(1185,436895898602479645),(1186,3726683695789549985833),(1188,8412616123095850721344),(1190,454914145604223049),(1192,69825498677328),(1193,414377898519330836),(1194,8412616116498780954676),(1200,1044931881915711623),(1201,436895898602676292),(1202,436900846605959197),(1203,3726535066004918345748),(1204,62870636653085369849487502),(1205,7674624745369370738828),(1206,1040437078246555688),(1208,1134992874514653269),(1209,463926292795432998),(1211,69825498677277),(1217,127008023060627),(1218,68010194893611054185111712),(1219,761196308493156485),(1221,9445804950009323200717),(1222,1148544912331448513),(1223,4058752127208035762198),(1226,118761685827731),(1227,1153061707440644286),(1228,140202833797313),(1229,106115557138606),(1232,1630343),(1233,463918595878494230),(1235,126458334470312),(1237,77380587521266241387438240),(1239,9445746397715736682656),(1240,9445746394417134690464),(1241,126456589303976),(1242,126456589328552),(1243,972888031169323141),(1244,139654889914463),(1245,1359895),(1247,118757994446981),(1248,140750441906336),(1250,69823350931488),(1251,553998283530739753),(1254,126457259827241),(1256,51682885672982),(1258,127008962560166),(1261,1958063),(1262,1433750),(1264,1148541614534877334),(1265,11141300287),(1267,17114169494),(1268,468430992873930790),(1269,17114341526),(1274,8560081978854747472005),(1275,1135032463845400645),(1276,571992890360987677),(1277,17282012711237326575327518455906025508),(1282,8560262138231797121156),(1285,1148541614803321039),(1286,138553767559273),(1287,3394583752918373408805),(1290,454896551270432809),(1291,743151119899574340),(1293,118210788769887),(1294,69825498677280),(1295,869298093987987519),(1296,53332421550112),(1298,17614238560735380151424584671998345233),(1300,53332421550148),(1301,572010485097603104),(1305,981897982156210240),(1306,8523409190730717511876),(1307,1144034165945630846),(1309,69826908004411),(1310,4362461201),(1312,572022030170726447),(1313,752705931634138946563052240912),(1314,633896634412110201894426558526),(1315,17614238548355979832402798062946484240),(1316,4021795574921199894572),(1317,4021795576570601553969),(1318,139100301328436),(1320,572022030170824763),(1324,140204713033950),(1325,140754603008222),(1327,140204712902846),(1330,4353900032388327940143),(1332,106115557138460),(1334,486445941273698372),(1339,69825297129531),(1340,17248010304),(1341,454899300049461268),(1343,140203236450505),(1344,56631627014151),(1345,3837359659931050491912),(1346,436900846203305999),(1347,108312969494662),(1349,60480052568102),(1353,1144030860094988372),(1354,468429892288651341),(1355,981901280825409620),(1358,76471494859125663271723153),(1359,12064648055249806393410),(1361,14905446628855839596585),(1363,15571148975),(1364,981902380337037398),(1365,21103644601263457654040081686669410348),(1368,118761685852295),(1370,139654888955999),(1375,7822068058931142991945),(1376,97315302678593),(1377,70125667467949770584162437),(1378,574473094970082794893888102536),(1379,8560262142083443769477),(1380,574473094970082798742581878982),(1383,66498484090639526938181777),(1384,35667149065325183559393312),(1385,4353900032388126875727),(1390,515044718053547161499015979150),(1391,436900846606229533),(1394,1035950524204638342),(1396,140754603065516),(1398,3837377677628094857224),(1400,69521536635570077278847113),(1404,14899937495),(1407,14497276102),(1410,8486475169636828758150),(1411,1004356048922083357),(1412,67707742059738821945376916),(1413,1153045214430568608),(1414,572010484694515741),(1422,53332153073729),(1423,720662262109577349),(1424,463922444504834070),(1425,1153052362329686097),(1426,4021795574921199894565),(1427,3837377684775725768740),(1428,9445795942809799827632),(1429,454914145604149268),(1433,53332488675357),(1434,9445746397716005183689),(1435,8117540287063193264261),(1437,47834460635158),(1438,591805464962424588981524570308),(1443,69823350833169),(1444,1153061707440578750),(1445,382841706011574301),(1447,968384432145875092),(1449,1139540462862344349),(1450,66498889919009148548333701),(1451,118761685901462),(1456,1153061707239088283),(1457,122060287959175),(1458,53330676531248),(1459,9445746397716005191837),(1460,70125667499474967975755911),(1463,77380661308244735987212496),(1464,127555161366663),(1465,972891882211803305),(1466,9445804952206936891567),(1467,1139534415481462938),(1470,7969930299079227113605),(1471,9445746397715736690881),(1472,59380540940324),(1473,436884902144081949),(1475,8560262140434176311432),(1478,8560302678878136598664),(1480,118761685328007),(1481,53332622778385),(1483,972888031169265799),(1484,118760745992327),(1488,87970997665813),(1489,108308070047764),(1492,1648386740299874343),(1496,572017632325853246),(1498,292763115857453076),(1499,1144037465621381325),(1500,126459138875433),(1501,69823350874141),(1503,127008023060630),(1507,53332622876701),(1508,69825498619933),(1509,123314344747336099095494722),(1510,972895727750660231),(1511,140754603008190),(1514,463926291520200745),(1519,127554691563655),(1520,1144032512986611838),(1522,954862087519248519),(1525,972895729160028307),(1526,1013427027099844741),(1527,8818336396986193051784),(1528,139652338819167),(1529,1144031959606591520),(1531,85771571437601),(1532,13429698115552707969092),(1535,53332622811168),(1537,69825498456124),(1538,1144037465621504206),(1540,144294679032498808326202026140991415001134),(1544,8412679160296561352741),(1545,1135017066924613713),(1548,1071984268623061157),(1550,2028404386586195586886435954900998),(1551,32038674249289998237229062),(1553,1008926177124515936),(1554,9445872507302469804233),(1556,122060287959187),(1557,9445872504003733618864),(1559,454892702778335252),(1560,17047535735),(1561,3726625148993387438100),(1567,7933005263191206428817),(1570,120960574890117),(1571,66498890031625530464845957),(1572,468429893160902701),(1574,140752589430972),(1575,1783483730917580844),(1579,1761446),(1581,118761685516423),(1583,1761470),(1584,118761685516424),(1585,15089914069593136472110),(1586,8560257638483816398993),(1587,972894628238917765),(1590,9408911464061128679632),(1592,16980123808),(1595,16980385985),(1596,65289336770478926436827270),(1597,118761685573767),(1599,91816603738213),(1600,860257355735769179),(1606,463926292795170823),(1608,1153060608667254845),(1610,436895898468458528),(1611,14905541226988472623148),(1612,292768064666312721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518309 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4222ec54f0b3d 0x1ce43fc821f09be 0xe6e334839a8b3f 0x15ea437c61d0799) (w 0x2eda29bc5370d9e 0x91c2c546cf8832 0x1fe410f849909be 0x259446d488d8e72)) (q (w 0x22662c387f4912b 0x5ea44fc79d12ca 0x104400280990262 0x1fb204cc5bb03c6) (w 0x168c3038b5306ce 0x50404c81b90526 0x31243778701113e 0x18841bb87150e76))) (q (q (w 0x22d422f833d17fe 0x6242b784ef09fe 0xe6c3ff87ef0ae6 0x165c33c83d30772) (w 0x19a43fd83d70ffa 0x1a5439c853d0efe 0x15be44286928133 0xc5c0bf861318ee)) (q (w 0x167c24c82470b2a 0xf4c04c87f9043e 0x1e7204cc7390996 0x1fd40c489650c72) (w 0x15943d0866b0ff2 0x14f404c88050d62 0x72a04cc77f0e72 0x15f448483771812)))) (q (q (q (w 0x153c19d833d17fe 0x18741358a59100a 0x1fbc45a845f0b76 0xee41cd83e90ffe) (w 0xf5c3fe85970cf2 0x22340c486690ff6 0x1dfc39c83d30132 0x77404482868397)) (q (w 0x8d445a85bb0c3a 0x1a4c09b861505e2 0x1f1418b85250a0a 0xee41cd8141035a) (w 0xf5c3fe85970cf2 0xf6405086690ff6 0x1afc39c83d30132 0x2252050c1cb0fda))) (q (q (w 0x187452c88050a9e 0x19a43fd839b116a 0xf5c3fe86790772 0xf4c04c888d0312) (w 0x2843ce877f0e72 0x28623287388133 0xad42fa8a170429 0x7744f441378106)) (q (w 0x102c1c98597026e 0x1fec1cd85f50106 0xf5c3fe83b90cd2 0x2842658099093a) (w 0x1ac457440838e72 0x17fc30e8ac1100a 0xee415b82af0fda 0xf5c3fe85970cf2))))) (q (q (q (q (w 0x26433487fb0e72 0x24f209bc0830fa2 0x62c4988bff1812 0x1ffc3f7831709de) (w 0x28429e8a7707d2 0x1fb42ff861f0c42 0xee404187d10d7e 0x19e433487fb0b2e)) (q (w 0x201439c83d70ffa 0x28435886cf0d62 0xcf41bb41ad8ae6 0xc5c31181b909de) (w 0x181c3098a6d0b46 0x1fbc45a861d0c9e 0x165c33c83b90736 0x1fec39c83d70ffa))) (q (q (w 0x14f404c849d0cd2 0x4dc04187d10142 0x161432741b9835a 0x6e440287a10c26) (w 0x19e41dc8137035a 0x1fec1eb87fd0b2e 0x28404c849d0cd2 0x20e04187d10e72)) (q (w 0x15ba09bcc911389 0x1f9c0bf88050c26 0x91c2ca89e1062e 0x20c3fc821f0b3e) (w 0x127405084cd0996 0x20e39c83d30132 0x149434980ab0065 0xce17088f90602)))) (q (q (q (w 0x143c04cca9512a1 0x20c57f87388143 0x2962041c73909c6 0xdc2055c62f0ad6) (w 0xe544b141ad94ee 0x72e2f186008373 0x1a143f683390e19 0x1e7432a869716a6)) (q (w 0xfc4283851108b6 0x152c23b87610aee 0x1ffc3f78a490c16 0x181c04187f30cee) (w 0x2c9c2d082430142 0x20c3f985db1452 0xa1e312869a8143 0x141e883f10aea))) (q (q (w 0x1b9c398876301c6 0x16383873b0e26 0x11dc34b845b07e1 0xf441f940e38a96) (w 0x1439880010036 0x154428880e30e76 0x19842cb81b9129a 0x255451480a10cb6)) (q (w 0x1ce425e87ff0fde 0x1fcc3fd85db0cee 0x28646e80058106 0xc040bf8613026d) (w 0x91c3a884870fda 0x1fe410f847318ee 0x20c3f985db0142 0x162a050c7390ff6)))))) (q (q (q (q (q (w 0x91c2b287190c8a 0x4de358873908e6 0x42c15f89650f39 0x2be429e87390316) (w 0x1a4c3fa801d0fda 0x1ac439c86130cd6 0x28440281370ff2 0x1fec04187f30bb6)) (q (w 0x1ad43d0871c8373 0x1ce404181b90602 0x6e605088050d62 0x11ec23b8a490dad) (w 0x743f681910afe 0x8d411b86150d26 0x1fbc277850516c2 0x18c404187f30bb6))) (q (q (w 0x87e28886b114b2 0x1b5c1b18a291495 0x1fb40c8857f08ee 0x184c34982fd003a) (w 0x1e74288821f0602 0x297c31883310066 0x1ac42ed87ef14b2 0x2b7a10fc0830fe6)) (q (w 0x91e00e87ed0a7a 0x1a4c12381e90f39 0x255410f87a10c26 0x1ce40dc84dd0fea) (w 0x201409b87f90d62 0x20c3f985db0142 0x14dc3d041b98ff6 0x141c40287390a7a)))) (q (q (q (w 0x135c08a84ce843f 0xba617487ec848f 0x1b5c1688a291649 0x15ec2bf845308f6) (w 0x1e7417481910603 0x87c52c86310066 0x141c29987f512aa 0x1ac409b87f90372)) (q (w 0x176c3f780a1100a 0xce3fd80830fe6 0xfc41fb804307a1 0x152c23b85768143) (w 0x6e65c987f2826f 0x9c210fc10d05bd 0xca2138c53d0a9e 0x8ca174c2b70d86))) (q (q (w 0xadc062423381ea 0x8fc2d343298346 0x325c5208364847f 0xd8e0cf858c8673) (w 0x2fc0618197012d 0x340768092812f 0x114438b40938336 0x41c08187668187)) (q (w 0xbd4125827486e3 0x1d221cdc21104eb 0x7c1d144518cf6 0x13043308410803f) (w 0x5643d343a38986 0xf6c18e445390b2 0xc761ef831c87b7 0xf7e3ed802f0fb9))))) (q (q (q (q (w 0x113222dc1870f19 0xe6436b40af815e 0x3ac07a842088e7 0x10062748400890f) (w 0xe441c785e9080d 0x133e1d48b868997 0x19e43e48ba91169 0x14ce29485c68a0b)) (q (w 0x1c6229bc10b0fe1 0x65c146456f8ac2 0x161636186ac851b 0x120a2c5c1a70d75) (w 0x17bc441448389be 0x168e2ed8aec8b3f 0xb42061c6810185 0xe2425542d18732))) (q (q (w 0x10c621887b88713 0xc7a255cb571275 0x9dc051431f8cfe 0x102205ec0c5017a) (w 0x223a13bc08509d6 0x221a2ddc8530bae 0x85a2e3c88f0ba2 0x132a2ffc0090b9e)) (q (w 0x191c27580851052 0x13022ffc5ff03aa 0xbc33d84bd1372 0x17241dc86950946) (w 0x1ed2260c0090b9e 0x172640180df0192 0x2be30780af0361 0x274415680fb105d)))) (q (q (q (w 0x1264361855b0b7e 0x16fc18f881a8b7f 0x130400485cf0946 0x1ac40d431f805e) (w 0xe1a035c02f1006 0xb340dd83cf04d2 0x166c17d82fd05a6 0x13bc017883d1126)) (q (w 0x128c25b84b5086a 0x4e441d876e84d3 0x1724044855b04d2 0xf6c1f4867b00d6) (w 0x19c440185ff0fd2 0x76c017860f008e 0x2a9c18f8611046a 0x5aa035c0090b9e))) (q (q (w 0x6ca09cc6c3034e 0x54009800f0722 0x5cc25a4269946e 0x5cc3148c6c82e7) (w 0x183c05785070a5e 0x19c40ed82690756 0x126400485cf0946 0xa62057c06b0bfe)) (q (w 0x2bc44d81738d6e 0x2c2a035c02f00d6 0x2be0d3813909fe 0x20fc2bc41db8d86) (w 0x1fa45b98671085e 0x223c2ec84eb1076 0x2425684bd0932 0x9a6211806b005e))))))) (q (q (q (q (q (q (w 0x11c1d5837d0631 0xb5a14cc6a70c5e 0x6c42cf837d0412 0xa642b380470756) (w 0x66c3da42098d6e 0x206c5028bbb051e 0x19c42c280851006 0x226c1f484eb1076)) (q (w 0x1fa413485cf0412 0x24035888f0bb2 0x34c27d406b805e 0xe4c59d88ef01f6) (w 0x82621782410772 0x90644385dd0fd1 0x1ac004802f0412 0x826188834a80d7))) (q (q (w 0x9a63d285d70f5d 0x16e03584bd00b5 0xa3e42985e10fd1 0x24017806b00b6) (w 0x1ac004802f141a 0x24017806b0b76 0x1ae1c88afe80b7 0xa6643a8bd510ed)) (q (w 0x21a416bc02f10b5 0xc7e23d8c9485f7 0xd2e406805b101d 0x21721bec10b13cd) (w 0xf3e01783878cd6 0x13840cf853102a1 0x16321edc02f10d6 0xe1a217c48b0ac6)))) (q (q (q (w 0xf3c435438787b6 0xf6e0cd8442879f 0xc9440a81871389 0x159444883db05fa) (w 0x2d9c1e783870f22 0x132404a41878a62 0xf3c2988751030e 0x2561e784e10d7a)) (q (w 0x61e3f4866b0fb5 0x9b6133826d0b79 0xfda192c5df07f9 0x1ec2ab438793ee) (w 0xff6085887087b7 0x1f44fa443580b6 0x130627b889a8887 0x2402d85ab10f9))) (q (q (w 0x130644d84c1111e 0xe601c8bc70f69 0x250c3da81990625 0xe412086711006) (w 0x2425184c11036 0x16c43e889b0a8e 0x18fc50f8bb08073 0x66417285c30c3a)) (q (w 0x250c4a087b50772 0x128c3388aa71006 0x1b1443e889b0b9e 0x1764447805b0072) (w 0x130600482410fd2 0x16c43e84fd1135 0x25843b744c98f6a 0x261c58480e702f2))))) (q (q (q (q (w 0x13240cc88a101f6 0xe436284c10566 0x12b425e889b0a8e 0x173c33d805b10fa) (w 0x3a43b740398012 0x9244f344c181e6 0x1dbc1108bdf16e2 0x85c01b85ba8493)) (q (w 0x191c2e340378b9e 0xdc0e681cf0492 0x2c8444740378b9e 0xdc4f384c701f6) (w 0x2402d887d0a92 0x75410d40378072 0x223c2ac81b2842f 0xdc3f482410bb2))) (q (q (w 0x128c33d80090072 0x1b2201bc05b10fa 0x88201cc0d301de 0x17a41f34249936e) (w 0x1dc036876e8947 0xdc3378862898f 0x1bf443842418482 0xa3c2ec888f0482)) (q (w 0x4143b742418fd2 0xf843ca428f8212 0x13de609857e8993 0x153423985530afd) (w 0x221c506857b0a86 0xdf411b883d0ce2 0xdc438881b0316 0xdf61f4867310c6)))) (q (q (q (w 0x7643f481970991 0x3bc17183cb0ce2 0x277428385110f6a 0x21c408582dd0662) (w 0x7663398863006e 0x62c2bd853d15f1 0x88c5a742e389c6 0x218c01b88710216)) (q (w 0xb8c42942238ce6 0x21c440d81d906fa 0x7663398863006e 0x572171c6711419) (w 0x141c60980ef032e 0x2b7c2bd857d0f6a 0xbe417a867310c6 0xb744ee822b046a))) (q (q (w 0xdc43883e90216 0x206c0c5867310c6 0x8ae0ec889b0a9e 0x214a17acab515bd) (w 0x29e21bec2230456 0x159443e837d06a6 0x21c434a86a90d5e 0xf2e3398863006e)) (q (w 0x134c0ec843510f9 0xdc43886a306da 0x31a1b6c67310c6 0x159443e837d06d6) (w 0x21c41e5836d0d4e 0xdb63398863006e 0xdf44cd837517dd 0x494094843510fa)))))) (q (q (q (q (q (w 0x218c16a836d02f2 0x140c09e436d8ce6 0x4f626982f702a6 0xdb408280d117d6) (w 0x19cc431803710e2 0x4f4068415385aa 0xdc438812502f2 0x4f616a867310c6)) (q (w 0xbde55a896514d1 0x4f421a887d06fa 0xb54339886302fe 0x4a45f58178827b) (w 0xdc4388153027a 0x31a09ec67310c6 0x226c0ec835314f2 0x304c3388386818f))) (q (q (w 0x214c171805f00fe 0x54e33988630446 0x2ad41be8bc714d1 0x19cc43180c70d2a) (w 0x19cc17b8862818f 0xdbc3da42f782fe 0x2fbc1e5436d9826 0x266c1b5837505ee)) (q (w 0xbde16a80c706fa 0x138443e80c7023a 0xdc43882d5027a 0xdb2063c67310c6) (w 0x8ac0bf81a30332 0x19cc431822310a6 0x4f40a9811e827b 0x218c01b8871051e)))) (q (q (q (w 0x4f606381d10ce6 0x1384092820b043d 0xa3c3b7813d10fa 0xdc43880c703a2) (w 0x25c2063c67310c6 0x221c1be82d10332 0xb8c17b81b503a6 0x21f408f822310a6)) (q (w 0x424038812509c2 0x218c01b8871018e 0x44608880c78ce6 0x138443e82f303b1) (w 0x3cc1478111024e 0x21c406380e902f2 0x4f63398863006e 0x54e25284a701b9))) (q (q (w 0x226c01c84b9026e 0x138443e8511027a 0x1dbc01d8111024e 0x3a43da828f02f2) (w 0x31c06980ef01e6 0x21c4449822310a6 0xe63398863006e 0x31e25c81530969)) (q (w 0x131c6098ab50aed 0x4dc06380d3023e 0xec008889b1126 0x214c01b88710212) (w 0x2f32074c67310c6 0x424074887d09c2 0x19cc431803710e2 0x4242718b9681d3))))) (q (q (q (q (w 0x1ed4288887c81e7 0x47c09380ef09c2 0x19cc431803710e2 0x3bc02a82de81df) (w 0x21c408480f301d2 0x3a63398863006e 0x195432d86850b11 0x11ec26b853d0d36)) (q (w 0x28a42d183f70772 0x21f4429888713ee 0x1384271805f0ce2 0xb74091811f0662) (w 0x19dc07484c10216 0x21c441e88931136 0x9043398863006e 0x27ac0ec40e98072))) (q (q (w 0x218c01b88710216 0x3a443e80ef8ce6 0x138408289e081e7 0x218c01b83fc8223) (w 0x3a409ec9e10ce6 0x218c01b887109c2 0x1ed2074c0f30ce6 0x6940cb887d05ea)) (q (w 0x226c49782970f2a 0x1fa407780f382fe 0x206c339886301d2 0x4f407940ef8072) (w 0x206c077887d09c2 0x19cc431803710e2 0xe601c80e90fd2 0x1ed40bf8b0709a5)))) (q (q (q (w 0x21f401b88710332 0x218c0748039034e 0xdc438810b0ce6 0x13da077c67310c6) (w 0xdc43880ef09c6 0x1ed428881a302fe 0x21f433988630332 0xe60748039034e)) (q (w 0x2fca074c5d114d9 0x10aa077cc7102fe 0xe6425c85510876 0x4f60f6891c81e7) (w 0x24a20a9c0831005 0xeec54141798346 0x74e4ed89b283a3 0x2b0a0ecc2af0545))) (q (q (w 0x20463c420b80fa 0x11dc2be422387b2 0x906047896a8457 0xa8e1ee856309a1) (w 0xa8c019c6690065 0xabe3fc88030e72 0x1fd4002859b1499 0x161c40182af100a)) (q (w 0x2444085874e800b 0x142cc8802855f 0x1a4c231864e85ab 0x18a440186b10c2a) (w 0xd941b0828905fa 0x23f41a487ed0316 0xb8e00282d50662 0x226402d83ed0fed)))))))) (q (q (q (q (q (q (q (w 0x1dfc17187f9000a 0xd243f687d104ba 0x1415782d50662 0x42c27084d2800b) (w 0x158c0198802855f 0x8ec0d642d5855e 0x6b619d89311806 0x2014019c0ab0065)) (q (w 0xc7c51087ef035a 0x54c3f9818b1006 0xb543fc80050ffa 0x20140198802800b) (w 0xb543fc80050a9e 0x1fdc39c8036800b 0x3b405c4005800a 0x97c13285bc8067))) (q (q (w 0x2e633c826d06ca 0x6e2002c0051131 0x1440182710106 0x1436087ec8107) (w 0x20e041877f1006 0x200a03ec07d042d 0x1fe400287ed18ee 0x10fc25d40058106)) (q (w 0x54e29583628107 0x11520d6cbc70f51 0xcf45ff857d0476 0x271422e8a411212) (w 0x6e619d818b06ca 0x2cf210bc567135d 0xd241c082ef0c7a 0x9b64da83808477)))) (q (q (q (w 0x822138c59910d5 0x5c2104c4990bd2 0x14b455441718932 0x159c55442d58a3a) (w 0x144443142e38ac2 0xb5e33582d685df 0xbce438803710c5 0xbd632983a10c95)) (q (w 0x233a17bc56909a5 0x110c30d433d8a4e 0x17d4594807d0416 0x12643618c770566) (w 0x82e085882e80fb 0x2ca432785e903a5 0x74e24c86c306ea 0xd8e2f483d7158d))) (q (q (w 0x158c24187050a75 0x9f445884190846 0xdbe3618c4c86db 0xda412b836d0c9d) (w 0x1b0c63b8089068e 0xa844d943698932 0x1b0c0e9838086db 0xdd612b820a83a7)) (q (w 0x3241b4836d03a5 0xd8c4cc840f06ea 0x1b0c26f807d0932 0x1f41b4836e80fb) (w 0x137c1b180c91332 0x19e4435407d8932 0x128c03441d38cf6 0x2c275807b171a))))) (q (q (q (q (w 0xd8e03e83ad0832 0xf9c01485e91719 0x3c28d8c470976 0xebc272800b0932) (w 0xda61ea8a348053 0xda40058ae50271 0x2df427283af0052 0xa624c84e5075e)) (q (w 0x69c2ca80c90a75 0x31dc24c86c303b6 0x21cc02d88648193 0x32627580c883b7) (w 0xa603e83630052 0x1f63d4805b0f4d 0xd8e554805b152d 0xe3c0b881a704d9))) (q (q (w 0x2d2400980150412 0x5c6361834903f6 0x13940b885710271 0x15402982d882e3) (w 0x35c243812280a7 0x139463b81a7045a 0x1b0c05780c902e2 0x218418b40af8052)) (q (w 0x32626f810d132a 0x43c3d886370025 0x32403540d789be 0xa405780d709be) (w 0xbc430b86a0815f 0x10641a18089068e 0x193c4cc827c81af 0xab428a86170bd2)))) (q (q (q (w 0x1264361882f0452 0x43420d41718832 0xcf20b8c171021e 0x16c42e41fb89ca) (w 0x263411d420990d6 0x4e45858571088a 0x126436181a709d6 0x2bc0b8841d0832)) (q (w 0xa663b88530052 0x5fc1a48a1d10a9 0x1e94288838306f6 0x2bc1918852815f) (w 0x2c3442a40af855a 0x5c6472840e8273 0x14440858b33108d 0x2bc35f88528453))) (q (q (w 0x2be3d28229105e 0x8a60cc8c7110a5 0x2be0148849015e 0x214a116c66b10a5) (w 0x8b4422423b8b32 0xe400240af815e 0x14542f480d68073 0xe206bc349091e)) (q (w 0x269a01cc0050cda 0x17e443384e30dfa 0x71c23280ee84db 0x9b428386bf1242) (w 0xbc404480d70052 0x19ac05786bf0686 0x1afc04486150d26 0xbd4042813c81af)))))) (q (q (q (q (q (w 0xbc430a80d70bea 0xd0c35f80af0112 0x35e1a382eb068e 0x219a09ecbff0a31) (w 0x35c0b8426d8bf2 0x144442b42f58d7e 0xee426180ef0f52 0x1a4c5f886411592)) (q (w 0x1074280826d188a 0x42c08a8113140a 0xb7437a813b01f6 0xdec15682f1071a) (w 0x1afc3348c710332 0x35c01482f50bd2 0x17a455340ef815e 0x21a460882248227))) (q (q (w 0x6f41ef413b8fba 0x4ec33582d71702 0xbac0898c5f079e 0x9b43de864e8277) (w 0xbd616b886885e3 0x21cc3ee89c70d2d 0xbc46188648647 0xbd407d83230cd6)) (q (w 0xbc430e827f05b2 0x317c0bf826d17e2 0x30c409d860718e2 0x1afc05780290226) (w 0xbac15082fd01ae 0x1a24334803901de 0x2be05780ef05d6 0x2e044818437003d)))) (q (q (q (w 0x16c420a8334803f 0x3be24a859481af 0x1ea2089c5310d25 0xda09dc7a7005e) (w 0x14fc2624037805e 0xa86339800484ff 0xbc63ec83990fb5 0x3ba191c46b158d)) (q (w 0xbc40740ef833e 0x15ac353419f901a 0x14bc07743358c66 0x9be1d7826e81df) (w 0x163c246855f016d 0xcf63a584df0b2a 0x48a1a1c0f11249 0xd1e08584e301da))) (q (q (w 0x1f721b4c66b07bd 0xda43f4436d806e 0x1fa21b4c7eb0f06 0xda41f48695015e) (w 0xbb6176832286df 0x15d43898763050d 0x153c0dc432388ee 0x14b41d841b98cee)) (q (w 0x1aa21bac9b1016e 0x8aa1bec63116ea 0x15a438e422b8a8a 0x9cc16643878846) (w 0xd841b38261028e 0x224c335885e84c3 0xe3635f872884e7 0x162a1c7c1850f4d))))) (q (q (q (q (w 0xb0407c43a188c2 0xec6336800481f3 0x121ddc2c10ce9 0xb040eb40058ce2) (w 0xcbe160832e83af 0x179a1e5c2c117c9 0xb040ad43dd8582 0xb0629b811e82b7)) (q (w 0xb4a1c3c4e1070d 0xbca012c0e1004a 0x3ac0fd43df98ee 0x311403540c98192) (w 0x32606484df1562 0x146c2938741008d 0xc5a023c0c90a52 0x2112064c51d0a5a))) (q (q (w 0x240c42d41fb913a 0x103e26f89e087fb 0x28ca20ec5690d4d 0x1f5a215c3170d16) (w 0x10d62b2858b0882 0x10ee07680e70835 0xc1c3d4811310e1 0x6d4593411385fa)) (q (w 0x1aa413a864a887f 0xd242cc88708887 0x203c00e887088ab 0x1ae41a4845502e2) (w 0xdc0c34455901e 0x117633587e8830f 0x2b3a230c0430da9 0x6e43e944638a6a)))) (q (q (q (w 0x120e0268c1e88d7 0x282243c6690fd1 0x11ec1f8448d8e5e 0x37c1874395872a) (w 0x15542ae84168947 0x31e21480c68983 0x14bc28f8741016d 0x131635e87e88987)) (q (w 0xcf6261819b067a 0x1f543f2836f08d5 0x1d52235c33d0fbe 0x4d62b48b63026a) (w 0x184c47c837d05c1 0xd1c09a80b7091e 0x1fac3f486b10156 0x21ba09ac4e308d6))) (q (q (w 0x1fa43898a590e5e 0x15fc2be850f0a7a 0x117c25e87d50fca 0x1f842cb845d0fb6) (w 0xf321a3c679090e 0x1cbc3b1846b8c4e 0xd1c54a84c38e26 0x19e451e8a2108be)) (q (w 0x29fc3f183c90b2e 0x1f4c3be81b90fd6 0x4d40bf8199032e 0x11743ed87d50fca) (w 0xfa425e84870fc2 0x130a09ac33d0fbe 0x2a5423c8a3d1442 0xf242cb86790afe))))))) (q (q (q (q (q (q (w 0x6e43f58a7f0fc6 0x11743ed87d50fca 0xfa425e84870fc2 0x2a545698a46868f) (w 0x1f941e486790afe 0x165c22e87db0faa 0xf2624387e10fc6 0x6e41e48a7f0fd5)) (q (w 0x1f543f2818b068e 0xd1e1b787d307d2 0xcf43ef81350a0e 0xcf6389848c826b) (w 0x15a4349846d0d55 0x23e405b83c98a4a 0x1fa435880ab03d2 0xfdc02186c6816f))) (q (q (w 0x71454a83950dee 0x8601084a71492 0xb420e2c245047d 0x196c071423f941e) (w 0x9162d385a51492 0x19840718a490b41 0x91416484b70cba 0x7141d8823f0a1e)) (q (w 0xc8c05042459452 0x1d0c2d0872f0cb6 0x2862878a490e26 0xefc30584290eb9) (w 0x11dc32d83f10b42 0x28628780a101c6 0x1b5c09b80991491 0x243441081c10142)))) (q (q (q (w 0x19dc25e87d50fca 0x1f6c24387e11452 0x844a6409988ba 0x28a436b81370972) (w 0x38c191833c8043 0x1684239865b0a1e 0x38e51486770e86 0x19dc12280990761)) (q (w 0x1f8417887d50ada 0x11743ed87d9090e 0x4d405b87eb0fd2 0x2de3a883748133) (w 0x1fa435e819b09c2 0x4de243856c826b 0x12dc0e0c4a51491 0x199c27a8a48848b))) (q (q (w 0x91416381c10966 0x4d43ef41c18486 0x11743ed836d0132 0x4d64fc83b08133) (w 0x2dc0bf80990f36 0x1f7426f836f0fa6 0x1f7205bc7e9030e 0x1fac20781870216)) (q (w 0x2de0c387dd016e 0x5243e987210761 0x1f8405b82f10fd2 0x1e6c22e87db090e) (w 0x4dc18040b78132 0x1f843ea87d905e2 0x11743ed8511090e 0x52604c879b0322))))) (q (q (q (q (w 0x14440c383470fb9 0x2643cd845d0fb6 0x91605b87df0292 0x2cac12180df0041) (w 0xbc409b80e305a2 0x1f4c1b783690fb2 0x2dc3ef8511048a 0x11743ed87d50fca)) (q (w 0x2643cd84870fc2 0x1b6c3f44021830e 0x131401040b78042 0x14441a381488043) (w 0x1f6c05b80210fbe 0x1f7404c879b08ba 0x14b447b4021830e 0x10402685a28133))) (q (q (w 0x38e1cd82da816f 0x4de2f4849d1831 0x11820a4c5d30e85 0x6e1fb83f10036) (w 0x1ed20c3c71b0619 0xbc439424385de 0xbc3c5424590ca 0x108c29c402f8f12)) (q (w 0x20dc01042c78832 0x52440485a7079e 0x21a42ed839905df 0xb02178c6070c1a) (w 0x2d1c3c542c180fe 0x211a180c28903b2 0xec40ac869305e2 0x107c3d4853105c2)))) (q (q (q (w 0xc0411782890d7a 0xf3a117cc77101e 0x173c2e886510c56 0x14f40d2859085e3) (w 0x141c12e869b0f16 0x168423980210cb6 0x19441cc86070bd6 0x58431588470c9e)) (q (w 0x122411782f10676 0x203c33488690d7a 0x11c456e416198ee 0x1e2c0d2816b02b2) (w 0x211c2fa802104ba 0x106430386150e86 0x122411782f10676 0xf3c63b880f0d7a))) (q (q (w 0xc06334886902c2 0x17dc3c581a502d5 0x203c35e81f704ba 0x2c920b5c66918ee) (w 0x211c0a48b270152 0x82054c597104e 0x1a0c054843d02d6 0x193c522846f0cba)) (q (w 0xbc419d844f0602 0x203c35e8489045e 0x21a40b083cf18ee 0xe7c54f40a98cd2) (w 0x1d0c0748683079a 0x194c30e86070d32 0xf3c2cb80a90ca2 0xcec11782f102c2)))))) (q (q (q (q (q (w 0x203c35e882710da 0x113c334886918ee 0x154442340a98912 0xb4c3328c110586) (w 0x37c43483071696 0x19a435e866b10ae 0x17d41f3827681d3 0x84202814304c6)) (q (w 0x2714400833110e6 0x126435e83070de6 0x1e2c0bf81590f52 0x4d43d44143834a) (w 0x14da09ac17f0336 0x79c07182df00f2 0x208417081b51822 0x14c443481130d26))) (q (q (w 0x38c30382ee81c7 0x4d41d880e90f52 0xe642ed86bd10e6 0x21a4423866b10ae) (w 0xb8c18c40e98cd2 0x7a407188f90c2a 0x176c35e87210f52 0x21a433588570732)) (q (w 0xec407488470cd2 0x1c0c0a183b081c7 0xf94074c0e305aa 0x215c4fc82a08227) (w 0x114407480a90306 0x5643d4811310e6 0x15c26a40a981c6 0x3a610d802081c7)))) (q (q (q (w 0x2732089c2b30041 0x15fa09ac83113aa 0x50e0bf81a3157e 0x216209cc1390f49) (w 0x90c2bd41618a92 0x1eac0c0878c82d7 0x1c4010418197ee 0x42414d84d480e3)) (q (w 0x1de2084c3f900d6 0x260c265421b9726 0x1104327422f89c6 0x9de220864884c7) (w 0x30cc257823f1049 0x177411fc4330732 0xab412d429b8042 0xab627083a084b7))) (q (q (w 0x6f449f859d040d 0x20fc2db83708587 0xb560818107002e 0xb52171c18b08b5) (w 0x1dda16ac53700b6 0x1af404c42ef8316 0x1d4c1c281b88133 0x138c14d875885e3)) (q (w 0x1ac3ab873f0ee6 0x1aa14dc73f0ee6 0x1dcc14d876709ba 0x1adc5b7429b8e7e) (w 0x3ce07981488603 0x1aa191c66b0edd 0x109c191874d09c6 0xcf63b784210836))))) (q (q (q (q (w 0xc521a3c5f50041 0x108420d8427067a 0x176c3348756862b 0xda6334876e867b) (w 0x1ac43b682f10ee1 0xda43b7829b0d7e 0x24845e480168537 0xbc43b686bf0566)) (q (w 0xa6c3b783230ece 0x91c58380168567 0xe4418d814b02fe 0xc8c3a686b10ece) (w 0x108420d876f084e 0x1e140cb82c08297 0x34c06c801b08fa 0x1cdc3af8bf9096e))) (q (q (w 0xbbc0af831f082e 0x1db43908a29002e 0xa6c15987710296 0x1d4c1b487570732) (w 0xc8c3b38037070a 0x15cc3b78315067a 0x1ddc270806a802f 0x109c191874d002e)) (q (w 0x5e210841b0ede 0xca0a5c03704e5 0x65c58f4033832e 0x9ce2708434848f) (w 0x2a720cec19d053d 0x138c111429b8656 0xa7e2e885048447 0xe8a159c6b10885)))) (q (q (q (w 0xa9c01042c18d02 0xaa61548020854f 0x820e6c1cd0041 0x17c401042b18562) (w 0xbc62f9802085df 0x8218ac5eb0041 0xad4010431b8bda 0xa7614e8020856b)) (q (w 0x8203fc07f0041 0x1e40104085810a 0x1be037802080f3 0x8203ac0750041) (w 0x7b401041e783ce 0x73e0e7802083db 0x820eac1d50041 0x7ac010420d841a))) (q (q (w 0x84e109802083d7 0x82108c2110041 0x85401042198432 0x7d60fb81f48043) (w 0x21a0ebc1f703ad 0x5c1d8408783ee 0x44c10c40178ede 0x8560f5876c83ef)) (q (w 0xc8e0428347080d 0x5c2195c11701d1 0x5c219ec3490d72 0xc9408943698692) (w 0x19940ca43258512 0xb021b6c2cb0c0a 0x87c00b436f8782 0xdc2015c02b06e3))))))))) (q (q (q (q (q (q (q (q (w 0xef4079437180f2 0xdd60f5801681e7 0xe16154829d0469 0x9be00584e904dd) (w 0xe4604283470811 0x3021cdc6b10c71 0x48a028c0c500a2 0x1e45f643a181d6)) (q (w 0x49c08380168747 0x40c1d040cd819a 0x3340298016820f 0x4a401682d480a7) (w 0x69c2db80f10462 0x4cc00b402d89ce 0x4a60f881f3046a 0x7c60f689bb0c11))) (q (q (w 0x7ce0668071002d 0xe2400080630b69 0x19ac42240638e02 0xb5607380168463) (w 0x6643e389bf18b6 0x31ec58243898216 0x42216cc10b05b2 0x1fc09343a180e2)) (q (w 0x48c5c882d4877f 0x5a16ac10b024e 0x148c59b43cd81d6 0xb741a781f487e3) (w 0x1cc00b8983043e 0x42c092807b010a 0x34609980d0869f 0x2fa099c4410d25)))) (q (q (q (w 0x86420580590892 0x124420c8347056a 0x7261a381c8817f 0x42205fc0bf0355) (w 0xe821fbc00b1722 0x1c3c0eb43a18016 0xeac2f78b8683af 0x103e63380cc880f)) (q (w 0xdc220cc46900b9 0xc1c64c441b83da 0xb7413d81f4883f 0x21f2086c10d043e) (w 0x9ee25e81f584da 0x10860f683150431 0x27aa211c5dd127d 0x160444e44278206))) (q (q (w 0x7ac16f44339346 0x19241598132886b 0x18a42b48c230c26 0x212a099c33514b6) (w 0xf8c26b420d841a 0x7b43e182c7038e 0x96c22582df03d6 0xdec044838d0c2a)) (q (w 0x24820e3c10b0226 0x8c4b3425b8226 0x21d414c8a151516 0xc1c43b88791056) (w 0xc6423f82370cd2 0x10743558a5b0c3a 0xa0a011c26d0ad2 0x216406f8923037a))))) (q (q (q (q (w 0xe6c3d542998cd6 0x27c0118c230532 0x21f413680ab1022 0x27e18a81328047) (w 0x15a420e847f0d55 0x1eac055839b1846 0x120a099c87d04da 0x2a2c45a82e3049a)) (q (w 0x3094329861d056a 0xd1c33c8613091e 0x308c2b48464849b 0xaec53d8849049a) (w 0x1c845a580df0732 0x21e443a8133060e 0x21dc33588590156 0x21f41368023013e))) (q (q (w 0x27e43e86691022 0x11145198521076d 0xf8c08283448267 0x9342718c28849b) (w 0xa662d6824d8ad2 0x26541f180850815 0xb8e4a484b8858f 0x37c2d682c709c6)) (q (w 0x202a163c80d0f3e 0x37c16383471656 0x19ac1d88441101a 0x19a440982991466) (w 0x2ac1fa879f0a0e 0x28cc30982768633 0x20543148315083a 0x19a405581330632)))) (q (q (q (w 0xacc3494133802e 0xc5420e8a330c26 0xb1a13bc0ab0c52 0x144406f80171746) (w 0xb8a163c80d0f3e 0x37c28882c7091e 0xacc31882e10f3e 0xec430988150156)) (q (w 0x2312159c66b101a 0xafc3cf42c781be 0xd1c4a48105058e 0xec440686930566) (w 0x9dc00b866b0c26 0x4141268a32820b 0x5c055813304ee 0x14444a941058cd2))) (q (q (w 0x2052099c1bd01be 0x2ac2b48a5b0532 0x4cc1cd879e849b 0x28cc33583b1101a) (w 0x2ac4098105049a 0x2c92082c0170cd2 0x165c0a489030f96 0x42c1f18344849b)) (q (w 0x2ac13bc56908ca 0xace17e830e8533 0xaa4074834705c5 0x42c03c89e7039a) (w 0x1e7c06f85110266 0xe6c3358813101a 0xa660558299001e 0x4cc18a896d0b89)))))) (q (q (q (q (q (w 0xec4314839b0f3e 0xb1e409866b101a 0x7418882630d25 0x10740098613058e) (w 0xafa131c0ab0c52 0x2034099879f07ea 0x43c5c086070cd6 0x144418742bf837a)) (q (w 0x85610a8c5685c3 0x205415f800b0022 0x19a4055881304c6 0xd1c0f581f68017) (w 0x79c16d401180ea 0x98e33785c680eb 0xdea08ac11513cd 0x1ed406f83490566))) (q (q (w 0x106a159c113025a 0x44c15fc42100e2 0x265420c8c2885c7 0x4741b880170623) (w 0x71a08ec07100f2 0x79c175882f041a 0xfa416f810b04b6 0xb8c0e3c0af0216)) (q (w 0x2ce09980b2841b 0x5a099c347078d 0x3e0078013002a 0x9f2009c52d0a3a) (w 0xd1c0998649053a 0x282c2498a32802b 0x4ce27083870602 0x9f641d8341002d)))) (q (q (q (w 0x2e341d682770a75 0xe4404283d911ce 0x44424c84df068e 0x139c0a641118336) (w 0x9de2f1898a829b 0x9cc1568387001d 0x146c2b0859084e7 0x124c30b864e853b)) (q (w 0xb8e2738b7e855b 0x163c244851b001d 0x139c0d382e310f6 0x41c1d181f285c7) (w 0x5a0f9c4e7034e 0x2ea175c07100f2 0x864128846700b2 0x2ee03f82a701d2))) (q (q (w 0x73616f81cd06e9 0x1be0f5806f0421 0x43e0f5810f05bd 0x6a128c7871019) (w 0x286a00dc0d90962 0x141c62b857b00ba 0xcc41b082fd0d26 0x42c4f3861505ba)) (q (w 0x702153c0ab0d62 0x5241cc8b2708be 0xc7c33488690b2e 0xa9c0e9886b108e) (w 0x2ea0a4c009076a 0x1e54443819705de 0x57c4708a3d14ca 0xd841b282ff1442))))) (q (q (q (q (w 0x223c3da8c5f0662 0x8dc18f8425076a 0x214c179810b13ce 0x2d40a4888f0cf2) (w 0x5260c580390012 0x5242dd86690095 0x5261cd87a48097 0x1b420e0c18b054d)) (q (w 0x70443142a789e6 0x1a440f141c18096 0xb5c4b9829f1502 0x1a54334822b0172) (w 0x1e2205cc5d70782 0x5fc0c9812700fe 0xf043cc80fb0172 0x218c2eb86b110ae))) (q (q (w 0x211442e81c109da 0x42c1a2404b8096 0x10b41ca8a330772 0x25244098a29049a) (w 0x19e440380ab0cd2 0x203440a85d704a2 0x12c40d804b1016 0x21f4358809e8097)) (q (w 0x21dc01c85d70173 0x10fa025c04b1092 0x70c10741938b2e 0x8dc1658c1d0822) (w 0x10cc4f386650cc2 0x1e6407d80fd01fe 0xf0433c88230d66 0x159415740fd90ae)))) (q (q (q (w 0x70e19886f28383 0xbca0f1c1c10095 0x16c0f1820f8152 0x4c349424d8096) (w 0xa7e35b80ab0c2a 0x3c11a82f916ed 0x2ac04c829f0c62 0x83a11ac5c10f82)) (q (w 0x9ac60f429f80b6 0x126c4b9830505fe 0x1e6416b80fd01fe 0x175c42f83b10cd2) (w 0x218c35b88570782 0x934422885d03c6 0x7041a540fd8096 0xda2025c0fd0096))) (q (q (w 0x1ae412180fd803a 0xcf400e82b281ff 0x44c096803901fe 0x21f207fc04b0d72) (w 0x3fc07ec6b901fa 0x73407440ff8096 0x7411a41e393ce 0x12c13980fe849b)) (q (w 0xb94121814281ff 0xda403a8381003a 0x12c35c81130692 0x9cc07f8859108a) (w 0x175c42440758096 0x50e01b845481ff 0x9ce03a804b06a6 0xb045ff84a903dd))))))) (q (q (q (q (q (q (w 0x5840c2815f03f6 0x208c42f812d0f4e 0x21142eb83c110b2 0x217442b81130d72) (w 0xf7c03a804b04e6 0xc5a025c0750096 0x73456280e7017e 0xd1c154832b039e)) (q (w 0x31841a789e705ee 0x12c27180850216 0x2c14c810480eb 0x1a5440d8a790cd2) (w 0x7a41e4800e8017 0x2fe35880ab0736 0x442082c88f0f5e 0x164c1c883d30192))) (q (q (w 0x32624c86b7166a 0x322009c0ab0025 0x12c03a84df0aca 0x1aa404e886880eb) (w 0xcc435886690432 0xd9c1b082f30512 0x21400483470316 0x1ccc3b5846a813b)) (q (w 0x2b4422f841518c6 0x21a40c580c98b2e 0x1a5404e82f30cd2 0x21b4435804b07d2) (w 0x27600481d310ce 0x21a4088c66905e5 0x17440e6c037025b 0x9ce1e7888e83f7)))) (q (q (q (w 0x27603a809d03f6 0x66c04289b70199 0xa7c04e40cd89d6 0x67c179409d80ea) (w 0x218a04ec075013a 0x185428641fb8d0e 0x141c218869304fe 0x62c58e80cf08be)) (q (w 0x208c42f87a703d2 0x31fa13fc8630d62 0xa2435482190c3a 0xc1c5c188430662) (w 0x1ac42cb827f0322 0x21740fd834710c6 0x215c025808510b2 0x27403a81d3101a))) (q (q (w 0x10140e483628433 0x1bcc1b383310512 0x33403e83070306 0x72627586b30ade) (w 0x94c22385a90c35 0x210c144865301d2 0xd1c35b8b8d0306 0x13ac066807d0932)) (q (w 0x203402581c9010a 0x72610c8075013a 0x21740e485d103f5 0xec4179409d813a) (w 0x1d603a809d0393 0x1b7204ec3b9025d 0x10dc524412f8322 0x208c5c083fd047a))))) (q (q (q (q (w 0x5d6158817483f7 0x214213810b03c5 0x93c08a832283c7 0x21421380e9150e) (w 0xd241c08011068e 0x78c1f381130d72 0x44c3bd801106d2 0x1d435c804b068e)) (q (w 0x1d60f68c568097 0x2ac163841d1465 0x18a434a881b14f2 0xbac1c28420822b) (w 0xb7c16d8103069a 0x86602581e383da 0x296a11ec493001d 0xd82127c6b70aca))) (q (q (w 0x18d2129c3650b5e 0x9fe19983371546 0x2b3a14cc0d90f99 0x10a441a429f832e) (w 0xac64df80528553 0x1cda159c3490715 0xb06510831f02be 0xb1e3d280bf10a5)) (q (w 0x32c25b8c2f0749 0x4042148003094e 0xed40bb804917fe 0xe92024c7270dd6) (w 0xaf425b8c2f0a1e 0xc06c84a70532 0x297c53f888e8007 0x1140bd853d0197)))) (q (q (q (w 0xc9a022c6d3126a 0xa660dd80e1065a 0xb0419880490089 0x11601b80b5076a) (w 0x29fc31385bd111d 0x5ec29e854d14be 0x81401f8043007a 0xcc434a82c7008a)) (q (w 0x2884098870d0ed6 0xa6436986f10db2 0x1c2c0c582c10006 0x1c9c1da8333066e) (w 0x86401b80b5189e 0x73406482c2807b 0x62c1b382c1007a 0xed41a986950172))) (q (q (w 0x1c0419983370e16 0x86401b80b5189e 0x11400081e4807b 0x1c0401b80b50e16) (w 0x6c45df8bb88003 0x2f2c0da844f001e 0xfc17b857b03fe 0x138c10c80fb02ee)) (q (w 0x2f2c22b817b0202 0x32c29e857b0afa 0x288416381310002 0xcc40c584250006) (w 0x1c9c375870d076a 0xcdc38586f1189e 0x176401b80b50666 0x21da01fc2190bc2)))))) (q (q (q (q (q (w 0x4b2021c87d0b32 0x17642ee8043007e 0x86401b8331007a 0x2ffc1d284b6807b) (w 0x80429e81bb0592 0xb1c00080cb0846 0xb0400181310662 0x28846278727076a)) (q (w 0x8640c58367060e 0xccc19b870b0de2 0xbca000c037016a 0x8ec4e6403f84e2) (w 0x221a022c2190bc2 0x8642ee8bb90b32 0x2f1c53f81048093 0x402280cb0a7a))) (q (q (w 0x195c33c8043007e 0xe401b8331007a 0xd4c48780b88003 0x17644878042807b) (w 0xe410c8305007a 0x2e2000c3310002 0xf6183835304b2 0x2e01b800b08a9)) (q (w 0x1664005801d02e1 0x206a021c69514f2 0x115402180cb8f06 0x1bfc07e4043806e) (w 0x1a5453c8043013e 0x29fc334888e8087 0x8642ec80450092 0xdc22a8043008b)))) (q (q (q (w 0x601c83310002 0x12619b82a9189d 0x27e37f8a7f1015 0xcc407ec6b7132d) (w 0x16c10780010203 0x1adc5e741058002 0x5de4cc881a82e3 0x41402d810108a9)) (q (w 0x5c410440018002 0x3f610c85d901fa 0xd4c5b280b90071 0x10c01c40b98002) (w 0x206a080c0b90087 0x45400541058692 0x41433483490072 0x2c1a480228017))) (q (q (w 0x86434a80b914f2 0x1ac443e40b98202 0x2d9443340238046 0x2400080b908aa) (w 0x9741f687948173 0x41af82fd046a 0x2410782190172 0x2cd409941018172)) (q (w 0x1adc126801314b6 0x4e22a81770aca 0x2e605c80090202 0x17640008b6510ed) (w 0x214a000c2190172 0x45653f81018cd2 0x178408a8a7f1061 0x2e400081338432))))) (q (q (q (q (w 0x2e42ee81cc8003 0x112000c0010432 0x176404f88150692 0x1160a182190bc2) (w 0x9f2000c0b90002 0x27342b284df1852 0x8642ec82091772 0x4aa04fc0010172)) (q (w 0x18a412788470932 0x8642f085cf013e 0x2e402d80fd0d6e 0xb0438540018002) (w 0x31e4204409f8666 0x20424e810b09c6 0x27c01d82c70bde 0x19a43da87950092))) (q (q (w 0x2d41ac8355004a 0xed4148828b052e 0xb041294025884a 0xed400480b50093) (w 0x88c632409f8432 0x214c2f7849d0216 0x1ed43ca818b013e 0x8c21280250cd2)) (q (w 0x414b83530012 0x62c02440b98432 0x2a140be4049876a 0x2e401c40fd8a9a) (w 0x10c33481048173 0x2fc3d640b98172 0xe7c2f2412b910e 0x285441286630576)))) (q (q (q (w 0x206439b4143837a 0x1bc4510813101fa 0x62c001c09f0006 0xbfc1aa83b5084a) (w 0x50c631872d082a 0x2d400082190516 0xe4212812b0012 0xd4c05c82190046)) (q (w 0x2c1a48022813f 0x27c005c2190086 0x27e21283b08087 0x50c250835b0191) (w 0x19a417d83b10516 0x1154000869505e6 0x219c0e982190012 0x2405a804310d6))) (q (q (w 0x223c3588c2a8087 0x11414b8791093a 0x173c2ec8bb9139a 0x414482190086) (w 0x1401280488087 0x2d40218001022a 0x1608882190012 0x52424b823f0f1d)) (q (w 0x3c309869f0c9e 0x86435880ab083a 0x9631480010512 0xd6c1aa83b50005) (w 0x10543958c6305fe 0x109401288870286 0x2d40028043052e 0x410c828b0012)))))))) (q (q (q (q (q (q (w 0x4dc42340038072 0x27c09d823f0536 0x1e2c43488fd0d62 0xc01f82f30392) (w 0xa2410c8297000a 0x10c31485ad0002 0x2c22a40018012 0x401140038012)) (q (w 0x610c800306a6 0x8642ee81330259 0x60008043006e 0x402d820f0382) (w 0x402d80128007 0x70c3d340018006 0x218c05f83b114be 0x17540b440038002))) (q (q (w 0x1bcc052850b14ca 0x19a43d3885b007a 0x217c43180bf0762 0x62c10c86791046) (w 0x15ec5ff800110b2 0x2164001853d0316 0x1d1a001c00110ba 0xf845ff82530186)) (q (w 0xcc40c58b1d0872 0x1a9c35581610c3a 0x216442f86b10762 0xc000885710ba) (w 0x1600088630432 0x18140fd82c5054d 0x32342cb81bd0826 0x141c061866910b6)))) (q (q (q (w 0x19e42bd857d17fe 0x443186b10432 0x1aa430e84390316 0x443186b10a7a) (w 0x2c740ec8b228017 0x23f41f086150f12 0x1ac4198834d0d4a 0x4c00583b08027)) (q (w 0x864000885d10c6 0x442b8859000a 0x2fc3d340038006 0xcc400988570de6) (w 0x1ac41d885990d4e 0x6f41b640058c52 0x1600288628017 0x400188590432))) (q (q (w 0x1b6414584588007 0x7a450a87a70576 0x181c21b869305fa 0x216c5ea81bd044a) (w 0x218c1f285330cd2 0x86400186b70002 0x218a009c00110ba 0x4e00080130762)) (q (w 0x3c15682750d25 0x16642408ae90a66 0x5cc31486b707ca 0xc000801310c6) (w 0x1764002885c8007 0x1600082190006 0x1adc0b98277001d 0x1442c40138c52))))) (q (q (q (q (w 0x216c0d983d50026 0x17842ee885d108a 0x410c80030bb2 0x203400e88628007) (w 0x1ae41b480010006 0x1bfc0008003101a 0x60008003101a 0x100426a83f911cd)) (q (w 0xe26d810b010a 0x2002c1d501d1 0x3c414f401386fe 0x8e07a8016803b) (w 0x78c26a805d18ad 0x15ac00084dd0216 0x221a012c3e90026 0x19bc25d82fd0c5a))) (q (q (w 0x137400780f1003a 0x2941458168803b 0x32a01ec03d0de6 0xf201fc0010cd6) (w 0x141c00e87b50a16 0xfc0c5857b02be 0x14f44498b930f2a 0x3c335842d0aca)) (q (w 0x4009856b0ad2 0x7601285e1076a 0x1f3c223837d05c9 0x1ae407881990976) (w 0xf615b82b2804b 0x14d407880830049 0x400e82a0804b 0x4335887c803b)))) (q (q (q (w 0x4c2b2801d007f 0x10e26d8342803b 0x116335834310a5 0x1761a38085099d) (w 0x4335885309ba 0x4c2b58569001e 0xccc2f24083803a 0x165c1b08367066e)) (q (w 0x17740de86fd111e 0x19bc40d8887105a 0x10b4022822d0cd6 0x4c2b58569001e) (w 0x20c00084dd003a 0x62c36640458f06 0x10c0c5880a8107 0x943d240438106))) (q (q (w 0x3c26e801d030a 0x4009856b0ad2 0x48404683cc804b 0x100c1ec84cd017a) (w 0xd0c5fb80810922 0x426e80250752 0x4c2b58569001e 0x4022804302fe)) (q (w 0x4c2b58569001e 0xfc00082a1003a 0x1eda009c0130aca 0x7640e8865084a) (w 0x3ca012c0a710c9 0x3b43b8403f878a 0x4e4422404381ce 0x16e40da873c808b)))))) (q (q (q (q (q (w 0x1084021889100de 0x65c1468be1023e 0xa24132825f00fe 0xcdc51e83650f2e) (w 0x1cdc130841505fa 0x96a037c013112e 0x1bc041c81d14f2 0x143c5e5889b0036)) (q (w 0x4c44b857f0a0e 0x4c03a8c308037 0x13c42a6801a811b 0x47a00dc08d0afe) (w 0x1cec063803b0086 0x22c5f088970a86 0x1fc0cb82b5018a 0x11f423b85750f2e))) (q (q (w 0xc7c009801b08ea 0x2345d0806e8037 0x10c041889a8087 0xad4062808b17c2) (w 0x14243cb807f032e 0x11d423e84770a0e 0xc7c00d857d0af6 0x6e1da801310ca)) (q (w 0x96a021c0ed002d 0x42c08f406f8d7e 0x2362a7801a8107 0x1cdc33b83391555) (w 0xa1c1e28308813f 0x8e4165865f0cc6 0x51c1b380070962 0x105c2bd809f060a)))) (q (q (q (w 0x15f423b87370ed2 0x27e33b831f1456 0x1fc04180e70429 0x31404580a7832e) (w 0x1e0403f8197056a 0x55c04481748157 0x22c047828f023e 0x1bc3ca807f0652)) (q (w 0x11d4055808b8332 0x15f423e809f0afa 0xed4009808d0c76 0x6e2046c01b0cee) (w 0x1bc43140ab90be 0x6c04680ab101a 0x6e4432401b876a 0x236411885f0026))) (q (q (w 0x214c03781b91015 0x4c42a884f103e 0x1afc106401b8036 0x15cc009889b003a) (w 0x2ae00d854f003b 0x2e60d186bf0501 0x1e7c3da807f056a 0x27c23a847d0ef2)) (q (w 0x2ac31d857d12ca 0x4c1da801d0cee 0x4c549401d8036 0x21943c987a6813f) (w 0x2e440640ab8026 0x1e2403f82b50156 0x27c2be847508fa 0x11400d801d10c6))))) (q (q (w 0x62c00dc0130036 0x10e0738042803b 0x42c3c08247014d 0x190c05d40458312) (w 0xc4c04587950112 0x1bc0c4810b05ba 0x6c00e817f008a 0x1160e780e8803b)) (w 0x153c045c0130d95 0x1e7a04fc01b003a 0x29e121851118e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089172),(1,118211795820584),(2,8560320671282050932776),(3,15089819494550180372486),(4,6980034645),(5,19608222558516474070673995908772175913),(7,14631420108),(8,110513871708200),(9,2089175),(10,5192925803409894398109158735421480),(11,9798992004),(13,532378297340319150727821066272),(14,532378297340557845359315296296),(15,802216581328720587424027410441),(16,8560081975006121230376),(17,117107988775046),(18,9371900838335818244189),(20,15101075528),(21,968365190423847046),(22,1013427027100016668),(23,1139528367697166352),(24,8117540287063126081677),(25,972863841242325125),(27,712789),(28,52),(30,140754602696849),(31,262474421894980843974458245124),(33,10537312390),(34,8560320671284533985320),(35,123709488275657),(36,262472607915901564077811867689),(37,140203169316904),(40,7674638256168252833927),(41,972881983855280260),(44,13825794191),(45,15100207189),(46,972894631259349032),(49,8052408797934819377209528872771625),(51,468425493705203782),(52,68010047270111171421732997),(53,972895726811005060),(55,139101174210600),(56,9195020328),(58,15503908904),(60,9195003944),(62,1013427578130890780),(63,9731907624),(65,118208238616712),(66,13490004008),(67,7379346223155702169641),(68,12953575596),(69,968359690248134689),(70,968390474627448897),(73,123708816728197),(74,1139537164662710374),(75,515044718053547153251739172996),(76,139103322087612),(77,125355063803968),(78,8818439948437178605669),(79,532378297340319150730639745064),(80,6378258780376274103783398777757384804017788303307751060504597),(82,292758717542432797),(83,64078972100293807741509696),(84,1139534415144861761),(86,139101106634816),(87,139654956851272),(88,141304223498304),(89,628950009164080207415518502941),(90,876630),(91,454910296507867143),(99,8052379083746471807875246555832326),(102,123708548292648),(103,53332488675393),(104,842259452048605331),(107,122106193731489567057715232),(110,262470492295739760873408970758),(113,972895727079465095),(114,3099179116718851145732),(116,1044931881580167208),(119,9445746394416463192209),(123,66498779238544706290983045),(124,7822122130718134927413),(127,1008916274741043296),(128,15369568328),(130,140204645539904),(131,118761551298707),(132,972895731307315332),(134,1035946121661300777),(135,14429511720),(136,15369683156),(137,12953460776),(142,8486470657788246827048),(148,8523170473009478852740),(151,436899197473005597),(154,900828788266180649),(157,1139528367697264668),(158,17614238570642527759756376763237924892),(159,17248821312),(161,257522056684521104214292021289),(162,17114341399),(165,876631),(166,1153045214430666897),(168,9335065932173967360145),(169,68010268680586249578455185),(172,139103322054813),(173,5111711971772292256281481385705525),(175,53331616145440),(178,1153061155536617500),(179,36875705900513246224834593),(181,9298113862039033856032),(188,972888033383858321),(192,123155772473377),(195,14610109570293113913372),(199,436900845800628241),(201,6087893975317026086985),(202,35667148993257142550298631),(206,140750441652369),(207,1139528367697559616),(208,1013431426018943123),(214,7895909078422180773973),(215,544758907138607916221928480809),(216,125907840344228),(220,572015433302425665),(223,238715522013962260),(226,468429891147636781),(227,633902076238748682072006074408),(229,127008962699471),(232,3837359664329499680776),(233,15436791927),(234,125905155432488),(235,5152306513026551402355797151621161),(237,1144038014773264510),(241,17114652712),(243,11745419304),(245,11208286248),(246,15503515688),(247,10884056434532395089986),(248,1040401339219894312),(249,123709353893928),(250,15034138720),(251,1044941227563221032),(254,2213848006566183337993),(260,1035951623716372582),(261,14429986988),(264,792724804889280552),(265,1044931881714614312),(267,9445881507353825239200),(269,5756032722676344234012),(270,3837314620635906121735),(271,14429765779),(272,138548599734404),(273,7933005284632152948881),(275,1751958533056086060),(276,109964116074568),(277,436896997912944672),(279,8523364146483743998084),(280,139101643374664),(281,990910679572619397),(286,123709689569486),(287,633901768509583003671746486313),(288,7674624745370176069774),(289,1135023664799686749),(290,1144053407936053374),(291,86321730297989),(292,76170296534472977101807762),(296,963886881375584320),(302,35738288988177),(304,17614096554156082120668584334258864148),(305,138553901883497),(308,1035937875927834652),(310,139103255052384),(311,70126184003809830262341765),(313,15436791910),(316,123705862881296),(317,15033172055),(319,122105418783589787022729248),(321,139103254118496),(322,16040190086),(323,110621398517237324282839118),(334,77380661308244186030014624),(335,8117490733720443977873),(337,127008694264015),(338,4685896367176086364180),(341,1153027620096704657),(343,15101313239),(344,972881983855313042),(346,11879456808),(348,572010485164728400),(351,127008022855720),(352,122407650382620728362549280),(360,3837377681477190885412),(362,972895727750717572),(364,1035946675981058238),(368,3579051189256885346324),(369,1153045214564884673),(371,77380550686333686760734924),(372,1071986468787331217),(373,9799016488),(374,574474001996506921287833665669),(375,15638241320),(376,128108474212392),(377,16913187028),(378,139103523487844),(391,414377898989232148),(392,8486475169636828897427),(393,140750441676957),(394,15638257704),(397,128108608430120),(398,127558852731015),(402,7121240405116168085512),(403,382843355278901268),(407,1135012671898640437),(419,15638011944),(421,1013427578131185728),(427,16980123805),(430,65289632116567778966773893),(439,88859885128365020432375848),(440,968365188544774184),(443,314470321470415540720478142508),(447,14899929301),(452,118761685786781),(454,139102986444973),(455,954848889419759649),(456,972891882211819560),(464,972895731307307048),(467,11953940565911115702276),(473,66498890031623331374071940),(474,67),(477,138553767657525),(479,972865490509766696),(481,1008892638194090080),(485,954848892909838389),(488,12027736550504854511622),(493,7969898751339095310469),(494,9372085527150213128245),(496,436884902143926289),(501,9371648620261259255829),(504,7969952819826344042629),(507,118761685950599),(511,3837359656632179826705),(512,117111478468741),(515,1031443075682607240),(519,118761551298696),(520,727944410248868925175312482327),(523,15053020595190753755202),(525,1040449720617582632),(527,292768064196550673),(530,436895897461628957),(531,17114341523),(533,4706058835194243242142126646034496),(535,68010194893611054184792209),(537,3800421137436625084476),(538,10067435560),(541,112710479159430),(553,9335007374925397393436),(561,64382863906313925882445969),(592,3800484189480675614761),(593,414377898989232157),(597,69521204589664901857984660),(607,572024229798355023),(608,15053115179580162408514),(611,138548264181897),(616,123709958054086),(636,4685941425714831745097),(649,436891499951816733),(651,21103969179241865334269320676608843820),(652,262471399174598936929398964252),(667,10134519894),(672,8032148671856153285989410246230045),(721,454910296508121096),(729,141304223744096),(731,123709353918621),(733,138553901777001),(741,83021651435585),(765,1026879545892315177),(766,436884902009708561),(769,1026935627428962436),(773,200118431744044),(780,3837251565841264443409),(795,1013428127551529110),(810,69826371108926),(812,69825297104947),(830,8264843976389180268597),(846,5192928265382676990855906528378902),(864,16980123793),(871,139653010940109),(873,1823994134176776196),(874,1842008532686258180),(876,35737685065757),(879,17613609744134317276156616233873211398),(880,69826371108911),(881,1035953271506542656),(882,1035937878343753792),(884,1144040762612105321),(886,572013783363952705),(889,35738289086493),(892,571992890830880815),(893,495452590436827177),(894,15503909065),(896,3252519),(900,1783483730447679532),(904,3350833),(911,3350845),(913,1139534415010627648),(914,292763115588919313),(915,3252549),(923,14942340130748496445506),(925,14610298737421724516418),(930,38387748699819012279222310),(936,9445872500154771898583),(939,1026900988382969956),(946,118207835963539),(954,127008090284167),(955,1008886589873487968),(969,572010483352510493),(977,3984965149811403989012),(985,51133398310982),(989,9445746396616023679136),(991,69521536667095274670841990),(993,1035946126091026566),(996,56631627399206),(1024,35738154770449),(1042,3837377668281373466665),(1046,1134992872366907445),(1047,12953419926),(1048,125357748199465),(1049,32040297616812779986280454),(1052,2150098844208105591415721020260358),(1056,139646433157205),(1057,292763116058705949),(1061,9445877007603427811493),(1062,17047396478),(1064,17046683732),(1072,1013430327178879126),(1085,9445746394417000456352),(1088,29140346839060),(1102,463922444504809545),(1105,69825297276990),(1107,463922444504735766),(1109,66498963579883003948712076),(1110,51682885394454),(1112,1144045712428294318),(1115,14295760960),(1118,119303454769224),(1120,1040450275608436886),(1135,69827176415294),(1136,262470492037476332793191841836),(1139,968384434159108228),(1141,1228863),(1145,8560262140434176327816),(1154,88521222914112),(1156,572022030372397118),(1173,972865490979455109),(1175,69823350833184),(1178,2150190453584585897409895756611588),(1183,3837377660034230853670),(1186,3726683695789549985833),(1202,436900846605959197),(1204,62870636653085369849487502),(1211,69825498677277),(1217,127008023060627),(1218,68010194893611054185111712),(1223,4058752127208035762198),(1226,118761685827731),(1232,1630343),(1237,77380587521266241387438240),(1240,9445746394417134690464),(1247,118757994446981),(1248,140750441906336),(1250,69823350931488),(1254,126457259827241),(1265,11141300287),(1277,17282012711237326575327518455906025508),(1282,8560262138231797121156),(1290,454896551270432809),(1296,53332421550112),(1298,17614238560735380151424584671998345233),(1301,572010485097603104),(1309,69826908004411),(1313,752705931634138946563052240912),(1316,4021795574921199894572),(1320,572022030170824763),(1340,17248010304),(1368,118761685852295),(1370,139654888955999),(1400,69521536635570077278847113),(1407,14497276102),(1427,3837377684775725768740),(1443,69823350833169),(1450,66498889919009148548333701),(1451,118761685901462),(1460,70125667499474967975755911),(1473,436884902144081949),(1480,118761685328007),(1481,53332622778385),(1484,118760745992327),(1498,292763115857453076),(1500,126459138875433),(1501,69823350874141),(1507,53332622876701),(1508,69825498619933),(1509,123314344747336099095494722),(1514,463926291520200745),(1528,139652338819167),(1531,85771571437601),(1535,53332622811168),(1538,1144037465621504206),(1545,1135017066924613713),(1556,122060287959187),(1561,3726625148993387438100),(1567,7933005263191206428817),(1575,1783483730917580844),(1581,118761685516423),(1584,118761685516424),(1592,16980123808),(1595,16980385985),(1600,860257355735769179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518309 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x34c25a88eb1145 0x2fdc085807f0106 0x27c0bf80a702fe 0x6c00e808b0316) (w 0x6e00d801d071e 0x7600980750dd1 0xb7c04181eb0085 0x22e05a81b88087)) (q (w 0x7404fc3b5097a 0x1d437240a78036 0x106c03785ba8157 0x2ac0cc804300e2) (w 0x84a021c01b0216 0x29c021402b8056 0x109403a82688087 0x1c635f81c680df))) (q (q (w 0xafc2b985bb0026 0x10c03780ab0226 0xac0fb40438036 0xc74046880d0226) (w 0x21142eb885d03da 0x6e00d85cf0086 0x1962015c3b50371 0x6e43cf404393c6)) (q (w 0x62c160827e80df 0x12625e80b50092 0x20740a08a7902c9 0x4c00d83b50092) (w 0x2360de82d08093 0x2d41da81b90091 0x31c43ca40a7897a 0x6dc18640ab8f02)))) (q (q (q (w 0xef432d86fa8173 0x238205dc4bf0c3e 0x206a05ec3770dc2 0x5fc04d8669105e) (w 0x66405540bf8afa 0x78410140c38f02 0xfbc10340c580c2 0x3140038881064e)) (q (w 0x2f411b81b7017e 0x1424250854f1476 0x2d41da8bcb0a1e 0x29c0858677097a) (w 0x2fe00d80490176 0x2f406381b70189 0x59c48440c58e76 0x11ec06284a50d06))) (q (q (w 0x153c51d85770af6 0x6c1da80bb017e 0x12433b84bd016a 0xb3405c82ce8177) (w 0x8140db8a428173 0xfcc02683ff0406 0x2e4258800700c2 0x153c143865f0d0a)) (q (w 0x1cdc38f87110ed2 0x50425e80b51796 0x58a026c50f0a12 0x91c047801701ce) (w 0x178c417831d0642 0x42c334881b111e 0x2840e288248173 0x28628483991866))))) (q (q (q (q (w 0x26c05c81890155 0x11dc2be817f0142 0xed4283804d0a96 0x19dc25e80b50036) (w 0x13605d80a70092 0x1932024c54f0091 0xc743088241050a 0x223c15b85e3105e)) (q (w 0x30c04d86691036 0x15ec23a847d02fe 0x13404680490aee 0x6c08580a70176) (w 0x4c01588548093 0x134114880a809b 0x12625e80b50092 0x22c3cf838d0415))) (q (q (w 0x141c01282430a22 0x12425e83b50026 0x1edc059889a8117 0x4c024809f011b) (w 0x25dc3cf409b8036 0x153c2bd817f18e2 0x2844bb87b48143 0x124046808b0136)) (q (w 0x30fa024c0130036 0x25443b408b832e 0x860ea8020811b 0x2562458495001d) (w 0x3a04dc1a5077d 0x28626f863710c2 0x144060828505d1 0xe04044825504ae)))) (q (q (q (w 0x1b0c24f81a90556 0x2ae1eb82ec814f 0x112059c0eb05d5 0x1ec0eb404585e2) (w 0x2e62f784070362 0x49c09180e705d5 0x12141e983908177 0x88c26a40bf89c6)) (q (w 0x30e0f682de8183 0x82011c0eb0045 0x10d4011402185de 0x40c17540c5824a) (w 0x25a402880a2818f 0x56c197824b011e 0xadc053405182c6 0x109c1a480528147))) (q (q (w 0x29e337888680a7 0x1fe0d2807f081d 0x2192064c13d0af5 0x19ac3da40cb8092) (w 0xf0434e88a681d7 0x3d663b880e81e7 0x21c207ec72310c5 0x19ac43240f581ea)) (q (w 0x47e33580fc822b 0x4ae25e884d03b5 0x4b643b801b10d5 0x219443f804910e5) (w 0x4c43541318002 0x4c43841339122 0x12443141379136 0x2074009880e8273)))))) (q (q (q (q (q (w 0x219c009887e827b 0x24604880508283 0x13640184147801e 0x223c04687ae8063) (w 0xaec18182cc811b 0x3d607a88668293 0x21a207ec0fd10b1 0x203a0abc8890026)) (q (w 0x2bc406415b815e 0x596024884482c3 0x21b20b3c14b0169 0x4122414b8296) (w 0x77c19f874482d3 0x5c62ec86790c42 0x5ce423801310a9 0x5d63db80130f51))) (q (q (w 0x7d443880a901e9 0x2320bbc0750153 0x26c3c8833b083e 0x23609984e10216) (w 0x23440a8c77111d 0x21da046c0a902ee 0x1d6054808d00ea 0x2ec29b80791255)) (q (w 0x1d42e580c2811b 0x19ac0f9881a8177 0x31c0fb413384f6 0xd2c18a81ed0186) (w 0x9ec25e80bb0266 0x78c42840bb80ea 0x9ec02d80bb0267 0x2cc093405b80ea)))) (q (q (q (w 0x16c13940b38246 0x49202dc075097a 0x4ca05dc10b0836 0x8c05d4133895a) (w 0x4ca05dc4dd0eea 0x16c44983b50372 0x7c20bbc66b0b5a 0x16c099817b8a8e)) (q (w 0x152410d41338b5a 0x203a0bec1990346 0x1e429b40bb8176 0x2ec18a80c303ee) (w 0x1e60f681770266 0x2ee0b381b9033d 0x4432884110e5 0x1e417940c380f2))) (q (q (w 0x16c1da80c30176 0x30a05dc0790b5a 0x30e2d6805b02f6 0xc6c04281ed03ed) (w 0x6b40cc808c8267 0x215c0998bf109da 0x16c2b980bb0186 0x2ee03c80010b5a)) (q (w 0x1e405d86fd0035 0x2ca02dc5ad00b6 0x7ba03cc40f018e 0xdbc5ff87b30456) (w 0xed42a480cf0316 0x3ca059c3c102ce 0x313c35b87010822 0x10cc14a83310cc2))))) (q (q (q (q (w 0x1ed441686d90de6 0x1fc03c87950336 0xf0405981f509ce 0x59c40d889b10a6) (w 0x16c0e985bb04e6 0x8c092407f8cd6 0x9bc50280c48167 0x2ee1a3808509d2)) (q (w 0x1aba03fc05b00fe 0x229c4c7853d0c3a 0x214c08281450782 0x16c2dd82731136) (w 0x2ec03f83530cd6 0x19ac438407f80b6 0x2ca03fc07f0177 0xd1c008826f140a))) (q (q (w 0x1fa008c4e9010a 0x2ce02d82730dda 0x1741c8809d05cd 0x15f43628475068e) (w 0x1fc34a85730a8e 0x16c0e9826304e6 0x1e40bf80a70cde 0x206c059885309d2)) (q (w 0x2eec3da405d8cd6 0x1740fa80cd00f3 0x1fc40d80b310a6 0x44429405d8cd6) (w 0x1740f981f509f2 0x16c335827304c6 0x21b4015401180fe 0x2a4008807f00bb)))) (q (q (q (w 0x1b043c5409d8022 0x203c07a8bf11726 0x1fc34a8847013a 0x56a059c01110e2) (w 0x21c405983e9013a 0x4603f86950022 0x44025803710c9 0x175c27c407f80b6)) (q (w 0x52c015807e813b 0x2ce00882f3033e 0x9cc03f86ed1089 0xbcc0cf803700b6) (w 0x2eec03e40c38022 0x2cc13680c3019a 0x1fc00882f3033e 0x3f404e80ae80fb))) (q (q (w 0xd4c1798273006e 0x44025807f00fa 0x174439403780b6 0x16c008804b006e) (w 0xba02ec0370152 0x67c0ad86c11726 0xbcc02d804b17e2 0x4401b805d01ea)) (q (w 0x10ac22380148023 0x12641a380bf0816 0x165200ac4e1010a 0x16cc3a889b1047a) (w 0x4fc0898382805f 0xde1a9887d034e 0x2032025c3b500dd 0x153c025879312ca))))))) (q (q (q (q (q (q (w 0x5fc00184bd016a 0x44271808518c2 0x3b44738afe80bb 0x138c042812501ce) (w 0xbf404c406f8216 0x1e7c3da80a1138a 0x31840bf810b0f56 0x1bc02e84e3010a)) (q (w 0x2c400a407d8022 0x206c40888611022 0x4c02d807d1776 0x1bc02e810b09c6) (w 0x268426a40158022 0x16c00d84dd0f86 0xf0a02ec0110216 0x66c092807d886a))) (q (q (w 0x16c25e808d023a 0x5402e80110216 0x42c03e808280ff 0x43c008407d8022) (w 0xb740f383508107 0x21d2059c21f01a2 0x8601082110326 0xfa002c2ef0009)) (q (w 0x165c59387c90592 0x840ee800510ea 0x20c05987770032 0x46449783610512) (w 0x2d4085807d02fe 0x216425e88bd00ea 0x1384408833b09ba 0x4c03f801500ba)))) (q (q (q (w 0x46c05940198022 0x44085801305d6 0x204200cc07f0032 0x1efc57f40218cfa) (w 0x4402d8083055e 0x42c02d8af0807f 0xfc010407d8022 0x138400a805d0032)) (q (w 0x17400880190042 0x66c0464015802a 0x1740a084e10033 0xfe00884bd00de) (w 0x5043cb84e10135 0xcc41b08b83031a 0xfc0ba830705ba 0x4c25e8015027a))) (q (q (w 0x212200ac0110216 0x1d42eb88bd0032 0x4425e806f00ba 0x11404b4019802a) (w 0xad424e8059000a 0x1e4c3718407017e 0x2d402d804b0356 0xb7c6308019097a)) (q (w 0x44085805d010a 0x1600c8021002a 0x1d5c32485831851 0x22c41d58035088e) (w 0x494479840b03ce 0x10d424c8c6105be 0x4c02d80850142 0x1d42e8810b0b9e))))) (q (q (q (q (w 0xd600884bd0ae6 0xd43728bbb04d1 0x6400a805b000a 0x4b402e80fe800b) (w 0x16c27084dd09c6 0xfe00a8011097a 0x219443f80d305c1 0xc01a8307024a)) (q (w 0x4f400e8175010a 0x5400c803f000a 0x440858013097a 0xb741b9884a8007) (w 0x44c1a380e9105e 0x16085808518c2 0xc02d80110026 0x6c1d087c2802b))) (q (q (w 0x56008805b002a 0xdcc1b581c7006d 0x4c00282d918c2 0x66001801100b6) (w 0x2e44175831106e1 0x4c00a80050032 0x16001801100b6 0x69c630808500f9)) (q (w 0x1600280030022 0x44009805b00e1 0x138c00d887d0006 0x4400284dd09c2) (w 0x1604f88b68007 0x7840218007059d 0xa4c0db820103ba 0x2f2c37e8815017a)))) (q (q (q (w 0x15f42bd8bff08f2 0x42c1da81891456 0x28ec2a784bd016a 0x1e02003c0030cee) (w 0x2f1c3cf80070182 0x27c406810b0a9e 0x6e44064007800a 0x1400380118092)) (q (w 0x1625e80b5076a 0x1e34019819705a9 0x42c19d802104ba 0x1600288110006) (w 0x1e001828b0df1 0x5625e866b026d 0xed42be8bff1449 0x14f426940198316))) (q (q (w 0xccc1828a210032 0x1e5c14b836506ce 0x5406588650116 0x62c05a810b0006) (w 0x66009887f097a 0x5443280250945 0x12f400c8175060e 0x135200ac01310fe)) (q (w 0x39c07680cb11ce 0x4c43f810b01e2 0xec36f4019802a 0x2d400183b50046) (w 0x6e18380d3097a 0x6c4328025061d 0x34c00c8175060e 0x21fc25e818b002a)))))) (q (q (q (q (q (w 0x12f4002813d0026 0x2d41da8010800b 0x12f426e84e30262 0x19a443e4011800a) (w 0x2164619801590ea 0x137400888bd0006 0xa0a00cc4bd000a 0x21f40308203016e)) (q (w 0x35c4e286d30592 0x12f409880b5076a 0x216407080d90006 0x37403384b2803b) (w 0x1554260865d07a2 0x1cd432a86990aba 0x18441986d504d6 0xb241008207126a))) (q (q (w 0xed418282ff06b6 0xcec0018677016a 0x52010c0e101b2 0x84003835f0286) (w 0x4c419d8019003a 0x22f4408800309c6 0x13740088859097a 0x1c41c4005800a)) (q (w 0x460018bb5076a 0x8cc3018051010d 0x19ac5c88b570062 0x11c337852b0b6e) (w 0x66c27081210006 0x10bc14f800e802b 0x21a00cc19b09c2 0x14c45aa801901c6)))) (q (q (q (w 0x13441dc804e803b 0x7e429e816f02da 0xcec4e2835f11be 0xc05c83ba8043) (w 0x1ac4c18159004b 0x4c050807307b6 0x540cd84e10242 0x682018c0050216)) (q (w 0x12ac26380190546 0xc19d825d0f2a 0x1384085812110c2 0xbf400e82fd0336) (w 0x42c09088610006 0xb4a00ec19b09c2 0x12f405a80110042 0x4600182cd0cbe))) (q (q (w 0x131c15181a1028d 0x20043ca80950956 0x1384085812110c2 0x14018801d0336) (w 0x19a43c740218006 0x54400187890286 0x138419d880106be 0x1c08580150336)) (q (w 0x14c40018031003a 0xba003c0050042 0x13842b981370a62 0x1c00284bd0336) (w 0x66c27082d4800f 0x1c00ac0ed000a 0x764008002800f 0x1eb2010c00700f1))))) (q (q (q (q (w 0xee42d1802f8cd2 0x1b43d28017132a 0x30fc3d3805f00ee 0x1384085866b0242) (w 0xce04c80a08063 0xba01ac66b0795 0xd401187a71866 0x34c08580330f4a)) (q (w 0x97413c87790062 0xbe0018bbb0676 0xbf41af81fd0021 0x1de401880d3005e) (w 0x2eec19d825d04f2 0x1400380210006 0x8639280028023 0xbe00983eb0229))) (q (q (w 0x5cc619866902ad 0xc3358c3f10ca 0xbc0858013097a 0x141c0a84031834a) (w 0xc400d8865061e 0xbc00e8797034a 0x5d41838183026e 0x138400984bd0022)) (q (w 0x482003c007000a 0x13842b9890501c6 0x260c01240118216 0xc00b80870142) (w 0x42c27081210026 0x3401388aa8037 0x76003881a801b 0x4400c8159010d)))) (q (q (q (w 0x74298800d0006 0x138408588610242 0x1c0028573120a 0x1c00880048033) (w 0xfec347844c8023 0x3ba012c4991356 0x3c01280870d1a 0x26543b2898502aa)) (q (w 0x3400c8011002e 0xc090801d0a62 0x15cc482810b10c2 0x5400284e1000e) (w 0x28405889aa801b 0x14270810b0ae6 0x2b2008c0071036 0x6640580159866))) (q (q (w 0x47c06f80030022 0x343cf80051036 0x540014011800e 0x206c006879f01be) (w 0x2ac44054015800e 0x1400384e1002a 0x19a43d18812802b 0x5c4113875b0c16)) (q (w 0x138403483d7102a 0x206c00181bf0292 0x1e7c08580a1085a 0x205c009881d001a) (w 0x49200ec005000e 0x96002810b09c2 0x1ec00b89830219 0x9400c80278006)))))))) (q (q (q (q (q (q (w 0xc08f80df002a 0x343cf881b000a 0xd440d4005800e 0x560028007001a) (w 0x7407c822f0219 0x8c069800d0006 0xc00c8005002a 0x8c40680d31036)) (q (w 0x1e0038005002a 0x1400381170021 0x1cc02a8134800b 0x6e2003c00300ae) (w 0xed443b88911116 0x1ec4c18016801b 0x44055822e8023 0xc2ec800c8023))) (q (q (w 0x2da2006c0131182 0x2ee2003c5cf000e 0x28400380110172 0x42c00185cf0026) (w 0x6a003c10b001a 0x24c297843b0122 0x124c5dd87a50336 0x2184334866f001e)) (q (w 0x2d4085804d1092 0x72c25e85e102e6 0x27342e78831063a 0x1e0028003000e) (w 0x138c45e81b902e5 0x12f41da80b5000e 0x1e00180050bc2 0x202c2ec86fd1029)))) (q (q (q (w 0x1c00180050bc2 0x21f455a816a800b 0x10040138108800f 0x3608584e307ee) (w 0xfa40c080af000d 0x1427181790712 0x1e009800d0216 0x1c1f480290009)) (q (w 0xecc1198124800f 0x2d5c3678c050046 0x42c26e837f07ee 0x2e4c3608788801b) (w 0x59402481390a9e 0x4c2b9800d0196 0xa0a008c007000a 0xc00286bf047e))) (q (q (w 0x3407e80071092 0x44003801310fa 0x21a006c00506a6 0x26fc0938c5b0146) (w 0xc00681a709c2 0x160858005000e 0x142f081011061 0x392002c003000e)) (q (w 0x199415e839d032a 0x6f450a882505a6 0x1405440078006 0x1405d8856801b) (w 0x1401581f48023 0x5633782f48027 0x942006c5730019 0x21b41da83570372))))) (q (q (q (q (w 0x12b409d81f502d2 0x2f2400288710022 0x12b4438816903ea 0x3600680050022) (w 0x461d7835d07e1 0x29a00cc02b1135 0x7a00dc66b0b36 0x10438488330e4e)) (q (w 0x81c18282ff04ce 0x17f41f08619127e 0x344498009052e 0x88200ec003037a) (w 0x20409081030022 0x460cb80f109d2 0x66002801903e9 0x18bc13981290b99))) (q (q (w 0x23c007889d0772 0x57427784a90f66 0x141c06480f702c6 0x33c2a4818b02be) (w 0x65c0788463076a 0x214c00382fd0032 0x743ca80090022 0x3ac0fa801b110e)) (q (w 0x19ac33d8893000a 0x2d1c0954019801a 0x66c00687bb0d6e 0x6e00182970a56) (w 0x214c30c81bd014d 0x19ac00187950036 0x196c33085168037 0x6bc4a28bd5060a)))) (q (q (q (w 0x14f4095866f110e 0x5340a988530d6e 0xe4c00d849f0022 0x642db852b09ce) (w 0x3433580030cf6 0xa74007401181d6 0x3e35b821710f6 0x13a409181070491)) (q (w 0x3c440d88530332 0x32041bc40198cd6 0xc9417e82b90a32 0x1c53c839703a2) (w 0x5f418983ff00ca 0x206c3ca88871826 0x19ec2fd8009076a 0x641f48003001a))) (q (q (w 0x22da00dc0110cd6 0x8dc0c3401d8022 0x29441bc808900c6 0x1c2a3809d05fa) (w 0x244438a79056e 0x3433580030cf6 0x6740088019032e 0x140fa801d0036)) (q (w 0x1ec00b40078cde 0x13a4083840f1732 0x1e00380ea802f 0x44003802d1035) (w 0x27ea003c0eb0cd6 0x285420686630576 0x29c14581bd0016 0x4bc18381911086)))))) (q (q (q (q (w 0xc33d8009076a 0x4600680070cd6 0xc2c0a78a490f45 0x2ffc28584790016) (w 0x1e542a4857b0afa 0x214c00b817f0346 0x241da881b014e 0x1c33580030cf6)) (q (w 0x140fa8011001a 0x28541d3821c8017 0x36c06a82bb0daa 0x1cec13088e10e4e) (w 0x294115828b082e 0x64444988430a26 0x241da812f060e 0x7d4003866b0006))) (q (q (w 0x46005800d000a 0x15240064017916e 0x150200cc00503ea 0x19ec1da818500c6) (w 0x27400dc00d0006 0x226c53c803c803b 0x640c78795003a 0x340fa80070cd6)) (q (w 0x52c00b80110016 0x2eec095400b800a 0x1e540d2849f001e 0x139c003866b0042) (w 0xa92003c00d0016 0x48c15880d30662 0x3c029889a801f 0x69c083866b137e)))) (q (q (q (w 0x221a007c00b09ce 0x3ec456866f142a 0x270429e82fd001e 0x206c09f81a705c6) (w 0x2c3358003000e 0x4c4324007801a 0x24003885f0002 0x2eec229400b801a)) (q (w 0x15cc00088650462 0x3e0068009000e 0x3c1ee86ed0411 0x218c0008865000a) (w 0x15cc0068009000e 0x6c09d400b8016 0x217c0b0835709f2 0x151c002886304a2))) (q (w 0x4432800b01fa 0x60068009000e 0x42ee80050029 0x42ee80a70006) (w 0x1408880078006 0x2417a82f28013 0x1400085dd000e 0x390006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h60 h62 h64 h76 h81 h91 h92 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2518309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4045,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1011 u28 28) u148 148),Z1865,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u76 Z185 76),Z4141,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1169 85),(R Z2034 u56 56),(R u57 Z3013 57)⟩,⟨(R (R Z536 u12 12) u27 27),Z1503,(R u101 Z2311 101),Z3501⟩,⟨(R u15 Z779 15),(R Z1657 u92 92),Z2466,Z3903⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4080,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1050 21),(R u101 Z1894 101),Z2824⟩,⟨(R (R Z348 u69 69) u79 79),(R u120 Z1217 120),Z2059,(R Z3237 u191 191)⟩,⟨(R u76 Z613 76),Z1540,Z2361,Z3609⟩,⟨Z819,Z1732,(R (R Z2562 u58 58) u178 178),Z3947⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4101,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1082 21),(R u101 Z1933 101),(R u120 Z2901 120)⟩,⟨Z403,Z1288,(R (R Z2191 u44 44) u171 171),Z3306⟩,⟨Z671,(R Z1575 u27 27),Z2385,Z3670⟩,⟨Z901,Z1773,Z2630,Z3993⟩⟩,⟨⟨⟨Z151,Z4119,Z151,Z151⟩,(R u21 Z1131 21),(R u101 Z1985 101),(R u57 Z2926 57)⟩,⟨Z479,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u76 Z2256 76),Z3375⟩,⟨Z722,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2411,Z3817⟩,⟨Z946,Z1813,(R u60 Z2667 60),Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4066,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1016,Z1869,(R (R Z2774 u56 56) u62 62)⟩,⟨⟨(R Z272 u5 5),Z4147,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1182,(R u120 Z2045 120),(R Z3129 u62 62)⟩,⟨(R u76 Z547 76),Z1514,Z2330,Z3521⟩,⟨(R u15 Z786 15),(R u37 (R u1 Z1672 1) 37),Z2476,Z3907⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4084,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R u101 Z1901 101),(R u120 Z2837 120)⟩,⟨Z363,(R u120 Z1221 120),(R u57 Z2076 57),(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R u76 Z617 76) u92 92),Z1545,Z2367,Z3637⟩,⟨Z823,Z1749,Z2586,Z3951⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4105,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u101 Z1938 101),(R u120 Z2906 120)⟩,⟨(R u1 Z408 1),Z1305,(R (R Z2195 u44 44) u171 171),Z3318⟩,⟨Z683,(R u91 Z1586 91),(R u15 Z2389 15),Z3696⟩,⟨Z908,Z1783,(R (R Z2644 u113 113) u123 123),Z4001⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4125,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1141 21),(R u101 Z1995 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u76 Z488 76),(R u21 Z1456 21),(R u76 Z2264 76),Z3415⟩,⟨(R u15 Z729 15),Z1634,Z2420,Z3824⟩,⟨Z969,Z1818,(R u120 Z2679 120),(R Z4032 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1036 u92 92),(R u37 Z1876 37),(R u120 Z2792 120)⟩,⟨⟨Z288,Z4153,Z288,Z288⟩,Z1193,Z2050,(R u122 Z3203 122)⟩,⟨(R u76 Z592 76),Z1527,Z2342,Z3551⟩,⟨Z793,(R u101 (R u65 Z1698 65) 101),Z2485,Z3911⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u37 Z1907 37),(R u120 Z2841 120)⟩,⟨(R Z375 u136 136),Z1225,Z2135,(R u120 Z3292 120)⟩,⟨(R Z643 u5 5),Z1553,Z2371,Z3645⟩,⟨(R u21 (R u1 Z847 1) 21),Z1754,Z2606,Z3955⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4109,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R u120 Z2910 120)⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1313 u58 58) u154 154),(R Z2218 u105 105),Z3323⟩,⟨(R Z695 u142 142),(R Z1603 u79 79),Z2394,Z3749⟩,⟨Z923,Z1791,(R u60 Z2649 60),Z4017⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4131 u62 62),(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1154 u151 151),(R u101 Z1999 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u76 Z498 76),(R u21 Z1467 21),(R u37 Z2278 37),Z3447⟩,⟨(R u15 Z735 15),Z1641,(R Z2434 u79 79),Z3868⟩,⟨(R u91 Z980 91),(R (R Z1839 u44 44) u164 164),(R u120 Z2686 120),Z4037⟩⟩⟩,⟨⟨⟨⟨Z35,Z4074,Z35,Z35⟩,(R Z1040 u92 92),(R u101 Z1889 101),Z2799⟩,⟨⟨(R u15 Z305 15),Z4161,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1206 u56 56),(R u120 Z2054 120),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u76 Z604 76),Z1536,(R Z2354 u62 62),Z3599⟩,⟨(R u76 Z815 76),Z1726,Z2511,Z3941⟩⟩,⟨⟨⟨Z87,Z4093,Z87,Z87⟩,(R u21 Z1077 21),(R u37 Z1912 37),(R u120 Z2888 120)⟩,⟨(R Z379 u136 136),Z1229,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z3299 120)⟩,⟨Z663,Z1562,Z2377,Z3663⟩,⟨Z896,Z1765,(R Z2616 u179 179),Z3981⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4115,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R u57 Z2922 57)⟩,⟨Z469,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2250,Z3351⟩,⟨Z718,Z1614,(R u15 Z2400 15),Z3774⟩,⟨(R Z932 u81 81),Z1800,(R u60 Z2656 60),Z4022⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4135,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1159 85),Z2020,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z510,(R u85 Z1487 85),(R u37 Z2287 37),Z3495⟩,⟨(R (R u15 Z745 15) u143 143),(R Z1653 u92 92),(R (R Z2457 u44 44) u176 176),Z3896⟩,⟨Z990,Z1846,Z2700,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4048 u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1013 u28 28) u148 148),Z1866,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z186,Z4142,Z186,Z186⟩,(R u85 Z1170 85),Z2042,(R u57 Z3117 57)⟩,⟨(R u91 (R u76 Z541 76) 91),Z1506,(R u101 Z2317 101),Z3505⟩,⟨(R u15 Z780 15),(R Z1658 u92 92),Z2471,Z3904⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4081,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1053 21),(R u101 Z1895 101),Z2826⟩,⟨(R (R Z352 u69 69) u79 79),(R u120 Z1218 120),(R u57 Z2067 57),Z3247⟩,⟨(R (R u76 Z614 76) u92 92),Z1541,Z2362,Z3613⟩,⟨(R u76 Z820 76),Z1734,(R (R Z2563 u58 58) u178 178),Z3948⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4102,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R u101 Z1934 101),(R u120 Z2902 120)⟩,⟨Z404,Z1293,(R (R Z2192 u44 44) u171 171),(R u120 Z3310 120)⟩,⟨Z677,(R u91 Z1580 91),(R u15 Z2386 15),Z3689⟩,⟨Z903,Z1774,(R (R Z2641 u113 113) u123 123),Z3995⟩⟩,⟨⟨⟨Z157,(R Z4122 u62 62),Z157,Z157⟩,(R u21 Z1132 21),(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨(R Z480 u12 12),(R u21 Z1449 21),(R u76 Z2258 76),Z3385⟩,⟨Z723,(R (R Z1630 u64 64) u160 160),Z2413,Z3820⟩,⟨(R Z957 u27 27),Z1814,(R u120 Z2674 120),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1018,Z1870,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z284,Z4148,Z284,Z284⟩,Z1187,Z2046,(R u122 Z3196 122)⟩,⟨(R u91 (R u76 Z548 76) 91),Z1517,Z2333,Z3524⟩,⟨(R u15 Z787 15),(R u37 (R u1 Z1677 1) 37),Z2482,Z3908⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4085,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2838 120)⟩,⟨Z364,Z1222,(R u57 Z2080 57),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u15 Z621 15),Z1546,Z2368,Z3639⟩,⟨(R Z827 u79 79),Z1750,(R Z2590 u113 113),Z3952⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4106,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R u101 Z1940 101),(R u120 Z2907 120)⟩,⟨(R u1 Z420 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2201,Z3319⟩,⟨Z684,Z1588,Z2390,Z3742⟩,⟨Z920,Z1785,(R Z2645 u123 123),Z4003⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4126,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u21 Z1142 21),(R u101 Z1996 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u76 Z489 76),(R u21 Z1458 21),(R u76 Z2267 76),Z3425⟩,⟨(R u15 Z730 15),Z1635,Z2425,Z3825⟩,⟨(R u91 Z970 91),Z1819,(R u120 Z2680 120),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4071,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1037 u92 92),(R u37 Z1879 37),(R u120 Z2793 120)⟩,⟨⟨Z291,(R Z4158 u62 62),Z291,Z291⟩,Z1194,(R u120 Z2051 120),(R Z3208 u125 125)⟩,⟨(R u76 Z596 76),Z1529,Z2344,Z3559⟩,⟨Z797,Z1712,Z2486,Z3913⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4089,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1073 85),(R u37 Z1908 37),Z2849⟩,⟨(R Z376 u136 136),(R u120 Z1226 120),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3293⟩,⟨Z650,(R u15 Z1556 15),Z2372,Z3649⟩,⟨(R u21 (R u1 Z849 1) 21),Z1761,Z2610,Z3956⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4112 u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u37 Z1960 37),(R u120 Z2911 120)⟩,⟨Z459,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2219 u105 105) u123 123),Z3325⟩,⟨Z700,Z1606,(R u15 Z2395 15),Z3756⟩,⟨Z924,Z1796,Z2650,Z4019⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4132,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u76 Z499 76),(R Z1470 u157 157),(R u37 Z2281 37),Z3449⟩,⟨(R u15 Z736 15),Z1642,Z2435,Z3870⟩,⟨(R u91 Z982 91),(R (R Z1842 u44 44) u164 164),Z2689,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4077 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1041 u92 92),(R u101 Z1890 101),Z2804⟩,⟨⟨(R u15 Z308 15),(R Z4167 u62 62),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1213,Z2055,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u76 Z606 76),Z1537,Z2356,Z3601⟩,⟨(R u76 Z816 76),Z1727,Z2541,Z3943⟩⟩,⟨⟨⟨Z88,Z4094,Z88,Z88⟩,(R u21 Z1078 21),(R u37 Z1913 37),(R u120 Z2889 120)⟩,⟨Z400,(R u57 Z1242 57),(R Z2165 u105 105),Z3300⟩,⟨(R (R Z666 u69 69) u79 79),(R u15 Z1563 15),Z2380,Z3665⟩,⟨Z897,Z1770,(R Z2618 u179 179),Z3983⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨Z476,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2251,Z3352⟩,⟨Z719,Z1620,(R u15 Z2401 15),Z3810⟩,⟨(R Z934 u81 81),Z1801,(R u60 Z2661 60),Z4023⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4136,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1166 85),Z2022,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z512,(R (R Z1496 u89 89) u125 125),(R u37 Z2296 37),Z3496⟩,⟨(R (R u15 Z746 15) u143 143),(R Z1654 u92 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3898⟩,⟨Z992,Z1848,(R u37 (R u21 Z2710 21) 37),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1014 u28 28) u148 148),Z1867,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u76 Z187 76),Z4143,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1171 85),(R u120 Z2043 120),(R u57 Z3118 57)⟩,⟨(R u76 Z542 76),Z1511,(R (R Z2325 u105 105) u125 125),Z3506⟩,⟨(R u15 Z781 15),Z1659,Z2472,Z3905⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4082,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1057 21),(R u101 Z1896 101),(R Z2829 u56 56)⟩,⟨Z354,Z1219,(R u57 Z2070 57),Z3257⟩,⟨(R (R u76 Z615 76) u92 92),Z1542,Z2365,Z3632⟩,⟨(R u76 Z821 76),Z1735,(R (R Z2565 u58 58) u178 178),Z3949⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4103,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1085 21),(R u101 Z1936 101),(R u120 Z2903 120)⟩,⟨Z405,Z1294,(R (R Z2193 u44 44) u171 171),(R Z3313 u124 124)⟩,⟨Z678,Z1583,Z2387,Z3690⟩,⟨Z904,Z1775,(R (R Z2642 u113 113) u123 123),Z3997⟩⟩,⟨⟨⟨Z160,Z4123,Z160,Z160⟩,(R u21 Z1133 21),(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨(R Z481 u12 12),(R u21 Z1452 21),Z2260,Z3388⟩,⟨(R u15 Z725 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2414,Z3821⟩,⟨(R Z962 u27 27),Z1815,Z2676,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4068,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1019,(R u37 Z1873 37),(R u120 Z2790 120)⟩,⟨⟨Z286,Z4149,Z286,Z286⟩,Z1188,Z2048,(R u122 Z3197 122)⟩,⟨(R u91 Z554 91),(R Z1524 u62 62),Z2336,Z3525⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),Z2483,Z3909⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),Z1905,(R u120 Z2839 120)⟩,⟨Z370,(R u120 Z1223 120),Z2117,(R Z3261 u125 125)⟩,⟨(R u15 Z622 15),Z1547,Z2369,Z3641⟩,⟨(R u21 (R u1 Z836 1) 21),Z1751,Z2594,Z3953⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4107,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),Z1957,(R u120 Z2908 120)⟩,⟨(R u65 Z434 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2214,Z3321⟩,⟨Z689,(R u91 Z1592 91),(R u15 Z2391 15),Z3746⟩,⟨Z921,Z1787,(R (R Z2646 u113 113) u123 123),Z4005⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4127,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1144 21),(R u101 Z1997 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u76 Z496 76),(R u21 Z1462 21),(R Z2270 u124 124),Z3445⟩,⟨(R u15 Z731 15),Z1636,(R Z2430 u79 79),Z3854⟩,⟨(R u91 Z971 91),Z1822,Z2683,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,(R u37 Z1885 37),(R u120 Z2794 120)⟩,⟨⟨(R Z296 u69 69),(R Z4159 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1196,Z2052,Z3211⟩,⟨(R u76 Z598 76),Z1530,Z2347,Z3560⟩,⟨(R Z803 u12 12),Z1723,Z2487,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4090,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1910 37),Z2850⟩,⟨(R Z377 u136 136),(R u120 Z1227 120),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3294⟩,⟨Z651,Z1557,Z2373,Z3651⟩,⟨Z883,Z1762,Z2613,(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4113,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),(R u37 Z1961 37),(R u57 Z2919 57)⟩,⟨Z465,(R (R Z1335 u89 89) u92 92),(R (R Z2220 u105 105) u123 123),Z3327⟩,⟨Z705,Z1608,(R u15 Z2398 15),Z3765⟩,⟨Z925,Z1797,Z2651,Z4020⟩⟩,⟨⟨⟨Z177,Z4133,Z177,Z177⟩,(R u85 Z1157 85),Z2011,(R (R u122 Z2998 122) u124 124)⟩,⟨(R u76 Z500 76),(R u85 Z1475 85),(R u37 Z2284 37),Z3471⟩,⟨(R u15 Z741 15),Z1646,Z2437,Z3871⟩,⟨(R Z985 u81 81),(R (R Z1843 u44 44) u164 164),(R u120 Z2692 120),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4078,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1044 21),(R u101 Z1891 101),Z2806⟩,⟨(R u15 Z317 15),(R u120 Z1215 120),(R u120 Z2056 120),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u76 Z609 76),Z1538,Z2358,Z3602⟩,⟨Z817,Z1728,Z2551,Z3944⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4099 u62 62),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1080 21),(R u37 Z1914 37),(R u120 Z2892 120)⟩,⟨Z401,(R u57 Z1245 57),Z2170,(R u120 Z3304 120)⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1569 15),Z2382,Z3666⟩,⟨Z898,Z1771,(R Z2619 u179 179),Z3987⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4117,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u37 Z1971 37),(R u57 Z2924 57)⟩,⟨Z477,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R u76 Z2253 76),Z3357⟩,⟨Z720,(R (R Z1627 u28 28) u160 160),(R u15 Z2402 15),Z3813⟩,⟨Z936,Z1808,(R u60 Z2662 60),Z4024⟩⟩,⟨⟨⟨Z183,(R Z4139 u62 62),Z183,Z183⟩,(R u85 Z1167 85),Z2029,(R u57 Z3010 57)⟩,⟨(R u15 Z525 15),Z1500,(R Z2299 u173 173),Z3498⟩,⟨(R (R u15 Z748 15) u143 143),(R Z1655 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3900⟩,⟨Z1001,Z1849,(R u37 (R u21 Z2716 21) 37),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4065,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1015 u28 28) u148 148),Z1868,Z2753⟩,⟨⟨Z190,(R Z4146 u62 62),Z190,Z190⟩,Z1180,Z2044,(R u57 Z3124 57)⟩,⟨(R u91 (R u76 Z546 76) 91),Z1512,Z2329,Z3517⟩,⟨(R u15 Z785 15),(R u37 (R u1 Z1666 1) 37),Z2475,Z3906⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4083,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R Z2830 u56 56)⟩,⟨Z359,Z1220,(R u57 Z2074 57),(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R u76 Z616 76) u92 92),Z1543,Z2366,Z3635⟩,⟨(R u76 Z822 76),Z1737,(R (R Z2567 u58 58) u178 178),Z3950⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4104,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1102 u150 150),(R u101 Z1937 101),(R u120 Z2905 120)⟩,⟨Z406,Z1296,(R (R Z2194 u44 44) u171 171),Z3317⟩,⟨Z681,(R u91 Z1584 91),Z2388,Z3694⟩,⟨Z906,Z1782,(R Z2643 u113 113),Z3999⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4124,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1140 21),(R u101 Z1988 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u76 Z486 76),(R u21 Z1455 21),(R u76 Z2262 76),Z3412⟩,⟨(R u15 Z727 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2416,Z3823⟩,⟨(R u91 Z967 91),Z1817,Z2677,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4069,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,(R u37 Z1875 37),(R u120 Z2791 120)⟩,⟨⟨Z287,(R Z4152 u62 62),Z287,Z287⟩,Z1190,(R u120 Z2049 120),Z3199⟩,⟨(R u91 Z558 91),(R Z1525 u62 62),Z2340,Z3547⟩,⟨Z792,(R u101 (R u65 Z1692 65) 101),Z2484,Z3910⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4087,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u37 Z1906 37),(R u120 Z2840 120)⟩,⟨Z372,(R u120 Z1224 120),Z2124,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u15 Z634 15),Z1548,Z2370,Z3644⟩,⟨(R u21 (R u1 Z842 1) 21),Z1753,Z2600,Z3954⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4108,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1107 85),Z1958,(R u120 Z2909 120)⟩,⟨(R u65 Z443 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2217 u105 105) u123 123),Z3322⟩,⟨Z690,(R u91 Z1597 91),(R u15 Z2392 15),Z3747⟩,⟨Z922,Z1788,Z2647,(R Z4013 u62 62)⟩⟩,⟨⟨⟨Z173,Z4128,Z173,Z173⟩,(R u21 Z1145 21),(R u101 Z1998 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u76 Z497 76),(R u21 Z1464 21),Z2276,Z3446⟩,⟨(R u15 Z733 15),Z1640,(R Z2432 u79 79),Z3866⟩,⟨Z972,Z1831,(R u120 Z2685 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4073,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1039 u92 92),(R u37 (R Z1888 u5 5) 37),(R u120 Z2795 120)⟩,⟨⟨(R Z298 u69 69),Z4160,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1199,(R u120 Z2053 120),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u76 Z602 76),Z1532,(R Z2353 u62 62),Z3598⟩,⟨(R u76 Z814 76),Z1724,(R u57 Z2490 57),Z3917⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u37 Z1911 37),Z2858⟩,⟨(R Z378 u136 136),(R u120 Z1228 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3298 120)⟩,⟨Z654,(R u15 Z1561 15),Z2375,Z3661⟩,⟨Z894,Z1763,(R Z2615 u179 179),Z3960⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R u37 Z1962 37),(R u57 Z2921 57)⟩,⟨Z466,(R u91 Z1384 91),(R (R Z2222 u105 105) u123 123),Z3328⟩,⟨Z714,Z1609,Z2399,Z3773⟩,⟨(R Z930 u81 81),Z1799,(R u60 Z2655 60),Z4021⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4134,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1158 85),Z2016,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z503,(R u85 Z1481 85),(R u37 Z2285 37),Z3488⟩,⟨(R u15 Z743 15),Z1647,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3872⟩,⟨Z989,(R (R Z1844 u44 44) u164 164),(R Z2697 u124 124),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4079,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1046 21),(R u101 Z1892 101),Z2823⟩,⟨(R Z323 u5 5),Z1216,(R u120 Z2057 120),(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R u76 Z612 76) u92 92),Z1539,Z2359,Z3604⟩,⟨Z818,Z1729,Z2557,Z3946⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4100 u62 62),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1081 21),(R u101 Z1932 101),(R u120 Z2894 120)⟩,⟨Z402,(R Z1256 u27 27),Z2188,(R u120 Z3305 120)⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1573 15),Z2383,Z3668⟩,⟨Z899,Z1772,Z2627,Z3989⟩⟩,⟨⟨⟨Z141,Z4118,Z141,Z141⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R u57 Z2925 57)⟩,⟨Z478,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2254,Z3359⟩,⟨Z721,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2409,Z3816⟩,⟨Z943,Z1811,Z2663,Z4025⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4140,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1168 85),(R Z2032 u56 56),(R u57 Z3011 57)⟩,⟨(R u15 Z530 15),Z1501,(R u101 Z2304 101),Z3500⟩,⟨Z777,Z1656,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩,⟨(R (R Z1010 u28 28) u148 148),Z1851,(R u37 (R u21 Z2719 21) 37),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
