import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2721147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (lf 3288703013) (lf 1695823) (lf 16980484301)) (node (node (lf 42333143965709) (lf 139648580960286) (lf 42333143965709) (lf 42333143965709)) (lf 103366241173668) (lf 1761367) (lf 140754200477912)) (node (node (lf 118208171532435) (lf 109964048269376) (lf 118208171532435) (lf 118208171532435)) (lf 8523341871) (lf 68725718491165) (lf 17249018049)) (node (node (lf 1843357) (lf 139653010145376) (lf 1843357) (lf 1843357)) (lf 118211393167559) (lf 15101321433) (lf 3490121))) (node (node (node (lf 2483101701) (lf 11275468816) (lf 2483101701) (lf 2483101701)) (lf 3288719375) (lf 16040845519) (lf 17114718383)) (node (node (lf 1204243) (lf 14362632278) (lf 1204243) (lf 1204243)) (lf 8120705077) (lf 119311441764553) (lf 2072701)) (node (node (lf 10404368998033204142098) (lf 14362894422) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362592317) (lf 9298167940976811344028) (lf 3522823)) (node (node (lf 55528894341157) (lf 17046683755) (lf 55528894341157) (lf 55528894341157)) (lf 57729259987013) (lf 13134550210374361710628) (lf 3408215))) (node (node (node (lf 4764917767) (lf 98966515908636) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 14027432137) (lf 1153052362329948336)) (node (node (lf 46732801122323) (lf 17046986878) (lf 46732801122323) (lf 46732801122323)) (lf 68723839311917) (lf 16711950553) (lf 1153060608667254972)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (lf 1728707) (lf 69825364451359) (lf 3522847)) (node (lf 6912598055) (lf 972888033719779464) (lf 13208364209916567371814) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 10940039198) (lf 92918464454791) (lf 92918464454791)) (lf 3557187603) (lf 14430134419) (lf 2056371)) (node (node (lf 117108525670533) (lf 105565196386356) (lf 117108525670533) (lf 117108525670533)) (lf 103915996946589) (lf 1810525) (lf 17249067261)) (node (node (lf 10671579287) (lf 138552693194836) (lf 10671579287) (lf 10671579287)) (lf 125908377247941) (lf 140202699579599) (lf 3522871)) (node (lf 96768366002312) (lf 5436448837) (lf 893035) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 5436465167) (lf 139104127590573)) (node (node (lf 1171471) (lf 12080930868) (lf 1171471) (lf 1171471)) (lf 103366241058964) (lf 1540278906820018198) (lf 8523849851)) (node (node (lf 1237129) (lf 125357211287616) (lf 1237129) (lf 1237129)) (lf 140200686117051) (lf 121510733455517) (lf 3162371)) (node (node (lf 1843393) (lf 136354743648356) (lf 1843393) (lf 1843393)) (lf 118210990497927) (lf 9445746397716005191888) (lf 3260747))) (node (node (node (lf 4630683653) (lf 13087408144) (lf 4630683653) (lf 4630683653)) (lf 7449468943) (lf 1712209) (lf 140203773255855)) (node (node (lf 82814444134824463330082835) (lf 15302156388) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819341499) (lf 136904298930391) (lf 1711436586065559612)) (node (node (lf 102815008792731) (lf 15302418532) (lf 102815008792731) (lf 102815008792731)) (lf 17248559295) (lf 1826911) (lf 3522833)) (node (node (lf 95119098552453) (lf 139654889193596) (lf 95119098552453) (lf 95119098552453)) (lf 12101424440460528091144) (lf 130307497435301) (lf 3539287))) (node (node (node (lf 13355786375) (lf 109961632350236) (lf 13355786375) (lf 13355786375)) (lf 97318524493969) (lf 14027399313) (lf 1007699)) (node (node (lf 10182836931262867980292) (lf 1597608) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 68723570745373) (lf 8255135771) (lf 1720444884831944766)) (node (node (lf 10478164998020038606860) (lf 13422649416) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 55530505183301) (lf 69825364353055) (lf 3326245)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 127008828350631) (lf 3457381))) (node (node (node (lf 110512261111943) (lf 10603749406) (lf 110512261111943) (lf 110512261111943)) (lf 12148170899) (lf 1531274456545771588) (lf 1126035161941164210)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 9298023808194401632412) (lf 68725718605909) (lf 141304358969569)) (node (node (lf 14966579343) (lf 126458199326806) (lf 14966579343) (lf 14966579343)) (lf 8412670172895966150788) (lf 8265145767599913156766) (lf 3350935)) (node (lf 10994736881380318609442) (lf 7315497029) (lf 1941739) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 7449862223) (lf 69826438291503)) (node (node (lf 9961593105863934074886) (lf 1597475) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 319511) (lf 122609976533143) (lf 8523833403)) (node (node (lf 1777813) (lf 136352327729216) (lf 1777813) (lf 1777813)) (lf 140200551866527) (lf 139103322218701) (lf 3252619)) (node (node (lf 319523) (lf 15772467302) (lf 319523) (lf 319523)) (lf 127007486173319) (lf 15504023779) (lf 3178833))) (node (node (node (lf 11074117765) (lf 15771762704) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 53331750395921) (lf 17248936113)) (node (node (lf 10403111059) (lf 1925155) (lf 10403111059) (lf 10403111059)) (lf 12819325083) (lf 16711885015) (lf 141304224653533)) (node (node (lf 102815008776339) (lf 1925315) (lf 102815008776339) (lf 102815008776339)) (lf 1153027620231151792) (lf 53332690001999) (lf 3277083)) (node (lf 125905424130181) (lf 119310502125765) (lf 1062975421309026468) (lf 3318163))) (node (node (node (lf 13355901063) (lf 125354795368476) (lf 13355901063) (lf 13355901063)) (lf 106114751766697) (lf 6107603027) (lf 679987)) (node (node (lf 117108525670547) (lf 15033761888) (lf 117108525670547) (lf 117108525670547)) (lf 103916399665309) (lf 16846135515) (lf 140203773386943)) (node (node (lf 14832345243) (lf 139651399532616) (lf 14832345243) (lf 14832345243)) (lf 55531042086981) (lf 123710025162959) (lf 3326251)) (node (lf 1035923583015338118) (lf 1925325) (lf 1071983720075411622) (lf 3408231))) (node (node (node (lf 110512261111941) (lf 117658348077086) (lf 110512261111941) (lf 110512261111941)) (lf 33538661834773) (lf 1531274456545656852) (lf 17114783975)) (node (node (lf 47830836371463) (lf 126455917625396) (lf 47830836371463) (lf 47830836371463)) (lf 69823350956091) (lf 68725987057749) (lf 141304358772929)) (node (node (lf 12953313437) (lf 138552827412566) (lf 12953313437) (lf 12953313437)) (lf 56630687899719) (lf 53332690051153) (lf 3547567)) (node (lf 1925293) (lf 100344827939109294114897932) (lf 1941613) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 16040730831) (lf 17114718439)) (node (node (lf 927837191354310790) (lf 13423108168) (lf 927837191354310790) (lf 927837191354310790)) (lf 1396149972701069334) (lf 9076770979996205891734) (lf 17114816731)) (node (node (lf 1269787) (lf 13423370312) (lf 1269787) (lf 1269787)) (lf 1144019871287689374) (lf 139103053717661) (lf 3416479)) (node (node (lf 1368227) (lf 16643981419) (lf 1368227) (lf 1368227)) (lf 8486430125394151096454) (lf 59930162520101) (lf 3473749))) (node (node (node (lf 7231862348606289805445) (lf 86871887822876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 14027448521) (lf 17248690353)) (node (node (lf 14161240211) (lf 16644333688) (lf 14161240211) (lf 14161240211)) (lf 68723839311931) (lf 14564368585) (lf 1153060609606910172)) (node (node (lf 837756402579759250) (lf 16913031292) (lf 837756402579759250) (lf 837756402579759250)) (lf 680003) (lf 53332689936415) (lf 3522845)) (node (lf 6641602578041397330052) (lf 119310502109321) (lf 61029942616135) (lf 3490145))) (node (node (node (lf 40133315338247) (lf 136349911810076) (lf 40133315338247) (lf 40133315338247)) (lf 12953460905) (lf 14430150867) (lf 2023635)) (node (node (lf 12147925125) (lf 1925288) (lf 12147925125) (lf 12147925125)) (lf 106115557138589) (lf 14967070875) (lf 9445881521099197104318)) (node (node (lf 34636696870935) (lf 126458065109076) (lf 34636696870935) (lf 34636696870935)) (lf 112713432342661) (lf 140202833862815) (lf 3506485)) (node (lf 792726454291169416) (lf 1794243) (lf 66527500755045) (lf 3178861))) (node (node (node (lf 13490266249) (lf 10604077086) (lf 13490266249) (lf 13490266249)) (lf 11363464594523139899412) (lf 990910679573217428) (lf 25233924200)) (node (node (lf 14429642899) (lf 138550545711156) (lf 14429642899) (lf 14429642899)) (lf 69823350956079) (lf 68725987057693) (lf 17249050849)) (node (node (lf 12953313425) (lf 15033262176) (lf 12953313425) (lf 12953313425)) (lf 56630687883271) (lf 1585320401457348688) (lf 3375433)) (node (lf 1532067) (lf 14832738501) (lf 13429788191944845393964) (lf 3473785))))) (node (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (lf 4094042157) (lf 5436465223) (lf 16980484269)) (node (node (lf 9887797121270329483268) (lf 1376291) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103366241173652) (lf 52232641372183) (lf 16712122584)) (node (node (lf 118208171532423) (lf 116561118134336) (lf 118208171532423) (lf 118208171532423)) (lf 8523341855) (lf 123709890978005) (lf 141303956119745)) (node (node (lf 15101075613) (lf 126459138850916) (lf 15101075613) (lf 15101075613)) (lf 127007486189767) (lf 15101305041) (lf 3162443))) (node (node (node (lf 4630585349) (lf 98965710602256) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 14966972559) (lf 16040714415)) (node (node (lf 1543675923) (lf 15033172003) (lf 1543675923) (lf 1543675923)) (lf 4228358203) (lf 136903762043093) (lf 68727732019293)) (node (node (lf 10404369013426366930962) (lf 15033172035) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1441187619047702576) (lf 9298167940976811278492) (lf 3211529)) (node (node (lf 55528894275589) (lf 17047576702) (lf 55528894275589) (lf 55528894275589)) (lf 57729796874311) (lf 13134568224772871192612) (lf 3424599))) (node (node (node (lf 79187223900077411688054791) (lf 105563585773596) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 35737416605713) (lf 114912724066449) (lf 140753461969072)) (node (node (lf 46731190509573) (lf 12080971828) (lf 46731190509573) (lf 46731190509573)) (lf 68723839311901) (lf 16711885001) (lf 2089087)) (node (node (lf 33537051025429) (lf 123158724870216) (lf 33537051025429) (lf 33537051025429)) (lf 1859779) (lf 69825364418639) (lf 3195173)) (node (lf 6912532487) (lf 972891882211819656) (lf 13208337187768711561254) (lf 3375461))) (node (node (node (lf 110510650499207) (lf 11275583518) (lf 110510650499207) (lf 110510650499207)) (lf 483379) (lf 14698569875) (lf 1859795)) (node (node (lf 117110136348821) (lf 12080144436) (lf 117110136348821) (lf 117110136348821)) (lf 139100905971885) (lf 53332555817045) (lf 141304359002337)) (node (node (lf 12819095707) (lf 139652204838996) (lf 12819095707) (lf 12819095707)) (lf 125908377182341) (lf 122609976598687) (lf 3359035)) (node (lf 96768365985928) (lf 6241787981) (lf 909419) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 6375989319) (lf 9298226494919463764140)) (node (node (lf 17043571204103) (lf 12885426211) (lf 17043571204103) (lf 17043571204103)) (lf 516147) (lf 1540282755446259734) (lf 8389615707)) (node (node (lf 1777815) (lf 126456722931776) (lf 1777815) (lf 1777815)) (lf 106115691307167) (lf 139103053766813) (lf 3187075)) (node (node (lf 1008911880251736208) (lf 138553766936676) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 127007083520135) (lf 1859683) (lf 3293515))) (node (node (node (lf 10000343173) (lf 116557896908816) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 53331750412361) (lf 9372022478413690945710)) (node (node (lf 10134659219) (lf 15435874339) (lf 10134659219) (lf 10134659219)) (lf 12685107355) (lf 15101272279) (lf 14020088513050138345532)) (node (node (lf 120407194837147) (lf 15435874371) (lf 120407194837147) (lf 120407194837147)) (lf 12953559217) (lf 53332690034775) (lf 3522835)) (node (lf 125905692598437) (lf 12101532526851584983048) (lf 129757741859012) (lf 3391835))) (node (node (node (lf 11208351879) (lf 116558702215196) (lf 11208351879) (lf 11208351879)) (lf 11879702697) (lf 8265082710607389065360) (lf 1007667)) (node (node (lf 12147925139) (lf 13423149128) (lf 12147925139) (lf 12147925139)) (lf 95507501207548606221221916) (lf 104576584825608357357961242) (lf 1720444884026638398)) (node (node (lf 10478164998020038557708) (lf 15772221512) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 55531042054213) (lf 105785658228184424664121374) (lf 3162411)) (node (lf 127005338427527) (lf 1695949) (lf 131407143297191) (lf 3506533))) (node (node (node (lf 92918464454789) (lf 13087522846) (lf 92918464454789) (lf 92918464454789)) (lf 12550824083) (lf 1531274456545771540) (lf 17114800375)) (node (node (lf 2080563219) (lf 117659824472116) (lf 2080563219) (lf 2080563219)) (lf 9298010295745849426076) (lf 51133398294557) (lf 141304358969537)) (node (node (lf 122608365592719) (lf 14362173526) (lf 122608365592719) (lf 122608365592719)) (lf 1630279) (lf 9371954918371161129118) (lf 3408193)) (node (lf 1433773) (lf 5167947789) (lf 1958123) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 7449731087) (lf 69826438094895)) (node (node (lf 96217938911367) (lf 1335363) (lf 96217938911367) (lf 96217938911367)) (lf 4228276247) (lf 9076798002144061571270) (lf 17114833147)) (node (node (lf 14563844233) (lf 138551351017536) (lf 14563844233) (lf 14563844233)) (lf 140200551768223) (lf 139103322218653) (lf 3293443)) (node (node (lf 417827) (lf 136354877866086) (lf 417827) (lf 417827)) (lf 127008023044231) (lf 8634112179769926238370) (lf 3375445))) (node (node (node (lf 11074183301) (lf 136349106503696) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 53331750363153) (lf 16040730801)) (node (node (lf 12013723795) (lf 1335403) (lf 12013723795) (lf 12013723795)) (lf 12550824091) (lf 123709622493385) (lf 141304224653501)) (node (node (lf 120407194820755) (lf 16643981379) (lf 120407194820755) (lf 120407194820755)) (lf 1597507) (lf 69825498701911) (lf 3326235)) (node (lf 99517413499013) (lf 110514274869385) (lf 129757741613220) (lf 3375457))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 11879686313) (lf 5704933395) (lf 1666398938913718322)) (node (node (lf 117110136283283) (lf 15302197348) (lf 117110136283283) (lf 117110136283283)) (lf 139100906021045) (lf 14832853147) (lf 9445881521099734106334)) (node (node (lf 121508719730843) (lf 117661971955796) (lf 121508719730843) (lf 121508719730843)) (lf 55531042021381) (lf 140202833862871) (lf 3309873)) (node (lf 97318121824421) (lf 1695939) (lf 1108012517094375590) (lf 3424615))) (node (node (node (lf 11342585993) (lf 123155906297886) (lf 11342585993) (lf 11342585993)) (lf 29140480991253) (lf 121510599237781) (lf 17114783959)) (node (node (lf 5838725143) (lf 12080472116) (lf 5838725143) (lf 5838725143)) (lf 4362592303) (lf 53332555767837) (lf 17249050873)) (node (node (lf 1302673) (lf 139652339056726) (lf 1302673) (lf 1302673)) (lf 47833655336967) (lf 1585320401457348688) (lf 3211591)) (node (lf 1433763) (lf 14027432133) (lf 68726792429645) (lf 3408249)))) (node (node (node (node (lf 873787397950718084) (lf 86871082516496) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 14966972615) (lf 16040911055)) (node (node (lf 10035389090457605750796) (lf 14227767331) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 532533) (lf 9076798002144061472918) (lf 17114816699)) (node (node (lf 17044376608787) (lf 14227767363) (lf 17044376608787) (lf 17044376608787)) (lf 1144019871287591070) (lf 139103053652125) (lf 3514795)) (node (node (lf 1466531) (lf 16644923512) (lf 1466531) (lf 1466531)) (lf 8486466157489704943750) (lf 59930430971973) (lf 3490133))) (node (node (node (lf 1105927) (lf 10469269532) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 15101206735) (lf 140753462198480)) (node (node (lf 7748434236364146507923) (lf 16912449571) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570860085) (lf 16711885013) (lf 1153060609606910140)) (node (node (lf 981871590655615122) (lf 17046683715) (lf 981871590655615122) (lf 981871590655615122)) (lf 811075) (lf 69825498701855) (lf 3359007)) (node (lf 8412490009117514285188) (lf 972891882211819716) (lf 61029942616103) (lf 3514795))) (node (node (node (lf 1188959098322862084) (lf 138548935098396) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879653521) (lf 14698586323) (lf 2023603)) (node (node (lf 14295408773) (lf 16644374648) (lf 14295408773) (lf 14295408773)) (lf 139101174472885) (lf 14698569883) (lf 9445881518900173848766)) (node (node (lf 10551960982613777399830) (lf 14227955796) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 125908377215173) (lf 140202699612375) (lf 3522869)) (node (lf 96768366002340) (lf 1925339) (lf 57731273498697) (lf 3342701))) (node (node (node (lf 1155085) (lf 15771877406) (lf 1155085) (lf 1155085)) (lf 103915996995749) (lf 972894631594852500) (lf 141303956299993)) (node (node (lf 10671546503) (lf 139650057355316) (lf 10671546503) (lf 10671546503)) (lf 69823350956063) (lf 68725718556749) (lf 17249050817)) (node (node (lf 15101075615) (lf 15772418144) (lf 15101075615) (lf 15101075615)) (lf 98530627489893313900199942) (lf 193520556818512) (lf 3408201)) (node (lf 1925307) (lf 15906480325) (lf 16980484325) (lf 3506553))))) (node (node (node (node (node (lf 286727) (lf 3391869) (lf 286727) (lf 286727)) (lf 7315267629) (lf 6376005711) (lf 15906480301)) (node (node (lf 918828892453732493) (lf 1376419) (lf 918828892453732493) (lf 918828892453732493)) (lf 99517749035156) (lf 1540282755446358086) (lf 17181909208)) (node (node (lf 963857191810515078) (lf 117660629778496) (lf 963857191810515078) (lf 963857191810515078)) (lf 69823216607263) (lf 139103322218715) (lf 17248821441)) (node (node (lf 1581201) (lf 15301697636) (lf 1581201) (lf 1581201)) (lf 113812943986823) (lf 17248821469) (lf 3195211))) (node (node (node (lf 2483134469) (lf 105562780467216) (lf 2483134469) (lf 2483134469)) (lf 7449468967) (lf 16040714383) (lf 140203773452495)) (node (node (lf 1812111379) (lf 15033720928) (lf 1812111379) (lf 1812111379)) (lf 8254873627) (lf 14564384981) (lf 1711436586065690716)) (node (node (lf 10404369013426501148690) (lf 15033983072) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953575613) (lf 9298154428528259072156) (lf 3178765)) (node (node (lf 10773132750418740527108) (lf 138555109113976) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 57729796874309) (lf 13134568226422339960868) (lf 3473751))) (node (node (node (lf 10134560903) (lf 10469531676) (lf 10134560903) (lf 10134560903)) (lf 1369121227842879504) (lf 15101206733) (lf 140753327751344)) (node (node (lf 46732801187861) (lf 12886278208) (lf 46732801187861) (lf 46732801187861)) (lf 68723570810925) (lf 9150593986187843240136) (lf 1720444884832075870)) (node (node (lf 51129237069845) (lf 125357748158536) (lf 51129237069845) (lf 51129237069845)) (lf 1613893) (lf 52232641437727) (lf 3227941)) (node (lf 96218610196615) (lf 972891882211803272) (lf 13208364209366475784230) (lf 3391845))) (node (node (node (lf 11342520455) (lf 98966650126366) (lf 11342520455) (lf 11342520455)) (lf 417811) (lf 8043744303020015894674) (lf 1859763)) (node (node (lf 117110136283269) (lf 13087703092) (lf 117110136283269) (lf 117110136283269)) (lf 139100905971869) (lf 68725987057755) (lf 141304359002305)) (node (node (lf 14966579355) (lf 123159664394326) (lf 14966579355) (lf 14966579355)) (lf 7822338331541218279556) (lf 140202699579551) (lf 3391803)) (node (lf 385069) (lf 7315529805) (lf 876643) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (lf 7315234829) (lf 7449731143) (lf 1957999)) (node (node (lf 25840603766799) (lf 12886237248) (lf 25840603766799) (lf 25840603766799)) (lf 516135) (lf 12617996332616565440534) (lf 8389615675)) (node (node (lf 14563860617) (lf 12885778496) (lf 14563860617) (lf 14563860617)) (lf 140200686117039) (lf 123709890928845) (lf 3195139)) (node (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (lf 127008023109831) (lf 6913040483) (lf 3342667))) (node (node (node (lf 11074084997) (lf 117657408552976) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 53331750395977) (lf 16040960177)) (node (node (lf 10403094675) (lf 15436374118) (lf 10403094675) (lf 10403094675)) (lf 16845873339) (lf 136903762043081) (lf 1711436585126035516)) (node (node (lf 102814874558611) (lf 15436636262) (lf 102814874558611) (lf 102814874558611)) (lf 17248559293) (lf 69825498701915) (lf 3178773)) (node (lf 99517145063557) (lf 12101532530700077023240) (lf 129757741858980) (lf 3490139))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (lf 12953460911) (lf 1728595) (lf 811091)) (node (node (lf 14295408787) (lf 14228455508) (lf 14295408787) (lf 14295408787)) (lf 106115557187765) (lf 14967087323) (lf 14093884496544365527102)) (node (node (lf 10537361557) (lf 136352864600136) (lf 10537361557) (lf 10537361557)) (lf 46734143692805) (lf 123710025195735) (lf 3244331)) (node (lf 783718705347707014) (lf 1679555) (lf 1108016365720846534) (lf 3539301))) (node (node (node (lf 11342520453) (lf 109961766567966) (lf 11342520453) (lf 11342520453)) (lf 837768498751226002) (lf 1531270608053633044) (lf 16712130791)) (node (node (lf 5838659603) (lf 123157382692916) (lf 5838659603) (lf 5838659603)) (lf 1564735) (lf 68725718605853) (lf 17249067233)) (node (node (lf 8191210140077751713934) (lf 15772336214) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 47834058006599) (lf 9371950412022486253726) (lf 3506497)) (node (lf 1417379) (lf 7315628109) (lf 1925347) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 14027448519) (lf 13503516619794991923246)) (node (node (lf 783713206245908614) (lf 1597603) (lf 783713206245908614) (lf 783713206245908614)) (lf 3422871575) (lf 8191327264458147414166) (lf 16980599003)) (node (node (lf 1777801) (lf 139650862661696) (lf 1777801) (lf 1777801)) (lf 864796144299262110) (lf 139103053717709) (lf 3326211)) (node (node (lf 811043) (lf 138553901154406) (lf 811043) (lf 811043)) (lf 8486466157489772093634) (lf 1876069) (lf 3391829))) (node (node (node (lf 13221666949) (lf 138548129792016) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 12396576851988690042896) (lf 17248919729)) (node (node (lf 14161207443) (lf 1925283) (lf 14161207443) (lf 14161207443)) (lf 9224227824150620029082) (lf 15101272277) (lf 141304224522429)) (node (node (lf 120409073901723) (lf 16644595832) (lf 120409073901723) (lf 120409073901723)) (lf 565315) (lf 53332690001951) (lf 3440925)) (node (lf 125906229502117) (lf 114912455614601) (lf 1892455) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 10469859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12953460909) (lf 6107619411) (lf 2056439)) (node (node (lf 12147990677) (lf 15436415078) (lf 12147990677) (lf 12147990677)) (lf 139100906021021) (lf 14967070931) (lf 9445881521099734106302)) (node (node (lf 14832607389) (lf 123159530176596) (lf 14832607389) (lf 14832607389)) (lf 117111747322053) (lf 123710025162911) (lf 3375413)) (node (lf 92919941079177) (lf 1794255) (lf 1108016365720617126) (lf 3457383))) (node (node (node (lf 13490069641) (lf 125354929586206) (lf 13490069641) (lf 13490069641)) (lf 4094074917) (lf 121510330671253) (lf 16577781975)) (node (node (lf 5838659591) (lf 15772057652) (lf 5838659591) (lf 5838659591)) (lf 4362592287) (lf 68725987057741) (lf 141304224751841)) (node (node (lf 1581215) (lf 125359358771296) (lf 1581215) (lf 1581215)) (lf 56629748359175) (lf 1585320401457348688) (lf 3227975)) (node (lf 1532079) (lf 14832771277) (lf 68726792429613) (lf 3424633)))) (node (node (node (node (lf 1089541) (lf 9663963152) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 16040714439) (lf 16040911023)) (node (node (lf 10035389090457605750792) (lf 14228414548) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 991285) (lf 9076798001593970114710) (lf 16846119099)) (node (node (lf 32437673631771) (lf 14228676692) (lf 32437673631771) (lf 32437673631771)) (lf 1144019321196232862) (lf 9298167940976811344076) (lf 3547567)) (node (node (lf 1859747) (lf 16912449643) (lf 1859747) (lf 1859747)) (lf 1646665) (lf 13134568226422340206660) (lf 3539285))) (node (node (node (lf 4764803079) (lf 10940022812) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 14027448465) (lf 140753462198448)) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (lf 68723570860061) (lf 136904298930377) (lf 1153060609606779068)) (node (node (lf 981886983952629915) (lf 17047249022) (lf 981886983952629915) (lf 981886983952629915)) (lf 1614019) (lf 69825364451415) (lf 3440927)) (node (lf 8412526040113556504708) (lf 7969930299079227113608) (lf 61029808365607) (lf 3539297))) (node (node (node (lf 1188989884648439812) (lf 139648446742556) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1466419) (lf 14295916691) (lf 2056419)) (node (node (lf 14295670933) (lf 16912810108) (lf 14295670933) (lf 14295670933)) (lf 139101174472877) (lf 16846119067) (lf 9408965512754617893054)) (node (node (lf 10551960982613777399822) (lf 15772319828) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 117111478853765) (lf 122610245099679) (lf 3408183)) (node (lf 792726454291169416) (lf 1053962173398220994) (lf 66527500755017) (lf 3211631))) (node (node (node (lf 15944059559941) (lf 136350046027806) (lf 15944059559941) (lf 15944059559941)) (lf 99517816152213) (lf 990909030104334484) (lf 140754200477912)) (node (node (lf 14429708439) (lf 12885450816) (lf 14429708439) (lf 14429708439)) (lf 8523341883) (lf 51132995575837) (lf 141304224555201)) (node (node (lf 1286289) (lf 136354475212896) (lf 1286289) (lf 1286289)) (lf 98531217785703672605851654) (lf 193520556802128) (lf 3424585)) (node (lf 1053944579064430754) (lf 13758931085) (lf 15906676941) (lf 3539321))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 7449747535) (lf 139104127590605)) (node (node (lf 918828892453707908) (lf 12080021539) (lf 918828892453707908) (lf 918828892453707908)) (lf 846776247694688404) (lf 1540282755446358038) (lf 2056315)) (node (node (lf 1237141) (lf 123158187999296) (lf 1237141) (lf 1237141)) (lf 106115691405471) (lf 139103053766869) (lf 9482770506747171569856)) (node (node (lf 1843345) (lf 15772450916) (lf 1843345) (lf 1843345)) (lf 127008023060679) (lf 17248821457) (lf 3244363))) (node (node (node (lf 2483200005) (lf 9664225296) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 8781650092566125265038) (lf 140203773452463)) (node (node (lf 1812127763) (lf 15301640227) (lf 1812127763) (lf 1812127763)) (lf 94905178124558541550665754) (lf 123709622509769) (lf 1711436586065690684)) (node (node (lf 87421711769747) (lf 15301640259) (lf 87421711769747) (lf 87421711769747)) (lf 12953575601) (lf 9298167940976408625308) (lf 3326223)) (node (node (lf 99517413531813) (lf 139654620758136) (lf 99517413531813) (lf 99517413531813)) (lf 12101532530700077023300) (lf 125909316706469) (lf 3490135))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (lf 106114751783081) (lf 15101206729) (lf 1007715)) (node (node (lf 46732801122309) (lf 1376323) (lf 46732801122309) (lf 46732801122309)) (lf 68723570810909) (lf 1794139) (lf 1720444884832075838)) (node (node (lf 10478164998020038606868) (lf 126457259802696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 46734412161093) (lf 69825364418591) (lf 3309861)) (node (lf 127005338443943) (lf 647245) (lf 131407143526567) (lf 3424613))) (node (node (node (lf 13490004103) (lf 105563719991326) (lf 13490004103) (lf 13490004103)) (lf 12550840499) (lf 1744981) (lf 1728691)) (node (node (lf 7822230220957683957892) (lf 109963242962996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139100905906333) (lf 53332555816989) (lf 17249067257)) (node (node (lf 12819095703) (lf 125358687682646) (lf 12819095703) (lf 12819095703)) (lf 8412634141899923931268) (lf 140202699514015) (lf 3178813)) (node (lf 385059) (lf 6241755205) (lf 1007723) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 5302181903) (lf 69826438291535)) (node (node (lf 43432789811215) (lf 548899) (lf 43432789811215) (lf 43432789811215)) (lf 516119) (lf 122610110882003) (lf 8523833435)) (node (node (lf 1220745) (lf 15772155968) (lf 1220745) (lf 1220745)) (lf 140200686117023) (lf 139103322218709) (lf 3227907)) (node (node (lf 303139) (lf 15435915366) (lf 303139) (lf 303139)) (lf 118211393151111) (lf 106993846205060452603936802) (lf 3391821))) (node (node (node (lf 13221568645) (lf 123154966773776) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 44535388905489) (lf 17248936145)) (node (node (lf 12013707411) (lf 876579) (lf 12013707411) (lf 12013707411)) (lf 12819325107) (lf 14564384969) (lf 139105067180253)) (node (node (lf 120407060603027) (lf 1925187) (lf 120407060603027) (lf 120407060603027)) (lf 17248559281) (lf 53332690034719) (lf 3227925)) (node (lf 125906229469349) (lf 12101532530700077006856) (lf 125909249589412) (lf 3211615))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (lf 11879702673) (lf 5839167571) (lf 811059)) (node (node (lf 99516339626131) (lf 14362673238) (lf 99516339626131) (lf 99516339626131)) (lf 139101174472891) (lf 14832853203) (lf 140204310388959)) (node (node (lf 12684861595) (lf 138551887888456) (lf 12684861595) (lf 12684861595)) (lf 55530236715013) (lf 140202833862875) (lf 3309867)) (node (lf 1035923583082487970) (lf 1794253) (lf 1108016365720846502) (lf 3359079))) (node (node (node (lf 13490004101) (lf 116558836432926) (lf 13490004101) (lf 13490004101)) (lf 1482805) (lf 12544200348022960848916) (lf 16712130775)) (node (node (lf 2080563207) (lf 125356405981236) (lf 2080563207) (lf 2080563207)) (lf 4362592315) (lf 53332555767885) (lf 17249067201)) (node (node (lf 1302685) (lf 136353804124246) (lf 1302685) (lf 1302685)) (lf 56630151028807) (lf 1843297) (lf 3522881)) (node (lf 1532077) (lf 7315496973) (lf 2056427) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 14966989007) (lf 13503584176538449985582)) (node (node (lf 927837191354318991) (lf 13422362659) (lf 927837191354318991) (lf 927837191354318991)) (lf 4228177943) (lf 9076798002144061571222) (lf 16980598971)) (node (node (lf 118757323341960) (lf 13422362691) (lf 118757323341960) (lf 118757323341960)) (lf 1144019871287689390) (lf 121510330736797) (lf 3350935)) (node (node (lf 1351843) (lf 139653412798566) (lf 1351843) (lf 1351843)) (lf 7896134315035445444742) (lf 59930162520133) (lf 3424597))) (node (node (node (lf 13221798021) (lf 139647641436176) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 123709085573321) (lf 15906513073)) (node (node (lf 12013756563) (lf 16643981347) (lf 12013756563) (lf 12013756563)) (lf 1548349) (lf 136903762026697) (lf 139104127525053)) (node (node (lf 120409073868947) (lf 16912449603) (lf 120409073868947) (lf 120409073868947)) (lf 581699) (lf 69825498701903) (lf 3490077)) (node (lf 125906229436549) (lf 114912455598217) (lf 57731273482279) (lf 3440993))) (node (node (node (lf 1122313) (lf 15771861020) (lf 1122313) (lf 1122313)) (lf 11879686289) (lf 5839151123) (lf 2023651)) (node (node (lf 14295474325) (lf 1376363) (lf 14295474325) (lf 14295474325)) (lf 106115557138605) (lf 16846151899) (lf 9445881521099733975230)) (node (node (lf 1302559) (lf 125358553464916) (lf 1302559) (lf 1302559)) (lf 125907840344261) (lf 140202833862863) (lf 3424565)) (node (lf 97318121808009) (lf 1925327) (lf 9076870067985174806694) (lf 3506535))) (node (node (node (lf 110512261177481) (lf 126454441230366) (lf 110512261177481) (lf 110512261177481)) (lf 4094074901) (lf 990910679573217476) (lf 2039929)) (node (node (lf 10671546515) (lf 136351522422836) (lf 10671546515) (lf 10671546515)) (lf 8523358271) (lf 53332555702301) (lf 141304224751809)) (node (node (lf 1843359) (lf 126458870415456) (lf 1843359) (lf 1843359)) (lf 56630687948871) (lf 193520556818524) (lf 3342663)) (node (lf 1925295) (lf 15906513101) (lf 13429720636300764741676) (lf 3449251)))) (node (node (node (node (lf 1409359877) (lf 10939924496) (lf 1409359877) (lf 1409359877)) (lf 4228259887) (lf 13893165199) (lf 17114718415)) (node (node (lf 7674638247921714299016) (lf 14362001443) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 991297) (lf 123709622509781) (lf 9372081034554964132026)) (node (node (lf 50029859676187) (lf 14362001475) (lf 50029859676187) (lf 50029859676187)) (lf 1581121) (lf 8265136760400524181660) (lf 3383707)) (node (node (lf 1351717) (lf 16913358972) (lf 1351717) (lf 1351717)) (lf 44535120453701) (lf 13134568226422340206628) (lf 3359063))) (node (node (node (lf 2617434119) (lf 11275567132) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 123709085556937) (lf 130857723101360)) (node (node (lf 46731190509587) (lf 17046683683) (lf 46731190509587) (lf 46731190509587)) (lf 68723839311925) (lf 15101272265) (lf 1139548160517701820)) (node (node (lf 981886983818403986) (lf 116561655005256) (lf 981886983818403986) (lf 981886983818403986)) (lf 1630403) (lf 52232909938719) (lf 3490079)) (node (lf 1368103) (lf 936859236700815496) (lf 13208364209916567371846) (lf 3228003))) (node (node (node (lf 9731907719) (lf 10603487262) (lf 9731907719) (lf 9731907719)) (lf 434227) (lf 14698602707) (lf 2056403)) (node (node (lf 99516339626117) (lf 17047027838) (lf 99516339626117) (lf 99516339626117)) (lf 139101174472861) (lf 9224371956933029675162) (lf 141304359002361)) (node (node (lf 10551960982613777367054) (lf 136353669906516) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 125907571875973) (lf 140202699612319) (lf 3506487)) (node (lf 92919873962120) (lf 1679437) (lf 66527500738633) (lf 3244399))) (node (node (node (lf 24740957921293) (lf 138549069316126) (lf 24740957921293) (lf 24740957921293)) (lf 103915996881045) (lf 990910679573102740) (lf 17181909238)) (node (node (lf 14429642887) (lf 13087801408) (lf 14429642887) (lf 14429642887)) (lf 69823216705567) (lf 68725718556701) (lf 17249018081)) (node (node (lf 1581213) (lf 138553498501216) (lf 1581213) (lf 1581213)) (lf 98531217821735768159698950) (lf 15101321437) (lf 3457353)) (node (lf 1417261) (lf 15906611405) (lf 15906676909) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12124d5c3710909 0xa224d6c3770a62 0x1b2206fc0df035a 0x26c618189af8d12) (w 0x11a24d9c44f090d 0x7f24dac6a50c92 0x1b224dbc309061a 0x201c3e249b98c92)) (q (w 0x26f616c82829377 0x26fe33985610925 0x1de44e0c8110f3d 0x270e29d89b08ef3) (w 0x1ed44e2c8071009 0x15dc4e4c6a5138f 0x27362f984f51397 0x273e32d86650b9d))) (q (q (w 0x274632c865f0da5 0x11e42fd803506cd 0x116c34a86b908ee 0x534056813893a7) (w 0x27563288486829b 0x275e35c865f08f1 0x11aa4ecc6930d71 0x19cc24b49db889e)) (q (w 0x6a4efc0fd13bb 0x203a4f0c0cb01b2 0x279640189e39022 0x1a242a386a90d92) (w 0x3dc07d801a93cf 0x27ae079848893d3 0x196424d49ed889e 0x15441c08495892a)))) (q (q (q (w 0x27be1ae847a8937 0x17ec47749f181ca 0x17ec4ab49f391f2 0x1bd448349f592c2) (w 0x1c0c48949f78dee 0x1ae24fbc9f712fe 0xc2c0fe49f98caa 0x16342df4307860e)) (q (w 0x12ec261893e8617 0x253425c895e93f7 0x13044a149fd93f6 0x12fc4a649ff8986) (w 0x23a2500c9ff12fa 0x1fc2501c8e70972 0x1af2502c80f1022 0x11e2503c6930dca))) (q (q (w 0x20443c94a0981ba 0x5ec4884a0b8f3e 0x1cd2506c97d10fa 0x194a3abc7570fee) (w 0x1e4c3f4c71f0fd2 0x2846403876a941f 0x21ca509c8010f09 0x234250ac18902ea)) (q (w 0x1af250bc8cd096a 0xb6c5034a198d26 0x287640887b29437 0x28862bd8a1f901e) (w 0x1214511ca0b08d9 0x7f2513c44f144b 0x1ed42bc4a298626 0x15ea516c7191457))))) (q (q (q (q (w 0x1db63b6871b0f72 0x28be4a184af12c9 0x28bc25584bf1281 0x28c650a8906945f) (w 0x624519c17710cd 0xe2402a4a359462 0x1f543f387a4946f 0x1cc43f087889473)) (q (w 0x1b9c34247318792 0x1f8632685a08f13 0x1ed451dc8070f29 0x28fe3d98574947b) (w 0x240a520c5fb0b55 0x1e7a521c9010972 0x29162ba8a1d943a 0x1e5438c87b50af9))) (q (q (w 0x52c3ab8278948f 0x29261c385d28eaf 0xc8a525c7bb0f71 0xa94092476d8eda) (w 0x28b43ca41258992 0x13261c38498854b 0x1e5a516c6890d89 0x11bc39a8a4d8fee)) (q (w 0x155424b47358296 0x294632486c4949f 0x11c2529ca210d91 0xd5423b42a5854a) (w 0x240425f890694ab 0x296634986ba94af 0x69c0d7898703f9 0xe2424a4a5b832e)))) (q (q (q (w 0x297e17b86c894bb 0x1b8c50c4a618d12 0x29960bf883894c7 0x299e42080dd1095) (w 0x29a60b780d510c9 0x7f2535c65b0505 0x130c47b4a6d84a2 0x26dc4b14a6f91ce)) (q (w 0x11fa538c89d12ba 0x19bc4b94a7386aa 0x3744614a758cd6 0x3744734a77919a) (w 0x3744af4a79927e 0x17ec3604a7b91ee 0x29fe06e811694fb 0x1b0238dc71b0e6d))) (q (q (w 0x3744b1473785b6 0x1ec43c54a8191f6 0x2a0e0f483c90e9e 0x2a162f5862103f9) (w 0x1a02543c2cf05ba 0x9a41414a898cde 0xcc2546c0d31517 0xe2400d4a8f84b2)) (q (w 0x2a4e310863c9523 0x1d4254ac2db0d79 0x11e23a8c1e90e2e 0x14c0ef4a9788b2) (w 0x69c4db83309533 0xb9435e4a9b85b6 0x2a7e34b81fc953b 0x23a24efc56513bd)))))) (q (q (q (q (q (w 0x299e53380d501ae 0xf0a550c51908f1 0x6a551c3c107e6 0x1b0249ac8b9126a) (w 0x2a9e28d8aa58c02 0x2aa625784c312dd 0x2aa44a684b11281 0x1f243f387989557)) (q (w 0x2abe2d0846d155b 0xd5428b80d108fd 0x2ac6299857a81a3 0xa0a559c4d90ad5) (w 0x291c2384ab585ca 0x1e6e3dd879a956f 0x238255cc6df0cfd 0x2a4255dc8ed0312))) (q (q (w 0x6244814a91867e 0x241255fc955157b 0x78a560c9650312 0x2b160d78ac384b2) (w 0x2b1e0c0817f120d 0x2b260c0816f10e5 0x2b2e0cb819903bd 0x1fd2566c5f10d81)) (q (w 0x28ec3f94acf8fee 0x2b4e2a68a5c95a3 0x1f3a2aac5550929 0x2b563e187cf9022) (w 0x137a56bc68f0d91 0x199c1404ad98d2a 0x2b76288858895b7 0x1a023a7c74f03d1)))) (q (q (q (w 0x7240f04adf8cd6 0x2b8e2898a9c95c3 0x137a572c3fb0c75 0x19e2097c463025e) (w 0x18343654ae795a2 0x2bae2dc86ca95d3 0x94612881a703c5 0x2bb630182530c89)) (q (w 0x203c577c9b9090d 0x1ecc407c71f0f3e 0x91c0f04af18af6 0x99c08281fd009e) (w 0x2bce1288acb0166 0x2186430886b0035 0x21ae07e80ff01f2 0x228449089e910e1))) (q (q (w 0x13e40a5486b90d6 0x2bd610b863c93d3 0x14cc5784af783c6 0x2be612c81e095e3) (w 0x1aa257dc7f71011 0x13443344afd89f2 0x2c06336868295ff 0x25ca581c51714e5)) (q (w 0x2c1635486890dce 0x240a583c60b0c7d 0x28444024b098e02 0x2c2e37389629423) (w 0x19a2586c35b0b5d 0x12dc3414b0f8d3a 0xf2450987dc9623 0x1e8a589c6151427))))) (q (q (q (q (w 0x2c5e40a8b158fee 0x1edc3bec7f70ef9 0x2c6e2bd83ad1633 0x1c3a58ec6930da5) (w 0x1c3a68b1f8fde 0x2c8e10b81e29643 0x2c9616982e303f9 0xf240038b1f0f0d)) (q (w 0x27264e48572963f 0x2c9e38c88050d51 0x15f4594c9c70d51 0x2cb629984849657) (w 0x2cbe3ca88070ef5 0x2cc6095850b09bd 0x16b2599c26703f9 0xb9c0fe4b358c0e))) (q (q (w 0x287c36442e785aa 0xbec29d8a52966f 0x1c5638b871494a7 0x1e0a38bc2690175) (w 0x1c961e487250ffe 0x6bc2d6863503c5 0x11a4326859c9673 0x1f1638c87950f8a)) (q (w 0x205c59dca4b0ae5 0x2cfe4e1853b167b 0x1d7c5a0c7bb0f4d 0x33e0678a8a9687) (w 0x1b225a2c0df0036 0x1ecc2bb4b478d0e 0x12145a4c79f0e3e 0x2d36278844f1697)))) (q (q (q (w 0x19a25a7c6890d49 0x3142354b518d2a 0x19b433f4b5389e6 0x2d5e34486a896ab) (w 0x24025acc9c70af9 0x12125adc9090696 0x18141ee4b5d889e 0xcfc321863d082a)) (q (w 0x2ca6594857696bf 0x2d8632182130c75 0x240a5b1c4a30cf9 0x2d843054b658536) (w 0x1a6c0fe4b678c76 0x1e063dd878096d3 0x11a25b5c5f10c79 0x29344044b6d8696))) (q (q (w 0xd14352847116df 0x2dc62d685af0be2 0x2dce354864908d5 0x1c3e388870f000d) (w 0x11ac388ca0b1659 0x8ac1984b75889e 0x112c31d4b778462 0x2dee214863a96f3)) (q (w 0x18f432183f70c15 0x239c1a588ee96fb 0x2e063a887e496ff 0x18fa5c1c5f10c7d) (w 0x10cc4114b858852 0x2e2638e8760970f 0x7f25c5c2690035 0x1c044624b8d838e))))))) (q (q (q (q (q (q (w 0x1c7638e875a971f 0xd923adcb2103d1 0x16b42d7802f07f6 0x15f2590c1af1672) (w 0x1d340f44b919632 0x2e4e5b7846a8e9b 0x7f23c3c7870791 0xb440fe4b95859a)) (q (w 0x6b45c542e185c2 0x1aa25c5c2890506 0x20142348b978c92 0x23ea38cc7190f2a) (w 0x1bcc4d44b998dce 0x8541414b9b8dce 0x2e7e379867e973b 0x2e7a5d0c6f70cfd))) (q (q (w 0x1f9c3bf4ba38cda 0x9b605b826c8eff 0x11a25d2c6090b59 0x1c240034ba789de) (w 0x1c0433f47098e16 0x2ea627985768e17 0x2da25a6c5331699 0x157c36e4b698bde)) (q (w 0x20145824bab8d32 0x2eb63808904960b 0x1e4c38f879f0911 0x2d24596471f88d6) (w 0x1a4c36a4b498a66 0x2ec62278b2c975f 0x89c30a82f11701 0x16ba178c6c50d92)))) (q (q (q (w 0x6dc5834bb386c6 0xa0c14482690036 0x71c1708b44960f 0x71c4664b458332) (w 0x122c50e857a976b 0x182a5dcc535176f 0x1b9c31f869f03de 0x14cc46f4bbb8bde)) (q (w 0x205c1784bbd919e 0x1ee459487bb0582 0xbc629986890aee 0x1b723dcc1270175) (w 0x1bcc47c4bbf8622 0x2f0e3368bc18cfe 0x216c2798b491735 0x19fc1b588dd168a))) (q (q (w 0x14c19f839707ae 0x258422784c31786 0x12c45d189710976 0x244a5a2c66d0d06) (w 0x13cc5ba4b9b8e02 0x12ec3414bc3818a 0x2f1e2588682978b 0x1bcc3214bc98cda)) (q (w 0x2f3626186829797 0x1c045e7c29b1225 0x19b433f8ba3168a 0x2f462618684968b) (w 0x11aa5e9c7011229 0x125c4674bd5817a 0x2f661638b2897af 0x24125edcb5b08d1))))) (q (q (q (q (w 0x1a0c25881750536 0x2f745e3887097bb 0x2f7e336853317bb 0x194c30a81951701) (w 0xaec1388407044e 0x1b144d785e10416 0x1fb435286a90ae6 0x1eec40187b3102a)) (q (w 0x1e8c3d388110fee 0x113c5d88b750f3e 0x2f7c5ee84f10d12 0x2d141b5866d0b6a) (w 0x21bc0ba8b649703 0x2e065c0866d178a 0x2eb25eec66d1789 0x1dc43b0829901e6))) (q (q (w 0x26c418188190536 0x14ec5a281bf04be 0x10b42b947619702 0x19b45e387609703) (w 0x2f7e14d8bd28ec3 0x1a6c5df47618ec2 0x2f863368bcc977f 0x12225f1c0e90911)) (q (w 0x2d0c2444be58f42 0x1b9c3b04b438532 0xdac5a68b988ec3 0x19b45e288e9168a) (w 0x1d863b08bc911d6 0xdac2278b4917a5 0xb5c5ca4b9989e2 0x2f245cc8bac972b)))) (q (q (q (w 0x8541744b99968a 0x2e663738b98975b 0x2c225e9c0f310dd 0x2c263368bc51732) (w 0x212c27c82f11615 0x16d40cc8bb505c2 0xe5c20083d7168a 0x254c5848053067e)) (q (w 0x2f1444d895b1792 0x19b43b086830986 0x6cc1158b0685e3 0xa0c134801b039a) (w 0x6ce0cc8b8b0512 0x1e5c234844f119d 0x16bc40483450fee 0x18fc2f8860b0d5a))) (q (q (w 0x1e5e15b86a104f6 0x119433481b71775 0xa145e286a10036 0x27b44404b0793c2) (w 0x270c4384b09969a 0x1e844098b0912e6 0x2e405a880702da 0x1a7c3568669100a)) (q (w 0x6ec2d586e70be2 0xa14583800b06ca 0x8ac11881c70f2e 0x17241b581eb03ea) (w 0xadc20f83d5178a 0x10540d982f109e2 0xe5c1eb83cb0836 0x27845e486830986)))))) (q (q (q (q (q (w 0x172c35087610332 0x2d14336833f00a6 0x107e0b9882c816b 0x15f429d843310e2) (w 0x2c1440387b50aee 0x1a0c33b89731556 0x20da34fc6e709e2 0x15f4219879782e6)) (q (w 0x22043ca88070f6a 0xd2c29a84690f2b 0x2d344a8898d1696 0x130c373869f089e) (w 0x73459084f10d06 0x6cc15b82f1016a 0xe5c1eb83cb082a 0x1d844f086830986))) (q (q (w 0x19b40cc8bc9178a 0x1724029833f06d6 0x2d545a286a10b96 0x6ce2608684816b) (w 0x11a2178c4c10d05 0xd2c35685c996de 0x1a7e22c847a8b97 0x1b223b0c8110f85)) (q (w 0x1aa2402c54705f6 0x31427f89db16de 0x3cc5a149e1858e 0xfdc31e4b058606) (w 0x8cc04c4b078c86 0x16fc32386cc8133 0x2c2e27f89da9613 0xa02544c4a91511)))) (q (q (q (w 0x84c35d8661041e 0x2d1627f846a9643 0x2e2e08e811f1505 0xbc25ccc7f71029) (w 0x2cbc1d74bb58cda 0x2eee57d87c6965f 0x2f9e22f854d0925 0x160624e85810931)) (q (w 0x2fa64d98a0b08d5 0x2fae16d899f1729 0x1b5a5f6c0bd0505 0x2e4c3544bef8ab2) (w 0x28e42444b9389fe 0x99c0dd828097e3 0x18445414bf383de 0x19342e14bf58c1e))) (q (q (w 0x1de63bc83aa97ef 0x1c7e22783710e3d 0x170a5fcc5471361 0x1e9c32787bb0fae) (w 0x1aaa327c4891686 0x2d0e23787a796de 0x16723e3c7f70f8d 0x2e643e94bfb955a)) (q (w 0x1f563f387d49733 0x1d6a5fec08d1715 0x47408d808b011a 0x11a23adc15b02be) (w 0x2eec3554bff9416 0x1f9c3e44c018b4a 0x1f9e37f86848f93 0xa1414182a91759))))) (q (q (q (q (w 0x300e06a8288975b 0x1af4602c6610505 0x11a423684e1017a 0x1aa457d87f4980f) (w 0x2bee34487f58cf2 0x1fc25fbcbf70911 0x19e42458c099382 0x281433c4c0b86e2)) (q (w 0x19e46048486940b 0xad2606c44f1813 0x2c5c4d941298252 0x304650289ae981f) (w 0x304e015802d0511 0x2b4633c8ad108d5 0x736118804f0399 0x1e7a60ac5fb0d75))) (q (q (w 0xd2c24485a10ec2 0x2fe23b0c58d06e2 0x305e0798547181e 0x2f406a8b4510b1) (w 0x306e02485d29833 0x303260ec0dd08f5 0x197436a4c1f8a8e 0x2532610c6710bae)) (q (w 0x19941404c238e3e 0xa12613c5ad184b 0x116460e4c298cca 0x30b611786d49857) (w 0x1a617c4470c85 0x1fc5c547158e2a 0x173a618c1470296 0x153424a4c338ce2)))) (q (q (q (w 0x30de2a98494986b 0x30e62c886750ba5 0xba24f3c2fb13cd 0x6dc1424c3b83ea) (w 0x11a40a2815a987b 0x1fdc3c9873d08da 0x121c3cf87a31022 0x17020a2c44f0696)) (q (w 0x2b9c5a2479f8b1a 0xa1261fc44f0f47 0x154c4ee4b9d973a 0x310e3f986789883) (w 0x311600580090209 0x311e16184ff13cd 0xc8c3b7c7710edd 0x16342e14c499032))) (q (q (w 0x121a626c3711897 0x151c4028b17962e 0x85c3604c4f8d12 0x314e5b486d498a3) (w 0xa1423d835b0375 0x315e22383c298ab 0x1f4a62ccb990d95 0x143c23c47d38fee)) (q (w 0xb7416781fc8fef 0x31760628b4498b7 0xbae0f581f505d5 0x2fa262fc5910b99) (w 0xbc23d4be9889e 0x1a24624880498c3 0x1dc43a04c4985f6 0x318e25e86848e83)))))))) (q (q (q (q (q (q (q (w 0x2da2632c6891009 0x319e36d86d70c42 0x31a64a782c31091 0x18645df8a2918cd) (w 0x3cc43f4a298ce2 0x31b632e85b098d7 0x2da40fe83110dad 0x1b6432a86da98df)) (q (w 0x1b6e07988768db3 0x31c64a7834b1315 0x262082c2690209 0x6640e640998096) (w 0x73e0cc81ce839b 0xe6a315c5eb0c55 0xcfc1ca439b867e 0xe6619f8398872b))) (q (q (w 0xe5a2c9c3430b25 0xd042324397867e 0xda619e836888cb 0xd9a1b2c33d06c9) (w 0x129c24d4367867a 0x7460cc81d08937 0x6ea305c5e90c15 0x65c0dc41bb832e)) (q (w 0x6f60cb81bc8373 0x9b25b1c66f16c5 0x1294615426d8566 0x31ce37f8c629857) (w 0x17e24dec0d51379 0x17842fb45f98bc2 0xdee19b837a8bef 0xdf21bfc33706fd)))) (q (q (q (w 0x63c0d2437d866e 0x185e2f18616834b 0x163a30ac5e30c29 0x1a4570458f8bca) (w 0x31362ed8c4c98eb 0x2bda590c2e31641 0x7c45af4af784a6 0x2fce0fc8bf296bf)) (q (w 0x2f624e9c3d913a5 0x178c5fa4bd989f2 0x2a6e0cb8a9a97eb 0x1a389c713000d) (w 0x1c8402140078e1a 0x2a639580a88087 0xa9a0f4c74b03d1 0x1d94153470d8ec6))) (q (q (w 0x1c863c183c8854f 0xf22395c7850791 0x1e341e4474b8f16 0xfc63c783f08793) (w 0x132a3b1c7ab0995 0x1efc2c744cb8f5a 0x163e3e0858e8ecb 0x194a3c1c7eb0ca5)) (q (w 0x204439d46538fda 0x1c36408870c8e77 0xfc2153c807054d 0x201c3b143f1900e) (w 0x1e0e40387828ec7 0x132a39fc7bb0e7d 0x1dc439c44cb8f76 0x1ca63b887288e73))))) (q (q (q (q (w 0x2a2021c7710085 0x1ffc0f440a98ee2 0x1c863ff872083d3 0x1a3a1c8010e85) (w 0x200439540079002 0x1cbe3f7872e8e57 0x1dd23a2c7ef0e89 0x1fbc3b247718fde)) (q (w 0x1c4e3d887128ecb 0x1c9a3a5c7b10e95 0x1da43a447278ed2 0x1cce3b487328e93) (w 0x6a3b4c9310035 0xd0400d43d387a6 0xcf619e801a8683 0x6a3bac8910035))) (q (q (w 0xcfc00d43338666 0xd0e1a1801a867f 0x6a1e6c3cd0035 0x232400d43d987b2) (w 0x1e2e494801a8f0b 0x6a3c6c9190035 0x23fc00d478f923a 0x1eb649c801a8f57)) (q (w 0x6a3d8c93d0035 0x24b400d47bb9242 0x1f06492801a8f7f 0x6a3f5c8e50035) (w 0x211c00d47ed9052 0x6600c83dc8037 0xf723f7c89507b9 0x541ee400f801e)))) (q (q (q (w 0xf7645a87ee802b 0x164a3b4c8b50ed1 0x66c1364593833a 0x1dd60c6877484db) (w 0xd0a199c8930665 0x6542c74343833a 0x1d960ca87648b1f 0x1e2a3c2c8850f09)) (q (w 0x22643c6478b9152 0x1e3e44e878e8f1b 0x1eb23d5c88d0f55 0x23043d847ad917a) (w 0x1eee45087ba8f63 0x1f023dfc8ad0f7d 0x22243f547c1914a 0x1fb640f87ec8fd7))) (q (q (w 0x274a00dc83d0035 0x177460547ef879e 0x1d862ed87608fff 0x200600a800f0681) (w 0x201e22e89d10c3e 0x16c635685f10b61 0x180440385571001 0x275c22e845b0bd2)) (q (w 0xd02400c50f08f2 0x11e423f845d06ba 0xb40dd48078a1e 0x24d2408c285173a) (w 0x266c00780150032 0x20a61af83c4903f 0x16b413385ff05d1 0x30a41448285107b)))))) (q (q (q (q (q (w 0x111431d4847835e 0x155c00a48918bfa 0x83c0de48958a9e 0x22d60e48c7503be) (w 0x1a6c5ce82e90505 0x9a414248c98cc2 0xdc447848e5835e 0x186431e48ff91ce)) (q (w 0x1b5c11c83149233 0xfc248ec693163a 0x14041a48081085e 0xd2c4a843f18be6) (w 0x6b4142442f931a 0x25442ef898c9243 0x21d42ef886c924b 0x255c2ef893e9253))) (q (q (w 0xafc1618840925b 0x24e621d85889263 0x117419e493d8aae 0x23ba4e9c47f1412) (w 0x253a605c8e70bbe 0x1cd263bc98b0bbe 0x57a39ac35300fa 0x57c047815b17fa)) (q (w 0x17fc0e38b6897fb 0x186448c86d50b9e 0xa0263cc5910ce2 0x2fcc1338c7b8066) (w 0x114c2288b1e97e7 0x31f65c883ae963f 0x1934144819f0b41 0x26ec2388469017a)))) (q (q (q (w 0x84c54f4c7f9476 0x1b5a54fc6c10d7a 0x2fcc1414c818d26 0x14b456b4bf384ce) (w 0x29e053812095af 0x15da090c65f0931 0x99c0944c838a5e 0x183429486d28253)) (q (w 0x157422f8b30990b 0x287c2bb4b318d2a 0x138c2968ad7190f 0x322e27184689913) (w 0x3202646c52d0aed 0x138c6414c8f8ce6 0x278c4dc846a9907 0x15dc3da87b31476))) (q (q (w 0x324e2ad881e9923 0x323264ac6970d79 0x14ec3654c8d89ce 0xffc35e4c978606) (w 0x326e1c089be9933 0x11e264ec51514a9 0x643d54c9f81ca 0x1ec2650c00f002a)) (q (w 0x328e4d1800f002a 0x229a652c2ff0d91 0x329e0c781950b3e 0x56a081c10314b9) (w 0x32ae40c8ca98e82 0x1a92165c7670595 0x128423c47678bce 0x32be2b18494995b))))) (q (q (q (q (w 0x32c615e868d0d51 0x148a659c6730db9 0x88c3634cb5899a 0xcd42344cb7843e) (w 0x1b9452c4cb98672 0x1c843ec85f89977 0x1c843c84cbd8bc2 0xe1c2494435886a)) (q (w 0x1b8458e47918cea 0x33063708c8e997f 0x6642f582351649 0x1d9e2f087669987) (w 0x80e2fa82030d59 0x33162f983510f89 0x1e7a663c0410b85 0x1fe210ec223043a))) (q (q (w 0x10442df4cc98f92 0xfc66344118816 0x332e30c8642998f 0x23f2666c58d0b39) (w 0x334649b8ccf8df6 0x1b12656c4591959 0x2682669c5e70bc6 0x33564ce890d1436)) (q (w 0x335e37086fb1229 0x335c48986ef1351 0x87c110815e99af 0x8861f6859c843f) (w 0x186466cc3870b99 0x331e2c68cc699b7 0xcf266ec5f10d71 0x180c0dd4cdf806e)))) (q (q (q (w 0x338e30c86dc99c3 0x2fae16d88bd17d5 0x339633986190ba9 0x328266fc19719bd) (w 0xf943e24ca1921e 0x17942ce4ce787c2 0xfe42914ce98bc2 0x187c58e4ceb88f6)) (q (w 0x1fe63ea87f899db 0xb8c677c60314b1 0x28663708a1899e3 0x1852679c019067d) (w 0x1b846784cf58fca 0x3c00a87ba99ef 0xeba67cc96d0032 0x173258cc57b1632))) (q (q (w 0xe1c30c849d0cc6 0x33f632e86dc99f7 0x339467d85cd039a 0x7361c386750c32) (w 0x9a40698b9d18a9 0xd541de4ce593e2 0x156c022881f0882 0x19cc64d84930932)) (q (w 0x11a267dc38908b2 0x142c40f4cff88a2 0x26dc6334d018a36 0x26dc6294d038dde) (w 0x1bbc12a824d18a7 0x341430c8b069a0b 0x1e42683c6ef0c32 0x1d3a3c8c4a108b2))))))) (q (q (q (q (q (q (w 0x1c9c0484d098602 0x10a42ba409182be 0x342e17683308e4f 0x207a686c3870785) (w 0xd9a687c4390882 0x344623c847b07f2 0x1aea689c00b01a6 0x166c3524d158d2e)) (q (w 0x321c4d74d1788d2 0x2c7411c8c6e990f 0x175268cccf1191e 0x180c35d4d1b8c3a) (w 0xeaa68ec1fd164a 0x1a245944d1f868a 0x337a691c53b1a43 0x3c1b34d25802a))) (q (q (w 0x11e423d83f91a4f 0x1b4c32e85ce9a53 0x1732695c6e70c32 0x2d4696c6d30cba) (w 0x34ae3738d2b0c32 0x1d2a633c31318cd 0x322a296c5370a5a 0x646514c8b88a2)) (q (w 0x128c23c4ca39346 0x278c4d74d2f88b2 0x2c661a28b189a63 0x15da699c4f10aed) (w 0x9340fe4d3589f2 0x1b4c4d1425584aa 0x65c1404d378bde 0x17ac69b4d398336)))) (q (q (q (w 0x34ee219882a9a6f 0xa1269eccf1136d 0x9541984d3f8cc2 0x26dc31386d89a83) (w 0x1c626a1c2d7172a 0x33ca6a2cc7f056e 0xcfa679c3810712 0x11644f84d4781a6)) (q (w 0xd661ac83c49a93 0x2a8c6a5c3690781 0x18c22483c29a9b 0x164e2f6859280c7) (w 0x353e1e1802f0775 0x11aa6a8c3690775 0x35562bb8d53947a 0x1e7a63dcc7b0505))) (q (q (w 0x11841a04d578c1a 0x15dc50f86c49ab3 0x357630f8b669ab7 0x27626afc6210da9) (w 0x1b526b0c6010a2a 0xa0a6b1c6210626 0x26ba6b2c0e305c2 0x2fcc6a04d67943e)) (q (w 0x31ec67082809ad3 0x35ae32a865b0d76 0x16826b6c61911a9 0x17cc2ce4d6f834a) (w 0x32e448d43498692 0x94c12581fc9ae3 0xd9a6b9c63f177e 0x10442bd4d7587f6))))) (q (q (q (q (w 0x35ce30c8d728823 0x35de3e5879b08d1 0x28ec2f983511369 0x100c2df49b5938a) (w 0x10462088d79880e 0x18fa6bdc7dd0c2d 0x14e42bd4d7d8c32 0x36060df81e09aff)) (q (w 0x124a6c1c5f10d59 0x8240d24d858ab6 0x336e3398cda9b0f 0x19e23fac6490fe9) (w 0x15dc6c4c7b7159e 0x363620e83989b17 0x363e33784b10d01 0x148629383cf0a41))) (q (q (w 0x3152293c53510c5 0x234c4658c3d0972 0x19e42ec85dd173a 0x37432d8659110a) (w 0x233c33988de9b23 0x1fea6c9c5350a76 0x36446cac5771496 0x365e1ad81ba9b23)) (q (w 0x237c18180f315dd 0x1c043424d998cd6 0x196c06a8ab49b37 0x367637a81b2956b) (w 0x3541414d9f91b6 0x368e14d88c49b43 0xc6a6d2c6f50d01 0x2b7a18cc31903ea)))) (q (q (q (w 0x113c568431b8dd2 0x369e14e88c295a3 0x17ec6d4c6f90d71 0x36b62ee86789b57) (w 0x1ae26d7c50f08fd 0x1bf40d94db18bf6 0x36ce34288da8367 0x367a37ac6f50d09)) (q (w 0x367e0c488c5053e 0x2a2446f8c47119d 0x367c46e84c10636 0x60441f817710c6) (w 0x310a544c189118a 0x236a621c34b1a8a 0x23145448d9f853e 0xa7c4624a898312))) (q (q (w 0x285c6d981891b6b 0x6ea50bc56f1512 0x1bfc6cf4a89806e 0x285e0c488c5142e) (w 0x2d0a6d9c6ff0d01 0x11ba5a1c6470c9a 0x167432487cb0f36 0x1a126dbcb430d56)) (q (w 0xe5a6dcc4c10e06 0x18646824dbb882a 0xa7446d4d058ce2 0xc6e260831a9b7b) (w 0x4fa6dfc4c10fcd 0x3f45274dc18556 0x11c60d4a4f8956 0x370e2fe86449837)))))) (q (q (q (q (q (w 0x170a56fc6eb15bd 0x1214245864d0522 0x20826e2c9c10f9e 0x27042434dc78866) (w 0x218a6e5c7b31b93 0x20845e281731b32 0x45c02b83a90866 0x1df41b8848b01d2)) (q (w 0x1edc46a89c113c6 0xd142bb8b010f66 0x366623d847909c2 0x15e26e6c68917b1) (w 0xa6c5c749c7938e 0x372e6e58576971f 0x1a126e7cb5711b9 0x10cc4654b8f971e))) (q (q (w 0xcc43168cba9ba3 0x374e5d7862118b6 0x204a6eac53b1b99 0xb1c4d78689164e) (w 0x2e3c6de4b2789f2 0x36f63248b28971f 0x1ed451d8c5d058e 0x233a6ebc4f10aee)) (q (w 0x1b945d74dd98a4e 0x37762278dca9bb7 0x26ca6efc8cf177a 0x1bcc3404de19382) (w 0x121c14786c89bc7 0x11aa6f2c9c113c6 0x200c3c986a904ee 0x113c27886891bca)))) (q (q (q (w 0x379e033834084ef 0x2f5a6f4c5351b95 0x377a5ebc5290a6a 0x13c4341866f0cd6) (w 0x37ae46682e511ba 0x37b6141865b0d05 0xa0c46780f31bd5 0x1a0c06a865b0cde)) (q (w 0x23446cf816f10c6 0x230c0bf88c5142e 0x11844674deb971e 0x364e29a8d9317ae) (w 0x37be24b841b0731 0x34826f8c66f0d05 0x237c5de88dd0586 0x1a0c3c486f30cde))) (q (q (w 0x234446684f30d0a 0x37ce6f5883f142e 0x367a6facd891751 0x17ec65d4df39be6) (w 0x34f46b44df785b6 0x236416d86e51bee 0x2b6c26f4df7910a 0x7bc10b8289029a)) (q (w 0x2b6e1e786990c16 0x1e14369861f0029 0x364065865b0cc2 0x85c30282890502) (w 0x221446c8d69136e 0x182a302c17515b6 0x235410b86711a0e 0x19e405e85d90512))))) (q (q (q (q (w 0x192451d8acf08d6 0x2ea44e587b50f6e 0x221446c86050a52 0x17c446988dd09e6) (w 0x23644428d688c0b 0x341e368863c95b7 0x35b62ec8d6d0c79 0x183446a81c10f3d)) (q (w 0x233c5418641039a 0x232c29a85390852 0xd2c5d4857d1906 0x35143e78a4b1962) (w 0x1fc43fd89c5136a 0x341c6b686790fe6 0x2b6c19389b703fe 0x23640ba860510c6))) (q (q (w 0x221446b88c71106 0x73646988dd09e6 0xb5c126862116f9 0x221446c81cd172a) (w 0x230c0e6ca1711a2 0x2b6e29a89b28c0b 0x3e4683c863119e 0x26ca6b6c0e901ee)) (q (w 0xb341414df981e6 0x2ec24b855b027a 0x37e4467867308c2 0x35b40ba88631b26) (w 0x360a6fdc78504d2 0x199414485ad056e 0x181261ecc3d036e 0x13cc61e86058dde)))) (q (q (q (w 0x148446e88cd107e 0x37cc46288d11bee 0x285c6f58b8f1186 0x341a6fec7b5138a) (w 0x341e07480fb01fe 0x235433885911835 0x19c46586050bba 0x37ec68381170cf2)) (q (w 0x1ecc4e085211bfa 0x23146fb87b7159e 0x23346f5883f1be6 0x285c4688b8f1186) (w 0x232c2ee88d49bf7 0x12641c483931bfb 0x113468386730cf2 0x2c2c5a28785119e))) (q (q (w 0x37ec05e80d90196 0x1edc51d89c1159e 0x233441f87b50f66 0x23144688df711ba) (w 0x2e3c4618deb1be6 0x29744654dfb942e 0x208429a8433119e 0x14a40ba818510c6)) (q (w 0x37466e8882094bb 0x218a683cd0714b9 0x364e6c98dff82ea 0x45c0c2806f1ba1) (w 0x364e6c9878501b2 0x232c37788290399 0x61408488210866 0x1e142148df70a42))))))))) (q (q (q (q (q (q (q (q (w 0x15f46838d931ada 0x20fc6fd8ba909e6 0x23145c788c31bd6 0x285c46888cd1be6) (w 0x30f606c8c3c9053 0x341e07b80f91bb1 0x1e1407d80ff1bb1 0x13cc3028c3d1a0e)) (q (w 0x2ea46fb852111ba 0x37ac41f88cd1bf6 0x2e3c4618df3118a 0x1e844e28a1711a2) (w 0x29746c946059052 0x37ec5d4857d0c0a 0x20fc6f988c509e6 0x23445c788c31bd6))) (q (q (w 0x37fa302c8cd142e 0xb6c6e748298a76 0x304c08b4a5d856e 0x32c5454d0781b2) (w 0x297468387851517 0x20a45d487b5138a 0x30e44674d0789e6 0x177446988d51bf2)) (q (w 0x270456786790bbe 0x14ec2be87b30f6e 0x208446588630866 0x19c023804902ea) (w 0x23526b6c11700be 0xc0c6ff4d938cea 0x341c6b680bd1922 0x341e46f882909e6)))) (q (q (q (w 0x6fc2dd89cf11a9 0x1834325829918f6 0x297464b86c90cf2 0x2e244e289e3159e) (w 0x1ef43da87b30f6e 0x218c29d83031752 0x3fc07c80fd0f0a 0x237c68380e91bbe)) (q (w 0x231446684f30c0a 0x230c6f5883f1be6 0x16ee50b88d1171e 0x16ec46d8d9b1189) (w 0x1a146cf45bb9be6 0xa0c16d86b5118a 0x37432c865b1412 0x18165c788c30b76))) (q (q (w 0x1a0446d82db1b69 0x29765c788c30c0a 0x307410b85a91511 0xa2433086670d76) (w 0x16ec06e8a5d0506 0x15f252ecb8f1186 0x1bec4624a899b12 0x16ec5e288db053e)) (q (w 0x236a302ca5d0c0a 0xe9a52ec29f178a 0x285c46883711722 0x28242708c1d068a) (w 0x2e465c788c30b76 0x29764628a5d0b75 0x374333832d0505 0x19a42d381ba9a0f))))) (q (q (q (q (w 0x23522d3c285173a 0x218c2e985350ffe 0x3ec028804f119e 0x2e426b6c0e901fe) (w 0x235441085dd0866 0x125c60d805f119e 0xd6c4658d6d022e 0x37450b88d10376)) (q (w 0x16ec5c788c3183a 0x2fe437788de9723 0x14d42bb87b313c6 0x3fc07d88cf10c6) (w 0x306e1b38067022e 0x2e3c46181b51721 0x35b619682889723 0x9a43c28c1b1722))) (q (q (w 0x13e406e85a70cca 0x133446888dd107e 0x30741fc852309a2 0x282450b860502fe) (w 0x230c2dd8a5d1a0e 0xdc6b64c1b971e 0x306c38088da9adb 0x29746838c1d1ada)) (q (w 0x2e3c46185bb01ba 0x233c5de8d9894bb 0x3154465866f0cd6 0x30741428037173a) (w 0x196432d80dd110a 0x341e3248dca9837 0xcb46da4d6d9652 0x196c1418c1b11b6)))) (q (q (q (w 0x37450b88d114ba 0x29765c788c30b76 0x2ca42ee8d931779 0x306e46f868915f6) (w 0x36446c9c1750a4d 0x19cc33888cf11aa 0x236c14f88c51836 0xdc62a88cb0d0a)) (q (w 0xa145ce84e1056e 0x196c60e8a090506 0x285c46888850cb2 0x2e3c46185bb01ba) (w 0x306e52e860511ba 0xdc44d58c850b7d 0x124c07f8d8c98ab 0x218c2948bd70da6))) (q (q (w 0x233c22c8d8b13be 0x1aa4343864718aa 0x1fc44e289c10f9e 0x17743fa86790fe6) (w 0x1a0446d839d11aa 0x17c413d85ac97af 0x30f42c886ad0b4e 0x1ed434388d3138a)) (q (w 0x362c2bb8b290bbe 0x350c6da427b856e 0x30ac13d85a78a52 0x37444288d908b2) (w 0xadc5eb868111b6 0x181446e8a5d1836 0x23445c788c30b76 0x23642d3427b942e)))))) (q (q (q (q (q (w 0x306c34088db110a 0x169e5c788c314ba 0x18642c8836b0b99 0x192446989c1090a) (w 0x15dc59485df0f66 0x9ec46785a71b16 0x236c30288dd17ae 0x16ec52e8c1b0d02)) (q (w 0x9ee15b8a1711a2 0x20845ebc4330af9 0x292c691886302e6 0x237c34486a91016) (w 0x181446e82b704f6 0x2e4213dca1711a2 0x285c1fc8367196a 0x337c01b86650c0a))) (q (q (w 0x9a41448667183a 0xa0c14f88c502fe 0x306c34088db01ba 0x2e3c46185bb14ba) (w 0x37414186671412 0x2e465c788c30b76 0x13e441f817f1b69 0x181446e8a1711a2)) (q (w 0x297460d868111b6 0xe7413d8b9098ab 0x27345fe427b98aa 0x372c3de86490e82) (w 0xbb446785350aee 0x3a407f88631042 0x20fc0ba81850662 0x5fc0ff820f022e)))) (q (q (q (w 0x231446981bb00ce 0x27c414f835b19be 0xa243338269183a 0x235c46388830506) (w 0x306c34088db01ba 0x2e3c46185bb14ba 0x181446e8a1711a2 0x7fe13d88cb18aa)) (q (w 0x134419286d711bd 0x148c4628d23099a 0x3ec0aa829f10c6 0xfe43c28067022e) (w 0x307450489f119ca 0x285c46880dd110a 0x297460d868111b6 0x23745c788c30b76))) (q (q (w 0x9ec4658c550c0a 0x365a52ec1ff056e 0x149c6e54b9186ba 0x19c08b80e901f6) (w 0x169c1cd83bc8a4f 0x372c1e583f5177a 0x45c0aa80e90a46 0x11fc2938785005a)) (q (w 0xa145ce88cf1722 0x113422d845d08b2 0x232c0ff8a5d0cce 0x3743028c5504f6) (w 0x23445c788c30b76 0x30a42d741ff942e 0x149e37d86bc84f7 0xa0c14f8661118a))))) (q (q (q (q (w 0x13cc46e883f05ca 0x12e446684e109e2 0x23440ff84c311b6 0x10a41df45a7942e) (w 0x18165ac86ac8b77 0x29761428b9d0375 0x2d6629a80f31b95 0x2334227817510c6)) (q (w 0x7fc25788cf0972 0x36d42d38a1711a2 0x4440ff84c311b6 0x130c46d8da703fe) (w 0x364c46745a783fe 0xd2c5ff89aa971f 0x14840da81cc9723 0x4440bf8289107e))) (q (q (w 0x7ac4618b9519e2 0x233446d8d03053a 0x236425284b10ce6 0x1bbc0ff8a17110a) (w 0x14a450b88d1171e 0x17fc0da85ac839b 0x73441488de971f 0x2fa20e6ca1711a2)) (q (w 0x3145f4482981e6 0x3cc60dc4f317ff 0x12c425d88cf119a 0x285c468829d11b6) (w 0x5fc41f81cd03fe 0x2cfa62ac17510c6 0x230c16d88dd09f2 0x218c0bf883f18aa)))) (q (q (q (w 0x614410843302ea 0x285c46885a71196 0x1ab42f88a92990b 0x13e42ba87b5138a) (w 0x230c16d8b9511ba 0x10cc64288df18aa 0xcb4195883f1042 0x236415b817f030a)) (q (w 0x232c50b88d1110a 0x3502549c1cd0b4e 0xc340fa888511b2 0x19c430c8c52990b) (w 0xa2446988d5036a 0x19e408885df0bba 0x23642bb87b7159e 0x314e3778c85110a))) (q (q (w 0x236c642c66b0cfd 0x234a629c6ef18a6 0x32d633c85df0bf6 0x169c46581cd18a5) (w 0x2a4c50b88d103fe 0x10cc0c2882098a7 0x1ecc0798de09043 0x23340ba857510c6)) (q (w 0x73425884bb119e 0x169c465882103fe 0x1aea678ca1711a2 0x1b2446e8687196a) (w 0x5d44318303167e 0x1edc56787b313c6 0x208467888db0ae6 0x169c4658a1711a2))))))) (q (q (q (q (q (q (w 0x314c46f8a93039a 0x17dc1e386149043 0x17743a887db0fca 0x82c17e83010bbe) (w 0x1aa44d786c50cf2 0x1edc4e289e3159e 0x15cc4e487b50f66 0x236c0c28dc70d12)) (q (w 0x208437d88dd0e02 0x235c4418c5311be 0x169c4658a1711a2 0x5fc41f41cd839a) (w 0x16a46ba43c789f2 0x199c35f847d006e 0x29dc14482830cc2 0x2372410c26f119a))) (q (q (w 0x20fa431c3c70df6 0x208433084f3137a 0x2372410c4e10d7a 0x7344318821078e) (w 0x2a4c2d38a1711a2 0x73462a88c2839b 0xf1e32a867e839b 0x27044d58b5511a9)) (q (w 0x234c1a584690f26 0x1aec35e84e10bf6 0x233c46683c7089e 0x232c0ff84b10976) (w 0x7344628d9f0b4e 0x12c46428bbc878f 0x285c46883c71b3e 0xf1e0e688c503fe)))) (q (q (q (w 0x20860e68d9f1189 0x2d62e680b50b9d 0xf1e1e386f31041 0x368a431c5350af5) (w 0xdc45a449c9839a 0x19b433588d511be 0xb9441f84f30cfe 0x131437989c91186)) (q (w 0x7fc50b88d108ce 0x12041e385a71196 0x233425d8d9e878f 0x23140ff83c71393) (w 0x113c4e443c7839a 0x73446281ff078e 0x233c2588d9e878f 0x73446281ff078e))) (q (q (w 0x27262c885ac878f 0x2d3253bc5df1885 0x235446f8a9386e2 0x19fa621c66d0cd6) (w 0x237c6218c538dce 0x169c4658371169a 0x285c46884b1119e 0x12ec46683c711ba)) (q (w 0x315646a882103fe 0x17c465ac5910b55 0x2db4356834511a6 0x33c651d89c50e32) (w 0x14a462a8d2b1779 0x233c25d88cd1886 0x169c46583c711ba 0x285c46888210962))))) (q (q (q (q (w 0x189c46f4bbd83fe 0x6d44d780b503fa 0x19941338b6d11a6 0xa0c1448a3b13c6) (w 0x15dc06a87b50f66 0xadc19082c3107e 0x13c4227888511b2 0x233c25d88cd1886)) (q (w 0xf1c46e81ff0962 0x169c46581cd118a 0x2ef462a8a1711a2 0x1ed42bb43219042) (w 0x113c190883f99e2 0x233c25d88cd09e2 0x237441081ff0962 0x23442d388cb078e))) (q (q (w 0xc865de8c55142e 0xc8446182bf107d 0x113c2788c55177a 0x12c425d88cf119a) (w 0x23141e388dd1042 0x7fc2d388cb039a 0x2d5a0e6ca1711a2 0x116424c41ff8586)) (q (w 0x3940698784857f 0x1ecc3248dc88643 0x374a1e3c57b14a6 0x10a432045a79a7a) (w 0x122a41fc5f11043 0x1bac33f4a1786e2 0x19ac6294a538cd6 0xb7c28c8a06977b)))) (q (q (q (w 0x315659b85769887 0x16fa678c2091979 0x2e7a6a0c48b1472 0x11da4fcc5fb13f2) (w 0x19ac6404d4388b2 0x364e1a58aae9b23 0x23726cbc24d0661 0x8bc36c4d999436)) (q (w 0x368e22386449b3f 0x11b25cccb990d8d 0xd2c2384da797f6 0x371e22a8dca9b6b) (w 0x11e26e4c4e50a56 0x1c2a6e7c477006a 0x19bc5e34dd18cde 0x374e2788cb8978f))) (q (q (w 0xa24141826919bd 0xb646efc47d1bb3 0x2b41994de181c6 0x37ce373893a9bd7) (w 0x374c3c989c1165a 0x37aa6fbc339066e 0x136c25d84791b9e 0x3cc0ad4dfb89a6)) (q (w 0x13cc422812b10d2 0x1e843a08a3b08d2 0x2cb429982f70f52 0x1bdc36f88fd1276) (w 0x1bfc4918df7126e 0xcd419c83370d02 0x37ec48d891f0232 0x1bcc49b4dff978e)))))) (q (q (q (q (q (w 0x1304491867f1bee 0x2f1c6fd891b123e 0x38062798b489bef 0x238a6fbcdf71bfd) (w 0x17245ab4dff8536 0x248a2e4c4ff0586 0xcdc5d88e0382ee 0x381e2998ba89c0b)) (q (w 0x38144e087b31c06 0x1ea2095c12b108a 0x3cc2a3848d1952 0xce419b812b10d2) (w 0x246a095c2f70232 0x2a52095c12b1bf6 0x2f0c4224ca98dee 0x1af465482df11c6))) (q (q (w 0x28ec6e989370dee 0x6244918b2d0f42 0x4ac47e8dfb1236 0x247c6fb866b1276) (w 0x137419c8337178e 0x188436c412b89a6 0x37de06d8dea9953 0x149a6fdc0d90665)) (q (w 0x137414e88e305b6 0x238a26ec93709a6 0x340c49d4527853a 0x177c1428afb0cb6) (w 0xb5c48b84f9006e 0x12e44228367056e 0x28246f0847d1bbe 0x249c49788931bee)))) (q (q (q (w 0x7f409b83329c07 0x78c12881c7035a 0x245c495807915f2 0x96433c85df0bb2) (w 0x374c51d81cd0fe6 0x224c4938e031236 0x134c26e83cf125e 0xa7447184db09b2)) (q (w 0xccc05688e4826f 0x1e6c0e6880b187a 0x21a2701cdd309e2 0x13e4199813316b2) (w 0x12944228363123e 0x37dc5048de108fa 0xce409b8e031236 0x238c26d84d309ba))) (q (q (w 0x2b144934133853a 0xea42ef8057118e 0x4de19a8337074e 0x248a26ec4b51411) (w 0x4ac49981330312 0x3841ae847e8267 0xce419b89ea958b 0x378614f88fc93d7)) (q (w 0x4ae09589330266 0x1894099c3830b99 0x6bc1444e038ce2 0x19c430c86d29c0b) (w 0x116425289de9c13 0x383633a8cd89c17 0x383e19c83370911 0x32e26b9c6711ae5))))) (q (q (q (q (w 0x231a65cc9eb1416 0x32e44344e11835a 0x10cc0c288269c27 0xb6409f4137826e) (w 0x38441444e158556 0x33242d04e119c2a 0x37dc70883329993 0x385e0ba813c9c23)) (q (w 0x2dc14189bd0556 0x4ea708cdf71c22 0x31f270cc17f02ea 0x19d424c4e1b8866) (w 0x387e10b81b89c3b 0x27ac422817110d1 0x12bc491891f09e6 0x38863f889c1097e))) (q (q (w 0x388e33b81890989 0x248c279817f1089 0x35c47108e230956 0x38863f98a3b1236) (w 0x27ac711c17510d1 0x270471084a5123e 0x2c470c4e218fe2 0x1e408b4e25822e)) (q (w 0x389603c8e249c4f 0x248c42284f31ae1 0x38a648d818902fe 0x37ea264c6750991) (w 0x239470a4dfb815a 0xb6470b4e159c0a 0x13c465c4e2b8556 0x5d448f892310d2)))) (q (q (q (w 0x32e671284af097e 0x245c2ef8cc90cf1 0x38ac144819f1972 0x384448d833b066a) (w 0x32e66fd8e15124e 0xa2413481ad0665 0x24dc16d8cc98506 0xa744718dfb1972)) (q (w 0x32e66f0812b039a 0x1b626fdc35b08f5 0x3542708c61f0ace 0x129c3008d519a9e) (w 0xcca6d1cda3088e 0x238a070c0ad01c2 0x4fc155829b18f6 0xb9463d4e1591fa))) (q (q (w 0x1e4c4e08bb09c57 0xcdc2588469123e 0x37fa716c3350672 0x385670a88fd1c56) (w 0xcca715c6931ac5 0x231a70ac12b1c2a 0xacc09f82e501be 0xccc0958e1504da)) (q (w 0x1a12136c12b1c32 0x106c24c42b38976 0x1bdc1594e15892e 0x38bc0c4851e9c5f) (w 0x385a717c3ff025a 0x128c24b4e3182fe 0x38bc7184e338cde 0x38be37b86bd0d76)))))))) (q (q (q (q (q (q (q (w 0x2dc05682831bfd 0x38be71788fd016f 0x125c24c841b0ad5 0x23f432a8ba09c63) (w 0x385a05bce2f016e 0x2d2270bc2ab05be 0x2ae2717c339066e 0x38bc49d8ab98cd6)) (q (w 0x12ec491891b09e6 0x38d609388450982 0x38ba6c8c6df1b21 0x13847174e3789e6) (w 0x24ec71b891b08f2 0x5940b189231b22 0x2e40568e3502ee 0x37fa093c127108a))) (q (q (w 0xaac093813d05ca 0x59409e412791fa 0x2e433784b1092e 0x49c48f814f0162) (w 0x9b405b82ab1c2e 0x2de65c89330256 0x49e23c83f908f5 0x45a0b1cceb08f1)) (q (w 0x4ec463806d02c2 0x12ec0b180b90682 0x2f1205cc8931bee 0x59665c89330cb2) (w 0x12ec0b2815108f1 0x3860708cb91266 0x2e20b2c38d137d 0x32e449980b701c2)))) (q (q (q (w 0x19bc62940b98256 0xa0c63d8dea81c3 0x97c35488e3056e 0x1e6c3f4880b04ba) (w 0xcec19c8dd30f26 0x38449d868909e2 0x24dc4918cb91266 0x247c05c891b016e)) (q (w 0x4ae3758d8e81c3 0xcdc5d88bbd1275 0x1e4c4e08cb91266 0x2dc49b89231ba6) (w 0x2de07080b91236 0x32e405ccdbf1265 0x97c32940b7816e 0x386344833b0672))) (q (q (w 0x9b62498051092d 0x3702329c38f0929 0x1bcc6c74cb9829e 0x1164251826c99d7) (w 0x176c2d04d918cde 0xa040cf81af124e 0x1aa4471825d056e 0x24ec34480e10fd2)) (q (w 0xcd419c867f0dce 0x1e643e484f10676 0x1e4c463879b1016 0x248c48d89171ba6) (w 0x37c425484a3095a 0x33ac49b40e18cde 0x72446340e181c2 0x12a46d9425d8ba6))))) (q (q (q (q (w 0x3fc24c4db38cde 0xe4c25886630cde 0x37ae2fd85ac9b83 0x2cd659a83650b5d) (w 0x24ac1c98dc104b9 0x38633780b701c2 0x23f212ec04f0931 0x1bcc380893714c2)) (q (w 0x14cc5968b41102e 0x37066f98339066e 0x3845aa8df3923e 0x37fe26089229bef) (w 0x1f9a6fbcb011bee 0x24ea6ffc9231bfe 0xce419b8b2d190a 0x209c12d86429c2f))) (q (q (w 0x16fc21484330c1a 0xcec19a8337074e 0x18346c085c49c5f 0x209c12d80610c86) (w 0xcec19b84290866 0x18670b87a50faa 0x1845de8ab11275 0x231c70b89c10f66)) (q (w 0x247c05b8bd1122e 0x37fc6fb892b01c2 0x17162998a6080c3 0x247c6ff8dc100c1) (w 0x1bbc6f0406181c2 0x2ac603281e081c3 0x1a244d7828b0f05 0x2d0440b829f19a2)))) (q (q (q (w 0x24ec2998b2d0f42 0xcec19c833701c2 0x289e513891a8517 0xa2e030828b1265) (w 0x32726c0c53b10d1 0x2a826fbc4590942 0xa7c4994aa181ae 0x28242698e189bff)) (q (w 0x388a70bc459094a 0x374c3c989e31386 0xa744718e171236 0x37fc47e8ccf126e) (w 0x24ec48f89330022 0x24cc05b828b01c2 0x10e41e240e180c2 0x385c293428b86d2))) (q (q (w 0x17644934ccf8022 0x78c0e481af1256 0x238c032825903c2 0x385e33c829d118e) (w 0x385c3f98a3b1c51 0x24cc05b8de1199e 0xb6c2934ccf80c2 0x24ea711c29f11fa)) (q (w 0x238c50d8c070e22 0xcd419c8337053a 0x23f2388ce231bc2 0x1c44269829f1c32) (w 0x1fcc70b47118022 0xa7c51d88fd1c47 0x247c38889371ba6 0x134c23c47119266)))))) (q (q (q (q (q (w 0x5d447e44db89b6 0x13842bb4e29853e 0x12e426d8e249c6b 0x136c09b891689b7) (w 0xa740e688e301ba 0x1e9414f877f11fa 0x246c714886913d6 0x2dc667891f0e22)) (q (w 0x2de07080611266 0x24cc070c1891bc1 0x18605b892300c2 0x2de32a865f04d9) (w 0x289a09bc25f0f05 0xef226dc0bd01ba 0x381221fc43f06ae 0x964322471185b2))) (q (q (w 0x3741ad847e93d7 0x9a423080ba944f 0x52667c0f90196 0x1622569c49b15a6) (w 0x176433c4e258aa6 0x34562fd8d149c53 0x194a71bc22d0c81 0x38e62a8865381fe)) (q (w 0x3fc1c4843f15a5 0x11746fd443f80ce 0x38ee2c885ae95a7 0x249a71ec54d15b1) (w 0x137a71fc5df182a 0x1b62720c54f0d32 0x1ae2721c4170832 0xfcc1fb84770cbe)))) (q (q (q (w 0x19d41c385d49c8b 0x392622f826c9c8f 0x132205cc0e10171 0x12b46f840e188c2) (w 0x288651086ca895b 0x37ec725c0791021 0x37408b86590cb6 0x2c5424680e90d06)) (q (w 0x2d34530891b102a 0x130c3c4893b0a66 0xce419b829b11c6 0x12b448f80b91246) (w 0x393e37986849c9b 0x393449b8e518986 0x394e3808bd09c9b 0x34ba726ce4d11fa))) (q (q (w 0x37c46f94e5581ae 0x37ce34280b91246 0x12c448f8dc10cfd 0x395e6f980b91246) (w 0x249c4fc84e11c59 0x24dc4638e2f0bb6 0x28ec3bf87d51ba6 0x24ac59687a10f4a)) (q (w 0x395c335866d1276 0x12ec48f891b1b82 0xce419b8df30962 0x393448b80b91246) (w 0x374e21c86429b83 0x37ce32284190c79 0x3462715c6e11c55 0xd6c1dd4d198dc2))))) (q (q (q (q (w 0x18f2716c3810872 0x7140f04e2f8c46 0x7f472bc2471c9b 0x332413381a700ca) (w 0x37416d82830512 0xa7446388fd11c6 0x24cc4978893053e 0x3e41994e599b82)) (q (w 0x117438b4e5b81fe 0x19403683329cbb 0x21a4079891e9cbf 0x23f408b8175094a) (w 0xa7447180dd053e 0x39860748dc11266 0x3a47308e5d1cbd 0x238c06e88c700c2))) (q (q (w 0x39766e08933053a 0x21a43d985350aed 0x1c5c70780f71382 0x184667845d123e) (w 0x383e06e80b91246 0x6b45ca8e570665 0x24bc44982850506 0x5d45794e579cbe)) (q (w 0x124a579c92f0902 0xf542668e618732 0x71c33381270a46 0x352419581d9172a) (w 0x396c0bf8cdf1bb2 0x247c2528c2b01fe 0x224c72b865b15e6 0x37472c80b9125e)))) (q (q (q (w 0x238c72e8e0f1cbe 0x138414f88fd053a 0x2bce6e08933118e 0x21a448f85351695) (w 0x2bcc08b8175094a 0x37472e8e0f1cbe 0xa7446388fd11c6 0x248c19c8337053e)) (q (w 0x13846e089330172 0x2bce721864090d3 0x323c48f81751c25 0x1e42668251136e) (w 0x38fc1ff89170a3e 0x24bc44986e51976 0x23f416d88c70cf2 0x1fcc14e88e3053e))) (q (q (w 0xce427084691476 0x2e4434891b066a 0x15da647cdc11266 0x23f43da81751b02) (w 0x13842348a3b053e 0x21a448d83350672 0x370449980b91246 0xcca647cc8f1276)) (q (w 0xa0c63d80cb1c2e 0x238c14f88fd05b6 0x11a451d87f3053a 0x246c19a833909c2) (w 0x31ee6e0893310d2 0x31ec330817f191d 0x3704499829f11fa 0x31ec0bf852098f7))))))) (q (q (q (q (q (q (w 0x2e4434829f11fa 0x77a434cdc11266 0x28ec7114c7b8392 0x36448d833308d2) (w 0xcd419c80dd0196 0x3322647cdc11266 0x245c495825918ea 0x381449385df0bb2)) (q (w 0x5fc42284f9191e 0x370449980b91246 0x239472f4d81926e 0x2be2707c1af03c6) (w 0x245c4958079038e 0x383c49385df0bb2 0x91c42284f9191e 0x224c6c08b9505b2))) (q (q (w 0x24cc05c8923125e 0x24cc6f089371b82 0x12e451348939b82 0x224e44988c69257) (w 0x209c463825b1c1d 0x1fec3c083a70866 0x37449589170cf2 0x248c4348335066e)) (q (w 0x209e6e089330172 0x24ae2788ae708d1 0x2e449183350672 0x3782497cdc11266) (w 0xa143338a091c42 0x16840cf80dd10d2 0xcd419d87f31376 0x24cc33c8827124e)))) (q (q (q (w 0x224c497891b1b82 0x37044998527126e 0xcd419b84da8a4f 0x23f450d893b0a66) (w 0xa744718527053e 0x248c4348dc11266 0x385c66444db8172 0x2cb44e087f109b6)) (q (w 0x238c50d82db1276 0xa7c14e88c711fa 0x149c4348339066e 0x370449980b91246) (w 0x370414e893289b7 0x224e6e08dfe904f 0x24be06e84a5152d 0x3fc66482db1bc1))) (q (q (w 0x333c4638e5f022e 0x209c471852700c2 0x370449984db123e 0x224c0bf88fc9277) (w 0x289e2ef86789127 0x13cc6b88a3b0fe6 0x24bc48d8893108a 0x136c48f882711c6)) (q (w 0x24cc05c892310d2 0xe246a640b99b82 0x24ec06c8333108b 0x397c05c8917095e) (w 0x238c667892f118e 0x21a40308927104e 0x238a030c4db123e 0xa7447e8cd10e6e))))) (q (q (q (q (w 0x21a46e08933053e 0x149c03085fb0d42 0x2e61ad8d4280c3 0x16aa199c45f092d) (w 0x32c47244db8cc6 0x16bc70f85aa8a4f 0x209e22383c48e6f 0x1ae2434c0cd15a5)) (q (w 0x224e34985fb0dc2 0x3372463c4bb0d01 0x1e0a48bc59d09c2 0x1fe433c491b84e6) (w 0x1e41e247f99896 0x249e2878476923f 0x45a49dc0dd0509 0x15aa54bc02f006a))) (q (q (w 0x32c1424ad3879e 0x392c08b4ae7835e 0x33262ab8cec991f 0x1bb41e5843b1ab9) (w 0x3c00c878e99a3 0x4a266ec95d002a 0x3643c741298622 0xe4c6ac4ced8196)) (q (w 0x350e33a8495092e 0x35660d782670501 0x782536c24714d9 0xda26aec1c70496) (w 0x17326b8c03508ea 0x19c42ea4d818ce2 0x1a244e54dc18c32 0xdc0dc4de189e2)))) (q (q (q (w 0x383e17288429bff 0x384e0f1822b03bd 0x356a70bcb2504fe 0x1b0270fc4f10d12) (w 0x1c52710c2df0df6 0x1c62711c0c1018e 0x34c38b4e3f89e2 0x117c71e471788ba)) (q (w 0xaa40fe4e3d8a0a 0x392e35e86b90432 0x3616339845f1b09 0x2bf634482c715f9) (w 0x295272bc4330af5 0x9a43ba4a558a1a 0x1b447287749cb3 0x113c3b04e5b80ca))) (q (q (w 0x313451c848a8ec3 0xb0c5944e5d86e2 0xdac2454e5f89f2 0x2fc65f885c29cc7) (w 0x170a732c53b0aed 0x12ec60e4e6786e2 0xd2c60e889a9cd3 0x6540c785a1068a)) (q (w 0x11f42708afa9cd7 0x39b606e8283056e 0x3522490c0e51241 0xd2c2d04d498942) (w 0x39c60ca818f1cdf 0x1dd2739c5351819 0x27c273ac0cb01b2 0x294424349f18972)))))) (q (q (q (q (q (w 0x329c2fd88ba94a3 0x272273bc5f10d12 0x39e60d789c98bf6 0x177c2ee88a71156) (w 0x39f633382849cf7 0x222a73fc29f1115 0x3a0645b829f0312 0x1e470b46f58dea)) (q (w 0x16b444b8c29184a 0x22c40c685fb1cf6 0x13047404e17835e 0x39ec44146f58dea) (w 0x3a066c7889e9cf7 0x229c741c1af1bd5 0x2d743d287d5189a 0x226c44b853306e2))) (q (q (w 0x12ec26188bf1156 0x1a1432b866b0cda 0x6446c7889f0cfe 0x3a1644186f51146) (w 0x3a1e22c84a11bf5 0x3a2630c8671175d 0x385e2ec8e17114d 0xcc460a82591ad1)) (q (w 0x34f4458818d05b6 0x39fc34988b1031a 0x35a674288b7117e 0x39d40fe82670505) (w 0x1e463a8d5d04a2 0x3a2e12c88b1031a 0x3a2c44b8e7b0cf1 0xa7c445888305b6)))) (q (q (q (w 0x1aea746ce85116e 0xc0c36486871cee 0xb6c0ba885f0a76 0x26ec37a88a31ad2) (w 0x1bd63f889e30fe6 0x22dc14f888b1cf6 0x3a2c4414d699d0a 0x222c16d8d69112e)) (q (w 0x3a1445b8e8d053e 0x35a470b88aa9ad3 0x35a674288b71106 0x22dc6b486f50cf1) (w 0x3a1445b8e7f1d0a 0x309e0d78c268deb 0xa2414181a71665 0x3362599c8b1031a))) (q (q (w 0xfa41d34cd98b22 0x35a637986f487d3 0x22dc14f86fb1115 0xa2237ac6f51ad2) (w 0x31642e04d6981b2 0x385e1fd836498b3 0x6540c9844f0f05 0x2f1432d893a9cef)) (q (w 0x1a2429986c49277 0x1e40748a7e9cf7 0x39dc44182991136 0x297c40c88131712) (w 0x22fc344853305ee 0x64c0c884c30f12 0x36fc4518bc7113e 0x222a53fc6f51176))))) (q (q (q (w 0x2d7253fca7f1ca6 0x12ec44d8e770f42 0x22ac344853306e2 0x1a14335866d117e) (w 0x1bd445d87010cfe 0x36fc4518a7f112e 0x22aa73fcbc7113e 0x19ac33688bf1526)) (q (w 0x39dc4098a5e9527 0x1b9c45f86890a66 0x2f1c44f8a930cfe 0x39fc4458a7f112e) (w 0x1bd445d8dbf1146 0x220c0d783669527 0x1964093847b006e 0x2f1425d893b01ba))) (q (q (w 0x29fe53f8a931136 0x22da4edc4f113b5 0x762549ca7f053e 0x39fe5ca832b038e) (w 0x1dd403681ad0512 0x222c458818d01f2 0x3a161c98e751526 0x2c6c57385df114d)) (q (w 0x20743ba843304d2 0x14a40c2805700da 0x6244518497022e 0x22dc549888b1cea) (w 0x81d94fe 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019703812),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(33,130868802688602808906743815),(48,67),(49,972888033719361671),(72,67962582286406772106685809587392741382),(76,113260906135695),(83,10404368998033204142103),(84,130869245464505973024653331),(90,9187586565073077551201),(91,1130525566757953671),(92,8449599696438682099913),(103,103366241001619),(104,7969952819276588228755),(111,846776247090651269),(112,8523368657784314970259),(129,8191327264457543114887),(130,7896021713497137275014),(144,9261373529272213880982),(146,1270082716897075218),(147,972894631594926228),(148,77078245219249011094184093),(149,140204444410049),(151,9224371956933029240979),(153,9076870067985174880457),(155,1878068121400131637),(162,2048756128993477216217928327995414),(166,102265185853589),(177,623989487689483388551901184148),(178,9408879927867479834831),(210,1315079681447600132),(217,139104932864193),(220,810742502202318980),(221,1026915284316102788),(222,1026919682631049348),(230,168),(231,126455515512999),(232,126455515504774),(244,14352044302795457003554),(255,14020097521897586565149),(257,14020088501504192159789),(270,13208337187768912715823),(271,10551960975468025602070),(272,107598235323386772811522116),(296,869294245496037512),(298,1053948428160475298),(302,74356907868128918665224327),(310,9076798002144061571207),(315,38388006895683750425436213),(317,1031432078955413652),(325,564565947730744439868826386564),(338,29319919527918515213860884),(339,126035017979635242799349786),(345,17181909205),(351,9076770979996407218326),(357,117268165960611931365933084),(368,8633927506343123763357),(371,9335106447525364908189),(373,1135011022027219100),(376,16712122593),(387,8633945526239057166495),(389,13208364209916567396422),(396,139650863194270),(397,17114800353),(400,959366237707739270),(409,9076798003793396162710),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(420,107599010100150317097787465),(428,7969930301278451204229),(434,954875284611965060),(435,1026932878649892996),(436,1026937276964839556),(445,12027664488512367419398),(446,12027736546106405347334),(447,12027736550504854511622),(458,1035945575865450695),(459,963883583378350214),(460,1035941177416278150),(461,1035945575865442438),(483,314466089897991987591668555798),(484,15053020595190753755202),(486,923326993851793540),(489,932334193106534532),(492,986377388634980484),(494,119860593524899),(500,99135939067026007887781958),(504,126035128835749417312296977),(520,108211847831768195333365839),(527,117658415185936),(535,9371972920119111884869),(538,262470492148165809933201719312),(543,70730610069670243539165319),(562,981902380739747986),(586,999917878962077846),(589,1013428127551529110),(598,16711868617),(612,8523368657784919367830),(613,129661795582611912733114394),(621,129757741736132),(622,1013430876733325493),(656,1135030266232471708),(659,125906229469331),(662,122408425186410819356295234),(682,8302007728899599098006),(704,9076811512392852226198),(711,1837524729771876418),(713,15436906723),(723,633902378470275648819419324578),(728,940903649198873063455611125820),(733,905332389907071057),(738,14093884498192760496193),(740,38388006841633956551991325),(741,309517654545131344502293340220),(763,1639370194458083372),(764,1639378441399271468),(770,4612172460519632535612),(773,1135037413527748780),(778,1648378493358686254),(779,1648386740299874350),(789,1144045712428351662),(807,257522661221316976362240917526),(809,999917878962151559),(847,972895731307806868),(876,1153061708313116862),(877,1035914782559625239),(890,16980025379),(900,14351864145614343290884),(901,16712122561),(902,124826092160020613624643610),(903,14647012050793696116740),(904,8449478080004202143892),(905,14942159955973048942596),(906,15089733908562725355524),(907,959366236768223379),(908,15385147558010427047996),(909,3514653),(910,3547445),(911,31133234447846165530722324),(912,14352044320389790793794),(914,9924825742699498405954),(915,1585381974309847132),(916,3547409),(917,14499618272979467206722),(919,3252501),(920,10441334576763365851202),(921,3350811),(922,2048751176628746425860134050865157),(923,8449626707038980866180),(924,3547421),(925,3383583),(927,3514655),(928,3547423),(929,3219749),(930,3252517),(932,3350821),(933,14942340130748496445506),(934,14610298719827390726178),(935,14905446625006743552034),(936,15089914065743839068194),(939,227799103071384261606796066828),(941,3189150858733221330172583010611119795462086660),(944,31133566489239492302766102),(945,126035018123768025208995866),(946,1787985133870800962),(947,208915598762076),(948,129202415255684),(950,29319919473864323361112112),(951,3547457),(952,3252551),(954,80273342496803),(956,12654934849062871531528),(958,3449161),(959,3481929),(960,3514697),(961,1878068121400131634),(962,92368775725188),(963,14610298737421724516418),(964,17114800344),(965,1026900988382969956),(966,900800198816596040),(967,954843394345042004),(968,1040453574143418569),(970,103070297635643467133165598),(971,139648648069136),(973,3514709),(975,13208364209916567396390),(977,37783396443444095414935572),(979,12581242475300793319484),(981,864771401797632064),(982,1134987379439861884),(984,1143994578694602878),(988,63475173286816934754680979),(989,963850593599782998),(991,1035908187637710950),(992,1008886589873487968),(994,126034501659974905484714052),(995,3449189),(996,3481957),(999,3383655),(1001,3449191),(1002,3481959),(1008,13134550210373355077668),(1011,16711950552),(1012,1860053722890649650),(1013,810728206269186100),(1014,657604719426961424),(1015,77380587498749893256323272),(1018,4612231011163079073852),(1019,9335065929974743187604),(1020,4464580496830585421862),(1023,4464575988282216226838),(1024,633902378470181063332981915796),(1026,14093884496542821785631),(1027,626465669925708559064981733510),(1031,15237582613719651172374),(1032,8412530547011919970441),(1038,334873742567327695088267030040104416100387),(1039,1117012568181407864),(1040,1153052362329686097),(1043,1013428676904648840),(1044,3468402264857574105108),(1054,5111734264969606860231311350857884),(1055,1153052358302605393),(1058,564565947841447420655591022724),(1059,76170776109298042581254292),(1072,711649014467035166),(1073,1585320400987488287),(1076,1031443076219478163),(1077,83021986971678),(1096,1153052361860325581),(1097,140204712960220),(1098,9408893443614701092999),(1114,571997214337965579348380541060),(1123,140754200477909),(1124,77078319289954831235776660),(1138,1031423831812767891),(1151,8486403092793753395252),(1163,7221171720673890716718013046562884),(1164,1153061708178972848),(1165,126035018141776923609833493),(1166,633902378470275642222282490014),(1167,972891882211803305),(1168,959366238378991749),(1170,9371972920119112179817),(1171,9335065929974743187652),(1172,8412616104406569263134),(1173,37783396443450692686463044),(1174,8412670170691841892436),(1175,120960709206197),(1176,810733703222796349),(1178,1116972980930379896),(1180,9445746397716005191887),(1181,136903493329060),(1182,9445881507354093748431),(1237,12618036868861838114889),(1238,12618036870511105556559),(1239,1720444885033271358),(1240,1720444885033271327),(1241,1540282755446382614),(1242,15385147562958699274317),(1243,9408893426020367302818),(1244,1720444882952806462),(1245,3416421),(1246,106115020243101),(1247,9408812373322977894598),(1248,3383639),(1249,1720444885033295903),(1250,3416445),(1251,1715924790651093072),(1252,139103724937380),(1253,4612235516962065334364),(1254,4612235513113774637133),(1255,130857387319462),(1256,1153061708313116883),(1257,544758907138954726934246899844),(1258,1540282755446104086),(1259,77380587570808037050065044),(1260,1153061709319864540),(1261,12544348973408069525524),(1262,9408839395470833500310),(1263,1148536666665402527),(1264,4612235505416387600413),(1265,3383679),(1266,3137917),(1267,38388006873161902521286687),(1268,85838345315539249942134796),(1269,1153051260939149481),(1270,1540278907021344799),(1271,7969952822025367224453),(1272,959382182841196677),(1273,1067452076055625780),(1274,1067469668241670228),(1275,1157562001754161216),(1276,1153060609539743964),(1277,136903760969800),(1278,119305065365576),(1279,136903761068104),(1280,119305065463880),(1281,977380080823631924),(1282,25703686248),(1283,1148557007965921468),(1284,990910679573217461),(1285,2810197),(1286,1116958684728524830),(1287,1535794549719973938),(1288,3121473),(1289,13540387581146570522690),(1290,12952797214),(1291,12618036868861838041110),(1292,140204712886460),(1293,1148557007965921461),(1294,2892119),(1295,3137889),(1296,4685968444013859700798),(1297,1544781406935744532),(1298,28412966877263664068984852),(1299,206716307021897),(1300,633902377769231813425566597279),(1301,1873550777609060432),(1302,1720444885033402462),(1303,119303454769224),(1304,123151745286174),(1305,123707943551006),(1306,6442975262),(1307,64987179143083960426365063),(1308,2941271),(1309,3416405),(1310,2892117),(1311,1855536379099578448),(1312,139103590695108),(1313,977386677893398592),(1314,1544788004811014224),(1315,187473242849360),(1316,9076838540038265970854),(1317,3514721),(1318,3449173),(1319,1108009217821393055),(1320,115465033918161135642271766),(1321,17114800321),(1322,8302007727800893153481),(1323,977386678698704960),(1324,1153061709319864508),(1325,6863004042621361627236),(1326,8412530547011919970436),(1327,1720444884831944769),(1328,1720444885033271361),(1329,1148557008301686972),(1330,106113475526684),(1331,81919253839900),(1332,86321662427166),(1333,135802303979668),(1334,8633945523490613698722),(1335,977380083239551028),(1336,7822288786995836600404),(1337,8117540287063462060180),(1338,136905774579798),(1339,54708505568571483967103049),(1340,900801844728102964),(1341,1116974629257904180),(1342,1153060608197492924),(1343,16711589923),(1344,1143996227424780340),(1345,2150158270771006118241827568320546),(1346,1148549309102653602),(1347,9408979019702189138082),(1348,544992736026787920),(1349,12617949331),(1350,117110606307475),(1351,1153027620231151785),(1352,7933005284632488460420),(1353,12147236899),(1354,9445872513898734166197),(1355,118760477474949),(1356,896309245586243719),(1357,5192928284428055208616731950260389),(1358,9445872513898734067869),(1359,633901773306272447823716139170),(1360,1139529467276443805),(1361,972890232944377992),(1362,1153060607593390268),(1363,1153060606586618013),(1364,119310501478486),(1365,119305065381960),(1366,2924885),(1367,257522057164249056065618214932),(1368,96768366002311),(1369,9371954918370355429531),(1370,139104798285981),(1371,3579082728199984545812),(1372,17114833145),(1373,98962489475124),(1374,123709285892160),(1375,116554675683392),(1376,117654187327552),(1377,106114214822024),(1378,8117540287063193264261),(1379,10536878144),(1380,10536878110),(1381,11342733448),(1382,1153060607593250925),(1383,3449209),(1384,4464580490782332067860),(1385,9371954918370355814558),(1386,2941285),(1387,1720444883154198590),(1388,9335052421375286984858),(1389,12618009843415648559126),(1390,77380587521269540660576461),(1391,140204444418241),(1392,1040428282288341127),(1393,9445872513899069612189),(1394,1153052360450875589),(1396,1720506457818644542),(1397,115457101719126400442097726),(1398,1153060606787821737),(1399,115465033918152339079282710),(1400,4685909891720206073878),(1401,77380661366800326631866544),(1402,1153052358303129765),(1403,1153052358101770376),(1404,106114214838408),(1405,4686036011203080978492),(1406,14020097521897922011165),(1407,9076816019291618558130),(1408,16711999704),(1409,7969952819276588228756),(1410,38386604875566957466009631),(1411,140753461944496),(1412,7748766872050519959116362566647870),(1413,12544348967910376710164),(1414,1031448573777617060),(1415,9076816018191502762162),(1416,136905708183753),(1417,274854729019115366590001463342),(1418,3449175),(1419,1724930340168548374),(1420,59543433975688664711766024),(1422,9445881522749001547998),(1423,2150145892881844370974053398265860),(1424,1153060604975915181),(1425,1067449880321269896),(1426,9335106447525834768546),(1427,38388006895683748747452445),(1428,4612235510914550038588),(1429,4612235510914415722556),(1430,12618144956902162448454),(1431,12581147876616525348872),(1432,1139531116677685405),(1433,6936791018916199694371),(1434,76473007717341131716198532),(1435,1589840495638200382),(1436,9482657902458339401864),(1437,1932097572764876880),(1438,1724931989905834064),(1439,4686035998008136040479),(1440,3514711),(1441,309517654471344368206515503124),(1442,12544348966810663755796),(1443,1720513054888411198),(1444,4685909894469455069254),(1445,3579091739247999860806),(1446,4686035998007800537158),(1447,1711437685778645084),(1448,9335160511064878760114),(1449,12544222866021097578525),(1450,17181909223),(1451,1711437685778513980),(1452,436899747228958751),(1453,8412616123095850721344),(1454,1540282755446382662),(1455,9445804942310728138925),(1456,140753461969069),(1457,140754200223957),(1458,116561118134325),(1459,77380550686334786272362700),(1460,1148555905367113890),(1461,140753461706861),(1462,12544240884268099321929),(1463,3121493),(1464,567044848352607465658708041748),(1465,114860497212360430753120276),(1466,38386973855493776128655380),(1467,1153027620096827559),(1468,633897239908253893555075481744),(1469,140753462198353),(1470,77380550686334786272100524),(1471,8412616116498780954676),(1472,12986944728738600427593),(1473,130855843790957),(1474,130857722839121),(1475,6641476438213530296372),(1476,3547447),(1477,17613853160286055090968586459025743899),(1478,70730683680981960566825122),(1479,125909249466541),(1480,255046176938135870873455444041),(1481,37783433251362199170162708),(1482,8633945525140149616802),(1483,1711436584052219964),(1484,1616862093402554430),(1485,1157563659410440256),(1486,99517749108884),(1487,16980582646),(1488,139104933036225),(1489,16980582631),(1490,1139536614974136484),(1491,12544222866021097775172),(1492,1585320401457291293),(1493,9408947493956786569375),(1494,76169411045732989051043988),(1495,9445881522749001547966),(1496,12618144956902162473030),(1497,1031448573777313925),(1498,16711999713),(1499,3579091736498750930966),(1500,3579060207452397232150),(1501,3121509),(1502,2089209),(1503,9408947493956987871391),(1504,1121531559226081332),(1505,38386973832974677473402909),(1506,16712122581),(1507,2040023),(1508,16711999703),(1509,1139547610896007344),(1510,16712122569),(1511,138551351017525),(1512,17181909193),(1513,954849988260298775),(1514,1531305793096949842),(1515,1585320401322975249),(1516,4612235510914549719069),(1517,841868142865338991989878308928),(1518,16711999701),(1519,1157564758922084405),(1520,16711999689),(1521,1540314091527749702),(1522,1873545279245434902),(1523,9076811514592278274246),(1524,3468402264857574031380),(1525,869298644079460476),(1526,103366241173525),(1527,77380661420849020926410911),(1528,257522661627167870579594543126),(1529,1026924081684324520),(1530,2576140873485644109582156943425570),(1531,886468435123296013548869959702),(1532,1720444885033213983),(1533,12581165904211053658180),(1534,3189150858733424164177580376735060671508693009),(1535,28413151353713248545513494),(1536,2535603290470878943056945564057636),(1537,103366241058973),(1538,138001327235220),(1539,841876607301413200737071677508),(1540,4464580491881843671062),(1541,8412616116501197168692),(1542,4464580491881843695638),(1543,1724930340168572950),(1544,4686036011203080994878),(1545,103366240837765),(1546,1153060609606852796),(1547,572025877991956511),(1548,841874186793267153695102640210),(1549,29319919505400515264749590),(1550,972894631594852533),(1551,38387859353252509715259414),(1552,77380661366797577248817318),(1553,5030532793992903449345937555767316),(1554,124807187701924),(1555,1062975418758766761),(1556,124806717800596),(1557,118211795779765),(1558,77380661420849018577494191),(1559,1153052361591693488),(1560,25942836127355921462632720756362311845709443399697),(1561,1148548762367180966),(1562,8302021240249378193558),(1563,9408852906269715513494),(1564,1040457422433992870),(1565,9298023808193663434908),(1566,14020556919848655888476),(1567,37783396443445195127889940),(1568,9408852906269715611798),(1569,1148557007496159389),(1570,117658348609669),(1571,38388006850642804872568861),(1572,38388006850631809420886047),(1573,13208337187768912887846),(1574,13208332683068834390054),(1575,38388006850641155605127190),(1576,9445872497403912102053),(1577,17114800374),(1578,4686022487209388245054),(1579,1013428676904665224),(1580,314470019275912684102266372134),(1581,9335106449725394895010),(1582,12544348966810663952413),(1583,1108016365720871110),(1584,7969952822021810364549),(1585,140754200305865),(1586,14093884498192089227295),(1587,633902378211913112959426248863),(1588,9298059818841827450941),(1589,1134993975838171159),(1590,1130533264211607716),(1591,5192928282312435154891671529078943),(1592,9298185943824139460677),(1593,16711950537),(1594,1040442026653720711),(1595,9298185943824139755625),(1596,633902377658542324192136994978),(1597,1040424433662099591),(1598,31435650392705809278074888),(1599,1032498818955718821412696924228),(1600,9445881522749001416894),(1601,1585320401255964703),(1602,17181958393),(1603,4686035998008270356542),(1604,572010485097603134),(1605,1531277205727518788),(1606,1585336894333083677),(1607,68916741616796748334940308),(1608,38386973864503724162400276),(1609,77078171589914098054824056),(1610,1153060607593251003),(1611,1720444884026662943),(1612,9445872513899875115196),(1613,9408812373322977894601),(1614,9335025395928628043977),(1615,8117540287063797440645),(1616,981897982156210240),(1617,1144034165945630846),(1618,14093884496543291498527),(1619,1603406818918072355),(1620,1153061707239112879),(1621,14130629332913430413334),(1622,990910129817329812),(1623,7969961827575153287318),(1624,1711436584052023325),(1625,9408965508355497582782),(1626,129757876101316),(1627,1720444884831576111),(1628,119859452272786),(1629,1148557009039663292),(1630,37480722203628425615786028),(1631,1148557009711120606),(1632,1148557008100319422),(1633,1139542110049312935),(1634,126035128849273411609469005),(1635,13208337187768912502791),(1636,9445881522749001441487),(1637,1153061707843240112),(1638,13134568226422474448964),(1639,118209647952019),(1640,9408974513356131803343),(1641,210015244607582),(1642,8117382613242311696448),(1643,141295700901952),(1644,9076870067985376272585),(1645,1148544913740849353),(1646,981901280825409620),(1647,108312969494662),(1648,9335119979764321132676),(1649,9408965512754148131006),(1650,534854480019716591760165847187),(1651,126034354072506568654069837),(1652,1603340298196131908),(1653,16980582615),(1654,954862636805177428),(1655,1153061709319471277),(1656,37480722203628425615786021),(1657,579421832775745762476176982148),(1658,1837529677708247086),(1659,140204712566957),(1660,981902380337037398),(1661,631424381406321878081274437752),(1662,9408947493957323702462),(1663,1531274456948449348),(1664,9335169515514481582200),(1665,77078097852481246535712930),(1666,9408893446911222489250),(1667,4538335942979625869334),(1668,122106193731488467881656354),(1669,1153027620096835647),(1670,8523368657784785150088),(1671,1117012568382709880),(1672,68916741670855888258367620),(1673,68916741670855888258637971),(1674,1153060608197230779),(1675,7708157486397782161131526119137362),(1676,5172640920948626342969165273645215),(1677,1108012515215138982),(1678,633901773896631307477961785506),(1679,12101951378659562012680),(1680,4686035998008270356540),(1681,4686035998008135876639),(1682,70730204155725630730969234),(1683,70730573144651400432124101),(1684,4746648413806832134428326526255252),(1685,9408961009154520760417),(1686,77380661402830224773333190),(1687,1121517267924459668),(1688,1860056473481756734),(1689,1585335794821480533),(1690,1585335794821480477),(1691,1153056760309465214),(1692,12617949347),(1693,7822068058931142991945),(1694,633902378470221583083768291490),(1695,138000857333908),(1696,272378244514564324466885181462),(1697,69823657410009289765077124),(1698,1032496701269499159556171407428),(1699,64382642513860942950875268),(1700,968391031363379333),(1701,564565947730730927420475506820),(1702,68916741666347340694356100),(1703,972891882211819653),(1704,68916741666351189388239046),(1705,1589821251701587988),(1706,3579091739247865643028),(1707,13208945174268498190374),(1708,1031427681311695017),(1709,4686022494356415168604),(1710,127005338443912),(1711,9445881521099733713071),(1712,1153061709319676109),(1713,9445881521099733590175),(1714,70730019575680607756501149),(1715,1589840495839526974),(1716,103366241058949),(1717,77380587620352029118341288),(1718,37782510954696409709248534),(1719,7221260807318735326679160785829892),(1720,1026942224767164565),(1721,5172598827360402500727639825989791),(1722,1067478469435760772),(1723,1607835650211070020),(1724,13208337187768711651407),(1725,1765480330611507246),(1726,1148547662855405744),(1727,1585320400517718047),(1728,1148548762367180998),(1729,1711498158918041660),(1730,1148538315999994054),(1731,1315111018065862660),(1732,23690420328),(1733,544992736026804316),(1734,1076486768202145926),(1735,17181909207),(1736,1121518367436087431),(1737,257522057164249056065953759252),(1738,207264452165724),(1739,1153027620231151791),(1740,9408830375624912994428),(1741,16711876801),(1742,16980582625),(1743,9445881505702812721327),(1744,103366241173661),(1745,5192923325111779752207109150261424),(1746,1139547611433017560),(1747,267426484283635822124312592404),(1748,1139548160517742812),(1749,1139548160047980764),(1750,206716307038281),(1751,9335065929974743072916),(1752,1153060609606852828),(1753,16711950551),(1754,12544240884268099248148),(1755,63140865368410444705342629295335899156),(1756,16711950529),(1757,963885232645791878),(1758,4612122919274464043068),(1759,2040033),(1760,140203236311206),(1761,1153047412648550576),(1762,15237479035876493942854),(1763,3579091739248268337174),(1764,563003285842878486),(1765,3579091739247999860758),(1766,4686035998008270037021),(1767,990910679573217413),(1768,16711868609),(1769,1153052360383733936),(1770,4686035998005518393373),(1771,4612122919273994035229),(1772,887312492832915590),(1773,9408979023553499766974),(1774,3579091739247999885334),(1775,66498779337639292866560134),(1776,4686036004055785652309),(1777,139104933036248),(1778,15237582629113283928146),(1779,7785431311700773118084),(1780,3579082729299630088214),(1781,139103590695076),(1782,1121515067089002644),(1783,4990042280206309504225034221305990),(1784,16711876823),(1785,140753327743152),(1786,4464580493531580899357),(1787,1139528917520589001),(1788,1540282755446382623),(1789,8449581680390569533588),(1790,1035937876733272169),(1791,887308094182588581),(1792,38386973832974678278848541),(1793,1148544913740783817),(1794,1031427680908943508),(1795,12987079838376353505309),(1796,1153061709118496990),(1797,140202162692255),(1798,1071983720075550921),(1799,9334917296341484306460),(1800,1153061706232479903),(1801,96218610172040),(1802,9076770979996205965462),(1803,1067469673342738564),(1804,119859720708242),(1805,31435650392701960651415560),(1806,8523368657784919343254),(1807,4686036005155297280085),(1808,1139540462862344349),(1809,123615801299355078483943430),(1810,77380661308244735987212496),(1811,972888031773245588),(1812,206716307038309),(1813,1148557009710604447),(1814,8449581681490282537161),(1815,1153051260871901359),(1816,5152341173534742346508954449985686),(1817,9187478466036428849302),(1818,193528878342238),(1819,9445804952206936891567),(1820,1013428677844263047),(1821,127008962543780),(1822,1139534415481462938),(1823,15385147560759206117436),(1824,9408852908469007302810),(1825,1153061706366836926),(1826,77380587498748243787522253),(1827,1071983719337238694),(1828,9076798003793396162695),(1829,633901773896631326170330546338),(1830,792729753027149959),(1831,16980582616),(1832,16980582601),(1833,16711753921),(1834,1121517267924459677),(1835,1585320401457192977),(1836,815249947838414883),(1837,8449424030210194481187),(1838,31133566520765789206003734),(1839,4612235510914549817373),(1840,4990042282019735149658621567631494),(1841,1540340480276619286),(1842,1585336894333091871),(1843,108202698242201286250930214),(1844,1121513419298078901),(1845,881478597713897665375559557155),(1846,4320673239638349344198295624294504),(1847,107598235323386772274618404),(1848,13134550210373489336355),(1849,36573843403006862436851734),(1850,99515802632227),(1851,1878068120661958691),(1852,1139537714687156393),(1853,14093884498193632993367),(1854,116010624778388),(1855,4746655833890285205800832380190856),(1856,140754199167011),(1857,1139536614974202025),(1858,69823399079012372938154019),(1859,1031442526463664276),(1860,1153061709319823550),(1861,69822882543160560402636835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721147,get4 s2721147 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721147 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38140d78e5b1cfd 0x226c2788a77114e 0x228c742881d094a 0x22ec458818d0312) (w 0x19d453f88b70dea 0x225c1b58a931116 0x220c1c98e75070e 0x16bc2fe8364903b)) (q (w 0x6bc61e8ae78b5a 0x39c427888a70b22 0xe7437a88bb1136 0x2c6e3f989c51376) (w 0x13342918711114d 0x129449781271cd6 0x222c37a8b1b01ba 0x1fcc4dd88831526))) (q (q (w 0x30f445347118ade 0x1dd444d8e7109e2 0x124c07f80f9094a 0x1bd445d8711093a) (w 0x27144dd8675103a 0x26c445f47118fe6 0x124c42f85290aa6 0x1bd445d84ab149e)) (q (w 0x293c38888a2949f 0x1fc44f1881d0cea 0x1c4653f88b70cf2 0x724527ce751cb5) (w 0x96461c81af03c6 0x220c38885df114e 0x2a4c4458a7f116e 0x2a8c0074711903a)))) (q (q (q (w 0x26c445f855b0ac2 0x228c5d487b313c6 0x5fc44d81891076 0x217c3ba806f1a92) (w 0x3f407f80f90a52 0x225c25784c90926 0x22ec458881d0e22 0x2a4c44586750dea)) (q (w 0x2a8c21080148e23 0x39d407f8067092a 0x174c11a8b950506 0x19d4458818d0b9a) (w 0x198c3338a931116 0xe1c257871108be 0xa140e48e74903b 0x220c12c81af03b6))) (q (q (w 0x207444b8a77114e 0x26f444d883b09fe 0x22ec388866708b2 0x222c53f88b70dea) (w 0x35640fe47119526 0x71c2ff881d972a 0x16440d781db0b5a 0x177c453888304b2)) (q (w 0x29fc45b88b1031a 0x20724deca931116 0x9642ff81db038e 0x2a4c44588b1031a) (w 0x20762c881af0b5a 0x2e541408c131cb1 0x76c0f181c9038e 0x2a4c44588b1031a))))) (q (q (q (q (w 0x2c6e0e38d1a9547 0x1e47458d5d1729 0x2a4c44588b1031a 0x226c585883a9827) (w 0x22ec05e80dd01aa 0x11746724c3d8dea 0x6345ca8b3299cb 0x220c549888b1162)) (q (w 0x117473688be9667 0x273c31e87750dde 0x2ccc0e3861d1562 0x226c1a28aa3035a) (w 0x329c73885a10be2 0x1bd445d8195031e 0x2a4c4458259137a 0x22dc441881d114e))) (q (q (w 0x28ec4dd8c3d14fe 0x227c4de86790fe6 0x1c4653f88b70e22 0x1dd6377861916f9) (w 0x220c3888c13112d 0x20761668d588e23 0x29b40f18065149d 0x22c40c681af103a)) (q (w 0x6364418a931116 0x22ac0c68e29114d 0x220e53f88b70e22 0x1cac34584510f05) (w 0x226c1a5837b0ee6 0x140c984811856 0x329c2f988af111e 0x1fcc4dd85a1068a)))) (q (q (q (w 0x103437a88bb031e 0x1fc43e785c30b82 0x229c2ec81951106 0x22dc38888ab031a) (w 0x185a002c19114fe 0x79c344868b1426 0x329c2f988af111e 0x1bd445d87f31376)) (q (w 0x1f3c2e185c1081a 0x17640ca88830fe2 0x1c44455818d114e 0x79e0c88a7f116e) (w 0x113444d84b91839 0x225c0f387831cee 0xd14002889f06e2 0x26ec3e785a10b86))) (q (q (w 0x176444187f30fe2 0x1c44455818d114e 0x64c0c88a7f116e 0x22da002c195031e) (w 0xa74443418d853a 0x187c6e9418f800a 0x63e0c788b6832b 0x228c42f8dd51075)) (q (w 0x221c0c4817502fe 0xa6c44541e7800a 0xa6c380888a86f7 0x1414d88868deb) (w 0x1437a88868e23 0x79c44546f58cfe 0x1bd433588bf0536 0x221c0c68005110e)))))) (q (q (q (q (q (w 0x12fc41341e7800a 0x2c140ba885e8deb 0x22ac261889706e2 0x1a14335866d117e) (w 0x113c0c981910cfe 0x1c444454191831e 0x1bdc1bd41918322 0x63c00288870322)) (q (w 0x226a0c8c1e71176 0x22ec37b81910566 0x14443837b03ce 0x64e3108c5a8323) (w 0x1444381910319 0x1c4444587011d02 0x38607c80e0800b 0xd920c6ca4b1751))) (q (q (w 0x11143224191806e 0xb7c60a41e78c02 0x1c4616f8aa686f7 0x63a3b9c0db02c5) (w 0xcec3b24005800a 0xcee19d858e831f 0x38ca2c7c3f91ae1 0x1b84744476588b2)) (q (w 0x217e06e8cec9077 0x21a205cc4a10171 0x19c462948698972 0x38625780e09107) (w 0x24f2388c6fb0e21 0x176462548878dda 0x223e3388d2a9117 0x391205ac66d0169)))) (q (q (q (w 0x1bcc4fc489787ea 0x227e2508e2c9137 0x201a3f7c5070fdd 0x1a4c46448078966) (w 0x229e00b8ce49147 0x10fa455c4fb1369 0xf5c668443f895e 0x22c63728a9a915f)) (q (w 0x22d2400c6ed1001 0x3744e948b58012 0x22ee2508cfa916f 0x9da45fc6ef1a79) (w 0x30c39a42778a66 0x23263388ce28e6b 0x169a1e3c533078d 0x1be46d145a78dde))) (q (q (w 0x174432b85d4927b 0x175622e8d128ba3 0x331245ac0691169 0xf8c67349b589f6) (w 0x273e3398d18937b 0x274e1e080351a99 0x27e627184ef0791 0x2a72509c0191a49)) (q (w 0x146407182e5180a 0x29fe48d846c949f 0xa8c3a68bf5031d 0x26bc362820b044e) (w 0x1d8c40b87670d4a 0x1e845a089c50f06 0x99407680a51366 0x63e002844f00c2))))) (q (q (q (q (w 0x82c11382a30e99 0x1d9c35289af0d8a 0x1e845a089c5102e 0x1c241b980f50912) (w 0x14030872d0e5e 0x82c1518d0884cb 0x205c3b386a5135e 0x143d08b41138a)) (q (w 0x1a94105874c8e5f 0x1fa4409880319a6 0xa4c15183010f06 0x50c265474d800a) (w 0x1d9c13883c90192 0x204c40b89c50f06 0xdc419d874d0d92 0x1c54397848506da))) (q (q (w 0x18407a870f0e26 0x17da0a1c00504ca 0xa8c18081e90fb2 0x1d9c35289af0416) (w 0x1e845a089c5102e 0x113c0c781431366 0x141a3834d0696 0x1c5419d87e88287)) (q (w 0xdcc1b880ed0526 0x278c2428487135e 0x63e00280611382 0x1e4c354814308d5) (w 0xd2c1a6818f1006 0x1d4467a4143889e 0xdc415183010416 0x334c35286a906da)))) (q (q (q (w 0x202c24289af0d8a 0x1e4c3cd89c113c6 0x14227814308d2 0xd2c59784688287) (w 0x1b8c58e418f889e 0x1a542858a9c84cb 0x19fc06a8a6a84e3 0x1b02149c2e50de6)) (q (w 0xfe40c8433b87f6 0x226c2d585ad0323 0x2db448484cb8bf6 0x113c59687a11476) (w 0x240c480837109e6 0x130c4858915120e 0x19b433584c10976 0x19fc34289050cae))) (q (q (w 0x1bcc14988431b1e 0x1aa45b78b448bef 0xd02325c64b0ca2 0x199c016881100ca) (w 0xdc42df472f832e 0x1b023a6c58d0b7f 0x16223b3c60305c6 0x2aca408c4470966)) (q (w 0x2a4e24c84970836 0x78a54dc0651c99 0x39a551c7b100ca 0x152a553c0110012) (w 0x12222a5c72b0f5e 0x3946a347af86e2 0x11f41d884789567 0x5bc09f43b19566))))))) (q (q (q (q (q (q (w 0x1cb4064413f82da 0x78a384c0050e12 0xa240368b2f8656 0x2a22599c0dd035a) (w 0x30f627c8c138866 0x2e54536823503b1 0x148c23e4c4b8bd6 0xf341ec833d194f)) (q (w 0x334612c81d8998b 0x25ca671c36708f9 0x2202672c53b0a6a 0x339667288710a66) (w 0x2cba673c2591561 0x66c3338cc500ca 0x37429381af050a 0x2cbe16c82db1666))) (q (q (w 0xf5c2f4844b0c81 0x7640e28b9507a2 0x312c0c2832b065a 0x199c1348cc500ca) (w 0x2ccc06e82850336 0xb6416682db0972 0xc9419686d49897 0x11f457d86591346)) (q (w 0xd9c29185df09f2 0x252c4cf88571336 0x17ac1e883db130e 0x12ec25c80dd0bde) (w 0x33b616c82db056e 0x15267dca9b0681 0x2a6c6624395872a 0xb6416d8cfb1537)))) (q (q (q (w 0x2ccc6768a6d172a 0x2cbc6258197059a 0x134c6714c4b81ba 0x117438b813d079e) (w 0x3740ba8c4b19c7 0xb6416684b91666 0x3312597cb2f0216 0x1cbe0cb80dd0e5e)) (q (w 0x17a435d8367194d 0x2ccc0bf83d107b6 0xa0c33386611c0a 0x5fc2914c4b81ba) (w 0xd9c23e8c4b0df6 0x12e459983d107b6 0x2cbc14186671c0a 0x5fc54d4c4b81ba))) (q (q (w 0x9a43338b330df6 0x312c141826703fa 0x37414481a704b2 0x78254dcb2f1a72) (w 0x7f454d8b77022a 0x99c0d382591896 0x2cbc1418d390512 0x16344bb4a9b81ba)) (q (w 0x17c44dd8d5d0b3e 0x25fc24586bb0f42 0x1542a38c1106d6 0xca44db82371302) (w 0x25d4452897b05da 0xc0c5774329838a 0x2602597c0f30a8e 0x27044f18b2f0dde))))) (q (q (q (q (w 0x177c19886790fe2 0x312e4be89751286 0x3cc625810b0651 0x7f4032817510e6) (w 0x69c2ef87c114da 0x19841348267033e 0x3814141828912ea 0x250c4bd8b3301ba)) (q (w 0x12944b288a50972 0xca625d8a9b12fa 0x312e2a383031821 0x338a653c1c503b1) (w 0x43403287c10a4e 0x25d2671c4b901ba 0x149c2ee83710ff2 0x7140e387c112ee))) (q (q (w 0x2ccc67181e1037e 0x12944b284b91286 0xb345368b9505b2 0x25f419488a512f6) (w 0x1f02194c4bb1536 0xca23fcc0fb01ee 0x2ac4397432982ea 0xb6416d8b3303c2)) (q (w 0x1e42ea472f835e 0xcac0d781e10e5e 0x8d45be472f8652 0x329c0fe4a9b83fa) (w 0x33141ed806514da 0x66c333826902c6 0xb5c16d82cd05b2 0x2ccc06e8289050a)))) (q (q (q (w 0xd046624ca78652 0x58c1ed8a9a998b 0xb341968cc508ba 0x6bc0cb8b3305b6) (w 0x13c0bf81d3034e 0x37465381d5022e 0x30ac08241d38652 0x13c0e982831bb2)) (q (w 0x3740ea811702ea 0xcf20e9cca70652 0x199c134847b19ce 0xca459980dd0506) (w 0x1cbc0e98ca7032e 0x2c720e9cca703a6 0x28744d943298dbe 0x1c2236fc4f10ae6))) (q (q (w 0x249a397c0ed01ea 0x23942ea4927893e 0x14c24a4a1d81a6 0x12424a4a9b809e) (w 0xe1c5f34045808a 0x1ddc1be4b338cea 0x14f42a18a8286fb 0x198c23e4777800a)) (q (w 0x15ec1f1857697cf 0x1d6e002875a994f 0x30c25c5c0051715 0x145fa4c31800a) (w 0x1e002800697eb 0x1c5258fc005163d 0x143874715800a 0x1c4e00287128e1f)))))) (q (q (q (q (q (w 0x2ff23a7c0050e9d 0x143a84bfd800a 0x7a600281e88ea3 0x388a541c0051505) (w 0x13342b44005800a 0x12ec252896e998b 0x33b6258895299c7 0x395a67dc6f312c1)) (q (w 0x13342b54d098a76 0x3466389874e9a27 0x29605180a502b5 0x2a0a68dc70f0fbd) (w 0x329c692c4350486 0x338c6764d2b8af6 0x36c19f4ced8cee 0x351e03c81e29a7b))) (q (q (w 0x20d26b8c07303c5 0x1d1a6d1c94f0866 0x12a46d24dd38e26 0x14ac2718d549b4b) (w 0x38b629986ca9c47 0x265a6c9c58d1b25 0x1f02719c66b0cda 0x25ec00c800f002a)) (q (w 0x1804220863a9c8b 0x396e38a83c89cb3 0xd4405180410806 0x12144d985730052) (w 0x2c54525846b08d2 0x204c40a88171476 0xe9a201c533089e 0x2d0a735c42b06da)))) (q (q (q (w 0x1c743f482790b32 0x39b6237879d0f26 0x39c622385fb0c89 0x147a19dc3f90675) (w 0x39d635d86c10d2a 0x2a0a0c9c1931bb5 0xb40ed4ddb8be6 0x198435c4e7783c2)) (q (w 0x2e360cc8b8c9cff 0x11451b4e818ba2 0x125251bc0ff1536 0x174a742cd430732) (w 0x3a2633a81c90726 0x3a2e298852b0f0d 0x34da111c2230c29 0x34de0078ca30ce6))) (q (q (w 0x11fa746c3471cb5 0x3a3e1ae80db0972 0xe5a748c25911b1 0x14c2e64e938092) (w 0x3a562f685eb0b9e 0x236274bc0f31819 0x7ec0fb85d914b6 0x1a2429981429d33)) (q (w 0x3a7614e88f49d37 0x2fd274fc29d1335 0x3a8636389af0a82 0x3982751c4f31511) (w 0x36463378d9108b2 0x16ea752c0cd0ed1 0x74c74e45bb86d6 0x3aa60c481d29d4f))))) (q (q (q (q (w 0xdf2755c6710da9 0xd41b2437d8e2a 0x144026813e9d5b 0x33419f413f8022) (w 0x3ac60ba887a9d5f 0x3ace07c80cd022d 0xcfa75ac29b11e9 0x1e1a056c035015a)) (q (w 0x1c3c38484eb09fa 0x3ade14f899a89fb 0x243c2f685eb016a 0x243a75cc97b1d22) (w 0x16b275dce91053e 0x7ec0fb898714b6 0xe5a52dc5ed0bd2 0x173434184a9097a))) (q (q (w 0x3aec4cd866d1d2a 0x3ae42f683d70bd6 0x12f622c89268953 0x249e28784591b9d) (w 0xe6a74ac0db1d49 0x9c0d24ea580a2 0x81c105859e9d73 0x3aec5de899a840f)) (q (w 0x2d345cf899e9d7b 0x25744b6894b06e2 0x26445e284b10986 0x268c75d899b0952) (w 0x96c5bc4ebf9d7a 0x15bc75f867b0986 0x17a41eb83d10bd6 0x25ea5bccebb1336)))) (q (q (q (w 0x3aec4cd8b790982 0x278c4dc89aa96f3 0x5541744ebf9382 0x37450482830d6a) (w 0x1a1474881fb03e2 0x3ad45e2865b0cb2 0x243a760ce91121e 0xba2761ce910536)) (q (w 0x3b16140828501aa 0x2d1427f864b141d 0x2f406a88570586 0xa0c0b782e88c97) (w 0x1a2460b887b0c96 0x243c0fd81f1133e 0x1634379844f1d22 0x25b476188f514b6))) (q (q (w 0x2574341865b0cde 0x26445bc86851d82 0x268c75d899b0952 0x1d41e141f19d7a) (w 0x3d45fb4075895e 0x7c446c44a986f2 0x192e75b890e83e3 0xa02507c0fd0929)) (q (w 0x14c1cd4b798cb6 0x976029825c97ef 0x2362748c04f03a1 0x1a243534a5b94b6) (w 0x17ac0f8863c9d77 0x3b063808ebd8bd2 0x3af2761c6f31d79 0x138459d4ec78dce)))))))) (q (q (q (q (q (q (q (w 0x19645308479102e 0x243c25d8bc501ba 0x3b0c31f8429133e 0x17a42f581f11d82) (w 0x268c5e3896d0a66 0x278c5304b3b9d8e 0x257427885730f66 0x10a44cf890f1676)) (q (w 0x7c47608ec30c7e 0x25b429985e90bd6 0x3ad476389a3178e 0x25ea59dcec1121e) (w 0x2cee75e8b3b0dfe 0x16fa75ac4e517e9 0x2c543e989ab0c9a 0x3af62998e7b102a))) (q (q (w 0x11dc23d80d70a45 0x2dbe5b78b6c9d83 0xd2c2364ec38d4a 0x3b262788a769d8f) (w 0x361e2d08d870b39 0x33fe1a584e919fd 0xdc422a853d0909 0x1f660f487d89d97)) (q (w 0x15f2766c4570e1d 0x102c1d34ecf89de 0x6fc7334405880a 0x399e1d985b28817) (w 0x624325cb3b0c95 0x2cec74f497b92f6 0x266c2ef8a5a9d3f 0x3a7c47a4a5b9676)))) (q (q (q (w 0x20c621988309d3f 0x39ca768c6fb133d 0x25740ba887b01e6 0x23d432588d903a6) (w 0x2cec4cd897b0ade 0x12a60e184a891eb 0x2cec4cd829d11e9 0x39ce06d811691eb)) (q (w 0x3b4275bcb3b1d6d 0x24bc4ae864109e2 0x15dc2bd84e10852 0x25ec0f885e90bd6) (w 0x3b4633c87fb1496 0x266a769c4af1c4d 0x23d44b68b3b1da2 0x4f4667464b8c96))) (q (q (w 0x1bc0ba817f0ed2 0xf6c0fd811700ce 0x192c74e4ed1895e 0x266a325cb3b1336) (w 0x76276acb3b0cf2 0xe6276bc1bf033e 0x1f8274ace951da6 0x20c454447e18696)) (q (w 0x25ec59d899b030a 0x17ac2f78cb29063 0x192c29488f512da 0x268c29d8eb08bdf) (w 0x32ce325897b0bde 0x14ec4d183150bdd 0x7dc0b7831590f6 0x17be4bd864b03f6))))) (q (q (q (q (w 0x25ec0fd81f70629 0x2e142be43158c96 0x17ac76a87fb1496 0x215c27981f10bd2) (w 0x5fc2f7c97b0bde 0x4444ee831c970b 0x2f4235844d02ea 0x23d44b681fb03ee)) (q (w 0x28ec279864b0a52 0x266c33c87f31966 0x2e1442b897b1676 0x20c44a54cb38bde) (w 0x23d44b68cb31da2 0x2e1442b84f30bde 0x3a522f7ce9f12f6 0x5d418b483187ae))) (q (q (w 0x14ec43d8831027e 0x125c4ee86751346 0x257422c84a5092a 0x7ec0fb88d90bde) (w 0x23d44b6897b07b6 0x34da09fc64b0a52 0x3e43b485290dde 0xf6c1e883d701fe)) (q (w 0x192c43d853b1346 0x4fc07e831512f6 0x252a09fc8f512da 0x4fc52d80d51da6) (w 0x268c60b8eb083f7 0x18f437d86ef133e 0x25b40f885e90bd6 0x18fa18aceb7121e)))) (q (q (q (w 0xc5e03980790896 0x7ee46c81fb1d3d 0x264474c8aa703a1 0x383476981e103c6) (w 0x17b40fb85eb00f2 0x4fc59d899b03e2 0x296c74e43db91b2 0xc540fd83db1296)) (q (w 0x2cec4cd8467027e 0x14d436f899e83f7 0x18f443d84290df6 0x6b43b480f70c7e) (w 0x3a44bd85e90bd6 0x243c0f0804f03c6 0x7ec0f888d91d6e 0xc5c59d899b1d3a))) (q (q (w 0xf5c1e885eb11b2 0x25ec2b781f10bd2 0x261c2ef894a862b 0x78c0e881b11c1a) (w 0x23643b4806d1cee 0xc544b680ff01f2 0x17b40fb85eb03f6 0x4fc59d899b03e2)) (q (w 0x3adc753890e827f 0x257446c897b0ade 0x4fe59d899b027e 0x11a20f8c6f915c5) (w 0x1a9a0fbc3510442 0xb6c70741fb8bea 0xc5617b86c68443 0xeea0fdc2c103f5)))))) (q (q (q (q (q (w 0x19c3d64317888e 0xf5e3498db087a3 0xf6e1a6836d1cb5 0xf222f4c6911949) (w 0x1b2420685eb8d1e 0x16446c045ed8d96 0x17ec2d945ef8c32 0x23b450d897e8c97)) (q (w 0x335447946a79302 0x244c1eb89088dbf 0x23bc44988f887af 0x2fac144476991f6) (w 0xd1c1b983da9063 0x215e0bb883887b7 0x21ee37c86fb120d 0x241a46cc6fd1301))) (q (q (w 0x245247ac6e50dc6 0x122246cc8f511b2 0x186475548f581da 0x164430c85ce921f) (w 0x1be4476494b8ce2 0x25b632e85aa92bb 0x2c94338862704c9 0x286c531888d1216)) (q (w 0xf6c1be497b827e 0x1864132437d8052 0x27cc65a42658ce2 0x26da1edc8ef11e2) (w 0x4fc0fe4987827e 0xc1e09f830683fb 0x2df2458c13f1161 0x4fc1734991827e)))) (q (q (q (w 0xb8609f82e085cf 0x2d9a4cdc13f1729 0x4fc514499f827e 0x26de09f8c5a9347) (w 0x31ba514c13f1649 0x4fc0074a5b827e 0x2a7e09f8a9e801f 0x6200ac13f0029)) (q (w 0x4fc44a4019827e 0x273e09f89ce912b 0x34a2592c13f1a39 0x4fc6814b3b827e) (w 0x2df609f8d2696cf 0x169a5c2c13f1ac9 0x4fc6b945a7827e 0x95609f8254972b))) (q (q (w 0x341245fc13f117d 0x4fc6794beb827e 0x10fe09f843e98b7 0x29b2637c13f1c95) (w 0x4fc5094a6d827e 0x1dd609f87749427 0x2e32652c13f1d01 0x4fc0c94b8d827e)) (q (w 0x64e13187e8827f 0x1c541e483e10af9 0x22b2014c02900c2 0x66445488c11296) (w 0x22b607b87ac9153 0x213a0c9c68d0325 0x2b42659c17f0312 0x3c3f54cd589e2))))) (q (q (q (q (w 0x340e179874e99e7 0x3416483817f109d 0x241a0f4c1e90595 0x111c2c442cb8d4e) (w 0x286268ec6e30d4f 0x18844cd4d2785ca 0x2a608d80a89a53 0x6fc4c88d5710ed)) (q (w 0x1e457c82510eea 0x1bbc12c817510da 0x19e476487f10f9e 0x5d443f4d378b2a) (w 0x2b4269bc1cd1a6e 0x34dc50a4d57817a 0x21940628a649a6f 0x23e26b9c1751acb))) (q (q (w 0x34dc6b94e0f853a 0x28ec5b64d3795a2 0x392e0ba88649ae7 0x1c3c1b580f50911) (w 0x210c21480bf077e 0x184227816f1512 0x1fc44e088c500f2 0x2382740c8670cf2)) (q (w 0x3a047454e95853a 0xd141a9835116b6 0x1654227892b19aa 0x242a66ac91300c2) (w 0x3a0630686190e9a 0x3a664338177120d 0x245266acd3719aa 0x335469bc88102ea)))) (q (q (q (w 0x1dd431081d099ab 0xec1288af91322 0xf244a1871500f2 0x165451d89b516da) (w 0xcc274ec25900c2 0x261c4c88d299a52 0x3a7e12c807904a2 0x25dc33886191a59)) (q (w 0xdac74f89430f5e 0x3cc74e87a10912 0x32cc45280c3017e 0x7342ca844f0312) (w 0x9640ed4e9d8dde 0x3a9e0cb81991d3f 0x2b4474e818912fd 0x32cc0628c3e9d3b))) (q (q (w 0x1eba61fc5351576 0x17c448c4eab9416 0x3a7461f8e0e9d63 0x14d42a2853f0a52) (w 0x6244c04c3f99aa 0x335429a8c3f1c1f 0x3a7603c8826987f 0x11a44808a57068a)) (q (w 0x2f8a75bc90716da 0x1e462b811706d6 0x196c5d64be3897e 0x240474086d90da6) (w 0x1e4c4e087cf17c6 0x113c45186ed1d6e 0x2b1c6ab8907118a 0x34b63388d2c97c7))))))) (q (q (q (q (q (q (w 0x30fc48a8be31d29 0x2f8e2948cd50a6a 0x2d9a13dc1af04f5 0x381414282d70cb6) (w 0x546794c3f835e 0xd1413d4cd58032 0x14d443f88751256 0x30fc4ba4cf3889e)) (q (w 0x65c1424c3f8312 0x5d46794d578336 0x2f42948d57187e 0x5d429a8d64987f) (w 0x35960628cb299e7 0x1940e84e819576 0x17fc0f181db1232 0x23bc44489870356))) (q (q (w 0x3ade18682590dde 0x3b460cb819903b5 0x73461f8cf31d01 0xa7447d4c3f97c6) (w 0x24ac1a2827b19e7 0x383c4c680bd089e 0x30a415b85b09257 0x26a22d8c1af1c0a)) (q (w 0x7345f18c3f1256 0x16c474a492b95a2 0x113c51d8469068a 0x2f433c87f3138a) (w 0x24ac46289131212 0x29b22d8cad117c6 0xa2414188b104ce 0x392a458c2db1a72)))) (q (q (q (w 0x2f40e688b1053a 0x2a3a495c5350b62 0x24ac5684be3917e 0x3c00c87849257) (w 0x34e43728be28f0b 0xa7455d4be385b6 0x29960ba8a64987f 0x24ac0e68be3187d)) (q (w 0x5d4672492b8b62 0x24ae4958e0f0902 0x32a261fcd6314b5 0x383e5148d638626) (w 0x33dc61f865b0506 0x1a8466b8e818d26 0x2f474a8915111a 0x7f276ac86715a2))) (q (q (w 0x14d476a4ed98626 0x3b5649585b10a52 0x3b6e32d82671239 0x26ec0e181f71cb5) (w 0xbb43d0864f1476 0x18a41b586d90912 0x160c6508369077a 0x1e468e85050a22)) (q (w 0x16343b0890114ae 0x242448e86711216 0x6bc0d682d31452 0x3b6c1428283033e) (w 0x219c2a2853f01e6 0x14a4227846702ee 0x2314446890711fa 0x69c7158a5a9dbb))))) (q (q (q (q (w 0xa0c144865b1db6 0x30c05f8edc9c57 0x241c3498ae31086 0x24545688e95017a) (w 0x24ac76a85b111b2 0x99c54286dc8b63 0x2fc38a48d98cc2 0x16c614f85b09257)) (q (w 0x2a1625f807918ad 0x1222568c6e11d01 0x12fc74e437386e6 0x3a762c685a095c7) (w 0x196c76d83131901 0x355c70282851452 0x3d41b94ed5835e 0x2b2442b884e86e7))) (q (q (w 0x3b7617386c090af 0x216a76fc29f1225 0x210a770c87f02de 0xa7c693ca1b1a4e) (w 0x13c429a84e11dc2 0x2862770c5b109e6 0x215a707c6e11c1e 0xa7c1654ee39dc2)) (q (w 0x5dc14f88668597 0x36644624ee58312 0x13fc77282ca9b33 0x3b842d884e11dc6) (w 0x3b9614f8ac69dc7 0x241a773c25b03c1 0x3b944274ee9853e 0x3b9427f82ca9dcb)))) (q (q (q (w 0xb2e77085b109c2 0x6240c0829f1085 0x6bc71d4ee589fe 0xb2c77285b09dd7) (w 0x3bb61168e429dcb 0x16c4270829f1b31 0x240452b8d1c9b33 0xa14484819f0ec2)) (q (w 0x25ee371897b1daa 0xfdc6508eed03b1 0x1eac2c48e41038a 0x9fc0878111029a) (w 0x19644bd80cb01b2 0x1ae41698a29123a 0x1a4c3718a631db6 0xa7c0c48913111a))) (q (q (w 0x55c2d884e10a52 0xb2c7728d9901e6 0x45a165cee11dc6 0x23824bdc079097e) (w 0x34767258a57853e 0x366616588ed0a6a 0x15bc720c29f1575 0xb2e1658d991dc3)) (q (w 0x3666125825303f9 0x5bc43341dd83ba 0x142364ee394ca 0xb2e14e82ca9dcb) (w 0x3394279816f10b9 0x16c616585b10902 0x26040c4829f1229 0x1b4a165c2cb0b62)))))) (q (q (q (q (q (w 0x10842b445b1883a 0x3282210cc81175e 0x3cc5324c818a16 0x3bb66c584f3181a) (w 0x3b8c4214eef8596 0x157c2b38ca09de3 0x366431086409de7 0x1aec1fa82d31452)) (q (w 0x3bd634986010d72 0x362a77bc3110569 0x349c74a4ef98596 0x138427984f11226) (w 0x152693ceef1df2 0x349a777c1c50126 0xb2c6064d27853e 0x3bee0798a349df3))) (q (q (w 0xb2e1658d27181a 0x1d8a693c21d0645 0xd1457147638d16 0xb2e14f82ca9dfb) (w 0x272054c2610151 0x543c2409d8482 0x3cc0ba888084c3 0xa7c16589151df2)) (q (w 0x1e1605587ea8597 0x2a5260fc0f3183d 0x167a602c2db180a 0x151c50a4aad955a) (w 0x3bfe16585331df3 0x6bc40e8a6d03c5 0x16962f885a49e03 0x151c2998eff1d31)))) (q (q (q (w 0x307c50a4e998596 0xb2e74c82cb1dda 0x307e0e2806503b1 0x303427980f31de1) (w 0x219a606c9071b16 0x3a6460681771d2e 0xd3474642cb8596 0x28a411681d8869b)) (q (w 0x3a361138614981b 0x34ac74bc2070645 0x1634365861117ea 0x28ec2c681f69a57) (w 0xa7c1654e999376 0x3bb606288568597 0x3bc638286f91225 0x3bfe1b887790909))) (q (q (w 0x25b2781ca851201 0x24024b6cdb10bf6 0x5fc4244f0595c6 0xe9a784c9011e0f) (w 0x5ec4864f0b87c6 0x21e429982f712f2 0x278c59786c50d8e 0x179c33c87f11382)) (q (w 0x25e2786c2cb0bc6 0x13fc27888550306 0x3c3e2f385e10d4a 0x26742708bd51161) (w 0xa7c4868f0f0dbe 0x19e43f98a3b138a 0x268447988d7089e 0x1fca36fc2cb1e1a))))) (q (q (q (q (w 0x113c2f38679026e 0xb2e16586df0bca 0x317427f82c70f4d 0x1ebc51c8c4c8dbf) (w 0x262c63885a08f4f 0x7a610581e89163 0x113c70384f31aa5 0x303613f8c0c91af)) (q (w 0x2e4e34482c31725 0x20162a38c0f1009 0x318a607c34d08d9 0x16ec2be4c638dd2) (w 0x28ec60745bb8912 0x191c2c58b70981f 0x3c360d58ba49aa7 0xb0c27f8b6f16ad))) (q (q (w 0x1de03b8ee69e1f 0x305c773c17710f9 0x3ec49a4f118596 0x13c46e54f1381ee) (w 0x25f278ac44f0a66 0xb2c0748f151e22 0x3c5e30e85ce9e23 0x305c78cc16f10f9)) (q (w 0x381c4be4f1b8596 0x2534405897b1496 0x2e4c78786a9017a 0x3c6c42c82c309fe) (w 0x3c4434482cb089e 0x25ec0ba891092f7 0x25ee1658c1710fa 0x4a60fe8b690251)))) (q (q (q (w 0x393256dc0f315b5 0x2d6443e4e4d8496 0x13c4227816f1e23 0x3c6e0c082cb12fa) (w 0x1bb411f89191325 0x1dac3d083230f5e 0xd2c2e58d450be2 0x2f9278ec2cb089e)) (q (w 0x315c1a2836b1a8a 0x280403c844f15c6 0x3cc17a8f1d129a 0x269c161817710fa) (w 0x15bc165885909fe 0x3c760c4891097cb 0xb2c78d897b17ca 0xbcc693899297cb))) (q (q (w 0x14ac2148a83172a 0x34d42be8cb10a52 0x1ed43e8880b1cd6 0x17d42f9876b0ef6) (w 0x172c6a2879b0be2 0x22e4227834b16da 0x349e16184ff0596 0x11a41b58345077d)) (q (w 0x10a44e08a4d0912 0x1ab430288031012 0x3c7e27f844f0586 0x1aa439a86471add) (w 0x15f43e4880b086a 0x11a43da87990f36 0x35be16184ff1a8a 0x2a0c17982410645))))))))) (q (q (q (q (q (q (q (q (w 0x1ef43d9876f0326 0x10a4224857d1066 0x170c0e08a829e43 0x1e944e287d51962) (w 0x264c1b584890f42 0x165c7908b95077e 0x3a2c3a28d6f068a 0x3c7c2f885f50be6)) (q (w 0x372c6e485290a62 0xb0c27f88b9089e 0x25f4693894d00f2 0x25ec4d3885917ca) (w 0x165e1658f1b00c2 0x1d1438783531add 0x113c2fa85f31d16 0x11a23a2c5310a56))) (q (q (w 0x29345258b450052 0x1d1435688091016 0x13fc227852b0a62 0x17404e40298586) (w 0x3c84391874f081e 0x1c38988330852 0xd4c0b985f5077e 0x26d46a286ad068a)) (q (w 0x1a341b58729138a 0x1ef43da86470d16 0xa46998b291696 0x1e416184ff089e) (w 0x2f944be8d27129a 0x1844bd89a710b2 0x165c07a80ed1e36 0x13fc2278f110596)))) (q (q (q (w 0x2f944be8f1b10b2 0x34a436c40298596 0x3c4202ec6ef04b2 0xa4488809d82ea) (w 0x216427f8be512fa 0xa6165844f1e36 0x264c3b08ed70f4d 0xd4e125844f1aba)) (q (w 0x3294207cdbb0c85 0x67c3b089930c3a 0x24d413480cb050a 0x92c1a9806d00ca) (w 0x22e42408a2905a6 0x5dc4be4353929a 0x19023a2c2cb0b2f 0x1adc125897b8c46))) (q (q (w 0x1ed42dd49b59452 0x28ec032894d1382 0x11ac49a871f0f26 0x32c06c858f1326) (w 0x383c7408e09017a 0x1a4c29488b90dc2 0x113c6e58533134e 0x16540b7885909e6)) (q (w 0x19449a45bb8596 0x291e2198a46972b 0x3a642f64be596da 0x14cc2018b490f6a) (w 0x113c17b8e071912 0x157c40f4d2789e6 0x383c77a81951a53 0x264c69389a70dc2))))) (q (q (q (q (w 0x2f944a680791aba 0x5cc41987350e2a 0x113c15b8a290496 0x5bc42c84f31172) (w 0x7dc2f64be58596 0x191c38a8a3b1376 0x2d2436480c30f6a 0x381c64485330806)) (q (w 0x13cc22782f711ae 0x147c2af86d88807 0x28a45f283130c42 0x269c37088b91dea) (w 0x15bc0b788590806 0x2ab25f2c2cb08ce 0x264c0cf846b0b1a 0x38ac7048b79017a))) (q (q (w 0x147c2f8855f187e 0x3bd45f28a1914b2 0x22e422786e119ee 0x269c34984f3063e) (w 0x16ec07680f50806 0x119c2b7816f10b2 0x2a7442c45bb8596 0x1d12556c4e109e6)) (q (w 0xb2c4d280610b76 0x30bc66181e08b77 0x28a41a9824b00f2 0x20121a9c6f91172) (w 0x298c35e89a70d0e 0x1d1637c876706a6 0x1e844a68efd18fd 0x201616589b3028a)))) (q (q (q (w 0x163c4c98ae31845 0x269c7158265017a 0x26d440285290a8e 0x144442c881f0876) (w 0x1d1427085130a0a 0xc7c2ca82cb1172 0x99617a80f30df2 0x144e2278eab16d9)) (q (w 0x21f44d2826512f9 0x34aa132c2cb0b76 0x48c30a80a51d8e 0x269c64b85e90452) (w 0x216417282f51432 0x27e4399874b0fc6 0x57c0ad88630812 0x28ec4dd87b3102e))) (q (q (w 0x13bc271876f0e82 0x27045a084e109e6 0x26cc6e587a90f42 0x3cc17a82650a6a) (w 0x18422785bb10fa 0x30ba052c2cb134a 0x2d044a6881715d2 0xc0c2a389b3028a)) (q (w 0x1bf45f18259134e 0x2834079818310b2 0x2d1a091c91112fa 0x372c5a08aad102e) (w 0xcc429982ed1366 0x2f8c12c86fb134e 0x24440c1c2db089e 0x21f2091c9a50246)))))) (q (q (q (q (q (w 0x138e079826582ea 0xa405289110246 0x2a144a640298596 0x1224029899306e2) (w 0x1944e081df18f6 0x36460c89350f26 0x6bc2278181108e 0x20f2052c5270d42)) (q (w 0x1a840d782851852 0x262418f80a48247 0x3b9a052c2cb12fa 0x25f405285bb81e6) (w 0x48c14440a58596 0x8fc1914123835e 0x83454181e305e6 0x27a465886ad07de))) (q (q (w 0x1943b787391016 0x306449a879d0f36 0x14c409180bd01b2 0x21641618dc91b96) (w 0xc7c0d7852702de 0x113c2788de910fa 0x1bf61a2871885e7 0xfbc09285310e61)) (q (w 0x51c69a86a90d5a 0x1ce43da880b13d2 0x388c3ce8a3b0f36 0xb0c09180bd1832) (w 0x3b443e816f10b2 0x29427882f301e6 0x2624030844f063e 0x992052c2cb0052)))) (q (q (q (w 0x6244be84f11bd2 0xb2c0528911089e 0xb2c052891109c6 0x48e1728c02814b) (w 0x138414286611b55 0x4961658989035e 0x28ec23683450c95 0x21f42a389b30f42)) (q (w 0x113c09280bd02ee 0xb2c4c489a5035e 0x6bc6148dea824b 0x3b9a398c98905e7) (w 0x2f45f487458a8e 0xb2c4d281250e62 0x14443038e7e824b 0x3b542ab854f103e))) (q (q (w 0x1cc637181af050a 0x22540ec8c0d1b3d 0x1ae45148607038a 0x1b8c34981af14c6) (w 0x10dc1c283c28c0f 0x1c7c40f894d1402 0x181c27085050a22 0x24d40328c7b1326)) (q (w 0x269c39880bd01b2 0x6bc45c831f024a 0x2624293856f134a 0x4961658f1d0596) (w 0x3b5421bc6b30b59 0x181e0d782891852 0x309c6ac860903f9 0x12241b58eef1452))))) (q (q (q (q (w 0x3c4c3c980651382 0x2f406c846b126a 0x182629388b9089e 0x14a42998607134d) (w 0x21f430481831b96 0x48c42c84f31bd2 0x4944be81af089e 0x49616589a51312)) (q (w 0x35640c1cba503f9 0x7142e18a290b16 0x264c24181df037e 0x1f3c3da8c7b0aee) (w 0x24d43c98a3b00ca 0xbcc05e80d908d6 0x13cc29388b9089e 0x48c42c817712fa))) (q (q (w 0xd92179c2cb035e 0xbcc43e448387f2 0x2944d2812501e6 0xa616580291312) (w 0x29603c8a991509 0xda420d83cf0ad9 0x2b8c54284470b12 0x14441b441258df2)) (q (w 0x274a092cae3024a 0x3bd41b442f38716 0x60a303c6e315c6 0x8ac5148d59184a) (w 0x1e40c1c1df03c6 0x3b41a64609835e 0x20165b786a88e63 0x376a41ecdbf0051)))) (q (q (q (w 0x86c345868d0bea 0xadc17088050b96 0x384a431c0d50512 0x279453049b580da) (w 0x27a62788e9a93cb 0x21b2506cc171592 0x283660b8a0d02de 0x39aa531cc531301)) (q (w 0x13c471f88630ef6 0xadc227834b14c6 0xa1432d8d570512 0x314c4a8486381aa) (w 0x184142865b10c6 0x2602431c02901aa 0x187405a4a63977a 0x99c0fe8c53132e))) (q (q (w 0x201471982b70506 0x1684323858b0b1a 0x13c45b687990f92 0x355c227834b14c6) (w 0x2ef44a840b581aa 0x67c0d380b51533 0x20f40148a0d10c6 0x213c7878a30816b)) (q (w 0x218e60b844f13d2 0x3d420181751201 0x250c4368f1501da 0x18460b88631092) (w 0x19403987ec8807 0x840c7843303c6 0x7f40d28211003a 0x2a0c1e4821b0e92))))))) (q (q (q (q (q (q (w 0x1a342fa85f30b42 0x20142e586470d16 0xa1415b826704d2 0x1f240308d570512) (w 0x39ac2278b6d0f32 0xd2c2788d450ef6 0x314c6cc8aa28b97 0x2de414082670d1b)) (q (w 0x218e40282b71a72 0x78c629825b106d 0xdc471986830226 0x840c783ab0866) (w 0xf242fa8749034a 0x1a2c2ce83490b42 0x32c06c88630c8e 0x1f2401480610b96))) (q (q (w 0x39ac2278b6d0f32 0xd2c2788d450ef6 0x1c041618914831f 0x38cc629867f10ba) (w 0x1684323858d100a 0x1e643e4818f033e 0xd2c53184f116da 0x100c54c8029089e)) (q (w 0x2d641e8029016a 0x63e03680650f59 0xa1417082691c26 0x100e06a88bd0512) (w 0x2c544d9816f18d5 0x1c044898a5f102a 0x1cba2e5c53316aa 0x1d846c98eff003e)))) (q (q (q (w 0x5bc43f472f889e 0x1f0c4e089e3165e 0x16542e586471162 0x67c3978995033e) (w 0x253c03085330806 0x5044bf859518e2 0x7f41338da08807 0x2ef44d445cb85c2)) (q (w 0x2d52201c4030e5f 0x381c39748638e02 0x13cc5b68a3b0f6a 0x253c4bf840310b6) (w 0xa4227883d016a 0x9a44da868c816b 0xa1417082d10cb6 0x100e06a8d570512))) (q (q (w 0x6bc346cbbd1319 0x2d40148a0d0806 0x19fc38082e88807 0x16b432d82670432) (w 0x6bc7028c29050a 0x27a4629898c8e5f 0x196c4a28dbf12ea 0x28d241ec2850e5e)) (q (w 0x21444c68c171726 0x385c2d648b1889e 0xbc432b8ae6936b 0x119c2b7831b1162) (w 0x25d44f4868c9163 0x2e4c518468d928a 0x266c4804a0d909e 0x30945c980651dde))))) (q (q (q (q (w 0x21b4074836b033a 0x2dd45b888490f1a 0x283427889e91e2a 0x28362278689182e) (w 0x2ce41b8858b0b85 0x19fc3e78977037e 0x19ac3c98c7b03be 0x1f044c08b4500ca)) (q (w 0x28c62278943109e 0x31ec0ef840b132d 0x2ef44a887b100ca 0x11ac3c987cf1aa6) (w 0x1a345068a3109e2 0x2f406580d91162 0x2d4201844f107a 0x5dc43a44038052))) (q (q (w 0x1a3418d898d182e 0x2d40148403035e 0x35417082888807 0x1a1432b8b388817) (w 0x2ce2260c4c105e2 0x1f3c33f85c30b16 0x11ac4d487930cd6 0x13044bf84f316ea)) (q (w 0x1eb463d899506e2 0x216c39780bd01b2 0x77c0df822b0816 0x6bc293818f03c6) (w 0x100c45e894f1316 0x2d6014844f016a 0xe6c145c3cb0515 0x35340f080530807)))) (q (q (q (w 0xa1417081ad0496 0x1e456580d51b42 0x274c02981d08983 0x351c0ef82850456) (w 0x19b432d84c300f2 0x305c43b458b979a 0xd14557858d1c66 0x113c0bb8587078a)) (q (w 0x2d22346c66d0986 0x16344bb8e3309e2 0x18e41e28345155e 0x19b4261844f0d1a) (w 0x24245c9898c8d1b 0x19ac227868d10a2 0xd141e2432f865e 0x16344bf8aaf0b0e))) (q (q (w 0x262c4d4899511ae 0x323c05e832f10b6 0xe6c029805103c2 0x6b46a6836b0516) (w 0x2ce4260858b033e 0x196c335866d0d0a 0x2f3403c84c30cae 0x113c2408467016a)) (q (w 0x196c5cf40b58052 0x384c514432f850a 0x1bcc34281131596 0xcbe1978b9f16f2) (w 0x1ebc1d3852b0e61 0xdcc1b889ab135a 0x7c27e44c1889e 0x2d741d58b6d080a)))))) (q (q (q (q (q (w 0x1f2c4e087810f36 0x168407680f50f86 0x16341b88d930ec2 0x1682202c34b089e) (w 0x2e7c05a44fd9aee 0x28f45b645878052 0x1cbe2798e070d1b 0x38cc4298dbf12ee)) (q (w 0x67c030844f080a 0x29ac17280290cda 0x27fc3f34731816a 0xde438a47e79286) (w 0x349c5a580c3017e 0x1f9c29984f311ae 0x251c48089511092 0x29ac16d82e50e62))) (q (q (w 0x113c2c3866b0cda 0xa405a832f00c2 0x1cc60ba886c8b0f 0x254442488d71285) (w 0x20f60ba88768fcf 0x22c642988d712ed 0x19b42278d931c66 0x36fc5cf866b0fce)) (q (w 0x67c2c380bd01aa 0xcbe01480b5065e 0x21446df8e0112e9 0x113c53582e50b0f) (w 0x260c1b8866b131a 0x3542c347e78cda 0x26344c183710fce 0x25145cf866b0cda)))) (q (q (q (w 0x2d4014844f065e 0xa246148436865f 0x6bc5658182886f 0x1941a18b348307) (w 0x6bc293818300da 0x394405a8467065e 0x2dea014c029016a 0xdc43a683a70c1a)) (q (w 0x16b401a8e16816b 0x196c142832f8b5e 0x70c32745878cae 0x1a463d464f86f2) (w 0x99c0d381fc8fcf 0xb844d6c2830512 0xe2c31885d0941b 0x265a318c1c918ea))) (q (q (w 0x23ea375c90b0dd6 0x28d64f48a31977a 0x23c447f87790f5d 0x28d4476477991ce) (w 0x23dc47388f91b7e 0x23ea51ac2cb0052 0x219251ec6830cd6 0x318c47d8c1702ee)) (q (w 0x23844988b289533 0x21940ba811714d2 0x3c543448c1701d2 0x11a2534c4f10a66) (w 0x19ac5e64aa397f6 0x23b45348aaf91f6 0x23dc53780791532 0xe7401488f90596))))) (q (q (q (q (w 0x15c0ef4a35946a 0x1e9c3bc819f037e 0x113c4778b7f0ec2 0x28d23bcc8f111ce) (w 0xb2c01488f71b3a 0x28d45d187788f4f 0x1de601482cb11ee 0x1dfc5b68e6b13f1)) (q (w 0x1e843d287151476 0x10144d58eff0042 0x2e8c4784405889e 0x3b407a840514d3) (w 0x28d403085330ef2 0x1e9c47682cb11ee 0xa45bf88e711de 0xa416588f71462))) (q (q (w 0x28d416588f71ca2 0x6c424144058052 0x2e7c32b8deb0b56 0x165435089f31136) (w 0x394423382cb11ee 0x28d416588f7080a 0x245c23440298052 0x210416f88e0880b)) (q (w 0x2db4505837285bf 0x18a436e4373889e 0x18a60d883648907 0x2c223bccc6714b5) (w 0x1e945a087d5102e 0xddc2a1860f090a 0x1e9e3e7830a8a87 0x245e0d785870cfd)))) (q (q (q (w 0x163405a85f11545 0x1dfc3c987cf0696 0x2d62278b6d0f32 0x301c1a9c2e306a5) (w 0x151c4d987a11476 0x282e227817710fa 0x37ac03680650685 0x28d60d785270306)) (q (w 0x296e2948e091325 0xbd427081450a26 0x5dc1a9887d1432 0x7c442c8a351312) (w 0x311454b41f18d26 0x17f41ab85b286a7 0x144c52d89b29533 0x113c5b687931382))) (q (q (w 0x2a8e2b38d2894b7 0x1884564c24b0c85 0x22e413885cb1a1e 0x8c436c427199ee) (w 0x28a46cc862103c2 0x1c522e5ce2b05a6 0xd4421a83c90116 0x11a42ba811f0812)) (q (w 0x28ec3d9815b02be 0x1e844e082f50e82 0x2a8c4d9887d0f52 0x2fc06185cb0a52) (w 0xc7c030844f017a 0x1a4c55688b91dea 0x274a045c94d00f2 0x2704244836b0222)))))))) (q (q (q (q (q (q (w 0x11ac29487930b96 0x113c233808b17d2 0x1a4c55688b9063e 0x21644a680791312) (w 0x10261888d988117 0xcba21ac4cd0a3d 0x29aa28fce05184a 0x17dc16d89b38222)) (q (w 0x33522fbce4f173e 0x29fa573c5050a22 0x1ebc3b087a11476 0x1d862c6834b089e) (w 0x1e0c23682730b41 0xa2139ca3b1376 0x3ec456446d8536 0xf1420a839a915b))) (q (q (w 0xd7c2d94a7f8782 0x195c2d74ae98362 0x3ec07b87b0966b 0x27964f28b56968b) (w 0x2e643cf4b478a66 0x2dbe2278b908f3f 0x77c5b8c22b03a1 0x1dfc2604b7983c6)) (q (w 0x13063c987991382 0x24424f0c9e1109d 0x2dee165897d0e0a 0x1ba448a8c171465) (w 0x1c0448346e98e06 0x1ba62368b7b0dd2 0xb2c37489f71349 0x375c42c46e988da)))) (q (q (q (w 0x26944d3853302fe 0x244401486e90dde 0x21f2381c2cb08da 0x9dc01449f781e6) (w 0x1ba42368913122a 0x1c0c38087030dce 0x144c351859c8dd3 0x26ec2c6834b0ec2)) (q (w 0x1c0e22787af0f42 0xa4519c29b1221 0x305c43e4b7b8596 0x2e660c4897c9723) (w 0x3145d2c17f10b1 0x21f429a80f317d2 0xb2c5cc84f102ea 0x2dec16589a50052))) (q (q (w 0x15cc306883e96f7 0x1a242998e7b0d4a 0x2f966df8b7a907f 0x1c3a5fdceed1b4d) (w 0x13f40768e8b0346 0x16343818b6f0692 0x1e643e483730696 0xdce22784f116da)) (q (w 0x19fc33589e91229 0x2dec3748bd11202 0x13f65f2846d120e 0x13f627e846d1225) (w 0x39b25b7cdbf12ed 0x2b1a5f2c4ff058e 0x2f944274c03863e 0x2dba5f2cd651806))))) (q (q (q (q (w 0xd2c5fd4c0d96aa 0x2d43518be497f7 0x62412f80f317f6 0x1634227834b0e06) (w 0x1ba434240b5981a 0xb2c05a8a0116f6 0x2dec27e86e90052 0x20fc719867e816b)) (q (w 0x1ed43cd880b04b2 0x2db43c989e31476 0x13f4374844f09e2 0xa2381c0b516f6) (w 0x2d4030870306e6 0x2fa40628f0686e7 0x5d4436853501e6 0xa405a8bd109e2))) (q (q (w 0x2dec37484fd06e6 0xdce6df8974816b 0x1c742d6819f04f1 0xb1c36f879d0be2) (w 0x3594601884f18ba 0x195c2278dbf04be 0x36e44c046df8cfe 0xdcc5de86df0d12)) (q (w 0x20dc0cf8d7086e7 0x130438e843304f2 0x3145a982c70f3a 0x265c12f817f10ba) (w 0x964014844f177a 0x2542260cb7b09fa 0x2d542608bbd17a2 0x1ba4014837304ee)))) (q (q (q (w 0x18405a8b7b09fa 0xdce6dc8974816b 0xdc45e1817f10b5 0x36fc4bf8b55132a) (w 0x1ba40148bd1129e 0x130605a8b7b09fa 0x2dec2608c851351 0x244205ac0b50dd2)) (q (w 0x841d544c18df6 0xdac1a28a248043 0x1414288881e89fb 0xbbe1778d028dbf) (w 0x19c43138313175d 0x25f42368f1c8dd3 0x366471747038596 0x37ca16ac2d505ce))) (q (q (w 0x17ec16a8d151b32 0xb9e29a882885ab 0x314279817510fa 0x11b4488817f10b2) (w 0x1c0e16580290e06 0x1c0a414c68f0699 0x1eaa05ac0b50de6 0x101241fc0f701f6)) (q (w 0x1e843438a3b1376 0xd2c22787af0ec2 0x1a1c20247618b1a 0x9ce51d89bb04e6) (w 0x2602202c0c510b9 0x18341944a259b7e 0x1f445ae874d0a52 0x16341a582730f42)))))) (q (q (q (q (q (w 0xca61b8866b089e 0x328a5bdcb55132d 0x36c416a850b0a36 0xd2c1394be59182) (w 0x5fc42842738b1a 0x20a42344bfb9212 0x142de89f90f06 0xc0c0e18b090a86)) (q (w 0x28ec299825f160a 0x205c3d287d50f42 0xdc42278b2d1682 0xdec43340058182) (w 0xb5428d8c8086f7 0x37aa16ac1751136 0x138444d4783832e 0xdec079800517d2))) (q (q (w 0x1954299806105aa 0x2fec33f86570f06 0x2f0c59687a104e6 0x113c05a83710052) (w 0x67c002827885ab 0x30546f58839056e 0x195c16a884302ea 0x9cc5fd867f0caa)) (q (w 0x2cb43d487a10e3a 0x18405a844f1786 0x161b8802904be 0x28ec5a98be510b9) (w 0x5d444089ed0f42 0x19fc32a866b122a 0x5fc4844273889e 0xca40798d3685ab)))) (q (q (q (w 0x31417343298ec2 0x5d4428887509e6 0x9cc194890905aa 0xa405a8371000a) (w 0x2d4c0bf8852800b 0x14d424387a11476 0x242c0ba86db10ee 0x2d54014844f000a)) (q (w 0x2d4c7844005816a 0x14d424387a11476 0x24040ba886d01e6 0x325a139c44f17a2) (w 0xb5629980f3162e 0x2d4014800504e5 0xb9e5008e4e800b 0x2a460743298cee))) (q (q (w 0x150c3d487a109d6 0xc0c4f6871f0c9e 0x5d4062887301e6 0xa42278db9109e) (w 0x241a054c37100c2 0xca4054837b9b7e 0x5fc1bd40a9800a 0x2d545b780050152)) (q (w 0x2892054c005016a 0x2d400280a9190a 0x1a342b94005839a 0xca66b588c28153) (w 0xd321bdce571049 0x2e844864335866a 0xa5c366434d800a 0x1f4440984870b82))))) (q (q (q (q (w 0x2f5453542978f42 0x23cc16d8a9509c2 0x14cc14b8a3b026e 0x17942f185e7089e) (w 0x19ac4d086550dee 0x25e214bc66d131e 0x24341a682970366 0x186c2e84005800a)) (q (w 0xa5e30189868367 0x5fc181814510a5 0x251c0ba88770db6 0x38cc29986850986) (w 0xc1a1a6c6f70cda 0x13ae35d83310c06 0x141a685db04e5 0x29ba139cb9f0dee))) (q (q (w 0x176c34282730bee 0x2e7c0028677069a 0x36e44bb42738dee 0x176c5008684869b) (w 0x1433b8273069a 0x9ce37b8b9f0cda 0x119c4c18bd10995 0xd3637b866d0cae)) (q (w 0xdc42fb8bc311dd 0x19ac4a2898d17f6 0x130c26586850986 0x195c233834d0d0a) (w 0xd3613986f7173e 0x1a14500839d0995 0x119c139834d06e6 0x1bdc5cf86570cee)))) (w 0x4e7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9335173954784692183104),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,99135754459968184181366789),(20,6235476935654773530676),(33,130868802688602808906743815),(34,999917878961578119),(46,77077212224100530763669666),(48,67),(49,972888033719361671),(58,968388282584449169),(59,110512261349521),(69,12857067688863337322177036809609231315974838433140096518070294),(72,67962582286406772106685809587392741382),(76,113260906135695),(78,74960521799804748491841618),(82,1013420428419694727),(83,10404368998033204142103),(84,250093207855174734044971270217),(86,7342691439533838475398),(90,9482387620504831451221),(91,1130525566757953671),(92,1031445275377049801),(103,103366241001619),(104,7969952819276588228755),(111,846776247090651269),(112,127008023060627),(129,8191327264457543114887),(130,7896021713497137275014),(144,9261373529272213880982),(145,139100368961693),(146,345768926251986704783418882359792153903236),(147,972894631594926228),(148,631406246227570903356657623197),(149,140204444410049),(151,9224371956933029240979),(153,9076870067985174880457),(155,1878068121400131637),(159,77078356160925530878091426),(161,314474553411778489919564587081),(162,2048756128993477216217928327995414),(166,102265185853589),(177,623989487689483388551901184148),(178,9408879927867479834831),(193,1139536611954204808),(198,1932097572764819485),(199,1135000024628928636),(200,995412079304810661),(201,1860055372158091323),(202,1153061706232570032),(210,1315079681447600132),(217,127007486165158),(220,810742502202318980),(221,1026915284316102788),(222,1026919682631049348),(230,168),(231,126455515512999),(232,126455515504774),(233,1008923427472842921),(238,6862949995027451101320),(243,1153060607928934576),(244,269902967459890680502558244892),(248,23386869886714225301558906741926053923724724805654),(251,881516070503235683983752314957),(253,14020088513049668362285),(254,102266259734690),(255,14020097521897586565149),(257,14020088501504192159789),(259,13134550210374361653293),(270,13208337187768912715823),(271,10551960975468025602070),(272,1139514621720789020),(273,1648378493358686257),(296,869294245496037512),(298,106115355779234),(302,9076770979996205637767),(304,119860593524904),(306,136352394838046),(310,9076798002144061571207),(312,5192928284428571753479592366809208),(313,9335174003712959619136),(315,4686035998007800537141),(317,1031432078955454612),(325,68916741666350639430566020),(329,139104932503709),(331,9408979018602677526690),(338,29319919527918515213860884),(339,126035017979635242799349786),(345,17181909205),(351,9076770979996407218326),(357,66527433515093),(362,4685968444013389955103),(367,9334903780586948034588),(368,851279847053607069),(371,1139547602976243784),(373,1135011022027219100),(375,1819512527936544812),(376,16712122593),(377,571997214891512034340801413255),(387,869299742987010207),(389,13208364209916567396422),(394,1720444884832075841),(395,1013428676904665284),(396,139650863194270),(397,17114800353),(400,959366237707739270),(404,77380587620352029118234676),(407,8449626715836416032917),(409,9076798003793396162710),(410,262470492295739760873408970758),(413,1153060606586691772),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(420,107599010100150317097787465),(425,972895180477939845),(428,7969930301278451204229),(434,954875284611965060),(435,1026932878649892996),(436,1026937276964839556),(445,106392556324383350806093888),(446,1182078345683406502083690742530483288358928390),(447,12027736550504854511622),(458,4665484109443757495728421985124487),(459,963883583378350214),(460,1035941177416278150),(461,1035945575865442438),(472,544758000333999643855835906182),(483,38386973832971928358608918),(484,15053020595190753755202),(486,923326993851793540),(488,9298064316948259307644),(489,932334193106534532),(491,77380661285711338512613440),(492,986377388634980484),(493,7231934393003637768244),(494,119860593524899),(500,99135939067026007887781958),(504,126035128835749417312296977),(513,38219929803060746251799594562107785348),(514,9371648620261259255829),(516,9408699762438820872351),(517,815247201072857245),(519,77380034069395637703934086),(520,108211847831768195333365839),(527,117658415185936),(528,5192928284428498070106432943407262),(535,9371972920119111884869),(538,8265145769249046364316),(539,9482765990498663694484),(543,1031448024156020871),(562,981902380739747986),(566,6235476935654773530689),(577,77078245480477032680243375),(586,999917878962077846),(589,1013428127551529110),(596,13209409045030117236743),(598,16711868617),(606,1139534415213011140),(608,1157564209099112512),(612,8523368657784919367830),(613,9335174023513498091720),(621,129757741736132),(622,1013430876733325493),(625,1116998818513739799),(629,633901773896446660992415580319),(638,60151327966379042438529044),(649,31133566511758590756855830),(655,69218825493248064817012900),(656,1135030266232471708),(659,125906229469331),(662,122408425186410819356295234),(677,2555846082366163931527589801771038),(682,8302007728899599098006),(704,9076811512392852226198),(707,9113723013288842141860),(709,75264044941181911750221988),(711,125359158239381),(713,15436906723),(715,136350113136736),(722,13135149190774270754852),(723,9408979023550479769762),(728,77380661420849020725223623),(733,1117016410699784215),(735,108202919607636519910301769),(738,14093884498192760496193),(740,38388006841633956551991325),(741,42540468506031001454635932252829286536),(744,130857387475110),(746,8412688192242479177875),(756,1720444882952609823),(757,123315119627687931564097602),(758,8276168942867201469388755357417534),(759,140203236565190),(764,1639378441399271468),(770,4612172460519632535612),(771,42374274379842585135237647241185607812),(772,9335083936124767641762),(773,1135037413527748780),(778,1648378493358686254),(779,1648386740299874350),(788,69218825511269061470003365),(789,1144045712428351662),(792,1157552111317491847),(805,139103590449316),(809,999917878962151559),(847,972895731307806868),(851,9445746397716005191881),(876,1153061708313116862),(879,9335169517714511872120),(884,9445881522747994398879),(885,9482747976646218530880),(890,123708548612232),(894,15385471835326009483324),(897,9150346227178059522133),(900,19949194611137382822494212),(901,16712122561),(902,124826092160020613624643610),(903,1787965337157812228),(904,139101979811997),(905,1823994134176776196),(906,1842008532686258180),(907,959366236768223379),(908,15385147558010427047996),(909,3514653),(911,31133234447846165530722324),(912,14352044320389790793794),(914,9924825742699498405954),(915,1585381974309847132),(916,3547409),(917,14499618272979467206722),(919,314467298934492069413020835869),(920,109964115378206),(921,3350811),(922,250091696365813772688004620293),(923,8449626707038980866180),(924,3547421),(925,3383583),(927,3514655),(928,3547423),(929,3219749),(930,9150598440303138168919),(932,3350821),(933,14942340130748496445506),(934,108202919607636520111628361),(935,1819512527466643500),(936,1842030525603495980),(939,227799103071384261606796066828),(941,389300641935207681905832873525591345864708),(945,126035128804232467466305562),(946,1121518367436087446),(947,1153060607593193645),(948,8117378109642684268596),(950,29319919473864323361112112),(951,3547457),(952,3252551),(953,623989487689483388551901184133),(954,77078319199902630703136940),(955,2576128491667288936085707345477676),(956,77380661402821424720396447),(958,3449161),(959,3481929),(960,3514697),(961,139103590695075),(962,6641507992001781465140),(963,14610298737421724516418),(964,17114800344),(965,1026900988382969956),(966,900800198816596040),(967,954843394345042004),(968,1040453574143418569),(970,103070297635643467133165598),(971,139648648069136),(973,3514709),(975,314473646274736963223181312038),(977,37783396443444095414935572),(979,15237506058024618074182),(981,864771401797632064),(982,1134987379439861884),(983,12618036865013211799574),(984,1143994578694602878),(988,63475173286816934754680979),(989,963850593599782998),(991,1035908187637710950),(992,1008886589873487968),(994,126034501659974905484714052),(995,3449189),(996,3481957),(999,3383655),(1001,3449191),(1002,3481959),(1004,1643872141999194156),(1008,107598235323379625314820132),(1011,1040442026183917703),(1012,1860053722890649650),(1013,810728206269186100),(1014,657604719426961424),(1015,9445872496856035664072),(1018,4612231011163079073852),(1019,9335065929974743187604),(1020,1008893737839919200),(1023,4464575988282216226838),(1024,77078356066362584630313108),(1026,309521885785499995704404811836),(1027,76472860084835697019748486),(1031,15237582613719651172374),(1032,9445746397716005167305),(1038,1031430430090764457),(1039,1117012568181407864),(1040,1153052362329686097),(1043,1013428676904648840),(1048,7121258459652959666300),(1053,140204712976574),(1054,126456790040606),(1055,864778549764063296),(1058,564565947841447420655591022724),(1059,76170776109298042581254292),(1067,6442696732),(1071,99515802632276),(1072,711649014467035166),(1073,16711999681),(1076,125908377215123),(1077,83021986971678),(1085,141304223498304),(1089,17114800359),(1091,1148541614803321039),(1093,13208413748962578186278),(1095,1148554809681100897),(1096,1153052361860325581),(1097,140204712960220),(1098,1148541615004549255),(1099,9445872495206566863053),(1103,1031442526463713481),(1105,9408969986663605567636),(1107,7969952817076222886035),(1108,89618654216292),(1109,1878069770868924493),(1110,1134994527406293116),(1111,1148556458747240655),(1112,569520123673129509918369030164),(1114,8523422693281852891271),(1115,66498890031610684440100996),(1117,77078171553884201188122744),(1119,9408978994413287415970),(1123,140754200477909),(1124,1148555359436914878),(1131,4685909891720541347860),(1132,631423777164660392066855305378),(1138,1031423831812767891),(1146,1540278906820018195),(1151,8486403092793753395252),(1159,1153061709118496958),(1163,77380439965325850861543593),(1164,1153061708178972848),(1165,126035018141776923609833493),(1166,633902378470275642222282490014),(1167,972891882211803305),(1168,959366238378991749),(1170,9371972920119112179817),(1171,9335065929974877429893),(1172,8412616104406569263134),(1173,123615801299341883471872004),(1174,8412670170691841892436),(1175,120960709206197),(1176,810733703222796349),(1178,1116972980930379896),(1180,9445746397716005191887),(1181,136903493329060),(1182,626466576952123676612821041328),(1189,140203236565158),(1198,1157564204535513140),(1206,1153060608197492932),(1213,9445795929614452129967),(1219,1148524020670759074),(1224,9445868003702573760684),(1229,869298644079460514),(1231,9445868003702574022860),(1233,77380661335267430309839007),(1237,12618036868861838114889),(1238,6936791018916199809172),(1239,1720444885033271358),(1240,1720444885033271327),(1241,135804250194101),(1242,69219342056131922356371588),(1243,1139516821281816738),(1244,1720444882952806462),(1245,3416421),(1246,15385052987366054699085),(1247,9408812373322977894598),(1248,3383639),(1249,1720444885033295903),(1250,3416445),(1251,1715924790651093072),(1252,139103724937380),(1253,4612235516962065334364),(1254,4612235513113774637133),(1255,77078356052851233844904095),(1256,1153061708313116883),(1257,68916741666347340694462600),(1258,1540282755446104086),(1259,77380587570808037050065044),(1260,1153061709319864540),(1261,12544348973408069525524),(1262,9408839395470833500310),(1263,1148536666665402527),(1264,554644290319050844056945598517),(1265,3383679),(1266,4686035996358868475964),(1267,38388006873161902521286687),(1268,4686035998007800537161),(1269,1153051260939149481),(1271,7969952822025367224453),(1272,959382182841196677),(1273,1067452076055625780),(1274,1067469668241670228),(1275,1116979577060253719),(1277,136903760969800),(1278,119305065365576),(1279,136903761068104),(1280,119305065463880),(1281,977380080823631924),(1282,25703686248),(1283,1148557007965921468),(1284,990910679573217461),(1285,23386847579159557009573368488468299999041678770198),(1286,6678505073937625620628),(1287,999917878962077855),(1288,3121473),(1289,981897982156251301),(1290,12952797214),(1291,12618036868861838041110),(1292,140204712886460),(1293,1148557007965921461),(1294,7969952816526467080339),(1295,3137889),(1296,4685968444013859700798),(1297,1544781406935744532),(1298,139654687866976),(1299,206716307021897),(1300,1139514621721690274),(1301,1873550777609060432),(1302,1720444885033402462),(1303,119303454769224),(1304,136901278285876),(1305,136352327729205),(1306,139103590326441),(1307,8191327264457542975623),(1308,2941271),(1309,3416405),(1310,1121515066551681076),(1311,1855536379099578448),(1312,139103590695108),(1313,977386677893398592),(1314,1544788004811014224),(1315,1535780805421899793),(1316,9076838540038265970854),(1317,3514721),(1318,3449173),(1319,1153060607123431581),(1320,115465033918161135642271766),(1321,17114800321),(1322,8302007727800893153481),(1323,105565196853300),(1324,1153061709319864508),(1325,348491517940623086223848806584104620990486),(1326,8412530547011919970436),(1327,1720444884831944769),(1328,1720444885033271361),(1329,136904231075936),(1330,12952256540),(1331,81919253839900),(1332,1139547607002824756),(1333,135802303979668),(1334,869296994543542434),(1335,977380083239551028),(1336,7822288786995836600404),(1337,8117540287063462060180),(1338,136905774579798),(1339,54708505568571483967103049),(1340,900801844728102964),(1341,1116974629257904180),(1342,1153060608197492924),(1343,69521204585161854402232454),(1344,1143996227424780340),(1345,262470492037476332793191841836),(1346,123708548628649),(1347,9408979019702189138082),(1348,544992736026787920),(1349,12617949331),(1350,117110606307475),(1351,1153027620231151785),(1352,7933005284632488460420),(1353,5152341173534668555026307715653782),(1354,9445872513898734166197),(1355,118760477474949),(1356,125907840344228),(1357,999917878961823879),(1358,9445872513898734067869),(1359,77380587498732848208527522),(1360,1139529467276443805),(1361,9408956492908697215096),(1362,1153060607593390268),(1363,954862087519248519),(1364,119310501478486),(1365,119305065381960),(1366,5192923331761720157141988404863061),(1367,1121506820214472756),(1368,96768366002311),(1369,7859209291242790887558),(1370,139104798285981),(1371,3579082728199984545812),(1372,17114833145),(1373,98962489475124),(1374,123709285892160),(1375,116554675683392),(1376,117654187327552),(1377,106114214822024),(1378,8117540287063193264261),(1379,10536878144),(1380,1153052360450629801),(1381,11342733448),(1382,1153060607593250925),(1383,3449209),(1384,77078356052832540872138900),(1385,9371954918370355814558),(1386,2941285),(1387,1720444883154198590),(1388,9335052421375286984858),(1389,1540284404713824287),(1390,77380587521269540660576461),(1391,140204444418241),(1392,1040428282288341127),(1393,123708548612265),(1394,1153052360450875589),(1395,9335065932723052249140),(1396,1062975419631083653),(1397,115457101719126400442097726),(1398,1153060606787821737),(1399,115465033918152339079282710),(1400,4685909891720206073878),(1401,77380661366800326631866544),(1402,1153052358303129765),(1403,1153052358101770376),(1404,106114214838408),(1405,4686036011203080978492),(1406,14020097521897922011165),(1407,9076816019291618558130),(1408,16711999704),(1409,7969952819276588228756),(1410,38386604875566957466009631),(1411,140753461944496),(1412,7748766872050519959116362566647870),(1413,12544348967910376710164),(1414,1031448573777617060),(1415,9076816018191502762162),(1416,136905708183753),(1417,274854729019115366590001463342),(1418,3449175),(1420,59543433975688664711766024),(1421,1108012515215138985),(1422,9445881522749001547998),(1423,262468981064678267941168398340),(1424,1153060604975915181),(1425,1067449880321269896),(1426,77380587633839737786450082),(1427,38388006895683748747452445),(1428,4612235510914550038588),(1429,4612235510914415722556),(1430,12618144956902162448454),(1431,1720563082667417631),(1432,1139531116677685405),(1433,8523409192380991725769),(1434,135805055565988),(1435,1589840495638200382),(1436,9482657902458339401864),(1437,564566552341255224669725327508),(1438,1724931989905834064),(1439,4686035998008136040479),(1440,3514711),(1441,309517654471344368206515503124),(1442,1144001726661034110),(1443,38388006895682650913644604),(1444,4685909894469455069254),(1445,3579091739247999860806),(1446,4686035998007800537158),(1447,1711437685778645084),(1448,9335160511064878760114),(1449,12544222866021097578525),(1450,17181909223),(1451,1711437685778513980),(1452,436899747228958751),(1453,8412616123095850721344),(1454,1540282755446382662),(1455,9445804942310728138925),(1456,140753461969069),(1457,140754200223957),(1458,116561118134325),(1459,9408947485158948569250),(1460,1148555905367113890),(1461,140753461706861),(1462,12544240884268099321929),(1464,126455716831366),(1465,114860497212360430753120276),(1466,38386973855493776128655380),(1467,1153027620096827559),(1468,1035920834034729094),(1469,1153061159294713958),(1470,8412697195593711812805),(1471,8412616116498780954676),(1472,12986944728738600427593),(1473,130855843790957),(1474,7859128224801036189853),(1475,6641476438213530296372),(1476,3547447),(1477,2150128559605231334346751075393563),(1478,1040433780048076967),(1479,125909249466541),(1480,74959230559260181256659029),(1481,38388006841633956350369812),(1482,9150346249170507038840),(1483,1711436584052219964),(1484,136352394838112),(1485,1157563659410440256),(1486,99517749108884),(1487,16980582646),(1489,16980582631),(1490,136352394838044),(1491,12544222866021097775172),(1492,1585320401457291293),(1493,9408947493956786569375),(1494,76169411045732989051043988),(1495,9445881522749001547966),(1496,12618144956902162473030),(1497,1031448573777313925),(1498,16711999713),(1499,3579091736498750930966),(1500,3579060207452397232150),(1501,3121509),(1502,2089209),(1503,9408947493956987871391),(1504,1121531559226081332),(1506,16712122581),(1507,2040023),(1508,16711999703),(1509,1139547610896007344),(1510,16712122569),(1511,138551351017525),(1512,17181909193),(1513,954849988260298775),(1515,1585320401322975249),(1516,4612235510914549719069),(1517,841868142865338991989878308928),(1518,16711999701),(1519,1157564758922084405),(1520,16711999689),(1521,1148557006153883817),(1523,1022438075987951764),(1524,3468402264857574031380),(1525,1148544911525945506),(1526,103366241173525),(1527,77380661420849020926410911),(1528,257522661627167870579594543126),(1529,1026924081684324520),(1530,314470321470415540720478142508),(1531,1035945575865442471),(1532,1720444885033213983),(1534,389300641935232441916208542080267184160785),(1535,28413151353713248545513494),(1536,2535603290470878943056945564057636),(1538,9445872497404247711892),(1539,841876607301413200737071677508),(1540,4464580491881843671062),(1541,8412616116501197168692),(1542,140754199298144),(1544,4686036011203080994878),(1545,4464580493531446583313),(1546,1153060609606852796),(1547,572025877991956511),(1548,841874186793267153695102640210),(1549,29319919505400515264749590),(1550,972894631594852533),(1551,792729753027379335),(1552,77380661366797577248817318),(1554,124807187701924),(1556,124806717800596),(1557,118211795779765),(1558,77380661420849018577494191),(1559,1153052361591693488),(1560,3166850113202627131669033295454382120826470417),(1561,1148548762367180966),(1562,8302021240249378193558),(1563,9408852906269715513494),(1564,1040457422433992870),(1565,9298023808193663434908),(1566,37783396443450691880722449),(1567,633902378359595177778682806431),(1568,9408852906269715611798),(1569,1148557007496159389),(1570,117658348609669),(1571,38388006850642804872568861),(1572,38388006850631809420886047),(1573,4686036011203080937503),(1574,13208332683068834390054),(1575,38388006850641155605127190),(1576,9445872497403912102053),(1578,4686022487209388245054),(1579,1013428676904665224),(1580,314470019275912684102266372134),(1581,65894390187793823386845316),(1583,1108016365720871110),(1584,7969952822021810364549),(1586,14093884498192089227295),(1588,9298059818841827450941),(1589,1134993975838171159),(1590,1130533264211607716),(1591,77380587633858430155210914),(1593,16711950537),(1594,1040442026653720711),(1595,9298185943824139755625),(1596,633902377658542324192136994978),(1598,31435650392705809278074888),(1599,1032498818955718821412696924228),(1601,1585320401255964703),(1602,17181958393),(1603,4686035998008270356542),(1604,572010485097603134),(1605,1531277205727518788),(1606,1585336894333083677),(1607,68916741616796748334940308),(1608,38386973864503724162400276),(1609,77078171589914098054824056),(1610,1153060607593251003),(1612,9445872513899875115196),(1613,9408812373322977894601),(1614,9335025395928628043977),(1615,8117540287063797440645),(1616,981897982156210240),(1618,8781690619463803961513),(1619,193520556818509),(1620,1153061707239112879),(1621,14130629332913430413334),(1622,990910129817329812),(1623,7969961827575153287318),(1625,12952797212),(1626,129757876101316),(1627,1720444884831576111),(1628,119859452272786),(1629,1148557009039663292),(1630,37480722203628425615786028),(1631,1148557009711120606),(1632,1148557008100319422),(1633,1139542110049312935),(1634,8265145769249180598430),(1635,13208337187768912502791),(1636,9445881522749001441487),(1637,1153061707843240112),(1638,13134568226422474448964),(1639,118209647952019),(1640,869287647956467848),(1641,210015244607582),(1642,981897982156111924),(1643,141295700901952),(1644,9076870067985376272585),(1645,1148544913740849353),(1646,981901280825409620),(1647,108312969494662),(1648,9335119979764321132676),(1649,119311306784854),(1650,1144031963700273247),(1651,106114214838407),(1652,1603340298196131908),(1653,16980582615),(1654,136903760986196),(1655,1153061709319471277),(1656,37480722203628425615786021),(1657,139650057355385),(1658,1837529677708247086),(1659,140204712566957),(1660,981902380337037398),(1661,1157562007659970644),(1662,9408947493957323702462),(1663,12544348975607361216585),(1664,9335169515514481582200),(1666,123151745286172),(1667,4538335942979625869334),(1668,12987079838375413538833),(1669,1153027620096835647),(1670,8523368657784785150088),(1671,1117012568382709880),(1672,68916741670855888258367620),(1673,9371954918371362455710),(1674,1153060608197230779),(1675,7708157486397782161131526119137362),(1676,262463237744553761983627837444),(1677,1652857348336697348),(1678,98964167098398),(1679,12101951378659562012680),(1680,4686035998008270356540),(1681,4686035998008135876639),(1682,144294679032498808326202026140991415001134),(1686,9445881514501657575622),(1687,1121517267924459668),(1688,1860056473481756734),(1689,1585335794821480533),(1692,12617949347),(1693,7822068058931142991945),(1694,7859209280796557983878),(1695,138000857333908),(1696,272378244514564324466885181462),(1697,69823657410009289765077124),(1699,110512731136164),(1700,968391031363379333),(1701,564565947730730927420475506820),(1702,68916741666347340694356100),(1703,972891882211819653),(1704,68916741666351189388239046),(1706,3579091739247865643028),(1707,12148039828),(1709,4686022494356415168604),(1710,127005338443912),(1711,9445881521099733713071),(1712,1153061709319676109),(1713,1153061707238989983),(1715,1589840495839526974),(1716,103366241058949),(1717,77380587620352029118341288),(1718,37782510954696409709248534),(1721,15385039471619370270793),(1722,1067478469435760772),(1724,13208337187768711651407),(1725,1765480330611507246),(1726,1148547662855405744),(1727,1585320400517718047),(1728,1148548762367180998),(1729,1711498158918041660),(1730,1148538315999994054),(1731,881501563393400308432514744324),(1732,23690420328),(1733,544992736026804316),(1734,1076486768202145926),(1735,17181909207),(1736,616563660990074482535658275016),(1738,207264452165724),(1739,1153027620231151791),(1740,102266461036706),(1741,16711876801),(1742,16980582625),(1745,9298059812248247607377),(1746,1139547611433017559),(1748,1139548160517742812),(1749,1139548160047980764),(1750,206716307038281),(1751,9335065929974743072916),(1752,1153060609606852828),(1753,16711950551),(1754,12544240884268099248148),(1755,63140865368410444705342629295335899156),(1758,4612122919274464043068),(1759,2040033),(1760,140203236311206),(1761,1153047412648550576),(1762,15237479035876493942854),(1763,3579091739248268337174),(1764,563003285842878486),(1765,3579091739247999860758),(1766,4686035998008270037021),(1767,990910679573217413),(1768,16711868609),(1769,1319590975911280644),(1770,4686035998005518393373),(1772,887312492832915590),(1774,3579091739247999885334),(1775,66498779337639292866560134),(1776,4686036004055785652309),(1777,139104933036248),(1778,15237582629113283928146),(1779,7785431311700773118084),(1780,3579082729299630088214),(1781,139103590695076),(1782,1121515067089002644),(1783,4990042280206309504225034221305990),(1784,16711876823),(1785,140753327743152),(1786,4464580493531580899357),(1787,1139528917520589001),(1788,1540282755446382623),(1789,8449581680390569533588),(1790,1035937876733272169),(1791,887308094182588581),(1792,38386973832974678278848541),(1793,1148544913740783817),(1794,1031427680908943508),(1795,12987079838376353505309),(1796,1153061709118496990),(1797,140202162692255),(1798,1071983720075550921),(1799,77078356052853982623973535),(1800,1153061706232479903),(1801,96218610172040),(1802,9076770979996205965462),(1804,119859720708242),(1805,31435650392701960651415560),(1806,8523368657784919343254),(1807,4686036005155297280085),(1808,1139540462862344349),(1810,77380661308244735987212496),(1811,972888031773245588),(1812,206716307038309),(1814,14093884489946423287870),(1815,1153051260871901359),(1816,5152341173534742346508954449985686),(1817,136905774579814),(1818,193528878342238),(1819,9445804952206936891567),(1820,1013428677844263047),(1821,127008962543780),(1822,1139534415481462938),(1823,15385147560759206117436),(1824,98964167458868),(1825,1153061706366836926),(1826,1008926177124515936),(1827,1071983719337238694),(1828,9076798003793396162695),(1829,106114952101918),(1830,96218609942663),(1831,16980582616),(1832,16980582601),(1833,16711753921),(1834,1121517267924459677),(1835,1585320401457192977),(1836,1153060608801349833),(1837,262470492037476332790507159556),(1838,31133566520765789206003734),(1839,4612235510914549817373),(1840,4990042282019735149658621567631494),(1841,1540340480276619286),(1842,1585336894333091871),(1843,8707894637619850805385),(1844,1121513419298078901),(1847,107598235323386772274618404),(1848,9445872502354197684400),(1849,972894627567829125),(1850,633901773380077451713015414940),(1851,96768366002309),(1852,1139537714687156393),(1854,116010624778388),(1857,1139536614974202025),(1858,4503229787095005882048728666259588),(1859,1031442526463664276),(1860,1040455773166313607),(1862,1648378493358686271),(1863,120960574890117),(1864,126455515504791),(1865,963883583378350217),(1866,105565196853312),(1867,7221330131960935307972906540466221),(1870,13134550211474074664996),(1871,106114214838436),(1872,519972560685230346670207241320874834755615),(1873,4464580493530976878621),(1874,1035945575865442455),(1875,12953395363),(1876,117110941851817),(1878,954875284611965077),(1879,7859209280796557885572),(1880,1153061707842977901),(1881,972895731307405448),(1882,21104030009139818081447655068085469228),(1883,77076142303931557990924340),(1884,1315079681447600149),(1885,1711437685778645052),(1886,314474552969101674194794111049),(1887,124826276812127629019258942),(1888,623989487689483388551901577412),(1889,309521886043794948981476966473),(1890,76169411023214990914322596),(1891,12544240880419607224340),(1892,54708505568571484302647369),(1893,12618144960200965808201),(1894,14647106653327127003140),(1895,1585320400853270605),(1896,11812544675),(1897,968384432145875092),(1900,9408699767386824523935),(1901,633902378470167539337812926622),(1902,77380587570808034231074973),(1903,138551351017593),(1904,123707138711604),(1905,86315957993500),(1906,1012737713966424133435226759174),(1907,136354542321694),(1908,123158188204128),(1909,1040457421158785193),(1912,141302344679488),(1913,9408843892471847182400),(1914,77380661434337276867190946),(1915,77078245219249010892857498),(1916,869264553514098775),(1917,52782397128727),(1920,8449478080004202184840),(1921,8301926651459975839808),(1922,8301917644260721098816),(1924,109955995140124),(1925,99135754550044025355288644),(1926,1139536614974136489),(1929,1116980128896811128),(1931,1108012517094187174),(1932,136349978918942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721147 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd362ed8e511201 0xd344848e510995 0x242c32b800508ce 0x165cf82730cda) (w 0x37fc1b282dd0675 0x17ec2d585ad006e 0x13cc42c42738b22 0xb2c38188da869b)) (q (w 0xa5c31e4373800a 0x150e5f586191076 0x216422784f30139 0x94204ecb9902fe) (w 0x1404e45c180f2 0xcee19d8364813b 0x10e43224365836e 0x1a5412a83571426))) (q (q (w 0x2722f2c5ad0b56 0x29b40f045e7853a 0x19742f245f79596 0x17962fd8c151a2a) (w 0x193e442854311bd 0x1a3644c80791595 0xdf2313c6270b9d 0x1b2c6448c07081a)) (q (w 0x1040518a3b13c6 0x2d246aa87b50f66 0x113c2998dcb0aee 0xdf62798b588147) (w 0x5fc43288411576 0x6a36dc44f02ea 0x32c088810f05e6 0x13cc6028f0901b2)))) (q (q (q (w 0xbce23380a309c2 0x99c3e080cb0505 0x35740f1831d035a 0xbcc4a1807918ea) (w 0xbb40c4817502fe 0x179c03086db0662 0x39e40e682590d86 0xbce0e685e70db6)) (q (w 0x2e3447380790bed 0xbcc16e82cf05b6 0x28a179c5e7039a 0x25dc27982591a16) (w 0xb6c42988d50312 0x18417988f102fe 0x193c46a42f38bce 0x2fa41338bec8c9f))) (q (q (w 0x14d427980f303fa 0x1e44c082511aba 0x23ec42e88810312 0x5d42a1817f12a2) (w 0x265c5f188f08db7 0x1d8603c81e08e3b 0xb6c5368b8d11ce 0x1c7436d82dd059e)) (q (w 0x179c179864f0d1a 0x16ac16d836485e7 0x16442fd82730b5a 0x16aa139cdfd11a6) (w 0x37ac2fd81b10676 0x13cc051433b8b22 0xcc44ba885105da 0xcec477818902fe))))) (q (q (q (q (w 0xa74030846704b2 0x150c19d89248147 0x28e23380a31152 0x6141fa84190895) (w 0x29f4322863d0312 0x28c4c182590bf6 0x119c1ce85df04e6 0x105455883968147)) (q (w 0x26dc30e8643194a 0xb745c682591da2 0x23c219dc481059e 0xb6c19d8365853a) (w 0xe742ef82730146 0x2741b9846705e6 0xd7c0d88e3a8147 0x28e37d80a284e7))) (q (q (w 0x26840c482d512f1 0x5d443c85e30a86 0x28c4c7844f1166 0x179446940a38df6) (w 0x21d216ac8cb110a 0x1912179c86d0bca 0x17ec53e8e7507ea 0x21441be89748677)) (q (w 0x5fc0c482f30676 0x5d4227846704b2 0x176437d82d50d1a 0xb56051809d0596) (w 0xcee2fb82350c79 0xdce0a580811861 0x1e44db8a6d0675 0x239c44488c313e6)))) (q (q (q (w 0xb6c16786a10bce 0x27416585d905aa 0x262216ac6fb0146 0x1774165433b946a) (w 0x28c16a809d06fb 0x3c00a878c813b 0x3a9c44240a38032 0x18f430e89b685ab)) (q (w 0x17de68a82548bcf 0x244228fc1af0a3d 0x193e002809d1d2a 0x189a0d9c3830365) (w 0xe0e33881fd171a 0x18cc54f858f077d 0xe2c0e48c750ba2 0x26b406c80cb0f56))) (q (q (w 0x231444680791aba 0x193c2ec890b0b2a 0x244416585df1202 0x3572313c09d000a) (w 0x329432186db876a 0xb4c171861d0496 0x193c44686271452 0x242c2ef8901118a)) (q (w 0x1448882cb0bb2 0xedc0ee4627813a 0x240431e86451986 0x28a416985dd0496) (w 0x19742c88c151216 0x23140d7864b0b5a 0x223431389090bf6 0x1404e89110596)))))) (q (q (q (q (q (w 0x223430441dd8c9e 0x18c43d54627918a 0x35744d680d90196 0x242c462888d00f2) (w 0x244416589090bb2 0x329436d863e8c63 0x1acc171861d0496 0x242c3188a2905a6)) (q (w 0xb2c44689090bb2 0x231432780051222 0x189c04e890103ba 0x77604e864f1202) (w 0x17744848e791215 0x244416581dd0bbe 0x274462864f000a 0x27630181fc800b))) (q (q (w 0x4ca0eec31103f9 0x8ac31e41338c36 0xc4476c42e3846a 0x192e10d8a828c63) (w 0x3692327c4a71665 0x19d466c46b38cde 0x1c7624f89268db7 0x3322414c1411dc5)) (q (w 0x1be40f346e38dc6 0x22162578a3683cf 0x1e0a44dc4a51d65 0x1be47384783833a) (w 0xce619c8b1e9167 0x1c22465c565139d 0x128c6c8470980c2 0xf6e35083da91a7)))) (q (q (q (w 0x3bd2094c2e10251 0x355c50648d58dc2 0x273e3778542924f 0x23624d6cd391359) (w 0x22cc49e48d98cb6 0x50e34481429167 0x49219bc3370bd9 0xb940674125897e)) (q (w 0xd9c1dc8e4c8bdb 0x99c0fe847907f6 0x2410b81bb1a72 0x199c23e85a91bbe) (w 0x146414186610d7e 0x24f617280e30512 0x23623a6c5db0e99 0x334c19b48d98336))) (q (q (w 0x2e7c32b84ca866f 0xc461888b248997 0x13842798a9d1091 0x27e646b884893db) (w 0x113c4ba8e0110a1 0x284e6e981a4941b 0x1af436086970139 0x10e43118642813b)) (q (w 0x29b614d8004946f 0x29be5368a6f1c9d 0x2a7655c8e5112a1 0xb9c728829313f1) (w 0x11b2173ca6f153a 0x176c23649f999d2 0x29be37989a116f6 0x142ed829b14d1))))) (q (q (q (q (w 0x3b1c3cc87c913f2 0x2a76002844f0696 0x119c265829b11dd 0xb9c54e839d000a) (w 0x29bc0024a9d839a 0x10dc089868294df 0x60c0d789170b0e 0x10de537898c8227)) (q (w 0x67c0918ba31161 0x18540f28cbd0b46 0x15cc277872b0fba 0x1b2c1b683a30c8e) (w 0x2cb456b8cd314be 0x278c1a586a10a66 0x28ec3da87990f92 0x18400282f70bb6))) (q (q (w 0x113c76387931382 0x7945d1897683cb 0xe7408984370bb6 0x1f244fc8ab908ce) (w 0x113c1a58ec70f32 0x2e8c4c141e5800a 0xdc41498a0c8b47 0x44c21b81e50b46)) (q (w 0x367455c8467073a 0x7960e682e7153a 0x187c0ca84090db1 0x1414d88f68527) (w 0x2b8a204c1e505cf 0x13f62278a8509fa 0xf0a2d1c1e511b5 0x1d1427e48b180ce)))) (q (q (q (w 0x393449a44fd934e 0xb9406f80cf135a 0x235c42c80d5019f 0x168c03c84fd12fa) (w 0x13f60f289a70812 0x278c0b78b2f10f9 0x235c3c988591382 0x236c51a89891d8e)) (q (w 0x13f44a68409089e 0x1d160f289a712fa 0x282a4fccac91359 0x28d44c4834b0b76) (w 0x1d140e685bb8df2 0x7944d384fd129a 0x3bdc59244fd8812 0xc4441d47459452))) (q (q (w 0xc4637086930dd2 0x24d42698e4d0e89 0x32c06c881f0cb6 0x172c1498e0f187e) (w 0x3cc43e8aa300f2 0x235467b86e10d26 0x2622149c8b911b6 0xc4451a89930bb6)) (q (w 0xc4645c80f310fa 0xa4a2e5cc9914b1 0x13f42048005063e 0x2b8a374c1e5129a) (w 0x2804303c60706a6 0x28d4045897d0b2e 0x119c24086e104e2 0x1ba44a688b91332))))))) (q (q (q (q (q (q (w 0x142d184fd0812 0x2ab452d459783ca 0x28d40f8898912fa 0x11b42cb86e10622) (w 0x102427e86930b46 0x7960f28999000a 0x49657183530249 0x260a204c6090c0d)) (q (w 0x15dc1b887b51ae6 0x120a27ec44f1696 0x2542189c5670626 0x176c47744839572) (w 0xa447384cb14d2 0x119c7288a6d11e6 0x1a419e4597839a 0x9ec472818306be))) (q (q (w 0xa2c7528d4c84f7 0x182408b858b035a 0x355c2618be100f2 0x2d244f18aea8b17) (w 0x27b44248e070f66 0x2e7c4a38655156a 0x14cc22786f31746 0x2524241802905ee)) (q (w 0x119c240858b1286 0x79405e81cd04de 0x13f2241c0050b2e 0x176c01444fd89e6) (w 0x215442988510b17 0x25d227ec53309fa 0x13f44bc8c0d0b16 0x1bcc5d18b9f156a)))) (q (q (q (w 0x119c1ce811304de 0x119c55c8113086e 0x120c1ce81cd0b2e 0xb9e17381139b3a) (w 0xa4c37082710115 0x9ec4be8005063e 0x44c4a688b91332 0x79405e81cd05ce)) (q (w 0x1c541a883368117 0x28ec4f180f508d2 0x1ed43d98b491b96 0x30c05f8e0709e6) (w 0x1e417b80cf10b2 0x262404589a70a66 0x79405e844f04f6 0x73400288b91266))) (q (q (w 0xb9c089894d12fa 0x9c651489ac8117 0x33c2f680df1729 0x1cbc42c40cf85ca) (w 0x113c51a8989019e 0x25f40e681e5017a 0x44c53688f70116 0x2ab452d833a819f)) (q (w 0x269c34986e10622 0x1c0c53688f7019e 0x44c4be8999039a 0x1024092408b8116) (w 0x22e44a681771402 0x269a067ca350ade 0x119c04580cf0b76 0x44c17381cd0902))))) (q (q (q (q (w 0x37c18881f081bf 0x119c24086f9019e 0x26640e68703000a 0x22e08982e70116) (w 0xe0a067c38b067d 0x137a06fcd9916be 0x17644cb4113826a 0x17644784125931a)) (q (w 0xa7c00241e591de 0x16e424240058116 0x9ee06a892683e3 0xa4e03c8d5d04e1) (w 0xb9e5148c9503f9 0xc462ef85d9128d 0xc444a285dd1305 0x230430c8c328623))) (q (q (w 0x329219bc199033a 0x7d430e8d5d1d26 0xe0e22e87b88677 0x982204c36b1a3d) (w 0x11fa21bc5070a2a 0x164458644838066 0x39dc10b81bc890b 0x145440f44fd83b6)) (q (w 0x8b40fe458b8a0e 0x16440d88bb28b2f 0x327432f8da88b47 0x6419e45bb8c02) (w 0xd8c1b083dd002a 0x641a0847c86c3 0xf7400a800f16fa 0x141c28a8cd486c7)))) (q (q (q (w 0x14f422a84868c0f 0x175c21280548c13 0x1b45ca43918722 0x1ba63a88cf4884b) (w 0x17ec1ad84db1bf5 0x1cbe0dd828689b7 0x1d16283845b08ed 0xa5e65d82970661)) (q (w 0x157c5038a870db1 0x38446b08261086e 0x20842ba4261861e 0x15a221bc4e10d6e) (w 0x1b6428386b715e6 0x6f40878e128ad3 0x15a44498dcf08f2 0x26dc09f86210cb2))) (q (q (w 0x96414b832505ba 0x208603c8af88f73 0x150e36183370a85 0x57a41dc34f1a35) (w 0x8f43a08089051a 0x397424581bf0f52 0x280c044c0f306e2 0x14d431085690ed2)) (q (w 0x23c44c3825503fa 0xb74167888910ca 0x15bc00286a105b6 0x230a11ec4810a86) (w 0x4ec00581bb1062 0x954210865b056a 0xa5c4c38259049a 0x1a4c60a84810d42)))))) (q (q (q (q (q (w 0x22220ddccbb0c06 0x6ec0cb81f31062 0x2f8c39741bb8d42 0x6ea0f9ccbb0c06) (w 0x7cc44441bb8ade 0x6ea0f9c19b001a 0x8f4503850708e6 0x1ee446141bb9886)) (q (w 0xa3616d8889047b 0x8f6240856f0479 0x108411e8be31ad5 0x141c3498c15130e) (w 0xa3465d8603140e 0xc8211ec4810ade 0x4c44481f317c6 0x15bc1468c15047a))) (q (q (w 0x6ee0dd86930902 0x23ec46f856f03a5 0x19645218a0883e7 0x12045d785690112) (w 0x23141258621000a 0x2264468a2910ce 0x17c430b883b0b39 0x56c4ec84130236)) (q (w 0x1f0c3a0843702be 0x37140e187a90f66 0xdc472e848b1a82 0x57e2c680f30a6a) (w 0x8c40af87611201 0x2314125808905da 0x14d447e856f0bb2 0x86c4338a4f1086)))) (q (q (q (w 0x22344708a290c42 0x15a412588c48113 0x18f20afc6210902 0xf5c2fd815f045a) (w 0x15bc35080891212 0x22344708a290c42 0x357403c833a8113 0x38244628ca50836)) (q (w 0x28a431080891216 0x33dc446848105a6 0x29aa044c8e10d26 0x3744fc415f81ba) (w 0x23140af8b1d082e 0x28642838ca10c3e 0x2260448d6111c2 0x33540fe855f1ac5))) (q (q (w 0xb6c16e82cf1112 0x9820afc30f1c22 0x141c66a83dd17c6 0x3584708815f140e) (w 0x69c140415f861e 0x13ac1838661045b 0x8f616d8259151e 0x9860f581ef0639)) (q (w 0x4fe16e8987027d 0xd82146c4bb1c9d 0xa5e6d8896d0d2a 0x11fa187c6951b61) (w 0x9544bd432187f6 0x3822167c2cf136e 0x159c6b143d78a9e 0x104e14e88ec87f7))))) (q (q (q (q (w 0x26aa04ec9b70139 0x10e41e1442188aa 0x366471781fc886f 0x17ec32e86971e1a) (w 0x66c16d828088e7 0x18041b144eb832e 0x3aba1b1c7ef13ae 0x24522a1c801112a)) (q (w 0x3741b145678536 0xcfa1b1c50f096a 0x116c23c80cd014a 0x2a14747856d037a) (w 0xd9a2b4c4b302ee 0x3746d786671242 0x1cbe28784b509ba 0x260214bc473052d))) (q (q (w 0x19ac46344738cd6 0x1da61ee83408ec3 0x6ea3b3c76705cd 0xfec0ee415f82be) (w 0x13dc2be41bb9c22 0x12e445841dd885a 0x15dc1768b3687f7 0x93c0fe47b98662)) (q (w 0x88611082de849f 0x27216fce8d0d89 0x10a427086430c3a 0x20c637d857b0aee) (w 0x7ce37d815f03e5 0x20ee0cc88211131 0x27aa044c0891229 0xd6c48f48558df6)))) (q (q (q (w 0x17ec42a89011486 0xd6c25c891e9127 0x335c0f98088912b 0x19e43f889e3165e) (w 0xa7c14e86a102ae 0x7ce0e98e4a8113 0x7cc43381731049 0x23160e989089163)) (q (w 0x2242bd84331161 0x1fc43fd89c11496 0x15bc14e829f0cf2 0x20fc08b48b1839a) (w 0x238403c8e8f01ba 0x7cc4808a4310ce 0x292c2bb84e10112 0x143f887fb1382))) (q (q (w 0xa7445881cd0ade 0x74c4804089853e 0x22433c483f91ce 0x22c625c8e268113) (w 0x2b42463c0e91811 0x238448a886701ba 0x15bc14e81f3111a 0x14d42998529039a)) (q (w 0x1d344c740898112 0x8946bd48d58bc6 0x23543a68c4d0e56 0x22614f808891fb) (w 0x1c8c003845711e9 0xe9c1d6802300b6 0x1e03083710952 0x57a011c6fb0479)))))))) (q (q (q (q (q (q (q (w 0x16e37086c3053a 0x2bc40f284291125 0x1418180f3053a 0x2242ee85b5039a) (w 0x1e41718af882bf 0xbcc43685fb136e 0x7340ba815f10ea 0x1bec04485dd0bb2)) (q (w 0x73404485dd0d1a 0x520afc05b19e6 0x10e422087ab0e8a 0x224c434835b01b6) (w 0x290c484890109b6 0x17640e6800502be 0x7ca0afc0890bba 0x7342b78b2f053a))) (q (q (w 0x1ecc4e089e319e6 0x5d467283651062 0x73424082591da2 0xd6c06783c083e7) (w 0x168c25c807910d2 0x57c02d81f2819f 0x57e2ef890880b7 0x16aa02dc05b1d29)) (q (w 0x33a0f9c3f707e6 0x16a067c485032e 0x28d4462405b853e 0x7342b7829f05e7) (w 0xd9602d80890bb2 0xa4a1d6c1d31215 0xeb441f80dd0d1a 0x7342b782f30bbe)))) (q (q (q (w 0xd9402d826f0112 0x1764484405b853e 0x177c48040899216 0xa7460542939212) (w 0x242c2ee890085e7 0x541a185aa86cb 0x106400c8361001e 0x215431e87ef112e)) (q (w 0xeb62fd82590df6 0x115e47885dd11cd 0x116c1fd83850ad9 0x13740bb88071002) (w 0x204422384b301ba 0x16ea1fdc6f90a1e 0xeea242c4b30a1e 0x104a254c3c50092))) (q (q (w 0x104e02d890703a6 0x136e3a783790e25 0xd8a209c4130399 0x21ec74a872f0796) (w 0x15a21b1c18900b6 0xfec576841b0a86 0x12144088a851d1e 0x12d44468363088e)) (q (w 0x21ec28784810312 0xd8e20981cd00b6 0xd8a1fdc4eb1111 0x11040074363853e) (w 0xa5c6d544138872 0xa5e37c87830a1e 0xa7447681d31dd1 0xd8c14b805b039a))))) (q (q (q (q (w 0x14c1cb405b839a 0xb9a14bc5cd0b9e 0x1d9a173ca2918a2 0x1f021b1c1f903ea) (w 0xf7c3c3448580ca 0x1bcc26044eb8e1e 0x1a4417e86c88983 0x15a60378e728a87)) (q (w 0x317a2b6c34b19d1 0x353c19e45bb8c36 0xcc415a82548d1b 0x20e1f780828e47) (w 0xc0618081c10f3d 0x1aaa1f7c5471bf1 0x2e444d246ab96d6 0x53c09c408b8116))) (q (q (w 0x5860b080b10556 0x111c3f7472f8d7a 0x1a9e28286a68e8b 0xe620a7c14f0d79) (w 0x58409c84950022 0xe9a0b0c6bd0556 0x1e0414f890116b6 0xd8c17986790ff6)) (q (w 0x124c058836b0272 0x38f40b086750666 0x6240bb842908be 0xf542c48dab0302) (w 0x2c635385050d2a 0x2c4179c29f1209 0x38f2058c0050312 0x53e2828695029e)))) (q (q (q (w 0x58433a872f0665 0x5dc282869507aa 0x25ba0a7c14f1c7a 0x2c4002814f0d0a) (w 0x2c62828589088e 0x240a0b0cdbf12dd 0x6243a28363853e 0x1a9e05885050b12)) (q (w 0x1fdc26f82ab0299 0x536282869508b6 0x2c5440b89b90919 0xdc40ad873d0e7e) (w 0x464181854701e6 0x19b426f896312b2 0x257c33e86590cd6 0x5344378953127e))) (q (q (w 0x1a540a786a70d7a 0x111c05881770a0a 0x1b02058c5050b12 0x23aa0a6c60305ba) (w 0x1e3a0a7c8e9000a 0x33320adc05b000a 0x316c18b467d8696 0x5400c800f067a)) (q (w 0x1466e46a7894e 0x198c2eb46c199f2 0x2c2397c6750926 0x7640e640b18a9a) (w 0x48632a81208e7b 0x1a40e647458d72 0x126426a856a8ecf 0xe346c044d5892a)))))) (q (q (q (q (q (w 0xae43bb46258c4a 0x108c04b47778582 0x19e44fe416b82d6 0x17bc029894a8f3f) (w 0x4c609882e88fef 0x200632d86670925 0xa0a403c2cb1209 0x9bc15b82c314ce)) (q (w 0x121603684849063 0x20fe002805b12a9 0x18fa43dc99b1359 0x223c4d448938c16) (w 0x6640ce85d2911f 0x174e4508675070e 0x225e2b0855b19a9 0x12bc1dd825d0d19))) (q (q (w 0x9761c3867501c2 0x1a36475805b029d 0x65c0cd81ed1d89 0xa6c44481ed83f2) (w 0x3400b87ab0d42 0x33ac45e41f98026 0x1442f41f983f2 0x4c0cd828503da)) (q (w 0x66e0fc88a1032e 0x1fac0f6c29b0f55 0x3400980170336 0xd841b3419b9172) (w 0x231614f87aa83f3 0x5e00b8013001a 0x66a47ac3e71e15 0xdbc1d34017802e)))) (q (q (q (w 0xd9a1b7cd790337 0x1b8460a4945824e 0x65c586494b8d26 0xa7449a419d833a) (w 0x263e16a801692db 0x1e8a4ecca051459 0xf723d1c4ff0fea 0x16724f5c50d0a06)) (q (w 0x27b632684e1159a 0x155625580fd0aa9 0x11ea1cfc39f0b39 0x12ec76049f98946) (w 0x1a6c06f8d80940b 0x382430c865d0d32 0x36c23d40df8dda 0x282e06e8282940f))) (q (q (w 0x1eea506c4ff14ed 0x26a2527c06500da 0x297e0028a5b89e2 0x28ec4dd87e108d1) (w 0x1dc0fa8e908fc3 0x5545a282e90316 0xd9c4588ea90b0a 0x29ac5048e69024e)) (q (w 0x2c0415986830cb2 0x251473440778976 0x69c03b41f58976 0xa3446f81af035a) (w 0x269c47d89631502 0x10b427a857c80ef 0x16ee1c685ba928b 0xcca241c0370905))))) (q (q (q (q (w 0x1c041594a698aba 0x269c14d891514db 0x14c42158bb694df 0x27e622c89f89503) (w 0x1de4b18a6f00ed 0x386c41b4a6f853e 0x133420d8360906f 0x19d422c8d430932)) (q (w 0x145c284800e8837 0x6240e98cf2950f 0x29bc48a807712c6 0x18a465a407791be) (w 0xe1c18b46299392 0x281e1ae8a06862f 0x11e2537c50908f1 0x332a54ec45d01a6))) (q (q (w 0x3e424c4a9f8dda 0xf2c1ea8522955b 0x2ae62998d209563 0x2b2662d8381001d) (w 0x133420b83f519a9 0x2b360f581bc9597 0x138427c8a6708f1 0x24c44f24ae388ce)) (q (w 0x279603681cc9263 0x2bae07f80f90fd5 0x2382576c0791185 0x8e40fe4af182ea) (w 0x2c3607e886495e7 0x53a58bca4b0f95 0x53e47c8481051a 0x53c475866f1781)))) (q (q (q (w 0x146c3008744829f 0x2cc424a856319aa 0x10ec2228cd48a37 0x190c10c8af28ac7) (w 0xc2a3a2c2a90c8a 0x20243e787c7073e 0x23a21cfc58d1006 0x19bc47589e90566)) (q (w 0x53c6df88ed0cfe 0x742579c8f70e02 0x2bcc5184b1f808e 0x14a45944af391ee) (w 0x2cc672988e6965b 0x2cce278844f1aa9 0x2bce47b8af31661 0x370a598c6871651))) (q (q (w 0x26dc2fb4b378882 0x9ac05d424d849a 0x125c26b86688bef 0x19a2055c0ab015e) (w 0x11ec268841b0166 0x19d422c80ab08f2 0x19d42dd40ab8b22 0x106e2fe8cb4815f)) (q (w 0x2ac0578cd506c2 0x230c74485a30fd6 0x2ae44484570b22 0x1c403487850929) (w 0x1a61dd83c11596 0x6c4574863703c5 0xed466a886907b2 0xe2444f88890882))))))) (q (q (q (q (q (q (w 0xd6c74380b900d2 0x1a605588c3112a 0x2baa055c0791a19 0x2ac56583619d1e) (w 0x79446187910992 0x129422c80691816 0x2ae44b89dc80d3 0xed66c28e490731)) (q (w 0x124a26bcc3d1045 0x317a2d1c459094a 0x16ee22b8c0b0cea 0x17f627084291511) (w 0x23b420a84390b76 0x16ee34684191dc2 0x16ec57385fd11d9 0xe1c0d881e48c6f))) (q (q (w 0x12bc24b849315d6 0x7442fd82e28363 0x2a6c0d8867503ca 0x96403c882103c6) (w 0x1a3437d84af1186 0x33542678acb14ae 0x6c631b85bb07ea 0x302c2fd86291185)) (q (w 0x18dc0d882e388ae 0x6c62dd860707ea 0xe5a267c16f10c9 0x302c2ddc5ef0fee) (w 0x5fc470462988ae 0x6c42908637853e 0x140c2b147858b06 0x5c443245638f0a)))) (q (q (q (w 0x23ec14f8b3f11c2 0x335429184150bde 0x23e41fa84e10852 0x115c2b188ed0362) (w 0x5e443247f79816 0x1b2414f830311c2 0x14cc2b987b313c6 0x18a422588fb0d12)) (q (w 0x138421487f707aa 0x23b40d888f907ea 0x1e1403488eb0ac6 0xf040668d3c82f3) (w 0x2224501807908f6 0x18a622d839d08ce 0x21943388b3f11f5 0x22c405980f70cd2))) (q (q (w 0x78c314847519be 0xa7c470825900f2 0x23b427084d108b6 0x6f43778af68167) (w 0x2cfc0f185c711f6 0x62c432825915f2 0xcf405d88ed01ee 0x22241ae83b708ea)) (q (w 0x2cc33284d308b6 0x138428480cf116a 0x1e142b181790892 0x18a421481b111f2) (w 0x1e140bc80cf116a 0x14c1e040b39186 0x280c03c86291042 0x230c1ad839d08ce))))) (q (q (q (q (w 0x1e1405981e514ae 0x10e466a40b382f2 0x2ce1fa81790166 0x382205dc6750b45) (w 0x2cc2fe40cf8dde 0x23b2059c58311da 0x27444df41798b06 0x1d420d8c419082a)) (q (w 0x321447b42418482 0x359c2bc44198166 0x53a268c53b05f6 0x134e3d989e30b8a) (w 0xccc07e8b3f10c9 0x134c475866f0962 0xcca2b1c14f0afa 0x160e33784b101fa))) (q (q (w 0x10a420c856311f5 0x23dc0bc8acb09c2 0x10660598af311c2 0x2384269876111f5) (w 0x15bc20c851d15e6 0x53c35083f502f2 0x10a42be80b311ee 0x124a269c17909c2)) (q (w 0x23ac337856388b2 0x147456584bb09a6 0x53c35081790ade 0x335420a80b311ee) (w 0x158a20cc3f50832 0x23ea251c66f0946 0x134e0a7866b0b8a 0x23ec2998b3d0b89)))) (q (q (q (w 0x5e427084290dce 0x2bcc47088f7029e 0x14722b1c4190166 0xfd41ea84150946) (w 0x13442c188648947 0x106437388fb029e 0x10a42708af311c2 0x5e42b784a319aa)) (q (w 0xfd4565814f0d42 0x158c47580b311ee 0x106614f88f682f3 0x14a46c544a3829e) (w 0x147644a81cc89a3 0x14a429d8b0d0929 0x1f0c69888f88ac7 0x85c31e85a10df6))) (q (q (w 0x78c315819f037a 0x23bc478858d1c9a 0x230c0c5825911f6 0x157443283030892) (w 0x1a43f58cd50a9a 0x3341a28355076e 0x11dc47d88f701ae 0x105c339866f08f2)) (q (w 0x132424a84990a52 0x5e405c8e8f06c2 0x1e41e184a108b2 0x167467885a08173) (w 0x101c2708477068a 0x1a42bd8577194e 0x23bc47184a508b2 0x1f621dbc8f90d1a)))))) (q (q (q (q (q (w 0x132665e85f90c26 0x15cc47484bd11d9 0x1a341f383e106a2 0xd1447c814f11ee) (w 0xf8648f88c286a3 0x1a34257857b0852 0x19e43fd8a4b11f2 0xf9e4d8814f11ee)) (q (w 0x30bc14f825911c1 0xf9c476895d1186 0xc0c365860d16fe 0x26c40a788f711f2) (w 0x23b21f3c3450b2a 0x191c36584bd076e 0x1a3418186c90d1e 0x26c447c814f11ee))) (q (q (w 0x1fec52587f31376 0xedc1f388e8876f 0x53c47b8679068a 0x13221dbc5951362) (w 0xedc2ce85a10412 0x1b2c2a188f311c6 0xc0c364868f0c8e 0x23dc33c87f31376)) (q (w 0x36a21dbc9b1029e 0xfb42b988ed0a1e 0x23a42ce85f107ca 0x26e41db81f706a2) (w 0x1b24323868711f2 0x1fcc4dd8a3b0606 0x23dc33c87fb1496 0x23821a8c9b1029e)))) (q (q (q (w 0xf0414f8cdf1586 0xe1c257807901c2 0x1a840a788f70d1a 0x9721dbc8c3116a) (w 0x1b6c6d88c390c5e 0x1a5422f8889076e 0x53c47b868d070e 0x26dc2f243b78d42)) (q (w 0xedc20943e78df6 0x1e41e18d4d02f2 0xe1c4618069095e 0x53c47b81e50d1a) (w 0xc3c66a41e58d42 0x2cdc3228a3702f2 0x1bec126830f87ce 0x295c0f285fb1112))) (q (q (w 0x796350814f11ee 0x1faa1dbc6a10945 0xedc47041018202 0x1bec12643e784b2) (w 0xf9e1f388c2849b 0xedc47086fb061d 0xc3e44485fb07ce 0x2aa1f3ccdf0781)) (q (w 0x1a3422c84a11bee 0xfb6350814f11ee 0x1c32251c06f1bcd 0x142c35e44bd84c6) (w 0x1fc44f183508993 0xc3c47781e50cf2 0x142e06687ea86a3 0x2b4a2c1c6071b9d))))) (q (q (q (q (w 0x1c4452b45c78796 0x184e3398cbe8bfb 0x111c2538ae70b11 0x23dc34688ed12ba) (w 0x2b62314c6a1029e 0x37dc23b8ac9015a 0xe2444488e908b2 0x1a840a788f70d1a)) (q (w 0x18be1db8af0815b 0x138425080ad1959 0x2b65d4857711d2 0x14a4317835110c9) (w 0x1a3e350814f11ee 0x1834185818d0fad 0xc3c47781e51cb2 0x1a341c388f106d6))) (q (q (w 0x1b84350814f11ee 0x17f442046db91f6 0xfb447688e90db6 0x1a3c47d8553112e) (w 0x23dc34685290922 0x3a5a1f6c6a1029e 0x15ec56b8bf51a4a 0x14ec17d85e9194e)) (q (w 0x1834112861311f6 0x292c18584110b86 0x1dbc4dd87cf13c6 0x1ff43f987f10ff6) (w 0xe7447988e30cf2 0x23c42c6836b03ca 0x18a418788ef070e 0x23dc346838107da)))) (q (q (q (w 0x18bc43286a1029e 0x2b2434a84c88823 0x22240a082210e22 0x1a840a788f70d1a) (w 0x88620888e10df6 0x184c47d853b0159 0x1f3c525830b0c1a 0x79433c87f10ff6)) (q (w 0x23c41b5830f11de 0xe041f68629070e 0x1a840a788f70d1a 0x884420862f10ca) (w 0x2b454281cc815b 0xfe41dd422191da 0x1a340568d8519aa 0x1a840a788f70166))) (q (q (w 0x53c47b868d095e 0x8e44448c6f0d42 0x1a4c34686131982 0x53c47b88fb0dc2) (w 0x3b7442040b38d42 0x292c2bb8ba909c2 0x396411786790ff6 0x1b840f288890c8a)) (q (w 0x37dc47486010882 0x53c47b82210d1a 0x2cc29488970d42 0x53c47b868d11f6) (w 0x12bc2b140b38d42 0x12540818100845f 0xd4405941018aba 0x40e350814f11ee))))))))) (q (q (q (q (q (q (q (q (w 0x53c47b80fd0d19 0xc2e08188650d42 0x146c1a8cba91081 0x1bec056868d0616) (w 0x1fec52583b711c2 0x23dc0f282210cf2 0x40c43286a1029e 0x23a422c85828617)) (q (w 0x53c47b868d0616 0xd44474430b8d42 0x40466a8df70e22 0x1a3408188650616) (w 0x292c1db88e1015a 0x79411086790ff6 0x12bc350814f11ee 0x1a840a788f70d1a))) (q (q (w 0x2b411080b3045e 0x1a840a788f70d1a 0x230c05c8d508167 0x12bc21c83cb015a) (w 0x23dc34680b3061e 0x184a056c6a1029e 0x2e9a059c61f0ac2 0xbe43a840b9868e)) (q (w 0x1b14710869111c2 0x13cc20688410d96 0x1f6c2b983a709c2 0x32f42fc85370856) (w 0x2b447388f311c6 0x284a080c5f10d42 0xebc1d38027007a 0x13bc4de845308e2)))) (q (q (q (w 0x1674104810103ee 0x278c4dd88e31cde 0x1fec52587810fe2 0x19e43f98a3b1916) (w 0x23dc05688e70bbe 0x1b2201ec6a1029e 0xe9c2b8810185be 0x1f74064800306fe)) (q (w 0x1e1c395872d0ee2 0x10341d340038e42 0x32629b842b0d8a 0x400f837f0755) (w 0x3243c380030ee2 0x2e45b68ec709e6 0xf4323864d0b1a 0x23cc4718b7f1916))) (q (q (w 0x1fcc51d868d0902 0x1fec3c087f113c6 0x239c47785df0cf2 0x1a840a788f7015a) (w 0xe2ef8d8a8003 0x7e24e810b0925 0xf629b842b0ae5 0x23e2064c31f1575)) (q (w 0x5fc42041038df6 0x115c61e810283cb 0x7de579810391ce 0x23ac279844f16b1) (w 0x7dc1ce84af1406 0x2cbc37788fa83ef 0x15dc3d989c113c6 0x134444242218a6a))))) (q (q (q (q (w 0x2bcc11088eb00d2 0x12c05688f909f2 0x21940fb811701ce 0x3240c2882302ea) (w 0x2402780650392 0x40c0f281410022 0x7240f281851046 0x3622081c0c915e6)) (q (w 0x23a20fbc0ad08ae 0x14a42798a9b094a 0x10cc0fb8e570afa 0x7de57980ad11ce) (w 0x88647384571879 0x39c29480691b15 0x13e41108ed3110a 0x61441181f711f2))) (q (q (w 0x12c0e480090022 0x3240a08af3009e 0xa641768a8e81cf 0x1ef45948b89056e) (w 0x37a42bb86510c92 0x14d407988f909f2 0x6fc07388eb0d1a 0x219408180c915e6)) (q (w 0x39e67381e502ea 0x3872081c67316cd 0x3b343c341e58726 0x7de299860f1356) (w 0x2baa110c0db18c1 0x14a42bb422f93ca 0x292c4e188fb13ba 0x19e43f887fb13c6)))) (q (q (q (w 0xb7e270806908b2 0x2ac47d853b1b15 0x116416f88f90a2a 0x2ae2708069094a) (w 0x239a16fc29f15e1 0x2ac68e42f995da 0x1cc0e640ab845e 0x33405584788617)) (q (w 0xc3e25284590fd6 0x10cc0558b1908ed 0x17c02288230a52 0x1a402b84a508b2) (w 0x884187405f85f2 0x3904252845900be 0x13341d981f880bf 0x33469789f9024e))) (q (q (w 0x126470a80490fd6 0x23dc33787650442 0x8bc252845900be 0x23ec3738b6280bf) (w 0x208c2198b3f0157 0x3fc1cc8ab102fa 0x373c2708bdd0d42 0x23b40a784a508b2)) (q (w 0x239c07e88651b7e 0x36c47b89f906ba 0x5f45c341f995d6 0x225c29188fb167e) (w 0x239c0fc8493099a 0x49c476835d09c2 0x36fc4fc8dcf0d42 0x116447b814f0cde)))))) (q (q (q (q (q (w 0x219457580db094a 0x8be31b81f981fa 0x23840c284d71575 0x1a414f822f1082) (w 0x14ec47d422f83f2 0x1fec52585770166 0x23b427086070cf2 0x8bc47c871d1b9e)) (q (w 0x219457584a508b2 0x1a60fc806901fa 0xd841ae817907c1 0x1294575806911ce) (w 0x36c07387ea80d3 0x226c08b88c311c2 0x1a402f84a5053e 0x7e60b7884080bf))) (q (q (w 0x2ae02f80ab11ed 0x299c0fc8d1308f1 0x24c40a741f988ce 0x2ac36181f90282) (w 0x385429488ed15c6 0x19bc3b28dbf11c2 0x17c47b8af3029e 0x17e22c84a500d2)) (q (w 0x2c72034c6e11ac1 0x1a4c36b8c6f0472 0x5062158d7e8157 0x11e20fcc6e10155) (w 0xe1c1f3422f99c6 0x255a11cc4af01c2 0x8442cb42f99c52 0x16d447e42118552)))) (q (q (q (w 0xf2c20a8892861f 0xcee1258b1b0676 0xd3c22a8cc703ed 0xd242d089ab0916) (w 0x20544dd8b150fa6 0xdc42c685331026 0x821a3c5db1d7a 0xfc22a81f7069e)) (q (w 0x26ac3a6848b0692 0xdc41a385db189a 0x2c5440989bb0a66 0x163440a87d30efa) (w 0x2b3c699879e8043 0xfe40b8a4b102a 0x27f422784f11a2d 0x14cc344803f0bb2))) (q (q (w 0xfe40989c51476 0x16d401f88d50041 0x8640a87d300c2 0x2c3a01fc46315fd) (w 0x117c5a841f788c6 0x257c002896e868f 0x11442748762869f 0x33406d83d286a3)) (q (w 0xdfe25c856886c3 0xeae19f833d0781 0xebe1aa84410789 0x27220f4c2a303d1) (w 0x6462fd8cb50322 0x211c2e781c705c1 0x6bc19785871c0a 0x263c4c343b38b22))))) (q (q (q (q (w 0x177c2ee88a8876f 0xf9e1cc849887c3 0x23d45a783e507d1 0x1fec3c087f3138a) (w 0x89c51643e98cf2 0x143440f43ed935e 0x28445ab44118a06 0x5ae11b816a88c7)) (q (w 0x20a248c6f71b1d 0xb5c1164083841a 0x8b60cb82e6841b 0x33ba173c4b314a9) (w 0x118455644c98dc2 0xc5e253831689af 0x17920d8c5610361 0x1bec04e44e98df6))) (q (q (w 0x8461088744813b 0x1ba20f4c5e103d1 0x1bec16744ef8bc6 0xf761ee86a6859f) (w 0x7d20ccc19904b9 0xdb454041f581ba 0x146e1a587e084bb 0xf0a1cfc5db073d)) (q (w 0x17744ca4563897e 0x249c4234569929e 0x16441d9832f0c3a 0x9ce13983aa8ae3) (w 0x21d2052c0a503a1 0x3a522c1c8770bb2 0x15c44854597853e 0x6bc44689010bba)))) (q (q (q (w 0x2943f382728ae3 0x12fc0f181df0456 0x149c0d7857100f2 0x3bec24440a5911a) (w 0x13fc23487931382 0xd141b581811086 0x24242ef8f051e06 0x15bc4898597014a)) (q (w 0x113c00282cb08ce 0x2960c4829f039a 0x6bc40e8b8d1d3d 0x106a139c591171e) (w 0x1a641eb441b86ae 0x7c451643d78dda 0x15c6572899e83e3 0x19745b4822b0b9d))) (q (q (w 0xf8444c422b8ce2 0x109e21d842687c3 0x164477581af1369 0xf2429e81008b2f) (w 0x18b40f141018fca 0x165c1d985ad005e 0x9cc2c88eeb035e 0x4062f58100805f)) (q (w 0x2bc327835707b9 0x7ac61d4317862e 0xece002895686af 0x167a1eec42d1d9d) (w 0x294482453d8402 0x13ba2cbc9111206 0x15cc5fa8227080e 0x2a3a203cc11145a))))))) (q (q (q (q (q (q (w 0x9442cec6ef076e 0xd7c2d74251821e 0x19d42c88a488b43 0x17ec6368c148bc3) (w 0x154c13645e58df6 0x16c4ac45e98ce6 0x59c18c45eb800a 0x113c51187ae82cf)) (q (w 0x17e62278ec68633 0x3b7a2fec0451d09 0x2944d246078312 0xa7c4d246139b7e) (w 0x31ac2798de88c53 0x5fc0ba885b10fe 0x18b6309897f089e 0x2ea2317c6291226))) (q (q (w 0x3b7c4d246478f66 0x31e42ff83b68c9f 0x194612c86ef1232 0x25fc2948533111d) (w 0x38b2337c62f0c26 0x37042e889a90c1a 0x27044f18b5d06d6 0x19be337861312fe)) (q (w 0xf42347c4c3129d 0x3d45f843d180de 0x235c42d46a786f2 0x184c4bf80bd01aa) (w 0xe8477281008d8b 0x2e45d889ab06da 0x1ecc51d89c113c6 0x113c219857b0f6a)))) (q (q (q (w 0xe8c2ba40b98a66 0x28ec4e087b51762 0x2ec2080c5330f26 0x11a41d083a5148a) (w 0x406299844f0202 0x306a1d0cbbd0c5d 0x5fc0ba885b18d6 0x23744ce846d1226)) (q (w 0x25fc1d089a90a66 0x3c405c43a38c26 0x20d46d1887f078e 0x5fc0be816f1226) (w 0x253c08084f310b6 0x184c4bf8937133a 0x2e47298bce8173 0x18bc1d089a90746))) (q (q (w 0x2d605a86848173 0x176c3d9866f1329 0xa144c5857b03aa 0x32c13485271b46) (w 0x1e40c78073129e 0x244c4ce802905ee 0x2ef44d485330c5a 0x18bc05c88dd029e)) (q (w 0x26a2078c61312fe 0x2e40a78bbd0d8a 0x100c6a643a18c5e 0x262c2ed894f0986) (w 0x35740d781ad132a 0x45a1d1ce4d1c26 0x372c07481010d1e 0xe8c493885b09e6))))) (q (q (q (q (w 0x26a429980f10742 0x2e40a78029177a 0x184c4bf862f11ba 0x12044ce8467089e) (w 0x112412d863e8173 0x2ac4456862b0316 0x49c5048c8f0c16 0x196c0d381ad03ea)) (q (w 0x2f1449d83570cb2 0x74c5de88471bda 0x258425d8b011b7e 0x3aa432780f18172) (w 0x40646e80b912c2 0x1d21abc6ef1995 0x3e43d64075870e 0x140c26e43a181fe))) (q (q (w 0x181c4d243a388b6 0xf42201c97f1b7e 0x37408b88b1114e 0x28740c7811687a3) (w 0x63e1e888dd01ba 0x58c2668bdd11a5 0xd746ec81551562 0x30ac22c80ff0742)) (q (w 0x100c2b780dd125e 0x74c76f446d831e 0x184e201856f11ba 0x37b47268155116d) (w 0x311407880dd124e 0x184c4d2846d12e2 0x22f40c7810911ba 0x4044b840f181ba)))) (q (q (q (w 0x3c40b780dd01fa 0x5bc06e8100831f 0x2a5c2fe410181e2 0x63c45e811707a2) (w 0x58c2668ab11856 0x374201856f08b2 0x25c449780f102de 0x12ec31440f18202)) (q (w 0x74c46e40f181e2 0x100c2b780f11226 0x31dc017856881e3 0x3832080c0f1117a) (w 0x353c0f1818f8c66 0xe1c5bc43d196f2 0xe840d68c2907a2 0x25c42578ed301fe))) (q (q (w 0x1e407889610172 0x10a41a282a487a3 0x25fc1e183c109e6 0x216c05e807918ae) (w 0xe2424a852901aa 0xe8425780cb0f5a 0x258405c897101b2 0x216a152c3d101e2)) (q (w 0x6140bf8da31d46 0x258415281011dbe 0x181c4bf410181e2 0x146c51541018202) (w 0x4045e389a4854b 0x3c44b080b912e2 0x1144229833481e3 0x3102080c47108d6)))))) (q (q (q (q (q (w 0xcd625580f908c2 0x3aea078c0f111b9 0x27144dd85f5040e 0x292c2728576840f) (w 0x20421d0c5330ff6 0x13ec76143d18dda 0x95c12744038be6 0x95e20e899e849f)) (q (w 0xbec228c53b18a9 0x1fac220835888a7 0x118425183891592 0x222424b84950666) (w 0x114c267884086b3 0x238434485331cbe 0x53c278867715e6 0x23b46f888eb11d2))) (q (q (w 0x2e0a236caaf1b7e 0xad4352841d1b32 0x271434483c319aa 0x5e4284815502a2) (w 0x11e440988fb02ce 0x134c33588b115c6 0x2c0c32a86590cb6 0x1e42368bc501ae)) (q (w 0x23b444488e71186 0x2bcc470814f1b7e 0x21046f888eb0cee 0x53c5a68a3c82a3) (w 0x2c0447f8dbf11da 0x5441ce8df111d6 0xbdc5718c5482a3 0x23ec32c86890a66)))) (q (q (q (w 0x5444748bbd0d06 0x23840a78dbf11da 0x37c4475867715e6 0xb0c55c8a3c82a3) (w 0x13e433b8af311c2 0x37c4475814f02a2 0x239a0a8cdbf11da 0x36fc476814f13d2)) (q (w 0x12c447584bb11d2 0xf720a7ca3102a2 0x53a0b3c8ab0f6a 0x1aa20a7c1510986) (w 0x5463448b4f03d2 0x7320bcc42b0af5 0xf9435241e984b6 0x142a12dc4f50ae6))) (q (q (w 0x208a1bfc8b106fe 0x5d40c288651a12 0x2c544ea829887cb 0x11b640c88151712) (w 0x5d443289c30606 0x20841bf81bf01d2 0xa7c470825918ea 0x53c47b80ad11f2)) (q (w 0x23b402f88eb0a66 0xd6c566437f9186 0x78c53f81d106ba 0x280c12c80e71042) (w 0x125e03c8467073a 0xa7c47088c306fe 0xdfe0a788f700be 0x2194267c30308a1))))) (q (q (q (q (w 0x23dc14f88e102ea 0x23a42788689029e 0x2b447c88ed06fe 0x23841818e4a86ff) (w 0x134e0a788f7053e 0x1fec1f2ca4b07c9 0xdfc47388ed0cf2 0x53c47b829f11c2)) (q (w 0x392c344845089f7 0xa7c47084d311da 0x2152228c14f11ee 0x27cc17183db07e6) (w 0x177c2ee845111f2 0x23dc14f88e109f6 0xdfc47388c3029e 0x388452b42e380be))) (q (q (w 0x13c4279884111f2 0x23b417184e111d2 0xf6e0a788f700be 0x13c447c85fb0001) (w 0x23b417188e907b6 0xf9440b400180be 0xa7c4708533135e 0x23dc34688f911ce)) (q (w 0xdfc00088eb029e 0xb7c47b400191da 0x216fc865029e 0x18dc420400189a6) (w 0x23e447684f905c7 0x53c47b84810d1a 0x23c475889ca86ff 0x14d46f487ff0c92)))) (q (q (q (w 0x9643778e4b01e6 0x23e400088fb1186 0x53c47b84810d1a 0x23dc52b837f11da) (w 0x53c20c43db829e 0x17c448c849687cb 0x192422789cb11d2 0x230c12c86ef1bd2)) (q (w 0x1a3447c800111f6 0xdfc0a788f70902 0x14d407983db11ce 0x23dc52b88ed05be) (w 0x13c46ca42df829e 0x23a447680ad11f2 0xdfe16f88eb00be 0x2be419882eb03a1))) (q (q (w 0x3adc12c86ef02fe 0x447d88f10bb2 0xa7c47080e70cf2 0xf6e461814f11ee) (w 0xf6c11c8beb03c5 0xdfc14f88e101ce 0x230c44480ad00f2 0xb7c475800111f6)) (q (w 0x295a056c14f11ee 0x222460584570ca2 0x23ec461814f11ee 0x208a073c0ad0002) (w 0x2b44738e57030a 0x39c33c87fb1496 0x23840a788f711da 0xb8c47b40ad87ca)))))))) (q (q (q (q (q (q (w 0x61452b40e7829e 0xd62171c14f11ee 0xb7c4758673095e 0x2b4294800111f6) (w 0xdfe12c835686b3 0x10cc1bf84571511 0x53c47b82e31046 0x17c47480e709e6)) (q (w 0x230c47682df11d6 0x447d83e511c2 0x115a171c35911ce 0x10a45448c0b0ca2) (w 0x230c444835905c6 0x53c47b800111f6 0x17c47480e709e6 0x238447682df11d6))) (q (q (w 0x6a40f1405f87ca 0x40c02f8aeb00da 0x22241f288e104b2 0x23ac00088fb1186) (w 0x6056852905be 0x3240a78a5711ed 0x2132000c0010ade 0x95202fc965031a)) (q (w 0x96416d824d17e6 0x2e7c4d98e4e815b 0x2be4118887a8193 0x32444a080bd00f2) (w 0x13cc064896f0006 0x74c51a895312ce 0x5d44b98ce5119e 0xcc442682ed117e)))) (q (q (q (w 0x624056896502fe 0xe45082db0df6 0x39e4b98ce5190d 0x261c0d382510511) (w 0x13e417688a101ce 0xc078831f1582 0x2a3c0ba817f109a 0x18f44058d8281cf)) (q (w 0x174310852900be 0x13e44a98d2312e6 0x2b04192887103a6 0x96418f81750312) (w 0x266c16c884d056e 0xc07880e71142 0x1a241818c5480bb 0x339443884f112e6))) (q (q (w 0x39e0bf884c80bf 0x254c377817500bd 0x259400180f103a6 0x1aea001c05d0e0a) (w 0x266c000405d859e 0x53e16d800080bf 0x2e3a0c6c05b01e1 0xbf415341a98b22)) (q (w 0x2582128c69104c6 0x1be456e426389e6 0xb3e02d83b2854f 0x11e423e84b706cd) (w 0xb8e2b08c9285bf 0x21acc0ff03c9 0x1924595437f9146 0x1ed451d82c716a6))))) (q (q (q (q (w 0x25421d9c4f10afa 0x305c39843db9ca6 0x130c385866b07b6 0x19dc55580050172) (w 0x25821edcd9b13f6 0x11aa1f2c9710172 0x8c40e843f389e2 0x11462998b328833)) (q (w 0xaec11380411a31 0x3040638c55058a 0x1a2455c8e1f1b96 0x113c29984511692) (w 0x192462a404189e2 0x2a42060c5331b96 0x31e34c855b025e 0x4be339855b0665))) (q (q (w 0x12fc06e850d14e5 0xb161c283ba8577 0xad2199cdd90d3d 0xad60fe83b716d2) (w 0x115e06580f91da5 0x3c02235c5291be9 0xffc305447d80f2 0x2134052884a892f)) (q (w 0x12fe29d89ae896f 0xf92269cb250001 0x101a0c6c971031a 0x27144f18a4b04b6) (w 0x1fcc3f887fb0742 0x2bec33c82c9057a 0x212a1d0c4f90d12 0xf4a203c4f109f2)))) (q (q (q (w 0x17ac4b4402b8056 0x142e41f896489f7 0x6227ac4f51d69 0x36fc4bf41f783ee) (w 0x15ce00289648ad3 0xadc16d8d2301e1 0x13e46838e5e85b7 0x205458a848a8bd7)) (q (w 0x181e57a89908bfb 0x26345ac879516d9 0x119c4608a5f005e 0x130c4a8844f000a) (w 0x1bfc4c0461392e6 0x184e336867f0c26 0x184c0008bdf16a9 0x2e2309c66d0d06))) (q (q (w 0x237a314c00513b6 0x182a309cbc90c26 0xa6c000462b8432 0x184c5ee89628c5b) (w 0xcea317c8830c27 0x212c49381eb0c3a 0x1a242998e5f14ce 0x120435088830c26)) (q (w 0x2c044fe839d19da 0x417889550cee 0x5c017866d0536 0x27f41ce86a1063e) (w 0x19dc14d80011602 0x2582178c66d178a 0xbc61788bdd1746 0x2f1417888631205)))))) (q (q (q (q (q (w 0x13fc42b42f18cda 0x213c10d827a8677 0x50c40282c30eee 0x305c4ba84030676) (w 0x2c045e68a01005e 0x184c344829b0002 0x2594483844f1106 0x19b433b8bb512f2)) (q (w 0x5c178846700c2 0x25920a1c6a110c6 0x50c2b48005176a 0x2d1c317414385e2) (w 0xcee0a182f109e2 0xbc4201c9e90c5d 0x21b40b78c688ad3 0x130c5ac833b0ad2))) (q (q (w 0x50c27886a11602 0x240219dc2f1089e 0x130c431833b0806 0xcee0a182f11602) (w 0x21c2201c62d1209 0x192c4d6456982e6 0xb0415c80bd0a6e 0x2adc6448c55056e)) (q (w 0x20b42198b2b02ce 0xbdc229834b0ad2 0xbc30989670d12 0x241455584031106) (w 0x1a84278833b12d6 0xbc423380610cee 0x130c0a18863002e 0x2e8c1f2402f9602)))) (q (q (q (w 0x2f241788467005e 0x15cc4aa402f839a 0x59e19980008287 0x29ba160c0fd195d) (w 0xa0c00042f188b6 0xcce34484528507 0x31fc19dc2b71c7d 0x3c3b4440389e2)) (q (w 0x34443338a5c88a7 0x3942418e7c8ad3 0xb0c4264483993e 0x144824573920a) (w 0x5422946139206 0x14ac2738dc688a7 0x7de13581f68c5b 0x1492135c29b120d))) (q (q (w 0xf541e585890302 0x1a1403c8b388c5f 0xf92319c6830cae 0x240c309890504ee) (w 0x18cc00083db120e 0x7c213bcdbf095a 0x345a0f8c9c113c6 0x1a240f888030f26)) (q (w 0x241429980b5089e 0x13c4486802f1216 0x242448389031be2 0x2d66df891304ee) (w 0xf6c05a8df10c25 0xa2c5fb8d4c816b 0xbc6a381e1035a 0x13c423441f180f2))))) (q (q (q (w 0x2c2c05c4277889e 0xd7453f4469800a 0x117c2ae8112895b 0xb6616c80008227) (w 0x2c0a2aecbf50d99 0xe04160463381ae 0xd461a88a828583 0xa9a071c0e30001)) (q (w 0x38dc36a42a7888a 0x15943bc46378c42 0x35606a80008c7f 0xed61ea855b0769) (w 0x2d2a134c2690001 0x139459443d59b7a 0x10c430244e58d16 0x62428544318be6))) (q (q (w 0x14d472b464b8902 0x5d40c2886f1056 0x192c3fd8a4b00b6 0x532325c2cb0cf2) (w 0x2f4c577414d8df6 0x270444e82ed060e 0x71c138430793c6 0x31d4000885f1042)) (q (w 0x227417c84fb053a 0x9c6240800504b2 0x255c1388a27127d 0x1414e8001146a) (w 0x258c597886e84e3 0x227437d8be3047a 0x23d800a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,963876435277455446),(2,16979255381),(3,7261949488229923806966666618282000),(7,119860593524869),(10,119860593524871),(11,1573027),(12,119860593524883),(13,702641815212294172),(15,1108007568553951430),(16,948327659004351385512732008535),(17,9334921795542260662431),(20,6235476935654773530676),(21,7637681711578803675270),(23,2040039),(30,12987079838376689000521),(31,9076816019291618295955),(32,314474552821496187610827604021),(33,130868802688602808906743815),(34,999917878961578119),(45,139102516093015),(46,633901773896640326773589418146),(47,869298643609600052),(48,67),(49,972888033719361671),(52,140204712829133),(58,1040449725382860945),(59,139649050722388),(65,1207024624592855044),(68,8486529200182671515712),(69,9150296699128104280149),(72,67962582286406772106685809587392741382),(76,113260906135695),(78,1139531664957227170),(81,981897982156275784),(82,123703179010133),(83,10404368998033204142103),(84,250093207855174734044971270217),(85,77380661434359819607441570),(86,1139516820744970402),(87,127008962699471),(88,9445872500154771898583),(89,140204712845519),(90,616559429380703370570405314624),(91,1130525566757953671),(92,138546787311701),(93,1040453574143418566),(96,4685909894469454905366),(99,5172559208745083154613084496306308),(100,139104932561077),(103,1148555359436914881),(104,7969952819276588228755),(106,10537312308),(111,9408879932815751585954),(112,127008023060627),(113,117108525670452),(115,117660696887324),(120,16912916604),(128,841831266642862133021270769670),(129,9408839394919600980130),(130,7896021713497137275014),(137,9224362949183750496415),(144,1130522268155822230),(145,139100368961693),(146,9371981942711529709673),(147,972894631594926228),(148,77075699505508196780597405),(149,140204444410049),(151,1148538315999994006),(152,623979815212817127169307402387),(153,1108012517094449353),(155,1878068121400131637),(159,9408979023550479835298),(160,1585320400450560031),(161,1139533865390080096),(162,2048756128993477216217928327995414),(166,139102986444973),(167,139101174472756),(168,7707630123939939599821518391328796),(173,9334710100518767632471),(175,8412580055267511181376),(176,123709420404822),(177,623989487689483388551901184148),(178,9408879927867479834831),(179,65289927318511755197464628),(181,122608365469839),(188,1585320401457242185),(193,1139536611954204808),(198,1135024765989257337),(199,8523413693781125963953),(200,9335092958719869878472),(201,1860055372158091323),(202,1153061706232570032),(204,8523364151436378710183),(205,99135754595081671299113028),(206,125908377215139),(210,1315079681447600132),(212,127008962420909),(216,9445881502405955821775),(217,127007486189734),(220,810742502202318980),(221,9445881497455267430559),(222,1026919682631049348),(230,168),(231,126455515512999),(232,126455515504774),(233,1008923427472842921),(238,1585320400316342301),(242,8523368657784918950023),(243,139103322087600),(244,1450129),(246,864771401797632053),(248,5050884557257070489495376762372265),(249,125909249695949),(250,75264044945690460455084164),(251,9076816011044274528403),(252,9408979023552426246306),(253,14020088513049668362285),(254,102266259734690),(255,14020097521897586565149),(257,14020088501504192159789),(259,126035202730826948493983789),(262,869294245831614633),(264,1153035866635477154),(270,13208337187768912715823),(271,10551960975468025602070),(272,972894631594369157),(273,1648378493358686257),(277,77078282337941328869294242),(278,9445872497403442348197),(279,8117526774611486638166),(284,8523364146485690171526),(286,945889562506614951350424117335),(288,123616576058105324443631633),(294,1139536612759576738),(295,102266460979345),(296,1878070867628875802),(298,106115355779234),(299,77380550641284494938177735),(301,114860939934234693262360653),(302,436896997912944662),(304,139650795937950),(305,9298113844446847803421),(306,136352394838046),(308,12013690932),(309,123158187999285),(310,9076798002144061571207),(312,113648362051145674672513111),(313,1040457420957458601),(315,12544348973408069525572),(317,99517480640669),(321,103366039601204),(325,68916741666350639430566020),(326,16980582613),(329,8412616123098266935360),(331,74357719596934553090506952),(338,2109620691987628898824558970740772),(339,1139534415682797773),(345,17181909205),(346,631407757643117854173751951514),(349,1013427027905683637),(351,9076770979996407218326),(352,972895730905194655),(354,7969930302377963323527),(357,66527433515093),(359,1139536058171293783),(362,1581219),(364,106115556941876),(365,58337644480887077942820895),(367,616563056453364185377967079556),(368,851279847053607069),(369,9408956492909435781240),(371,1013427028241260745),(373,1135011022027219100),(375,1819512527936544812),(376,986407079945412756),(377,117660630065238),(380,13872978480700976848980),(384,38387896273771601955954735),(387,8377160111222515113657747943120980),(389,1187977),(391,59485508650031222213458178638443257922),(392,1035953272043544681),(393,9408965512752537133215),(394,1720444884832075841),(395,1040457423105220809),(396,31133049971391631775154196),(397,17114800353),(400,8744747601617900642452),(404,77380587620352029118234676),(407,8449626715836416032917),(409,4686035998008135917599),(410,140202833797267),(411,15503483006),(412,32039670540121858879045636),(413,15385435806529326063684),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(419,9335160511064878801074),(420,107599010100150317097787465),(422,9150287688079015387221),(423,1139547059529613432),(424,4649875532691273095368191056345694518378856474),(425,972895180477939845),(427,1148544912532709552),(428,1040450275608510599),(432,959380530956247174),(433,116561118437460),(434,8486403099393105141824),(435,1026932878649892996),(436,1026937276964839556),(439,886464203882927368394676707396),(441,386578382959305066761281567924922548912145),(445,106392556324383350806093888),(446,544992185599828041),(447,9408969986661927780404),(449,64381867651527906635710611),(456,609136323133350497794323972231),(458,4665484109443757495728421985124487),(459,963883583378350214),(460,1035941177416278150),(461,1035945575865442438),(463,115154243088435036375621705),(464,2576175541247426891920736556433437),(465,123709756711093),(469,65289410579971019784634500),(470,76473007672305685198545065),(471,972894631259349128),(472,544758000333999643855835906182),(473,4612122914325856165917),(474,77078097834465200302645448),(475,140200686117036),(483,38386973832971928358608918),(484,15053020595190753755202),(486,923326993851793540),(488,9408852909568586064073),(489,932334193106534532),(490,37782510954696409709330492),(491,140203236532443),(492,986377388634980484),(493,16711688264),(494,1585320400853246025),(496,900809544128471145),(498,138552828133500),(499,4990042280206309504228332823298182),(500,38388007003775638369280070),(502,1720444885033271343),(503,1540300897388240927),(504,126035128835749417312296977),(505,12544348973407935283220),(509,139101174259764),(513,1032496701269499159556506951748),(514,9371648620261259255829),(515,954848891298914397),(516,12101960436988187844616),(517,815247201072857245),(519,77380034069395637703934086),(520,9150598491986426708088),(521,119860794826885),(524,126456656355462),(525,127008962617545),(527,117658415185936),(528,12618036868862106591305),(530,1116985626119446648),(531,8781663611061588770958),(535,9371972920119111884869),(536,37782658542159797596684305),(538,8265145769249046364316),(539,972891332456005768),(543,1031448024156020871),(552,4686035998007800537108),(553,981900731069595794),(555,968384432951337107),(561,1445725307763654716),(562,981902380739747986),(564,1531271707766267924),(565,8227792849610486751261),(566,14130629346659406233622),(569,1121532111934701664),(574,8449514115399096279202),(577,990910679572979845),(578,1008899235062554720),(584,139104932782273),(586,999917878962077846),(587,1135037413527888044),(589,1013428127551529110),(593,950370033166598281),(596,972891882211803271),(598,569517707961699957207395778693),(603,8301998720048258031644),(606,15237560078127516311578),(607,14093884498192760291359),(608,141304223694912),(612,140204712624301),(613,1139547610292060360),(615,572024229395660831),(616,1004369244337217628),(617,77380587633839737316589620),(618,5152341173534668555024111376777366),(619,1108004270018969747),(621,17614360247762339142214889415664353284),(622,1013430876733325493),(625,1116998818513739799),(626,563003286044237884),(628,9335083936125573103778),(629,507587455961990950705516560388),(631,4095636594410358423596),(634,2576175538225075449395465035399212),(638,8744783610621226983590),(645,1139533865389334624),(649,31133566511758590756855830),(653,126034354072506568654004260),(654,125908377272521),(655,8449563658843757912233),(656,1135030266232471708),(659,125906229469331),(662,122408425186410819356295234),(670,107598382910851810972803117),(673,210015244501051),(677,2555846082366163931527589801771038),(682,123709488152735),(686,519972560624336073418192845337930704044076),(689,1013424278858154120),(691,139650862661685),(692,564565947767606390172255682692),(694,13134563722822712729673),(696,9445868003702574022853),(697,7896071240446439505981),(704,9076811512392852226198),(705,8486529181490973843486),(707,9113723013288842141860),(709,9335169515514951745656),(711,125359158239381),(713,15436906723),(715,9150598488138068787264),(718,1148524020469432489),(720,1031448572972007557),(721,1108007568553976006),(722,13135149190774270754852),(723,9408979023550479769762),(728,77380661420849020725223623),(733,9408879935014238273736),(735,108202919607636519910301769),(736,905329640121671849),(738,14093884498192760496193),(739,1144037465621373086),(740,38388006841633956551991325),(741,9445881522749269713084),(744,130857387475110),(745,127007083225174),(746,8412688192242479177875),(752,1040457422434017446),(754,9335083933376794034340),(755,633901773380108966464039813282),(756,9408852906269715611783),(757,37782510954693659453530134),(758,139100368904339),(759,140203236565190),(763,7748474768760792842387),(764,12544240881519320178708),(766,1724930340168450070),(770,4612172460519632535612),(771,9445868003702573760677),(772,1540300897656692758),(773,1135037413527748780),(777,1139528367697559616),(778,1648378493358686254),(779,1648386740299874350),(786,1148544913740849359),(787,9335083936125505937472),(788,1531277205459083284),(789,1135037413527748797),(790,436899197472710678),(791,633901470742785173434417152207),(792,1148522919883980959),(793,972894631259349149),(795,77380661420849021664755887),(799,77380661402817576429699231),(803,1855536379099521053),(805,9334921762552549138505),(809,999917878962151559),(830,107598382910852910686052425),(847,972895731307806868),(851,31435871780660140451348487),(853,940911809890787226538344153148),(857,139104932864215),(864,9335034403677772824780),(876,1153061708313116862),(879,9335169517714511872120),(881,1148557009711014095),(885,9482747976646218530880),(890,123708548612232),(894,15385471835326009483324),(897,9150346227178059522133),(900,1918587496001439842308),(901,16712122561),(903,1787965337157812228),(905,1823994134176776196),(906,1842008532686258180),(907,959366236768223379),(908,15385147558010427047996),(909,3514653),(911,31133234447846165530722324),(913,633900865099139614818897772698),(914,9924825742699498405954),(915,1585381974309847132),(916,3547409),(919,71939609662750368669941926),(920,109964115378206),(921,3350811),(922,250091696365813772688004620293),(923,8449626707038980866180),(924,3547421),(925,3383583),(926,96768164659336),(927,3514655),(928,3547423),(929,3219749),(932,3350821),(933,14942340130748496445506),(935,1819512527466643500),(939,227799103071384261606796066828),(941,389300641935207681905832873525591345864708),(945,126035128804232467466305562),(947,13490004103),(950,29319919473864323361112112),(951,3547457),(953,623989487689483388551901184133),(954,77078319199902630703136940),(958,3449161),(959,3481929),(960,3514697),(961,16980418723),(964,17114800344),(965,1026900988382969956),(966,900800198816596040),(967,954843394345042004),(968,1040453574143418569),(971,139648648069136),(973,3514709),(977,37783396443444093938540564),(979,15237506058024618074182),(981,864771401797632064),(982,1134987379439861884),(983,12618036865013211799574),(984,1143994578694602878),(988,5192774760215999133142353760206940),(989,963850593599782998),(991,1035908187637710950),(992,1008886589873487968),(994,126034501659974905484714052),(995,3449189),(996,3481957),(999,3383655),(1002,3481959),(1012,1860053722890649650),(1014,657604719426961424),(1015,9445872496856035664072),(1018,4612231011163079073852),(1020,1008893737839919200),(1023,4464575988282216226838),(1024,999917878962077875),(1026,309521885785499995704404811836),(1027,7896071221203576725568),(1031,15237582613719651172374),(1039,1117012568181407864),(1040,110513871986854),(1043,1013428676904648840),(1044,10536615966),(1048,6678523064141644046397),(1051,5152088604143839154729669653725192),(1053,106114214813768),(1054,126456790040606),(1058,564565947841447420655591022724),(1067,6442696732),(1071,99515802632276),(1072,711649014467035166),(1076,125908377215123),(1077,83021986971678),(1091,1148541614803321039),(1093,13208413748962578186278),(1096,1153052361860325581),(1101,118211795378312),(1111,1148556458747240655),(1113,76472860093848946206097584),(1117,77078171553884201188122744),(1122,864771401797632121),(1123,5571461702996110008402),(1124,1148555359436914878),(1125,9408979006507244077215),(1132,9408839381174900383916),(1138,1031423831812767891),(1159,1153061709118496958),(1163,77380439965325850861543593),(1165,126035018141776923609833493),(1166,633902378470275642222282490014),(1168,959366238378991749),(1170,9371972920119112179817),(1172,8412616104406569263134),(1173,123615801299341883471872004),(1174,8412670170691841892436),(1175,120960709206197),(1178,1116972980930379896),(1180,9445746397716005191887),(1181,136903493329060),(1182,139102516584605),(1186,1585335794821341257),(1189,140204712960188),(1206,1116972980930379829),(1213,9445795929614452129967),(1219,1148524020670759074),(1223,163),(1224,9445868003702573760684),(1233,77380661335267430309839007),(1237,12618036868861838114889),(1240,1720444885033271327),(1245,3416421),(1248,3383639),(1249,1720444885033295903),(1250,3416445),(1251,1715924790651093072),(1254,4612235513113774637133),(1255,1148557008704118946),(1256,1153061708313116883),(1257,68916741666347340694462600),(1259,77380587570808037050065044),(1260,4686036011203483730014),(1262,9408839395470833500310),(1263,1148536666665402527),(1264,554644290319050844056945598517),(1265,3383679),(1266,1122437),(1267,38388006873161902521286687),(1268,4686035998007800537161),(1269,1013431426489106595),(1270,7221171720671603320452872726536260),(1271,7969952822025367224453),(1272,959382182841196677),(1274,1067469668241670228),(1275,1116979577060253719),(1278,119305065365576),(1279,136903761068104),(1280,119305065463880),(1282,623997043697225916068012851396),(1283,972894631594893445),(1284,990910679573217461),(1285,117110606307506),(1286,54708505568571483497242653),(1287,999917878962077855),(1290,12952797214),(1291,12618036868861838041110),(1292,140204712886460),(1293,1148557007965921461),(1295,3137889),(1296,4685968444013859700798),(1298,139654687866976),(1299,206716307021897),(1300,1139514621721690274),(1303,119303454769224),(1305,136352327729205),(1306,139103590326441),(1308,2941271),(1309,3416405),(1311,1855536379099578448),(1312,139103590695108),(1313,977386677893398592),(1315,1535780805421899793),(1317,3514721),(1318,3449173),(1319,963863238788849750),(1320,115465033918161135642271766),(1321,17114800321),(1324,1153061709319864508),(1325,9372080965826292457557),(1327,9371513496330056687701),(1328,1720444885033271361),(1329,136904231075936),(1330,12952256540),(1331,81919253839900),(1332,9076784491345179041942),(1333,135802303979668),(1334,16711852225),(1336,7822288786995836600404),(1338,136905774579798),(1339,54708505568571483967103049),(1340,900801844728102964),(1341,1116974629257904180),(1342,1153060608197492924),(1343,69521204585161854402232454),(1345,262470492037476332793191841836),(1347,995412629462950021),(1348,544992736026787920),(1349,12617949331),(1350,117110606307475),(1352,7933005284632488460420),(1353,5152341173534668555026307715653782),(1354,9445872513898734166197),(1355,118760477474949),(1356,125907840344228),(1357,999917878961823879),(1358,990910679572979859),(1359,1148544913673683120),(1360,1139529467276443805),(1361,9408956492908697215096),(1362,1153060607593390268),(1363,954862087519248519),(1364,119310501478486),(1365,119305065381960),(1368,1135030266232430748),(1369,7859209291242790887558),(1370,139104798285981),(1371,3579082728199984545812),(1372,4686035998008136097852),(1374,123709285892160),(1375,116554675683392),(1376,117654187327552),(1377,106114214822024),(1378,8117540287063193264261),(1379,10536878144),(1380,8043748802220925706402),(1383,3449209),(1384,77078356052832540872138900),(1386,2941285),(1389,1540284404713824287),(1391,140204444418241),(1392,1040428282288341127),(1393,65289853517990023437983796),(1404,106114214838408),(1405,4686036011203080978492),(1406,14020097521897922011165),(1410,38386604875566957466009631),(1411,140753461944496),(1412,7748766872050519959116362566647870),(1416,136905708183753),(1417,274854729019115366590001463342),(1418,3449175),(1419,2924897),(1423,126455515504777),(1424,1153060604975915181),(1425,1067449880321269896),(1427,38388006895683748747452445),(1430,8227810873904600940604),(1432,9260828528288239157308),(1434,135805055565988),(1435,1153047412447191216),(1436,9482657902458339401864),(1437,564566552341255224669725327508),(1440,3514711),(1441,309517654471344368206515503124),(1443,38388006895682650913644604),(1444,4685909894469455069254),(1445,3579091739247999860806),(1446,4686035998007800537158),(1449,12544222866021097578525),(1451,1711437685778513980),(1452,436899747228958751),(1453,8412616123095850721344),(1454,1540282755446382662),(1455,9445804942310728138925),(1456,140753461969069),(1457,140754200223957),(1458,116561118134325),(1460,1148555905367113890),(1462,12544240884268099321929),(1464,126455716831366),(1465,114860497212360430753120276),(1466,38386973855493776128655380),(1467,1153027620096827559),(1472,12986944728738600427593),(1474,7859128224801036189853),(1477,2150128559605231334346751075393563),(1479,125909249466541),(1481,38388006841633956350369812),(1483,1711436584052219964),(1484,136352394838112),(1485,1157563659410440256),(1486,99517749108884),(1487,16980582646),(1490,136352394838044),(1493,9408947493956786569375),(1494,76169411045732989051043988),(1499,3579091736498750930966),(1500,3579060207452397232150),(1501,3121509),(1502,2089209),(1503,9408947493956987871391),(1506,16712122581),(1507,2040023),(1509,1139547610896007344),(1512,17181909193),(1515,1585320401322975249),(1516,4612235510914549719069),(1517,841868142865338991989878308928),(1521,1148557006153883817),(1523,1022438075987951764),(1525,1148544911525945506),(1527,77380661420849020926410911),(1530,314470321470415540720478142508),(1532,1720444885033213983),(1534,389300641935232441916208542080267184160785),(1535,28413151353713248545513494),(1536,2535603290470878943056945564057636),(1538,9445872497404247711892),(1539,841876607301413200737071677508),(1544,4686036011203080994878),(1545,4464580493531446583313),(1546,1153060609606852796),(1547,572025877991956511),(1548,841874186793267153695102640210),(1550,972894631594852533),(1551,792729753027379335),(1552,77380661366797577248817318),(1554,124807187701924),(1556,124806717800596),(1557,118211795779765),(1558,77380661420849018577494191),(1562,8302021240249378193558),(1563,9408852906269715513494),(1566,37783396443450691880722449),(1570,117658348609669),(1571,38388006850642804872568861),(1572,38388006850631809420886047),(1573,4686036011203080937503),(1574,13208332683068834390054),(1575,38388006850641155605127190),(1578,4686022487209388245054),(1580,314470019275912684102266372134),(1586,14093884498192089227295),(1593,16711950537),(1594,1040442026653720711),(1598,31435650392705809278074888),(1599,1032498818955718821412696924228),(1601,1585320401255964703),(1603,4686035998008270356542),(1606,1585336894333083677),(1607,68916741616796748334940308),(1613,9408812373322977894601),(1616,981897982156210240),(1620,1153061707239112879),(1621,14130629332913430413334),(1625,12952797212),(1627,1720444884831576111),(1628,119859452272786),(1629,1148557009039663292),(1632,1148557008100319422),(1633,1139542110049312935),(1634,8265145769249180598430),(1638,13134568226422474448964),(1639,118209647952019),(1640,869287647956467848),(1645,1148544913740849353),(1647,108312969494662),(1648,9335119979764321132676),(1649,119311306784854),(1650,1144031963700273247),(1653,16980582615),(1654,136903760986196),(1659,140204712566957),(1661,1157562007659970644),(1662,9408947493957323702462),(1663,12544348975607361216585),(1664,9335169515514481582200),(1666,123151745286172),(1670,8523368657784785150088),(1671,1117012568382709880),(1672,68916741670855888258367620),(1673,9371954918371362455710),(1681,4686035998008135876639),(1686,9445881514501657575622),(1689,1585335794821480533),(1693,7822068058931142991945),(1695,138000857333908),(1696,272378244514564324466885181462),(1697,69823657410009289765077124),(1700,968391031363379333),(1701,564565947730730927420475506820),(1702,68916741666347340694356100),(1709,4686022494356415168604),(1710,127005338443912),(1711,9445881521099733713071),(1716,103366241058949),(1718,37782510954696409709248534),(1721,15385039471619370270793),(1722,1067478469435760772),(1726,1148547662855405744),(1730,1148538315999994054),(1731,881501563393400308432514744324),(1733,544992736026804316),(1734,1076486768202145926),(1735,17181909207),(1739,1153027620231151791),(1741,16711876801),(1748,1139548160517742812),(1750,206716307038281),(1751,9335065929974743072916),(1752,1153060609606852828),(1753,16711950551),(1754,12544240884268099248148),(1755,63140865368410444705342629295335899156),(1759,2040033),(1760,140203236311206),(1761,1153047412648550576),(1764,563003285842878486),(1765,3579091739247999860758),(1766,4686035998008270037021),(1767,990910679573217413),(1768,16711868609),(1770,4686035998005518393373),(1772,887312492832915590),(1774,3579091739247999885334),(1776,4686036004055785652309),(1777,139104933036248),(1778,15237582629113283928146),(1781,139103590695076),(1783,4990042280206309504225034221305990),(1785,140753327743152),(1786,4464580493531580899357),(1790,1035937876733272169),(1793,1148544913740783817),(1794,1031427680908943508),(1796,1153061709118496990),(1797,140202162692255),(1799,77078356052853982623973535),(1801,96218610172040),(1802,9076770979996205965462),(1804,119859720708242),(1807,4686036005155297280085),(1810,77380661308244735987212496),(1816,5152341173534742346508954449985686),(1817,136905774579814),(1818,193528878342238),(1820,1013428677844263047),(1823,15385147560759206117436),(1825,1153061706366836926),(1826,1008926177124515936),(1827,1071983719337238694),(1831,16980582616),(1833,16711753921),(1834,1121517267924459677),(1835,1585320401457192977),(1837,262470492037476332790507159556),(1838,31133566520765789206003734),(1839,4612235510914549817373),(1840,4990042282019735149658621567631494),(1841,1540340480276619286),(1842,1585336894333091871),(1843,8707894637619850805385),(1844,1121513419298078901),(1847,107598235323386772274618404),(1849,972894627567829125),(1850,633901773380077451713015414940),(1854,116010624778388),(1857,1139536614974202025),(1860,1040455773166313607),(1863,120960574890117),(1870,13134550211474074664996),(1872,519972560685230346670207241320874834755615),(1878,954875284611965077),(1884,1315079681447600149),(1886,314474552969101674194794111049),(1887,124826276812127629019258942),(1892,54708505568571484302647369),(1893,12618144960200965808201),(1901,633902378470167539337812926622),(1907,136354542321694),(1908,123158188204128),(1912,141302344679488),(1913,9408843892471847182400),(1916,869264553514098775),(1920,8449478080004202184840),(1924,109955995140124),(1929,1116980128896811128),(1931,1108012517094187174),(1932,136349978918942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721147 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ee3ce880d16e5 0x13fc27d87390295 0x69e0d380008c9f 0x2140c2810001) (w 0xb340004285850a 0xb5e16b8000859b 0x206ec0dd0001 0xa240004287850e)) (q (w 0x32e06580008513 0x2069c0d30001 0x39400040d981b2 0x6b60d6800081cb) (w 0x213ec27d0001 0xb44000426784ce 0xb4e169800085a3 0x20d7c1af0001))) (q (q (w 0x6dc00041b5836a 0x6e613781b8836f 0x20dec26f0379 0xb94000427f84fe) (w 0x1946504800085cb 0x2336cb390001 0x307400042e185c2 0x19fe61580008cdf)) (q (w 0x2346cc070001 0x2e74000468f9642 0x1a965d680008d23 0x2362ca290001) (w 0x309400046cb9832 0x1b6e61480008d9b 0x2175c26f05d5 0x41400046e998fe)))) (q (q (q (w 0x1bfe4728000820b 0x2382ccf70001 0x1754000470d9196 0x1c4650d80008bab) (w 0x238eccc30001 0x169c0004721970a 0x1cae70280008b4f 0x2396cdd90001)) (q (w 0x13740004745952a 0x1d36667800089bb 0x23a8c85f0001 0x323c00047619242) (w 0x1c5e38b80008ecb 0x23b4cd490001 0x24bc000477193e2 0x149e29380008eef))) (q (q (w 0x23bcca6b0001 0x24ec00043b18762 0x74e0e980008f0b 0x23c3ca770001) (w 0x9bc55347959566 0x1f4e76480008f3f 0x23eccedb0001 0x383c00047db91b2)) (q (w 0x1f9656880008fc3 0x23f3cf010001 0x301400041298252 0x1fde5f180008fd7) (w 0x2205c40b0001 0x48c00045878b0e 0x1ff648b80008247 0x2408ca350001))))) (q (q (q (q (w 0x189c000481d927a 0x147e28f80008c4f 0x2411cab50001 0x3a0c00045ed8bda) (w 0x20fe5058000906b 0x13f2106c20d0001 0x60c00044fd84de 0x8e01180008307)) (q (w 0x2116c22d0001 0x9bc39b48319062 0x7d60fa800084df 0x239bca9d0001) (w 0x2a3400048419cd2 0x9ce1398000908f 0x242acb8f0001 0x3c400043a38746))) (q (q (w 0x217e69f800081e3 0x2431ce7d0001 0x283400048659ad2 0xe001800090f7) (w 0x20c6c18d0001 0x2b4000427b84f6 0x21fe5458000815b 0x2064c0c90001)) (q (w 0x1704000445788ae 0x11f623e80008b83 0x215dc2bb0001 0x6a400042db85b6) (w 0x100e20180008353 0x22b4c5690001 0x7c400044838906 0x611e800083e3)))) (q (q (q (w 0x8f64af802f12b1 0x269a441c4ab0769 0x1682045c96f0116 0xa7400145a18b22) (w 0x144b44885839a 0x199c1414889847a 0x1a6c1338668911f 0x22562538d0c9127)) (q (w 0xb4613382d1050d 0x283a44bc6db0b5d 0x154420845658aca 0x13341fa881e9133) (w 0x13e44e38afc913f 0x143c059834e9143 0x2eec6db46df8dbe 0x128464d48a3999a))) (q (q (w 0x192472f48a788b2 0x22ae14f89889153 0x2422173c45905cd 0x30d400a48ad853e) (w 0x3fc1c484a70936 0x3344c78477067a 0xb9c22c84a71d1e 0xb9e22c84a708f2)) (q (w 0x126a23cc6891d41 0x1434281801901f2 0x114015449b85ce 0xf4a015c475077a) (w 0xe0422c802b13de 0x129c2a88653131e 0xae223849b05ce 0x3c19f833d0775)))))) (q (q (q (q (q (w 0x111c015801513d6 0xb9c281850d0936 0x81429e402b894e 0x29c43728330840b) (w 0x53c06442e792c6 0x27044f180008193 0x629a8e570f66 0xcc43f8830705cd)) (q (w 0x24fc37d82710b82 0x21bc41585350002 0x25540a78175030a 0x6064895f0312) (w 0x27d2064c95304b2 0x9c635086bb144e 0x289c4ab88351199 0x78a138c2710cba))) (q (q (w 0x32463a80790472 0xbe44ac81cd015a 0x2274138893f09d2 0x8b2138c6fb029e) (w 0x14ec2bb8b7709c2 0x2084437896303c6 0x8c3fb8079157e 0xc7c44e81cd015a)) (q (w 0x1fec52586fb029e 0x156c369422d84e2 0x18f2138c6730d32 0x35040df860d09fa) (w 0x257c5de896285cf 0x3cc29a8e5c85f3 0x19847568286860f 0x305427485e507f2)))) (q (q (q (w 0xa1e0a786fb14fa 0xee673383b90925 0xa1205cc0050171 0x196c14243bd9002) (w 0x2b2421b8ca08937 0x12dc42c4437911a 0x13f600188ce896f 0x11ec01982170371)) (q (w 0x195c32c8b350b56 0x6e63778d968067 0xa6c2938a4f0cd9 0x170608882848a7b) (w 0x1994341829b035e 0x14f64b7853d0cae 0x100c3da8bd7083d 0xccc2ed834b10e2))) (q (q (w 0xa6c3418aab0667 0x25945e2895309e2 0x25bc017896902c2 0xd2c2198ab6883f) (w 0x15cc23183228bcb 0x241411f824b04f6 0x7c4199894084f7 0x19ec017896908ce)) (q (w 0x14f44b3841f04f6 0x25944b7890505ee 0x278c4e141f182c2 0x2d5c3b2880310d6) (w 0x20c406e876103ea 0x19644b281f112a6 0x259c20f867b0cb6 0x25bc48281610a7a))))) (q (q (q (q (w 0x2b8c278895283e3 0x19ec32c896503e2 0x58429e8967083e 0x241414d896f120a) (w 0x18f4591899083e3 0x1b1c416860d00e6 0x9ec3da881317ae 0x259c2ed834b0806)) (q (w 0xacc4a987fd09e2 0x7c45e889410536 0xbc4b482f70d12 0x259448286a112de) (w 0x2ef44b741f182c2 0x9ee22e8d1083eb 0x7c60f881f512e5 0x15dc416817319c9))) (q (q (w 0x2f424d41f597ae 0x28ec28d8471033e 0x213427981f50f6a 0x176c1a5829b1046) (w 0x2aac55484cb12ce 0x25a45cf8e4f177a 0x25bc0b08965005e 0x7c44b8890508ce)) (q (w 0x7d4146895283eb 0x7c64b781f112e2 0x7c20fac7c91d39 0x39a199c96f0e16) (w 0x2c9c00140e789e6 0x176c15240038606 0x78c4b380e7033e 0x132c2198ced022a)))) (q (q (q (w 0xf6c727828d04b2 0xc4b886f717a2 0x2134416887119ca 0x19ac0bf818502ea) (w 0x25a40f8833314ea 0x5844b2896f005e 0x28ec6da4003919e 0xb9406a828281cf)) (q (w 0x7c6134838282c3 0xa152c29f0005 0xe0e4828333910a 0x107e15284fd1209) (w 0xf041fb841508a5 0x198c25c835b0b56 0x21a40ce84a308b6 0x19c19f43f78a3a))) (q (q (w 0x9ba1ddc3c50776 0xcfc1a183c100f2 0xd6c3378869033a 0x9be25c83f7140e) (w 0x118e5e8863903c1 0x19bc23180330d05 0x6744348a070776 0x19c1e0805307ee)) (q (w 0x28ca019c35b0972 0x14c01988db1042 0x19bc13780670782 0xce1ad84b907ee) (w 0x12e41fb829d0cdd 0xb12019c03306b6 0x12a20cec0150872 0x7320cec19d0882))))))) (q (q (q (q (q (q (w 0x116c229426f835e 0x72c78b42c588ba 0xeee32b8cfc86b7 0xa121fbc6ef1abd) (w 0x9640e640d381a6 0x1c603881cc8883 0x278c4e0853314a1 0x118e29983a088a7)) (q (w 0x2a92251cc470171 0x91c0e644a98a22 0x253450b896e89fb 0x14f62a6881e8a3b) (w 0x15364a4856d1309 0x1aea2b6c88512dd 0xa0a2b9cc1519c2 0x19b613485ab829e))) (q (q (w 0x56a337c1ad0511 0xa0c1448269035a 0x1a320adc0050ea2 0x28ec1a586e913da) (w 0x169435f467b9376 0x108c185809e8b4b 0x61c1718cc5087a 0x1f64141468d82e6)) (q (w 0xc414446c781ba 0x1464363868d010e 0x2cc1a780dd02e6 0x1adc358829b03d2) (w 0xc618f860307fe 0x2194043c1ad0399 0xc40dd818a8d1b 0x22e4059834f0a32)))) (q (q (q (w 0x1b7c18f86030d62 0x164c15783468063 0x19cc31f8e09123a 0x207c1a784351982) (w 0x1b7c0188d010b16 0xffc35786b11172 0xc618f86030bf6 0xd2c2ed81f50f31)) (q (w 0x3a240e641f59b6a 0x14664f480b8855f 0x1b320d5c1ab0399 0x37c0e64603856e) (w 0x176c33e40df8aa6 0x2694278823c8c7f 0x216a33ec5b5005e 0x25ca131c40704c6))) (q (q (w 0x20b2357c963000a 0xa002c82b000a 0x23c0ae46c78cee 0x32ac364408f8a92) (w 0x1b7e0e981cc82bb 0x13343bc814f0a45 0x6240248045057e 0x37407f811702fe)) (q (w 0x1ddc33f83f9094a 0x13360c486de808b 0xa2402f8e130399 0x1b9606c800d006e) (w 0x47c2a481c31cb5 0x5244d8888b0236 0x1ce43e789e312ee 0x250c4068803070e))))) (q (q (q (q (w 0xef41b5887b0d52 0x1a241ef85c712fa 0x3c40428d8f09fe 0x53c16b832d00f6) (w 0x1841448039056e 0x5d44398979003a 0x1b0c659818502fe 0x25544ba808701b2)) (q (w 0x19cc6af43df8dca 0x217c02f8325065a 0xf7c4c080870512 0x7321efc0d9001a) (w 0xa2419586e583c6 0xf7e06c83df036e 0x2c1ef84850399 0x121633781cc87bf))) (q (q (w 0x34123b0c0d9029e 0xa240db897510f6 0x78a3e4c0d9063e 0x7340db806d048e) (w 0x17c427887b12ea 0x1d8407887c905b2 0xf7c51784b112fa 0x34266833312aa)) (q (w 0x9cc3c5400d8312 0x17742ef87bf039a 0x1fc25e8a82836f 0x1ce404781490102) (w 0x1aa440688030e82 0x40c4c086890606 0x4f410d84c709b2 0xadc16b82cd00be)))) (q (q (q (w 0x23e08c8979114a 0xa0a08cc1a70399 0x32cc41784ff011e 0x2b1c0ba8a15030a) (w 0x1d344aa831f00c2 0x32c13485ab01e2 0xccc26681890f82 0x1940e6400d801a)) (q (w 0x5260e481cc811f 0x2bc4a1878712e9 0xe4c26a86630266 0x2be361867503ca) (w 0x19c0e687e71a99 0x20545678dad1286 0x4c24a85291362 0x2bc4bb8a150012))) (q (q (w 0x25f40ba8cb309fe 0x79607f89551ba2 0xaf416489e308f1 0x2bec1f487f10606) (w 0xe244a18dad0bba 0x2bc4bb81e506d6 0x5d407f806109fe 0x37444be8cb3142a)) (q (w 0x344c05b40af92aa 0x36b20f2ca7d182a 0x25d433d82738fe6 0x1774361838f03ca) (w 0x171c21a874483cb 0x25da15ec4950242 0x1bec15e839303ca 0x250c0a786c312aa)))))) (q (q (q (q (q (w 0x60c6a541e592fa 0x73403383890012 0x7941c484950b8e 0x3fc36180af01e2) (w 0x5d418f8ac71ba2 0x8d411d805480cf 0x17c19683250daa 0x4c4318281021e)) (q (w 0x23c08b40af8cce 0x8340e6418384fe 0x60c3778723076e 0x48424c8667015e) (w 0x4bc70c86730026 0x4407f80671302 0x83c27e82b4815f 0x9520c1c6610502))) (q (q (w 0xcc40c1872304ce 0x53c3d180f08307 0x7620f2ccb3056e 0xedc19381cd034e) (w 0x2f437781e50306 0x250c4bb81170bba 0xe241c9804900a6 0x26040978e19015e)) (q (w 0x3fc009801100ce 0xccc0068dd112fa 0x9ca033c4cd12aa 0x2be1a58e9d1376) (w 0x67c4aa872b12ea 0x60e0e683250512 0x7c04b86630721 0x3fc02a816b046e)))) (q (q (q (w 0x60c4bb81490726 0xc943bc818502ea 0x25d20b5cdd112fa 0x60e2ef81cd0a3e) (w 0x37444be832502d6 0xccc257800d099a 0x19c08a8111145e 0x67c2ee80ae82d7)) (q (w 0x9bc4ba40af8512 0x13aa057c289015e 0x391467f80c3017e 0x158439c879b06e6) (w 0x1f343e5836f0ab6 0x3a743bd87d11952 0x25d41a5858d0a36 0x73460f81af033e))) (q (q (w 0x86c27f8afb1302 0x17c196832b01e2 0x177405782b7029e 0xec009806112ee) (w 0x20bc6598a1512f2 0x2be6e8897d030a 0x2bec11d8c211301 0x3c40e584ff00aa)) (q (w 0xadc0a7805f065a 0xa0a0e5ccb30026 0x8ec04b41e58cca 0x52402a83910bae) (w 0x6140ba81cb03ca 0x7346ae805e812f 0x19d41c980970306 0x44408a816b015e))))) (q (q (q (q (w 0x4c03384af145e 0x25546e8897d01fe 0x624199800d099a 0x21bc4e18962801b) (w 0x32c134828480cf 0x2be2e983aa812f 0x5ae0c28d3b1511 0x21d40c1c4f31cc9)) (q (w 0x21b20e5c98d10a2 0x32c336420d9cca 0x12940228166846b 0x2a446a6404581ba) (w 0x20ec56187e7035a 0xe7422b84af00f2 0x13446ae8310846f 0x1674081840700be))) (q (q (w 0x65c0d381af02fe 0x74c11b87f701e2 0x7341998ac30ade 0x13c4609423b801a) (w 0x1e343c787ed036e 0xc2434d890e84e7 0x4bc70a813d0732 0x1d340bf811509ae)) (q (w 0x1cc13980f908c2 0x5d4339823b00ca 0x8dc3fb80f10dde 0x734006856f03a6) (w 0x1b4561413d8666 0x4f60e6813d035a 0x254211dcac30399 0x1e1c0e5420d841a)))) (q (q (q (w 0x292c0ba820d00ce 0x19e43f887fb13c6 0x8dc11d81af080e 0x4f4199856f03a6) (w 0x24a2033c00d039a 0x24943448175099e 0x101c03381e3035e 0xccc11b8259027a)) (q (w 0x342b781cd03a6 0x146c415406782fe 0x289c54487f30866 0x2b8418841cb8bbe) (w 0x21d4106c53b1bea 0x255c428898d0f16 0x21b4106878c8477 0x72c49f89511e12))) (q (q (w 0x8d411b831f0476 0x2044011825902fe 0xfec0c2856f03a6 0x6b60d6819f01e2) (w 0x195432f86951c61 0x1fac3a28111020e 0x198413384d2841b 0x6b40ec82810462)) (q (w 0x8c198820d09c2 0x3c40a783fb0df6 0x342b7833300ce 0x19e0e68259027a) (w 0x8d437d833f0579 0x14ec3dc41ad87f6 0x30f440d41d985b6 0x764494886d1072)))))))) (q (q (q (q (q (q (q (w 0x10bc41b42318d12 0x8c44b18951124a 0x8ee37f82728463 0x9cc2308a930e99) (w 0x8ec118832d0ef2 0x42408a81ad01e2 0x9640bf8175021e 0x15c2b781d3046e)) (q (w 0xccc039806d00ca 0x19c09e81cd001a 0x1bec011820c80cf 0x5fc131406d87f6) (w 0xccc03384e100da 0x342b781cd03a6 0x13cc4244067827a 0x13cc267406d927e))) (q (q (w 0x6bc21281e280e7 0x1cc13241098a4e 0x15bc0e9895f0d12 0x192421980a880e7) (w 0x21f40ec88330a76 0x3c42608023030a 0x4244c488b9063e 0x15bc0e9895f04b2)) (q (w 0x5fc42c84f300e6 0x37444af89a7129a 0x74c0338333046e 0x24d2011c00d0ade) (w 0x732039c0f901fe 0x22e408140238046 0xf9a054c12b05ae 0x45c016806f10c6)))) (q (q (q (w 0x732037c0d90012 0x13e4598413d838e 0x261c05483f70a52 0xb5c02f80f110b2) (w 0x3415b814f05b2 0x8c09588b90ce6 0x264a054c0670666 0x6b628d85db055e)) (q (w 0x224c4c381b903f9 0x24d40d68989036a 0x123c2ba87b510fe 0x67c21981e50a52) (w 0x3c427884850512 0x61441986730b4e 0x1144af88b90222 0x46408141c78256))) (q (q (w 0x22e40888289038e 0x1cac0e641c78256 0x2a40e38aaa83b3 0xccc00680670046) (w 0x13c438880f0838f 0x169c07841e389c2 0x83609588b90ce6 0x8c63da8a3b0d95)) (q (w 0x1214095887f1269 0x3640658934846f 0xf0a11bc12b046e 0x22e44a68a911a1e) (w 0x3fc09780090022 0x113411885748477 0x8c624a84990a52 0x261c0dc8b690e45))))) (q (q (q (q (w 0x264c0fa8989036a 0x8ec21982310726 0x834339819f04fa 0x4ec0c288330dde) (w 0x440bf80ff025e 0x257c0f181c7046e 0x5d400680a9008a 0x4ac45c810f017a)) (q (w 0x4ee03383330046 0x8c40298cd10399 0x4ec11d80ff0866 0x20cc1068673021e) (w 0x78c0e38237030a 0x34054804512be 0x19c19980230256 0x1244478498801b))) (q (q (w 0x3fc0068045822e 0x19cc05481c7046e 0x3619980670046 0x2962011c0ff0089) (w 0x3c43708a190062 0xc33980228063 0x34cc0d687b48047 0x26240cf803109e2)) (q (w 0x734395828903ca 0x6b2022c9110a52 0xa240f28989033e 0x19e3da81cd0e56) (w 0x24aa054c4f11a66 0xb0c03d864f0186 0x5f41278859013e 0x2f5c1e484291066)))) (q (q (q (w 0x266403083dd0afa 0x124026806709e2 0xa0c3338267093a 0x14bc27880ff0076) (w 0x19cc00b80a90a72 0x2f5a024c9110062 0x21f40b9883300ce 0x244401884f10092)) (q (w 0x25f4252895f008a 0xc0118aab0956 0x9dc05c4023801a 0x1161238c1e8063) (w 0x564206822706a1 0x21f43da820b05fe 0x372c5a58ab9139a 0x34cc6f08c551ab6))) (q (q (w 0x13c4499899902ea 0x269c2998689089e 0x89c26d84ee8093 0x2ae410582a3081a) (w 0x378462a8d5b1696 0x14cc344844f09e2 0x1984141404d8186 0x1ee0d3859c80cf)) (q (w 0x30b419840a9839a 0x1bbc08c898703fa 0xa240cb80670ef2 0x21ba087c28304ce) (w 0x1312095c9550a6a 0x305c494413b8dbe 0x312a0acc2cb124a 0x56403b886f125a)))))) (q (q (q (q (q (w 0x764688895f034f 0xa24240810b188a 0x199c0068175021e 0x216427c84ce8217) (w 0x45a0d6c68910fa 0x34240810b0276 0x4141ad81fc8217 0x45c39581b51bfa)) (q (w 0x22c26281590596 0x34240810b08ce 0xa240cb81e50ef2 0x22e1338175021e) (w 0x16c16781cb127d 0x302085c4810a16 0x42c4be887d01e6 0x305419884e105da))) (q (q (w 0x2e437d80770d7a 0x99c12a808b01e2 0xa240cf819700ce 0x34087818502ea) (w 0x257c02489888117 0x22c141404992fa 0x69c0e985688117 0x340ba810f03b2)) (q (w 0x22c08a8289005a 0x25f40d689a68217 0x5d40bf810f0216 0x1940ad84248217) (w 0x3c411a86fb0ae6 0x34045802d0216 0x1de438580670512 0x7340e98954805b)))) (q (q (q (w 0x344c08873182e 0xc0c079846c8117 0x321a085c86f1386 0x134532411589e2) (w 0x160c63a88610142 0x18443c887d0e06 0x13ba026c00d08a2 0x82c151840d0b72)) (q (w 0x13418280491b16 0x378470f8ab91692 0x42c22784f1022a 0x208412c81d3037e) (w 0x1204672872b0cde 0x394c0ba808b001a 0x1260e6810f005a 0x220452f80f31bb9))) (q (q (w 0x22c672804900ee 0x5d400682890902 0x8b41a74049821e 0x2ddc41085730ee2) (w 0xcc43338267063a 0x2e437d80ad0b56 0x394c0ba804901e2 0x19c0068481005a)) (q (w 0x6240878289032e 0x190c721844a805b 0x61412a8621160e 0x27042198a3e8093) (w 0x61429a8adb1066 0x101c006817510fa 0x3c416c897d129a 0x119c0c4802d029e))))) (q (q (q (q (w 0xf84024805e809b 0x3402682cb076e 0x62401682cd05ae 0x1812024cbbd0d86) (w 0x17c421488d1080e 0x264431e864308fa 0xb6415b805f0c42 0x95416b814f01e2)) (q (w 0xb342338049131e 0x35b2024c189005a 0x21bc203804d81e6 0xadc00689550256) (w 0x1b7c0a780f105b2 0xb4024818902ea 0x2ae436f84068093 0x53c07882d9056e))) (q (q (w 0x13e4026405f801a 0x339402f885d1102 0xb6415b800d0902 0x3c4045814f01e2) (w 0x6240ba8049029e 0xb6016832d005a 0x12616589990051 0x2704026cadb04c9)) (q (w 0x2f44be86290f26 0x6241ce83db005a 0x17646c5405f801a 0x3244ab812b04c6) (w 0x342408a7b12aa 0x11f40c480dd01aa 0x263c016817507b6 0x492045c1cd073a)))) (q (q (q (w 0x1240548583182e 0x5d404580b900be 0x341ed8ac304fe 0x1e41ce85b5005a) (w 0x17e4c781cd08fa 0x194668827f00f5 0x1f3c62681cd037e 0x29ec0068a270fe2)) (q (w 0xb43a8805f14f2 0x53c4fa8cba80f7 0x22e01680dd01e2 0x22c050c4f902d5) (w 0x6244aa8a6700f6 0x29e453d85dd01ba 0x1eca03dc02d00be 0x20ac1768e571d7e))) (q (q (w 0x1bec05681850662 0x14cc1d080f1029e 0x29ec2ee807b12c6 0x29e4533898f00c2) (w 0xb406e895500be 0x378a03dc00d0312 0x2b408880010652 0x17c4c7814f0996)) (q (w 0x1c0401680dd001a 0x5d4437400180f6 0x3c41318689099e 0x6244aa80d50002) (w 0x2b7a000c02d01ba 0x44b1808b8222 0x601680dd00f6 0x1ee05c840716e9))))))) (q (q (q (q (q (q (w 0x1e4c4e08ef91355 0x2f403d884f08d2 0x113c01680dd01aa 0xf6c1b881890002) (w 0x22c4c0407b801a 0x3392045c189005a 0x12040ba811115be 0x27044d5802d001a)) (q (w 0x1ec04586290f26 0x4227802d017a 0x2b0a03dc3db001a 0xc446fe8065035e) (w 0x344a6878d0596 0x16d401680cb01b2 0x17e03d800100be 0x7344c482590211))) (q (q (w 0x17c03d85dd0bb6 0x22c16582648117 0x1e4c4e089ab0a6a 0x113c01680bd0c52) (w 0x17c03d800d0002 0x22c1be897c8117 0x624000807b00be 0x7244c14001801a)) (q (w 0x96456181e1035e 0x6dc0e680650002 0xb406580d90bbe 0x101c5ac883c80bf) (w 0xb406e80d512ee 0x29422780b90002 0x7244104065801a 0x196032807b839a)))) (q (q (q (w 0x250c0368b590e61 0xb406e80d500ca 0x34052805f089e 0x2d640ba886080cb) (w 0x29403287c1080e 0x32c06e80d501b2 0x3405c844f005a 0x624026897c80cb)) (q (w 0x216423487931382 0xb406a80bd00ca 0x1240e6404d801a 0x2552024c00d009a) (w 0x192c07881890142 0x8f45338a7900be 0xb406e8001001a 0x1d444ac807b0092))) (q (q (w 0x401680dd0092 0x21da026ce530093 0xc6c4cb83ef02f6 0x2f423487931382) (w 0xbc42980dd12b2 0x401680d50092 0x27a44a3405f801a 0x22240788959009a)) (q (w 0xb433b848101ba 0x402f8977001a 0x1a02006c049005e 0x343758e330222) (w 0xb40008049005e 0x5fc2024001863e 0x444080f30e3e 0x5d40178519132e))))) (q (q (q (q (w 0x3652984f107b6 0x2c22016ca53144a 0x1f5440b85bd0b6e 0x1e843d28b41026e) (w 0xfbc2a38303160a 0x1261b8825f089e 0x124439817113c1 0x40178dbf12ee)) (q (w 0x1260168689001a 0x27fc6df80b51285 0x34233831f0092 0xa006c1cd005a) (w 0x19dc006802d9ba2 0x3405c802c801b 0x1c045b1400d8cee 0xb6248800d12c2))) (q (q (w 0x1260168a6d07c9 0xb9c183404d851a 0x964437812b01e6 0x16342ed81cd02ea) (w 0xe741b884cb12ae 0x8f40c4895507b6 0xc02486f7009a 0x3433b8001005a)) (q (w 0x212c2998dcc805b 0x36fc676817f12aa 0xb400082f91b36 0x2fe2006c677001a) (w 0x32016c0f30bfa 0x163c0ce400d94da 0x112024c09d0a0e 0x12400081eb037a)))) (q (q (q (w 0x12614e8000808b 0x1360298af90399 0x15ac18f84c10fdd 0x5d402a842300bf) (w 0x19cc4d388a1134a 0x10cc0bf8859057e 0x20cc0c4897d129a 0x3fc0008529030a)) (q (w 0xcb435f4065801a 0xd9c2fd806d8d72 0x9d42cf407b88ee 0x184439c89bb06e6) (w 0x15e462c87bd0f6a 0x26242ed858d0606 0x1adc5bb81cf075a 0x266403085f10d62))) (q (q (w 0x22844d2887d1326 0x44a68433134e 0x22e27081bf001a 0x22c18f84c100b9) (w 0x17c200841700f6 0x269c45089a500ca 0xafc09086730b8e 0x4c0008529009a)) (q (w 0x5fc42c8117017a 0x2534219817506b2 0x34419818912fa 0x732026c0ff030a) (w 0x35d42d4805d83be 0x26942c5847700da 0x269c181853b164e 0x277405b8a9b0ca6)))))) (q (q (q (q (q (w 0x216443e897d009a 0x5fc0ba800d0002 0x13602480ff0312 0x26940198045022d) (w 0x5d443e8303164e 0x5fc42c818912fa 0x269c24a85290002 0x226c54882bf0ce6)) (q (w 0x73400680ff0026 0x2ba009c04d0092 0x116257848101c2 0x16ec5f584150c85) (w 0x13637785ef0c32 0x1584312865d019d 0x1aec34b825480bf 0x113c5c940658c8a))) (q (q (w 0x50c4b280f100db 0x1be4254407b92aa 0x28634985ca8117 0x2a603c84af0755) (w 0xcf2056c6ed1c49 0x5e19e801705aa 0x7b4000800d12d9 0x1eec02d8934815f)) (q (w 0x5c057867f1082 0x2be4c783410f5a 0x2bc36080a90399 0x263c1e983cd07b2) (w 0xf341ec80a30f5a 0x1e2a051c98f07a6 0x5c1a185df1482 0x5fc0c1801a8153)))) (q (q (q (w 0xa843d5817510c2 0x1e3c33c87fb1496 0x1eb405180a9015e 0x7c235801a816b) (w 0x1e3c1a0833f02fe 0xf6405786c10ce6 0x263c1e983cd0f5a 0x7e15087aa8037)) (q (w 0x2a405a87b10036 0x7a00dc7ad0146 0x6e00d87c10312 0x1b0400d8ceb103d) (w 0xf343d683d9015e 0x1b0200dc98f07a6 0xf343d683d919d6 0x7e057898f07a6))) (q (q (w 0x44a051c4af0581 0x105c44f40a98d3a 0x2d65a680b8815f 0xed2064c78309d1) (w 0x12e450340cf8ce6 0x42618681b881c3 0x220a085cd330171 0xac459410f8ce6)) (q (w 0x44e30883008223 0x2c4a08ac1c30d4d 0x1b2c53d41218bc6 0x10602080b8824b) (w 0x144c31f86a31235 0x15340e680290b1a 0x3a7418c839d0b2a 0x113c3d787a11376))))) (q (q (q (q (w 0xa61a580b90bb6 0x732095c2530399 0x9240e641378496 0x50e0eb81cc8277) (w 0x73203cc0790399 0x7140e6406b80d6 0x5660ea81cc829f 0x7320adc1db0399)) (q (w 0x4462416b83c2 0x7c49a801b02e3 0x7e13785ae8037 0x12bc0bdc0790781) (w 0x5c614e81708307 0x16346268ad51cdd 0x67625c817a832f 0x1ec45e385190f75))) (q (q (w 0x5ec342878d0dce 0xf34502878f067e 0xf6435080170682 0x24d46df87c1131e) (w 0x1ec20bdc01b02e2 0x1e341b880b5177a 0x5ec25884c30f76 0x36fc3e08a050f1e)) (q (w 0x1efc00d86a1002e 0x263c1ec83cd0682 0x5e0b88935005e 0x173200dc2c3168d) (w 0xd0c30c8337067e 0x2d63d886710f62 0x242a0b8c4471129 0x7f20bdc02f001a)))) (q (q (q (w 0x29f20d3c12b026e 0x12e425641ad8982 0x1e41e141af8012 0x6de2a8853c836b) (w 0x5a009c08f0025 0x2a1c56241b9819a 0x361428480c6838b 0x5a063c8a7038a)) (q (w 0x17da07bc0fb01ee 0x2e2c0a3412d825a 0xe2c0a485d0838f 0x45c185818a8393) (w 0x7364f28e728397 0xf1404c83fd013d 0x110c1e581e902d6 0x7a437240998316))) (q (q (w 0x73e6f782be813f 0x4e00484590025 0x1e120e9c26f0509 0x18d42d641d584de) (w 0x118454841d78dca 0x73e22c81ce83b3 0x74e2ea826903a5 0x126a0edc29b01b9)) (q (w 0x2c0048cdf0536 0x19640ed8d1108f6 0x2e0068907178a 0x2a0edc00d04d5) (w 0x1a0a005c1db03aa 0x213a0eac26f0b0e 0x1ee05e80d500f6 0x215c15b84ff1009))))))))) (q (q (q (q (q (q (q (q (w 0x2604344807b0ef2 0x3448386830cd6 0x25d401480f312aa 0xbc4bb848103aa) (w 0x255422780b91286 0x34483829b0016 0x1b945b8805c8017 0x77e14d826e83ab)) (q (w 0x241c0798c4f14c5 0x255422780b9001a 0x1b920f0c00b0976 0x78443941e38256) (w 0x74404781e283c3 0x56a0f5c1eb005e 0x1702095c1eb0256 0x53c0fe81eb84ce))) (q (q (w 0x7b404b87c083db 0x3448388a50536 0x172095c12b0016 0x4ac04b8017011e) (w 0xf8c2a5412b83b6 0x1a2c1d3836f16da 0x1e043cd8b5d0d12 0xa544e087cf0fd2)) (q (w 0x39bc0cb87c30f96 0x16342ed80290696 0x248c0ed826f12ea 0x25dc4a1837112f2) (w 0x255405c844f005e 0x7840ab800b0976 0x4ae095800b833e 0x244f2800b03a9)))) (q (q (q (w 0x752005c02f0256 0x12040048a7f006e 0x2c2618079005e 0x14c31c83c28257) (w 0xbc02e86e503aa 0x55e261868500f2 0x55c00681df120d 0x1ec23941db8016)) (q (w 0x45c10781bd0d06 0xe6c029805102d6 0x241c0178d4d0516 0x55c2618079001a) (w 0x25fc4f3887280a3 0xadc27086b50ff2 0x37441f8651022e 0x196c33589810536))) (q (q (w 0x76c0288b110cb2 0x1a1403c800d120e 0x1204005812b0986 0xa7400089068017) (w 0x2c028c97d053e 0x1ee2cd86ac8017 0x4fa035c06b013d 0xfd431b412b8ce6)) (q (w 0x180405086b90d8a 0x252c2c940a18d26 0x55e30c81c8827f 0x11c0fe81190dc9) (w 0x6c43214047829e 0xbac08441b18c3e 0xcc40ba82608213 0x3240c841c985ba))))) (q (q (q (q (w 0x9342fd85e714fa 0x76e09e8f168323 0x3c00a8019002d 0x562888505001f) (w 0x25200cc5511271 0x194c2aa872f0466 0xe3421384ab030e 0x111465040958aa2)) (q (w 0x7860d3864083bf 0x7b6346887f0f55 0x43c056888703bd 0x1c9404140ad8956) (w 0x51c0a5811f004a 0x20e21d862e804b 0x39820efc26f0b65 0x82e33985530bd2))) (q (q (w 0xe244138cdf03a9 0x111c25381b500f2 0x2d84115420d866a 0x56a107c619153e) (w 0x10ec0074227808e 0x11041ab8b070457 0x5a116c61907ae 0x85c372423193ca)) (q (w 0x201c48142138426 0x8ce0058964842f 0x124a11ac1190815 0x1b6432f80b71b1a) (w 0x4fa05bc6730dae 0x1f6448e866905a6 0x284007855b08be 0x1a4c05986e10e1a)))) (q (q (q (w 0xcea09fc673131e 0x9bc44b8289068a 0x89c11886e4846f 0x35420582d1026e) (w 0x4fa118c26f012e 0x242c2ee8217053a 0x1e8a09fc29f1202 0x210c05e832f0c06)) (q (w 0x24241378231046e 0x1774446829d0fa6 0x240c4858dad0fe6 0xa7c09f89131202) (w 0x1b8c00a413f9dd2 0x19cc2a986ed0156 0x4a611a81288157 0xa7422681df17b5))) (q (q (w 0x149410583f907fe 0x138405581810106 0x1bb4255810f015a 0x19dc2cb8553111a) (w 0x36b43f98a3b027e 0xa7c48089031216 0x21c00b40ab8092 0x2b607f80f903aa)) (q (w 0x76209fc11903c5 0x3f42b289df00de 0x1be25786730146 0x4bc06a8099086d) (w 0x12bc056806f022e 0x2ac14f888d00f2 0xa7c10b406f853a 0x2aa056c06f0133)))))) (q (q (q (q (q (w 0x264056812f841a 0x27145cb83f28133 0x1ba056c4f11476 0x263c118406f825e) (w 0x1f6c1558280825f 0x18c402581a702da 0x4fc02e86e5009e 0x219c03c81d51de6)) (q (w 0x2a64227898f16b2 0x244c04484f104de 0xa7c3098905120e 0x1bc04c829d0156) (w 0x2ae14f85968133 0xd8c33b806f0132 0x17402981d480df 0x7662ad800e8133))) (q (q (w 0x17fc37283b90b65 0x156c22f81030356 0x11040ca8b37001e 0x1ba0f1c6730dde) (w 0xd7c02240498092 0x5241c380790306 0x3614209406f8bc2 0x1e42578199008a)) (q (w 0xe1c30c8e4702ae 0x3a022ccdb0cc6 0x1864377827100be 0x60e378822c80bf) (w 0x1b840508271001d 0x99c14241998166 0x9bc0ed832f03fa 0x8364c785910352)))) (q (q (q (w 0x2d2116c2670501 0x3c2118c76700e2 0x8d633886190332 0x240410687d31211) (w 0x263c11a829f008a 0x8d6024829d0ce2 0x8de09b813d02d5 0xbca11ac2351dd1)) (q (w 0x2d211dc2350172 0x76c70181fd03ee 0x6a4137841b0b42 0x55c33886c30b22) (w 0x2404106815e816b 0x14d45df886682bf 0xadc0f641a98a52 0x2714018859b0d5a))) (q (q (w 0x24240ab84f11476 0xc43da810a8063 0x4fc11b81fd0352 0x2d430c867100f2) (w 0xa7c482821702be 0x124338898f0476 0x8d41198235053a 0x1864583805e8063)) (q (w 0xc202fc4410dde 0x2aa018c29d0002 0x1244c7867701be 0x12401881830062) (w 0x34b40d38b5e8063 0x19c42ac8bbf1346 0x12637683d70c32 0xc414f80011205))))) (q (q (q (q (w 0x5043a54031853a 0x762055cc8307ba 0x1b8466080b30142 0x448441418ce6) (w 0x1d6224807482bf 0x1bb41eb8891001d 0x141c00741838c32 0x1a405981f90353)) (q (w 0x5540b341d98ce6 0x33c13683f90a46 0x129433f877701ba 0x2b220b3c4590ce6) (w 0x7140638a9101a2 0x31e4c788a70942 0xec4134803f02c5 0x164c5488795018e))) (q (q (w 0xcc3b4826d0926 0x76422c86730942 0xa740ec8167131e 0x62a01fc98f0062) (w 0x337c178806b80d6 0x49c0e9800f002e 0xd6433f80dd02ca 0x31e02f8459094a)) (q (w 0x23241dd81db16d1 0x31a068c98f0c32 0xa7401f80310f22 0xfc7058030807f) (w 0x1a6c0d381b0807f 0x1164105861f0da6 0x1bb4339849f0056 0x263c06f40c7931e)))) (q (q (q (w 0xc401f80c701bf 0x31e06d8016807f 0x116425280dd024d 0x156c007829d01b7) (w 0xfe018803f0ac2 0xeca093c079075d 0x183c5104163874a 0x3a0b2c5370856)) (q (w 0x18f432e862303e6 0x1a417141678c8a 0x6c64c7867303f2 0xa9c0588019001d) (w 0x13c448941c58df2 0x59a0ecc903120e 0x258a0b3cdb10bf6 0x1a540b341f394b6))) (q (q (w 0x130404e84411b62 0x4c0dc409d931e 0x1164671822f1b9e 0xd340b3c48112be) (w 0xa6c48884e102fe 0xa6c488818912fa 0x13e472789128373 0x6e400689070962)) (q (w 0x393c0ec41f78536 0x13840fb88431caa 0x6e4006829b0962 0x162a0dcc1b91b7e) (w 0x110404e85fb1be6 0x3a04ec31f0982 0x6c20fbc5170a12 0x3a0d8c0b30b16))))))) (q (q (q (q (q (q (w 0x263c0fe41f994d2 0x85e4c78b6883fb 0x1b12117c98f05c1 0x263c3864235931e) (w 0x91e4c787208477 0x350a124c98f1591 0x263c1d8424b931e 0x93e4c787e0849b)) (q (w 0x273a129c98f0fc9 0x263c1084255931e 0x9664c786308423 0xd82081c98f0205) (w 0x263c1434261931e 0x9ae4c78a9084c7 0x192026c98f0099 0x263c0dd4065931e))) (q (q (w 0x2864c780a08377 0x4a20f1c98f03c5 0x263c0d34129931e 0x89e4c78226834f) (w 0x782107c98f041d 0x263c09541e1931e 0x6464c781908257 0x662023c98f008d)) (q (w 0x263c05a4199931e 0x1264c78048816b 0x4420a0c98f0281 0x1be405881e70492) (w 0x1dcc0394111894e 0x338c22c81cf019e 0x5a0e7c6730902 0x1164009889b01c2)))) (q (q (q (w 0x92603c84af12be 0x1cfc74e81a10eb5 0xa643ae875f1376 0x1cf40c281bf1066) (w 0x7341a2803701d2 0x344434f801d0442 0x14ec18182610bb6 0x27443e858b1312)) (q (w 0x1104009817502ce 0x253442c89331332 0x338c22c825f1222 0x264c4be848112be) (w 0x278c4e18264803b 0x6fe4d28afd1006 0x25f44888859003a 0x1fc324855c803b))) (q (q (w 0x2d4c08f811d07d6 0x278c0a3814b08e2 0x1ed43d987391476 0x31421985750f7a) (w 0xfd4032414b8a76 0x26242fd81ad1cea 0x244415b827503ea 0x130442c80c508ce)) (q (w 0xc0c0c288330296 0x24cc0dc817510fa 0x1964be88591222 0x70c1ba81630b85) (w 0x11c45a981010c9a 0x1ed43e88a4d007a 0xb1c57e80ad1012 0x26640dc8065134a))))) (q (q (q (q (w 0x744be8859018a 0x73a00ec993129a 0x120467189110026 0x4e00e89a70362) (w 0x4ac19884c9076d 0x196220803d8dde 0x4060ad8b1f0dc9 0xb8c52587271b85)) (q (w 0x9e408187590a52 0x6e4080819f0356 0x40622086ef04be 0x3bc1ba80590085) (w 0x9438a808d0382 0x47c08d83c91716 0x1dfc2f9814706de 0x1e6445187390f9e))) (q (q (w 0x68c0d0879d0f26 0x16346da834b0bb6 0xb1c080898903ea 0x21f403289a50212) (w 0x24cc4cc81b902ea 0x216406289111326 0x744d3801312be 0x2ea009c97d129a)) (q (w 0x186c1c68643015e 0x11044af81670b16 0x262407387b4803b 0x119c06281910aea) (w 0x20cc29d8433003a 0x13040ba818510fa 0x269c4be88590372 0x269c0df891100be)))) (q (q (q (w 0x25f4488885900be 0x532009c94d0026 0x624009401d8b16 0x66a009c29b1222) (w 0x186c04a40258856 0x1d3c10d81d08087 0x47408b87130f3e 0x51c07480ef01d6)) (q (w 0x1f439d871b17fa 0x1d543ac807f0102 0x17e12f82790eae 0xcc40de80090831) (w 0x20cc02f82b70192 0x6140e48467018a 0x2c9c4d286fb0492 0x266449981b90606))) (q (q (w 0x1104372819f02d6 0x21f44d3853b10b2 0x4c257807902ea 0x2445d884480bf) (w 0x78c01e810903a2 0x110403c816b00be 0x25f44888013095e 0x52411c40098536)) (q (w 0x110403c86e502d6 0xa6c00980091222 0x24440bf8a330312 0xe040da40098536) (w 0x38e2009c4af0872 0x1434007403d8956 0x265e3800880bf 0x20ca032c53504c9)))))) (q (q (q (q (q (w 0x1ecc72b807d830a 0xc0c4a68065101e 0x236488817510fa 0x7240de8c450399) (w 0x23425c80790dca 0x1104260896f0d86 0xd3c488809d02ea 0x10b4187408d8012)) (q (w 0x18b43d28bb70faa 0x253428e825d06e2 0x6f204ac96f1266 0x65437281af003a) (w 0x9544c9809500f2 0x262442c808d134e 0x110404e817f00ca 0x241a7896f1222))) (q (q (w 0x1964d2801d8982 0xfb42068b810241 0x292c28e848b0c12 0x202c4e089e308a6) (w 0x24cc27c8afd1006 0x25bc4d38533129a 0x181c372408d8012 0x1bbc2208619009a)) (q (w 0x15d4219807c809b 0x264c28e89c10f66 0x1aaa026c94d009a 0x121c4c986490c32) (w 0x1ecc4e289c10a3a 0x20cc21985750f6a 0x234377804d0616 0x253422086a109f2)))) (q (q (q (w 0x25bc0ba887d0a6a 0x2162026cba50012 0x21f40bf89a71baa 0x84c31e407d82ea) (w 0x1bbc22086190eea 0x67423a84de811b 0x13c0298139022e 0xcc436881d10022)) (q (w 0x7bc10982150c7a 0x1a6404681af037a 0xcc093881f058a 0x1b940b580090972) (w 0x1bbc220819500f2 0x257a029c17f0212 0x216427c805317fe 0x21f429a807d02fe))) (q (q (w 0x244b7804d02ea 0x13603286a11222 0x25bc02684e31221 0x27dc00e404d8012) (w 0x2444004896f02ea 0xb1c5d2401d934a 0xa6c00e8911009a 0x13606680c6803b)) (q (w 0x14e27c88a91695 0x19629f811f0ec5 0xa6c488801d1731 0x1f6287834e803b) (w 0x2432046c00d0acd 0x3448a409d801a 0x2ee0068902815f 0x1c60388767002d))))) (q (q (q (q (w 0x219a062c00d1201 0x1bcc5cd400d801a 0x32629584e4818f 0x31c0b78dcd1085) (w 0xc299801d0e02 0x2bc15980cd8012 0x31a073c01d0176 0xdc429982b3005a)) (q (w 0x5ec05780e7001a 0x7400480030176 0xb600e8bbd0536 0xc3a05dc27b002d) (w 0xb7a073c52b0a62 0x210c52580d71c6a 0x344e18bd9102e 0x3340d786590d12))) (q (q (w 0x2c440198533018e 0x2bc5e88079024e 0x24001802f018a 0x27f414d801d07b6) (w 0x741ed8b65005a 0x27f400e8789005a 0x36fc119400d805a 0x2400e800d005b)) (q (w 0x1464046801c801b 0x2ef400680090006 0x74004802d003a 0x1e2402080ae805b) (w 0x34004800300c2 0xb406284c3013a 0x24001800b003a 0xa7400e8dbf0536)))) (q (q (q (w 0x17442048be68013 0xfc4c0400d8b9e 0x1114115401d92ca 0x14b40bc874a805b) (w 0x6a2020c1dd191a 0xc4357408d8a2a 0x29402d8abc813b 0x258a057c50b1582)) (q (w 0x15b448240c78062 0x22bc281805e819b 0x3822019c03307a2 0x1e40b8405f841e) (w 0x10ec2ab805e81af 0x7e202fc6ed0306 0x28e25780fd0146 0x2413786db1bd5))) (q (q (w 0x24078800901ba 0x3be004841e81d7 0x24097885505d1 0x40e00481f08203) (w 0xa2414282670201 0x374000826f0db6 0x3ae00480eb0d42 0x19622a84ed00c9)) (q (w 0x34e004826901a5 0x5a080c137044d 0xd409b82270196 0x1b3436d823505a6) (w 0x9bc2fd8deb03be 0x2a40c540358012 0x7540078063034e 0x1e454c80990dca)))))))) (q (q (q (q (q (q (w 0x4bc137801300de 0x1272031c4af0012 0xadc1978663165a 0x69c1338281050a) (w 0x23c07f86e50132 0x9bc2c3820d080e 0xc7c097852100c6 0x2434480eb0ade)) (q (w 0x5c4f281d480df 0x1bc14f89a68153 0x18c2c3820d0152 0x3ac09780970a42) (w 0x242b7831f04de 0x24077803501e2 0x1ed405e80ac80df 0x20cc1338bd7050a))) (q (q (w 0x23c37281e9034e 0xb0c4a6820d0152 0x25c290885900c6 0x19cc4af84f1025e) (w 0xd4078806f0062 0x9bc18f856f01d6 0x7f2037c00901de 0x1a3c0a78235045a)) (q (w 0x2404786e500ba 0x17409e8234815b 0x5c05489e50d1a 0x2b60048097015a) (w 0x4097852100c5 0x189a031c00901d6 0x2413780eb04c6 0x2092031c56f00c6)))) (q (q (q (w 0x2a461e808f013e 0x25c48083651086 0x161c1068001025e 0x3c400480eb04de) (w 0x404054409f8012 0x1b3404b823505a6 0x161c106809f1bd6 0x2413780eb00c6)) (q (w 0x2442031c06f01de 0x1bc031809f8002 0xbdc64340638012 0x1be05c84f10a66) (w 0x5b414081351971 0x9640d3804b0fb6 0x1b9402e8aa301f6 0x1e454c80a9027e))) (q (q (w 0x241378097016a 0x20cc52381248097 0x23c07d8173022e 0x13142c3820d0152) (w 0x9bc04b804b129a 0x113c5ac887d0ade 0x1bc4d380b909e2 0x18c24080eb12be)) (q (w 0x191a025c009053e 0x113c09788431bca 0xc448a86890a66 0x3ac00089030172) (w 0x27c02580630012 0x75a025c0090096 0x195c004826f00f2 0x12c5e884c30d06))))) (q (q (q (q (w 0x146403780c480c7 0x1b940f581a6813f 0x161c0548683011e 0xbc075826f012e) (w 0x12e03180090096 0x257a031c0b90d8d 0x240c6df80b5853e 0x12c07589550002)) (q (w 0x2414040c58012 0x42600482848203 0x38a08dc0090511 0x2406540e38012) (w 0x36600480d88197 0x9a2072c00901c9 0x240d2411f8012 0x4ae0048266824b))) (q (q (w 0xb9209ac00905a5 0x2432841398012 0x52e0048a7a828f 0x19fa0a6c009045d) (w 0x24348415b8012 0x59e00486a482c7 0x1b6a0b6c0090469 0x2437441718012)) (q (w 0x416004810482eb 0x1c120bcc00906fd 0x2411d417b8012 0x60e004871c82ff) (w 0x1cb20c2c009048d 0x243a641918012 0x67600487648337 0x1da20d0c0090e2d)))) (q (q (q (w 0x243bb41a38012 0x6a60048778834b 0x1c220d5c0090499 0x243c241ad8012) (w 0x6e600487d2835f 0x93a0dec0090fb1 0x2412941bf8012 0x72600485868383)) (q (w 0x17b2091c0090245 0x2440e41cd8012 0x746004883e839f 0x2b8a0eac0090e6d) (w 0x2442341d78012 0x77e0048d8683bb 0x54206ec00901b9 0x2443141518012))) (q (q (w 0x7ae004887a83c7 0x632078c00901e1 0x2415d418d8012 0x7c600483a283df) (w 0x100a0fac00909b9 0x2406a41f98012 0x84e004848281ab 0xef210ac0091125)) (q (w 0x240b042218012 0x89e004849a82c3 0x2115c00904dd 0x2443f40018012) (w 0x79600481e4845b 0x21a033c00900cd 0x2401140878012 0x46600481188047)))))) (q (q (q (q (q (w 0x4ba04bc009012d 0x24050412f8012 0x8be004868c8143 0x4fa094c0090251) (w 0x240f6413f8012 0x7e004801e83db 0x74a11ac0091d71 0x2402341d38012)) (q (w 0x5060048140808f 0x6620afc00902bd 0x2410641998012 0x2600480da841b) (w 0x8ac04b843f0151 0xd601a80f081b7 0x241c5e3829f12f9 0x1602119c0010466))) (q (q (w 0x36c0e4832f0cc6 0x174027809901d6 0x8ac04b80a9011e 0x1762238562809f) (w 0x25345f789f70e3d 0x269c376805d0392 0x165c05284ff00da 0x36fc02780ef096e)) (q (w 0xaa415680bd0466 0x69c09581010212 0x2a404786e50132 0x3ac000812f012e) (w 0x31411585b50096 0x3ba44be404f806a 0x25dc017805080bb 0x832025c04f0096)))) (q (q (q (w 0x14618b867501d6 0x4027829f1216 0x12c05280ef0096 0x1444c9406d818a) (w 0xd142e440519b66 0x3ac097801f096e 0x17c4d38591089e 0xd402880031b7e)) (q (w 0x36fc0278993018a 0x36fc488806d0096 0x7e025800100da 0x20ca01ac18910cd) (w 0x4ac0fe404b82fa 0x1466df894c809f 0x17e1f28063069d 0x25f2036c0c712bd))) (q (q (w 0x25e005801d803a 0x17e1f2809d00bd 0x78204ec0011205 0x1adc0c58623087a) (w 0x8bc0b681350d6a 0x37422c80131a22 0x31600f81a5011a 0x4c6888155045d)) (q (w 0x7dc25280dd08b2 0x2162009c01f034a 0x12fa063c29f03fe 0xa7c43e40db85ea) (w 0x31c40189e301b6 0x219a06dc1a509c2 0x1a2400980db099e 0x36e0d284e101e2))))) (q (q (q (q (w 0x129406d8aa10189 0x4cc00740c588b2 0x314152890481b7 0x2d4481405d80ba) (w 0x196c0ce405d80ba 0x3f454b8d110146 0x3740ad8009094a 0x257c051c01f08b2)) (q (w 0xd7401c40c5853e 0x5cc07b8085010e 0x49c08b813f02de 0xe606e84b900f2) (w 0x2412042c0c50549 0x17404289030146 0x394043810880bb 0x241414f896e810b))) (q (q (w 0x36413589d2818b 0x12bc03c81170196 0x13842d240e5803e 0x48c0ba8067033e) (w 0x3ae4dd80d50272 0x3432077c74703bd 0x2a43728171031e 0x3e403980d9010e)) (q (w 0x12bc03c80e501fe 0x1ed43248d728153 0x2532080cc550aee 0x11c0b541098152) (w 0x4ac00b81a7011e 0x4e40b081cd045e 0x11e4be84f101e2 0x11c080853b1e31)))) (q (w 0x262402e84670212 0x7c14f897d05ee 0xa7c2338108808f 0x1664077410980ba) (w 0x26ec28d87c50e26 0x1ed406180bf00b2 0x10cc5eb85e518fa 0x77c34b09e6)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,193),(1,14362280022),(2,1139528367697166352),(3,7261949488229923806966666618282000),(4,14430150861),(5,15033172055),(6,446491343988927130693065823062946577195016),(7,14631420108),(9,14430150813),(10,139103322218702),(11,9798992004),(12,9445746396616225120463),(13,38388006895682650913644573),(14,1117015861346697302),(15,229),(16,948327659004351385512732008535),(17,77078171432251272691908694),(18,99135754595091017147949124),(20,3800484190580992712726),(21,123709488275657),(22,15101280465),(23,2040039),(24,17114497145),(25,9408974508407926726857),(26,123705661849630),(28,14295834783),(30,123709488226439),(31,17114521721),(32,1002837821979234539649605582877),(33,127008694264015),(34,140203236450505),(35,614085967264411764727497801793),(36,140203236532383),(37,136349978918928),(38,14295408774),(39,12013912236),(40,123708480880712),(41,37782510954693659789369373),(45,139102516093015),(46,9150593972438108389460),(47,963886876946563157),(48,67),(49,136903559970901),(50,15385147557460805148701),(51,16845865108),(52,140204712829133),(53,8265006126320892215429),(54,136353669955668),(55,572010484829167681),(56,13490077833),(57,1117010915222388856),(58,127008023060625),(59,139649050722388),(60,1646729),(61,114852565022341691370676284),(62,9335169517714511937656),(65,77380550627781393241505999),(66,14295646341),(67,1351813),(68,8486529200182671515712),(69,139103322087612),(70,139103053717710),(71,1122439),(72,67962582286406772106685809587392741382),(74,337595668891252120147076860664855797145622),(75,136354475262048),(76,126457193201800),(78,14227767360),(79,9187379338458329440341),(80,1153061709319946445),(81,14430150815),(82,123703179010133),(83,10404368998033204142103),(84,1117010919316594808),(85,1002837821204430749560088313887),(86,17181941924),(87,1139528361589866560),(88,9445872500154771898583),(89,140204712845519),(90,136353669611585),(91,633902377621617325143594959038),(92,8322211925),(93,68916741670850387210453124),(96,4685909894469454905366),(98,136353804714070),(99,114857103151081700782211137),(100,563003285842878524),(101,1220755),(102,136353803845696),(103,9408875425917187055816),(104,9408947490108697198764),(105,14295531667),(106,1286293),(107,127008694264009),(108,1220741),(109,9076838540038467322057),(110,1745045),(111,140203236532439),(112,117112082866309),(113,14295474325),(114,118211728711830),(115,59485508650031222471748629415198269506),(117,126039851454448711376740420),(119,257522057127355562970262511633),(120,2064508),(123,10671546500),(128,314467298934523598458904453182),(129,7859029134062751219859),(130,963868737152409734),(132,614085967264411748232071807041),(133,1585320401457307733),(135,9408875429215923265736),(136,1139534415212912816),(137,4686022491058282995759),(138,3837386691975114801159),(140,1417381),(141,12617810068),(143,1466515),(144,33551455035463848864268334),(145,16979886237),(146,160531650748420),(147,118761551667401),(148,140199410786461),(149,1532083),(150,7748474770410060284051),(152,623979815212817127169307402387),(155,1450159),(157,11879702673),(158,15503581351),(159,1417352),(160,140204712845502),(161,11879620745),(162,2048756128993477216217928327995414),(163,120960776315090),(164,15503515783),(165,136349442048084),(166,12685000861),(167,11745419399),(168,940872817863762158181337645084),(171,140203236335751),(172,11208532105),(173,14430150852),(174,38387896201690913341390870),(175,15301640256),(177,11946795156),(178,4685936918815461417022),(179,9298023809293376258196),(181,11812520072),(182,16980091054),(188,1148555906574942356),(189,17114833069),(191,140204712845471),(193,139104261480615),(194,117109935161501),(198,138552827412601),(200,108314513014918),(201,1860055372158091323),(202,1153061706232570032),(203,257522661737848336671320621092),(204,1148557009711120599),(205,14429667475),(206,8412688185643932762260),(208,117108324352147),(209,118211795820677),(210,14765711573),(212,16577429652),(213,8117526774615044055174),(214,126112335646474244),(215,16711852196),(216,9408979024651468054648),(217,127007486189734),(218,118761216090310),(219,9150598493086072537208),(220,4612231009514147192905),(221,1153061706232332447),(222,77380661434346623454306462),(223,1148557008100360351),(224,1148557008099860628),(226,9335065933273747882199),(227,3166850113202627131669033295454389267786342420),(229,67707815756637076653785236),(231,16980287645),(232,14295728306),(233,972894630923370643),(234,120960776315027),(235,7969952822020266532957),(236,9298167936027263213632),(237,135255434215599),(238,14295728275),(240,1153052362329948346),(241,14161313940),(242,15235252372),(243,139103322087600),(244,1450129),(245,4612231009513341788189),(246,105565733830720),(247,123709353992393),(248,15101288661),(249,9372081013107238641757),(250,123709823819986),(251,121510330744989),(252,126035128849273411945013316),(253,14020088513049668362285),(254,12483674284),(257,14020088501504192159789),(258,13134550210374361554989),(259,126035202730826948493983789),(261,631418941572179510276503748808),(263,9445881521648483180752),(264,140751448563901),(265,120960776315013),(266,1148553160078016699),(267,140204578291884),(270,13208337187768912715823),(271,10551960975468025602070),(272,8191327264457341829268),(273,1648378493358686257),(275,16577233044),(278,1540243),(279,1540229),(280,1040442024640192638),(282,160531650748437),(283,15503581320),(286,116556286443604),(288,123616576058105324443631633),(293,8523395679932774531204),(296,1878070867628875802),(299,77380550641284494938177735),(300,140200551743647),(301,114860939934234693262360653),(302,436896997912944662),(309,968384434159108228),(326,16980582613),(329,8412616123098266935360),(331,74357719596934553090506952),(354,117112150016204),(375,1819512527936544812),(376,986407079945412756),(387,31133566534276588088115231),(389,1187977),(391,59485508650031222213458178638443257922),(392,1035953272043544681),(393,9408965512752537133215),(394,1720444884832075841),(400,8744747601617900642452),(412,32039670540121858879045636),(419,9335160511064878801074),(420,107599010100150317097787465),(423,1139547059529613432),(425,972895180477939845),(428,1040450275608510599),(436,1026937276964839556),(445,106392556324383350806093888),(449,14362001472),(458,4665484109443757495728421985124487),(459,963883583378350214),(461,1035945575865442438),(463,115154243088435036375621705),(471,972894631259349128),(483,38386973832971928358608918),(484,15053020595190753755202),(490,37782510954696409709330492),(491,140203236532443),(498,138552828133500),(504,126035128835749417312296977),(519,77380034069395637703934086),(520,9150598491986426708088),(528,12618036868862106591305),(536,37782658542159797596684305),(561,314474553374930040517198102557),(562,981902380739747986),(586,999917878962077846),(587,1135037413527888044),(593,4685864854623413854237),(603,9150598488138068492316),(615,572024229395660831),(631,4095636594410358423596),(634,2576175538225075449395465035399212),(637,15938549880221713530900),(653,126034354072506568654004260),(654,846825948168123464490605592598),(673,210015244501051),(696,9445868003702574022853),(709,9335169515514951745656),(713,15436906723),(721,1108007568553976006),(728,77380661420849020725223623),(735,108202919607636519910301769),(738,14093884498192760496193),(744,130857387475110),(754,30528956027997586175721489),(757,37782510954693659453530134),(764,12544240881519320178708),(773,1135037413527748780),(777,1139528367697559616),(778,1648378493358686254),(779,1648386740299874350),(788,1531277205459083284),(789,1135037413527748797),(793,972894631259349149),(807,4612068857383009550348),(830,9298199461219823001693),(855,1144053407936053374),(857,139104932864215),(867,16711860310),(882,11812503688),(890,123708548612232),(894,15385471835326009483324),(903,1787965337157812228),(906,1842008532686258180),(908,15385147558010427047996),(916,3547409),(921,3350811),(922,250091696365813772688004620293),(924,3547421),(928,3547423),(929,3219749),(932,3350821),(933,14942340130748496445506),(950,29319919473864323361112112),(951,3547457),(958,3449161),(960,3514697),(971,139648648069136),(979,15237506058024618074182),(994,126034501659974905484714052),(995,3449189),(999,3383655),(1018,4612231011163079073852),(1023,4464575988282216226838),(1026,309521885785499995704404811836),(1043,1013428676904648840),(1044,10536615966),(1100,74961702855364405498650744),(1108,4612122919273859915805),(1109,136354743484481),(1110,125357211459684),(1111,1148556458747240655),(1123,5571461702996110008402),(1124,1148555359436914878),(1159,1153061709118496958),(1172,8412616104406569263134),(1186,1585335794821341257),(1213,9445795929614452129967),(1245,3416421),(1248,3383639),(1250,3416445),(1256,1153061708313116883),(1259,77380587570808037050065044),(1260,4686036011203483730014),(1265,3383679),(1266,1122437),(1267,38388006873161902521286687),(1278,119305065365576),(1280,119305065463880),(1295,3137889),(1296,4685968444013859700798),(1299,206716307021897),(1308,2941271),(1309,3416405),(1313,977386677893398592),(1317,3514721),(1328,1720444885033271361),(1345,262470492037476332793191841836),(1361,9408956492908697215096),(1364,119310501478486),(1368,1135030266232430748),(1372,4686035998008136097852),(1418,3449175),(1419,2924897),(1437,564566552341255224669725327508),(1440,3514711),(1441,309517654471344368206515503124),(1452,436899747228958751),(1453,8412616123095850721344),(1462,12544240884268099321929),(1487,16980582646),(1493,9408947493956786569375),(1500,3579060207452397232150),(1502,2089209),(1503,9408947493956987871391),(1506,16712122581),(1507,2040023),(1509,1139547610896007344),(1515,1585320401322975249),(1530,314470321470415540720478142508),(1536,2535603290470878943056945564057636),(1544,4686036011203080994878),(1563,9408852906269715513494),(1566,37783396443450691880722449),(1572,38388006850631809420886047),(1573,4686036011203080937503),(1574,13208332683068834390054),(1586,14093884498192089227295),(1593,16711950537),(1603,4686035998008270356542),(1627,1720444884831576111),(1634,8265145769249180598430),(1647,108312969494662),(1649,119311306784854),(1661,1157562007659970644),(1671,1117012568382709880),(1672,68916741670855888258367620),(1681,4686035998008135876639),(1696,272378244514564324466885181462),(1702,68916741666347340694356100),(1722,1067478469435760772),(1726,1148547662855405744),(1733,544992736026804316),(1748,1139548160517742812),(1751,9335065929974743072916),(1753,16711950551),(1754,12544240884268099248148),(1759,2040033),(1760,140203236311206),(1764,563003285842878486),(1765,3579091739247999860758),(1786,4464580493531580899357),(1796,1153061709118496990),(1823,15385147560759206117436),(1831,16980582616),(1835,1585320401457192977),(1839,4612235510914549817373),(1841,1540340480276619286),(1863,120960574890117),(1870,13134550211474074664996),(1886,314474552969101674194794111049),(1887,124826276812127629019258942),(1893,12618144960200965808201),(1907,136354542321694),(1912,141302344679488),(1929,1116980128896811128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721147 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x185411182290135 0x1c3c19c87df0102 0x12741b583a900b2 0x19d4324844d062a) (w 0x278c3be899316da 0x2fc2ed87291476 0x1ed43d987b70186 0x2f5c2f280ef0f7a)) (q (w 0x26640b988330866 0x3f44c4834b09e6 0x14ec29b887d003e 0x13cc08481010a52) (w 0xbdc030804710b2 0xa7c4be805d1312 0x287c2a14047803e 0x76469140598af6))) (q (q (w 0x8bc09182b701e2 0x3fc07c8017010e 0x1e40b7811710ce 0x20606a8907095e) (w 0x6e43f980eb01e1 0xa4c4808b5b0cf2 0x242448384670102 0x11c02e8911003e)) (q (w 0x1d407e818a8103 0x1d600f808901ca 0x125406580d904d5 0x14ec43380fd022e) (w 0x1e403a8df50a52 0x210c4838467095e 0x494020874680eb 0x292c6da80270412)))) (q (q (q (w 0x1fec51d851b0f8a 0x24045ad86790fe6 0x243448480750526 0x7c483884309e6) (w 0x11c48880610102 0x4640fe404180ba 0x32c0cd811b0562 0x312023c22f002e)) (q (w 0x21c08d40418082 0x1760ee80dd002e 0x10203ac087002d 0x1fc32740418002) (w 0x21c372407f8592 0xd2458b89448103 0x30e5e380408137 0x10606186c70081))) (q (q (w 0x2622061c2c31009 0x5a062c01f115a 0x51c0ea82c5070a 0x12e40938e8f036a) (w 0xf243a080908197 0x1ea46a082250386 0x176c18381650866 0x32c4a6851d06e2)) (q (w 0x139c27b83c70852 0x184299848109c2 0xbdc42c89990b1a 0x10443e80f31222) (w 0x31443e80f30182 0x16c48882f7039e 0x5cc41940918082 0x3afc3d98e570183))))) (q (q (q (q (w 0xbdc0488039129a 0x104299805b1222 0x257c14f86128123 0x24406cc0410902) (w 0x24602080f10172 0xf0c075c257001d 0x7c03c81271a1e 0x253472b804a81df)) (q (w 0x12e06e82f101de 0x6e42c84f90035 0x205c0108a4b0096 0x10429985c5053e) (w 0x13d40a840218d42 0x1fcc17e89c5040e 0x304423189d90226 0x14cc48880890cf2))) (q (q (w 0x16342da80610082 0x257a077c01f0d12 0x3bc14f806f0042 0x1b0c04886a10e0e) (w 0x742010c041018a 0x4fc0b681fd0256 0x10041cb4091846e 0x187412185d109de)) (q (w 0x28843b6821b027a 0x10cc15b816d00b2 0x1e4419805d129a 0xbdc048830b011e) (w 0x120402d89111326 0x36402080210a66 0x16602080b901e2 0x8dc09f804f0309)))) (q (q (q (w 0x312c0818866809f 0x2ec00b8293021a 0x13c4f2808f00f2 0x219a062c01f01ba) (w 0x118c26782930072 0x242c062884309f2 0x7c3448061053e 0x27f472b8832818b)) (q (w 0x119c027804b0616 0x298440b8a4b0036 0x14cc06289111326 0x1b0c35087070082) (w 0x321c1478dca8037 0x76422785330097 0x1a84020829f1206 0x2444037823c818b))) (q (q (w 0x164020801b018a 0xa34078401b8042 0x60c35e40218036 0x13842148bcb02d6) (w 0x15dc2bd81e90616 0x3afc3d98e57000a 0x393c17b865513fa 0x8f44818cfb173e)) (q (w 0x19dc299802107ca 0x104240801b00c6 0xadc0eb8ab8800b 0x3745e281a90cb2) (w 0x1400d80410976 0x3a47318d4c8043 0x354113819d010e 0x16600f865b00f2)))))) (q (q (q (q (q (w 0x1a0a031c06f1095 0x29a02cc4c300b2 0xae412880f30e66 0x183c5fa848b0792) (w 0x3af41b88ecb03f6 0x8f44ab895b0bb6 0x18c02c809f127e 0x271458a8a4b04b6)) (q (w 0x397c4098815102e 0x1a2433b853314c2 0x12a02cc01f00c2 0x16448181d9089e) (w 0x8435080410a66 0x36a002c0050036 0x11fc331845b06aa 0x16c489401b828e))) (q (q (w 0x6344d240219222 0x1663338d108097 0x5aa002c0010009 0x2c02040638276) (w 0x3e403a4005800a 0x1e407283890132 0x12ac0158447036a 0x7c14f815e8017)) (q (w 0xac6df89888057 0x5a015c01f000a 0x8bc116800f007a 0x12ac37c80b10116) (w 0xc44021800e807b 0x5b409b811103ce 0x12ac37c803d0162 0x35c0054041803e)))) (q (q (q (w 0x1adc21d897a8017 0x560b686f9002a 0x6da021c073022d 0x4dc00a81c503ce) (w 0x12ac359803d02da 0x884083849480df 0x18043438da880eb 0x64294800f0d92)) (q (w 0x4dc4f18015038a 0x36cc48840158fe2 0x60400240198002 0x5600a86788117) (w 0x266002829f00dd 0x4ac2c2841d03c1 0x8bc04280750c56 0xdc21d855100eb))) (q (q (w 0x56c0048b3b1a22 0x1d204fc1f1034a 0x344444c80370876 0x6940ad80091676) (w 0x52c4af845903e2 0x8d201bc01f0956 0x8140e383c90e92 0xb0c2c68e9d0692)) (q (w 0x1d0c100823480eb 0xd243ee8c011686 0x1d409082230be6 0xc5465b85490a82) (w 0x278c3e3832314c2 0x200c404876f0e72 0x13fc1a580c7101a 0xbec1618051006e))))) (q (q (q (q (w 0x266443e88590016 0xac0458005053e 0x264078868900c2 0x2c400a816c80eb) (w 0xd418184ab007a 0x5600280f11de2 0x240c22c80dd013d 0x2c421890103d6)) (q (w 0x7c35080010956 0x640028015006b 0xac045800500ea 0x33200ac00502ee) (w 0x5401ec96f053e 0x19dc6d98002802b 0x3c200ac005002a 0x14020829f006a))) (q (q (w 0x5401580050302 0x106039824a806b 0x14a402089e50101 0x278c1918a61047e) (w 0x31c40688030ede 0xdc2ed84ff1326 0x21f400582fb00a2 0x12ac0bb80f10586)) (q (w 0x604037801910b2 0x5401a80050056 0x250200cc0051b66 0xbc63989690bb6) (w 0xac00a8019007a 0x111c0654015800a 0x36bc4eb82131aea 0x37425a86f900fa)))) (q (q (q (w 0x13fc0614019803e 0x15bc057804a806b 0x4c40d040378902 0x174026801702c6) (w 0x4433403d810a 0x12e00088428083 0x3c4065805b00f9 0x6d2026c4470902)) (q (w 0x111c0f881ef01d6 0x32a037c01f0966 0x1be03784470b0a 0x2d2026c04d0d42) (w 0x128c77340758172 0x60425b829f12be 0x1f60028481009a 0x206240805b0031))) (q (q (w 0x1134541836d0919 0x2c540fa821f03f6 0x140408e8741138a 0x204c40a84e109da) (w 0x279c624815d1032 0xb0c2a380f318ca 0x2164028887d05ee 0x3c4344829f1332)) (q (w 0xac0bb81810102 0x5403e8061000a 0x60401a84b68117 0x1a244af8051089e) (w 0x1f40458075053e 0x1400a84810056 0x12015c0051b7e 0x312c0204035809a))))))) (q (q (q (q (q (q (w 0x1400081770526 0x44884041803e 0xdc01a8040809b 0x29404e8005009a) (w 0xac00a8005009a 0x22aa002c0051b7e 0x6c44d34015803e 0xae14f80050006)) (q (w 0x11240ca858b0195 0x14d404a818b03d2 0x73c370809710b2 0x269c43e801901e6) (w 0xc7c015848100b6 0x6600280f1002a 0xae04381e301c1 0xd614f80a30005))) (q (q (w 0x269c0e080691545 0xac7894037800a 0x52c03c84b9022e 0x8bc02c402b88ce) (w 0xe52020c01f03a2 0x7f4049814f0626 0x3ec047812b0232 0x1740e881a90236)) (q (w 0x16c0a5803680a3 0x3c42338019006a 0x3c0de83468033 0x1b8405980a10da2) (w 0xc7c33981990282 0x7c4d385b50b26 0xa7c4d3817f000a 0x3c400c806d00be)))) (q (q (q (w 0x157c0df4019800a 0x5ec0dd808d001e 0x10a01ac0690dc2 0x2aa405480dd0346) (w 0xde14f896f00f2 0x4c0d280cf0a45 0x80a021cce30012 0x91430b85f5073e)) (q (w 0xc8c3a987e3043a 0x5cc43e82f50156 0x5f442c82c30afa 0x1f440128bd71066) (w 0x7e43b5877b0f6a 0x10c03684f10696 0x15bc01b894d0bb6 0x6435080610b6a))) (q (q (w 0x25bc4d38999002a 0x16c2012c005053e 0x168c0bc800f0b0a 0x19cc06e8009034a) (w 0xdac3d340098aa6 0x41c2378c370f26 0x27440b3860d017a 0x2dc1058667089a)) (q (w 0xd2c27f86ed0106 0x43c2ed800900da 0x12ac42c800b129a 0x9400e81810aa6) (w 0xc7c14f89a712de 0x5400c86a10b6a 0xe140c84009800a 0x32c0da83c502aa))))) (q (q (q (q (w 0x1e4178800f0872 0x2e07184b90c66 0x7618780e70841 0x18ac10c84970641) (w 0x14a42464025803e 0x1f5c2c4844d1682 0x187c2df84111676 0xb44d386ed0c1a)) (q (w 0x1400f894d06e2 0x14c41bb8052806f 0x14603380508087 0x11942c486cf0429) (w 0x18841e783f903fa 0xd4c2b883690022 0x22bc09f88270736 0x164c3768447036a))) (q (q (w 0x269c350801f00f2 0x18ea008c177000a 0x269c376802d006e 0x2d6201bc00503e2) (w 0x2c42c84f91152 0x21f400480190a6a 0x25a02cc29f0056 0x64350805900de)) (q (w 0x9041914059800a 0x1e4c177876f0326 0x2fc314807f09f6 0x1cd41e4874b0e2a) (w 0x324278844f0862 0x1ec71f40678586 0x45424487a1138a 0x113c2c680f506f2)))) (q (q (q (w 0x19c060406989e2 0x2164161804300d2 0x13c45ac887d02de 0x5400c858d00c2) (w 0x1b4227829f1332 0x1d6002800900b2 0x1d404b8a010021 0x642da839d00b2)) (q (w 0x1414f80090902 0x147451c830e8023 0x14d46e4825d0136 0x176c240858d01e6) (w 0x30202cc005129a 0x1f5c525807597ae 0x10c064809b061e 0x14442c82b709f2))) (q (q (w 0x18402c887d02de 0x16d424080190b1a 0x253400a85db134e 0xa7c06e80090022) (w 0x3cc01b4051800a 0x5dc020802510fa 0x3740288097096a 0x2400c86a10b1a)) (q (w 0xa7c008894d0bb6 0x6b2012c005002a 0x17e45b6802709fe 0x31340cb87d11476) (w 0xa408a80ed0522 0x176c012806d089e 0x542c68011129a 0x1414f80090032)))))) (q (q (q (q (q (w 0x6cc0fb81aa8013 0x117406981591b82 0x1402781570462 0x21b4494800c8023) (w 0x68409e816f02a6 0x2ec00b814d021a 0x15c4f2808f00ba 0xc406e8619009e)) (q (w 0xf2006c01f0ce2 0x23c07b8017023e 0x4b40fe401593ca 0x5c08c81db08c2) (w 0x8bc08d81e500e6 0x25bc4d386710046 0x20ca00cc00501aa 0x8dc3da830b17ae))) (q (q (w 0x6415b814d0e32 0x4c11e867d0696 0x2694022894d1312 0x25c33886190332) (w 0x264c4d3896f01be 0x4e00f80050012 0x34441ac8cdf00d5 0x338c0ad80dd03a6)) (q (w 0x11406f80a308b2 0x1400f896f134e 0x52415480468033 0x4fc0b581fd01a2) (w 0x14a418581e9046e 0x1ed45eb85771066 0x6411e834b0e32 0x4c42c82c309f2)))) (q (q (q (w 0x25c4a68199134a 0xc7c06f80450c32 0x244c986711312 0x7c002896f134e) (w 0x59c4644013853e 0x2445588cc5020a 0x55c00d81cb02f2 0xac00880790972)) (q (w 0x1406e89a70ce2 0xdac0798bb88023 0x5640b78dc110fa 0x5c41980d30866) (w 0x13c4f2808f0616 0x1204008894d134e 0xc7c14f80091326 0x6600280130ade))) (q (q (w 0xdac0b4814900a9 0x14a47898053007a 0x7f40958bbf010a 0x269400a8237027e) (w 0x269c30c8671006a 0x4c18f80091326 0x1414f801910b2 0x50c2078dc0802b)) (q (w 0x244056808f02b2 0x269200dc6190dc2 0x3cc29a801b0bd6 0x6442c801510fa) (w 0x264c4d3831f0022 0x4c2b784810012 0xefa008c005053e 0x42c1b587b50dfa))))) (q (q (q (q (w 0xb0c2948d0f07aa 0x96442c88c91756 0x8dc09f8129042e 0x2d6443e867100f2) (w 0x113c240805f09e2 0x18640098011047a 0xa7c4d380091326 0x1ed403a4015800a)) (q (w 0x26244a68b6d1476 0x17c2788b5910fa 0x4411e844f0902 0x1414f80130012) (w 0x102008c015003e 0xb403786d50422 0x19c404086190dda 0x560f884b501ba))) (q (q (w 0xc7c0c080dd02f2 0x4c0048993134e 0x1414f801112fa 0x6e03c86f48033) (w 0x5140f280d510b1 0x84400d894d052e 0xbd4704890f0a52 0x15c443e820f01e6)) (q (w 0x1bb41eb802d115e 0x19c44c486190092 0x444be89a71326 0x641a78009047a) (w 0x7c14f80130902 0x1dc0d74009800a 0x1e5a008c00508ce 0x5bc42e804300ce)))) (q (q (q (w 0x8b400b803b0027 0x265c2c689a1045e 0x22044c6805f005e 0x7cc4b1844f16b2) (w 0x26045e380110d5e 0x7c00280091b7e 0x16344d080128033 0x1a42278b591102)) (q (w 0x263402f8019056e 0x258c5e386af03e6 0x265c6df89810022 0x7c0028009005e) (w 0x18433b8bc70006 0x53c03140038012 0x46404381fd002e 0xa008c12b023e))) (q (q (w 0x2452001c009177a 0x2600280030002 0x7a42248d7d0111 0x13e40c5860b1b16) (w 0x219c42183af0a6a 0xe40058a43027e 0x240402d856f00f2 0xc010801f0006)) (q (w 0x4002806d0012 0xc004803f0706 0xdea005c003009a 0x13c006830b0a6a) (w 0x20a2006c39d0006 0xd2407387ff01e6 0xe0c006890b0b1a 0xc1498909007e)))))))) (q (q (q (q (w 0x18400f8005073a 0x1fcc4dd83830042 0x292c3c087f10f9e 0xc4848a270ff6) (w 0x3600f8009007e 0x1c1a4842b0039 0x231a003c0050b1a 0x1b743fa81a10a52)) (q (w 0x5c0b382b70556 0x524043801103da 0x4fc0b586e503fa 0x242c11b86710c32) (w 0x3741858179000e 0x242401f838300b6 0x210c27c839d0526 0x7c001882503d2))) (q (q (w 0x1e040068843187a 0x1fec4dd89c10f9e 0xa4c51387f30fe2 0xe7403089090042) (w 0xc004803f0706 0xc0268001003e 0x1e002806d0016 0x3c0ea8071075d)) (q (w 0xcc2ab854f0afe 0xc48389010966 0xe0c02d80070002 0x1b40018009007e) (w 0x15143ff400b800a 0x3cc032890b061e 0x2094433801507e2 0x6040bb804b02f2)))) (q (q (w 0x1fc43e780dd030e 0x24240108a270fe6 0xfc1c18061120e 0x7c00280030012) (w 0x1c036800b0002 0x1e001804d000a 0x119c01880030099 0x2452003c009000e)) (q (w 0x140018007177a 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h44 h58 h59 h64 h76 h80 h91 h116 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),Z1958,(R u120 Z2793 120)⟩,⟨⟨Z262,Z3980,Z262,Z262⟩,(R (R Z1336 u92 92) u122 122),Z2170,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z551,Z4067,Z551,Z551⟩,(R u27 Z1571 27),Z2349,(R u120 Z3308 120)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4140,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,Z1796,(R u80 Z2468 80),Z3658⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3900 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1132 21),(R u101 Z1998 101),(R u120 Z2841 120)⟩,⟨⟨Z406,Z3998,Z406,Z406⟩,(R u28 Z1407 28),Z2251,Z3158⟩,⟨⟨(R Z640 u5 5),Z4084,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u28 Z1607 28),Z2378,Z3349⟩,⟨⟨Z901,Z4160,Z901,Z901⟩,Z1821,(R Z2565 u58 58),Z3718⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3944,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,(R u120 Z2049 120),(R u120 Z2909 120)⟩,⟨⟨Z469,Z4016,Z469,Z469⟩,Z1515,(R u76 Z2268 76),(R Z3210 u122 122)⟩,⟨⟨Z671,Z4104,Z671,Z671⟩,(R u101 (R u65 Z1703 65) 101),Z2398,Z3467⟩,⟨(R u27 Z954 27),(R Z1868 u116 116),(R Z2616 u59 59),Z3774⟩⟩,⟨⟨⟨Z173,Z3962,Z173,Z173⟩,(R u57 Z1245 57),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨Z503,Z4035,Z503,Z503⟩,Z1543,Z2329,(R u120 Z3292 120)⟩,⟨⟨(R u80 Z751 80),Z4122,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1755,Z2425,Z3579⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1906 37),(R u37 (R u21 Z2710 21) 37),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),(R u37 Z1962 37),Z2797⟩,⟨⟨Z300,Z3984,Z300,Z300⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2194 u44 44) u59 59),(R u57 Z3106 57)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4071,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1583,Z2362,Z3317⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4145,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,Z1800,Z2482,Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3905,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1145 21),Z2011,Z2852⟩,⟨⟨Z429,Z4002,Z429,Z429⟩,(R u85 Z1475 85),Z2255,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z647,Z4088,Z647,Z647⟩,(R u80 Z1642 80),Z2382,Z3399⟩,⟨⟨Z921,Z4167,Z921,Z921⟩,(R Z1840 u44 44),Z2586,Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3949,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,(R u120 Z2056 120),(R u57 Z2924 57)⟩,⟨⟨(R Z480 u12 12),(R Z4021 u20 20),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1520,(R u37 Z2296 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z695 u16 16),Z4108,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1724,Z2402,Z3496⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),Z2636,Z3780⟩⟩,⟨⟨⟨Z177,Z3967,Z177,Z177⟩,(R u121 Z1271 121),(R (R Z2138 u44 44) u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z512,Z4039,Z512,Z512⟩,Z1550,Z2335,Z3296⟩,⟨⟨(R u80 Z759 80),Z4126,(R u80 Z759 80),(R u80 Z759 80)⟩,Z1763,Z2430,Z3613⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R u37 Z1972 37),Z2824⟩,⟨⟨(R Z323 u5 5),Z3990,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u28 (R u27 Z1349 27) 28),Z2214,(R u57 Z3118 57)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4076,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,Z1595,Z2369,Z3322⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4149,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1810,(R u121 Z2516 121),Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3913,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),Z2026,(R u120 Z2894 120)⟩,⟨⟨(R u65 Z443 65),Z4006,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1487 85),(R u76 Z2259 76),Z3198⟩,⟨⟨Z656,Z4094,Z656,Z656⟩,(R Z1654 u92 92),Z2387,Z3446⟩,⟨Z925,Z1846,(R Z2592 u122 122),Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3953,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1219,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨Z492,(R Z4025 u20 20),Z492,Z492⟩,Z1532,(R u101 Z2310 101),Z3257⟩,⟨⟨(R u80 Z701 80),Z4113,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1729,Z2413,Z3525⟩,⟨(R Z988 u91 91),(R u101 Z1892 101),(R Z2643 u116 116),Z3786⟩⟩,⟨⟨⟨Z183,Z3971,Z183,Z183⟩,Z1294,(R (R Z2143 u44 44) u58 58),(R u121 Z3036 121)⟩,⟨⟨Z530,Z4043,Z530,Z530⟩,Z1557,Z2341,Z3300⟩,⟨⟨(R u80 Z806 80),Z4131,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1773,Z2437,Z3620⟩,⟨(R u85 Z1064 85),Z1931,Z2753,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u120 Z2837 120)⟩,⟨⟨(R Z352 u69 69),Z3994,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R u27 Z1367 27) u59 59),Z2220,(R u121 Z3143 121)⟩,⟨⟨Z618,Z4080,Z618,Z618⟩,(R Z1602 u91 91),Z2374,Z3331⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4156,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1814,Z2548,Z3712⟩⟩,⟨⟨⟨Z87,Z3940,Z87,Z87⟩,(R u85 Z1170 85),(R u120 Z2043 120),(R u120 Z2905 120)⟩,⟨⟨(R u65 Z450 65),Z4012,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1504,(R u76 Z2264 76),(R Z3205 u122 122)⟩,⟨⟨(R Z665 u69 69),Z4100,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2391,Z3458⟩,⟨Z930,Z1859,Z2600,Z3762⟩⟩,⟨⟨⟨Z148,Z3958,Z148,Z148⟩,(R u120 Z1226 120),(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨⟨(R u76 Z499 76),(R Z4029 u20 20),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1538,(R u101 Z2317 101),Z3261⟩,⟨⟨Z736,Z4117,Z736,Z736⟩,Z1751,Z2418,Z3569⟩,⟨(R Z1036 u92 92),(R u101 Z1898 101),Z2649,Z3810⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3975,(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1313 u58 58),(R Z2166 u122 122),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u76 Z542 76),Z4048,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1562,Z2345,(R u120 Z3304 120)⟩,⟨⟨(R u80 Z811 80),Z4135,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1785,(R (R Z2459 u16 16) u64 64),Z3652⟩,⟨(R u85 Z1069 85),(R u101 Z1936 101),(R Z2777 u56 56),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1078 21),(R u37 Z1959 37),(R u120 Z2794 120)⟩,⟨⟨(R Z270 u5 5),(R Z3981 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1337 u92 92) u122 122),Z2188,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z556,Z4068,Z556,Z556⟩,(R u27 Z1572 27),Z2356,Z3309⟩,⟨⟨(R u80 Z819 80),Z4141,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1797,(R u80 Z2476 80),Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3901,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R u120 Z2842 120)⟩,⟨⟨(R u1 Z408 1),Z3999,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1449 21),Z2252,Z3166⟩,⟨⟨(R Z643 u5 5),Z4085,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1630 u16 16) u64 64),Z2379,Z3352⟩,⟨⟨Z903,Z4161,Z903,Z903⟩,Z1824,(R Z2566 u58 58),Z3719⟩⟩,⟨⟨⟨Z113,Z3946,Z113,Z113⟩,Z1196,Z2050,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z477,(R Z4017 u20 20),Z477,Z477⟩,Z1516,(R u76 Z2269 76),Z3211⟩,⟨⟨Z677,Z4105,Z677,Z677⟩,(R u101 (R u65 Z1704 65) 101),Z2399,Z3489⟩,⟨(R u27 Z956 27),(R Z1869 u116 116),(R Z2618 u59 59),Z3775⟩⟩,⟨⟨⟨Z174,(R Z3963 u20 20),Z174,Z174⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨Z504,Z4036,Z504,Z504⟩,Z1544,Z2330,Z3293⟩,⟨⟨(R u80 Z753 80),Z4123,(R u80 Z753 80),(R u80 Z753 80)⟩,Z1758,Z2426,Z3589⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1907 37),(R u37 (R u21 Z2716 21) 37),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),(R u37 Z1969 37),Z2804⟩,⟨⟨Z305,Z3987,Z305,Z305⟩,(R u28 (R u27 Z1342 27) 28),(R (R Z2195 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4072,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,Z1587,Z2365,Z3318⟩,⟨⟨(R u80 Z827 80),Z4146,(R u80 Z827 80),(R u80 Z827 80)⟩,Z1801,Z2488,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3907,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),Z2016,Z2858⟩,⟨⟨(R u65 Z434 65),Z4003,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1481 85),(R u76 Z2256 76),(R Z3183 u58 58)⟩,⟨⟨Z648,Z4089,Z648,Z648⟩,(R u80 Z1646 80),Z2383,Z3410⟩,⟨Z922,(R Z1842 u44 44),(R (R Z2588 u116 116) u122 122),Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3950,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1215 120),Z2059,(R u57 Z2925 57)⟩,⟨⟨(R u76 Z488 76),(R Z4022 u20 20),(R u76 Z488 76),(R u76 Z488 76)⟩,Z1521,Z2299,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z697 u16 16),Z4109,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1726,Z2406,Z3517⟩,⟨Z981,(R u101 Z1889 101),Z2639,Z3782⟩⟩,⟨⟨⟨Z179,Z3968,Z179,Z179⟩,(R u121 Z1280 121),(R (R Z2140 u44 44) u58 58),(R u121 Z3026 121)⟩,⟨⟨(R u27 Z524 27),Z4040,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1551,Z2336,Z3297⟩,⟨⟨Z770,Z4127,Z770,Z770⟩,Z1765,Z2432,Z3615⟩,⟨(R u85 Z1060 85),(R u37 Z1912 37),(R u101 (R u85 Z2742 85) 101),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),(R u37 Z1974 37),Z2826⟩,⟨⟨Z343,Z3991,Z343,Z343⟩,(R u27 Z1353 27),Z2217,(R u121 Z3132 121)⟩,⟨⟨(R u76 Z606 76),Z4077,(R u76 Z606 76),(R u76 Z606 76)⟩,Z1599,Z2371,Z3325⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4151,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1811,Z2537,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3915,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),Z2029,(R u120 Z2895 120)⟩,⟨⟨(R u65 Z446 65),Z4007,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1490 85),Z2260,Z3199⟩,⟨⟨Z657,Z4097,Z657,Z657⟩,Z1659,Z2388,Z3449⟩,⟨Z926,Z1848,(R (R Z2593 u116 116) u122 122),Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1221 120),(R u57 Z2074 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z495,(R Z4026 u20 20),Z495,Z495⟩,Z1533,(R u101 Z2311 101),Z3258⟩,⟨⟨Z707,Z4114,Z707,Z707⟩,Z1732,Z2414,Z3550⟩,⟨Z1016,(R u101 Z1894 101),(R Z2644 u116 116),Z3787⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3972,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1296,Z2156,(R u121 Z3037 121)⟩,⟨⟨(R u27 Z531 27),Z4044,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1558 27),Z2342,(R u120 Z3301 120)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4132,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,Z1774,(R (R Z2456 u44 44) u64 64),Z3644⟩,⟨(R u85 Z1065 85),(R u101 Z1932 101),Z2770,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3897,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1129,(R u101 Z1995 101),(R u120 Z2838 120)⟩,⟨⟨(R Z377 u16 16),Z3995,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u28 (R u27 Z1395 27) 28),Z2221,(R u121 Z3144 121)⟩,⟨⟨Z619,Z4081,Z619,Z619⟩,(R Z1604 u91 91),Z2375,Z3337⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4157,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1817,Z2553,Z3713⟩⟩,⟨⟨⟨Z88,Z3941,Z88,Z88⟩,(R u85 Z1171 85),(R u120 Z2045 120),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z455,Z4013,Z455,Z455⟩,Z1507,(R u76 Z2265 76),(R Z3206 u122 122)⟩,⟨⟨(R Z666 u69 69),Z4101,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),Z2392,Z3460⟩,⟨Z932,(R Z1865 u116 116),Z2601,Z3763⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3959,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u120 Z1227 120),(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨⟨(R u76 Z500 76),(R Z4031 u20 20),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1539,(R u101 Z2320 101),Z3262⟩,⟨⟨(R Z747 u16 16),Z4118,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1752,Z2420,Z3570⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1901 101),Z2650,Z3817⟩⟩,⟨⟨⟨Z247,Z3976,Z247,Z247⟩,Z1319,(R Z2167 u122 122),Z3084⟩,⟨⟨(R u76 Z543 76),Z4049,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1563,Z2346,(R u120 Z3305 120)⟩,⟨⟨(R u80 Z813 80),Z4136,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1787,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3653⟩,⟨(R u85 Z1073 85),(R u101 Z1937 101),(R u120 Z2790 120),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3874,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1080 21),(R u37 Z1960 37),(R u120 Z2795 120)⟩,⟨⟨(R Z297 u69 69),(R Z3982 u20 20),(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2191 u44 44) u59 59),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z564 u91 91),Z4069,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1573,Z2358,(R u120 Z3310 120)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4142,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,Z1798,(R u80 Z2477 80),Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3903,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1142 21),(R u101 Z2000 101),Z2849⟩,⟨⟨(R u1 Z411 1),Z4000,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1467 21),(R u76 Z2253 76),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z644 u5 5),Z4086,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u80 Z1635 80),Z2380,Z3372⟩,⟨⟨(R Z904 u20 20),Z4165,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1830,(R Z2567 u58 58),Z3721⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3947,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1205 u20 20) u56 56),(R u120 Z2051 120),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z478,(R Z4019 u20 20),Z478,Z478⟩,Z1518,Z2270,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z678,Z4106,Z678,Z678⟩,Z1712,Z2400,Z3491⟩,⟨Z968,(R Z1870 u116 116),(R Z2620 u59 59),Z3776⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3964,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 (R u27 Z1251 27) 57),Z2112,(R u121 Z2943 121)⟩,⟨⟨Z505,Z4037,Z505,Z505⟩,Z1545,Z2332,Z3294⟩,⟨⟨(R u80 Z754 80),Z4124,(R u80 Z754 80),(R u80 Z754 80)⟩,Z1760,Z2427,Z3591⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),(R u37 (R u21 Z2719 21) 37),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1086 21),(R u37 Z1970 37),Z2806⟩,⟨⟨Z308,Z3988,Z308,Z308⟩,(R u28 (R u27 Z1346 27) 28),(R Z2196 u59 59),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z600 76),Z4073,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1588,Z2366,Z3319⟩,⟨⟨Z830,Z4147,Z830,Z830⟩,Z1808,(R u57 Z2490 57),Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3908,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),Z2022,(R u120 Z2889 120)⟩,⟨⟨(R u65 Z437 65),Z4004,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1482 85),Z2257,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z650,Z4090,Z650,Z650⟩,(R u80 Z1648 80),Z2385,Z3412⟩,⟨Z923,(R Z1843 u44 44),(R (R Z2589 u116 116) u122 122),Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3951,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1217 120),Z2064,(R u57 Z2926 57)⟩,⟨⟨(R u76 Z489 76),(R Z4023 u20 20),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1527,(R u101 Z2304 101),(R Z3237 u59 59)⟩,⟨⟨(R u80 Z698 80),Z4111,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1727,Z2409,Z3521⟩,⟨(R Z983 u91 91),(R u101 Z1890 101),(R Z2641 u116 116),Z3783⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3969,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1282 u91 91),(R (R Z2141 u44 44) u58 58),(R u121 Z3027 121)⟩,⟨⟨(R u27 Z528 27),Z4041,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1553,Z2339,(R u120 Z3298 120)⟩,⟨⟨Z776,Z4128,Z776,Z776⟩,Z1770,Z2434,Z3618⟩,⟨(R u85 Z1061 85),(R u37 Z1913 37),(R u101 (R u85 Z2745 85) 101),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R u101 Z1985 101),(R Z2829 u56 56)⟩,⟨⟨(R Z347 u69 69),Z3992,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u27 Z1355 27),Z2218,(R u121 Z3137 121)⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4078,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,(R Z1600 u91 91),Z2372,Z3327⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4152,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1812,Z2541,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3916,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),(R Z2034 u56 56),(R u120 Z2900 120)⟩,⟨⟨(R u65 Z447 65),Z4008,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1496,(R u76 Z2262 76),Z3200⟩,⟨⟨Z660,Z4098,Z660,Z660⟩,(R u37 (R u1 Z1666 1) 37),Z2389,Z3454⟩,⟨Z927,Z1851,Z2594,Z3759⟩⟩,⟨⟨⟨Z139,Z3955,Z139,Z139⟩,(R u120 Z1223 120),(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨⟨(R u76 Z497 76),(R Z4027 u20 20),(R u76 Z497 76),(R u76 Z497 76)⟩,Z1536,(R u101 Z2313 101),Z3259⟩,⟨⟨(R u80 Z713 80),Z4115,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1749,Z2415,Z3563⟩,⟨Z1018,(R u101 Z1895 101),(R Z2645 u116 116),Z3789⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3973,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u28 Z1299 28),Z2161,(R u121 Z3039 121)⟩,⟨⟨(R u27 Z532 27),Z4045,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u27 Z1559 27),Z2343,Z3302⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4133,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,Z1775,(R (R Z2457 u16 16) u44 44),Z3645⟩,⟨(R u85 Z1066 85),(R u101 Z1933 101),Z2771,Z3860⟩⟩⟩,⟨⟨⟨⟨Z35,Z3898,Z35,Z35⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u120 Z2839 120)⟩,⟨⟨(R Z378 u16 16),Z3996,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u28 (R u27 Z1398 27) 28),Z2222,(R u121 Z3150 121)⟩,⟨⟨Z621,Z4082,Z621,Z621⟩,(R Z1605 u91 91),Z2376,Z3339⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4158,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1818,(R Z2562 u58 58),Z3715⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3942,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,(R u120 Z2047 120),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z459,Z4014,Z459,Z459⟩,Z1510,Z2266,(R Z3207 u122 122)⟩,⟨⟨(R Z668 u69 69),Z4102,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),Z2394,Z3463⟩,⟨Z934,Z1866,Z2607,Z3764⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3960,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1235,(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z501 76),(R Z4032 u20 20),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1541,(R u101 Z2322 101),Z3263⟩,⟨⟨(R Z748 u16 16),Z4119,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1753,Z2421,Z3574⟩,⟨(R Z1038 u116 116),(R u101 (R Z1904 u69 69) 101),Z2655,Z3820⟩⟩,⟨⟨⟨Z258,Z3978,Z258,Z258⟩,Z1322,(R Z2168 u122 122),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u76 Z545 76),Z4065,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u27 Z1566 27),Z2347,Z3306⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4138,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,Z1788,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3654⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),(R u120 Z2791 120),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1081 21),(R u37 Z1961 37),Z2796⟩,⟨⟨(R Z298 u69 69),Z3983,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1339 u122 122),(R (R Z2193 u44 44) u59 59),Z3105⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4070,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1582,Z2361,Z3313⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4143,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,Z1799,(R u80 Z2481 80),Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3904,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),Z2009,Z2850⟩,⟨⟨(R u1 Z417 1),Z4001,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1470,Z2254,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z645,Z4087,Z645,Z645⟩,(R u80 Z1640 80),Z2381,Z3390⟩,⟨⟨Z920,Z4166,Z920,Z920⟩,(R Z1839 u44 44),Z2577,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3948,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1213,(R u120 Z2054 120),(R u57 Z2923 57)⟩,⟨⟨Z479,(R Z4020 u20 20),Z479,Z479⟩,Z1519,Z2276,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z694 u16 16),Z4107,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1723,Z2401,Z3495⟩,⟨Z969,(R u37 Z1873 37),Z2633,Z3778⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3966,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u121 Z1268 121),Z2117,(R u121 Z2944 121)⟩,⟨⟨Z510,Z4038,Z510,Z510⟩,Z1546,Z2333,(R u120 Z3295 120)⟩,⟨⟨(R u80 Z756 80),Z4125,(R u80 Z756 80),(R u80 Z756 80)⟩,Z1761,Z2428,Z3598⟩,⟨(R u21 Z1049 21),(R u37 Z1910 37),(R u37 (R u21 Z2720 21) 37),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R u37 Z1971 37),Z2823⟩,⟨⟨Z309,Z3989,Z309,Z309⟩,(R u28 (R u27 Z1347 27) 28),Z2197,(R u57 Z3117 57)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4074,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z1589,Z2367,Z3321⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4148,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1809,Z2511,Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3909,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),Z2024,(R u120 Z2893 120)⟩,⟨⟨(R u65 Z440 65),Z4005,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1484 85),(R u76 Z2258 76),Z3192⟩,⟨⟨Z651,Z4092,Z651,Z651⟩,(R u80 Z1652 80),Z2386,Z3415⟩,⟨Z924,(R Z1844 u44 44),(R (R Z2591 u116 116) u122 122),Z3752⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3952,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1218 120),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨Z491,(R Z4024 u20 20),Z491,Z491⟩,Z1530,(R u101 Z2307 101),Z3254⟩,⟨⟨(R u80 Z700 80),Z4112,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1728,Z2411,Z3524⟩,⟨(R Z984 u91 91),(R u101 Z1891 101),(R Z2642 u116 116),Z3784⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3970,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1288,(R Z2142 u58 58),(R u121 Z3028 121)⟩,⟨⟨(R u27 Z529 27),Z4042,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u27 Z1554 27),Z2340,(R u120 Z3299 120)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4130,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,Z1771,Z2435,Z3619⟩,⟨(R u85 Z1062 85),(R u37 Z1915 37),(R u101 (R u85 Z2746 85) 101),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),(R u101 Z1986 101),(R Z2830 u56 56)⟩,⟨⟨(R Z350 u69 69),Z3993,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u27 Z1358 27),Z2219,(R u121 Z3138 121)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4079,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,(R Z1601 u91 91),Z2373,Z3328⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4153,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1813,Z2547,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3917,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),Z2042,(R u120 Z2901 120)⟩,⟨⟨(R u65 Z449 65),Z4011,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1500,Z2263,Z3204⟩,⟨⟨Z663,Z4099,Z663,Z663⟩,(R u37 (R u1 Z1672 1) 37),Z2390,Z3456⟩,⟨Z929,Z1857,Z2598,Z3760⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,(R u120 Z1224 120),(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z498 76),(R Z4028 u20 20),(R u76 Z498 76),(R u76 Z498 76)⟩,Z1537,(R u101 Z2316 101),Z3260⟩,⟨⟨Z724,Z4116,Z724,Z724⟩,Z1750,Z2416,Z3566⟩,⟨Z1027,(R u101 Z1896 101),Z2646,Z3791⟩⟩,⟨⟨⟨Z186,Z3974,Z186,Z186⟩,(R u28 Z1300 28),(R Z2164 u122 122),Z3052⟩,⟨⟨(R u76 Z539 76),Z4047,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u27 Z1560 27),Z2344,Z3303⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4134,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,Z1782,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3651⟩,⟨(R u85 Z1068 85),(R u101 Z1934 101),(R Z2776 u56 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3899,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R u120 Z2840 120)⟩,⟨⟨Z402,Z3997,Z402,Z402⟩,(R u28 (R u27 Z1401 27) 28),Z2250,Z3155⟩,⟨⟨Z622,Z4083,Z622,Z622⟩,Z1606,Z2377,Z3341⟩,⟨⟨Z883,Z4159,Z883,Z883⟩,Z1819,(R Z2563 u58 58),Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3943 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,Z2048,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z466,Z4015,Z466,Z466⟩,Z1513,(R u76 Z2267 76),(R Z3209 u122 122)⟩,⟨⟨(R Z669 u69 69),Z4103,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),Z2395,Z3465⟩,⟨Z936,(R Z1867 u116 116),(R Z2615 u59 59),Z3769⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3961,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨Z502,(R Z4033 u20 20),Z502,Z502⟩,Z1542,Z2325,Z3291⟩,⟨⟨(R Z749 u16 16),Z4121,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1754,Z2424,Z3578⟩,⟨(R (R Z1039 u92 92) u116 116),Z1905,Z2661,Z3821⟩⟩,⟨⟨⟨Z261,Z3979,Z261,Z261⟩,Z1331,(R Z2169 u122 122),(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨(R u76 Z547 76),Z4066,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1569,Z2348,(R u120 Z3307 120)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4139,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,Z1791,(R u80 Z2465 80),Z3656⟩,⟨Z1076,(R u101 Z1939 101),(R u120 Z2792 120),Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
