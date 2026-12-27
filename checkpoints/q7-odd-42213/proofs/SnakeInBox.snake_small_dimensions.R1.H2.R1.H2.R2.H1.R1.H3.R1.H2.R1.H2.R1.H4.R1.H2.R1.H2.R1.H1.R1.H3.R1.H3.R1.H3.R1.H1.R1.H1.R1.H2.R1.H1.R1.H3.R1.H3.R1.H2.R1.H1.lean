import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2721609 : Store4 := (node (node (node (node (node (lf 155655) (lf 12148170899) (lf 1794205) (lf 3408225)) (node (lf 96217938927759) (lf 35738356211759) (lf 66528037642343) (lf 139648580960286)) (node (lf 87421711769747) (lf 56630687899719) (lf 2056403) (lf 12885778496)) (node (lf 1532077) (lf 16040714383) (lf 3547567) (lf 1532077))) (node (node (lf 10000343173) (lf 1396146674501730326) (lf 123710025195735) (lf 3375481)) (node (lf 1812127763) (lf 106115691307167) (lf 68727060930605) (lf 12215189558)) (node (lf 8191210140627843072142) (lf 8486466157489704943750) (lf 17181909208) (lf 16644595832)) (node (lf 15906218149) (lf 123709085556937) (lf 3490079) (lf 15906218149))) (node (node (lf 11208351879) (lf 4228341787) (lf 1843297) (lf 3539327)) (node (lf 12147990677) (lf 1441187619047702584) (lf 69826438291535) (lf 105565196386356)) (node (lf 99517413499013) (lf 972891882211819656) (lf 140204578824383) (lf 14362173526)) (node (lf 12819226791) (lf 1777813) (lf 3244337) (lf 12819226791))) (node (node (lf 110512261111941) (lf 35738221912093) (lf 1892455) (lf 131951865233436)) (node (lf 100615985488007) (lf 1614019) (lf 13577312605488510992464) (lf 109963377180726)) (node (lf 100617059360903) (lf 1712333) (lf 1157564758855909600) (lf 139653278580836)) (node (lf 106114751783081) (lf 999917878962077846) (lf 3227973) (lf 106114751783081)))) (node (node (node (lf 1597573) (lf 11363464596172608667668) (lf 123159933714588) (lf 3514795)) (node (lf 1187857) (lf 69823350956063) (lf 62129454227529) (lf 12885426211)) (node (lf 1286173) (lf 56630687883271) (lf 1728691) (lf 12885917760)) (node (lf 1925307) (lf 62128917192783) (lf 3211535) (lf 1925307))) (node (node (lf 11074183301) (lf 104465887019158) (lf 123710025162911) (lf 3506553)) (node (lf 14161207443) (lf 140200551866551) (lf 132507057823949) (lf 13423149128)) (node (lf 106113677910161) (lf 57729796874249) (lf 17114816699) (lf 17047249022)) (node (lf 1433647) (lf 132506252353737) (lf 3227943) (lf 1433647))) (node (node (lf 13356032135) (lf 16845873339) (lf 23623114832) (lf 123154966773776)) (node (lf 5838659603) (lf 141300197744829) (lf 132507192058031) (lf 117659824472116)) (node (lf 1368103) (lf 12175328519692063703106) (lf 1153061708313116862) (lf 139652339056726)) (node (lf 16040583343) (lf 52232641372183) (lf 3424567) (lf 16040583343))) (node (node (lf 900812293645844612) (lf 95509714816837451367415836) (lf 1612349146718330918) (lf 10603487262)) (node (lf 963857191810515078) (lf 1613893) (lf 13577312604388730732592) (lf 126456051843126)) (node (lf 1035923583082487942) (lf 15906480325) (lf 3162371) (lf 139653412798566)) (node (lf 132504104607919) (lf 16711885015) (lf 3490121) (lf 132504104607919)))) (node (node (node (lf 106662426886276) (lf 99517749035156) (lf 53332690034719) (lf 3178861)) (node (lf 10035389073414974177288) (lf 69823216672799) (lf 909419) (lf 15301640227)) (node (lf 10537361549) (lf 127008023060679) (lf 991285) (lf 15033172035)) (node (lf 4094042157) (lf 62128917192777) (lf 3375385) (lf 4094042157))) (node (node (lf 2617319431) (lf 3825655861) (lf 122610245099679) (lf 3391869)) (node (lf 1946329093) (lf 140200551833759) (lf 1080994218401956012) (lf 15436415078)) (node (lf 1008911880453079196) (lf 12101532530700077023240) (lf 2089087) (lf 126457259802696)) (node (lf 4228243495) (lf 1761491) (lf 3195179) (lf 4228243495))) (node (node (lf 1140924421) (lf 9224227824150620029082) (lf 15504023779) (lf 9664692240)) (node (lf 5838659591) (lf 141300197728417) (lf 140203773452463) (lf 12080472116)) (node (lf 10846928735012479320070) (lf 1794255) (lf 141304358969537) (lf 15033401440)) (node (lf 35737416622097) (lf 1540282755446259734) (lf 3350935) (lf 35737416622097))) (node (node (lf 95118293082253) (lf 106115557138605) (lf 131407143297191) (lf 109961766567966)) (node (lf 1543675913) (lf 15369576645) (lf 141303419347121) (lf 139650191573046)) (node (lf 96768366002340) (lf 14027448519) (lf 3252619) (lf 1015915)) (node (lf 106114751766673) (lf 16711950553) (lf 3342667) (lf 106114751766673)))) (node (node (node (lf 4630585349) (lf 34638441930791) (lf 69825498701903) (lf 3375473)) (node (lf 7674638256168252833928) (lf 140200686117051) (lf 2056427) (lf 16643981347)) (node (lf 10551960982613777399830) (lf 118211393151111) (lf 2039929) (lf 15435874371)) (node (lf 12685025453) (lf 123709085573321) (lf 3490073) (lf 12685025453))) (node (node (lf 10134560903) (lf 4362543157) (lf 140202699579551) (lf 3359103)) (node (lf 10537312403) (lf 9371810785588751483038) (lf 62129856897103) (lf 16644374648)) (node (lf 125905692598437) (lf 972891882211819716) (lf 1720444884026638398) (lf 13422788680)) (node (lf 91277957943850287122137102) (lf 14430134419) (lf 3326251) (lf 91277957943850287122137102))) (node (node (lf 92918464454791) (lf 68723839311931) (lf 129757741858980) (lf 105563585773596)) (node (lf 47832446984199) (lf 1153027620231053472) (lf 9372026984762365821102) (lf 12080611380)) (node (lf 127005338443943) (lf 1679437) (lf 141303956250849) (lf 15772450916)) (node (lf 62125695672337) (lf 122609976533143) (lf 3506497) (lf 62125695672337))) (node (node (lf 918828892453707908) (lf 864795044787617948) (lf 130857387475110) (lf 10604077086)) (node (lf 1261038683465875464) (lf 15369543813) (lf 1085498367919390896) (lf 117660629778496)) (node (lf 96768365985928) (lf 14966972615) (lf 3350935) (lf 139654083887216)) (node (lf 132504104607913) (lf 2056411) (lf 3473751) (lf 132504104607913))))) (node (node (node (node (lf 9518817198302440767492) (lf 12550856883) (lf 1843405) (lf 3440993)) (node (lf 113810124972175) (lf 35738356211743) (lf 62129454243913) (lf 1376291)) (node (lf 102815008792731) (lf 47833655336967) (lf 2056371) (lf 15772155968)) (node (lf 1925293) (lf 8781650092566125265038) (lf 3383707) (lf 1925293))) (node (node (lf 11074084997) (lf 11437260579666835849238) (lf 140202833862875) (lf 3424633)) (node (lf 10134659219) (lf 140200686117039) (lf 68726792233005) (lf 12886278208)) (node (lf 8191210140077751713934) (lf 1646665) (lf 2040024) (lf 1015875)) (node (lf 12684992653) (lf 132505178579145) (lf 3522847) (lf 12684992653))) (node (node (lf 13355835527) (lf 12819341499) (lf 193520556818512) (lf 11275468816)) (node (lf 12147925125) (lf 1441187619047702576) (lf 69826438291503) (lf 12080144436)) (node (lf 125906229502117) (lf 972891882211803272) (lf 1153061709118554334) (lf 131955757547606)) (node (lf 11745419407) (lf 14564237461) (lf 3391797) (lf 11745419407))) (node (node (lf 110512261177481) (lf 68723839311917) (lf 61029942616135) (lf 136349911810076)) (node (lf 118208171532423) (lf 1630403) (lf 13577312605488510992432) (lf 117659958689846)) (node (lf 127005875364007) (lf 15906513101) (lf 1157564758855778496) (lf 131956831289446)) (node (lf 97318524493969) (lf 999917328870719638) (lf 3375433) (lf 97318524493969)))) (node (node (node (lf 1204359) (lf 103915996881045) (lf 1826911) (lf 3539297)) (node (lf 26939175854089) (lf 69823216705591) (lf 66527500738633) (lf 1597475)) (node (lf 1279055281468424212) (lf 118211393167559) (lf 137454121795762) (lf 139650862661696)) (node (lf 128655344124076) (lf 53331750395977) (lf 3522833) (lf 128655344124076))) (node (node (lf 7231862348606289805445) (lf 100617260679318) (lf 140202833862863) (lf 3539321)) (node (lf 7748434236364146507923) (lf 140200551866527) (lf 132507057823917) (lf 14362673238)) (node (lf 123708011454623) (lf 12101532530700077023300) (lf 16846119099) (lf 117661166649416)) (node (lf 3288719399) (lf 132505178546321) (lf 3309863) (lf 3288719399))) (node (node (lf 1122313) (lf 12819325083) (lf 17248821471) (lf 9664552976)) (node (lf 3691241495) (lf 141300197744817) (lf 140203907735759) (lf 123157382692916)) (node (lf 30239724199943) (lf 1695949) (lf 1148555359906676926) (lf 125359358771296)) (node (lf 16040452239) (lf 188022797295686) (lf 3506487) (lf 16040452239))) (node (node (lf 1155085) (lf 106115557187765) (lf 1612345848116068390) (lf 11275583518)) (node (lf 963870386419851410) (lf 11953940561512599404548) (lf 141303419363565) (lf 131953610063926)) (node (lf 1035927981531652230) (lf 1941709) (lf 3187075) (lf 16107044971)) (node (lf 106114751766697) (lf 123709622509769) (lf 3539273) (lf 106114751766697)))) (node (node (node (lf 1089541) (lf 846776247694688404) (lf 53332690001999) (lf 3309933)) (node (lf 6493974569610265067656) (lf 69823216607263) (lf 1941739) (lf 15435874339)) (node (lf 12684861595) (lf 118210990497927) (lf 1024101) (lf 15033983072)) (node (lf 3288702989) (lf 53331750363153) (lf 3408153) (lf 3288702989))) (node (node (lf 2617434119) (lf 4362543159) (lf 140202699612319) (lf 3416479)) (node (lf 3557007381) (lf 140200551768223) (lf 1067481769849749676) (lf 1376363)) (node (lf 319523) (lf 12101532530700077006856) (lf 210015244632158) (lf 13422649416)) (node (lf 3154436111) (lf 1794259) (lf 3244331) (lf 3154436111))) (node (node (lf 4899020805) (lf 1548349) (lf 1053968771944571074) (lf 139647641436176)) (node (lf 5838921751) (lf 869299194305052832) (lf 140203773255855) (lf 15772057652)) (node (lf 10847144907794593103878) (lf 1925327) (lf 141304358904033) (lf 139653010145376)) (node (lf 62126769446959) (lf 1540282755446259734) (lf 3375425) (lf 62126769446959))) (node (node (lf 112710479126669) (lf 106115557138589) (lf 130857387704518) (lf 117658348077086)) (node (lf 3825393673) (lf 13490495621) (lf 132507057660081) (lf 12885450816)) (node (lf 792726454291169416) (lf 14966989007) (lf 3260675) (lf 1925244)) (node (lf 132504104607917) (lf 16711885001) (lf 3457357) (lf 132504104607917)))) (node (node (node (lf 1409392645) (lf 11437260579666835849238) (lf 53332689936415) (lf 3457393)) (node (lf 1204243) (lf 106115691372719) (lf 1941613) (lf 1015843)) (node (lf 10551960982613777367054) (lf 127008023044231) (lf 206716307046456) (lf 1925187)) (node (lf 15906250925) (lf 132505178595529) (lf 3522841) (lf 15906250925))) (node (node (lf 11208302727) (lf 8120639541) (lf 140202699514015) (lf 3383707)) (node (lf 12147925139) (lf 1581121) (lf 62129856897071) (lf 1376380)) (node (lf 99517145063557) (lf 7969930299079227113608) (lf 141304358985967) (lf 139651399532616)) (node (lf 11879702695) (lf 14698569875) (lf 3457327) (lf 11879702695))) (node (node (lf 110510650499207) (lf 35738221977645) (lf 125909249589412) (lf 117658213859356)) (node (lf 100615985488019) (lf 1153027620096835744) (lf 9372022478413690945710) (lf 139650057355316)) (node (lf 100616656707719) (lf 5436448781) (lf 141303956250817) (lf 131956697071716)) (node (lf 62126769446929) (lf 999917878962176198) (lf 3522881) (lf 62126769446929))) (node (node (lf 9961593105864873598982) (lf 1564735) (lf 1071983720075411622) (lf 131951999451166)) (node (lf 153935386165256) (lf 8412634141899923931268) (lf 1153054011731607728) (lf 123158187999296)) (node (lf 876589) (lf 16040714439) (lf 3416479) (lf 16644014200)) (node (lf 132503030800529) (lf 1794203) (lf 3490135) (lf 132503030800529))))) (node (node (node (node (lf 1106053) (lf 12282388627) (lf 1843357) (lf 3473761)) (node (lf 113810124955783) (lf 69823350956087) (lf 66527500755017) (lf 12080021539)) (node (lf 120407194837147) (lf 56629748359175) (lf 1859795) (lf 131954281152576)) (node (lf 1532079) (lf 1712209) (lf 3178761) (lf 1532079))) (node (node (lf 13221568645) (lf 105015642742935) (lf 123710025162959) (lf 3449251)) (node (lf 14161191059) (lf 140200686117023) (lf 110016382146554406048989228) (lf 1376323)) (node (lf 88521357631633) (lf 44535120453641) (lf 17181909208) (lf 1597564)) (node (lf 15906349229) (lf 132506252353741) (lf 3178789) (lf 15906349229))) (node (node (lf 11208417415) (lf 12685107379) (lf 23623114846) (lf 98965710602256)) (node (lf 1237015) (lf 1441187619047669808) (lf 140203907735783) (lf 13087703092)) (node (lf 125906229436549) (lf 647245) (lf 1153061709118554302) (lf 136353804124246)) (node (lf 16040452263) (lf 118761350267028) (lf 3522869) (lf 16040452263))) (node (node (lf 756683911430455428) (lf 68723839311901) (lf 61029808136231) (lf 10469998620)) (node (lf 118209782210711) (lf 1728707) (lf 13577312605488510795824) (lf 123157516910646)) (node (lf 127005875298439) (lf 14027432077) (lf 1157564758318907584) (lf 136354877866086)) (node (lf 132503030849705) (lf 15101272279) (lf 3424585) (lf 132503030849705)))) (node (node (node (lf 1597575) (lf 103366241173668) (lf 53332690034775) (lf 3359079)) (node (lf 26939175837705) (lf 34638307647519) (lf 66528037642313) (lf 14362001443)) (node (lf 1279055281468424204) (lf 127007486189767) (lf 1024121) (lf 13422362691)) (node (lf 1417261) (lf 62128917192781) (lf 3227925) (lf 1417261))) (node (node (lf 1105927) (lf 104465886920854) (lf 123710025097375) (lf 3187075)) (node (lf 1220629) (lf 105015642808479) (lf 132507057627309) (lf 15033761888)) (node (lf 123708011454609) (lf 12101424440460528091144) (lf 1144052309766652090) (lf 123158724870216)) (node (lf 4228259887) (lf 8855446076609906966728) (lf 3326247) (lf 4228259887))) (node (node (lf 1140924423) (lf 16845889723) (lf 141302345441441) (lf 131951059927056)) (node (lf 5838725143) (lf 141300197744801) (lf 140203907735727) (lf 125356405981236)) (node (lf 56628540203047) (lf 1679555) (lf 141304358969585) (lf 131956428636256)) (node (lf 8781505959783715618958) (lf 188022797295638) (lf 3522871) (lf 8781505959783715618958))) (node (node (lf 9887652997286160605188) (lf 106115557187741) (lf 13208364209916567142438) (lf 98966650126366)) (node (lf 963870385950048390) (lf 13758963909) (lf 132507192107217) (lf 136351656640566)) (node (lf 92919941079177) (lf 1679501) (lf 3195139) (lf 16643981419)) (node (lf 97318390276241) (lf 136903762043081) (lf 3244363) (lf 97318390276241)))) (node (node (node (lf 1409359877) (lf 103366241058964) (lf 69825498701911) (lf 3342701)) (node (lf 7674638256168252850316) (lf 106115691405495) (lf 1958123) (lf 1925155)) (node (lf 12684861581) (lf 127007083520135) (lf 1024053) (lf 15301640259)) (node (lf 7315267629) (lf 62127843385361) (lf 3424537) (lf 7315267629))) (node (node (lf 4765048839) (lf 66524816023607) (lf 140202699579599) (lf 3506557)) (node (lf 10182836931262867980292) (lf 7084410014100092207262) (lf 1957999) (lf 1925288)) (node (lf 10773348923200854310916) (lf 119310502125705) (lf 210015244632126) (lf 131954818023496)) (node (lf 7449468967) (lf 1728659) (lf 3260715) (lf 7449468967))) (node (node (lf 4899086345) (lf 35738222026805) (lf 1876069) (lf 10469269532)) (node (lf 47832446984211) (lf 1153027620231151792) (lf 9372026984762366017742) (lf 131953475846196)) (node (lf 100617059377319) (lf 1794243) (lf 141304358904001) (lf 126459138850916)) (node (lf 35737416605713) (lf 122610110881991) (lf 3408193) (lf 35737416605713))) (node (node (lf 918828891648401540) (lf 106115557073053) (lf 130857387704486) (lf 123155906297886)) (node (lf 153933104447496) (lf 125907571875973) (lf 1153054011731837136) (lf 13087801408)) (node (lf 92919873962120) (lf 16040730831) (lf 3293443) (lf 136355548954736)) (node (lf 132503030833297) (lf 1794139) (lf 3359063) (lf 132503030833297)))) (node (node (node (lf 4630683653) (lf 1396149973103861798) (lf 69825498701855) (lf 3482023)) (node (lf 1543675923) (lf 106115691372703) (lf 68727060930661) (lf 17046683683)) (node (lf 7010483411371519295630) (lf 7896134315035445444742) (lf 17181909208) (lf 16107044931)) (node (lf 12684992677) (lf 132506252353743) (lf 3391773) (lf 12684992677))) (node (node (lf 13355786375) (lf 8120705081) (lf 9371954918371161194702) (lf 3441023)) (node (lf 99516339626117) (lf 35738356260913) (lf 69826572574799) (lf 17047027838)) (node (lf 125906229469349) (lf 936859236700815496) (lf 141304358887615) (lf 123159664394326)) (node (lf 12819243183) (lf 14161584277) (lf 3178801) (lf 12819243183))) (node (node (lf 110512261111943) (lf 35738221977629) (lf 1062975421309026468) (lf 123155772080156)) (node (lf 118208171532435) (lf 565315) (lf 1974385) (lf 105565330604086)) (node (lf 127005875314855) (lf 7315497029) (lf 141303956119745) (lf 136354743648356)) (node (lf 11215908654132681342992) (lf 999917878962176150) (lf 3547567) (lf 11215908654132681342992))) (node (node (lf 87420906365063) (lf 35738356244535) (lf 66527500755045) (lf 136350046027806)) (node (lf 153935386148872) (lf 1630279) (lf 1153054011597390000) (lf 125357211287616)) (node (lf 10994736881380318609442) (lf 13893165199) (lf 3449251) (lf 139654620758136)) (node (lf 12282405043) (lf 14967070875) (lf 3318163) (lf 12282405043))))) (node (node (node (node (lf 1204357) (lf 3825639445) (lf 1679517) (lf 3490145)) (node (lf 783713206245908614) (lf 69823350956079) (lf 66528037642341) (lf 12214255651)) (node (lf 981886983818403986) (lf 56630687948871) (lf 1859763) (lf 136352327729216)) (node (lf 1925295) (lf 53331750412361) (lf 3293453) (lf 1925295))) (node (node (lf 11074117765) (lf 104465887019174) (lf 140202833862871) (lf 3473785)) (node (lf 12013723795) (lf 105015911309471) (lf 110016824868412175078228012) (lf 1597608)) (node (lf 106113677910173) (lf 57729259970569) (lf 17114816731) (lf 17046683715)) (node (lf 8707709976289488437388) (lf 132505178579089) (lf 3211559) (lf 8707709976289488437388))) (node (node (lf 13355901063) (lf 12685107355) (lf 193520556818512) (lf 105562780467216)) (node (lf 3691175955) (lf 1441187618913452080) (lf 132507192058063) (lf 109963242962996)) (node (lf 1026919682631049348) (lf 745549) (lf 1153061709118423230) (lf 14362312790)) (node (lf 12819226767) (lf 1761367) (lf 3359031) (lf 12819226767))) (node (node (lf 900799099506311300) (lf 68723570745373) (lf 1612349146718330950) (lf 139648446742556)) (node (lf 118209782145159) (lf 1859779) (lf 13577312605488242360368) (lf 125356540198966)) (node (lf 819750800968704134) (lf 1679557) (lf 1157561459784024256) (lf 15436054630)) (node (lf 106114751783057) (lf 14564384969) (lf 3457353) (lf 106114751783057)))) (node (node (node (lf 1597587) (lf 103366241173652) (lf 69825498701915) (lf 3457383)) (node (lf 44533509398537) (lf 69823216672815) (lf 893035) (lf 15033172003)) (node (lf 1279055281468375052) (lf 113812943986823) (lf 991333) (lf 14362001475)) (node (lf 3288703013) (lf 53331750395921) (lf 3277077) (lf 3288703013))) (node (node (lf 1006706695) (lf 855784546461073558) (lf 140202699612375) (lf 3219847)) (node (lf 1946329107) (lf 140200551833775) (lf 130307497500845) (lf 15302197348)) (node (lf 1008894837821505680) (lf 12101532526851584983048) (lf 208915598770236) (lf 125357748158536)) (node (lf 7449485359) (lf 8855446076609906966672) (lf 3162411) (lf 7449485359))) (node (node (lf 4899020807) (lf 16845856923) (lf 9445746397715736690848) (lf 136349106503696)) (node (lf 3691175943) (lf 141300197728433) (lf 140203773452495) (lf 126455917625396)) (node (lf 56628540137479) (lf 1695939) (lf 141304358969569) (lf 136354475212896)) (node (lf 1450033) (lf 188022327394326) (lf 3277117) (lf 1450033))) (node (node (lf 86321394720901) (lf 103916399665309) (lf 127008828350631) (lf 105563719991326)) (node (lf 963870386419851398) (lf 125907840344261) (lf 141303419347153) (lf 12214829110)) (node (lf 792726454291169416) (lf 1695823) (lf 3227907) (lf 16644923512)) (node (lf 132503030833321) (lf 15101272265) (lf 3293515) (lf 132503030833321)))) (node (node (node (lf 2483101701) (lf 1499191) (lf 53332690001951) (lf 3285391)) (node (lf 7674638256168252850312) (lf 106115691405471) (lf 1925347) (lf 16107044899)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 827445) (lf 15302418532)) (node (lf 11879686309) (lf 62128917192721) (lf 3473689) (lf 11879686309))) (node (node (lf 9597689991) (lf 8120639543) (lf 122609976598687) (lf 3539325)) (node (lf 99516339626131) (lf 9371810785588751548590) (lf 69826572574823) (lf 16107503728)) (node (lf 99517413531813) (lf 119311039013001) (lf 210015244501054) (lf 136352864600136)) (node (lf 4228243471) (lf 14698602707) (lf 3309867) (lf 4228243471))) (node (node (lf 9740205138888510980100) (lf 35738222026781) (lf 129757741859012) (lf 11275567132)) (node (lf 47832447049751) (lf 1153027620231151776) (lf 8855513644349823500462) (lf 136351522422836)) (node (lf 96218610196615) (lf 1053962173398220994) (lf 141304358772929) (lf 15301697636)) (node (lf 62126769446957) (lf 119311441649815) (lf 3440961) (lf 62126769446957))) (node (node (lf 918828892453732493) (lf 103915996946589) (lf 127008761233574) (lf 125354929586206)) (node (lf 153935386165268) (lf 15369609413) (lf 1153054011731837104) (lf 109964048269376)) (node (lf 96768366002312) (lf 14027448463) (lf 3326211) (lf 16107143280)) (node (lf 106114751733905) (lf 1827035) (lf 3424599) (lf 106114751733905)))) (node (node (node (lf 9463472261) (lf 1396149973103861782) (lf 69825364418591) (lf 3252619)) (node (lf 1812111379) (lf 140200686117047) (lf 68727060930637) (lf 12080971828)) (node (lf 8191210140627843104910) (lf 8486430125394151096454) (lf 2097401) (lf 16643981379)) (node (lf 11611185293) (lf 132505178595473) (lf 3522845) (lf 11611185293))) (node (node (lf 10134610055) (lf 4228358203) (lf 9371954918371161129118) (lf 3506559)) (node (lf 10537312389) (lf 11806208975238779568176) (lf 69826572574767) (lf 100067638165556)) (node (lf 125905424130181) (lf 972888033719779464) (lf 141304358756543) (lf 125358687682646)) (node (lf 16040468655) (lf 1777861) (lf 3211569) (lf 16040468655))) (node (node (lf 92918464454789) (lf 68723839311925) (lf 129757741613220) (lf 10469859356)) (node (lf 118209782145171) (lf 581699) (lf 62129722499121) (lf 12214362166)) (node (lf 127004935774343) (lf 12249124497688531337228) (lf 141303419248833) (lf 15301836900)) (node (lf 11216124826914795126800) (lf 972895731106496662) (lf 3178821) (lf 11216124826914795126800))) (node (node (lf 113809185431687) (lf 69823350956091) (lf 57731273498697) (lf 10604216350)) (node (lf 1269787) (lf 47834058006599) (lf 2056419) (lf 126456722931776)) (node (lf 1433773) (lf 16040845519) (lf 3514795) (lf 17046683772)) (node (lf 12550840499) (lf 1843419) (lf 3375457) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf2a3c0c2830581 0x189430147838602 0x7f411447858b2a 0x2f409d82148f0f) (w 0x1e2e14885368f13 0xa6614c82a30315 0x16442c185f507a1 0x1e3e20b878d81f6)) (q (w 0xf6a3c8c41707a1 0x18ec2fa4793886a 0x1e5e31d85c68f2b 0x10743c547998b22) (w 0x18c631986308f17 0x169409a479b8c02 0x4d600185690ad6 0x3da2d2c50708e9))) (q (q (w 0x12dc29a479d81a6 0x140628085428f3f 0xf343d0c7950b21 0x15f431e85368f47) (w 0x35c10f47a58bee 0x1ea631d86388f4f 0x30c179c2f30789 0x81410181068f57)) (q (w 0x1e4606687908f5b 0x1ebe3a8855d0e11 0x1d44384812b0cfd 0xa5c150818a8f63) (w 0x1b5c1f986c6852f 0x1c1c1f986f68f67 0x1676319859c8f6b 0x1d3c33e812b0e0d)))) (q (q (q (w 0x1ee62a887088f6f 0x18ec2ff47bb8efe 0x111c3dfc6390f7b 0x1f0e2ff84468f83) (w 0x17e23e2c7bb0ef5 0x8a2307c60f0c3a 0x1ef42fa47c78562 0x1f2e2ff84488f93)) (q (w 0x11da3e6c7c90795 0x182430347cf82ba 0x1f1a3e9c5d90fa3 0x1d640c547d583fa) (w 0x14da3ebc137027a 0x8d410e47d9850a 0x1f6e31d85d2846b 0x62a3eec7970ba5))) (q (q (w 0x6cc10e47df83d6 0x18ec30c41b3836e 0x16dc2fe85ee836f 0x8aa30cc17d0692) (w 0x80410747e182b6 0x2ec00847e38176 0x1f9e0fc82d48fcb 0x8523f4c3130021)) (q (w 0x15e42dc47eb826e 0x101c1ab45b982fa 0x7f410747ed8802 0x1fc60cb818a8fdf) (w 0x42319c6330b85 0xc4c1ef47218e42 0x1fd60ae84788fe7 0x62a3fbc1550459))))) (q (q (q (q (w 0x1f6c31c42a98552 0x1fa617187e88fb7 0x188e2eb86250c45 0x5f2306c63b0c19) (w 0x6dc31c45b78b6e 0x18e60af8176836f 0xf323fcc7db0f3d 0x17fc3fdc5830bea)) (q (w 0x1ffe20a84470ffb 0x1f92400c5130e5d 0xfe428547e58186 0x86e3ee821a87f3) (w 0x12c2401c2850439 0xff421e480586d2 0x476090811d06f2 0x142a1fec2f108b5))) (q (q (w 0xfcc291443d8a56 0x1fb617187ec8a57 0x172c2bf85fb0795 0x201e1428415043a) (w 0x18f4404c6250bed 0x1792406c3cb1017 0x2046301880f8c4a 0x205622388138662)) (q (w 0x172631e86250b91 0x12c240bc537043a 0x206622b845b0342 0x12c40cd81a102f1) (w 0x1ef63de85c68343 0xf2a40dc1fd0421 0x17c0bc43cb882a 0x207e3df8536903b)))) (q (q (q (w 0x2aa2bbc5790aed 0x13c440245798402 0x11640bc845b0336 0x6740c54805827a) (w 0x1e1c108820f054e 0x18242fd482183fa 0x20961c884469047 0x1114413c7d30581)) (q (w 0x1f363e684449053 0xd5a415c3910891 0x13ec27b8371095a 0x66c27a44ad85c6) (w 0x1f24222482d89f6 0x14761f4851c905f 0x882418c125012d 0x20ce2fd857f0b96))) (q (q (w 0x14a40c5483587a2 0x10540698834906f 0x20e61f986a8906b 0xb1a3c7c0cd0f1d) (w 0x18242f4483b839e 0x166e2c0859a8bd3 0xb6c16c8275052d 0x31407d483d824e)) (q (w 0x21061cb8446907f 0xa421c3850891 0x10f22b7c5710ade 0x57434f4571876e) (w 0x7f410648458d7e 0x17362c085cc908f 0x42422c2331089 0x212610787890402)))))) (q (q (q (q (q (w 0x200a425c1590315 0x16042e248038466 0x17160a188468b03 0xcaa408c8110891) (w 0x16cc0be484d8722 0x1aa40ae86e08b67 0x17b62f68348909f 0x62a428c26b0315)) (q (w 0x2124429c27704de 0x21561c986529093 0x181430dc61d0c35 0x216622484e910af) (w 0x1dfc42dc54d0eed 0x217e014820e90bb 0x83a034c02300d1 0x8cc35f4861833a))) (q (q (w 0x18742f348638472 0xb12432c5970bcf 0x15432148678bae 0x15ac2b4800290d3) (w 0x15ae41983ce8ad3 0x1e841e7483381a6 0x21ae069879d0f43 0x152a24cc499106d)) (q (w 0x21240b348378866 0x1a8411986a29093 0x21be0ae86a290db 0x175c438c6250b29) (w 0x20fa43ac0f710e7 0xa0c111483f8096 0x105441783ca90ef 0x21ee02980fc90f3)))) (q (q (q (w 0x148c43ec3e90d55 0x33c0eb813490ff 0xb1c00b8517018e 0x176410480f701fa) (w 0x15f42bf85c30b2a 0x180430186070af6 0x2cc12e8391088e 0xd4c4248408802f)) (q (w 0xfcc18e834b06a2 0x5740ac852307d2 0x4d617180490fca 0x90c2a588790d79) (w 0x83c0ce818b0492 0xbf40b381fd1036 0x59e35a84710092 0x5142bdc5130d5d))) (q (q (w 0x142c1da80110b2b 0x20c432145c385c6 0x3ec43b80550cd6 0x160c2bf85910b96) (w 0xf3c06985f50bf6 0x154413c86a310da 0x84403485c30a5a 0x1aec17187e505fa)) (q (w 0x1a8406986a90d6a 0x1a8c168812080d3 0x18f43c587d90cd6 0x10541e885f70afa) (w 0x8042a580ed0d7a 0xd4417e80690a06 0xc741bc837106fa 0x1aac35080d305c6))))) (q (q (q (q (w 0x3b62ff844480d3 0x1054168c82f07a1 0x140c2a586bd0a5b 0x1a840698069041e) (w 0x6140e081bb02c6 0xc741bc816702fe 0xbf429183e90d56 0x1f9423784710292)) (q (w 0x147c29582e30092 0x116a034c441026a 0x17d41e7416785f2 0xb1c43980fa8afb) (w 0x160c2e382208aff 0x17de28a86ee8b87 0x1bba2fdc3e90a45 0x17ec28a8747106a))) (q (q (w 0x882303c14905fa 0x102c2e383dd018a 0x19943e580170b06 0xec439c87ed0722) (w 0x524188831707d2 0x5e391869b0ee6 0x217400b88330e8d 0x181c0a482fd0a2a)) (q (w 0x145438440178bee 0x1eea00bc0170b07 0x181c00b82bb0a2a 0x47614e811c802f) (w 0xf442e3c7c9088d 0x3ea31ec4150c0f 0x105c303478b90ca 0x1f2e28a86ba8f77)))) (q (q (q (w 0x1af23f2c01702ba 0x142a3f6c6ab082a 0x2aa418c3b5040a 0x1a7a419c0b90202) (w 0x18f23f2c0690fca 0x1b6c31ec6d50722 0x1afc06985510ab6 0xaac2a548358d92)) (q (w 0x153441586d49093 0x20d436088070db6 0x34c2be863b0bfe 0x5c36486c70d7e) (w 0xbf40a487e502ba 0x5e186831700d2 0x8a409181270f59 0x1afc08ec29d023a))) (q (q (w 0x31406680d30cda 0x15442ad86db0c7a 0x1b2436388450d82 0xd44034844105fa) (w 0xc3418b837d06f2 0x4743354069802e 0xdf41bc835102ba 0x2064373411d862e)) (q (w 0xcb419882e90912 0x111c30186250bca 0x33408e86eb0722 0x11bc17e80c501e6) (w 0x3ce1a583530882 0x4762ff88250dd5 0x4740ae88250d6d 0xf442fa863b0bfe))))))) (q (q (q (q (q (q (w 0x110417e856501e6 0x47643786dc81e7 0xc5c3f680f30d55 0x1bc21a9c30d109e) (w 0x57437180f3082a 0xc34427831706a6 0x8e408e855b0aa2 0x147c00b80690462)) (q (w 0xb8c2fd831c802f 0x5e2958049002e 0x181a034c7d30891 0xec41ee40f38722) (w 0xc362948848823b 0x9e21a9c27110a1 0x1454365446f833a 0x86e10d82c48afb))) (q (q (w 0x148a2f2c5150efd 0x5c3a985f587e2 0x18ee43a82c68c4b 0xb1a31ec3b10789) (w 0x4d435647ad84ca 0x5c28f86250a9e 0x18942a787510afa 0x14da09ac0170a3e)) (q (w 0x13da2bec41f0512 0xd4a312c4fb06c6 0x1f9616c82d703ce 0xb5c16d81f10531) (w 0x20d61ca8330900f 0x1482422c4b70a65 0x156428f484987e2 0x5fc0c082b88ab3)))) (q (q (q (w 0x21462288476909f 0x21be003800501d1 0x211a43ac42507b5 0xf7a42fc1fd10be) (w 0x9d40c548798772 0x219407a427584da 0x12411548818662 0xdec26c4883808e)) (q (w 0x13042618618910b 0x22262288474910f 0x113a1fdc3fb020d 0x11ba445c39d084a) (w 0x11be108820f0486 0xd4c14b81bb05b1 0x7c414b488d84e2 0x732447c2d705b6))) (q (q (w 0x223414b81e70102 0x2236447827106a6 0x22460a482fd08ed 0xf32128c10304a1) (w 0xa7c11348939016 0x225e1f2811c912b 0x22663a183010e69 0x11da3f8c1bd0fe1)) (q (w 0x13fc2a2489b807a 0x227e283820c913b 0x8420a0c141052d 0x15dc00148a18a0e) (w 0x228e180846c8aef 0xaa215cc2430571 0x61413c42a9855e 0x229e0a28210914b))))) (q (q (q (q (w 0x8aa454c1c5044d 0x22ae0fe87870382 0xd0215cc7870572 0x218410848ad862a) (w 0x176e2ee85da90c3 0x15f2457c30108d5 0xae220fc41f1126 0x7f410788ab1042)) (q (w 0x208614f87868573 0x24a458c4990a89 0x142a020c03b0082 0x2c07548b3814a) (w 0xa5c16c40eb81de 0x11411340ef8256 0x22de0df8498916b 0x8b245cc45108e5))) (q (q (w 0x17742d148bb853a 0x151c26684988b47 0x7cc16d44cd8a92 0xaac2a348bd84e2) (w 0x136a45fc4990316 0x125426a44db892a 0xc86171832089ab 0xc7a26bc49509ad)) (q (w 0xb9c229431f85c6 0xc76171831c88a7 0x136217dc2e105f5 0x124c25844d9892a) (w 0x12ce24984b28963 0x129a24ac4951109 0x123c25244a7891e 0x5460998150894b)))) (q (q (q (w 0xbaa0a9c13302a5 0x11fc45742eb85ba 0x35e06b8876910b 0x6820c1c1830959) (w 0x4a444741a18926 0x221e2488886895b 0xa446c1291119 0x15b400145758aea)) (q (w 0xe2b980028adb 0x5f22b9c5af02f9 0x16d40be45af8b62 0x6e62dd81b882fb) (w 0xd222d8c5ef0691 0x17cc1af43498be2 0x6e630e81b886bf 0x16621afc61d06bd))) (q (q (w 0x18242d045998c12 0x167e2ee859e8b43 0x15ca2c5c5dd0b15 0x18bc2b645738c5a) (w 0x16be31785ae8adb 0x16a22c6c61f0b19 0x187c2f045a98c3e 0xe30b80028b6b)) (q (w 0x161a0bec61702f9 0x17f42ba45878bfa 0x16c62fe85b08aeb 0x422d6c5d10b59) (w 0xb94008434f869e 0xb86170801085cb 0x422ddc68b0021 0xb9c00842e385c6)))))) (q (q (q (q (q (w 0xd361a6801085cf 0x421aac3550021 0x1c5c00845d18d4e 0x178637a80108bbb) (w 0x422f7c7250021 0x1c4c00845f18e52 0x4636280108be7 0xd5a007c00f06ad)) (q (w 0x341ab40098012 0x340078720801b 0x1e9a1abc76f0012 0x173410f45fd8506) (w 0xe9427a46098c82 0x9e410743a58952 0x13d6281852910c2 0x4f430bc2010421))) (q (q (w 0x187e15482288c3b 0x1b3a311c6230581 0x842316c6c70602 0x1a2e0fe862f8276) (w 0x121e243848d0e5d 0x1a9e286850f0ebd 0xf12362c199116d 0xa410646f587ce)) (q (w 0x1c4e40883328053 0x7c60f881e70315 0x14da38bc0c70add 0xe341a44725881e) (w 0x104422243898712 0x9460ff82508823 0x138e247849109c5 0x8041dc80dd0155)))) (q (q (q (w 0x1112055c0b70202 0x31c10f43b98f7e 0x39414e82288e53 0x103c222476f83fa) (w 0x204621783568f4f 0x5f6134817d0b9d 0x1e4a001c0030b1d 0x10c41ab42698616)) (q (w 0x2bc2ba458f886e 0x3400785e08b9f 0x33c38b45e18012 0x223e3d485368e2f) (w 0x1fca26fc4df0891 0x38c39047f381c6 0x6bc29a48af81ba 0xc441ed48b7835a))) (q (q (w 0xec41f383dc9183 0xb5413884cc9187 0x17ba462c555053e 0x2d2463c0e701be) (w 0x166c31540038006 0x232e26284fa9193 0x11ca466c8c90a35 0x9fc16048cf8622)) (q (w 0x27604e800291a3 0x1772199c3930665 0x234e004800f001a 0x178246ac0c30bdd) (w 0xd9c20445e18e06 0xe7c04a4703878a 0x3c17148d78106 0x16c430984a491b3))))) (q (q (q (q (w 0x234612c88d091b7 0x2376264816308e9 0xa7c46281f30999 0x13fc2a548c58aaa) (w 0x2386132866291bf 0x238e18980e707bd 0x1122472c3b107c5 0x175c16048139026)) (q (w 0x21cc07e48e790e2 0x23ae3cb821e91d3 0x23b62aa82990999 0x7cc0f482991161) (w 0xec446041e98aaa 0xd9c17d41f387ce 0x1c05d82fb878a 0x23061dc85369163))) (q (q (w 0xcba477c4c908f1 0x13fc23a48f185d2 0x23ce2a684c50a86 0x5c2a184ff08e5) (w 0x23ce2a688f3098a 0x88a47ac2b30999 0x17b23ccc0fb0f32 0xd4a47bc419081e)) (q (w 0x12b444687e50392 0xe3c224488d8252 0x23e62818210871f 0x236247dc2730429) (w 0x174a46cc30b0626 0x2ec17148eb91d6 0x23fe1d887aa91fb 0x219a480c60b0891)))) (q (q (q (w 0x125c229486790e2 0xd04012833888a7 0xd0605d83c4804b 0x135a014c029041d) (w 0xe419d49038392 0x1fe63fc82c4920b 0x1efe22287bf0a65 0x241e0608853041d)) (q (w 0x1362484c07d0125 0x154199490b86ea 0x243602780fa8667 0x243e0658283043d) (w 0x244606582830235 0x244e04b801f0129 0x111a0eac1d5058d 0x554113441b8836))) (q (q (w 0x245e21783da922b 0x11d243bc0cb10ed 0x24662988473026a 0x11c1bc83d90639) (w 0x246e20b866a87b3 0x149248ec7d10c51 0xe4c223452587e6 0x25c00f8078923f)) (q (w 0x314116401f812a 0x24861bc832080f3 0x1ae4491c50d0d75 0x249e28686b8924b) (w 0x1aea494c1fd0455 0x13140f4492b8af6 0x226e01d889a83d3 0x14e2496c5510a41)))))))) (q (q (q (q (q (q (q (w 0x1ff4222492f8f82 0x24ce18087cc9263 0x111a49ac6a90d62 0x246c3554937923a) (w 0x24e63ca87829237 0x181a49dc7ed1261 0x24f61c884170602 0x215e27388570891)) (q (w 0x151a49fc8a108b5 0x50c22c49418816 0x5c23a49438956 0x105c223494588e6) (w 0x25262288458928f 0x11124a5c54d0a3d 0x724454494d8c02 0x36c07085d09153))) (q (q (w 0x107c357866b028a 0x253e35580c50a26 0x206c35e88ab0bf6 0x8f435c82bb10da) (w 0x211a4a8c2390d3e 0x174413c80e7129e 0x254405180c30182 0x22ac0c2817f0d7a)) (q (w 0x8e434f82bb10da 0x28c06185d0929f 0x37c49886aa92a3 0x16542e84953818a) (w 0x254440d89530b2b 0xabc113816112a3 0x21b40fe88ab129e 0x58611c869f0576)))) (q (q (q (w 0x30c4a7c8a70af5 0x254434f495383fa 0x254615d886d0472 0x73c04680930c85) (w 0x166c03582c301ea 0x2b4305810f0bb6 0x4c413d846f088a 0xfc0708039044e)) (q (w 0x11040628951008a 0x195c132894d0b3a 0x21b40fe8161120e 0x8e434f86b50576) (w 0x3d40458642807f 0x4c4066811b0082 0x73c35e87c70cd6 0x168c3d482c30a6e))) (q (q (w 0x182c2ff85db0b36 0x9ec1158441088a 0x1ac4a980bb0ba2 0x1e1c23780ad021e) (w 0x241c32b8265007e 0xaec43681fd02c2 0x167411c869f0d6a 0xec41ef4041929a)) (q (w 0x10435583e900d7 0x11bc05d85d11106 0x241c4a9803f0f0e 0x21b40fe86b502c2) (w 0x1ae411c869f0576 0x174201fc6bb047a 0x1e1a020c0c30176 0x1aaa045c1fd116a))))) (q (q (q (q (w 0x10e4335408d8a3a 0x2363c1808c8237 0x4c613681f11079 0x1a8c0b0c5510a3d) (w 0x9b635d8927007e 0x1ac4161c4511289 0x23435445a3896e 0x12dc35b855b0a4a)) (q (w 0x1abc25a82c30d62 0xfc35185130f7e 0x1e54492826d0d7a 0xfe35d84450bfe) (w 0x168a046c55b0a3d 0x183c235426d896a 0x6de0db84e08a4b 0x12b22d1c52b0d51))) (q (q (w 0x6fc13a41318262 0x49c15282d70a92 0x22a424c41bf907a 0x12b615485490a8e) (w 0x174435d8041129d 0x22c0fe87c701b6 0x8e434f886d0562 0x17ec35c48b58d46)) (q (w 0x105c35586a3047a 0x22d601f88b50cd6 0x7f444183e907c1 0x19ac07282b90082) (w 0x22d435e87ed083a 0x8e411e869f0d72 0x102c35a86a310da 0x7c41694883807e)))) (q (q (q (w 0x50610a81410252 0xb2404083fb023d 0x17440a0827306a6 0x10420581ff0402) (w 0x19ac35a888d0252 0x220c01f86bd083a 0x8c01380928283 0x20409080dd0ba2)) (q (w 0x8441a982c9059e 0x4a44468141041e 0x1fb4441840b0d6a 0xfc35e841d0cd6) (w 0xa2c29a40278082 0x127c13686190283 0x144c29786af0942 0x18042ff86310f52))) (q (q (w 0x94c1a981a90892 0x1acc35286830d6a 0x1dbc3508419081e 0x220c01f841d0cd6) (w 0x85410085948353 0x1adc1cb81a9041e 0x1af4441855b0d76 0x190c020803f0fda)) (q (w 0xfc3f6851d004e 0x6a60b08882804f 0xfa408e4027804e 0x107433580e3023b) (w 0x9c0d486bd0fda 0x151a013c03f0816 0xf8c3f681a98aa2 0x8b428185090092)))))) (q (q (q (q (q (w 0x19aa0f8c40b0452 0xa7c14e86bd083a 0x39c070891a84db 0x49c08341f183e2) (w 0x70c1a881230242 0x5c1f68169063e 0x80c10283e307ba 0x394114822d0a12)) (q (w 0x1af43f6841d0cd6 0x1a8413681f102c2 0x102c013869f0462 0x9e4928883007e) (w 0xf3a01fc795079d 0x157442441f18602 0xb2614a87f084db 0x211a0b4c1bb02d1))) (q (q (w 0x9b449242c98592 0x1ab21f6c0270d5a 0x1ae401383fb8bea 0x9e1f686a3047a) (w 0xf3a1f6c40d1261 0x1144285455d81a6 0x1dbe11980f68b2b 0x1e92424c2330589)) (q (w 0x1b0a3d2c415050a 0x12d416148838a2a 0x246e16f855c916b 0x72e2a481cb0241) (w 0x150a493c50d0e45 0x10ac2a4494d898a 0xf124a8c4cb129f 0x10ec2a4495385e2)))) (q (q (q (w 0x1e542ae49558996 0x11441fe49578c42 0xf741bc83de92b3 0x25761b383c492b7) (w 0x151a475c8eb0581 0xf4a125c24f0496 0x153c28f424f81a6 0xf6c02383dc87a7)) (q (w 0x257e1d883e90a9f 0x4642d0c5a10b95 0x8cc065890f0506 0x258607183e28233) (w 0x24624b1c04507bd 0x15407d496589fe 0x150c481854692cf 0x25a60fd84fa9207))) (q (q (w 0x1c9c37984150fb1 0xf2c405854d0ab6 0x1bce16f854d0e4e 0x1bd617883b10de9) (w 0x146a393c31907c5 0x249c38f47d98c42 0x25ae1da89529017 0x87a4b6c45108b5)) (q (w 0x694258496f850a 0x249c291871e92e3 0x25d61db854e92e7 0x25ca4bbc80f0bad) (w 0x1c7e493871f07e2 0x1b7a272c61b09c9 0x2014441491b9236 0x1c64352871508a2))))) (q (q (q (q (w 0xcb424184890096 0x246c2fc85e70656 0x1c8c295870d0722 0x1c4416e871b05be) (w 0x1c3a2f3c51f0e3e 0x179e2f385f98bf6 0x147a386c2850a69 0xf0c10846f38de6)) (q (w 0x179c379871c8e1f 0x179e36f871f0e22 0xe9e1d380730131 0x179e40585e70bf1) (w 0x150a2fcc2f10671 0x1bce1bc86df86f6 0xf6a388c4170889 0xedc1ee4715863e))) (q (q (w 0x1c6e0ae81748e33 0x206a38ec15d0455 0xf0c22d471f827a 0x94615582509017) (w 0x220e09e81ff0419 0x5da3efc1e10fbd 0x11e248dc15903ca 0xa3c30c4927898a)) (q (w 0x6d40a849738516 0x1f3a0a8c46708d6 0x2ec2bc41b588a2 0x12343b14467876a) (w 0x34c10f4579890a 0x245a4bdc79712f3 0x12bc22e43b7876e 0x245e20a83cc895f)))) (q (q (q (w 0x15f2342c5150d09 0x1a422bec8230c7e 0xf4231fc6830e3e 0x183e18088850c1e) (w 0x89a442c4151261 0x9ec460497d82ba 0x3144c0c78712ff 0x10542224983882a)) (q (w 0x10543fec9830ffa 0x261620e83b89307 0x16ec229824d1165 0x4dc0ad815d0316) (w 0x1a0a459c1fd0d2a 0xaa413b820d026e 0x19a4346841f0d3a 0x16ec070808b01ce))) (q (q (w 0x3140fe8695017a 0x239c07b40bd8146 0x211c0cc816e91cf 0x1a7401382a9026e) (w 0xfc4347898311ce 0x11413d868d0a46 0x1a54045803901ce 0x195413280ad018a)) (q (w 0x16ea05ec69b017a 0x2f605180bd0186 0x2f434d85130c7d 0x18fe1c88812817b) (w 0xe402282c902ed 0x83c05185bb0116 0x19560fe869510be 0xd4c48ac29b1229))))))) (q (q (q (q (q (q (w 0x2f434486830caa 0x11ba05ec1fd0d2a 0xd4c3c388530176 0x7f405e88ab0d2a) (w 0x16ec01081788cab 0x11bc115815b0caa 0x6641a981fd10a6 0x1e1c121818b033a)) (q (w 0x1a0c34a80bd1156 0x1a0c09e88b28cab 0x195442f820f041a 0x2f43c388ab0456) (w 0x30c31740bd83fa 0x195607387e08c5f 0x1a623f0c3e711fd 0x143c348485f8a1a))) (q (q (w 0x18bc2dd48ab8e3e 0x8ac0ad80bb1167 0x840ba48ff83fa 0x107c34e49838276) (w 0x4dc16482a90d12 0x5d40bb86690416 0x39c01c80e10d1a 0x1a5411289830b76)) (q (w 0x22ca105c0a3018a 0x28c1058227008a 0x107a105c1fd11fe 0x82c45542c9819a) (w 0x222205ec0bd0d32 0x2f4341420b82c6 0x107e2848210817b 0x233a284c3970891)))) (q (q (q (w 0x34c48b45bb88a2 0x17262e485348cd3 0x8cc1104699850a 0x144c34d488981a6) (w 0x4ce09988889157 0x12c28f88a11009 0x16643b780fb015a 0x1a5409982330b96)) (q (w 0x17ec34680d3027a 0x1a4a34ac0bd0d0e 0x224c2998845116a 0x147c2a8869d082a) (w 0x1a3406985f50d1e 0x1a2405e86870bf6 0x1a4645586910d2a 0x1a0a349c4150a65))) (q (q (w 0x23434b46838d22 0x252c34e46918d06 0x4cc2e58823122e 0x1a5c348868901a6) (w 0x1a342fa868f0d06 0x2f605e86870bf6 0x220a099c15911dd 0x2f442f468384d6)) (q (w 0xdec18e40bd8d36 0x2f4342468788ea 0x1a162628918817b 0x1a6a344c203044d) (w 0x1e9448b40bd817a 0xb02347c0d30d1b 0x8cc43b46918512 0x1a5e119890e8d2b))))) (q (q (q (q (w 0x22c234dc2330f01 0x18c327469d876a 0x17439048058d72 0x28c43c485f8d72) (w 0x2f405885ce90ef 0x21e606483ce8b9f 0x1e8c07b48838602 0x87611f821c8f47)) (q (w 0x234a0d7c1af08d1 0x3241e644698eb2 0x143e28787608193 0x882444c0c311f9) (w 0x314307489381aa 0xac1b680768c1f 0x105c3a44077877e 0x105434048ab883a))) (q (q (w 0x1d72340c8ab0ce6 0x22c63bd88ab8a26 0x121c3ad848b0e69 0x122e2688478890f) (w 0x152a29dc53b0a15 0xd4420448b389a2 0x1f241e848cf8696 0x23be286875091a7)) (q (w 0x1cd247ec50d0e8d 0x211247fc3970726 0x123428d47c18f82 0x221e05e8886921f) (w 0x15b22b4c0bd0ad1 0x2f42bb456d817a 0x15be05e856e8aef 0x16da2bac0bd0ae9)))) (q (q (q (w 0x2f42dc45b7817a 0x16ce05e85b28b73 0x16ba2b9c0bd0ae5 0x2f430c45af817a) (w 0x5f605e817c8c33 0x272001c0bd0005 0x2f438b409d817a 0x2f605e89728e2f)) (q (w 0x245e144841d0a6d 0x25ce2ba85ab02a5 0x8aa4c1c3f7087d 0xe4c32849878b4a) (w 0x14543bd49898e72 0x245e4c289169317 0x15e02b85690b09 0xcea2c2c5770691))) (q (q (w 0x2574010898586c2 0x8c0b8498d85da 0x212c23c402382ee 0x1e8e06687a2931f) (w 0x26460af831b08ed 0x264e209840d0bd9 0x1e024cac2a90a95 0xa0c10f87818fba)) (q (w 0x25e611889788fbb 0x25824cbc03d0639 0xec438a49618636 0x128430c499992be) (w 0x26763e884489337 0x11ca4cfc0d30b85 0x3541e649a185fa 0x10543d283d09347)))))) (q (q (q (q (q (w 0x223e44785d28f4b 0x61c3ac87d708b1 0x61e24b84930312 0x9640c4c2630c31) (w 0xc2406c83ce8927 0x1e613d807881b3 0x11aa24bc04912c5 0xc7a235c6210c1a)) (q (w 0x61c35a47598092 0x1ad625d8618830f 0x1f5e20a83910f81 0x34c14286090a71) (w 0x144c0c34609882a 0x61e3b985150da6 0x16aa369c79503e1 0x205a0a8c1510aea))) (q (q (w 0x182420a87a508ca 0x1dce06982850466 0x110a3d2c3910f85 0xb1a221c391082a) (w 0x203442247c391d2 0x10c18f480d8602 0x93e20a824e8087 0x130620c84c10a65)) (q (w 0x20ca308c5730c21 0x205e1da820501b6 0x16fa419c38b0891 0x77c029804f0ada) (w 0x9fe13f853492c7 0xafe13181d7057d 0x2696273819509c1 0x269e31087a91089)))) (q (q (q (w 0x26a606980310441 0x146a4d5c38d0891 0x5142e846238c46 0x26be0b28476935b) (w 0x8a414a829b0315 0x131445c49b1830e 0xaa60c382a89367 0xe241a4835d09d1)) (q (w 0x1144262847486bb 0x26de14f8546936b 0xa6206ac0d5043d 0x61c0c54299830e) (w 0xa5e0c382968317 0x214a41ec1871079 0x61c40c4853830e 0xd4e0c383529033))) (q (q (w 0x1fc213ac18704e9 0x61c07747f1830e 0x22fe0c388be81df 0x1f9215cc1870571) (w 0x61c30f47e5830e 0x260c380088c3f 0x32403c187100d 0x61c007400d830e)) (q (w 0x23b60c388ec801f 0x2232483c187120d 0x61c0f4488d830e 0x23660c388d883d3) (w 0x4c2256c1870959 0x61c0df4131830e 0x1f7e0c387de837f 0x263a4cac1871329))))) (q (q (q (q (w 0x61c425498f830e 0x212e070822c830f 0x17ba4dcc2810b6d 0x9c414c49bb801e) (w 0x24fe09e893e937b 0x26fe09c84ab08b1 0x270609c84ab08bd 0x270e14b87df05a5)) (q (w 0x2716004800f0ba1 0xaa4e3c2b30315 0x344dd402b80de 0x96c2db406f8012) (w 0x99432b425584aa 0x72e15981ca9377 0x22fa459c2b31165 0x7ec0bb41cb8396))) (q (q (w 0x272e09e896c9393 0x3ea4e6c0810125 0x7bc0c5404d809a 0x4f442349cf83ca) (w 0xab4153818a93a3 0x1bce3798320854f 0x1786219843b0bc1 0x62a4e2c00d1389)) (q (w 0x141c3e74295852a 0x6c40a949d38e3a 0x224e44980d502a7 0x1d24e1c1031385) (w 0x45c169836d03ee 0x212a03ac9c3052e 0x273c0bb42d382b6 0x1a0c3ef81789097)))) (q (q (q (w 0x7ac14b49c3827a 0x3be3ef80ee93ab 0x17ca14ac29b0529 0x14d22f9c0db01c2) (w 0x80c42549d7897e 0x5744e9871d066a 0x38406d87209097 0x1a1e343847693b3)) (q (w 0x7f443089b10571 0x7f448a835293b7 0x27764cb8176922b 0xdec0c581ef1096) (w 0x1f3c29181c9092a 0x80c283822d0b4a 0x22d4367484b8456 0x1d2299c8450a66))) (q (q (w 0x1d613987890fd6 0x9423c4c4c908e9 0x1572128c18b0932 0xec39045258a4a) (w 0x21ae180886a8fd7 0x24623e4c7c903e1 0x1f2441548b589a2 0x7fc09b818a8f93)) (q (w 0x214c4efc20f042a 0x1bfc2a8876893c3 0x278e28986fc8ed3 0xb824cdc49f1335) (w 0x24c24f2c93f0c3a 0x219c07d49e7882e 0xb12433c05503b6 0x1ef441549e983a6))))))))) (q (q (q (q (q (q (q (q (w 0x27ae269854a8f7b 0x164245fc8f5117d 0xbbc22f46d38da6 0x7fc0c542ef8952) (w 0x62c0c3878891eb 0xdec4e789dc93db 0x1c744e982030b4a 0x57442549d382ba)) (q (w 0x27c60ae868693df 0x1c74116853d0b49 0x1f4c16349f382ba 0x52411049f58892) (w 0x36c07085ee93ef 0x184630884a493f3 0x171e1c885c70f05 0xb2e3ef82cb0d11))) (q (q (w 0x1a2602a81db0f85 0x16123c1c8e90581 0x26e2183c309060e 0xe4c198458584fa) (w 0x23a606680f68f87 0x4ac16d89d505ad 0xb6e051822a8257 0xbd617a814508b5)) (q (w 0x62c0c384d108e9 0xaae15589c6830f 0x164212ac1d304a9 0x12e435a49b992f6) (w 0x1ad60fe862e8973 0x9424ccc3e91331 0x123c4cd425190a6 0xb7e16f83069337)))) (q (q (q (w 0x1da183c4910971 0x5340d740778782 0x12461198608835f 0xd72000c0011125) (w 0x49c03a42dd85ba 0xd7606689e680eb 0xcf216ec4e305b9 0x15407e44b9861e)) (q (w 0x1b6036835e89c7 0xcf21afc5c30b21 0x27aa2e1c0fb0096 0x2462304c43b0566) (w 0x174a449c451099e 0x26a407d49c792f6 0x175c4eac79710e2 0x74c2dc49e78ba6))) (q (q (w 0x141c11449eb83ae 0x27f614286a093f7 0x60e4e78183030d 0x12d4117827b0a71) (w 0x31423b84790a0e 0x1ea41e583cd05fa 0x3da1e5c4150f2a 0x265c4c743cd9192)) (q (w 0x23260c284c91236 0x34007800905cd 0x1cd424087309237 0x27fe3c280f6932f) (w 0x280620b80cd088e 0x1e8a466c8cd01f9 0x95416247a3882e 0x27cc42542558582))))) (q (q (q (q (w 0x11c3e7484b82ba 0x6f40c549f193e2 0xb9c17187ce9407 0x95c13085b6940b) (w 0x282611b897a940f 0x1fea505c0d30edd 0x63c16347fb81a6 0x15720c7c25b0412)) (q (w 0x10543fd4035806a 0x15d42d480008413 0x3c170425b8b66 0x1fee17c82f7001a) (w 0x283611d82390e0d 0x1e321e5c15d0795 0x24da3c6c04f0606 0x1e3249bc90f0722))) (q (q (w 0xbf42ae478d81a2 0x212e425851e941f 0xb8a076c41501d9 0x1ecc2914a11876a) (w 0x243c48e882a9427 0x17f63cb85fc923b 0x285632780550e6d 0xad204fc09f0231)) (q (w 0x183a08cc17f0302 0x60611382290292 0x11da15ac78b0661 0x154329460f93ee) (w 0x108e211894c8ca7 0x134e26982a3129d 0xb922bcc579132d 0x26e447442e5801a)))) (q (q (q (w 0x120c358478b8506 0x283a4a7c6b70d52 0x5242c884790f2a 0x1e66069879901f6) (w 0x17f44cbc5ff0e21 0x2540d1801e9373 0x26764ce86288347 0xb1c16081d70b09)) (q (w 0x18a43e88710941f 0x26764ce851a942f 0x27a250cc2930a71 0x27a65078a070502) (w 0xc42b74a1b8b62 0x287e5038a0e943b 0xcc4195801905d5 0x642da89928033))) (q (q (w 0xbf41e4860e85d7 0xf264d58a1a8657 0x7c22dac30112ad 0xc941e841f181a6) (w 0xc964198993088e 0x1b6a1c4c3890891 0xbc419e460f8a22 0xb9600482e49443)) (q (w 0xfa511c23d1239 0xf419c4a25819a 0xfc3ec4a278686 0x3da3ecc0d3046e) (w 0x287a514c0d3046e 0x542515c0f70b9e 0xfa0a8c3011106 0x1e540f84a2d85be)))))) (q (q (q (q (q (w 0x15b42e7887a83e3 0x28222b6c5a70b56 0x21ec2ba45ab850a 0x73c31d487b8b9e) (w 0x1e5430681509413 0x13c02985ff02a3 0x20561808815088e 0x14da4fec9fd0d79)) (q (w 0x27cc28f428b8516 0x229e06188a6945f 0x28c61d883e507b5 0xada45cc4c71171) (w 0x8dc36e42b78392 0x1241174a33847a 0x28de18583da946b 0x28e6011806702ed))) (q (q (w 0x28de21283eb146d 0xc7a23dc50508f5 0x14e251dc371001a 0x11ca29cc419097a) (w 0x3da51ec4cf062e 0x149200ac0fb002a 0x23aa184c14f0612 0x542bb4a3f850a)) (q (w 0x175c3cb88710e52 0x168406b4a418ba6 0xc01780311222 0x164404f801501f6) (w 0x34c20b85fd0f16 0x3ec0478446805f 0x34c4bd85910bfe 0x5450e80fa811f)))) (q (q (q (w 0x17342cd87290446 0x104c1a4838f0c16 0x7442d985b9011e 0xb04162826304b2) (w 0x23e4e380d307da 0x35e4d980491369 0xe3e0a288a102cd 0x44c123c24704f1)) (q (w 0x9c413580ee8227 0x8d2077c0270256 0x1854253412b8356 0x223c16041ab8b72) (w 0x105c2be83d0846b 0x3ce18080f2894f 0x3a22bec5030451 0x7bc15340e98146))) (q (q (w 0x1b4c07b45a18046 0x277a30ac2390166 0x12cc27c46d386a6 0x90c3f885650967) (w 0xf44364820f0422 0x1a0422285ff0f2a 0xe443dd4681909e 0x1b5433686c70d92)) (q (w 0x1a042a682a910c2 0xbf428f82c3044e 0x29c1b883f1018a 0xc741a5837b002e) (w 0xaec05183f3008e 0xc14236401781b6 0x144c2ee40a7829e 0x11b61b8831e860b))))) (q (q (q (q (w 0x225a1e6c3cd0a35 0x76c16345dd884e 0xc601880f88d03 0x1eee50782630b09) (w 0x17bc289881908d1 0xd341a782e105ce 0x1fc626e846986aa 0xf12488c23d043d)) (q (w 0x15f44db43c587d2 0x1b1416b457d853e 0x45a16cc54905b2 0x9ec4a0454980e2) (w 0x14a40c184728d8b 0x253426284ff0a4e 0x166c51541838aa6 0x5ba4a0c2330bb6))) (q (q (w 0x11444a49b782b6 0xa410c1fd1042 0x85c2f380d512f2 0x271e318852e912b) (w 0x217250ec5130efd 0x21ec50f4a438a26 0x28743b04a1f818e 0x7c42ff882a943b)) (q (w 0x14c027815083e3 0x15fe119857e82a3 0x15923e2c5130f89 0x290c26e87c50576) (w 0x290e3be851f0efa 0x1d8231cc0590c71 0x148c1f8813d1486 0x22e2521c6db0efa)))) (q (q (q (w 0x290c35e48b9862e 0x2641bb80929487 0xdde25484568127 0x217222bc5170ec1) (w 0xe1c303485d8a2a 0xd7c07d4a458826 0x53e027814f148f 0x290a1e2c3b10789)) (q (w 0xa344b94a438bca 0x25ec4cf80150192 0x29262058444851b 0x26c64d882030315) (w 0x183a525c50d0efd 0x183e52186bd027a 0x113c1ff84031475 0x13c01980fa889f))) (q (q (w 0x101c20080088067 0xc5e18b88749477 0x143e521860f0a1d 0x14ba1a0c3b50681) (w 0x77a133c2670942 0x15d42df80d1009a 0xb040d685b70b5e 0x10c43fd404d858e)) (q (w 0xed617c802a81a3 0x222dfc5531195 0xf42185c8d90616 0x34c3ca899f1122) (w 0x21d64bd89968c1f 0x284a448c1c90315 0x235c26d48cb8a32 0x235e2fd86c889b7))))))) (q (q (q (q (q (q (w 0x1b6246cc3e90d91 0x22424cbc6cd0a26 0x90c27e84fb034a 0x2246072889689fb) (w 0x9b4365841511ad 0x14cc36648d78dae 0x110c2ff87a90a26 0x17ec36484438db2)) (q (w 0x1b2c04686d511ae 0x1b6a299c6d704da 0x232c36b853302c2 0x22744a245338dae) (w 0x232e28686d88d9b 0xc7e1db8975063d 0x235e029804f0add 0x1e4a4bac2371339))) (q (q (w 0x14061ba83710a02 0x144048801b01f9 0xfa41d883da8037 0x17fc0a888128123) (w 0xc8c3d941518892 0x14243e986808f27 0x1f4e28288188f67 0x26761f9895305e2)) (q (w 0x68a4cfc3710121 0x68e0f381290102 0x11da509c41d088d 0x13641888451038a) (w 0xc6c1ef44d589aa 0x81406f822a87bf 0x14762a6851c840b 0x257c08e80a305c5)))) (q (q (q (w 0x232c36b4a438122 0x232e06288968daf 0xb12526c2850c45 0xa144884a4f8322) (w 0x294628d862b0b9a 0x240a529c8f70889 0xe1c20d4a558a4e 0x295e1ea854a8837)) (q (w 0x212226cc1c909b1 0x1f6c1604849850a 0x90c0cc8a028fb7 0xd2c1b884b29407) (w 0x241c0f281331192 0x14ac2fd89450a0e 0xc5618a89ae8967 0x10f21fcc3bb07f1))) (q (q (w 0x72411743bb8776 0x1fba105c1630416 0x2a43c3443d8486 0x1e1a052c0a5087a) (w 0x92412687ef0146 0x7f422880a50a16 0x11640d28846814b 0x11440b1818b0286)) (q (w 0x7f416d40a9814a 0x69410941638152 0x62a16dc14308b2 0x11d40b182db1152) (w 0x7f422880a50152 0x2a650285d0814b 0xecc3fd83770019 0x11c117824d0a16))))) (q (q (q (q (w 0x62c0fe8471063a 0x131c22888dd1286 0x116c0b382e082c7 0x5140da85d0887b) (w 0x58c23b8165087a 0x10f20b1c451014a 0x11cc0b282e3028a 0x6d6052845108ea)) (q (w 0x11c621e814508d1 0x50c16d83bd08b5 0x12542a082a90a16 0x11dc023820b045e) (w 0x7f4228847102ca 0x2a20b2c1b5014a 0x5940b1831505ea 0x2a60528451036a))) (q (q (w 0x29421e813d1359 0xc6c4d740a588a2 0x29622880a9014a 0x1dda054c50d0e11) (w 0x50c25741638a1a 0xa541a985c482cb 0x218430f82b8836b 0x14543a3420b83fa)) (q (w 0xb6e28a87388573 0x61e27f8529030d 0x51410782010fe1 0xc41114145842a) (w 0x163438b856f016a 0x87c0a982208063 0xffc2018356816b 0x40e081811e82a7)))) (q (q (q (w 0x2242111c55709a5 0xa6c3fb43158852 0xe3e061838e877b 0x15f221ec3f30bf1) (w 0x10d428044778aa2 0x6d614d81b4895f 0xed20d5c48f0355 0x280c27e429b817e)) (q (w 0x134e1b9899e876b 0x291227ec2330f15 0xa3c09542ff85fe 0x53e067814e8257) (w 0x1d9a280c2331455 0x1d7a2a0c739090a 0x1d9a23ec76708fa 0x1bba2bec7770902))) (q (q (w 0xa544be458d8a1a 0x154c29384228b8b 0x133615484cc8847 0x27822fcc26303a9) (w 0x6ec23a41338266 0x1dda0ddc4ff0932 0x11a224cc739091a 0x5fc452461f8012)) (q (w 0x224628a87668f17 0x153a11fc23f043d 0x1f6c38648a5884e 0x144c37347db850a) (w 0x1382454c6ef0dcf 0x235c2d941ab8356 0x1fdc4df818a9193 0x80e114820313f6)))))) (q (q (q (q (q (w 0x194207cc86501f1 0x1f7c0b8422980aa 0x1b62341c13d0d06 0x1f7e28886a7027a) (w 0x5e2195c4510655 0x13fc4a147f7827e 0x153426286cc90cb 0x149c21985468d9b)) (q (w 0x1d9c3eb873891bb 0xdb61b6809492fb 0x264e2b789930889 0xf3249cc4151271) (w 0xf224cfc5cf018e 0x233402881df0a72 0x15cc2ba85cf0b7a 0x2124392812b140e))) (q (q (w 0x176c2e687a90fa2 0x95c13080cf018e 0x294431586210c52 0xa1411e851b149a) (w 0x95e3ef83fc80a3 0x33c10b85e712e5 0xc6c23d83e284c3 0x12d413080130bde)) (q (w 0xa2c13f81490816 0x19940be80ab043a 0x1dc40c882850e52 0x32c33f80c50ece) (w 0x294428880510db2 0x85c2f387710e8e 0x21242e6812b149a 0x1ea4334862b0bb6)))) (q (q (q (w 0x8f428d86210f2a 0x85c2f380508027 0x4e286801280a3 0x646222840d0711) (w 0x64210ec25911d5 0x52c130c7d11482 0x74c162821b0bb2 0x9842ec414b81a6)) (q (w 0x5401841d381a6 0x182c2e6859b01aa 0x16cc2dc82650322 0x34c10e82bf0582) (w 0x1b0435f88630296 0x1b0c36c85190a66 0x27540e940318da2 0x1b4401885d30bae))) (q (q (w 0x14cc36088630d86 0xc635f80d30a32 0x265a130c0d313cd 0x290c17d427f88a2) (w 0xaf442c428b8762 0x18c407d852f064e 0x20ac30586010b36 0x98c03642bd8722)) (q (w 0x1eec29785870b62 0x18142ed89410c62 0xe44415860b0c02 0x259c140827d1336) (w 0x21c407d804f002a 0xfb417f86c30da2 0x17d436586d901a6 0x1b628c85330d82))))) (q (q (q (q (w 0x234215fc6031055 0x9944fa42c58bb6 0x105c469871085f7 0x1afc4f88a2e864f) (w 0xaf403643898db6 0x9f414082bf1336 0x8cc01882ff07da 0x1b64361821701a6)) (q (w 0x14cc36085f50d96 0xe2434f40318a32 0x14c434286d50062 0x110a018c6c90d8e) (w 0x1b62fa86cb082a 0x1a7c15ec9f11095 0xc436d868f0d7e 0x1b042fa86cb0d92))) (q (q (w 0x148c1f485190a66 0x10343e6403184fe 0xe44361815084ff 0xe2624185f50d96) (w 0x1dbc0e782fb0005 0x202443881771106 0x52415f804b00a6 0x34c1848525056a)) (q (w 0x1a7c24183910712 0x14cc36085f50d96 0xafe36186d90a32 0x1b0415f82330711) (w 0x24f215fc5190a66 0x252c36a4389819a 0x25fc10142bf857e 0x2072101c5f50d96)))) (q (q (q (w 0xe4c09f864503f6 0x38406d86070022 0x1b2c20a8203018a 0x33425340118bea) (w 0x1b5434f80110cda 0x1b6c3b9806d0d7e 0x1b2c363862d057e 0x146429986c10bea)) (q (w 0x23644cb80310d9e 0x14643c940118a46 0x4636b85230022 0xc61e8801505bd) (w 0x1b61d580631441 0x5aa101c0610fed 0xd4452a42bf8076 0x110e0e7891287a3))) (q (q (w 0x235c078823f0b65 0xdf402140f18e52 0x4211fc30b0087 0x1f8c46a447b86a6) (w 0x1a9a1a9c3530da6 0x5641a944a78d06 0x15ac180876702be 0x8dc06984a70292)) (q (w 0x279405d82e68a67 0x14cc39c82570406 0x129c0f081570d4e 0x1a9c01d89c28407) (w 0x80e253820306a6 0x1bbc0aa815b06a5 0x2352101c4a70406 0x11444a142578176)))))))) (q (q (q (q (q (q (q (w 0x129e293854686a7 0x14ce44f880b0429 0x20aa124c2490315 0x4229cc233104e) (w 0x10d4408456b8a2a 0x16ce27a80108b0f 0x1d6a316c5150eed 0x14ac39a46458a26)) (q (w 0xf4621783d08cdb 0x5aa179c0bf05e5 0x23433641c18382 0x5340d781b88cdb) (w 0x6be14781b30986 0xce20d9c42f0e31 0x144400841b9861e 0x39c06f8468861f))) (q (q (w 0xec01c822c8d07 0x1aec101830e8d3f 0x1afe1708338861f 0x1ce2360c8c50021) (w 0x80c35d46c38a1a 0x7a40b442038e8e 0x15aa0b4c2d50fce 0x1b1e37781e9827a)) (q (w 0x1b2629183c312d9 0x1b22365c5f70021 0xbdc25846c78d8e 0x1b26228896d08b2) (w 0x1b3e29183f10dc9 0x1bc434984150771 0x251425a851f0aa2 0xfa437184510d9e)))) (q (q (q (w 0x7a422c43b98a46 0x1104377856509d6 0xee422886cf128a 0x11640d286c883d3) (w 0x1b2c09e89df0773 0x1b1c0f4894b116a 0x7a6350851f08a2 0x1f2a1ddc3bb001d)) (q (w 0x11440528011057a 0x1a4e29183e90a56 0x7a2363c3750759 0x17d43a841e98d26) (w 0x1f3c1eb82bc8d27 0x14f411386c98a0e 0x147c291815d13e6 0x89c364822c8a7b))) (q (q (w 0x1592116c52302ba 0x14f40ae82cb07e2 0x1b26295851f0a46 0x213c0cf82cd0129) (w 0x51c12189de833f 0x36c051819f0316 0x5dc01c8067140a 0x574364802302e2)) (q (w 0x13641c0890b0a3e 0x12543e785070e3a 0x14ac29e822d0392 0x17d42b2424383d2) (w 0xb2e0ae851f0596 0x7e00f81150129 0x83c00f844d0ac9 0x28c0cf85c5028e))))) (q (q (q (q (w 0x5c451c82e301b6 0x147c0ae82cb0046 0xdf41b8834b045a 0x14ac29183d7063a) (w 0x6740b8401f808e 0x7b403340238332 0x4560ae871b02e2 0x1a4a0a3c4890c7d)) (q (w 0xc9c33d419d8a2a 0xc9c338419f8e86 0xc9c33b42cb8e56 0x67c16581470e7e) (w 0x65c0bb804b033a 0x14ac17e815d022a 0xb8c05188610022 0x7c4ca82b110de))) (q (q (w 0x11c1eb84ff018a 0x11d44c385a507b2 0x148c11682430fea 0x7e0f4815d0a56) (w 0x22a208ac1590915 0x7e00f814783d2 0xf7a0cbc3650d8d 0x7a42bd419f81c6)) (q (w 0x7c0f4892a8487 0x1d2c2898692803f 0x2272165c1e90563 0xb2a18ec685098a) (w 0x12ca165c01f0ab2 0x7a44f143278992 0x7c28f855b0e12 0x1bf4289870883d3)))) (q (q (q (w 0x5c099846e86cb 0x8b42d08a04802f 0x27bc33980db01c2 0x57400f851f0a9a) (w 0xb2c48b85fb028e 0x1d1a070c24303d2 0x42070c0e10bf6 0x8e42f780ad002e)) (q (w 0x12c41f805f01ea 0x19444e481fb0c72 0x17fc0628507123e 0x148c15e822d0b22) (w 0x156c0ae83cb13de 0xf1c39c84150a9a 0x7c28f814701c2 0x145435d82cb03d2))) (q (q (w 0x5c3fe8010802f 0x51c16580e1082a 0x21bc03340178a56 0x7bc0fd8039054e) (w 0x5c438d89d3045a 0x148c28783f307d2 0x153400b86bd02ba 0x5e0a3801f0a3e)) (q (w 0x7e10080bb0425 0x73c0fd86530afd 0x12c0a48a4681c3 0x384099c17902e2) (w 0x8cc3bf856504be 0x11620a3c0d30e16 0xefc29141e989d6 0x4406088fa845b)))))) (q (q (q (q (q (w 0x10fc1bf84788487 0xec424b831b033e 0xfa428f844b07ee 0x1a742f28010833f) (w 0x14ac145819f0be2 0xfa4116850f12da 0x143c4b68456833f 0xf140cf80c30022)) (q (w 0x273c099419f845a 0x57c0b8413383fe 0x94c05d85f101c2 0x4cc10682110c5e) (w 0x182c41540e18466 0x1592145c59b0267 0xaec0a3801101c2 0x147c287852b0e76))) (q (q (w 0x1d2429180d307e2 0x1f1435e8017033e 0x8b44b687610a3e 0x22d2070c5190a1e) (w 0x51e06089e11142 0x25b417b89710a65 0x278c0cfc45108b2 0x584384894b0a46)) (q (w 0x5c11982310022 0x8b409e89e2845b 0x8cc00881610e12 0x2772116c0170462) (w 0x56408a860903c6 0x30409b89e1030e 0x25942a542bd828e 0x7ec31285e08597)))) (q (q (q (w 0xc6e2a684c511e6 0x6c4019887912e5 0x25e4110832b002a 0x17342cd87950c1e) (w 0x179c230860b0bfe 0x112422880d3042e 0x5c38485130dfa 0xc6c3828391045a)) (q (w 0xce37b80e10c8e 0x2bc027856d0169 0x166c07b81b181f6 0x1964224860b0b9a) (w 0xe440198011057a 0x179c230831b0e0a 0x8b400b80d3042e 0x191c1e386f701c2))) (q (q (w 0x166c3ca828c8067 0x85c2f3860b0bfe 0x13144b4428d81a6 0xe141c887050a9a) (w 0x105c3c6828d088e 0x118432380330cde 0x1bdc070822d002e 0xb422886868067)) (q (w 0x88405a86fd0292 0x34c1e384610a26 0x6442d6822d002e 0x23cc382851f0f72) (w 0x1e5c30584470816 0x259c1c985910b36 0x85c2f386f70066 0x384116801701a6))))) (q (q (q (q (w 0xc8c3da40338e02 0xce29185190066 0x1d7c449840700dd 0x145433284010a2e) (w 0xb2a037c0b301c2 0x2d2146c4cf0876 0x1dc42d785a7006a 0x8b4110879508c2)) (q (w 0x1e5c4bc827d0502 0x5c069876f0b22 0x18cc2ec818f0a2a 0x1bc3b785930b32) (w 0x384116801701a6 0x23fc0ef40358066 0x16e422485bd0322 0x182c10b85e70ae6))) (q (q (w 0xb0413e82810b36 0x67a037c5990bb2 0x67e3ab80b5827a 0x5c1f9806f0a26) (w 0x1dbc31d806f8a46 0x52a0efc01701a6 0x179c0c885b90502 0x141c45a4191842e)) (q (w 0x88606089e1041e 0x884330865f0321 0x77c129826504b2 0x166c305822d1296) (w 0x77e00b80d30ede 0x43c1f982bd0cc1 0x75c0c9867b0c9a 0x77c13181d50c76)))) (q (q (q (w 0x16642ce85fd0bb2 0xf1c3b785930b22 0x148c116801701a6 0x65416341d59296) (w 0x166431885d90a5e 0x20ca0efc2630b26 0x17b4251852f0f36 0x2bc0ef80fb11ae)) (q (w 0x259a0bdc26302f6 0x19ea12cc5f910e6 0x964017864d057a 0x1cd417f817b0cc2) (w 0xf1c10b85e707e6 0xfb44a58523045a 0x5ee008801701a6 0x128416389c70ba9))) (q (q (w 0x8b4131817b03ae 0x1f4413e819082f7 0x179c2ec826103a6 0x9f410e41d3842e) (w 0x3540788056843b 0x179c0a5808f0582 0x26a400a81d3042e 0x182c2e6859b01f6)) (q (w 0x15e069821d0322 0x15c140825b0b09 0x166c07d80151352 0x179c0c8860b0b9a) (w 0x15e069821d042e 0xbf41c8840b0c0d 0x45439981870a96 0x27841f9813709a2))))))) (q (q (q (q (q (q (w 0x34c057865f028e 0x23e0568523002e 0x54129806f0afd 0x197c001822100a6) (w 0x5c06982170bce 0x440bd894b045a 0x20ac3cd852e81ab 0x15c24780d504ca)) (q (w 0x118400b822d02f6 0xad4244819e81ab 0xe4406a804f0606 0x9ec047852b0e66) (w 0x15c4a5852301a6 0x5c116801102f6 0x99429c408f88c2 0x197c15e867881ab))) (q (q (w 0x219c32580d5005e 0xf1c10b85e70646 0x44116801701a6 0x3c4295873281e3) (w 0x5c2308057011e 0xb42047c17b045a 0x61c2a582fd0816 0x4dc26881150566)) (q (w 0x5c069814713c2 0x1e2c283820e81e3 0x1bc026414b916a 0x87410b85e7058e) (w 0x1be3b5801701a6 0x1f442b7832501f5 0x1764130879510e2 0x2bc03785d30bae)))) (q (q (q (w 0x85c2f382650162 0x1be3b5801701a6 0xbc33080f10cf5 0x23c295873500de) (w 0x179c0ea80ad02f6 0x252c1168017042e 0x22cc33f406f8022 0xbf4303840b082e)) (q (w 0x278409b8115030e 0x5c06981470182 0x148c1f987390722 0x251a047c94b0eee) (w 0x283a078c5fd0bfe 0x52c2e789df04a6 0x1dbc07d80ad009e 0x85c2f385db0b36))) (q (q (w 0x23c3328133002e 0x1dc43bb83f30e72 0x44291894b00de 0x5c0698033006a) (w 0x3840b080e1045a 0xd609e85328067 0x2302037c1290241 0x1f92047c41d0522)) (q (w 0x43208ac807137a 0x23d429d40ff81fe 0x226c456410d89a2 0x5ee10780108267) (w 0x47a078c39101e1 0x15220c3c0810566 0x4040c3825110a6 0x1c412840b7816e))))) (q (q (q (q (w 0x1aea08bc187022e 0x283c35b41919376 0x824076419f8d66 0xd8402d83ae81db) (w 0x1aea02dc339067e 0x1acc35586b700ae 0x6460c886a280af 0x3c0e9c00d0c3d)) (q (w 0x1ee2c4807a83ab 0x3ea128c4bd125d 0xc7407042598196 0x96e00b827b050a) (w 0x4f44f682450e1d 0x11441a980351396 0x148c1f882b0848b 0xfec0088523048a))) (q (q (w 0x98629183f10e9a 0x2144158c5130e95 0xb2e09e82b0857b 0xd7c07d804b02f2) (w 0x8cc00882bd0292 0x5c1f4873d01a6 0x1a4c29183f10df6 0x994110865c857b)) (q (w 0xb2c0a3422184a6 0x98426e851f0aca 0x4429183f10d26 0x164c4868500828f) (w 0x8cc10b85e70baa 0x66409a82bc8607 0x107c48c810d0046 0x52c4ef82cb1142)))) (q (q (q (w 0x147c2b28531028e 0xfc4349826109ba 0x18e2011c0110a46 0x1a2423486491412) (w 0x8c05680c30176 0x4428f85650442 0x1bec11983f30e5a 0xfc41f4873d01a6)) (q (w 0x98426e80170a46 0x148c1f886ad0d26 0x2d605a85228047 0xac4086c011011a) (w 0xaec28f87af0d5a 0x8e29183f10046 0x1d1c09ac5130e7d 0x21fc1f4810d028f))) (q (q (w 0x3b4070410d8a46 0x5c011810d02c2 0x52e2d8819e821b 0x27d20cfc10d0d45) (w 0x3dc02b826303ae 0x34c1e383910516 0x1b34230819f0d6e 0x8c00b820901c2)) (q (w 0x98c0a5419f8d76 0x1b340e9805706b2 0x38404d828d0802 0xfb434780030cd6) (w 0x1acc35d804f005e 0x3dc07d80150d46 0xbfc0cf85d30b22 0x43410b85e708c2)))))) (q (q (q (q (q (w 0xf1c00b80d30212 0x914193402f8046 0x2784298817f0aca 0x304086851f0066) (w 0x4429180230882 0x15c436802e80af 0xbe0868017042e 0xfa437c414b90fe)) (q (w 0xc9a0cfc10d0a46 0x8c0a5801102fe 0x75e06089e083a7 0x74e0a5801103a6) (w 0x114409e81e90585 0x7a6008851f0046 0x15920e9c14b03a6 0x88606089e109a2))) (q (q (w 0x4428f810d0882 0x91601181d30296 0x51a130c0c10021 0x6144c7856514ae) (w 0x141c13089e110c2 0x148c122894509fe 0xbc08680230882 0x74c0a580110a3e)) (q (w 0x110411082c2805f 0x4428f810d0046 0xbe01781d30296 0x12ca02bc057033d) (w 0x2514130850710c2 0x52e0f480110046 0x440a584c903ad 0x67e0e481d68297)))) (q (q (q (w 0x96433f85130ced 0x12c2eb82b310e2 0x94c0bb82c10aca 0x27841078159037a) (w 0xb0c4a282610a0e 0x15c119814b033e 0x110400880170a3e 0xbc13d810d0046)) (q (w 0x8c161892a80af 0x101c0ea414b80ae 0x384267819f8802 0xfa435586a30922) (w 0x43402b80230a46 0x52e0a584b5002e 0xc2e588231345 0x164402980f7112a))) (q (q (w 0x34c4bd87990f1a 0x86a0dec2170bce 0x52431280cb039e 0x10e449389c50cd6) (w 0x1aac1ea842f086a 0x42429186a3037a 0x15c436802f04f6 0x153400b8217021a)) (q (w 0x8c479840b098a 0xd9c1bb41bd8296 0x7241dd82e48393 0x52c22885950766) (w 0xbc126801103fe 0x85c26382b70af6 0xbc02b814b002e 0x15ea017c1bd021a))))) (q (q (q (q (w 0x8c02b802f0586 0xbc02b86ba805f 0x15e4bd8016805f 0x85c2f383c90d6d) (w 0x16642ec86b30d46 0x96a0a5c59b0c16 0x3ec0a580570a9a 0x433488d701c2)) (q (w 0x179c23087970f2a 0x5c0698023042e 0xbc32b810d0d46 0x2bc46b40018b52) (w 0x42c88a0b01f6 0x34c10b85e70bda 0x1acc08686a3002e 0x282a000c02f0cae))) (q (q (w 0x182c2e6859b0362 0xbfc1f680011066 0x118406986a30cae 0xbc00b82170bce) (w 0xfa43558023021a 0x3b40a340018a46 0x7a44a580e107d2 0x40118523002e)) (q (w 0x281c067887a805f 0x8c220856480af 0x3b6017851f021a 0x51a05ac0b50021) (w 0x14c401980b507d2 0x8c017800101da 0x8b42b240018a46 0x21b428f80230882)))) (q (q (q (w 0x5c10b810d0002 0x34c3ff402f89ba 0x1c140f4836481db 0x4119886d005e) (w 0x600b8217021a 0x1caa017c3f30e69 0x5c1f983e90d1e 0x38400080230a46)) (q (w 0x19b43da802f1296 0x8e29185190002 0x2002017c0010b45 0x148c01780b507e6) (w 0x8e01184dd0002 0xbe1f983e90e55 0x148c05ac3f30e71 0x60118001021b))) (q (q (w 0x1074148881f1425 0x6c6295872e8047 0x7520dec5150001 0x19b437b41c98742) (w 0x17ec0de874683a7 0x7a612f8a3e83af 0x5c35d80ed0065 0x1ce4349839103ae)) (q (w 0x1aea076c52b037a 0x1a4c0eb85310066 0x1a3404687088067 0x1a4c3bb803301c2) (w 0x3b400b81d701a6 0x240a000c0010a2a 0x8cc3ed40178dbe 0x38605d86168067)))))))))) (q (q (q (q (w 0x1f0a05ec49f0179 0x42076c64310d2 0x45400841bd84e6 0x75e1d88a36822b) (w 0x1ac441c87d710f9 0x1adc13686ad0002 0x127c00c420f811a 0x12ec0ee4019893a)) (q (w 0x177c00c84e109d2 0x220c46b85690b82 0x1e54407861b04ce 0x154029804f0c62) (w 0x18042ff86030c0a 0xc041c884490c7e 0x3b4098866a8033 0x1544404880f0f22))) (q (q (w 0x195c180820f0d7a 0xfa435586bb0032 0x1ab41f986a9129e 0x1ac404686b704da) (w 0x3b635282bb0002 0x1ab435486031049 0x1adc1f980ed04da 0x6fc33540ed811a)) (q (w 0x195c076840b082e 0x253c35586bb0032 0x1a941f983e90d52 0x1adc00086b10576) (w 0x154413686ad011a 0x24b400cc20f0d7a 0x1fc43f0856a81db 0x19ac46780dd1332)))) (q (q (w 0x107408e83b10a9e 0x1ab43df840b0fda 0x1af400086b1096e 0x215c22188688263) (w 0x3741c888130fe2 0x8fc354894f024e 0x153c185866b05fa 0x134c08e80910762)) (q (w 0x271420587ed083a 0x1ab420384010f7e 0x1af400086b1096e 0x9b400c80ed0262) (w 0x6635d808d0d6e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(1,19949194611137382822494212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,1474612),(9,38387859353260756858052663),(10,153935386165253),(11,77380661420845722727334087),(12,16711688360),(13,84634842762118897881694213),(15,103366241058963),(17,572010484359159839),(18,972891882211819653),(19,1376313),(20,103366241173637),(21,59243416400319521383055493),(23,136903760986184),(24,465552803077886752121695516220812687491090),(25,572017630178148407),(26,1031443624297406633),(31,227054990180374),(32,99517077823622),(33,126457260597391),(38,29233155003409967067571156671931067082544808869892),(40,314473343895708103675260362781),(43,3122248619648405979245350671631159981691297810),(45,594278926672802243065335545991),(52,21542740048),(53,118761685827734),(54,8892362078356879253649),(55,67102504287595721525436558),(58,7121258456903845126292),(59,65590572132731099274084485),(60,100616454529047),(61,14462598659850004193286),(69,104465887043719),(70,16712081601),(71,69825498374175),(73,7637744768020833730696),(78,19949194611138482535448580),(79,3468280650071825096723),(82,127008962437301),(83,108202919607636518232317959),(84,12885893184),(85,968373436358566035),(90,136903761297480),(91,631416522096974570162698215569),(94,172884213875453066930966378404622432133164),(100,188022797295635),(104,8449613206687204286623),(106,309519165554746330809706668061),(107,1148550411634647175),(108,1540287703248461831),(112,12148048019),(116,963857191810539654),(117,117659959279767),(119,9445746381770468876345),(120,279803768539683864220835176479),(121,34155954870293305093595158),(124,1481715065207029768),(127,1279107510351142924),(129,67102393593621030745907342),(134,16711123016),(137,105565801250971),(138,9445881489757880590388),(139,42373645526096368687957773918254825617),(140,864796144030818462),(141,1148540514955755550),(142,136904097587350),(149,93696437038099775996960815),(153,8523413694330814668935),(154,125358687887446),(160,1720444884026351671),(162,8449455562004655816817),(163,15302574166),(165,46694001605669799985731527470085496861),(167,463910897552121863),(168,2109625643747527731878833364156470),(169,136354543026296),(176,17114800321),(177,16107118704),(178,8449626711987857039533),(179,125909249327237),(180,633902378027315076080547979398),(189,103366039601204),(190,307041168527758110209454997532),(192,470472529852196690280275697737),(193,9408924972110761935017),(195,77077212143019243320066193),(196,20771337592410081520240230993746149422),(197,12483674284),(199,96725429056284504722087956),(200,105564391833661),(203,8855513638850856026253),(206,16710893621),(207,16107815069),(208,1080994216388403336),(209,515044718680813029445344657553),(212,9408965514402811355326),(213,500916249433740747871159991840370332123180),(215,8620910540316525224013882689249327),(216,136904499298376),(217,1148538315999994006),(218,1031430430359216309),(219,14130714927699797540944),(220,7969930302377963323527),(221,9408970011955728621740),(222,106115556941876),(224,1035932929870848134),(228,8855450585157538005193),(229,77380661294707545067479190),(233,1121506265894813760),(234,131956026753228),(235,123709488226505),(239,1265580219130380333),(244,38388006751547669480906774),(248,4169428084752130842679),(249,127008492937417),(257,963876435277086841),(258,118209782268051),(260,1860056471602651191),(261,864791745917010068),(270,4611978784842518552598),(273,1148541613930717359),(276,79173159297033),(282,4685896368825488080952),(289,106113879220276),(291,864795043847962779),(292,138001394286764),(293,1153061707239088283),(295,12618144956902162350135),(296,38387564173825980926386238),(298,1000352269977598010409617915957),(299,99515802632316),(304,10537312308),(307,1711436585461194781),(308,9408812373322977894601),(310,16711950529),(314,106115557081245),(319,53332421566534),(325,154488967798857),(330,106115691372716),(331,106115691282591),(332,140200686117036),(333,8449347462419258081413),(339,105015642783903),(340,140200551833772),(341,140200551743647),(344,125359358976096),(346,31435023117833411533914120),(348,14362001461),(351,1035927981531652233),(354,15975452393708987047992),(356,69824827367455),(360,436900846740488214),(361,855784545857036423),(364,77380661425339424266764448),(365,13422362677),(366,8276134276314787336632057165553712),(367,262474421489161483201370275844),(368,108311694327940),(369,109411205955716),(370,981900731069595794),(371,124804368744580),(373,3657466509564589099473720602013188220797894722),(375,1085493418036633764),(377,972892981723111557),(378,1031448572972146821),(381,37782510891631169438613533),(383,436896997912944662),(385,8437762201607201129490833897398294),(386,1026900988382969981),(387,279808000370424893023302664236),(388,468430991934283783),(389,981902929958609095),(390,1148548761762881695),(391,106111194570839),(394,123709488029855),(395,8523409190731657134287),(399,631418941461512557183219908808),(400,1035945575865442438),(409,12101532540045925842961),(416,118760410620051),(420,15053020595190753755202),(422,112709740839044),(423,113809252466820),(425,1085494519158710445),(426,120406322233476),(427,1117012568181407864),(430,6510272543),(434,15302393920),(438,7674768869354546274446),(452,4169428084752130842655),(455,15369412741),(466,9445818464106740195533),(467,72845344589573134576918664),(474,1153054009718202557),(475,1148538315999994054),(476,8855477612803756892324),(478,869295345141883030),(486,544992733274750996),(488,9445881515601102069975),(489,17114800353),(502,53332421566486),(508,124259512238227),(510,125909249630372),(520,193520556793887),(525,1585320400450560031),(529,1148550411634614491),(542,1121522215256924358),(551,633894821650777292973150888096),(553,15436906723),(563,99516138307731),(564,131951194325124),(565,1697914241036107814),(566,1035942826683719814),(567,7084410011351044554900),(568,8855468603952214458502),(571,9408960995957830770838),(573,106115557081140),(574,1035953266943271017),(579,1080989268317249641),(585,2535563670948496279326200072478766),(588,1080973870054187113),(594,13429734148748914294828),(595,1153061707239350462),(598,9445881505702342967468),(599,9445881502405955821775),(600,131957301805228),(604,7674777890300112208007),(608,1720444883556900943),(614,9445881516150320717996),(618,76775645059170552631640265),(619,1080995317645164718),(621,42207877518690417524345286283314208908),(623,1585329198557044785),(625,1261048031596412945),(626,15680241429891399680048),(634,9408969986663605567636),(638,391848905400377364),(640,435607954930828453739312737378324975894534),(644,193521630584849),(647,17047003262),(654,140204444623063),(658,3837386685926659776550),(661,2040009),(662,572010484829044758),(665,1031443624297406628),(672,1035937873780482153),(679,999917878962176135),(686,188022327394359),(693,1474685),(696,1017933926738911410),(698,1823994134176776196),(699,1842008532686258180),(700,1080990367828877417),(701,15302197373),(702,1080990362728603753),(703,2398346975799675109384),(704,3547445),(705,12885426229),(706,14905446628856175190060),(707,9408956492909435781240),(709,3547409),(710,12214804534),(711,9150589481488032718968),(714,1126026915805282482),(716,3514649),(717,3547417),(718,3416349),(719,3547421),(725,15237582628563058171959),(727,1769972931565568044),(728,14942340130748496445506),(729,9408969986661927780404),(730,1697913690206576695),(731,1819512527466643500),(733,1071983720276877513),(735,9408924972110761820336),(737,84632482123891095309320214),(739,4169428084752600719433),(740,170982581846078),(742,3547447),(743,1823994134915096582),(744,92368775725188),(749,3547457),(750,140202833797270),(754,17046683701),(755,1491011),(756,3514697),(758,14610298737421724516418),(759,80273342496892),(760,1143994578694602878),(761,8264965591174996852832),(762,2040033),(763,12214255669),(764,11806479192865420714001),(765,2040023),(774,3383655),(776,277331515939669825596911108140),(778,31133049917344037193621526),(780,262470492037476332793191841836),(781,3481969),(782,1031423831812767891),(785,4464580475937247166520),(790,16107044917),(792,3416445),(797,2398346976349430923284),(798,118761685811348),(799,4169432588350818664456),(802,131956697178224),(810,968374537145360519),(822,136902150586440),(832,11806425149670160793617),(833,1080982120351064196),(837,824258248953725061),(839,572010484829003831),(840,11806488200064943980575),(841,16711123040),(842,1396151622304055327),(843,170428664832031),(844,1400689310483095607),(845,1441187618913443871),(847,104465886683271),(851,1867897),(858,100617462030469),(863,65289669010057025159217284),(864,9408924967160811806772),(865,13422764104),(866,1153061709117382719),(883,125356540403766),(889,77380661420840224095264902),(890,125908511432852),(897,8265123248501995831444),(902,1720444884026400823),(904,193520556761119),(905,3837359660480806289416),(906,569519521424225367597751271558),(907,1787965339640979460),(911,1031424932129874068),(912,1116972980930379896),(914,1720444883154198590),(915,8191322758109539254407),(916,1396149973103861779),(940,1035941177416278183),(948,9482747976646218530880),(951,1261043633482809364),(953,4685936918815998222391),(960,11474167580812227567647),(961,2398355985748245774344),(962,2892057),(963,104465887043734),(964,1085494518957334694),(965,105565801275548),(966,423386198628040711),(967,3579060201953899569160),(968,1540284404713701407),(970,3383639),(971,3383607),(974,1261055728178094100),(975,1720444884228038718),(976,154487222747158),(977,436896996369096724),(978,1855545175393943625),(979,193522570109019),(980,3383679),(981,972892981723308165),(982,11806479192865420738589),(984,725147716170547230),(985,4169401045560368496657),(986,977386680309317696),(987,9150310206077084893214),(988,1157565308677881920),(990,170981642215497),(992,4685981958111478136912),(995,1148518522240098454),(996,4169428084752130842646),(997,1376309),(1000,3514721),(1001,1080989818811941060),(1002,1148518522441425046),(1003,4685981958111478079561),(1004,544992735355519031),(1006,2398346976349900759062),(1008,118210990350469),(1009,12617949331),(1012,968384434159108228),(1013,9150337241971252297848),(1014,1144031964371361887),(1015,103366375415956),(1017,7969961829224622055559),(1020,38387564200831634563858480),(1021,125908712800453),(1024,125357748363336),(1025,1396185707835744294),(1026,1117003217701371920),(1030,4685981958111276752969),(1031,3449161),(1033,3837359660480806305800),(1034,2109625643747786017824911181496374),(1035,100615985537171),(1036,1080989819818574020),(1037,100617461989524),(1040,1148524020133961863),(1041,3514711),(1044,3579091724402914983992),(1045,193521630584905),(1046,1153054011731607725),(1047,23019135070),(1048,137454121574547),(1049,193520556679241),(1050,99136086640974748803276808),(1051,9408965508355296051359),(1053,1441249191900184632),(1054,1153027619291390109),(1056,1585329197751713809),(1057,23624032353),(1058,1720444884228038750),(1059,103366375415972),(1060,1441221704109449264),(1062,99136086640987943144570948),(1065,103915996954781),(1066,9371594577066536345673),(1067,4169459613798484279344),(1069,1157565308677881968),(1070,1157562001888510005),(1071,9150490364358582894712),(1072,99517749108884),(1074,1130536012990554285),(1077,3800421132487681826836),(1080,3449113),(1082,3579060197555853254687),(1083,972895730300788883),(1085,1002816059322052949835792924678),(1088,31435023117833409252196360),(1089,1540287703248609299),(1090,69825498636310),(1091,314470321470415540720478142508),(1092,109413554888838),(1093,77380144799408473029337248),(1094,1153027619626934417),(1095,176480139853886),(1096,15435874357),(1098,6287762397439269974667862101508100),(1099,123709958054038),(1100,8855401035659521876039),(1101,127008760733831),(1103,124807187701924),(1104,124806717800596),(1105,108202919607636519171989542),(1106,9408852906269715611783),(1107,125906229543045),(1109,136354743689336),(1111,9150553421901131186296),(1112,16644866168),(1115,210015244132399),(1116,1085494519158989007),(1117,869295344537821334),(1118,9445818439364506919072),(1119,9445881516150320627871),(1120,69825498693694),(1121,122060220735638),(1123,968374535333118076),(1124,262465353659940037060821401609),(1125,123709958053911),(1127,15034081436),(1128,11806488233050628382776),(1131,1787969188669833225),(1133,2271899778577775274351287710793772),(1134,1153061707037786271),(1135,1148548762098712766),(1136,9150287690829337731133),(1137,7969961829224622252167),(1138,122060220711062),(1139,2398355985748245790740),(1140,1261055728177897492),(1141,2398355985748246061078),(1142,1148550411030372524),(1143,15033376864),(1144,12101951378659562012680),(1147,119688342092277903713206338),(1148,138000857333908),(1150,14362288214),(1152,28991823952),(1154,65289669010057028514799751),(1155,99517749117085),(1156,53198639737299335484866695),(1159,1693419987928686648),(1160,11437526296993122934806),(1162,869298644213735593),(1165,124809201172684),(1166,544997683828957240),(1168,1035950524204638342),(1169,1376377),(1170,2031784),(1172,100617462005910),(1176,53332622893078),(1177,463924094242054217),(1178,8486403086197354905687),(1179,4464621025928227135544),(1180,15237582618668124790857),(1181,9371909852130196512790),(1183,1031432078955454612),(1188,129757876101284),(1189,17114800369),(1190,9445881521099398504670),(1192,9445881516150522241214),(1193,1031443076018151572),(1194,9445881516149314142367),(1195,207263780880439),(1196,127008962584740),(1197,972895731106570390),(1198,118761350340756),(1199,136904097587335),(1200,8523395679382683246727),(1201,2271810634803806764752605657825289),(1205,1031443075413737619),(1207,11437553318590484504598),(1208,131957301805245),(1210,544992736026689591),(1211,2695489),(1214,69520613897495991347322967),(1216,6752323564982145654878),(1217,1144037465621381278),(1218,7969916788280345002120),(1220,900799098633592913),(1221,16643981365),(1222,7969939308477706453125),(1224,1040455773166313607),(1225,7139670653093377691281150787502084),(1228,9187514498681872695496),(1230,9187559538525698859156),(1231,8214675502402940116155068210896902),(1232,130857387704391),(1234,13577312605488242360365),(1235,1697926886091186270),(1237,193521630584909),(1240,869295345074798742),(1241,1148550411634647238),(1242,1148550411634647206),(1243,6752301057431852613767),(1244,3579060199205120696351),(1248,1085493417432424617),(1249,1031430429688012936),(1250,119860593524904),(1251,229256563884092),(1253,1040457421158785193),(1254,53199193144132843315757192),(1256,1031427681043259561),(1259,1720444884227702831),(1260,9150409306713055330424),(1261,1144014922813980820),(1266,8449424030210194456708),(1268,1000352269977598010409215254557),(1269,15089945617330784911409),(1275,1396207697464320022),(1276,824246153117728892),(1277,124807321936022),(1278,1144014372185055295),(1279,194067560579092),(1280,3579060207451457708052),(1281,12819341489),(1286,136352327213109),(1287,1000352269977598010409483698231),(1288,116011832492164),(1290,1117002668415320073),(1291,207264452108319),(1292,14093884489946221633567),(1293,435580207154399965940830382033066300727325),(1294,17047519358),(1295,29233155004771096251301176074513592108123240456198),(1297,544997683828957249),(1298,227054990180383),(1299,972891882211803271),(1300,1261074421956141076),(1302,8376897640729629046573412863066116),(1304,123709958054086),(1305,105565331071033),(1306,7342659925882862485639),(1307,1013428127752904905),(1309,13825712261),(1310,1148544913740849359),(1311,4685765761687112572950),(1313,1121518367435563140),(1316,23624147041),(1317,17046683769),(1319,11806208975238846677037),(1321,119696643221691613122756674)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721609,get4 s2721609 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721609 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2492048c9ff0891 0x2b43ce40dd8032 0xa400840ed804e 0x26741a583208053) (w 0x1abc0008041087a 0x145428986b90022 0x13741e3802d0a1a 0xb61c886a9070a)) (q (w 0x25744c688770ba1 0xe44c241318762 0x271403582ed0262 0xedc1d883e704d2) (w 0x1ea4386413187ce 0x97c13041bf8c42 0x239a0eec6a30322 0xa0c05680270196))) (q (q (w 0x83e06e81dd0d46 0x6ce0d9895b1389 0x27f210dc439117d 0x38c460827b0f0e) (w 0x26644ae840b0082 0x1af4000834b0762 0x6435180110a3a 0x1fcc1a085d08443)) (q (w 0x8841d882ed0fc2 0x101c0c842218022 0x14dc32085db0d22 0x9c3358289083a) (w 0x64351851d0d7a 0x8b41f48220845b 0x1a6c08d42218f96 0x9ec04586a113fa)))) (q (q (q (w 0x6435180270582 0x1aa418981308237 0x1f44422882b0d7a 0x46c2e985d90f52) (w 0x30c0208a430816 0x25740ee85150022 0x88435b83e90762 0x6400086b10d76)) (q (w 0x3143ea87ec8237 0x3dc222866b0d42 0x21c43e888e90f3a 0x1aac01385d70bb2) (w 0x182c20984448263 0xfb42cd81df0c32 0x1a84069827d01da 0xb1c13d81ad0116))) (q (q (w 0x77402081310582 0x1acc01386a5015a 0x4435580190d46 0x34c10586a08443) (w 0xc2116c019018a 0x17fc2cd87950192 0x1acc01384450c16 0xd64110822d07da)) (q (w 0x1aac00086b10022 0x1e2c3f786a08063 0x153435b84d7141e 0xb0413d854b0a8e) (w 0x1acc013819109ea 0x101c00c86a30002 0x1a9420985b10696 0x1fb411683ed0d66))))) (q (q (q (q (w 0xd6411080310816 0x46c35580110d76 0x2bc16f83ce8063 0xfb41ac86b30cae) (w 0x46c35580010d62 0x8b407b8015080e 0x174c2eb879510e2 0x9c00882210062)) (q (w 0x46c35583590d76 0x223a018c6bb0a2a 0x10c433586910512 0x4744ad840b138a) (w 0xec400c86a3004e 0xa2420e888e8193 0x7a4008411b8d22 0x38c07280410d42))) (q (q (w 0x324062811b0cd6 0x640ee86a3004e 0x396020856a8193 0x39208dc43912be) (w 0x19ac10786a101ce 0xc406486bd0236 0x32435e81b30d76 0x32601886bb0762)) (q (w 0x1e8a072c7870021 0x39e05686ab004e 0x1a842a6814b01d9 0xb0413d878711ba) (w 0x441108131068a 0x77435586a3004e 0x100432b83f50032 0x145405680e70cd6)))) (q (q (q (w 0x52c2a6824a8237 0x48c350810701da 0x4c4160827b0f0e 0x2ec1a38657010a) (w 0x4411080c10082 0x27141b7843b0a2a 0x9c073866b0236 0x2b40ee86ab0d46)) (q (w 0xd6c11040418032 0x77428a810f0892 0x164c2ce8019015a 0x30432b859b0c16) (w 0x42042c5150022 0x1af43f685151302 0x31406980410d42 0x9c355808501ee))) (q (q (w 0xfa40644041815a 0x10601886bb0082 0x15340fe88610999 0xd44217831e810b) (w 0x32610080108183 0xde435d843d0af5 0xc41fb89c506e6 0x39c000893481cf)) (q (w 0x39e20585fb0d56 0x2712076c35d0cd5 0x15344aa41078802 0x26743e486a8821f) (w 0x1ac426e85130d5e 0x1f2c008822d0002 0x1aac02086bb0062 0x2194155411b8bf6)))))) (q (q (q (q (q (w 0x132c2a6810f0a86 0x144c49886af0fda 0x46c35b810f8d56 0x41c3e58011045a) (w 0x1aac07380ed0062 0x41e35d80410bf6 0x151c350827b11d5 0x9c293854d010a)) (q (w 0x271449d80190d46 0x1aac076822d021e 0x21628a86b70022 0x18c430584df0a5d) (w 0x18ec07b85930b36 0x26ac016899281db 0x2c435986a50892 0x127c516402d815e))) (q (q (w 0x18042ff86310a5e 0x3b405880af005a 0x1f2c008822d07da 0x41c32b8191010a) (w 0x1042fd86ab01ce 0x1aec35980270062 0x6435180010d62 0x12fc45b84e68033)) (q (w 0xc0424287d8805b 0x106059818e8063 0x42042c2770021 0x83400840e7826e) (w 0x41e108801081db 0x42087c26b0021 0x84c008411b84e2 0x4c610a8010823b)))) (q (q (q (w 0x4205dc0bb0021 0x4ec00840c38186 0x4ee0fe8010826f 0x420a5c1ff0021) (w 0x4f4008418f84de 0x50e0a18010827b 0x420c8c8470021 0x206c00841b390a6)) (q (w 0x7a645e801083bb 0x420fec8610021 0x227c00841ff88de 0x83645080108403) (w 0x42055c0ab0021 0x1874008420f8d16 0x84e3d580108423 0x4210ac9070021))) (q (q (w 0x22c0084221911a 0x8b623380108117 0x4211fc7e10021 0x222400842458e3e) (w 0x93635a80108497 0x4212cc9290021 0x2454008425b93b6 0x9be4e1801084d7)) (q (w 0x42138c9cb0021 0x27440084273927e 0x1d603a801084ef 0x42144c9e50021) (w 0xe3c008428d85ea 0x3be0778010856f 0x4215ec3410021 0x208400842c38fc6))))) (q (q (q (q (w 0x6d60da80108597 0x42105c20b0021 0x59400842df88e2 0x5160a2801082cb) (w 0x4217ac8a70021 0x23e400840a5814a 0x80e10180108637 0x4218ec5330021)) (q (w 0x95c008401f803e 0xd601a801084af 0x4218fc3530021 0x45c00840b7816e) (w 0x460708010822f 0x142a044c0891009 0x722070c5290296 0x63c08e41c98732))) (q (q (w 0x14144a943258296 0xd0c01e824b05be 0x11ea193c2bd0672 0x83422d41a38346) (w 0xd061b5845c8657 0x45e08b81870365 0x61e1fb836106ad 0x9a61d883e704d1)) (q (w 0x9dc1698a0302e1 0x1aa169c13d02b6 0x143412b406b920a 0xffc0eb800e8687) (w 0x28dc0ea43458806 0xd1e20183ff0762 0x3400482e30d7d 0xd141a383a903ae)))) (q (q (q (w 0x75e1f583ff0806 0xb362a182cd0a95 0x1bba1a2c4850a35 0x1d4433f8747062a) (w 0xd1e2888202862b 0xa3c18a830f0e11 0x117a147c2870526 0xd842044293827a)) (q (w 0x1444291898a861f 0x341cd81b8862b 0x6e4146834e8373 0x254c200850505ca) (w 0xc5415e8261080e 0xea420442e585e2 0xaf4171834d0672 0xb9617282f1062a))) (q (q (w 0x6e60dc83a3144d 0x84e14685050425 0x84c17881b905c9 0x13cc0bb41b9862a) (w 0xf402489250526 0x84c1aa8a270a46 0xbc418a81b9057a 0x166c48086ac851b)) (q (w 0x174013838501fa 0xffc146833f0096 0x289c1d98953015a 0xaf410981b906aa) (w 0x1c220dcc2f1062a 0x84e11d823d04de 0x28a437782d304ad 0x9cc0568a010cfe))))))) (q (q (q (q (q (q (w 0x210c305859b0a22 0xe1417887470426 0xf9c2868923066e 0x6e41f788ef0372) (w 0x6e41f788ee8427 0x9ce02e84b88477 0xa3646e84eb106d 0xcf401d8039045d)) (q (w 0x11e0238a34845f 0x117a169c0c90a15 0x23f2172c4ab0286 0x1c2218ac1b907ce) (w 0x9c43b387730406 0x248c18a850d0a22 0x8ec0dc83e705e2 0xd36286867e84e3))) (q (q (w 0x144400f81130459 0x3ac19e8061069e 0x151421d89210aaa 0x85c0dc83e711be) (w 0x9cc22884ff1382 0x132c17882131246 0xed4288803481d7 0x248c10981b90a7e)) (q (w 0xe0c0e38086806b 0xd4178827300da 0x132c10981b9066a 0xbc449189c10556) (w 0x5cc27886f2806b 0x3ac0e08035067a 0x84c0dc83e704e6 0x114427f8923042e)))) (q (q (q (w 0xd3201ac2f108be 0x1b613d82ab10ea 0xfdc4dc88ed0e11 0x248c4e082370a1a) (w 0xbbc01a891b05e2 0xa341a6823b062a 0xbbc22f80351236 0x8dc18a806d09fe)) (q (w 0xbc411d89231382 0x1b6288813c806b 0x9c45258923006a 0x248c03683fc806b) (w 0x248a01ac58d006a 0x6e41e08035048a 0x11c11740358a22 0x1ed4164867c808f))) (q (q (w 0xaa414a82a70efa 0xbc41728323008e 0xfcc1f380350e8a 0x11e1fe85070372) (w 0x1ae4036c05d04dd 0x21e01a81b907e6 0x94c3b789c70b25 0x126c195831d015a)) (q (w 0x34c04387b508be 0x1d1419180470dda 0x6e41f383f3006a 0x2ec390404785e2) (w 0x19f2043c245049a 0x8b43e889d90e22 0x94c29781130c6a 0x3a2075c721003e))))) (q (q (q (q (w 0x3940ee82b713b2 0x2ec0834113836a 0xadc39041738a0e 0xfcc01a804702e6) (w 0x1da023c3fd0372 0x22143be40779476 0x34c27f81870a86 0x13b41f387450dda)) (q (w 0xd43a7845f09de 0x11c1cd83ef07e6 0x5ce0dc82f107fa 0x3aa0c3c9b70d71) (w 0x1dc0b981870226 0xeac1cd833709e6 0x1d3c22f849b008e 0xfcc01a874507de))) (q (q (w 0xbc417281b907ce 0x11c09e86b8808f 0x11e01a81b907e6 0x182c17e859b0b85) (w 0x1dea03bc44505a2 0x6e41f98035008e 0xfcc01a898a808f 0x198a01ac0470372)) (q (w 0x2e44b54047880a 0x3d4103828881d7 0x33430580770b36 0x1bd43a28509082e) (w 0x1c00580b900ca 0x1dd4327804b05e2 0x1e202874f006a 0x1d3c37a835d0e89)))) (q (q (q (w 0x2fc42f4077880a 0x1c089c077017f 0x44a003c67d0112 0x19f4003833701d6) (w 0x2e605c80be800f 0x16005800510bd 0x3ea05fc0610d71 0x1bb406980750462)) (q (w 0x2fc3908065102e 0xe5c223860b0b36 0x102c216874f00cb 0x193c02580350eea) (w 0x19203ac6f50e8a 0xd43ba877d082a 0x1bd43a2864f0096 0x20641c088de80cb))) (q (q (w 0xbc43908101023e 0xa9405f834b006a 0x1d4202874f00ca 0x2e40038089000a) (w 0x2012002c035033e 0x1c1c3bd825f0f66 0x1dd41f7874f141a 0xbcc42f4007806a)) (q (w 0x1e282800701d6 0xd417884071031 0x25c40bd4007800e 0x1ae401a82f10526) (w 0xbc420388190a0e 0x1e0038261006a 0x1409380770cf9 0x2012002c0b9000e)))))) (q (q (q (q (q (w 0x182c01a87750a12 0x12c07e80078b36 0x19600286630166 0x1bb412980d30afd) (w 0x21c0ed885f003e 0x201402e8061027a 0x12c01a87750d72 0xdb203ac0650e0e)) (q (w 0x11ec0d181e70102 0x2ec19540778252 0x1b4030813d0e42 0xbc4032807501ba) (w 0x1b64c582bc80cb 0x841f382f110be 0x19603287450dea 0x254a03ac02110bd))) (q (q (w 0xbc403a84030fa6 0x1943a7803507de 0x1d3c1f782f100da 0x262c193406580ca) (w 0xd417883ff0392 0xc841d7833880db 0x28c01388c300c6 0xf402d400b8016)) (q (w 0xfdc010800b0e42 0x11444a98409119e 0x1401a82f10a0a 0xbc440c806d00ca) (w 0x4e44d8400b806a 0xdac376845f077a 0x28c50680270462 0x8617882bd12d6)))) (q (q (q (w 0x217c02dc061004d 0x2e032800b0042 0x12c062800701e9 0x2cc00583ef0e9e) (w 0xff2003c0050cc6 0x22ec14e816d13f6 0x3d43c288408043 0x8433e80cd082e)) (q (w 0x8c440286ed000e 0x12c50680b3004e 0x1d1403280050cc6 0x2c1f7874f07ce) (w 0x1ae2002c0350eea 0x217c00280bb0422 0x392002c06500b6 0x2ec23440078d06))) (q (q (w 0x2e01a86f5047e 0x1ae4149836b0341 0x16002803505e2 0x472010c55312a1) (w 0x17d435c40278286 0x64356405b9246 0x6649186b900b6 0x186c31087a90059)) (q (w 0x293c311402d8c4e 0x18614282c080b7 0xd5a031c1e10031 0x264400c40658842) (w 0x17c02c872080db 0x9dc00c40758032 0x21e0ae80188103 0x22621381830031))))) (q (q (q (q (w 0x20cc029871714a5 0x16643e880fd01ee 0x2e60db85348147 0x39423480db01d1) (w 0x172410f40bf8116 0x6206dc4b7019b 0x5e400c40dd826e 0x39e073801881d3)) (q (w 0x62075c15f0031 0x3240834101827a 0x4de0b780188227 0x5ea09cc1590031) (w 0x39c14c413d8a06 0x1bb4047867c8287 0x5661358018811f 0x5762a882d90351))) (q (q (w 0x275a0afc1750031 0x12343b2416d851e 0xa9c072416f8906 0x4ec32a801881cb) (w 0x5d6107801882e7 0x7520adc15b0031 0x1da20bcc42f086a 0x123c308417b8002)) (q (w 0x61e24788da8307 0x45a03bc1bd00ed 0x92409e4117824a 0x6209ec50303fa) (w 0x7b400c41a183d6 0x6a60f780188347 0x620dac1f70031 0x7ec00c41b783f2)))) (q (q (q (w 0x6f60f280188373 0x620e0c1e30031 0x16400c405f80be 0x17602e801880b3) (w 0x620aac1550031 0x4fc00c415782ae 0x5c60b88018827f 0x239200cc1770031)) (q (w 0x40422d41778872 0x71c28a85ee838f 0x17bc18282e105ce 0x131417184728393) (w 0x7862f882e708d2 0x6a60d481bd0315 0x117a032c42500c9 0x20d20f1c4a905ee))) (q (q (w 0x79639b864f142a 0x1a020f3c3011449 0x7ae32781e512ee 0xde04c80370129) (w 0x72204ac3ff03a9 0x13541ba8133004a 0x9618885bb08a2 0x59a099c05d067d)) (q (w 0x1a0b3c451027e 0xbe431e4007853e 0xa4406580cc83db 0x10c09040cd846e) (w 0x4040ee41ef87c2 0x252c164875283ef 0x3920fcc23d0e9e 0x39606e80e70be6)))))))) (q (q (q (q (q (q (q (w 0x8ac0ad80bb0391 0x3940ee813b0be6 0x8cc37281f90cea 0x3940ee80c30472) (w 0x8cc37281f90cea 0xf0c22f40e58472 0xadc05f82a9034a 0x204291851f0aca)) (q (w 0x144c3a581f70202 0x1d3c15d83c701ca 0x8e411986e5047a 0x16448440bf8ea2) (w 0x5c2072c1a300e2 0x14d20d2c2271406 0x89a0fcc2870986 0xa7c09d82cb02d2))) (q (q (w 0x62c07380e882d3 0x13ea0fdc1570076 0x1502103c4cb095e 0x4c2107c47d006a) (w 0x1e220a1c2d50286 0x3c0e442118272 0x117a004c009001a 0x229438a400d8202)) (q (w 0x12a4006400f884e 0x20b40dd42138ff6 0x4520ddc4c50b7e 0x4f41664115825a) (w 0xdec125844f0446 0xf94518800f114a 0x25209ec4270762 0x19a04ac24b12ba)))) (q (q (q (w 0x7ec0b8422382ae 0x8be2018008845b 0x8c61f2888b07fe 0xd2211dc0dd020d) (w 0x13ac2a5424593d6 0xb9427f821b0556 0x3621c81c7001a 0x25c039807f03a9)) (q (w 0x23740044037806e 0x22039c5530042 0x5640b4407f8106 0x127c29741698aaa) (w 0x280c09b421b8bda 0xa044884225844a 0x36606980d90a02 0x24c0d383630759))) (q (q (w 0x2660d180710132 0x62a0d1c3070355 0x21401341a781c2 0x2160a58570804f) (w 0x4162198105022d 0x842a385270011 0x22010c4270aa6 0x13142a98423074a)) (q (w 0x6ae0718726822f 0x1bda124c05512c5 0x1f4437d87051056 0x936519851b0c52) (w 0x97e02c805f08d1 0x23bc3618a2302c5 0x6cc073809884d7 0x93204cc2b30556))))) (q (q (q (q (w 0xcea126c57904d6 0xc3c3f4846900ba 0xf9c11f82bd033e 0x144402ec1d505da) (w 0x9a40eac56707a2 0x7f2126c519049a 0x4ec0b984ad0686 0x93428c85670a22)) (q (w 0x146c31487d11492 0x2a44778579047a 0x9a428c81d48153 0xbe400640a98152) (w 0x3061df80c083ab 0x12ac00f80ab04f1 0xe7c18684f90392 0x30400484cb0356))) (q (q (w 0xba419986510372 0x40400682f903c6 0x17a434b867f0d4e 0x146c31586290b9a) (w 0xec410786ef0e72 0x30605485111466 0x1d640d5c04507c5 0x936080813683fb)) (q (w 0xc641f180450072 0x23bc28680c0808b 0x5d60ba86828183 0x1a09ec5570279) (w 0x1e09d81590052 0x1994235814d0a01 0x1c2437787670ee2 0x18ac2cd85db0bce)))) (q (q (q (w 0x314197804f0a1a 0xf9431e82e9080a 0x28cc28d86290bd2 0x58c361857902ea) (w 0x28c417e85110496 0x2a42ee83e5114a 0x4fc14d40298762 0x15e44ba86ee8153)) (q (w 0x144409e87510722 0x25d209fc50d0052 0x58a135c6ef0722 0xa42888007027e) (w 0x114c16940298d86 0x17400587e90a4e 0x153c1ed8511047e 0xa40eb83e704d2))) (q (q (w 0x287c28040298762 0x1b0c286826a80bb 0x58c477802903e6 0x7240618174827f) (w 0x21c0b9820504b2 0x28c418b8094810f 0x2561d883e5114a 0x1654064806d03c1)) (q (w 0x28f422d87fb0a4e 0x121c0b3810108a2 0x14440438095027e 0xec4298802903e6) (w 0x1004203830a8053 0x30401a86a680db 0x21e28680290e12 0x1b406483f90e05)))))) (q (q (q (q (q (w 0xf6c22987e90496 0xf9c01a823f0a9e 0x7f409b406d8762 0x7242a180590996) (w 0x3b409780c30a06 0x7a416181430486 0x1554476811b01ce 0x1b41d88087036e)) (q (w 0xb52036c5110052 0x155447682a50236 0xa40368087036e 0x267c43d406d8a22) (w 0xc7c09c81a6810f 0x1a9c04ac9b508a2 0xa41d8806d0a22 0x41c06e88c680db))) (q (q (w 0x5cc09d82570416 0x82c12583e28183 0x30c11d40c98762 0x5cc06480df0392) (w 0x1b428886c10276 0x6a4103406d8052 0x3c26585430a52 0x154c1f281d70762)) (q (w 0x3e014806d0112 0x24dc3bb82130d4d 0x102c3a886ef046e 0x10d42178009084e) (w 0x1a014c511001e 0x144401480c102d2 0x722003c6c30a1a 0x98418787e900d6)))) (q (q (q (w 0x8fc176895d057a 0xec4288800707ce 0x10d42178009084e 0x1fc04b4007801e) (w 0x22007c125074e 0x6e41d3800f073e 0x221c50c86188013 0xa620c8250801f)) (q (w 0x22035c9a50345 0x1ea42604009824a 0xe1c20c84470bfe 0x18405185d880db) (w 0x1fe21b80d080c3 0x2e2044c1c11399 0x8c33e4097896e 0x90405088c88147))) (q (q (w 0xb1c04880fd035a 0x2cc16080410216 0x1f44419404184ba 0x20a438b85d911ee) (w 0x28614288eb0582 0x19f205cc1b5026d 0xa5c16b40c98fba 0x34641e81270342)) (q (w 0x1062c0859f0081 0x262a06fc0011121 0x12243aa40fd8bf6 0x1094117410b8906) (w 0x5c415f80e88237 0x4be50a80f4824f 0x285209cc4151265 0x9d2004c04b0012))))) (q (q (q (q (w 0x34641e80d100c6 0x2d43b387d70efd 0x4fe00087470eee 0x3a422c81a10961) (w 0x176c2cd80408287 0x25f43bb40418c16 0xae44c580010a2a 0x20aa0b1c5e501fa)) (q (w 0x58c0ce40418082 0x3f415c41639316 0x34c30a870882d3 0x444881610a2a) (w 0x17dc0b481631316 0x4a4114888082e7 0x11dc0ae867f018a 0x1c8c40a840b082e))) (q (q (w 0x145414f8301042e 0x2ce05984830722 0xe4439187710081 0x2cc2c185150472) (w 0x262c0b1862d01be 0x1992020c16902e6 0x10616d80410a2a 0x106020819d1315)) (q (w 0x104059c52b1315 0x228c10c879e8083 0x37e25b860d0f52 0x1a4a094c0010ecd) (w 0x1dfc39c87470fae 0xe2433f415d8252 0x1ee406886930e72 0x104094815d0e12)))) (q (q (q (w 0x14ac07e898b0e8e 0x732068c7771316 0x7040448037032e 0x49415581030316) (w 0xde09280e500fa 0x73c08f81110125 0x10ec041812504f6 0x15dc33f825505ba)) (q (w 0x220c3c8884d0aea 0x1e54407861b0ca2 0x13c02980550bb6 0x17fc30186050096) (w 0x18fc13f836f0c16 0x1f5c3bf819f1056 0x1a4c39c83010906 0x10409487230ee2))) (q (q (w 0x8e407e898b0e8e 0x1063bb80b301a2 0x204a02ac0550569 0x3e419840838716) (w 0x10628a80408113 0x262a049c17f024d 0x4e439c40b38a3e 0x434987670a56)) (q (w 0x217428a898b02d2 0x10426e898b0166 0x1cec01a87608083 0x136c27b40b39296) (w 0x5fc0fa84ab00e2 0x106288804080e3 0x34631087a902d9 0x722072c155044d))))))) (q (q (q (q (q (q (w 0x1c3a340f992c2 0x20cc00740fd8efe 0x3e260841d0822 0x2532081c20f0af9) (w 0x108408d41118376 0xe7421581108237 0x142088c553022e 0x199401286ef0afa)) (q (w 0xf9c13080bb11c6 0x1dc401a86f50016 0x1d1c00383b101fa 0x119447840258082) (w 0x200c0e382490282 0x1ca428388b702fa 0x17a408e884900b6 0x94c2ed85cd0f52))) (q (q (w 0x188c31586210c52 0x1c8c242834500a2 0x9439c823d0ee2 0x40407e828509ba) (w 0x104042405b8082 0x8440e387fb0316 0x104228831f1172 0x16c1308664810b)) (q (w 0x2142a0876700a2 0x9407e87470ee2 0x30437740518082 0x1d1c15d805100b7) (w 0x1e7c00940518082 0x18843d4805b050a 0x14424c87770a36 0x8f43a380fd004a)))) (q (q (q (w 0x1882009c0410576 0x1d9c39c83451272 0x146c4d38776804b 0x1d9c0128103006a) (w 0x105434786ef014a 0x960208013047a 0x14618089570689 0x26cc0b38a110129)) (q (w 0x1d9c04ac04101ae 0x1dfc009823d00a2 0x30601a8739004a 0x4ec3e382f513f1) (w 0x35e50b867f0082 0x1bbc0528767068a 0x8f401a87390182 0x104012877f0026))) (q (q (w 0x111427f86c48183 0x5406c83fd112a 0x166c3ca87d10e72 0x18a42da85db0b9a) (w 0x146c1e6862b0c42 0x1dc439184810612 0x1ddc012877f047a 0xaec28c80c10ace)) (q (w 0x40400980d30882 0x247439c41178082 0x40408b876712b2 0x1040608777047a) (w 0x40c06b851a8183 0x1dfc06086ef014a 0x10411e8013004a 0x244439480568027))))) (q (q (q (q (w 0x17342cd88490256 0x146c311862b0bb6 0x2140814025850a 0x9402d40578932) (w 0x75c332873900ae 0x1c8c3a380fd080a 0x1d4415d823d0ee2 0x1572012c0410026)) (q (w 0x1a6441184b51342 0x1d9c228821f0b96 0xa1401a87390062 0xc601280d3047a) (w 0x120425b81bf0a35 0x1ce4310890e80b7 0x16c3b389590b56 0x9411e80310eee))) (q (q (w 0x1d9a018c0410202 0xd439c811100a2 0x940098751047a 0x1992018c0310efe) (w 0x166c3ca80d9080a 0x18ac31085db0b9a 0x1dc439184810a36 0x226c09b40358ea2)) (q (w 0x7c16f805181d6 0xda425889710336 0x1d9c2288949038e 0x4040188777006a) (w 0x1040128013047a 0xf340ad80788027 0x94c05682570582 0x18ac2ed808103ee)))) (q (q (q (w 0x1bbc05281030a36 0x4e020823d0026 0xec12b81130391 0x6dc15b817101d2) (w 0x260a012c0410202 0xf9c467854f0fe6 0x1041d881d70016 0x26ac016806a8063)) (q (w 0x18a43e883910f4e 0xb625b86270c36 0x38c03b82570289 0xe141ca81ef0ca2) (w 0x1ce40c689a5052e 0xd6020842907ca 0x34401a80870b6d 0x19fc01687510f62))) (q (q (w 0x12dc06680a70282 0x1dc4391845508c2 0x166c02b866501fa 0x18843d4860d0c56) (w 0x1ce448786270c36 0x1c08082430062 0x1c2401287770e8e 0x722003c0410026)) (q (w 0x25c40a182c31136 0x25240b381c706d2 0xb6020810108a2 0xc637781590101) (w 0x940168767000e 0x1e02080130e12 0x1c2400383c70405 0xc2003c0410026)))))) (q (q (q (q (q (w 0x4c3848007046e 0xc4c09940078082 0x104178800b07ce 0x55c02c824c8017) (w 0x3e2009c041037a 0xc61d882f900fe 0xec41e1807f0a9d 0x10405d80c30392)) (q (w 0x1c2fd877a806b 0x16e06181ec80af 0x1e92035c7bd0d2d 0x34c04840778412) (w 0x1e003877a80f3 0x7dc0d2815b04ad 0x104080813b0102 0x524025815e80ff))) (q (q (w 0xc0429282b5010f 0x1ddc05a83910906 0x1dcc3bf894b0a46 0x40434980010ece) (w 0x148a052c04101a6 0x940b080a7827e 0x1fc37780a50e12 0x1c34980570e8e)) (q (w 0x1bac417824e80af 0x29620a880d0602 0x29437480770ec5 0x943844077882a) (w 0x1ce43eb82330eee 0x1fc29587470dde 0x1d9c34980570bf6 0x1c22012c0070002)))) (q (q (q (w 0x1fc0b086ef0466 0x943bf800700ae 0x3a40968222800f 0x8c415b8171024e) (w 0x40404281b70abe 0xee2005c0410016 0x153a012c0410202 0x143400340578236)) (q (w 0xbe402f802a80ff 0x1c40c580130392 0x9840558325024a 0x90a009c0410202) (w 0x10402d402b8082 0x27400e871280b7 0x193c50a839309c6 0x179c065867d0026))) (q (q (w 0x53c3318531042e 0x1404287650e6e 0x19f202fc04100fe 0x4c3e88641001e) (w 0x28542e585cd04c6 0x3ec10e896f11d6 0x1db410b85e700be 0x2143b280050e6e)) (q (w 0x198c14280070a62 0x124a007c04100fe 0x17e39282c11066 0x1ea42ec860b035e) (w 0x16642cd87970c1a 0x179c00785910b2e 0x1b4142876d042e 0x1c39b80850eca))))) (q (q (q (q (w 0x3e020807f000a 0x6c0e885af00f5 0x162c42488d10bf2 0x118c386401b8bb6) (w 0x6c2f58641065a 0xe4c271809d003a 0x19f4009864f142a 0x85c2f380cb019e)) (q (w 0x1d9403685310eda 0x140038737010a 0x104007807f0cc6 0xca400980a28037) (w 0x1fc0028737142a 0x4e0208531010a 0x3c009801b01f5 0x17a007c07f0cc6))) (q (q (w 0x1ea42ec860b03f2 0x1b42c885990b36 0x18405880a08027 0x158c009800f04ca) (w 0x85c2f382bb050a 0x1d9400287370eda 0x1d3c0038531010a 0x19a007c04100fe)) (q (w 0x70c457858f00de 0x23c0c282a103f6 0x49c0b882b701d2 0x85c0078707036e) (w 0x78c03f80050e9e 0x3e02080850202 0xf7433e83bf0019 0x161c1d880c50196)))) (q (q (q (w 0x4e020810103c6 0x26c390804503f9 0x285400180a9049a 0x3dc00a804b009e) (w 0x1cdc10b85e701f6 0x6a404283b1000a 0x1fc3318261064a 0x62200dc0410202)) (q (w 0x1a6c208841b029a 0x20cc10b85e70d2a 0x1c840228356803b 0x19f405581d50802) (w 0x1e5c2ec860b003a 0x6c2c885990b36 0xc940d48013043a 0x1cdc3b6866304c2))) (q (q (w 0x2143b280050762 0x1fc08081e30b0e 0x3fa009c041000e 0x9ec2c281230326) (w 0x176c2cf82c10f5a 0x91c091401b84ca 0x63428382ab023a 0x14bc24d84a508b2)) (q (w 0x6c30586371066 0x10c0068613006a 0x33c1f1867d10f6 0x115406280c70196) (w 0x1cdc3b682170bce 0x161c04280050762 0x42415d810103c6 0x1fc3ba801304ca))))))))) (q (q (q (q (q (q (q (w 0x1a52006c041000e 0x1e2c00f401b8f02 0xf8c024872102d6 0x6c33e81d5115e) (w 0x2141d882170292 0x1fc08081e30b0e 0x1c13281090576 0x6e4126401b8082)) (q (w 0x76020804b142a 0x6c00e800d01f5 0x1fc00287750026 0xa040c1400d8082) (w 0x14bc160883304fa 0x77c31885d90c16 0x342c985990b36 0x1c22a801304ca))) (q (q (w 0x1fc3ba80050e6e 0x24c476400d8082 0x161c0068707036e 0x78c042800f0efa) (w 0x1d3c08082170eea 0x912006c04100fe 0x127c2078641058a 0x25c3fc87c10f3e)) (q (w 0xa43b6816f0eca 0xc40e3400f8722 0x198c055800f08a2 0x8c142867d01aa) (w 0xe4400382170bce 0x1d3c0028737001a 0x7aa007c04100fe 0x9c12981cb024a)))) (q (q (q (w 0xbf400b8503023a 0x32c33e843902ee 0xaec2b38101018a 0x984007877d09ba) (w 0x1439b800d02de 0x482009c04100fe 0x494457807d0132 0x1c84035867d0872)) (q (w 0x285400180a90136 0x3dc00a804b009e 0x137410b85e701f6 0x1439b800f0efa) (w 0x1d3c00686630026 0x1cdc145804100fe 0x1fc006874f000a 0x46425340138082))) (q (q (w 0x1fec0bc84b10062 0x940e38369003e 0x4042288949147a 0x53c02e40178082) (w 0xa0430585db0b36 0x1d9400980d50892 0x159c007877d002e 0x1db410b85e70576)) (q (w 0x341c8800709ba 0x1fc3a780050e6e 0x103c05e400f8082 0x1f04260879f09c2) (w 0x4e10b85e7096e 0xbf4021806f03c9 0x19f4152843902ee 0x1cdc0b780c50196))))) (q (q (q (q (w 0x6d44fb8136802f 0x5c07d804b142a 0x186c13380130efa 0x166c31887a9101e) (w 0x17fc30186050b9a 0x1d94224860b0c02 0xac016866302de 0x13741c8800f0e0e)) (q (w 0x404003874f001a 0x1fc00287370eda 0x232c51f400d8082 0x99408081e300ca) (w 0x1c10b800b0e0e 0x1dd400684050cc6 0x2e020807f0e8a 0x1c8423683b5003d))) (q (q (w 0x154c01088a51462 0x214032800b0efa 0x14080877503c6 0x341f2805b0762) (w 0x2e020807f0e8a 0x12dc3b2831702a5 0x9941f283b10066 0x3e2028663000e)) (q (w 0x177406288af0191 0x1c132800f0efa 0x101433183e500b6 0x2c03f8745001a) (w 0x19f42148896801f 0x7ba00dc0c50196 0x19f43db8429115e 0x36c220827b0522)))) (q (q (q (w 0x1d9409e877d0036 0x13740078707005a 0x341f2805b0016 0x10403f80050e8a) (w 0x1e3402980028017 0x105c3c784fd013e 0xe02082170bce 0x19f400487a101f5)) (q (w 0x34c33184010006 0x1862001c74f0e6e 0x7407d808303be 0x179c2928149029a) (w 0xfb410e876d042e 0x1cdc18080d305fe 0x1340ca852e8013 0x182c30085db0c62))) (q (q (w 0xca4057844905f6 0x179c07d80150ede 0x994069821d042e 0x14bc4198186801b) (w 0x166c0ef86310c16 0x994004800d0b26 0x2543b283010006 0x85c2f384550eea)) (q (w 0xfb4347877d0eda 0x2c069800705fe 0x1fc3a780050e6e 0x20cc17540038082) (w 0x3cc01f85e30bfe 0x179c0b787650602 0x261c8876d042e 0x7c0cd80510e41)))))) (q (q (q (q (q (w 0x940e383690962 0x24228894902ce 0x40422a800309ba 0x1400580d30e6e) (w 0xe020807f0e9e 0x5c2004c0410021 0x6dc15b80e90fd6 0x3602081010012)) (q (w 0x3ec12988d70435 0x2bc2cd86310262 0x2443058601015a 0xe4441583ed05fe) (w 0xac331800d0eea 0x1c3a780030e0e 0x1db408082170bce 0x1400580d30e6e))) (q (q (w 0x19f2001c04100fe 0xa14141877d00e6 0x2384475400f84f6 0x78c00780d3080a) (w 0x1fc0058101000e 0xa007c0410006 0x16da001c07f008e 0x18c443585cf04ce)) (q (w 0x14940a680030606 0x5bc3b283090602 0x1cdc3b682170bce 0x3c10e8775000a) (w 0x2c069800700fe 0x12d427240038082 0x11e42cb839503b6 0x97c01e80fb0c9e)))) (q (q (q (w 0xb7c07581370096 0xda4258801f0336 0x252401281c70936 0x1cdc080800308a2) (w 0x1dd4005800501a6 0xe020807f001e 0x3ec0f2804b0171 0x52401f85910bc6)) (q (w 0x5bc3b283010a4a 0x1dd401680d30e6e 0x2c0018707001a 0x104080807f000a) (w 0x16c02b87208007 0x1ea430d80128017 0x17fc302864f03b2 0xe44415822110ae))) (q (q (w 0x85c3a78561011e 0x1dd425b85310eda 0xf94005400f8082 0x2400383b1001e) (w 0x1cdc3ba816f0202 0x340168765000a 0xc11b82330e0e 0x1d4074400b8082)) (q (w 0xc042f181e5036a 0x24005874501be 0x1cdc3ba816f0202 0x340168765000a) (w 0xc11b82330e0e 0x25c422e400b8082 0xba40568131041a 0x3e020871301ea))))) (q (q (q (q (w 0x11ec15181c50a95 0x4602081310636 0x30c39080490355 0x28540da81370022) (w 0x242c3800f0096 0x166c1c883b102de 0x180c40780170c16 0x40409e874f1056)) (q (w 0x343ba802d0e6e 0x2c3be82330e0e 0x1040018237000a 0xbdc1068340801f) (w 0x5940c540118082 0x55c23d820101c2 0x1c8402581b5026e 0x2b406180f5025e))) (q (q (w 0x5c00782f70022 0x182c301859b101e 0xec409e874f1056 0x2401680050e6e) (w 0x1c1c080800d0eea 0x8dc005877d0466 0x178a007c0410006 0x45433e81e503ce)) (q (w 0x1f243a7855701de 0x34c02087370602 0x2c3be800f0e8a 0xb43ba816f0eca) (w 0x1439b8707001a 0x10400182370466 0xadc01d81c88007 0x1a7a002c0e902e2)))) (q (q (q (w 0x56c0b8815f1406 0x240db80048017 0x1c82002c0410202 0x40404080090016) (w 0xc376813b05ea 0x17ec001c04100fe 0x3e2918002801b 0x11640a584f10459)) (q (w 0x2b410681070a3e 0x20cc47b88d70f06 0x17643cb87d10e52 0xa1411a82c10ba6) (w 0x7243a0894b0e92 0x4040018009056e 0x25c422c40118082 0x104195820d05ee))) (q (q (w 0xbec0e781268027 0x4c130865b0f16 0x94c00887430722 0x40038101063a) (w 0xbc37182bb0bce 0xc00783f10e7a 0x8b2006c041001a 0x8b2008c2cf021e)) (q (w 0x56087847b00c6 0xadc0e48523063a 0x4042fd80090df2 0x3400bc0410006) (w 0x6e0698a3e801b 0x6cc0c781bd0459 0x215417d401d8082 0x1e2c09381cf0372))))))) (q (q (q (q (q (q (w 0x2cc3a9801d0cce 0x400384551296 0xaec00783f1063a 0xadc08080090392) (w 0x20ea003c0410006 0x1e2c2cc81270bb2 0x4c056826101ee 0x4069801b000e)) (q (w 0x40418e8253001a 0x10400182bb001e 0x120c1c881508037 0x4e4003801d8dd6) (w 0x1ba437086e50602 0x14ac00783f10036 0xc000800d0bce 0x252c442870a800f))) (q (q (w 0x340698007000a 0x221439d401b8006 0x34c00386f702c2 0x7e001852b001a) (w 0x8638281610ef1 0xe4429280870111 0xc0403b80210906 0x34c0038001003e)) (q (w 0xc7400980ad001a 0xc080800f0036 0x1dc39840138082 0x14ac28f801302f6) (w 0x3400380030002 0x14ac00140138036 0x72400a86fa8037 0x2418e82b707e2)))) (q (q (q (w 0x1040018101001e 0x4e0038013002b 0x1c00980050db9 0x1f5c0b086f0803f) (w 0x7c375801b0dc2 0x1b7400086e9001a 0x3600180070026 0x1b74006826d0dc9)) (q (w 0x1e00180070026 0x204004800b0391 0x10409d82f50202 0x1b8a003c0070017) (w 0x1c00185fb0466 0x1bc44a5801c801b 0x1ba437081390602 0x179c003852b0466))) (q (q (w 0x4e0018001001a 0x34c2964017802e 0x1bfc38583010037 0x144a581d30dba) (w 0x5c009800109ba 0x6a002c0030a56 0x1bac3b180211132 0x5c1e380130002)) (q (w 0x1600180050a56 0x1bfa008c0410021 0x4436e86f703e2 0xadc0e4851f000a) (w 0x14ac0078009063a 0xc00080130202 0x2fa002c041002e 0xc007800d07e2))))) (q (q (q (q (w 0x1400a8005000e 0x10407640038016 0x1e0208106800b 0x2ea005c0410261) (w 0x104061400d8082 0x46020813a801f 0x642009c0410295 0x1040ee40158082)) (q (w 0x6e02081fe802f 0x85200ec0410b65 0x104045401f8082 0x8e020825a8043) (w 0x372012c041016d 0x10407340278082 0xae02081588053 0x1dea016c0410209))) (q (q (w 0xc353402f8d26 0xce28688aa8063 0xd601880031161 0x36006800f0391) (w 0x3e0078027000d 0x51a01dc5fb0069 0x3201ec03b0006 0x1d9a01fc22b02b6)) (q (w 0x401e87090ee6 0xb2433f4041806a 0x10e008801f055a 0x340ad80590031) (w 0x26240dc80430036 0x1ce423f8181102a 0x1c8c3b380110a56 0x1054384875f0dde)))) (q (q (q (w 0x1ddc01e80030002 0x1cba00cc0350082 0x144c00187551266 0xf400084150a56) (w 0x1dea00cc019006a 0x6400dc3c7068e 0x1060018033007a 0x19b4000808d00ed)) (q (w 0x64020803d042e 0x11600186448087 0x60400a80290529 0x1bac3b180110056) (w 0x420a808d0eb6 0x10402180030cda 0x6c200cc03d0032 0x43aa87d70006))) (q (q (w 0x4fc290402b8006 0x137429883c70aca 0x10601e8019006a 0xaa010c0210019) (w 0xf4020802b8a26 0xf2020c0350032 0x14c405380410036 0x6426e803d078e)) (q (w 0xac00180330037 0x6600c803d0036 0xfc011401b8ea2 0x144c00d40238022) (w 0x6600180190e96 0xc018875d0bea 0x64220802f0a26 0xe4403440198062)))))) (q (q (q (q (w 0x173c1c680788037 0x20c2015c9e91436 0x39200ec1c9003a 0x72017c011055e) (w 0x89400a400d801a 0x89c01c82a90052 0x7c006815b0456 0x360178011001e)) (q (w 0x140e480390449 0x1e2002c0110012 0x6450e40098466 0x43401a40158006) (w 0x7e42d851e803b 0x4c0cc81c10315 0x1e003800b026e 0x49401b80250391))) (q (q (w 0x6c0158665005a 0x1dc42208007004e 0x3c433f82ff0612 0x179c2e3840d0816) (w 0x14940a482b50096 0x1d9c18080550ca2 0x34c000810b0466 0xe4437785fb0e8e)) (q (w 0xd44a5852b003e 0x2b400440078006 0x1bbc2fd8747000e 0x5401a801f0722) (w 0x1e01a8693003a 0x1c01a852b1001 0x4d400340098006 0x1a005c0030076)))) (q (q (w 0x1f243aa40138a26 0xd400080130006 0x11400580d30012 0x1c01a80151296) (w 0x2600180070dce 0x5400483d30561 0x1e0018007006a 0x3c00b80050041)) (q (w 0x1c008850f0046 0x114c15d800d0032 0xc00380350002 0xd40b0800306ca) (w 0x2a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h20 h44 h58 h64 h81 h92 h106 h110 h116 h123 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2721609 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z1271 121),(R u110 (R u106 Z2362 106) 110),Z3759⟩,⟨Z334,Z1558,Z2652,Z3980⟩,⟨Z645,Z1773,(R u121 Z2940 121),Z4073⟩,⟨(R u85 Z1062 85),(R u101 Z2000 101),Z3339,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1365 u25 25) u59 59),Z2409,Z3858⟩,⟨(R u1 Z417 1),Z1587,Z2768,(R Z4018 u20 20)⟩,⟨Z775,Z1817,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4098⟩,⟨(R u85 Z1109 85),Z2048,Z3465,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1461 21),Z2435,Z3886⟩,⟨(R u106 Z504 106),(R (R Z1629 u16 16) u64 64),Z2823,Z4035⟩,⟨Z926,(R Z1869 u116 116),Z3252,Z4127⟩,⟨(R u85 Z1166 85),(R u110 (R u106 Z2156 106) 110),Z3547,(R u85 Z1166 85)⟩⟩,⟨⟨Z183,Z1514,Z2594,Z3957⟩,⟨Z555,(R u101 (R u65 Z1692 65) 101),(R Z2880 u64 64),Z4053⟩,⟨Z979,(R u110 (R u101 Z1933 101) 110),(R Z3311 u126 126),Z4147⟩,⟨Z1213,(R Z2221 u123 123),Z3635,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1309 u25 25),(R (R u110 Z2379 110) u126 126),Z3763⟩,⟨Z353,Z1563,Z2659,Z3987⟩,⟨Z671,Z1785,(R u121 Z2944 121),(R Z4077 u126 126)⟩,⟨(R u85 Z1073 85),Z2019,Z3384,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1390 u92 92) u123 123),Z2415,Z3863⟩,⟨(R u65 Z447 65),Z1592,Z2791,(R Z4022 u20 20)⟩,⟨Z811,Z1837,(R u121 Z3144 121),Z4102⟩,⟨Z1129,Z2054,Z3501,Z1129⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1482 85),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3909⟩,⟨(R u12 Z516 12),Z1636,Z2839,Z4040⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R Z3262 u123 123),Z4132⟩,⟨(R u85 Z1170 85),Z2188,Z3575,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z191 u76 76),Z1525,(R (R Z2616 u49 49) u59 59),Z3961⟩,⟨(R Z560 u76 76),Z1712,(R Z2885 u64 64),Z4058⟩,⟨(R Z985 u81 81),(R u101 Z1937 101),Z3317,Z4153⟩,⟨Z1217,(R u106 Z2252 106),Z3658,Z1217⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z1338 u92 92) u122 122),Z2386,Z3810⟩,⟨(R Z375 u16 16),Z1572,(R u37 (R u21 Z2716 21) 37),Z4001⟩,⟨(R u110 Z706 110),Z1799,(R u58 (R u57 Z2950 57) 58),Z4085⟩,⟨(R u21 Z1078 21),Z2028,Z3432,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u12 Z1397 12),Z2421,Z3874⟩,⟨(R u12 Z470 12),Z1598,(R Z2803 u126 126),(R Z4027 u20 20)⟩,⟨(R Z826 u76 76),(R Z1843 u44 44),Z3211,Z4107⟩,⟨(R u21 Z1140 21),(R u121 (R u106 Z2093 106) 121),Z3519,(R u21 Z1140 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1496,(R u121 Z2516 121),(R Z3916 u126 126)⟩,⟨(R u12 Z521 12),Z1648,Z2850,Z4044⟩,⟨(R Z957 u20 20),(R u101 Z1895 101),Z3297,(R Z4139 u126 126)⟩,⟨Z1190,(R (R Z2195 u44 44) u59 59),Z3613,Z1190⟩⟩,⟨⟨Z287,Z1537,Z2639,Z3969⟩,⟨(R u12 Z567 12),(R u106 Z1752 106),Z2900,Z4064⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1985 101),Z3322,(R Z4158 u126 126)⟩,⟨Z1222,(R u106 Z2261 106),Z3670,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1346,Z2390,Z3826⟩,⟨Z405,Z1583,(R u101 (R u85 Z2746 85) 101),Z4011⟩,⟨(R Z747 u16 16),Z1809,Z3052,Z4089⟩,⟨(R u85 Z1104 85),Z2042,Z3437,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u12 Z1406 12),Z2427,Z3880⟩,⟨(R u106 Z492 106),Z1603,Z2812,(R Z4031 u20 20)⟩,⟨Z922,(R Z1865 u116 116),(R (R Z3236 u59 59) u64 64),(R Z4112 u126 126)⟩,⟨Z1154,(R u121 Z2106 121),Z3525,Z1154⟩⟩,⟨⟨Z173,Z1504,(R (R Z2589 u116 116) u122 122),Z3946⟩,⟨Z532,(R Z1657 u92 92),Z2856,(R Z4048 u126 126)⟩,⟨Z969,Z1905,Z3307,Z4143⟩,⟨Z1198,Z2214,Z3618,Z1198⟩⟩,⟨⟨(R Z298 u69 69),(R Z1550 u126 126),(R (R Z2645 u116 116) u123 123),Z3975⟩,⟨(R (R u12 Z589 12) u44 44),(R u106 Z1758 106),(R Z2908 u116 116),Z4069⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1995 101),Z3328,Z4164⟩,⟨Z1226,(R u110 (R u101 Z2310 101) 110),Z3721,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1274 121),(R u110 (R u106 Z2366 106) 110),Z3760⟩,⟨Z335,Z1559,Z2653,(R Z3981 u20 20)⟩,⟨Z647,Z1774,(R u121 Z2941 121),Z4074⟩,⟨(R u85 Z1064 85),Z2009,Z3341,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1366 u59 59),Z2411,Z3860⟩,⟨(R u65 Z434 65),Z1588,Z2773,(R Z4019 u20 20)⟩,⟨Z776,Z1818,(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),(R Z4099 u126 126)⟩,⟨(R u85 Z1110 85),Z2049,Z3467,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1475 85),(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z3900 u20 20)⟩,⟨(R u106 Z505 106),(R (R Z1630 u16 16) u64 64),Z2824,Z4036⟩,⟨Z927,(R Z1870 u116 116),(R Z3258 u123 123),Z4129⟩,⟨(R u85 Z1167 85),(R u106 Z2158 106),Z3564,(R u85 Z1167 85)⟩⟩,⟨⟨Z186,Z1515,Z2600,Z3958⟩,⟨Z556,(R u101 (R u65 Z1698 65) 101),(R Z2881 u64 64),Z4055⟩,⟨Z980,(R u101 Z1934 101),(R Z3313 u126 126),Z4150⟩,⟨Z1214,(R Z2222 u123 123),Z3652,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1331,Z2382,Z3764⟩,⟨Z359,Z1566,Z2661,Z3990⟩,⟨(R (R Z694 u16 16) u46 46),Z1796,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4078⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2022,Z3399,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z87,(R (R Z1391 u92 92) u123 123),Z2416,Z3864⟩,⟨Z455,Z1595,Z2792,(R Z4024 u20 20)⟩,⟨Z813,(R Z1839 u44 44),(R u121 Z3150 121),Z4104⟩,⟨(R u21 Z1130 21),Z2056,Z3505,(R u21 Z1130 21)⟩⟩,⟨⟨Z141,(R u85 Z1487 85),(R u110 Z2464 110),Z3912⟩,⟨(R u12 Z518 12),Z1641,Z2840,Z4041⟩,⟨Z953,(R u101 Z1889 101),(R Z3263 u123 123),Z4133⟩,⟨(R u85 Z1171 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3578,(R u85 Z1171 85)⟩⟩,⟨⟨Z247,Z1527,(R (R Z2618 u49 49) u59 59),(R Z3963 u20 20)⟩,⟨(R Z561 u76 76),(R Z1737 u42 42),Z2887,Z4061⟩,⟨(R Z988 u81 81),(R u110 (R u101 Z1939 101) 110),Z3318,Z4154⟩,⟨Z1219,Z2254,Z3660,Z1219⟩⟩⟩,⟨⟨⟨Z35,(R Z1339 u122 122),Z2387,Z3816⟩,⟨Z400,Z1573,(R u101 (R u85 Z2736 85) 101),Z4003⟩,⟨(R u110 Z707 110),Z1800,(R u58 (R u57 Z2951 57) 58),Z4086⟩,⟨(R u21 Z1079 21),Z2029,Z3433,(R u21 Z1079 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u12 Z1400 12),Z2424,Z3875⟩,⟨(R u12 Z471 12),Z1599,(R Z2804 u126 126),(R Z4028 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1844 u44 44),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4108⟩,⟨(R u21 Z1141 21),(R u121 (R u106 Z2096 106) 121),Z3521,(R u21 Z1141 21)⟩⟩,⟨⟨(R u12 Z156 12),Z1500,(R Z2537 u81 81),Z3917⟩,⟨(R u12 Z522 12),(R Z1653 u92 92),Z2852,Z4045⟩,⟨(R Z959 u20 20),(R u101 Z1896 101),Z3298,Z4140⟩,⟨Z1191,(R (R Z2196 u41 41) u59 59),Z3614,Z1191⟩⟩,⟨⟨Z288,Z1538,(R (R Z2641 u116 116) u123 123),Z3971⟩,⟨(R u12 Z573 12),(R u106 Z1753 106),Z2901,Z4065⟩,⟨(R Z1038 u116 116),(R u101 Z1986 101),Z3323,(R Z4159 u126 126)⟩,⟨Z1223,(R u106 Z2263 106),Z3675,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1362 u25 25),Z2391,Z3829⟩,⟨Z406,Z1584,Z2753,(R Z4013 u126 126)⟩,⟨(R Z749 u16 16),Z1811,(R (R (R Z3077 u44 44) u59 59) u64 64),Z4092⟩,⟨(R u85 Z1106 85),Z2043,Z3439,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u12 Z1410 12),Z2428,Z3881⟩,⟨(R u106 Z495 106),Z1606,Z2813,(R (R Z4032 u20 20) u126 126)⟩,⟨Z923,Z1866,Z3239,Z4113⟩,⟨(R u85 Z1156 85),(R u121 Z2109 121),Z3540,(R u85 Z1156 85)⟩⟩,⟨⟨Z174,Z1511,(R (R Z2591 u116 116) u122 122),Z3951⟩,⟨Z550,(R Z1658 u92 92),Z2858,Z4049⟩,⟨Z970,(R u37 Z1909 37),Z3308,Z4144⟩,⟨Z1202,(R Z2217 u123 123),Z3619,Z1202⟩⟩,⟨⟨(R Z326 u5 5),Z1553,(R Z2646 u123 123),Z3977⟩,⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z1761,(R Z2910 u116 116),Z4070⟩,⟨(R u21 Z1048 21),(R u101 Z1996 101),Z3331,(R Z4165 u126 126)⟩,⟨Z1227,(R u110 (R u101 Z2311 101) 110),Z3722,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1277 121),(R u110 (R u106 Z2368 106) 110),Z3761⟩,⟨Z344,Z1560,Z2655,Z3983⟩,⟨Z648,Z1775,(R u121 Z2942 121),Z4075⟩,⟨(R u85 Z1066 85),Z2011,Z3351,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1384,Z2413,Z3861⟩,⟨(R u65 Z441 65),Z1589,Z2776,(R Z4020 u20 20)⟩,⟨Z805,Z1825,(R (R (R Z3104 u92 92) u116 116) u122 122),(R Z4100 u126 126)⟩,⟨(R u85 Z1111 85),Z2051,Z3488,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1478 85),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3901⟩,⟨Z512,(R (R Z1631 u16 16) u64 64),Z2837,Z4037⟩,⟨Z929,(R u37 Z1873 37),(R Z3259 u123 123),Z4130⟩,⟨(R u85 Z1168 85),(R (R u106 Z2167 106) u122 122),Z3570,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z188 u76 76),Z1516,Z2613,(R Z3959 u126 126)⟩,⟨Z557,(R u101 (R u65 Z1703 65) 101),(R Z2883 u64 64),Z4056⟩,⟨Z982,(R u101 Z1935 101),(R Z3314 u126 126),Z4151⟩,⟨Z1215,(R u106 Z2250 106),Z3654,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1336 u92 92) u122 122),Z2383,Z3784⟩,⟨Z365,Z1570,Z2664,Z3997⟩,⟨(R (R Z695 u16 16) u46 46),Z1797,(R u58 (R u57 Z2947 57) 58),Z4079⟩,⟨Z1076,Z2025,Z3415,Z1076⟩⟩,⟨⟨Z88,(R (R Z1392 u92 92) u123 123),Z2417,Z3866⟩,⟨Z459,Z1596,Z2795,(R Z4025 u20 20)⟩,⟨Z823,(R Z1840 u44 44),(R Z3155 u126 126),Z4105⟩,⟨(R u21 Z1131 21),Z2058,Z3506,(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1488 85),Z2480,Z3914⟩,⟨(R u12 Z519 12),Z1642,Z2841,Z4042⟩,⟨Z954,(R u101 Z1890 101),Z3295,Z4137⟩,⟨Z1180,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3579,Z1180⟩⟩,⟨⟨(R Z268 u5 5),Z1529,(R Z2619 u59 59),Z3964⟩,⟨(R Z562 u76 76),(R u106 Z1749 106),Z2888,Z4062⟩,⟨Z1018,(R u110 (R u101 Z1940 101) 110),Z3319,Z4156⟩,⟨Z1220,Z2257,Z3665,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1340 u92 92) u122 122),Z2388,Z3817⟩,⟨Z403,Z1580,(R u101 (R u85 Z2742 85) 101),Z4006⟩,⟨(R u110 Z717 110),Z1801,(R u58 (R u57 Z2953 57) 58),Z4087⟩,⟨(R u21 Z1080 21),Z2030,Z3434,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1401,Z2425,Z3878⟩,⟨(R Z484 u42 42),Z1600,Z2806,(R Z4029 u20 20)⟩,⟨(R Z906 u20 20),Z1853,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4110⟩,⟨(R u21 Z1142 21),(R u121 (R u106 Z2100 106) 121),Z3522,(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z159 12),Z1501,Z2541,Z3941⟩,⟨Z528,(R Z1654 u92 92),Z2853,Z4046⟩,⟨Z967,(R u101 Z1898 101),Z3299,Z4141⟩,⟨Z1196,Z2201,Z3615,Z1196⟩⟩,⟨⟨(R Z296 u69 69),Z1540,(R (R Z2642 u116 116) u123 123),Z3972⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z1754,(R Z2906 u116 116),Z4066⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1987 101),Z3325,Z4162⟩,⟨Z1224,Z2276,Z3716,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1363 u25 25) u59 59),Z2392,Z3830⟩,⟨(R u1 Z408 1),Z1585,Z2764,Z4015⟩,⟨Z771,Z1813,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4095⟩,⟨(R u85 Z1107 85),Z2045,Z3452,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u12 Z1413 12),Z2429,Z3883⟩,⟨Z502,Z1608,Z2814,(R Z4033 u20 20)⟩,⟨Z924,(R Z1867 u116 116),Z3246,Z4124⟩,⟨(R u85 Z1157 85),(R u106 Z2152 106),Z3545,(R u85 Z1157 85)⟩⟩,⟨⟨Z177,Z1512,(R Z2592 u122 122),Z3952⟩,⟨Z551,(R u37 (R u1 Z1666 1) 37),Z2859,Z4050⟩,⟨Z971,(R u37 Z1911 37),Z3309,Z4145⟩,⟨(R Z1203 u20 20),(R Z2219 u123 123),Z3620,(R Z1203 u20 20)⟩⟩,⟨⟨Z331,Z1554,Z2649,Z3978⟩,⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z1765,(R Z2911 u116 116),Z4071⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),Z3333,Z4166⟩,⟨(R u121 Z1265 121),(R u101 Z2317 101),Z3756,(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u58 Z1304 58),(R u110 (R u106 Z2373 106) 110),Z3762⟩,⟨(R Z347 u69 69),Z1562,Z2658,Z3985⟩,⟨(R Z669 u69 69),Z1782,(R u121 Z2943 121),Z4076⟩,⟨(R u85 Z1068 85),Z2016,Z3378,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1389 u92 92) u123 123),Z2414,Z3862⟩,⟨(R u65 Z446 65),Z1591,Z2778,(R Z4021 u20 20)⟩,⟨Z806,Z1834,(R u121 Z3143 121),Z4101⟩,⟨Z1128,Z2053,Z3500,Z1128⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1481 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3903⟩,⟨(R u12 Z515 12),(R (R Z1632 u16 16) u64 64),Z2838,Z4038⟩,⟨(R Z934 u81 81),(R u37 Z1875 37),(R Z3260 u123 123),(R Z4131 u126 126)⟩,⟨(R u85 Z1169 85),Z2170,Z3572,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z189 u76 76),Z1520,(R (R Z2615 u49 49) u59 59),Z3960⟩,⟨Z558,(R u101 (R u65 Z1704 65) 101),(R Z2884 u64 64),Z4057⟩,⟨(R Z983 u81 81),(R u110 (R u101 Z1936 101) 110),(R Z3316 u126 126),(R Z4152 u126 126)⟩,⟨Z1216,(R u106 Z2251 106),Z3656,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1337 u92 92) u122 122),Z2385,Z3789⟩,⟨Z372,Z1571,(R u37 (R u21 Z2710 21) 37),Z3999⟩,⟨(R (R Z697 u16 16) u46 46),Z1798,(R u58 (R u57 Z2948 57) 58),Z4083⟩,⟨(R u21 Z1077 21),Z2026,Z3417,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1393 u123 123),Z2420,Z3868⟩,⟨(R u12 Z460 12),Z1597,Z2798,(R Z4026 u20 20)⟩,⟨(R Z825 u76 76),(R Z1842 u44 44),(R (R (R Z3182 u46 46) u61 61) u64 64),Z4106⟩,⟨(R u21 Z1133 21),Z2061,Z3517,(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z150 12),(R u85 Z1493 85),Z2486,Z3915⟩,⟨(R u12 Z520 12),Z1647,Z2849,Z4043⟩,⟨Z956,(R u101 Z1894 101),Z3296,Z4138⟩,⟨Z1182,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3602,Z1182⟩⟩,⟨⟨Z284,Z1532,Z2636,Z3966⟩,⟨(R Z563 u76 76),Z1750,Z2899,(R Z4063 u126 126)⟩,⟨(R Z1036 u92 92),Z1958,Z3321,Z4157⟩,⟨Z1221,(R u106 Z2260 106),Z3668,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1341,Z2389,Z3823⟩,⟨Z404,Z1582,(R u101 (R u85 Z2745 85) 101),Z4009⟩,⟨Z718,Z1808,(R u58 (R u57 Z2955 57) 58),Z4088⟩,⟨(R u85 Z1103 85),Z2031,Z3436,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u12 Z1404 12),Z2426,Z3879⟩,⟨Z491,Z1601,Z2811,(R Z4030 u20 20)⟩,⟨Z920,Z1862,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4111⟩,⟨(R u21 Z1143 21),(R u121 Z2102 121),Z3524,(R u21 Z1143 21)⟩⟩,⟨⟨(R Z164 u20 20),Z1503,(R (R Z2588 u116 116) u122 122),(R Z3943 u20 20)⟩,⟨Z531,(R Z1655 u92 92),Z2855,Z4047⟩,⟨Z968,(R u101 (R Z1904 u69 69) 101),Z3300,Z4142⟩,⟨Z1197,Z2205,Z3616,Z1197⟩⟩,⟨⟨(R Z297 u69 69),Z1543,(R (R Z2644 u116 116) u123 123),Z3973⟩,⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R u106 Z1755 106),(R Z2907 u116 116),Z4067⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1988 101),Z3327,(R Z4163 u126 126)⟩,⟨Z1225,(R u110 (R u101 Z2304 101) 110),Z3719,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1364 u25 25) u59 59),Z2401,Z3854⟩,⟨(R u1 Z411 1),Z1586,Z2767,(R Z4017 u20 20)⟩,⟨Z774,Z1814,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),Z4097⟩,⟨(R u85 Z1108 85),Z2047,Z3458,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1449 21),Z2432,Z3885⟩,⟨(R u106 Z503 106),(R Z1628 u64 64),Z2815,Z4034⟩,⟨Z925,(R Z1868 u116 116),Z3247,Z4125⟩,⟨(R u85 Z1159 85),(R u110 (R u106 Z2154 106) 110),Z3546,(R u85 Z1159 85)⟩⟩,⟨⟨Z179,Z1513,(R (R Z2593 u116 116) u122 122),Z3955⟩,⟨Z554,(R u37 (R u1 Z1672 1) 37),Z2875,Z4051⟩,⟨Z972,(R Z1931 u46 46),Z3310,(R Z4146 u126 126)⟩,⟨(R Z1205 u20 20),(R Z2220 u123 123),Z3632,(R Z1205 u20 20)⟩⟩,⟨⟨Z333,Z1557,Z2650,(R Z3979 u126 126)⟩,⟨Z618,Z1770,(R u121 Z2939 121),Z4072⟩,⟨(R u85 Z1060 85),(R u101 Z1998 101),Z3337,(R Z4167 u126 126)⟩,⟨(R u121 Z1268 121),(R u110 (R u106 Z2356 106) 110),Z3758,(R u121 Z1268 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
