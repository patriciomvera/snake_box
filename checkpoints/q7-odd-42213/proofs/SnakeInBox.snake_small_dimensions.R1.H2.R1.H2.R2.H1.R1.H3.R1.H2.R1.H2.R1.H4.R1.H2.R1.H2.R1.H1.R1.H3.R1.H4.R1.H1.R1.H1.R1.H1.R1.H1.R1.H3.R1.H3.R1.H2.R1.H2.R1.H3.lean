import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2720959 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16644595832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686313) (lf 14430150867) (lf 3162371)) (node (lf 6493974569610265067656) (lf 16845873339) (lf 15101255839) (lf 3375433)) (node (lf 34636831121435) (lf 565315) (lf 136904835915945) (lf 85771570872336)) (node (lf 97318121824421) (lf 8560226109437932765320) (lf 2023651) (lf 13423149128))) (node (node (node (lf 11074117765) (lf 15772319828) (lf 11074117765) (lf 11074117765)) (lf 12550856883) (lf 1098997070630109332) (lf 3227913)) (node (lf 117110136283269) (lf 68723570810925) (lf 123709555343520) (lf 3359063)) (node (lf 4362346513) (lf 97926681079912863791333380) (lf 1958123) (lf 98966515908636)) (node (lf 1532077) (lf 1679437) (lf 16443547829) (lf 117659824472116))) (node (node (node (lf 11208351879) (lf 126459138850916) (lf 11208351879) (lf 11208351879)) (lf 1499191) (lf 136903762043081) (lf 3211559)) (node (lf 47832447049751) (lf 139100905971885) (lf 9003074085041039229092) (lf 3424615)) (node (lf 319523) (lf 56630151028807) (lf 1957999) (lf 100066161770526)) (node (lf 12684992677) (lf 14027448519) (lf 16712016089) (lf 126456051843126))) (node (node (lf 110512261177481) (lf 16711688375) (lf 53332555817045) (lf 3359031)) (node (lf 87421711769747) (lf 12819325087) (lf 9076843046387410583718) (lf 3449251)) (node (lf 1026919682631049348) (lf 40136939708425) (lf 130857723297968) (lf 12885426211)) (node (lf 12819243183) (lf 14027448465) (lf 14020088513050138345532) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 117661166649416) (lf 1204359) (lf 1204359)) (lf 11879653521) (lf 14430134419) (lf 3252619)) (node (lf 7674638256168252850312) (lf 12550824091) (lf 1794263) (lf 3162443)) (node (lf 35736342749213) (lf 1614019) (lf 15638241449) (lf 105562780467216)) (node (lf 128104984289447) (lf 745539) (lf 2056371) (lf 15302197348))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 1482805) (lf 1761367) (lf 3391763)) (node (lf 1237015) (lf 106115557187741) (lf 1053968771944571074) (lf 3539287)) (node (lf 88521357631633) (lf 125908377215173) (lf 68726792429645) (lf 13087506460)) (node (lf 1925307) (lf 5167947789) (lf 16712130775) (lf 12080472116))) (node (node (node (lf 13356032135) (lf 138553766936676) (lf 13356032135) (lf 13356032135)) (lf 1396146124410372118) (lf 136904298930377) (lf 3195179)) (node (lf 100615985488007) (lf 1564735) (lf 9003074085041038983332) (lf 3162479)) (node (lf 55528894341157) (lf 56630687883271) (lf 16040911023) (lf 109961766567966)) (node (lf 15906218125) (lf 16040714439) (lf 2072827) (lf 138550679928886))) (node (node (lf 9887797121270329483268) (lf 16711590057) (lf 53332555767885) (lf 3178813)) (node (lf 1286173) (lf 7084410014100092207262) (lf 66527500755045) (lf 3162491)) (node (lf 10846928735012479320070) (lf 12101532530700077023300) (lf 1007699) (lf 14362001443)) (node (lf 12819226767) (lf 14027432081) (lf 139105000063164) (lf 14228676692)))) (node (node (node (node (lf 1089541) (lf 13422649416) (lf 1089541) (lf 1089541)) (lf 3691421747) (lf 1531274456545771588) (lf 3350935)) (node (lf 10134659219) (lf 68723839311931) (lf 1695903) (lf 3342667)) (node (lf 6509830175) (lf 1613893) (lf 16712016041) (lf 123154966773776)) (node (lf 97318121808009) (lf 1794253) (lf 16980582645) (lf 16644374648))) (node (node (node (lf 4764803079) (lf 136353804124246) (lf 4764803079) (lf 4764803079)) (lf 169328817643570) (lf 188022327394326) (lf 3490073)) (node (lf 2080563207) (lf 139100906021021) (lf 13134568226422340206660) (lf 3490145)) (node (lf 123705863954577) (lf 117111747289221) (lf 15906676941) (lf 123155772080156)) (node (lf 4094009381) (lf 15906513101) (lf 2023607) (lf 105565330604086))) (node (node (node (lf 1140924421) (lf 138553901154406) (lf 1140924421) (lf 1140924421)) (lf 12819292327) (lf 1117015867454570696) (lf 3326251)) (node (lf 153933775552520) (lf 11732417495893935505438) (lf 13208364209916567371814) (lf 3342703)) (node (lf 10773348923200854310916) (lf 127008023060679) (lf 16040911055) (lf 125354929586206)) (node (lf 7449485359) (lf 16040714383) (lf 2056379) (lf 116561118134336))) (node (node (lf 918828892453707908) (lf 136351657132200) (lf 68725987057693) (lf 3350935)) (node (lf 10478164998020239958028) (lf 11806208975238779502624) (lf 15638257893) (lf 3391869)) (node (lf 127005875314855) (lf 12101532530700077006856) (lf 679987) (lf 1925155)) (node (lf 1450033) (lf 15101206673) (lf 1958079) (lf 15033983072)))) (node (node (node (node (lf 4630814725) (lf 117661971955796) (lf 4630814725) (lf 4630814725)) (lf 3691405331) (lf 186923151433796) (lf 3547567)) (node (lf 117108525670547) (lf 35738221977629) (lf 1585320401323032608) (lf 3424597)) (node (lf 2214830097) (lf 46734143692805) (lf 909419) (lf 138548129792016)) (node (lf 15637749897) (lf 1925327) (lf 16980549861) (lf 12080144436))) (node (node (node (lf 9597689991) (lf 15033262176) (lf 9597689991) (lf 9597689991)) (lf 12685058213) (lf 119311441764553) (lf 3490077)) (node (lf 5838659591) (lf 106115557073053) (lf 130307497681061) (lf 3457381)) (node (lf 123708011454621) (lf 8412634141899923931268) (lf 15906480301) (lf 138548935098396)) (node (lf 7315234829) (lf 1062963875027648652) (lf 2039929) (lf 116560447045686))) (node (node (node (lf 110510650499207) (lf 16913358972) (lf 110510650499207) (lf 110510650499207)) (lf 12953510069) (lf 8255135771) (lf 3424565)) (node (lf 18790744072) (lf 12953575607) (lf 127008828350631) (lf 3252619)) (node (lf 125906229502117) (lf 127008023044231) (lf 16040960177) (lf 138549069316126)) (node (lf 4228243471) (lf 53331750363153) (lf 68727731888189) (lf 126456722931776))) (node (node (lf 113811198713999) (lf 8254890043) (lf 1843419) (lf 3522881)) (node (lf 6936696433977169445004) (lf 106115557105825) (lf 16712016103) (lf 3383707)) (node (lf 127005875298439) (lf 114912455598217) (lf 2007267) (lf 12215189558)) (node (lf 11879702697) (lf 6107603027) (lf 8389402689) (lf 15436636262))))) (node (node (node (node (node (lf 1106053) (lf 16912449603) (lf 1106053) (lf 1106053)) (lf 106114751766673) (lf 14698586323) (lf 3187075)) (node (lf 7674566190327676371080) (lf 12819325107) (lf 1843407) (lf 3408201)) (node (lf 34636696870935) (lf 581699) (lf 128108608430249) (lf 86871082516496)) (node (lf 11342766245) (lf 8560262138234951729288) (lf 2023635) (lf 14228455508))) (node (node (node (lf 13221601413) (lf 136353669906516) (lf 13221601413) (lf 13221601413)) (lf 12282388627) (lf 9002984002601856041108) (lf 3326217)) (node (lf 810733704834072708) (lf 68723570810909) (lf 1859683) (lf 3408215)) (node (lf 6509830161) (lf 117111747322053) (lf 1925347) (lf 100066027552796)) (node (lf 1925293) (lf 5436448837) (lf 16443416757) (lf 123157382692916))) (node (node (node (lf 13355835527) (lf 15301697636) (lf 13355835527) (lf 13355835527)) (lf 11437260579116744491030) (lf 123709622493385) (lf 3227943)) (node (lf 47832446984199) (lf 139100905971869) (lf 8707908163813707907236) (lf 3457383)) (node (lf 417827) (lf 56630687899719) (lf 1648378493627121710) (lf 105563719991326)) (node (lf 11611185293) (lf 1712335) (lf 1121531563521933528) (lf 12214689846))) (node (node (lf 900812293645844612) (lf 16711606441) (lf 68725987057755) (lf 3408183)) (node (lf 102815008792731) (lf 12819292335) (lf 9076870068535266164902) (lf 3473785)) (node (lf 1368103) (lf 44535120453641) (lf 130857723101360) (lf 1597475)) (node (lf 16040468655) (lf 123709085556937) (lf 139105000128748) (lf 13422362691)))) (node (node (node (node (lf 1597575) (lf 123158724870216) (lf 1597575) (lf 1597575)) (lf 12953460881) (lf 14698569875) (lf 3260675)) (node (lf 7674638256168252833928) (lf 16845856923) (lf 1794207) (lf 3195211)) (node (lf 53328528793629) (lf 1630403) (lf 136904835899593) (lf 9664225296)) (node (lf 11342766217) (lf 12175328519692063703106) (lf 1859795) (lf 15436415078))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 33538661834789) (lf 188022327492678) (lf 3375385)) (node (lf 2080563219) (lf 139101174472891) (lf 1876069) (lf 3318163)) (node (lf 106113677910173) (lf 117111478853765) (lf 68726792429613) (lf 109961632350236)) (node (lf 128655344124076) (lf 7315628109) (lf 16712130743) (lf 15772057652))) (node (node (node (lf 1122313) (lf 15435915366) (lf 1122313) (lf 1122313)) (lf 1396149973036613654) (lf 1008925627905638600) (lf 3244331)) (node (lf 118209782145159) (lf 35738356211743) (lf 1892455) (lf 3211631)) (node (lf 55528357404677) (lf 118211393167559) (lf 1958095) (lf 116558836432926)) (node (lf 8707709976289488437388) (lf 13893165199) (lf 16980599003) (lf 12885450816))) (node (node (lf 86321394720901) (lf 16711688361) (lf 68725987057749) (lf 3277117)) (node (lf 51129505521691) (lf 1581121) (lf 57731273498697) (lf 3187075)) (node (lf 10847144907794593103878) (lf 12101424440460528091144) (lf 1007667) (lf 15033172003)) (node (lf 16040583343) (lf 15101206729) (lf 139104597409980) (lf 14362001475)))) (node (node (node (node (lf 872488965) (lf 15772221512) (lf 872488965) (lf 872488965)) (lf 3959857203) (lf 186923151433810) (lf 3416479)) (node (lf 12013707411) (lf 33539064504349) (lf 1008926177661403294) (lf 3342673)) (node (lf 35736342749201) (lf 46734412161093) (lf 15638012073) (lf 126453501706256)) (node (lf 11342749833) (lf 1925325) (lf 16712114405) (lf 16912810108))) (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (lf 169328347856932) (lf 14564384967) (lf 3522841)) (node (lf 3691241495) (lf 106115557138605) (lf 13134568226422340206628) (lf 3514795)) (node (lf 123708011454623) (lf 125907840311429) (lf 15906676909) (lf 125354795368476)) (node (lf 3020201997) (lf 15906480325) (lf 16577781975) (lf 12214362166))) (node (node (node (lf 4899020805) (lf 16643981419) (lf 4899020805) (lf 4899020805)) (lf 12819292311) (lf 1117015867454554312) (lf 3440943)) (node (lf 18790744086) (lf 106115691405495) (lf 13208337187768711561254) (lf 3482023)) (node (lf 125905692598437) (lf 118210990497927) (lf 16040911023) (lf 126454441230366)) (node (lf 4228243495) (lf 1712209) (lf 16846119099) (lf 117660629778496))) (node (node (lf 87420906365063) (lf 136352328237224) (lf 68725718556749) (lf 3375425)) (node (lf 88521223397525) (lf 12953575613) (lf 136904835916005) (lf 3416479)) (node (lf 127004935774343) (lf 119310502125765) (lf 1666398938913718322) (lf 16643981347)) (node (lf 35737416622097) (lf 8265082710607389065360) (lf 137455464202430) (lf 15301640259)))) (node (node (node (node (lf 10000343173) (lf 123159530176596) (lf 10000343173) (lf 10000343173)) (lf 12282405043) (lf 119311307530389) (lf 3383707)) (node (lf 117110136283283) (lf 68723839311925) (lf 15101272273) (lf 3473749)) (node (lf 4362346525) (lf 55530236715013) (lf 876643) (lf 86871887822876)) (node (lf 8560081976655523119240) (lf 1794243) (lf 16980549845) (lf 13087703092))) (node (node (node (lf 10134560903) (lf 15772418144) (lf 10134560903) (lf 10134560903)) (lf 12685058197) (lf 136903762043093) (lf 3522845)) (node (lf 5838921751) (lf 139101174472877) (lf 134706081079493) (lf 3539301)) (node (lf 123708011454609) (lf 8412670172895966150788) (lf 139104127590605) (lf 10603487262)) (node (lf 11879686309) (lf 5436465223) (lf 25233924200) (lf 117659958689846))) (node (node (node (lf 110512261111943) (lf 138555109113976) (lf 110512261111943) (lf 110512261111943)) (lf 12282405033) (lf 1794259) (lf 3473717)) (node (lf 32437673631771) (lf 12953575599) (lf 131407143297191) (lf 3375481)) (node (lf 125906229436549) (lf 7896134315035445444742) (lf 16040927409) (lf 1376291)) (node (lf 7449600047) (lf 12396576851988690042896) (lf 8389501021) (lf 12885778496))) (node (node (lf 927837191354310790) (lf 8254873627) (lf 15101288607) (lf 3547567)) (node (lf 846764701413228684) (lf 12953460897) (lf 15638257865) (lf 3178881)) (node (lf 819750800968704134) (lf 119311039013001) (lf 2007251) (lf 12886278208)) (node (lf 106114751783057) (lf 5704933395) (lf 8120967233) (lf 1925187))))) (node (node (node (node (node (lf 1204357) (lf 16913031292) (lf 1204357) (lf 1204357)) (lf 12953460909) (lf 14295916691) (lf 3195139)) (node (lf 7674638247921714299016) (lf 12819325083) (lf 15101190303) (lf 3457353)) (node (lf 1318945) (lf 680003) (lf 16712016101) (lf 11275468816)) (node (lf 11879653543) (lf 8560262142083443769480) (lf 2056419) (lf 14362673238))) (node (node (node (lf 11074183301) (lf 138552693194836) (lf 11074183301) (lf 11074183301)) (lf 12550824083) (lf 1098995421161226388) (lf 3178765)) (node (lf 954862087519248530) (lf 95509714830349899919622172) (lf 6913040483) (lf 3473751)) (node (lf 6510092321) (lf 125907840344261) (lf 2056427) (lf 105563585773596)) (node (lf 1532079) (lf 5436448781) (lf 2040055) (lf 125356405981236))) (node (node (node (lf 11208417415) (lf 15772450916) (lf 11208417415) (lf 11208417415)) (lf 1396149973036711974) (lf 136904298930389) (lf 3309863)) (node (lf 100615985488019) (lf 139100905906333) (lf 9003056068993060733092) (lf 3506535)) (node (lf 811043) (lf 47833655336967) (lf 1958119) (lf 10603749406)) (node (lf 15906218149) (lf 16040730831) (lf 2056315) (lf 15772074038))) (node (node (lf 15944059559941) (lf 12953493673) (lf 68725718605909) (lf 3506487)) (node (lf 120409073885339) (lf 12819292319) (lf 9076870067985174806694) (lf 3506553)) (node (lf 56628540203047) (lf 57729259986953) (lf 130857454665904) (lf 13422362659)) (node (lf 12819226791) (lf 14027432137) (lf 1139548161054703804) (lf 13423370312)))) (node (node (node (node (lf 1597587) (lf 125357748158536) (lf 1597587) (lf 1597587)) (lf 7084346957107568115856) (lf 8043744303020015894674) (lf 3293443)) (node (lf 1812127763) (lf 9224227824150620029082) (lf 1761487) (lf 3244363)) (node (lf 2214846481) (lf 1728707) (lf 128108474212521) (lf 13087408144)) (node (lf 15637749927) (lf 1695949) (lf 1859763) (lf 1376363))) (node (node (node (lf 1543577607) (lf 14362173526) (lf 1543577607) (lf 1543577607)) (lf 1387141674136125476) (lf 188022327492630) (lf 3408153)) (node (lf 3691175955) (lf 103916399665309) (lf 55531981545509) (lf 3375457)) (node (lf 123705863954589) (lf 125907571875973) (lf 13429788191944845393964) (lf 116558702215196)) (node (lf 3288703013) (lf 7315496973) (lf 2023655) (lf 136351522422836))) (node (node (node (lf 1140924423) (lf 15772467302) (lf 1140924423) (lf 1140924423)) (lf 11437260579116744491030) (lf 1117015867454570708) (lf 3260715)) (node (lf 819742003734659206) (lf 34638576148511) (lf 57731273252903) (lf 3244399)) (node (lf 55528894275589) (lf 127007486189767) (lf 1958063) (lf 117658348077086)) (node (lf 1433647) (lf 1958095) (lf 16980598971) (lf 13087801408))) (node (node (lf 95118293082253) (lf 105565331554472) (lf 53332555767837) (lf 3162431)) (node (lf 51131384602653) (lf 35738356260897) (lf 66527500755017) (lf 3219847)) (node (lf 100617059377319) (lf 12101532526851584983048) (lf 811091) (lf 15301640227)) (node (lf 16040452239) (lf 123709085524113) (lf 2056431) (lf 14362894422)))) (node (node (node (node (lf 2483101701) (lf 136352864600136) (lf 2483101701) (lf 2483101701)) (lf 3557187603) (lf 186922681647172) (lf 3482023)) (node (lf 14161240211) (lf 68723570860085) (lf 1843297) (lf 3375445)) (node (lf 53328528793617) (lf 55530505183301) (lf 136904835670185) (lf 15771762704)) (node (lf 15637749925) (lf 1695939) (lf 16712114389) (lf 100067638165556))) (node (node (node (lf 4764917767) (lf 125359358771296) (lf 4764917767) (lf 4764917767)) (lf 169328817643556) (lf 9076770979996205891734) (lf 3277083)) (node (lf 5838725143) (lf 106115557138589) (lf 13134550210374361710628) (lf 3539297)) (node (lf 106113677893777) (lf 125908377182341) (lf 16980484301) (lf 126454307012636)) (node (lf 7315234853) (lf 13758931085) (lf 16577781943) (lf 13087719478))) (node (node (node (lf 4899086345) (lf 16644923512) (lf 4899086345) (lf 4899086345)) (lf 12282290327) (lf 8255152219) (lf 3375413)) (node (lf 18790662152) (lf 12953575611) (lf 128108608643271) (lf 3359091)) (node (lf 125906229469349) (lf 127007083520135) (lf 16040960233) (lf 10604077086)) (node (lf 3154436111) (lf 53331750412361) (lf 2072701) (lf 123158187999296))) (node (node (lf 96217938927759) (lf 136352328220840) (lf 68725718556701) (lf 3408193)) (node (lf 103914654638229) (lf 12953575585) (lf 128108608659657) (lf 3441021)) (node (lf 127005875364007) (lf 119311039013063) (lf 2023669) (lf 16912449571)) (node (lf 35737416605713) (lf 1728595) (lf 8389599329) (lf 15302418532)))) (node (node (node (node (lf 11074084997) (lf 125358553464916) (lf 11074084997) (lf 11074084997)) (lf 12550840499) (lf 1098997070630109380) (lf 3178761)) (node (lf 117108525670533) (lf 68723839311917) (lf 15101272225) (lf 3490133)) (node (lf 6509830173) (lf 55531042086981) (lf 1007723) (lf 10469269532)) (node (lf 10994736881380318609442) (lf 1925339) (lf 16980549813) (lf 109963242962996))) (node (node (node (lf 11208302727) (lf 136354475212896) (lf 11208302727) (lf 11208302727)) (lf 12148056213) (lf 123709622509769) (lf 3178789)) (node (lf 30238650327059) (lf 139101174472861) (lf 130307497435301) (lf 3359079)) (node (lf 864779649745649808) (lf 1630279) (lf 139104127590573) (lf 11275583518)) (node (lf 12685025453) (lf 7449747535) (lf 16712130777) (lf 123157516910646))) (node (node (lf 110510650499205) (lf 16711606453) (lf 1794203) (lf 3506485)) (node (lf 10404369013426501156891) (lf 12953575583) (lf 9076870068535266394310) (lf 3408249)) (node (lf 810742502202318980) (lf 8486466157489704943750) (lf 15906709681) (lf 12080021539)) (node (lf 91277957943850287122137102) (lf 14027448521) (lf 8389369917) (lf 15772155968))) (node (node (lf 26939175837705) (lf 12819341499) (lf 15101255887) (lf 3178821)) (node (lf 1302559) (lf 869299194305052832) (lf 15638257833) (lf 3211649)) (node (lf 1035923583082487942) (lf 8560262142083443769540) (lf 2007219) (lf 1376323)) (node (lf 12953460911) (lf 6107619411) (lf 211114555015232) (lf 1597547))))) (node (node (node (node (node (lf 1597573) (lf 116561655005256) (lf 1597573) (lf 1597573)) (lf 12953460905) (lf 14698602707) (lf 3227907)) (node (lf 7674638256168252850316) (lf 16845889723) (lf 1843359) (lf 3490121)) (node (lf 2214846493) (lf 811075) (lf 15638241481) (lf 98965710602256)) (node (lf 97318121824393) (lf 8560262142083443753096) (lf 2056403) (lf 15033761888))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 837769598330101906) (lf 1098997070629994644) (lf 3326221)) (node (lf 954862087519248516) (lf 106115557187765) (lf 15504023779) (lf 3490135)) (node (lf 53330676293649) (lf 112713432342661) (lf 1941613) (lf 10469531676)) (node (lf 1925295) (lf 6241755205) (lf 16712130791) (lf 126455917625396))) (node (node (node (lf 13355901063) (lf 136354743648356) (lf 13355901063) (lf 13355901063)) (lf 1396149973036711958) (lf 136903762026697) (lf 3162411)) (node (lf 118209782145171) (lf 7084401006900703232156) (lf 9003074083391570215076) (lf 3178861)) (node (lf 1351717) (lf 56630687948871) (lf 16040911055) (lf 13087522846)) (node (lf 15906349229) (lf 1695943) (lf 13946297033705294348346) (lf 136351656640566))) (node (node (lf 42333143965709) (lf 16711688373) (lf 51133398294557) (lf 3522871)) (node (lf 981886983952621714) (lf 12819226783) (lf 1908841) (lf 3539321)) (node (lf 56628540137479) (lf 57729259970569) (lf 129757943038128) (lf 14227767331)) (node (lf 16040452263) (lf 15101206733) (lf 139105000128700) (lf 14227767363)))) (node (node (node (node (lf 106662426886276) (lf 126457259802696) (lf 106662426886276) (lf 106662426886276)) (lf 1466419) (lf 1744981) (lf 3326211)) (node (lf 10109185075051814371347) (lf 1548349) (lf 1761439) (lf 3293515)) (node (lf 4362346527) (lf 1859779) (lf 16712016073) (lf 117657408552976)) (node (lf 11879653541) (lf 1679555) (lf 9224480056518695862450) (lf 1925288))) (node (node (node (lf 2617319431) (lf 15772336214) (lf 2617319431) (lf 2617319431)) (lf 1387141674136125476) (lf 1540278906820018198) (lf 3473689)) (node (lf 5838659603) (lf 139100906021045) (lf 57731139018789) (lf 3408225)) (node (lf 106113677910161) (lf 125908377247941) (lf 16980484325) (lf 117658213859356)) (node (lf 3288702989) (lf 14027432133) (lf 2023639) (lf 138550545711156))) (node (node (node (lf 4899020807) (lf 136354877866086) (lf 4899020807) (lf 4899020807)) (lf 12819292339) (lf 1117012018962530504) (lf 3309867)) (node (lf 963857191810515078) (lf 34638307647519) (lf 13208364209916567371846) (lf 3285391)) (node (lf 10773132750418740527108) (lf 113812943986823) (lf 16040714415) (lf 123155906297886)) (node (lf 3288719399) (lf 1695887) (lf 2056411) (lf 109964048269376))) (node (node (lf 112710479126669) (lf 136352328237236) (lf 68725987057741) (lf 3277119)) (node (lf 10478164998020239958042) (lf 4362592289) (lf 66527500738633) (lf 3342715)) (node (lf 127005338443943) (lf 12101532530700077023240) (lf 811059) (lf 15435874339)) (node (lf 8781505959783715618958) (lf 14027399313) (lf 2023663) (lf 15033172035)))) (node (node (node (node (lf 4630585349) (lf 138551887888456) (lf 4630585349) (lf 4630585349)) (lf 3959873587) (lf 1531274456545771588) (lf 3514795)) (node (lf 7748434236364146507923) (lf 35738221977645) (lf 6510321697) (lf 3391829)) (node (lf 53330676293663) (lf 55531042054213) (lf 893035) (lf 136349106503696)) (node (lf 11879653513) (lf 1794255) (lf 16712114357) (lf 105565196386356))) (node (node (node (lf 4765048839) (lf 126458870415456) (lf 4765048839) (lf 4765048839)) (lf 12148170901) (lf 123709622509781) (lf 3440925)) (node (lf 3691175943) (lf 139101174472885) (lf 130307497681093) (lf 3391845)) (node (lf 123705863938193) (lf 7822338331541218279556) (lf 16980484269) (lf 136349911810076)) (node (lf 7315365933) (lf 15906480269) (lf 16577650871) (lf 109963377180726))) (node (node (node (lf 9740205138888510980100) (lf 16912449643) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9076653868811560468630) (lf 6241869851) (lf 3391797)) (node (lf 153933775552520) (lf 106115691372703) (lf 128108608413863) (lf 3391859)) (node (lf 125905424130181) (lf 127008023109831) (lf 16040960209) (lf 136350046027806)) (node (lf 7449468967) (lf 53331750412305) (lf 8389615709) (lf 125357211287616))) (node (node (lf 113810124972175) (lf 4228358203) (lf 15101288663) (lf 3440961)) (node (lf 103914386137229) (lf 12953559201) (lf 128108608659625) (lf 3539325)) (node (lf 127005338427527) (lf 119311039013061) (lf 2056437) (lf 12080971828)) (node (lf 106114751783081) (lf 5839167571) (lf 8389599297) (lf 15435874371)))) (node (node (node (node (lf 13221568645) (lf 126458065109076) (lf 13221568645) (lf 13221568645)) (lf 12148170899) (lf 972894631594852500) (lf 3211529)) (node (lf 117110136348821) (lf 33538661785629) (lf 15101206689) (lf 3539285)) (node (lf 53328528777233) (lf 55531042021381) (lf 1941739) (lf 11275567132)) (node (lf 1433773) (lf 1053962173398220994) (lf 16443547861) (lf 116560312827956))) (node (node (node (lf 13355786375) (lf 138553498501216) (lf 13355786375) (lf 13355786375)) (lf 9002857884217955877012) (lf 136904298930391) (lf 3309861)) (node (lf 47832446984211) (lf 103915996946589) (lf 9003074085041039229124) (lf 3408231)) (node (lf 303139) (lf 47834058006599) (lf 9298226494919463764140) (lf 98966650126366)) (node (lf 15906250925) (lf 7449731143) (lf 16712114409) (lf 125356540198966))) (node (node (lf 110512261111941) (lf 12953510057) (lf 14698569883) (lf 3522869)) (node (lf 10404369013426501148690) (lf 12819325111) (lf 9076870068535266394278) (lf 3424633)) (node (lf 1026915284316102788) (lf 1646665) (lf 130857723298000) (lf 12214255651)) (node (lf 11879702695) (lf 15101206735) (lf 68726792364093) (lf 136352327729216))) (node (node (lf 44531361882121) (lf 12685107379) (lf 1843415) (lf 3342661)) (node (lf 18144022454295) (lf 1597507) (lf 136904835915977) (lf 3342721)) (node (lf 1035927981531652230) (lf 7969930299079227113608) (lf 2056439) (lf 1597608)) (node (lf 106114751766697) (lf 5839151123) (lf 211114554818624) (lf 16643981379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10aa2e3c51d0b8d 0xfdc216485d8686 0xb5416d81aa90bf 0x218e37986b690c3) (w 0x18ac30d86a10861 0x17a2433c0d710cb 0x8c22f4c5eb0aee 0x1be435045eb8422)) (q (w 0x922435c68110d3 0x1b0c33284d30ade 0x1a9435386150c2e 0x1be433046158862) (w 0x91c437c62b10db 0x95a438c21101a6 0x6ac17185f303ce 0x21ce2f482b1058a))) (q (q (w 0x130e26185790991 0xce2264c0bb01a5 0x1074210852f004e 0x100c2cd85cb0bc6) (w 0x21de434862a90eb 0x15406b8879885a 0x21f62b8842c90f7 0x107e213857b083d)) (q (w 0x166c2f185870841 0x21fe1088246884f 0x17242f148818182 0x104a442c59b1107) (w 0xcac211488787ee 0xa6411848898142 0x10c2446c5711117 0x1644441488f816a)))) (q (q (q (w 0x22463d687af1107 0x224e412852f1039 0x22562cb859d10b5 0x133a44bc57f0bc5) (w 0x111c3e84899894a 0x179a44dc7df0f9e 0x1be434a489d8b92 0x4cc3ef489f8d42)) (q (w 0x18da450c83d0eae 0x8b407886590dc2 0x228e3798674845b 0x2212452c54d03dd) (w 0x1e0c3c987890a5e 0x22a62ce889c914f 0x227c20a48ab856e 0x22be1fb842b115b))) (q (q (w 0x1b5630d86d50ae5 0x170a458c5910b85 0xb042f348b38b2a 0x13fc2e148b58b92) (w 0x20dc405883d0b4e 0x19663708658916f 0x22e636186d30d49 0x17ca45dc86d0ca9)) (q (w 0x16d42e482d90a8a 0x1d043a98759117b 0x23062b684b4917f 0x1f5a461c6f30d2d) (w 0x23163bd87cf0a1a 0x1ac2463c52f097d 0x228c32b46b18d66 0x9ec06f48c985e2))))) (q (q (q (q (w 0x195c11940df88b2 0x1b8434c427b8c26 0x105c31bc63708b3 0xc8c20e441781e2) (w 0x232e2e485e48d33 0x19ca466c4e91069 0x115c24c48cf90da 0x7fe0ff81aa91a3)) (q (w 0x912469c5351109 0x107a0eac1d903aa 0xfac25041d98646 0x235e108823291ab) (w 0x23662cb85910f5d 0x18e246dc52f0bd1 0x166c41146398c2e 0x166c3cf48dd8b22))) (q (q (w 0x1aac34748df8b3a 0x1a3e0ce838b0c9e 0xaec290854d0355 0x23862f285610556) (w 0x1582471c353001d 0x166c2f348e58a9a 0x23a614785e691cf 0x19460ce86110ca1)) (q (w 0x23ae32b86f30db9 0xb0c476c59d0bcd 0x23c62cd842091df 0x23ce1c183af0709) (w 0x3a47ac6f30cad 0x14d42f448019002 0x23e6359865c91ef 0x1b4c34d48fb8d3a)))) (q (q (q (w 0x23f625a84150d72 0x23fe1918099083d 0x6aa480c5c911dd 0x169445842df85be) (w 0x240e359869c9163 0x1b7a471c30b11c5 0x230c36e46df8dc2 0x1af637c86bc920b)) (q (w 0x672483c5710829 0x166c44e464f8c9e 0x242e1d9855e9213 0x15f6439857d0bc5) (w 0x21ce29b82010acd 0x3a486c57f0bcd 0x11c407847478e8e 0x196632c86f4921f))) (q (q (w 0x1312378c8a30de1 0x174c2c748a38652 0x244e2b882309223 0x159248ac4470b85) (w 0x77c2b24917830a 0x1b64303491982f6 0x2476000864b1237 0xb0615782c10355)) (q (w 0xe2c000891b0d19 0x1a5c37986829237 0x24861088244923f 0x248e15882c50355) (w 0x25a307c6110c1d 0x15b4258421f843e 0x1a5c35b84110c23 0x8842c746b78c26)))))) (q (q (q (q (q (w 0x249e35986a6924b 0x11b420949298cca 0x24b61ba85649257 0x17e43cb492f86b6) (w 0x5ec498c26904d6 0x1f3a499c04903ca 0xa6c49ac7d7062e 0x195434a85eb0832)) (q (w 0x15c412286610c36 0x24e62fc87b0926f 0x17ac059829b0e85 0x185c330865d0486) (w 0x104c34a869d0c36 0x9ac49c8211126e 0x11ac0b18351091e 0x1240f2817b0592))) (q (q (w 0xb2449042439266 0x24de34a861b0cc2 0x223c3a082dd1271 0x186c35089370f76) (w 0x9ac3e949378d2a 0x186c32a85eb0536 0xfdc3dd82450cc2 0xcf449b84130ae2)) (q (w 0x170a122c2c908d6 0x91421982430b26 0x169c0f2817b1266 0x90e26b804902c6) (w 0x916108842b0f75 0x1ec4499c26b0ef1 0x4ac264872e926f 0x9b40ef82fd020a)))) (q (q (q (w 0x1f4a49dc22902f6 0x24dc49d826b0856 0x8c4147829b0546 0x1a84316865d048a) (w 0x1a7430d86130c2e 0x91620986950d2e 0x17e43e9826b1231 0x916235824507ee)) (q (w 0x246230bc28f05f9 0xdd424982451262 0x173c2e184330896 0xf1c12185f30aee) (w 0x12424a85a7067a 0x90e20784db09ae 0x15841e08539073d 0x157a122c30b0aca))) (q (q (w 0x10cc22583750a72 0x17441cf85c30356 0xf1c29285770b9e 0x125418582510be6) (w 0x6fc2af469d881e 0x5d434e49198aca 0x136c26b85a70486 0x1a7613582e88487)) (q (w 0x17cc21985770b85 0x165421d85c29263 0x24ee2e78492926f 0x158249ec5f3078e) (w 0xa0c2c785930a7e 0x9ac0c282e90342 0x246429f428383ca 0x116c141493f8abe))))) (q (q (q (q (w 0xf1c2498391073a 0xa0e02481e502f6 0x5ec14185d10d39 0x6aa141c04903ca) (w 0x170c2ca8821048a 0xd6c0c2869d925a 0xa0c17083c70916 0x125418581e502f6)) (q (w 0xa0e21485d50092 0x25060ef818502f5 0x15dc1ad85c3125a 0xc2c14185f3078e) (w 0x157a141c4290092 0x170c34e81bf06ea 0x15dc2e8835b0356 0x24f41e3848b0a4a))) (q (q (w 0x24620dfc30b0be6 0x9440df469d86ea 0x169c214828302ea 0x136c26b8049092a) (w 0x1f420dfc24309b2 0x9440bd826b0bf2 0x15dc2ca85f303ca 0x17440d542838092)) (q (w 0x111c1e3835a89b3 0xa0c2e184331032 0x169c1858243037e 0x6fe26d84d70092) (w 0x10c4121c9290491 0x1592141c0bb0422 0x24b41ad893d8782 0x1acc34349438616)))) (q (q (q (w 0x18ce30c86328d0f 0x116437a494581b2 0x1824303800088b3 0x18262c984be8c0f) (w 0x1bd611985710825 0x15842b283b10a7d 0x24462038910928f 0x25263ce83170f49)) (q (w 0x252e3df83170f6d 0x6aa333c6190ccd 0x38c07d494d82de 0x186630c865e929f) (w 0x67232fc91d0339 0x1a341c5464b8c96 0xa9e15381aa8d1b 0xafe15f82ad0355))) (q (q (w 0x164448ec4330b85 0x184c34b841892a3 0x255614c85ea92a7 0x255e26b85a712a1) (w 0x684122848b05d1 0x5ec1358185128e 0x216449881e504a2 0x135c02485a712ae)) (q (w 0x164c48e495789b6 0x130248ec4d70b4e 0x1bcc31649598a5e 0x24744ab46578cae) (w 0x255e4318682923b 0x1a1248ec1bf1239 0x18be31786858da6 0x13024adc0550e09))))))) (q (q (q (q (q (q (w 0x2cc125453d8a7a 0x49408e872492bb 0x258643780d692bf 0x10544b1c8c30c59) (w 0x180c300800092cb 0x184c34b84128c03 0x184e09280d28c07 0x186c31582670fc2)) (q (w 0x1f2405d842f0d42 0x20cc12e83f7067a 0x21a432a4697923a 0x5c414187c892cf) (w 0x20cc0b1833d0f26 0x1a5e34b87af123a 0x25a62648877085d 0x10ba4b5c3f70176))) (q (q (w 0xb642f9496d8486 0x136629284d892df 0x104c4b8c96301a5 0x25d64b1841292e7) (w 0x25de09f81430465 0xa3234bc1bf0d2d 0xb2c12549798442 0x25f62e485f292f7)) (q (w 0x136c02489410ac9 0x16442e1844b06ea 0x247426b85a70d2e 0x25f248ec495081e) (w 0x136c48e897f84a2 0x25f234bc5a70d2e 0x2d43a0491d83ca 0x260e223835a9303)))) (q (q (q (w 0x24762d384db1239 0x250a4bfc97f02f5 0x136c024818512a2 0x164426b85a70b86) (w 0x136c024891d12fe 0x844124491d8b4e 0x254619a84c49287 0x9220dfc1bf1049)) (q (w 0x6fa30dc61b0cc2 0x8c20dfc91d0d2e 0x35a330c63111f2 0xcd420f462f8c5e) (w 0x26407080968d2f 0x1ec40b8877a81c3 0x170c49b898291f3 0xf1c48ec5950616))) (q (q (w 0x135c02485a7037e 0xa2c144858e837f 0xa2e494842e8513 0xacc153424d849a) (w 0xf1c49785c2854f 0x79449885f30aee 0x1244a0830b02f6 0x173c12284d89253)) (q (w 0x22ec118492f8a4a 0x6840d4894692ff 0x170c17485910b26 0xd6c2f98449090e) (w 0x5bc135892f078e 0x169c26b89411252 0x24be024830b09b6 0x1ef441382830f45))))) (q (q (q (q (w 0x9a419e8163125e 0x135c26d81bf1252 0x21bc069492f8b4e 0x1f54059810f0496) (w 0x123c23f874f0f7a 0x24bc49882c902c6 0x135c2d3892904d6 0xd6a437c1bf09b6)) (q (w 0x13641e385c30d3a 0x94449885f30aee 0xc2c2d3886f02ea 0x135e26d84d70092) (w 0x158234ec56f0965 0x2572437c5650762 0x104a494c0b312c2 0x154c0d5492f88ea))) (q (q (w 0x247e48f83709263 0x16dc06384090869 0x257624e84349283 0x260e42f889f0825) (w 0x261615b8859054d 0x11d437c86950825 0x1a861fb885f0d42 0xaa615482b90355)) (q (w 0x134a37cc97501a1 0xfac1c349758ada 0x21ae435836c930f 0x13424c4c4a709bd) (w 0x227c217498b82c6 0x221e1fb8343110e 0x15bc35986c509a5 0x936217824d0d4e)))) (q (q (q (w 0x1782353c3e30941 0x1b4c361445988b2 0x1b161f384a08d87 0x1ae244fc50f100d) (w 0xcf427046b98da6 0x25d421746d382c6 0x10c443486da92eb 0x38e071828c931b)) (q (w 0x13824c7c52f0bc9 0x16142f94991807e 0x26561d884a09327 0x265e28383eb0ac9) (w 0x25ba307c60f0001 0x2224b7c5770aea 0xb8c16f499980e6 0x266e25284d085bf))) (q (q (w 0x163a4cec3550709 0x19ec33c499f8502 0x26861f8808a8cf3 0xd0c4d1c4a509a5) (w 0x269e26c85f2934b 0x26a61f584fb0709 0x10601e80410101 0x12fa360c6e10d81)) (q (w 0x6aa370c531064a 0x260a4d5c2bb0556 0x7f44d5498387ee 0x26a61aa89a8935b) (w 0x131e2f18585098d 0x12a21aec30b06b9 0xc2c1ad44a9861e 0x1036186840c86b7)))))) (q (q (q (q (q (w 0xcda19dc3090675 0xc2419c43378612 0x14fe28f853e8673 0x14b249bc5a9126d) (w 0x5040b4452d8a2e 0x5ae0a0816a82d3 0x53a190c3010641 0x14642a1414f827e)) (q (w 0x54609f81508a87 0x228a45ac59d1169 0x166429e48a38b3e 0x25462cf89508a7b) (w 0x25ea4d2c4eb1349 0x166426349af8182 0x9160d18244898f 0x15f243ac39b10e9))) (q (q (w 0x1834000457d8b92 0x181630280008c1b 0x23a000c60b0001 0x191c0ce408f8c52) (w 0x18a6324819c8c17 0x7720cec64d0339 0x1a241c541dd8ca6 0x1926345838a8c8f)) (q (w 0x15ca1c5c6910715 0x1bbc2e345738dae 0x171e37485c68c9b 0x15ca047c6f3011d) (w 0x1acc31845738de6 0x18ee33d863a8c63 0x1b22329c6eb0cd9 0x1bac305466d8dd6)))) (q (q (q (w 0x191e37586468c17 0x18122e3c6eb0b8d 0x1bb431446058dda 0x192637686488c53) (w 0x190a310c6d90c41 0x1b3c00046438db2 0x676367819c8003 0x188a306c6ab0c19)) (q (w 0x19c431346238ce2 0xe561ca800e8c4f 0x3a186c30d001d 0x1d8c00743098612) (w 0x19ee3fe800e8ce3 0x3a17fc2ff001d 0xc3c007430b8616 0xe3e1c7800e861f))) (q (q (w 0x3a1cdc39b001d 0x1fd400746898efe 0x1a463f2800e8d17 0x3a355c7e9001d) (w 0x201400746b38f9a 0x1b3e3f6800e8d93 0x3a36bc7b5001d 0x1fc400746d98ff2)) (q (w 0x1bae3cd800e8dd3 0x3a376c70d001d 0x341cf400f8e52 0x1e003839e801b) (w 0x21d2005c00b073d 0x16c42be439f8722 0x2c003830c8afb 0x220446782f08ddf))))) (q (q (q (q (w 0x120c37746f38596 0x1014201851f0a6a 0x1bbe2cd8421084e 0x197e10a82130cbd) (w 0x1c005800d1001 0x304123470d90aa 0x16d427047298596 0x91a3bfc1710ec7)) (q (w 0xf9c2af479b8cce 0x120c00547b58a62 0x71c2f347cd88f2 0x1fa647582308fcb) (w 0x1fb61f585130709 0x1fc63ce83430f4d 0x1fd627e85450ac1 0x1fe63ce84ef0f49))) (q (q (w 0x1ff642484ef102d 0x2202379c2990de5 0x2016165821112fe 0x137c299816f09b1) (w 0x16b42a287f50be6 0x137a43ac509094e 0x1424253854502e2 0xfe448d48cf8b62)) (q (w 0x258c20c48eb87f6 0x8c24d9c0d91363 0x26d647a88c3120e 0x80e10181fb0355) (w 0x38a4dbc0ad0c0d 0x86412340e3843a 0x1184208421d815a 0xb6416e87409373)))) (q (q (q (w 0x26f605580d29377 0xf344dfc4890e19 0x91a4e0c5af12fa 0x21b420989c38ae2) (w 0x34c316862b1186 0x17342f349c58166 0xed61da8070938f 0x1aca4e4c09f0841)) (q (w 0x272e003800b001a 0x176035805d0115 0xbf202cc0591331 0x2dc4db406b85ba) (w 0x26de05982469333 0x9dc168819d0cdd 0x273616482fc8cdf 0x16602e80591001))) (q (q (w 0x104202ec5a31111 0x2182444c3050602 0x4ac03549cf8a6e 0x191c363852c93a3) (w 0x79c160452d8a2e 0x4bc03546478a42 0x274e24787428d8f 0x266a4eac03509a5)) (q (w 0x1b8a0e7c1d1039e 0xc7447541d18d72 0xc7644484130832 0x1b9a019c03313a9) (w 0x16ea444c5bb128a 0x1b942dd49458dba 0x18cc37349d58c62 0x1d624ebc5bb01ae)))))))) (q (q (q (q (q (q (q (w 0x147c4e749d9891e 0x276e2a28564939f 0x16ea4eec4a50961 0x9643b046df8dbe) (w 0x8fc2c485e693bf 0xeae1d584b08b13 0x34a2c4c59d0b11 0xd4426e49d593aa)) (q (w 0xca4f0c54509f6 0x100421249e3894a 0x279e014830893cb 0x1a2a4f4c3d906e1) (w 0x27ae003800d0016 0x1b224f6c63101a5 0x1a1c37249ef8142 0x27ce0fe81aa93e3))) (q (q (w 0x1f824e5c7dd1395 0x1a4a4fac5fb0bea 0xe9403483db0c4e 0x145c28d84b087b7) (w 0x189e05982488a2f 0xc2a349c6c30dc5 0xf4c1c246e3801a 0x15240ba84de93ef)) (q (w 0x1c00586ce93f3 0x2124fdc82f001a 0x4a402c49fd80f6 0xd4c065843480b3) (w 0xc8c1bf40cb8b6e 0x122401d870d07ca 0x10042d7848d086a 0x123c3ab49ff86a6)))) (q (q (q (w 0x7f443089a69403 0x2cc5004a03840a 0xdb618d836c940b 0x92a503c5370bd1) (w 0x4bc17e496192c2 0x15144374a098416 0x282e2a28a0309f6 0x138426e81e70355)) (q (w 0x179c29b85850b9a 0x17342f24a0d8bd2 0x28462a484e2941f 0x6ac16085370bc9) (w 0x279e00589e69427 0x105250ac0070671 0xfe44dc4a179186 0x100421d841c87f3))) (q (q (w 0x24a616589289373 0x23da50cc48f0e89 0x8144f94a1b8586 0x287623587c893e7) (w 0x287e088812513a5 0xd2e1a583530dc5 0xe0a1a9c09b0615 0x5ea371c8f30676)) (q (w 0x288627084dd03ce 0xdf2254c5230951 0x108a511c385003e 0x152c49f44238136) (w 0x289e2a685f2944b 0x28a62a682e70be5 0x1082515c5a50b85 0x1d32516c5e70476))))) (q (q (q (q (w 0x1544f44a2f8166 0xc5429484b093d3 0x2cc1658246862b 0x28ce1d983389463) (w 0x266451ac1670491 0x2666327864b0c1a 0xef61de83bb099d 0x2782365c6cb0a85)) (q (w 0x2cc4bd49e18b5e 0x28de18f841892f7 0x169426e84d709bd 0x28e61e3835c89af) (w 0x178a51dc5b112f9 0x28fe2cc8a3d8a5e 0x15145014a418b96 0xf44c84a438b5a))) (q (q (w 0x291629885669323 0x1240f384db02f9 0x291e060885e89b7 0x29263c084ed0f15) (w 0x19f6300867d0641 0x292e29981590981 0x6fe26e81bf09bd 0x293627984a70c11)) (q (w 0x10c2527c3170831 0xaf444e4a518686 0x13cc25381be94a7 0x6d42964a558b4e) (w 0x10c445c84ce836b 0x2966188841c94af 0x296e22183290839 0x10ba52ec3eb0acd)))) (q (q (q (w 0x1543854a5f8176 0xc0c1e983f106d6 0x27b432e436b8602 0x9c210470b8462) (w 0x29862ca89ed883a 0x11b44d8c9b101a5 0x11b420c4a63823a 0xc141818a5e94cb)) (q (w 0xc04182841494cf 0x299c35188c314d3 0x23ec1184a6b8fce 0x29be132877c94db) (w 0x21a4538c6db0b75 0x274195841e94e7 0x29de147823094eb 0x14bc3f984ef0961))) (q (q (w 0x29e618383010a4e 0x137253dc3eb0fc5 0x16b41a6c551069a 0x29fe2fd87ee94fb) (w 0x1fd4260818109bd 0x166425385ad0a8a 0x13b43f9877d0fee 0x29e42dd84e709de)) (q (w 0xbfa53cc6b90dba 0x263a540c00d000e 0x27c42dd498f8b32 0x2a0e0e2815c93e3) (w 0x15042a284cf0fed 0x2a1e15e85e8950b 0x297a25ec4bd0849 0x1fc1ed4a8994e6)))))) (q (q (q (q (q (w 0x1fac2778a8887b7 0x2a2622184370fc6 0x2a22529c59b14a5 0x2862544c3050606) (w 0x298c1524a198166 0x171e2e386691432 0x29ea334c2bb0bc9 0x1e6c354436b86d6)) (q (w 0x43c05988708f37 0x28f43f94a638596 0x178a3f9c59b1512 0x171436a4a7b8a6a) (w 0xa3c2f38307060a 0x1a7c34a86190bd6 0x16441808305082a 0x164444e4a898422))) (q (q (w 0x28a62e48a289517 0x1aea546c8ad14cd 0x21dc06946bb8c32 0x2a462c885e6951f) (w 0x198a549c50f1455 0x4744b44a958ae6 0x25a605d83050606 0x2a5e2c884450841)) (q (w 0x2a6605981111361 0x170a54dc2110ae5 0x1f9a54ec5a709f2 0x10fc22287eb151a) (w 0x17ca546c301060a 0x91c2e282c9150a 0x1a9433385730d86 0xc1418186a90d46)))) (q (q (q (w 0x297c27385a5060e 0x2a1618283030176 0x17aa54fc5050b85 0x23dc19b4aa18536) (w 0xf0c203800a9547 0x11041c288f3086a 0x11601e80450b52 0x1faa203c54509b9)) (q (w 0x151426b48f394d6 0x2a9611c84c094d7 0x35a553c3b30bc5 0x143c4584aa980aa) (w 0x2ab610485649557 0x2ec13586130f95 0x2abe53386a90c66 0x10e4558c59b0d31))) (q (q (w 0xa8c1184ab38802 0x2ade1ee8386956b 0x17a22acc55905f9 0x84455a4995932a) (w 0x10f422188f29573 0x17243f948f38f66 0x200a3f9c5f71006 0x17dc34d88c314f2)) (q (w 0xc143f987e7082a 0x23cc3f187b30602 0x29e653487e68fe7 0x276a55dc2070acd) (w 0x1df43fb8abd840e 0xdac2dd84e709da 0x21a434286db06d7 0x10dc3f58a5f0d4a))))) (q (q (q (q (w 0x1fde3f183050606 0x230c34286dd06d5 0x1ecc3fb8a790d36 0x1fcc3e588f30fc6) (w 0x1f8e2e48a3c86d7 0x2a023f9c4050841 0x14bc50747f78016 0x1fde3fd87f691e7)) (q (w 0x13123fdc1e10ac5 0x24142dd4a0f894e 0xc145368414920b 0x3045474a3d8602) (w 0x121c3f5874514ce 0xf9c250810508fe 0xdac23c84830fee 0x161c2f1436b8f66))) (q (q (w 0x165453c4745883a 0x2a1435185c31186 0x169423f87eb14ce 0x1ecc1b587ff0422) (w 0x1e64134877c8fef 0x1fde1b587ff0fee 0x1ffc3fb8a8d0f65 0x114270436b86d6)) (q (w 0x13fc1a885a91442 0x1fde037808a808b 0x2abc3f74a2187d2 0x29e63be87b306d6) (w 0x1faa540c96301a9 0x1df42888a79126e 0xa6c544880294f3 0x1e642f5826b0f96)))) (q (q (q (w 0x29a434f861904d2 0x1ecc3be8a790fce 0x6c42e387ea94f3 0x1b5446b8a6704f2) (w 0x28f42fd861910d2 0x844534869f0d2a 0xe241838301060a 0xdac3f787b30bea)) (q (w 0x1e62180ca790ffe 0x29fa180c30114de 0xc1e53c87ff06d6 0xc0618383010f95) (w 0x1f9a183c3dd0ac9 0x34a180c3011212 0x19743f586311432 0x84408e823112d2))) (q (q (w 0xadc15e87990e4e 0x1ecc4018301051e 0x17d43e5836b0fde 0x29e43ff836b0fde) (w 0x1ffc1b587ef0bf6 0x152c2b2430194f2 0x131454184be86d7 0x130a1c4c57b0b16)) (q (w 0x16643f145c78a66 0x1e660eb85428e4f 0x29723d9c59b0839 0x5723f1c5330402) (w 0x14cc26041c38386 0x288c1d9833a92d3 0xf7c512433b86fa 0x26b42b04a19871a))))))) (q (q (q (q (q (q (w 0x9224d6c52f131e 0x343554a2390fa 0x2896410800b000e 0x269a071c2e101c5) (w 0x269e2d8820105be 0x15820fbc1f703fd 0x17a4491854903f2 0xf2401f835c83ff)) (q (w 0x137251ec37d070e 0x16d44924a678b5a 0x138e2d684e2924b 0x11144594a6f8a8a) (w 0x29e6014815c9167 0x161426086090382 0x70629788db0bc6 0x5a2304c2c30e49))) (q (q (w 0x29fe26784d303ae 0x1c0a3bfc4a70efd 0x28ea08bc127022e 0x21f4123412785be) (w 0x21a443680bb1477 0x71c13e81aa9507 0x89a542c5e70bc6 0x34a11bc093046e)) (q (w 0x197c1184a89820e 0x1dfe27b877e8cbf 0x2a362c585790d31 0x1994547c92710bd) (w 0x2afe44080c1155f 0x1daa560c5f70ec1 0x17dc3b94ac38bea 0x2b065608774958b)))) (q (q (q (w 0x27524c4c1751311 0x15340934ac78152 0x67c3b885f70eea 0x9743b982590ec2) (w 0xa9c1608ac09593 0x2b2412e87730ee2 0x241648284129583 0x1f3400680070ce1)) (q (w 0x17dc45487748ce3 0x277c560825d0ee6 0x2b0629a88ca93bf 0x1282538c86d14e1) (w 0x2ec3b44ac987e2 0x50c0a0847f0492 0x2b3623f87689597 0x23bc38e811b0992))) (q (q (w 0x2b2c33286310b92 0x1d6a38ec9df0ebe 0x1c744efc76104ca 0x2b2e05d82488e3b) (w 0x10b2567c2690eb5 0x123c39d42438486 0x1dac2fd89de8e77 0x1c7656787730e3a)) (q (w 0x50c0a086270e75 0x15142d6897c95a3 0x2b561d9833695a7 0x2b5e0a181411595) (w 0x1c743ba8acf1589 0x5bc508471d93be 0x28462a2894693bf 0x2b162cf83290849))))) (q (q (q (q (w 0x50c38e82330eb9 0x2b6647a8acf827e 0xfac22181390941 0xc1e2a5830695b7) (w 0x2b762ca84471455 0x1d6a56fc25f0eb5 0x17dc3b98ae184c6 0x1d7a56fcadf0ec2)) (q (w 0x50c0a08adf1596 0x2b5a565cad90cc6 0x1d7409f88d71176 0x11242e14ad98e3a) (w 0x17ec45e876095bf 0xb8c4d38564917b 0x269e3b88ad30a8a 0x17143ba8a3f0ed9))) (q (q (w 0xfac27389a695c7 0x13a43b788bd0ed6 0x1dd44368ad70ebe 0x16ec27787651596) (w 0x1d744bb88f50dba 0x2b2c571875b0e3a 0xfdc0a281430daa 0x19544bb41458ee6)) (q (w 0x51638e875d028a 0x1d7a3b2c8e9045d 0x5144d3cad915c2 0x2b662c38424828b) (w 0x26aa4a2c8f51289 0x26b44c78ae18a9a 0x12824d6c7710b92 0x1dc43384ae38786)))) (q (q (q (w 0x49c1e6853508f2 0x1dc444e8885038e 0x110c25046718b36 0x2622572c3eb0ee3) (w 0x19c43af49898b6a 0x8bc32a886d15ae 0x4fc0a1889d051e 0x1dd40a287670b36)) (q (w 0x19c638e875d1596 0x15143b684e90edd 0x16c416c897d135a 0x16ec3af876109ce) (w 0x21b436e8ad70bf6 0x2b2c3ba865511ea 0x19c43b589a70ee6 0x4fc0a185c90eca))) (q (q (w 0x1dd40a287670b36 0x4fe38e875d1596 0x50e2bc85bf14d5 0x2b320a2c4f914d5) (w 0x25ec39d45bf827e 0x25dc3af865510da 0x1c743ae814104c6 0x5063ad813f0ed2)) (q (w 0x1d82338c511126d 0x5063ad814104d6 0x16ea38ec029066d 0x1dbc4d6876d09d2) (w 0x1dac2fd88bd0ec2 0x2b3c47a86dd0b7e 0x2b3a39dc1410ee6 0x1cec3af8ad11176)))))) (q (q (q (q (q (w 0x159a09fc13f0ed2 0x2b3a39dc53507ce 0x139c0a08773128a 0xaf447b413f827e) (w 0x4fe09f87748eb7 0x1dcc09f85bf1585 0x1644465413f8282 0x16fe2218a8c8283)) (q (w 0x266a3aec4e91345 0x13a44f1475f89d2 0x1b1e10586c68ec3 0x296a0dfc5a7037d) (w 0x166447947658b3e 0x1da627e89de8ecf 0x2862084c1090de5 0x16b450546f38732))) (q (q (w 0x1db621c89fe8ed7 0x284a0e0c5930381 0x13f40ff476f8b3a 0x29400280a683ff) (w 0x29e1c9876a814b 0x1c5a0e0c5050381 0x20023b5c79100c2 0x12f23b9c79100b6)) (q (w 0x179c2f485890b0e 0x279a25ec09f0586 0x15942a78775801a 0xce40ca818f06ee) (w 0x6ac01483b302be 0x172c0e28421084a 0x17a429285870b9a 0x27c16188ef0b12)))) (q (q (q (w 0x1a8c42e415f8b36 0x16ec4da86dc832b 0x153e3f485ba86ef 0x10422c4c14d0465) (w 0x1fa61fb8317123e 0x260a33ec13f0cf9 0x9a43bd485d8176 0x22f61d985e89177)) (q (w 0x23ce43688691445 0xd0c1ff80af085d 0x8cc35d84b4923f 0x34c43b885e8d77) (w 0x221e05d888690ef 0x133e2528343099d 0x27aa4bbc0bb01a9 0x16c42c7497b908a))) (q (q (w 0x2bc216499b8b92 0x2bc1a3891a9347 0x246e09f885f0856 0xd4a4d3c343085d) (w 0xdcc21043538142 0x9221a9c353084a 0x217a1b9c0bf0432 0x154c271442194e6)) (q (w 0x1c0c08f871a935b 0x42c08a8700823f 0x14844984115823e 0x13962d684e5023f) (w 0x10b2498c4370f65 0x162c21249df816a 0x43c06b49e38af2 0x4fc30049e7816a))))) (q (q (q (q (w 0x609f80008c03 0x23aa302c13f0c09 0x4fc30748eb827e 0x181e09f86068c1f) (w 0x193a306c13f0c19 0x4fc328464f827e 0x192e09f864a8ca3 0x18a2305c13f0c15)) (q (w 0x4fc0ce4629827e 0xc7609f831c833b 0x19ba347c13f0d1d 0x4fc4cc466f827e) (w 0x4fe09f865e9333 0x197e306864502d5 0x27ae3df84e90f81 0x187602b86010c39))) (q (q (w 0x27fe0a8860d0c7d 0x5a6325864302d1 0x1ba2321c0bb10ed 0x20ec00680070016) (w 0x14d41f2855e9417 0x2866307838a9427 0x25f2511c13505f9 0x25342714a5b95c2)) (q (w 0x2a3605a887694d7 0x6941634ac3821e 0x6c1bf41a5833e 0x91a565c32b083e) (w 0x1e3a566c2110176 0xfdc4824acf840e 0x186446186f495a3 0x157a37ac6e70dba)))) (q (q (q (w 0x2b5e28f852107d6 0xe641c985f51415 0xd6a1c9c855073a 0x13c426f439d807e) (w 0x14942ce85e495c3 0x2cc0694ae78a3e 0x2bae31980d495d3 0x2b9a576c5a50be5)) (q (w 0x26160d38859130a 0x17ca573c13b0941 0x2ec4794aef8b5a 0x14942c885e295e3) (w 0x29e425f4af38a3e 0xffc2b94af58982 0x2be605f842c95ef 0x147c29083f10abd))) (q (q (w 0x2bf62fd883a95f7 0x2bfe56785fb0fb9 0xfdc580c3170829 0x2c162fb88589607) (w 0x178a583c4fd0f1d 0x2c2628f85250b36 0x137a4e1c9c314bd 0x10044984b0b830a)) (q (w 0x166c20089ec9263 0x2c3e2d684de961b 0x148c2908049160e 0x14845838b0a9623) (w 0xd6c2d9878f0a46 0x138a1ccc3991622 0x299a2d9c521160e 0x148c29085b30312))))))))) (q (q (q (q (q (q (q (q (w 0x6143c741898f1e 0x6241cc84fb161e 0x12ca0c4c5230a42 0x10aa0dbc1b1036e) (w 0x20841fb86db10d2 0x11fc4178b090b76 0x13b423f882f0686 0x216441d8ad71026)) (q (w 0x2b3c3ee85f70bf6 0x1f720c4c189109a 0x2bcc42c8acf0bf2 0xba21ccc18910aa) (w 0x20ec2f9848704c6 0x69c29085250732 0x21542d28acf0352 0x30c4ba41a98312))) (q (q (w 0x17e442c43998692 0x20ec0c4885515e6 0x68c0d4820d15f6 0x62656787dd034e) (w 0x1e3c57f851110a9 0x14240c441a38312 0x221458241a78f1e 0x6a656787dd0a3e)) (q (w 0x20842898b031025 0x16ec36e88c30352 0x20bc0c484e70f1e 0x21140d1883b08fe) (w 0x14443c741a3834e 0x6240d18855034f 0x68e0a3822e8313 0x62428f85210ac1)))) (q (q (q (w 0x29fc30686448353 0x148e0a38234845f 0x1496258895706d1 0x1e3a0d3c1a70351) (w 0x6a60c4851f0fea 0x21542d9c28f0a9d 0x1f1410885e9034e 0x21644c287ab04be)) (q (w 0x69c1c947ab8a3e 0x1544f8836e8727 0xfc441787150686 0x204c1e9839308fe) (w 0x6a442685130f56 0x158427381a710aa 0x62428f85210ac6 0xb2456641a98f1e))) (q (q (w 0x6a60d487dc8727 0x3823d5c3171369 0x3162028223018a 0x69c42a85f70351) (w 0x2084498882e81c3 0xdbc18883170686 0xfc438a805506e2 0x1b943438afd07a6)) (q (w 0x204c42688450b76 0x139c28984fd0a12 0x21643c785610ac6 0x147c29081a901c2) (w 0x3860d388550312 0x62605780b90c1d 0x5ae0b586290c81 0x158a0d3c09d0d2d))))) (q (q (q (q (w 0x21f439441a987e2 0x30c30343718182 0xe660b383988a3f 0x14860e981db09a1) (w 0x66a314c3171181 0x2d44ea416182c2 0xd242174641821e 0x179a34bc1890c1e)) (q (w 0x240442847158586 0x121c3ac478f8e6a 0x1f7609080568f8b 0xd72409c4870e79) (w 0xe0404483cb00e6 0xe041f5844c8797 0x121c3a448218706 0x20ee1728ad2905f))) (q (q (w 0x1b6c43480bb10bd 0xadc30448458b76 0x213624387428c13 0x215609581390e9d) (w 0xd8600b83610cf9 0x1e8a42cc5f50f25 0x19aa460c73f090e 0x1d52152c2a5033a)) (q (w 0x2b4a335c839090e 0xcfc1c542d785ae 0x2e405781890cfa 0x125c06c41898606) (w 0x17d43d7475586c2 0xa5c0a482349203 0x1cf42438786852f 0x1f724abc421016a)))) (q (q (q (w 0xb5c3bd47dd8062 0xc7c48d878b0bf6 0x21a42308415074e 0x104c23587930db6) (w 0x16ec36e88c307ee 0x1cf405d87790172 0x1e344ab8421016a 0x2bc05c87550efa)) (q (w 0xe9c4ab84210856 0x21a43be8413082a 0x1b7436d86331186 0xb5e1fb85bb0dce) (w 0x1cfa3aac3eb06f9 0x1c9c3d24957890e 0xcfc50c49758f5e 0x17ec3cb433f8632))) (q (q (w 0x13860bc84e0930b 0x27c628e851b0da9 0x299a567c4fb14dd 0x13c4533c545094e) (w 0x20d4243875095af 0x2bee2d8825695e7 0xb7a093c0e1024d 0x119434642df81c2)) (q (w 0xb7c57d468d88e6 0x14bc28384c295fb 0x10541d3867c95ff 0x9e4326467d8826) (w 0x1c9c3eb427988aa 0x2b3c3ec44558fc2 0x148c263464d926a 0x14bc46d828f0a47)))))) (q (q (q (q (q (w 0xc4c1a2833e9607 0x70e01081c28627 0x2bba115c22b0da9 0x1514570433f8a8a) (w 0x12fa570c5ad094e 0x13c425f4b058b0a 0x3844304b07894e 0x6ae07081aa90c3)) (q (w 0x251a2bec0e10af9 0x384491494781c2 0xafe07082be9247 0xaa2153c0e1054d) (w 0x38449f42a981c2 0x26ae07089aa927f 0x1a160c0e10581 0x384101400781c2))) (q (q (w 0x2e070800a8407 0x1f32006c0e10019 0x38450647cd81c2 0x280e0708a02941b) (w 0x28523b7c0e10edd 0x3844f94a1581c2 0x290e0708a4293e7 0x2a121a5c0e10695)) (q (w 0x3840224a8581c2 0x7de07081f6808b 0x1dd20ffc0e103fd 0x384508477581c2) (w 0x29ae0708a6a9423 0x296a4a6c0e11299 0x1c37540e181c2 0x1c00686d694b7)))) (q (q (q (w 0x2c2e00686c89613 0x1c006800b0db1 0x193647c864c961f 0x29ba47cc5f50eb1) (w 0x14cc4304b1189fa 0x340058a5a9627 0x14240a985c6962b 0x1c00686888b8f)) (q (w 0x29fe0198a7e8d13 0x24fa58bc25b05ad 0x13dc5074b198a8a 0x1c0058b0a941f) (w 0xb9c17081aa9617 0x2c762a682c09637 0x1e6644c87990eb9 0x2c7e284852f0985))) (q (q (w 0x297225ac4a50969 0x17dc3d84b218a26 0x16840aa8a0e9647 0x2c9603a8080941f) (w 0x2c9e0fc82010355 0x2a22594c5130336 0x4e43a14b2b816a 0x41c4ea4b2d825a)) (q (w 0x97c3cb4b2f816a 0x22fc4e887229663 0xbee12f82f705f6 0x246c17d864d0fb1) (w 0x3641b080170956 0x2bc05c80b5020a 0xbee1fb842b067a 0x1f2415e820705f9))))) (q (q (q (q (w 0x19364dd825f0e46 0x140c18f891b0fb1 0x140e3e783f7118a 0x18406c81230e11) (w 0x1f3c28183830096 0xc4c19e82fb0c9a 0x29a420a842b0622 0x2bc31988c310d2)) (q (w 0x1b7436d80b50172 0x11a42dd84210dce 0x2b44230846b08da 0x10a422682d707ee) (w 0xbee24a840f0b72 0xbea281c5130705 0x124a17dc8450bf6 0x1b52326c97d079a))) (q (q (w 0x9e630784ad04f2 0x17942b381e30581 0x167429a83e51426 0x122c24889ca917f) (w 0x2b462e48a7a918b 0x162413c4b338b3a 0x9e620a82330462 0x1c006800b001d)) (q (w 0x16b42a9897c966b 0x2ce616085e6966f 0x2d459dc4870e81 0x230605a88c0967b) (w 0x108458b8b3d0f79 0x211417d84211182 0x122c2488a0a9183 0xfac2898564967f)))) (q (q (q (w 0xfdc18984149683 0x97c3ea431388ce 0x6433e4b438f0e 0x20d410782788cfb) (w 0x1fbc0c6850d15f6 0x36409087108fdf 0x1fbc1c1804b00c2 0x20d21c1c4150622)) (q (w 0xd0c18b88370efe 0x2d0c2fb83831016 0x10ac3a7833d05ca 0x2d405c80af082a) (w 0x186446188690152 0x1b6c21087bd0c66 0x241442286e70dba 0x10a4207844d0b76))) (q (q (w 0x1e1c46085b907ee 0x9e433e438385f6 0x9e620a84130466 0x2d459d825f1099) (w 0x21141c182d70842 0x1fbe59e84208cfb 0x58c0b884d10ea5 0xb7c09382570a82)) (q (w 0x14dc2b7820f0b62 0x9e653486bd04f2 0xc5c3a9877f15e5 0x1c6c2be82790686) (w 0x2a416b87c5090e 0xd419e86e70c32 0x1b6c434842b0bee 0x1b7446183f7082a))))))) (q (q (q (q (q (q (w 0x108405780b50b76 0x23041c1867d0fde 0x2084407427985f6 0xb2412b818d02e2) (w 0x193c02b81f305e2 0x183448d82970c3e 0x6402583610c0a 0x83c109823501b2)) (q (w 0xa6423383130236 0x1fbc2d882791116 0x10541d38311015e 0x16e4214840f0826) (w 0x19e405482d70706 0x29a437386190c66 0xd419e86dd1186 0x16ec36d88690856))) (q (q (w 0x230433e842107ee 0x8042b04035908a 0x1a220b8c4fd0a8a 0x2c584418d8016) (w 0x144c51e8b4083e7 0x21ac215420f840e 0x166458242798686 0xb5e51f85090a5e)) (q (w 0x248c39d81e31425 0xbee0d8815083c7 0xd43d48b170f85 0x27c436d4313908a) (w 0x11621b0c2110b76 0xe0e49784750546 0x1f6c32085fb0cd5 0xc4c1b087c304be)))) (q (q (q (w 0xd61fb80350f1a 0x1fc444c88b9134d 0xe02189c35f0f4e 0x54c29e43618622) (w 0x10862a484de874f 0x38a22cca810829 0x279a071c1ab09b2 0xc5c1fb805512ca)) (q (w 0x14f609b8ac888cf 0x105430fc9630991 0x25c4497466b87ee 0x24bc08d861e8cfb) (w 0x1c3230fc73707ee 0x23bc39b46898916 0x48c38b477f88da 0x14bc28484c08fdf))) (q (q (w 0x21a405d89a69043 0xfdc1a183690d02 0x3543ee8a5e8d03 0x2ec318892701a6) (w 0x211657586a88fbb 0x190a426c11b0cd5 0x9c56a48b98236 0x932460c4c50982)) (q (w 0x872126c34902ce 0x87630787dd0cca 0x269a3eec46b12e5 0x1e743d387f110d6) (w 0x105400a8a8090d7 0x188410e831f11fa 0x1294239868d0716 0x8761fb80bb049a))))) (q (q (q (q (w 0x119c126c4870ead 0x2054227853d0e2e 0x187c41e8429081e 0x4843214467806a) (w 0x15145a082090e2e 0x188613482650fbe 0x874346c34712d5 0x121c3ab810f0596)) (q (w 0x119c1af8621109e 0x211c13287df08ca 0x87601a8269107a 0x21345a083171029) (w 0xb0439b8b270a9a 0x172444e8715055e 0x1f7c10e889510b6 0x9a441e884704ca))) (q (q (w 0x48443d421d806a 0xd7c227853d0e2e 0x14dc0a044678852 0xd412d87c68c43) (w 0x22e439b471584d2 0x103c233881490f7 0x187c05d883d07ee 0x43c4b94467806a)) (q (w 0xfdc10e84870eae 0x1f7c05d82410602 0x87601a883d04ca 0x187e2a681f9132d) (w 0x225629883250985 0x241623c84830e19 0x144c10e8155112a 0x9943ef883d08ce)))) (q (q (q (w 0x23bc43d421d806a 0x1f7c10e885b0b92 0x87601a871504ca 0x17e4233c2650fbd) (w 0x1244344487b806a 0x2ec09289728d13 0x216c1fb85c90efe 0xd438a821d10f6)) (q (w 0x876134803508ce 0x251a233c26b0f2d 0xaa415c87158a9a 0x121c561873e8eff) (w 0x9ac3cb85f90f46 0x87401a87ad0f5e 0x246e253814490f7 0xf4c2b282090e0d))) (q (q (w 0x21ac340854100aa 0x14441fb87a70626 0x1e7405d80350f5a 0xf4c25185248627) (w 0x1da42b28421067a 0x248c593894d0a92 0x1a062d385110562 0x1c1e0d5894d0841)) (q (w 0x179c435c5850b9a 0x7fc29385370d02 0x213439083130b4e 0x14442c887a51292) (w 0xd43d682630f2a 0x25d422484ab0f3a 0x14442c885d51456 0xd410e887b0f5a)))))) (q (q (q (q (q (w 0x98c32187948627 0x1e8c09280350f5a 0x1eb4233821d0626 0x269a10ec035043a) (w 0xc5c189c3f7115a 0x1a0602580d488cf 0x105447e822b0d29 0x1954434885e8457)) (q (w 0x2ec43dc5eb109b 0x15d42c084c4915b 0x25261658abe91fb 0x1a3a4a6c6671599) (w 0x10524b1c47308ca 0x74c33744ad895a 0x25962fc885a8cdf 0x2b8c23d83e70e19))) (q (q (w 0x2d412649718942 0x21a443e823093cf 0x27c6316862b11ea 0x2a060878a6981a6) (w 0x20f414d84870eae 0xd441e821d13ce 0x17e401a87df10b6 0x279e01a885b0fbe)) (q (w 0x14f438b810d0c85 0x11d408389728a7b 0x1f1c29e8ac98e6e 0x1d5c05a83f704be) (w 0xd7c2278035090e 0x17aa29ec40f0852 0x1ac3e38ad5851e 0xdba035c20704be)))) (q (q (q (w 0x234406887e90312 0xf644f4806700ca 0xa8c07880ef00aa 0x4ac09787370e2e) (w 0x1864319806b020a 0x1a6c342869f0c76 0xfdc20988c30d5e 0x87429e883d08d6)) (q (w 0xd8c24c4065806a 0x2d4088888f0df2 0x21a435780650eae 0x11ac20986951186) (w 0xd41fb853d107a 0x19e12f87c680cb 0x153415485f105f9 0x2d410383f71592))) (q (q (w 0x4e433e873681a3 0x1d5c05a80d1020a 0x81c1fb8b41090e 0x414264806681a3) (w 0x1a7c30c863300d6 0x20f423583f70826 0x27da033c85b01a2 0x1be424c833d0096)) (q (w 0x1d5c05a8111111e 0x230c43486af00ce 0x113423584130d2a 0x205428980d1107a) (w 0xfdc214840f00ca 0x8744f3803510b6 0x19e05a898280cb 0x192035c4790e19))))) (q (q (q (q (w 0x112446a40d184c6 0xcf4533412f8f9e 0x6264d3842f0f82 0x252a29ec10f01a5) (w 0x18ac4da88690312 0x2d408780d30c5a 0xfdc1af88ad0e82 0x22b456187408313)) (q (w 0x128c0a2467d8536 0x24d4233822b0fb2 0x8ae1af83f70fae 0x544029831904f1) (w 0x182c570863d0fb2 0x2b3412482cf02c6 0x12ac4268aaf11ae 0xa5415085d90456))) (q (q (w 0x2ec10883f7115a 0x1d0c097821d00ce 0x121c068867d0f62 0x1ec2033c065043a) (w 0x195c2f5415184c6 0x29a213cc4c90457 0x9e43a085d9816a 0x87414d80d10cfb)) (q (w 0x98c32187b08df3 0x19c08284870df2 0xcf41c0406780ca 0x84439446f98096) (w 0x18ac43682630f92 0x1d6405a810f01a6 0x87403387e1090e 0xbb44a6406780ca)))) (q (q (q (w 0x22b420a866b0d3e 0x28aa335c3f7062e 0x22b43de47e98b26 0x19c10e829b0bf2) (w 0xa84337484d81a2 0x2176235885c91a3 0x34442687b10faa 0x190c3e4484d80ce)) (q (w 0x1f8409280d11297 0x19e033884d107e 0x34609282631295 0x196032826b00cd) (w 0x19e1a483471431 0x21da3cdc79b10bd 0xd244b6484d824a 0xb9c4be494b82ce))) (q (q (w 0x2272173c5ad0aa6 0x1614410494d9246 0x23da4f3c599147e 0x11ec289870d03c6) (w 0x4b42428971089e 0x20f40328429081e 0x2b0c3ab412d806a 0x4b601a812d03c7)) (q (w 0xd44b8c4871079 0x21a443e888a93d3 0x2a24316862b11ea 0x27a43ab89f7816a) (w 0x87401a812d0e6e 0x27a621081aa825b 0x213405485350af9 0x1f1c09680650d12)))))))) (q (q (q (q (q (q (q (w 0xd8c1ed457d806a 0x4c21584990776 0x1abc06c829701e2 0x18cc30c863b10d2) (w 0x11b434f86951186 0x15f439b82991256 0x4b4092821d07ee 0x4b601a81e3006a)) (q (w 0x4b41b1c727108d 0x17aa096c065006a 0xbb435483db8c32 0x844321885f0f36) (w 0x87409682ed8176 0x4b412f87de825b 0xb2430b457d806a 0x6c60d882a4909b))) (q (q (w 0x235c0e980ed04ee 0x199c30c82490bd6 0x217c4c1879b0d52 0x1f1c10880bb0c86) (w 0x87403285d50afa 0x25ca076c035025a 0xf2a2bec46d023a 0x248c50643cb80c2)) (q (w 0x18ac06949838ed2 0x624147889c941b 0x144413187bd090e 0x2d429e41898b22) (w 0x122c24881f29433 0x29a649185e694cf 0x1d04564ca7b14cd 0x164413185c91586)))) (q (q (q (w 0x874176806501da 0x65418b8a1680cb 0x179c30c8ad4832b 0x8761fb842d0d52) (w 0x252a50bc5910b92 0xbcc070494b8186 0x280a582c89d15d7 0xf342f9455b8ab6)) (q (w 0x44443b4b098b92 0x211442f4b17816a 0x2cf627f8ade908b 0x1de250bc0bb142d) (w 0x2d1e50b8b4584c2 0xb145a4c54d024d 0x14ec2f14b4b9246 0x142e2858ade969b))) (q (q (w 0x17242f189cf15a5 0x1ddc1358b4695bf 0x10525a3c26704d6 0x186446188d7095e) (w 0x2ec42f86a90d46 0x5443bd4b4f87ee 0x1e5c50b87b082a3 0x2d1c3bd826904c6)) (q (w 0x2d1e099873c942f 0x22725a8c5470ac9 0xaec45e4b539356 0x13040148a79066e) (w 0x166429784f1097e 0x273c2b048bd894e 0x273e521854515a6 0xcb6196815b0989))))) (q (q (q (q (w 0x126253cc15b1545 0xf742b343d987b2 0x172c4f983250eea 0x26aa3bac4c1097e) (w 0x16644ac4b558a92 0x1d9c2c2877492b3 0x1d9e2978599131e 0x29e23bac4e7139d)) (q (w 0x22f426084bf056e 0x1e242cc84a70a5e 0x12fa45ec4e71492 0x208429781571546) (w 0x1e2253cc599094e 0x1d42551c7810ece 0x273a5abc7490ece 0x9943c84b5989f6))) (q (q (w 0xaec4308b3696b7 0x16644234b379356 0x1d9e283876696bb 0x2d725afc2650f59) (w 0x3b405d821d169e 0x97c3e38b5f10a6 0x3b650b87910b92 0x8763db87670f7d)) (q (w 0x1a425aec7750f15 0x2d7e00680070016 0x1dd45b0c4e90f15 0x1e9a3bac4e71546) (w 0x2d643e04aa3939e 0x2d3c12f8b638f6e 0xd427384e91546 0x273608289cc96cb)))) (q (q (q (w 0x2ec10886430f36 0x97c4c7821d0f4a 0x9941038b650b92 0x17aa3bac0350eea) (w 0x18f417dc8d705f6 0x1ea654d87a88f37 0x8723bac77501d9 0x97c3df421d84be)) (q (w 0x2d9645687a49537 0x2a8e27484e71545 0x97c55188ad16c5 0x2a8e01a84e916ba) (w 0x1c842be861f0f45 0x2d9445687770f3a 0x26ac55183f70176 0x15f614782b7057a))) (q (q (w 0x23925a4cb490ef1 0x7dc54dca9b0a5e 0x26ac551857d1692 0xaec147803509ce) (w 0x3b43ba82b70556 0xd9c1b288ae83ef 0xaae05d8035108a 0x14bc53c8b550ac1)) (q (w 0x97c10387bf0f82 0xb642d880e086cf 0x7dc15580ec8afb 0xaac27383668557) (w 0xd7c27788bd09da 0x103c076803503ee 0x26d4257823481db 0x7de35486a30c32)))))) (q (q (q (q (q (w 0x5c2155c4e908a9 0x1ec409381718a6e 0x13a43ec8545169e 0x1f7c01a877b0f2e) (w 0x175422a80ed142e 0x16b4383436781da 0x1dd61ee8b508e0f 0x272c1f285350acd)) (q (w 0x172c2e68b270eea 0x139c3bd88ed0eeb 0x42c24c4845806a 0x15943ea83d308da) (w 0xb0430481f91682 0x291c43486ad108a 0x231409387430f62 0x1dd445f88b50a8a))) (q (q (w 0x13a43bd87cf0fb2 0x1f7c01a84e709de 0x18261b38a1701da 0x159c32383791651) (w 0x13b40fc87cf0ac2 0x263c3ec82c1055e 0x2c7c2608585094e 0x1f5c297877b02aa)) (q (w 0x1f7c01a84e70c12 0xd9c2ce8a1701da 0x173408f81be81db 0x158208fc5370b0a) (w 0x49a1b3c537037a 0x6ec2b343798aaa 0x182608d87308b9b 0x191e57a8585147d)))) (q (q (q (w 0x122c2488a7b0319 0x16442e48b170e7a 0x170c2d5826c8d5b 0x164407682eb0892) (w 0x1ab43c347758a1e 0x1ab63c887810eea 0x1dd62d5844b0b85 0x14921bcc53706f1)) (q (w 0xf4e1e98527067a 0x1e2a292c9f90355 0x12543ba84f9032a 0xd7c1fb8429081e) (w 0x286440941958b22 0x3b434f86330eeb 0x1e1c1fb8317082a 0x19ac3bc4195832a))) (q (q (w 0x6563bb80ed032a 0x1ab40ca81c10f11 0x169c59e41958f22 0x122c2488b5e8cd7) (w 0x211609286428d5b 0x1032457c5531311 0x2494146809508be 0x8c1da40958442)) (q (w 0xed62c88ac08047 0x225222fc4371619 0x168425e48958a0e 0x142e2c9850a897b) (w 0xcb2410c5991041 0x16d44fc432d8b42 0xd3627d834c917b 0x23aa476c5991699))))) (q (q (q (q (w 0xff44ef4305860a 0x38e15f80e291d7 0x2cfa08fc4f9023d 0x168c1a942bf890e) (w 0x19e181806686a7 0x57a181c4fd1305 0x13ac267415f897a 0x133e15e877e897b)) (q (w 0x2a423bfc25d0329 0x29ba4c1c5c90586 0xb040f281e1125a 0x1514569844b1516) (w 0x103c2c884f91456 0x22e43db492d8852 0x260c496866b0e56 0x2a0a335c0ed0b22))) (q (q (w 0x1a54496cad30592 0x22724c1c3f71602 0x129c26b85530582 0x1de44c1878909e6) (w 0x6542c8877f0cd6 0x128408286428cd7 0x143c45f8a668c87 0x3b456187410b92)) (q (w 0x211407648bf8f6e 0x23bc45c87309307 0x27e64c185c901da 0x285e2c884491525) (w 0x3b450b88b90e55 0x22fc4fc85c911de 0x1dba395c1950efe 0x23bc38f42e185c2)))) (q (q (q (w 0x1724076896b0236 0x1cac3c587790686 0x19ae0ca866b0efe 0x1d042e485911591) (w 0x1cae13180ed1586 0x19aa3b7c81100c9 0x1dfe4c1872b8e56 0x1dfc07682ed0f45)) (q (w 0x14543b7477f8e56 0x298c417476f89ce 0x164451584490f3a 0x19ac3bf80ed0ede) (w 0x1cae33582690e56 0x112c24a818901d9 0x169403284e70b86 0x10a420787950f86))) (q (q (w 0x98c1af80ed0b22 0xd9428b80648313 0x1a6c43486b914be 0xc5c58084590d2a) (w 0x2a42032c0bb07ee 0x17544ba88ad051e 0x62407680650b92 0x362032c66b0e56)) (q (w 0x1920c4c12100aa 0x1a22032c66b04d2 0x1724561875714f6 0x1a221b2c06501da) (w 0x1166032828f11ee 0xcf42b381970709 0x1a2421583e50a6a 0x139c1fb845903ee))))))) (q (q (q (q (q (q (w 0x211c0768853025a 0x78c03283650b32 0x3b4214840f089a 0x25c40f1436580ca) (w 0xd9424a838581da 0xd9603287ad032a 0x20ec42784eb06c5 0x65442980ed025a)) (q (w 0x4b60328365102a 0x78a0cac2ed01d9 0x6543e380ed025a 0x231a096c0650f5a) (w 0x2c7409341958a0e 0x22d40f1c59d113a 0xd8c42287c686c7 0x4b603280ed025a))) (q (q (w 0x19609680650709 0x2b4a096c6310991 0xb862e482e705c2 0x18aa1b2c11b01a5) (w 0xf41c043858c36 0xb041da86ac88b3 0x186e2d287491452 0x135a335c36304e5)) (q (w 0x135e25384f30aa2 0x296a279c27d05d1 0x154623c87cd001a 0x1c9c34dcb610f11) (w 0xd445a82df15a6 0x3b4175827504e6 0x1e22139c0650b72 0x1792356c78109de)))) (q (q (q (w 0x14dc1b384df0af2 0x2b4c2a282df04a2 0xb7a1b3c5b50b92 0x1d3a0b8cad302e2) (w 0x1ef45098949167e 0x13bc2a281711016 0xd427387a3106a 0x19407682730bf6)) (q (w 0x1d1c55f86ea8bcb 0x7cc3e68007001a 0x157a375c479090e 0x5c437583e70a6a) (w 0x2b4c2a284830592 0x19401a84e70bca 0x13a43d345e584e6 0x233441b46eb8f4a))) (q (q (w 0xd43a4c5fb0e57 0x1dbe2f2806501da 0xfdc27489df0ea5 0x2bca3bfc065006a) (w 0x12541fb877f13be 0x20be243876e8eff 0x14d42f4828f03ed 0x120c2748479161e)) (q (w 0x7dc561875083ef 0xd42f286eb0efe 0x20bc3b7806501da 0x116c58741f78e4e) (w 0x22d45998127079a 0xf3422d897a8bcb 0x17942748b33024e 0x5c4254899b116a))))) (q (q (q (q (w 0x1d021e6c59d0436 0xb843a745e585c2 0x3b456185e5108a 0x9cc0fb83cd03ee) (w 0xd43a48065006a 0x1cca1e6c06501da 0x139c47245e589d2 0x2c9c160852f006a)) (q (w 0x20842c2898f055e 0xf340fb806502aa 0x96c0fb43cd84e6 0x271c0d5474984e6) (w 0x203a3b7c59d0582 0x21023bfc4ef09d2 0x1dfe3bf880d09da 0x1c561800d0e8d))) (q (q (w 0xb8423c84830f9a 0xf340fb80ed1666 0x22e42f2878e85c3 0x7dc2ea85c911de) (w 0xb843a489eb01da 0xc3a032c065006a 0x3b6005800d000e 0x7dc032815513cd)) (q (w 0x15e42f3406584e6 0x21e406941f78b0a 0x2be1ff80af04e7 0x4fa170c86501a5) (w 0x4fe14b8235029a 0xf3604c840511e1 0x107a2f2c2d91611 0x1d2619a8951004a)))) (q (q (q (w 0x166c2e487e51109 0x129c27a88a28f1f 0x1f960f081aa89eb 0x289208fc11f0bcd) (w 0xfb41c3480d88f6 0x208604c880087db 0x30c12480370861 0x20be2cd8a688187)) (q (w 0xc2241dcb2d0e49 0xcd4197800b001a 0x341868424866b 0x21060058007142a) (w 0x2e4027834510cd 0xce4001891c8173 0x14bc2b289e30782 0x5bc0fc84210a6a))) (q (q (w 0x13e42d381ff0606 0x25342a48a9d088e 0x47c54341ff8b22 0x2aa208fc591057a) (w 0x2d2c47b43038242 0xf0605d8980868b 0x47e08f81ff04d9 0x7fe1c683910925)) (q (w 0x1eca1c8c3ff15f1 0x5bc54243398672 0x17962d885e4908b 0x2b34124829f0cdd) (w 0x18ac47a886d0bd6 0x2ec10880d30c5a 0x194414f82308cdf 0x23d454182cf059a)))))) (q (q (q (q (q (w 0x844595862d0c56 0x227416c80e08ca3 0x9dc11848658b62 0x9240e9865105a2) (w 0x18ac47a886d159a 0x2ec10880d30c5a 0x194c08e88650f8e 0x17f439b86fb0dfe)) (q (w 0x166c2ea82eb14a6 0x18ac50c427790a6 0x17f61658a8305a3 0x194e44285350d11) (w 0x1cda43cc5fd0eae 0x1a245a5875713ee 0x166c43c87c7113a 0x2a12344c7df11a6))) (q (q (w 0x1a2243cc59b0b92 0xb8c43c427784ee 0x13344478b5685c7 0x21a42f58249051e) (w 0x13a427688f510da 0x2754316862b09ce 0xf04108811d01a6 0x13a44ea46898482)) (q (w 0xa3c4c788798e66 0x8ac06948bf8b92 0x1c6c08888bf0457 0x9041e08a530d12) (w 0x30c167816a8d13 0x2a0c479829f0526 0x18ac115886d10d2 0x1d4c39a810b1656)))) (q (q (q (w 0x9041e082111096 0x210a061ca530d12 0xa3c425898f09d2 0x4744ea822b0cde) (w 0x1c9c43c466f8176 0x2292344c0bb14a6 0xbf438089ab00ea 0x58c34481050246)) (q (w 0x16ec37386670492 0x81c393873309d2 0x2ec16e8a530422 0x172433787350e3e) (w 0x30e06180fd14a6 0x263c337c28f0455 0x4444ea84e90fae 0x234c46246898182))) (q (q (w 0x1a2446287428e03 0x234c2e480c30fb2 0x97c59787228187 0x87454d89aa8d13) (w 0x81c27384e909da 0xf0443e421d8d12 0x26ac2a68a77024e 0x21a437386190576)) (q (w 0x166c2dd889d0db6 0x1a2427488a68d13 0x294c03285d5043a 0x16c4070889c843b) (w 0x166c10e89bb0e82 0x87443287c0843b 0x299a10ec0c30b36 0x227416e80e10b62))))) (q (q (q (q (w 0x30c10e88d30b36 0x8762ea82aa8187 0x2d4155c11113a9 0x1f643a1821d0d13) (w 0x30e06187010186 0x1dea10ec3c706b5 0xcf427384e3108a 0x249c36d84310b76)) (q (w 0x2204060866510da 0x23143a18ad30592 0x15142e48adf11a6 0x1ec2391c0c30b36) (w 0x2b4c56f872305c6 0x166c13b85fb0186 0x9de5418a0c8187 0x2a22171c22904e1))) (q (q (w 0x10aa391c0b513e2 0x26342dd442b8ada 0x44406948438182 0x9fc4cd4845816a) (w 0x1c9c3c784a9058e 0x1bac4ea48658806 0x16c43ca87270182 0x1c84430810b01c2)) (q (w 0x294c15b82bb0e7e 0x166c44e859b15be 0x3044ea40e18186 0x28ea43cc74309d2) (w 0x1b9c36d866710d2 0xc6c302487d8b76 0x1c9408588788637 0x11543cb874302be)))) (q (q (q (w 0xcf417044558baa 0x1f643bd84fd14d6 0xabc160854d08aa 0x57c392810b116a) (w 0x22a43a180c10f2e 0x78c3d842c18f2e 0x3843cb88b50582 0x2c52070c5fb0186)) (q (w 0x227424882b70916 0x384061859b11a6 0x3862fd80e10e02 0x78e436886906e1) (w 0xd8c3e385fd0ead 0x15440a42c18f5a 0xb043ef43638e2e 0x38406187ad16b6))) (q (q (w 0x30c07086528187 0x16942cd8b048187 0x2bac310886081c3 0x38406142c18b4a) (w 0xdc6110899a81c3 0x166c56988650c99 0x9b45a581a5150a 0x17242d284950852)) (q (w 0x9fc2c744558b36 0x1e3c25482c70bfb 0x2b4c32684030e4e 0x13cc302c5c90b36) (w 0x1451944f3834a 0x89e11b8227084a 0xe7407b80f50101 0x163c2548a6b023e)))))))))) (q (q (w 0x7a41f98403044e 0x7e44be85650926 0xac439388850a9a 0x2454279894d058a) (w 0x10a422a851104c6 0x17242d288d3092a 0x17242cd85e70b36 0x14dc0de85628103)) (q (w 0x1594288826c823f 0xb1c5a582e903c2 0x1694584827d023e 0x179c040854b0786) (w 0x38406185c90b36 0x179c41786048103 0x17242cd897d0a9a 0x1c3))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(17,108313439338637),(25,13208337187768711176199),(26,66527433515093),(32,6494006103054195196039),(34,75264155684704446714396840),(44,5030552625516973389041000359534712),(46,7969952822025367494789),(50,16979255381),(51,262474421489161483201370275844),(53,1117016416472105080),(64,9335011866984313528407),(71,15384953880132746133523),(74,41543324348218522390642658449754120375),(82,116560313417877),(83,127007351972033),(87,5838733331),(92,47833655017479),(97,1139547059461562455),(98,959367336615452819),(101,7969961829224622252167),(104,623997041667660665815059570753),(111,1270082716897075218),(112,5132058763930943088608972914458782),(113,815247201609703581),(118,124809201172684),(132,26296534901074886576562205),(138,711654512695975969),(139,711647912471830561),(147,139104194322604),(150,235851083079712),(151,9187491964187369340992),(159,6247244631740855199448113017634822),(160,139104932954300),(161,16712114407),(162,16711999714),(167,1315079681447600132),(168,136902083084342),(175,139102516584605),(176,4706083583113257583045430704406660),(180,32038674285319895036256262),(181,32040297616812779986280454),(184,139103724560553),(196,153936527368209),(198,119860593524904),(202,9335151505515361149124),(206,1806001728584532012),(209,1387199398966370354),(210,864795044384989340),(211,1031443076219117701),(212,1071986468787191953),(213,12483674284),(216,307041168638452088749129244700),(218,37480722203628425615786021),(219,13134550210374361653293),(223,9187550532977523703905),(224,1139547610291798184),(225,98967322140813),(231,13208337187768912715823),(232,3088741),(234,1396146124410445839),(236,972894631259349140),(238,126941269622481847775969294),(241,1860034479222349855),(249,981897982156128310),(251,16980402364),(255,123159665287326),(257,106115355779217),(263,4665511347147453021144332090482857),(270,117661167575174),(271,7748447747163028619411),(277,270246217769025558),(278,227799103071384261606997467148),(279,59485062437019034444379789088444694532),(289,3210102794234831880214),(290,8781695134059420057773),(294,136354542321694),(313,47834258997270),(315,391847256132943894),(316,391846156621488160),(317,229251731570724),(321,391851654179627046),(324,9076897086833086128283),(325,1400667318371532822),(331,1387164214929825837),(338,307041168638452088749129302044),(339,106115557138606),(340,106115557081245),(341,544992736026288150),(351,13691510880),(352,139104932602047),(360,226505234325535),(363,139103590449321),(367,12819292332),(368,47833453690902),(369,136351657033781),(371,139103724495007),(374,391859901187940405),(381,11364509455475548790788),(383,80273342496835),(384,1491011),(385,1261048032200409105),(386,32039670540121858879045636),(387,127557242003632),(388,108311694327940),(389,109411205955716),(390,116008275722372),(391,124804368744580),(393,3800421139085892550678),(394,107599010100150317097787465),(397,118780688348240916122845190),(398,841831266974935055394060419076),(400,11953940561512800755716),(406,8560320698774204096645),(410,1031444175731146949),(411,954875284611965060),(412,626466576620073274987484086404),(413,586853704731496090487578239174),(415,16779108542),(418,139101979730077),(421,8043748802220925706372),(422,1108012517094449353),(425,7859258841836291530886),(429,963883583378350214),(430,1035945575865442438),(432,8560226109437932273733),(433,1117002668415320073),(434,153935990202390),(435,139103792062647),(437,127557309161648),(438,99135754586070623149162501),(440,9335151503865019850935),(441,1396163716931960851),(443,4464580486932766097461),(444,139104127623351),(449,37783433354946641343717405),(450,1265541735216627734),(452,70126147096801536703266948),(453,15053020595190753755202),(455,112709740839044),(456,188022327271443),(457,1396220893684228149),(458,113809252466820),(460,108211478896886720403791879),(461,120406322233476),(462,963883583378350217),(463,1139531116745236680),(467,9335097462319832473769),(469,107598235323386772811522116),(474,139104932700348),(478,13208337187768711651407),(480,100066162040855),(485,315820256148460409418912161107197832716433),(486,1139529467276009619),(489,586846752337617685906125824068),(492,12986944727637813362705),(493,238048294395957),(502,70125999545369695016329352),(508,1531277205727518788),(515,1108013067185963206),(518,981902380739747986),(523,227806659927749087301925576716),(527,118761551593620),(528,9076843046387410395302),(529,73752444949314404689027219),(531,1139540462594072724),(533,188023132840006),(556,70125372288515545213755527),(559,1139534415213011077),(563,3800484190580992712726),(596,15436906723),(598,12544240888116390019109),(602,13134550211474074664996),(606,13208364209366677250121),(609,1062977070777794724),(611,1139540463466348708),(612,153937466810400),(615,8560316177031829520541),(619,136904701681871),(620,16845750444),(621,131404995559591),(624,74357498236005667501957255),(625,1071984270166769830),(626,8523413684433733386406),(634,1040457422299799716),(641,7969898772232433639560),(645,1121531562515243209),(651,1603340298196131908),(655,119989097627488584571437060),(656,13208337187768711503919),(657,93096623225803162780139573),(658,74357498236005666696650924),(662,37480722203628425615786028),(670,153935990218774),(671,1135037413527748780),(673,201218077605934),(679,544992733543440434),(680,1013423179547705396),(684,8818611126460476784800),(685,135255568162993),(697,1878068121400131634),(702,139101174472887),(708,1387164214124494853),(729,851246857006260274),(735,1022440824767094985),(739,125907236135081),(742,1062977069368320165),(748,391846156487098399),(754,139102114029751),(756,16980476092),(757,169328817659957),(766,75566940623001156505280699),(768,1751936540138848260),(769,229254349103186),(771,1787965337157812228),(772,1008892084880941089),(773,1751958533056086060),(774,1823994134176776196),(775,1842008532686258180),(776,13134568226422340083780),(777,153938137980950),(778,31435871731111196889497622),(779,869299193499615293),(780,3547445),(781,9335174007567558443038),(782,21763099804354644795244548),(783,1031448023216283817),(785,3350793),(787,1396146124410372127),(788,107598235323379625314820132),(791,180871810433032),(792,3514649),(793,3547417),(795,2793757),(796,3514653),(797,3547421),(800,544992735355478047),(801,8302007725043858710583),(803,626471413061307075289234636968),(804,14499618272979467206722),(805,1783483730447679532),(807,1819512527466643500),(808,123616576157182867246669853),(811,2531609),(812,3121461),(815,30830043577577798159613956),(816,154485410668594),(819,3547447),(820,9335178535360133603501),(821,1139547058052964520),(822,3187055),(823,851210569699819542),(824,136903627808937),(828,3547457),(829,80273342496875),(830,6715326459404184100896),(832,18791604246),(834,3481929),(835,3514697),(836,544992736026746911),(837,1026900988382969956),(838,3800421139086295097376),(839,262470492037476332793191841836),(840,900800198816596040),(841,3088743),(843,1012738319093439253098075930628),(844,9002984002601856114889),(845,1035953269896061033),(846,13134568226422339821604),(848,562997787881611286),(851,1013428677173125280),(853,954843394345042004),(854,1026930677478531177),(856,3514721),(857,864771401797632064),(859,126034501659974905484714052),(860,3481957),(861,31435797993673398306619428),(862,3383655),(864,3449191),(865,3481959),(866,123709555318944),(867,106115489849489),(868,1134987379439861884),(869,215511728767022),(871,963850593599782998),(873,9076843046387409543207),(874,1860053722890649650),(875,819735405523927094),(876,1035908187637710950),(879,28253823080),(880,9003056068993060806857),(881,574473094970082794893887996036),(884,1008886589873487968),(885,8486529193585601749044),(886,657604719426961424),(887,1139534415280119956),(888,3121473),(889,1135034664748851407),(890,1697907642758242340),(892,8560226109437797523465),(899,8560329705972452130985),(901,270245118056071190),(902,1117012568181407864),(906,9298203973619302129836),(910,954875284611965093),(913,391846156487090205),(915,2072805),(916,11437373174605322534943),(917,8486529217774857560160),(925,1139538264174731440),(930,9335151509362980856004),(931,711649014467035166),(932,8560320698775210991749),(938,8560302678878136615108),(941,139101979811997),(942,13208413748962578186278),(943,13208413752811003355174),(944,13208413748962577801223),(945,8560329705973257527462),(946,1031448024021876937),(947,1139536613296578748),(948,1108012515215138985),(949,1117003217701371920),(950,9150553451591300604024),(951,139100369043628),(952,1013427028107010208),(953,9150490364358582894712),(954,1261131601996865601),(959,1035953272043544681),(967,16980287661),(972,906280312082334367367880622150),(973,14316060564863114977284),(980,126037158072189611890327607),(981,15385039467770274086965),(985,1139529467276443844),(986,1071984270032773325),(994,138553565610014),(998,15101165703),(1006,4612122914325990211606),(1009,8560320698224448217257),(1010,105015844151468),(1012,136904768790744),(1014,8302007721203017785480),(1015,1116971880478941217),(1016,8486403092793753395252),(1017,1098997070629601427),(1018,129757875667113),(1019,62871706577752443885592712),(1020,8412616116501197168692),(1021,1071986467646464175),(1022,9298185943824139755625),(1024,1116972980930379896),(1026,3210026235790281318431),(1030,8301989709553689944148),(1033,15100870686),(1040,74961259836229473207877752),(1047,1139548158973821085),(1053,8301899612812734611484),(1056,604183655986723404135114801300),(1057,4464580488032411901983),(1058,153938138161183),(1062,869291495843684413),(1066,869283249305419806),(1068,138549740380257),(1070,563003285574426679),(1071,188022327517206),(1072,12953575596),(1073,3416421),(1075,391851652635869192),(1076,3383639),(1077,76473819464163364680597673),(1078,3383607),(1079,130857454641328),(1080,279253417023766550),(1081,1139538263033618601),(1082,1040457420756091049),(1083,47834460323862),(1085,3210116307782828728342),(1086,4464580488031875031062),(1087,1396149973036736534),(1088,11437373172956055117855),(1089,16980582636),(1090,16980476117),(1091,3800443658184346378295),(1092,66527433064456),(1093,1387144422915194909),(1094,1387154319325175837),(1095,188022327394335),(1096,1062948476428419124),(1097,1067469668241670228),(1098,125907840344228),(1099,139104798802156),(1100,13208364209916567396422),(1101,8006751685094735937600),(1102,16980541628),(1103,1121524414547656776),(1104,9150310206077084893214),(1105,8560320698775009566884),(1108,16980082869),(1109,16980123829),(1110,391859900852396085),(1111,1044962122512392367),(1112,139104932921560),(1113,1121531562716569813),(1114,16980025517),(1115,73752740110680898591785032),(1116,391859901187940381),(1117,136902084042816),(1118,1044962122311065775),(1120,604184865318429938479321612437),(1121,3416405),(1122,112163072237632),(1124,11400380605617169367072),(1125,139104597409980),(1127,127008962437289),(1128,309517048717031858147919454238),(1129,16980287693),(1130,123709555286176),(1131,169328482099236),(1132,136905640345652),(1133,16980418748),(1134,139104663568468),(1135,139104663273524),(1136,76473782561670217097289904),(1137,968384434159108228),(1139,139104999874748),(1140,139105000128573),(1141,188022595969055),(1142,139105000005837),(1145,1860034478551121942),(1146,3416373),(1147,16980222140),(1148,1134993975636926494),(1149,2793781),(1150,1112516666678870180),(1151,7969952819276588228755),(1152,1135006070264832052),(1153,3514709),(1154,136354543009912),(1155,186922681532467),(1156,16980287676),(1157,1071984268623323333),(1158,139104798802108),(1159,85838345315539250143535116),(1160,74357940935341591244529842),(1161,169330361204789),(1162,9187586568371679437001),(1163,1071984268623028391),(1164,130857454665901),(1165,16711999717),(1167,1540287703248609299),(1168,1396149973036736550),(1169,139100905914525),(1170,75566866777478066511241399),(1171,3514711),(1172,2398324448454615752712),(1173,1531277205324840989),(1174,1860125749827788855),(1175,1531292598487629853),(1176,1139534415213011140),(1177,136902151159862),(1178,8412616123095850721344),(1179,136904768676053),(1180,864791192402665526),(1181,1130526666135290014),(1182,1071984268556165296),(1183,9298230997419579539660),(1184,972895730301067411),(1185,1396146124611698710),(1186,20737630312),(1187,9298230997419579277484),(1189,3800421137435417001991),(1190,139104596902045),(1191,6936818032816711508108),(1192,8560320698775009263749),(1193,229254349103172),(1194,1387144423049437213),(1195,123707138146334),(1196,1139538264443338916),(1197,92368641007625),(1198,74357239909522245437104278),(1199,105563586043937),(1200,2287643984012358369288),(1201,2535563671855448907461402672087084),(1202,1135043453593067585),(1203,2810165),(1204,9003056068993060544676),(1205,391859901523484704),(1206,26297162157928486757777430),(1207,134706147893431),(1208,136350113136736),(1209,414377900465455126),(1211,153937466810376),(1212,9224227824150620070042),(1213,1026940575633997924),(1214,139104731644094),(1215,170978085085234),(1218,864790092622602292),(1219,8560302678878136598664),(1220,8781695141208258961583),(1221,13208620918393929523298),(1223,139105000005820),(1224,9076843046387410083975),(1225,135255903985854),(1226,9335065929974206136480),(1227,1071982620496699568),(1228,421967749342159459622661963987299036446724),(1230,70126220906302428157116551),(1231,74357940935336641697374386),(1232,8301827554674377588872),(1233,188022327492627),(1234,13208332683068834390054),(1235,12618036865013211799574),(1236,8523409190730717003911),(1237,139101174472878),(1238,1044962120431952038),(1239,11437373174605322436639),(1240,414377899525931030),(1241,414377899525931016),(1242,1878047778421571637),(1243,1396149973036711967),(1244,1121530462063993028),(1246,153933775626259),(1247,1117010918913966200),(1248,9335169512215812751480),(1249,103374594950228149008785430),(1250,3394583749619435700255),(1252,9002984002601855918237),(1253,981897982156210240),(1254,869298093987192865),(1255,139103792062657),(1256,869298093987979421),(1257,118210385412126),(1258,66527433064470),(1259,544992731664138248),(1260,138552894521374),(1261,127558852673712),(1262,13134568226422474448964),(1264,127008761372873),(1265,124808865546388),(1266,1098996520874180756),(1268,74357498236005666696560806),(1269,8486529194685113376822),(1270,1098997070630109317),(1271,76170185763930494244798588),(1273,12953534641),(1274,138551350992993),(1277,981902380337037398),(1278,4219251282054889266484086431613062),(1279,30225580658762184805892100),(1280,136353871233054),(1281,135255903707313),(1282,1117010913141383191),(1283,16980082861),(1284,869299194304913553),(1285,1008926177124515936),(1286,27649114134),(1287,1040457421158785193),(1288,9298203975272059240620),(1289,1139541563179376841),(1292,153937466892319),(1293,139101979713693),(1294,9297978721614351212598),(1295,118210385682465),(1296,7563957791726800871560),(1297,7121298999746992775313),(1298,981901280825409620),(1299,137455463809199),(1300,139104731127967),(1301,136905574121688),(1302,76473782561659220706082997),(1303,963857187447693335),(1304,1396151622304153631),(1305,1067478469435760772),(1306,11437445226701466550279),(1307,1531279404817883141),(1308,126458200121478),(1310,591805464962424588981524570308),(1311,16980590821),(1312,16980418779),(1313,15503728817),(1314,1044961021591658672),(1316,1035937876733272169),(1317,9003056068993060610221),(1318,1121526065091354820),(1319,1531279404817883209),(1320,1540287703248609302),(1321,139102516682909),(1322,1121527164602982497),(1323,33249297426094277419122710),(1324,1098997070630109253),(1326,1062977070509400240),(1327,1540278906820018231),(1328,1121515068766961797),(1329,35737819324447),(1330,1531277205324726301),(1333,71939646596761015184359593),(1334,187470759501874),(1335,127558852591782),(1336,20871848040),(1337,23019331688),(1338,972894630990553221),(1341,139105000128717),(1342,1044962122311262409),(1343,886453928013460644046087569431),(1344,3210026235790146920470),(1346,1139548161054335150),(1348,153933708501014),(1349,16980582588),(1350,47834460323871),(1351,235851083325462),(1354,1400686560898859058),(1355,9335174021313602404500),(1356,3579082728199179132959),(1358,136905574113496),(1359,1121531563521908952),(1360,1387177409069375541),(1362,73753182904656193364926645),(1363,1139548161054449861),(1364,1261048029985816593),(1365,139104932790473),(1366,1071984268623028369),(1367,170979897286678),(1368,9335025395928628043977),(1369,1139528917520589001),(1370,1387177408264028189),(1371,8560262141533687939208),(1372,1387177408398270493),(1373,1062977069368484009),(1374,1044962121103188137),(1377,47834460594207),(1378,1031441426750709908),(1379,83021248921632),(1381,7969952820925856006277),(1382,1396163717401862197),(1383,127007083511974),(1384,16980541645),(1385,16980435134),(1386,169337474703413),(1387,15504023750),(1388,1130537661184376980),(1389,1013427027637182621),(1390,136904768659657),(1391,139104597369025),(1392,15504023718),(1393,123709555335328),(1394,123709353959584),(1395,1013428677374386321),(1396,153935319138335),(1397,139104731275453),(1398,137455665529022),(1399,137454927274174),(1400,227054990057510),(1403,15385134050510213890067),(1405,855784546461073558),(1406,824256599887757462),(1407,1139536613296603300),(1408,1531279404348096585),(1409,1387247788820561973),(1410,139104731693249),(1411,1099008066954502340),(1412,139104731390142),(1413,1135026966690889852),(1415,1035947774888738918),(1416,127006881947814),(1417,130307497402559),(1418,981897982156111924),(1420,9298203975272059502796),(1421,12819202207),(1424,1062973220607885481),(1425,864791192402862134),(1426,53199193144132843315757192),(1427,12483698857),(1429,153937466613789),(1431,544992735355199517),(1432,824257699197222964),(1434,981897982155915292),(1435,139103724642493),(1436,1139548161054253230),(1437,123707272380446),(1440,1071980419862626473),(1441,123157584019520),(1442,136902151045174),(1443,1013416030306050078),(1445,139100905988253),(1449,139104597057710),(1452,139103724708033),(1455,981897982156275784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720959,get4 s2720959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47e0cf81a105d1 0x2c0d5830d0bf9 0x122c254800d000e 0x28a42e48ad30922) (w 0x1e3c2f38a850b4a 0x234c2e4859b0e4e 0x30c0d0c5a51452 0x28c21240818102)) (q (w 0x34003800b061a 0x7a62cd853b066a 0x178c5308a330839 0x143c48a42278b36) (w 0xb164798a0c846f 0x89a163c6570c25 0xba62bf85830b7a 0x184a22ac62f06dd))) (q (q (w 0x124e10882990cc2 0x28fc16b85cb0669 0x151c520833485af 0x13ce2978a55149a) (w 0xd0c2dec0bb05c1 0x172e133815f12be 0x78c2fec62b0c25 0x169411b85cb0c36)) (q (w 0x166c13380bb1176 0x1e2c49685fc8b97 0x172c05d82671176 0x172c12e87788b97) (w 0x22ea2e5c0c30102 0x9a404045fd84ce 0x9c2040c0c30b96 0x30e2cd889d0afa)))) (q (q (q (w 0x27b417b8ae51465 0x160c2f185e70f66 0x28a2bec59b0afe 0x21042e5c007001a) (w 0x1284571839f07ce 0x166c15e82f715ca 0xafc16f80e08c0b 0x2482070c8d30b62)) (q (w 0x30c13a461b94e2 0x188605d89d48187 0x30a317c0c110f9 0x19ac061464d9156) (w 0x8443de40c38c9a 0x1cac14781270a9e 0x67c56f889d0a9a 0x97c3de464d96a6))) (q (q (w 0x20f432687a28ca7 0x20406182650b36 0x1e3c070826e8c9b 0xd542c5835281c3) (w 0x1cac535880b0e0e 0x2ec4ea84e709de 0x153408d81270f7a 0x57c3b782af0e62)) (q (w 0x10a43c785e701c2 0x1f542e488350b36 0x204061864d107a 0x152c1e1855e81c3) (w 0x46e297850905ae 0x1942070c0c301c2 0x2cd40f987470cf6 0x1f3458a8007001a))))) (q (q (q (q (w 0x2bac2d88479090e 0x234c1328a53113a 0x17fc37f84830b36 0x38417580810baa) (w 0xc0b0426f8186 0x21020b0c35b073a 0xe7c2cd84270a6a 0x2d7c277854e855f)) (q (w 0xa3c108847912f6 0x166c469889d0aa2 0xa3c1158b1485af 0x166c469889d08f2) (w 0x1546147880486a7 0xb5c572810506a5 0x2d2c05142d78176 0x7cc0038841001a))) (q (q (w 0x234c44e84790b36 0x3d42e543538b36 0x234c44e86ef08f2 0xd4c2218ae50b36) (w 0x19043a342d785ae 0x1c005800d09de 0x11e44e5897b16be 0x2d021a9c8d3090e)) (q (w 0x1dbc0fc83530a9a 0x1b9a16bc2d7116a 0xce21a9c5bb07b6 0xb5a19cc59b13da) (w 0x234c03542d78906 0x9bc06180e105ae 0x82403089fc80d7 0x694051813d0012)))) (q (q (q (w 0x1aa0d2c0f507d6 0x30c08d80e10906 0x30e05d861480d7 0x2b32070c0910145) (w 0x9ac3c3411b92fe 0x1e1a137c08100d6 0x15443d142d78102 0x68413485e70e9e)) (q (w 0x2043ea859b0b92 0x68613782d700d6 0x9be3de82630f0d 0x206040806b0342) (w 0x236c0e085851549 0x686282852f147e 0xce20e0c59b1459 0x17a42f385350b0e))) (q (q (w 0x1dec16bc59b0c0a 0xce60358081088a 0x179c51985870f65 0x28611d80a10bd2) (w 0x8ee03585fd0671 0xba42e183791109 0x166c22282eb04da 0xce603580810476)) (q (w 0x7c1bcc3cf0109 0x15745198023027a 0x107c1ef8ae3090a 0x282011c2af084e) (w 0x22d401140a18b36 0xbac19c815f0142 0x166c17485c30476 0x14440358081088a)))))) (q (q (q (q (q (w 0x11142cd82e90b86 0x22ca011c06b0102 0x2862828a3f0afe 0x166c19a81e90e89) (w 0x23b4005830c82bf 0x1ecc1e681a70b0e 0x8a0afc33502be 0x8e03580810142)) (q (w 0x16ac0e0857d04d9 0x8dc222857f0b06 0x1ac040859b0046 0x82403083788143) (w 0x3d41f5813d034a 0x121423d800c834b 0x3d40518071034a 0x2ac453081c715ca))) (q (q (w 0x160c2f385e3152e 0x9a413588b30afe 0x11142cd80a10a2a 0x1c6011806b0102) (w 0x1c43b285830a15 0x8e03580810046 0x1ae01180650f05 0x1c643480bb0861)) (q (w 0x13bc2dd80818db6 0x1f4456f881f0686 0x28601180650bf6 0x1ac050825f0f71) (w 0x8c03285fb0fa2 0xb74421874a8143 0x1af425e854112fa 0x8c03285bb0db6)))) (q (q (q (w 0x273a07ac34309de 0x3d40d2c81f09fa 0x2842ba825f0f72 0x8c2fd87d100d6) (w 0x112c45840a180ca 0x28441184290a22 0x8c403881d1036 0x1d2a050c06b00ca)) (q (w 0x2b4c24382c90c5e 0x11e451240f5903e 0x17242f185350383 0xc6c1b441e98906) (w 0x75c2a183bd0722 0x129425e89a50732 0x1af434381a50686 0x19b436d86e510d2))) (q (q (w 0x17fc37e86fb0b76 0x8c3f385d505d6 0x269a0d2c4ef00ca 0x1d2c06087290ae2) (w 0x3d40118065090e 0x1b9c36d866710d2 0x1940d287d10b76 0x3d627784950046)) (q (w 0x11e42b183e71449 0x150409385370402 0x16ec36d86bd097a 0x13bc0b88483103e) (w 0x8c03280f50f72 0x2074403882300d6 0x3d605080650046 0x270a0b8c4870e95))))) (q (q (q (q (w 0x138c4368869067a 0x258406b81630c56 0x22d43b741a58176 0x8c2c881e88477) (w 0x28605080f500ca 0x238207ac5990341 0x224c10385c90a12 0x12ac2ea85fb0fa2)) (q (w 0x9ac41141a18b32 0x1c9c05041a18342 0xabe05d82c48143 0x66c28180290dc5) (w 0xbf408280d70096 0xcf416481630b66 0x2ec0408acd0492 0x1b9c3338633089a))) (q (q (w 0x207c10884e90b76 0x81c5ac879f0f72 0x208c132825f0a26 0x207403580a10852) (w 0x1ac13580650046 0x8c032881b0342 0x19540d1402980d6 0x7941bd81e30336)) (q (w 0x28a44be85650e96 0xac44918b270a9a 0x1cb410885a5051e 0x1ee405d88b10926) (w 0x227c134879f04c6 0x17ec41180a106be 0x206c03580290fa2 0x17242f3802300ca)))) (q (q (q (w 0xa43e885fb11ba 0xa601180651036 0x7020d0c5351449 0x144c103873b060e) (w 0x120c406874a8347 0x1d2a0e0c621021e 0x248c243872d0212 0x1cec2f4854d03e2)) (q (w 0x144c0e085351426 0xa403581a30fa2 0x42601180650142 0x17a45a58b2f0e59) (w 0x1d2c23c8a250a6a 0x4243dc84870906 0x426014802300ca 0x151423c8a131449))) (q (q (w 0x237c0f441a38906 0x68c40f84e90212 0x1ac01480a10a26 0x4260118065103a) (w 0x208c28a84491161 0x28401180650212 0x8e393806b0052 0x147a014c11d0991)) (q (w 0x12f4425406b817e 0x75c36540a18a32 0x28425e89a50c92 0x2fe1a180808143) (w 0x42628683290701 0x10c20d1c05100cd 0x70643488f3099a 0x78e3ec84e90fad))))))) (q (q (q (q (q (q (w 0x7a63eb84ef0f9d 0xac63d384ed0f39 0x16342c0818304ad 0x326064830e858b) (w 0x57218dcb470ef5 0xfc1be40218042 0x1fc40404339870e 0xf741f2800686f3)) (q (w 0xdb6029836c86f7 0x8ba1ccc3ff1345 0x35a117c343123e 0x25e21e6c0b5020e) (w 0x1af411742d385a6 0x9140d5422f90d2 0x173c2e888bd09ba 0x15145218aef0b0a))) (q (q (w 0x11fc41c424585b2 0x50e0a18a9c879f 0x8da1edc2630f19 0x110455542378b2a) (w 0x1f6c12f878c884f 0x1f0c1ed88530bf6 0x12821e7c82d079e 0x244c20943db820a)) (q (w 0xeb61d68068897b 0x5ea215c42b0779 0x140e26f84dd0092 0x11d411886590bc1) (w 0x29b449744758546 0x145605989d48a1b 0x20a228cc0231031 0x43c381451f947e)))) (q (q (q (w 0x43438445518242 0x95a2a8c5510e86 0x1943d0455d8092 0x97c3c2457d8f3e) (w 0x11de01184770b57 0xc222d9c0650b55 0x2acc065834b1282 0x10dc498845f05ae)) (q (w 0x1e0c3c284770802 0x82065c02304b2 0xee42f484c70576 0x861f183250a76) (w 0x1e1421b847d02bd 0x964065878308ee 0x218c4ee40cb8046 0x32e12f80ca82bf))) (q (q (w 0x277216bc4d50951 0x16cc065434b862e 0x131e297882888bf 0x15c420a83111605) (w 0x98412f879089ab 0xbe617c85e88b67 0x17a420a85270c21 0x1b7414788c310c6)) (q (w 0x1e2418b85bb06ee 0x32c35687770f02 0x172e12f82590b66 0x1b9c18886190a45) (w 0x191c27385bb06ee 0x16642f4828f0576 0x172c12c85b30a5e 0x9643bb80cb04be))))) (q (q (q (q (w 0x11f40c640cb84be 0x11dc12c80210577 0x86065845f04be 0xd443c584a514fd) (w 0x15ec5534351867a 0xd444ae837f0b0e 0x2ac35e860d0c8a 0x12c02680510152)) (q (w 0x16ec44489d50db6 0x1df43c4831b0e0a 0x4ec01082bb07c6 0x11dc12082eb020a) (w 0x32c21e85b704be 0xaea010c5b308be 0x97c23b80210d4e 0x8622f80cb087a))) (q (q (w 0x1a9c29a82f90e75 0x11dc273847d031a 0x117c065843d04be 0x19451240218042) (w 0xf9c58a404d93f6 0x2a62ba889680a3 0x30e0b383490185 0x222065c14b0965)) (q (w 0x124570414b8276 0x13f4435404995ae 0xb400b83048577 0x34c06c84190826) (w 0xbc01884d285f3 0x1ee2018c76101ae 0x1e0a1a4c7bb00ca 0xd0c433435184c6)))) (q (q (q (w 0xf8e04880ce86ff 0x269a08dc2110235 0x18ac47a8869111a 0x2c521b2c3650c5a) (w 0x1e8221ec48d0912 0xd041b4445f8046 0xfec2094369877a 0x218c34e858888ef)) (q (w 0x297a23ec14d11ea 0x12043a344d392ce 0x148e2d1841c8903 0x216a2bdc5950839) (w 0xfc457345b38046 0x23d4483888a8b97 0x73c17845fd9186 0x1b9c33c84a50a42))) (q (q (w 0x7722ffc6db0d7a 0x17aa0eec4d10d82 0x1432268c3f709a6 0x18a420844d38546) (w 0x8ba286c8c310c6 0x35a117c053009e 0x13e0278167070a 0x235a06bc2cf0cbd)) (q (w 0x167c4f24605928a 0x185608e89d48c23 0x108a314c11115d1 0x15444444238b46) (w 0x108e20284228c5f 0xe0a322c67104d9 0x11d21c1c56b0ae2 0xe0e1c184d30ad2)))))) (q (q (q (q (q (w 0x24e01280930615 0x11d629885090acd 0x21a457886d30861 0x7b403d45698176) (w 0x7b601187ae80f7 0x8641b983ff1529 0x15ae282893686e7 0x94c2c782d70869)) (q (w 0xb04322424f849e 0x17242d288d9049e 0x100421d87af126e 0x2acc113424f8ad6) (w 0x93c5848489162a 0x169421d84010ad6 0x1e82113c7af0b92 0x6aa0f6c22703da))) (q (q (w 0x14d4448422783d6 0x7b42be85b9087a 0xc05141ed8f5e 0x1461ef8050849f) (w 0x94e17485111165 0x16a416bc593153d 0x71c11342e9887e 0x89e13e85670aca)) (q (w 0x6fa200c2db144d 0xbf20dfc5a51326 0x9ac3bb457d8552 0x16d412246458f5a) (w 0x191e1f28a44848b 0xcd4324c531160d 0x1ee1e8807a8c9b 0xf4656b804906b5)))) (q (q (q (w 0x1eba158c2b10ff2 0xcc51a46518bee 0x19664d587668067 0x104232fc5fb0f59) (w 0x144c55d436186c2 0x144c55644118eee 0x11fc3d1466187de 0x2612336c45f0cd7)) (q (w 0x10f41f285350822 0x17540f687ad08be 0x82c51144118cda 0x10a422f8900887b) (w 0x16c1a781088cdb 0x101404c84248213 0x6a2212c59f0652 0x2412741a98416))) (q (q (w 0x19ee0918aa8849f 0x253a039c073010d 0x7ee0fd82030552 0x1ad430c89131255) (w 0x1f92101c6af1186 0x13dc1d3469d850a 0xeec21543a7894e 0x9f40de87e48777)) (q (w 0x28626580a0837b 0x9f62da835509c1 0x95a10fc255043d 0x16d40ba898903d6) (w 0x34370835a83d7 0x129c3b183c904ab 0x102c20480090b42 0x13de1a6800c8857))))) (q (q (q (q (w 0x131426083b3066e 0x129c2da80950472 0x10142c380050b42 0x137a04ac40b0812) (w 0x16d404a82510856 0x31c12a4095894e 0x1d8c26f82570792 0x163c14385d30012)) (q (w 0x16d4253821b012a 0xecc27b40c78b42 0x8f446084c50982 0x174c063821f0136) (w 0x16d404a858f0512 0x2562d0821b094e 0x129c0ba8a4b0355 0x25a2063c0950b42))) (q (q (w 0x2440f581ab047a 0x129c04a85a10436 0x13040e3823e82eb 0x27a40f5c5a102b2) (w 0x16d404a80c702ea 0x267a04ac21b094e 0xe5c11f81ab081a 0x13041ad88c10a66)) (q (w 0x1684001815b065a 0x5d62fc8826818f 0x26240bc80c70615 0x129c2da84df09ba) (w 0x31e2a280950436 0x9c460827d0611 0x129c0ac81eb098a 0x9e04a85a10436)))) (q (q (q (w 0x56626289510611 0x13740bc830b02b6 0x2542d084a709be 0x31e2a285b5018e) (w 0x56c0bcc30b080d 0x16d4253809502b2 0xd6427041598b42 0x16d420341eb8b6a)) (q (w 0x2444292421f894e 0x56c2628333000e 0x86c2da80270616 0x7ac0ac80950b42) (w 0x31c10f8357094e 0x1744272402789e2 0x31e0328784812b 0x44c3a741598f06))) (q (q (w 0xcd425f41138e22 0x7ae1fb84d282b7 0x20c20adc59f02b5 0xee210dc82300ca) (w 0x17e441e41c38386 0x16142e88706843f 0x2ec145824a8473 0x164454e423d87ee)) (q (w 0x6e60dc83ac847f 0x15ea128c4430d31 0x141c3234255888a 0xa1e2bf82ba84fb) (w 0x252113c1bd044d 0xc5c28640958b0a 0x7ee09a81fa8513 0xc2027c0b7009d)))))))) (q (q (q (q (q (q (q (w 0x13b4428403189d2 0x13a4424428b902e 0xfac4ed42bb90a2 0x146c3d487c28667) (w 0x1be421743978a3a 0xd427383f701aa 0x2b5a1d6c6a30c5a 0xee63d88a5f067a)) (q (w 0xee42fb8a190f89 0x1a7c34a863310d2 0x9c1fb8065082a 0x9e1328a0f0622) (w 0x139c4ed818115c1 0x2c520c0c3eb006a 0xcf40b181f30506 0x2b5c5708a7d08f2))) (q (q (w 0x129c01a84e7119e 0x9e0c08895004e 0x60629881c31129 0x174c15480e505a5) (w 0x70e192864881cb 0x2c003830b15ad 0x139c53e8283801a 0x602169c4a7006a)) (q (w 0xb4c19281c30b42 0x9e23c802707d6 0x177417e810512e5 0x99439088ad051e) (w 0x81c2b3853310c2 0xd427383f70e3e 0x2ec35080bb07d6 0x22540c7827c8387)))) (q (q (q (w 0x11e42418b0b031f 0x1e5a169c0650f26 0x1aa42fb861911ae 0xcf459183f714be) (w 0x139c10381910702 0x5540a38325006a 0x17743014191912a 0x99458a88ad075a)) (q (w 0x2c4e580bb0612 0xc1c0f9800d000e 0x139c13e847907ee 0xb4c2fb83eb006a) (w 0x17dc24189ca875b 0xb4c0c8820708f2 0xaba0c8c3ad07d6 0x1c1439e83ad821a))) (q (q (w 0x7f4102820b01c6 0x8443bb82b505fa 0x2abc12582490592 0x38e09c80bb099a) (w 0xac311810d00ad 0x121c51c867f0e7a 0xc4400b83810642 0x104c20a804b08e6)) (q (w 0x139c214896b12ee 0x12ac1f5835f006a 0x1aa431982d3004e 0xfdc21786a31186) (w 0xd40e180e30176 0x9c3c585f70ef6 0x15e0c8877905a6 0x8040dd88950319))))) (q (q (q (q (w 0x14cc48c8a5d0a96 0x62c57d40e387d6 0x6ac06783810442 0x340038a390612) (w 0x63c24184870f9a 0x187c27380e307d6 0x9642fb877a819f 0x33c0c683250302)) (q (w 0x10a4071848305be 0x11e401383eb09ce 0x9e01a805705a6 0xd427380650de5) (w 0x133c17e4057804e 0x1e9a071c139019f 0x38c39a838304ca 0x19415d853910c2))) (q (q (w 0x1a6c10385670a4e 0xfac01a84e7004e 0x38c23c8b0e81c7 0x994375405780ae) (w 0x149c03282bb0706 0x9c34d82070ace 0x38e01a83eb09ce 0x22b4557884d048d)) (q (w 0x27ac3d280bb0422 0x1ccc09c825f04ca 0x81c02b84e901c6 0x15e01380350d36) (w 0xaec02b85f703c5 0x9e0138065006a 0x17dc4ed8a430ef5 0x24fa02bc4e70f26)))) (q (q (q (w 0x290c4ed40e39216 0xd42738abc831f 0x21da0c8c02707d6 0x8e457782df0782) (w 0x198448c84870aa2 0x19402b81910a8a 0x9c1f5803509ce 0x13640ef84de804f)) (q (w 0x25ea02bc5ad0b0a 0xf9c5af828309de 0x151423c891907be 0x11e4003419189ce) (w 0x159c1ef83e7066e 0x1dfc10085330b8e 0x64627381911492 0x11d410385f70fb1))) (q (q (w 0x6ee4288b0f07ce 0x11d410385f70f9d 0x13b440b8b5f07ce 0x6ec0138065006a) (w 0x19401a8a490efe 0x17dc0f441bb804e 0xf443fe89471486 0x120c23c81bb0a8a)) (q (w 0x64427380650852 0x9e2078035004e 0x16002800900c5 0x1f7c3e880270fa5) (w 0x6ee04c87f28323 0x20aa0e1c29b1501 0x8c3c941df8046 0x7f6531875883d3)))))) (q (q (q (q (q (w 0x1f12102c26b0fc1 0x28aa11cc7c914c6 0x8e43d74283888a 0x9ac13482630fc2) (w 0x135c1e842398f26 0xc86201876485a7 0x216a19bc1230e31 0x1e4a1dcc239004e)) (q (w 0x2ec1e4c7c904be 0xee441f89f510ee 0x122c585440790b6 0xaa42a6886f0817) (w 0xb74504820b0922 0x1f84091871909ce 0x1d6408e8739024a 0xee441f84070222))) (q (q (w 0x21d2203c85b006a 0x103610387f51626 0x6fa209c8f511ad 0x11640be41bf8a8a) (w 0x34441f441589b6 0x8143c984070772 0x2b5a068c793080e 0x784106420586ea)) (q (w 0x7241db853e841b 0xede2d78b048393 0x255a1dcc45f0ca1 0x21a44e14407821e) (w 0xcc420f442b90da 0xa0e2ca82828663 0x65c59044598a22 0x142c1f587ed0676)))) (q (q (q (w 0x144426587f10892 0x245a0cbc33d08b2 0x50c2a28b110936 0x144419e81970f4e) (w 0x101c4b541978b4a 0x19143cb8795032e 0x98c22c879f0b72 0x11fc3d041978eee)) (q (w 0x7b20cbc1970677 0x1e5c0cb87a30bf2 0x24920cbc5b90c8a 0x197a0f6c1ab09b2) (w 0x1eb41dc866b032e 0x9c19d43b9832e 0x101e1dc87968677 0xee63bb83b91661))) (q (q (w 0x1e8439f87f1111d 0xeda22cc47f090e 0x19b43d643b78b32 0xaaa22fc7a3032e) (w 0x1fe439f82ab8166 0x1ebc20883b7091e 0x65c3d687950bea 0x117c3d087a30772)) (q (w 0x65c3d687a3130a 0x81c27e89da876f 0x117e23f83b68823 0xde61dc83790f29) (w 0x1e82255c483076d 0xee43ca845f0c42 0x9c2260c1970f5a 0xde423c80510822))))) (q (q (q (q (w 0x16ec260810515ca 0x1e840cb87ad076e 0x1461dc840708be 0x9c60cb82b10f59) (w 0xc8c3758a3d0f69 0x110c23c8b15014e 0x144273827107d6 0x101c22f83b70956)) (q (w 0x1e7a028c1970f5a 0x1eb41db80510676 0xf9c23a4051832e 0x15408689d6832f) (w 0xac623c89fa84e3 0x110c2508ae30762 0x26dc3a6433b910a 0x11621bcc2c905ba))) (q (q (w 0x2654455828f0bd6 0x11e430c8869009a 0x16ec22786e70db6 0xd4a1dbc5b9081e) (w 0x22ac44e8051051e 0x1eec1db88190b36 0x1e121dbc4830042 0xee641589cf09fa)) (q (w 0xede1dc84cb076d 0x8442a788610c2d 0x144c103805110e6 0xedc1f5878504ca) (w 0x19621dbc0210f76 0x20a43c288090c3e 0xee41db84e909da 0x1724274851e876f)))) (q (q (q (w 0x1442ff813e880f 0x17a4018859d051e 0x1d3429a810f0bc6 0x120c23c8487009a) (w 0x1af43938829094a 0x1b9c36d86330c32 0x1fac416833b0b76 0x1282018c4070b92)) (q (w 0x27ec1f388d3089e 0xc42dc848308f2 0x17a40de85628063 0x27ec1f3813f8a6a) (w 0x2b4c23c85450906 0xedc3e980311056 0xf9c20887848063 0xbf456a87ba8677))) (q (q (w 0x994103825f00a2 0x16ec37386190f0a 0x20a4274853910c2 0x186455c872e876f) (w 0x16ec17e86e70552 0x158c3dd854d0be2 0x994103825f00a2 0x20ac27483b70f0a)) (q (w 0x17dc3e983e70676 0xcee41480311066 0xcec158c4830561 0xe0c154872e8677) (w 0x2974430852705fa 0x81c30f87e300a2 0xe0e283878504ca 0xa3c333837905f9))))))) (q (q (q (q (q (q (w 0x8442dd854f0dce 0x81c415805109da 0x1d321bcc40d04ca 0xde43c243b7890e) (w 0x8721bcc3831012 0x290c56b8049132e 0x13c4281421d8a8a 0xe0e2d68545094e)) (q (w 0xde4227c5ab0f75 0xa9e153805086f3 0xc8440484ed0a9d 0x1eec10889fb051e) (w 0x97c028819705fa 0x152c3c28265040e 0x87441583791032 0x1ed42848784832f))) (q (q (w 0x65c23c848313f6 0x13b4138870e832f 0x20ac2b3880907e2 0x1e1420685090fc6) (w 0x1d344f985330166 0xb7416a88610f76 0x1f4c19d819705b2 0xc601888330bee)) (q (w 0xb6c43089ab140d 0x13a42638560832f 0x26ac2a6854f09ce 0x1eec17e8211051e) (w 0x99412f820700a2 0x65c569882b0f0a 0x17ec2fa87d31066 0xee2018c031104e)))) (q (q (q (w 0x2cc08289d5080e 0x1eec01881330e9a 0xd4c3dd40218042 0x20ac147812709d2) (w 0x2d4c56f889d0a9a 0x20a4028859b0f1e 0x22720cbc8ab0e4e 0xc86455805115aa)) (q (w 0x144c19dc44d1479 0xd2c4ee88090622 0xde640c84cb0f0a 0x155c1bc8ad31055) (w 0x149c29b88610be6 0xc842ba8aeb0bd2 0x1b9c36e861910c6 0x20a42e485b90b76))) (q (q (w 0x273c41543218e4e 0x1eec19084e709d2 0x1c9c41481970b56 0x13ec0c740218042) (w 0x994028419787d6 0x1e1447a8ab904cb 0x1cbc08280d30c5a 0x4cc3a680b30272)) (q (w 0x20cc01885f5104e 0xfac10741338042 0x4ce099844e841f 0x120c4fd849f027d) (w 0x4fe56984790a8a 0x248c3c282090279 0x6f44be84870a9a 0xc429a85e90152))))) (q (q (q (q (w 0x17ec41385f71066 0x8c2190c1330fa6 0xde610882991192 0x17ec41383210561) (w 0x19da190c1330fa6 0x22a414782f10dbe 0x4fc4158407020a 0x121c3a682cb0062)) (q (w 0x17dc41985fb104e 0xd2a1dcc1330fa6 0x20240e8c5bb03a2 0x178c2a685271682) (w 0x1c9c41485c90476 0xc409f882b080e 0x167419085fb104e 0x4cc3e985f71066))) (q (q (w 0xcc05e860c889b 0x18fc3058217048e 0x6b400c814f0c7a 0x218c35e84b30962) (w 0x1b9c36e86db0cce 0x149c0e685bb094a 0x113440c88850476 0x1c9c41487eb105a)) (q (w 0xc409f882b080e 0x209c243874d0596 0x1f4c2fb88330bf6 0x1e1402883b90266) (w 0x49c2a68b38817b 0x167445a80bd0f76 0x17dc41985c900a2 0x27ea05ec1330fa6)))) (q (q (q (w 0x120c2e4847914f6 0x20ac2038376824f 0x17dc4198031027e 0x4cc3e985fb104e) (w 0x9d2018c819017a 0xc5c018413f8452 0x20cc39388291012 0x206409987d30bee)) (q (w 0xc4590813e8063 0x27ec29a85e9051e 0x120c093859b08f2 0x17ec41385f71066) (w 0xc842dc81330fa6 0xadc0284031817a 0x26e04d89ee817b 0x2c92093c46d1049))) (q (q (w 0x2022099c2a903f6 0x12344df413f8046 0x167c32689ca829f 0x20cc0688824835b) (w 0x9d613380508477 0x1de215bc0bb0859 0x984135878510ba 0x25f42ac81408643)) (q (w 0x8ec2d282c115d6 0x50613587830642 0x502160c0230f91 0x26620a0c50f15ba) (w 0x23d443685eb0542 0xfec18f862d0c56 0x26c406982cf059a 0x44405989c512e6)))))) (q (q (q (q (q (w 0x1cf2190c46b0422 0x1e4c1dcc321091e 0x1de43c187890f16 0xb5c2bc80450f1a) (w 0x110421389370b86 0x98418081410b52 0x1e0413a850f04d6 0x24dc3c2414184d6)) (q (w 0x23543c342d78f06 0x11243c3440784d6 0x1e02203c26b080e 0x504203844d84d6) (w 0x101e2878adc8283 0x2432063c427018d 0x31c28c823705ee 0x1e0a063c591084e))) (q (q (w 0x1e1c3c2877910ba 0x170c220823b05ef 0x164c28782370a16 0x113406385a504c2) (w 0x123c3a7444f8282 0x1e0c3c683b888b3 0x11fc3c343b98f26 0x1c7a1dcc3b908bf)) (q (w 0xfdc17b84d30272 0x1de410887830f0a 0x1e2c2bc804485ef 0x16a422083b90b86) (w 0x1de43c4879305ee 0x1134063850f0602 0x9ea022c44f0282 0x34c3ee862d0ae2)))) (q (q (q (w 0x2b741308044818f 0x9d4135844d0a1e 0x5061a7837c808b 0x6ac43084d90519) (w 0x3ce079828c84f7 0x2bda146c25900a1 0x9c3c14215842a 0xd3e12f878505ef)) (q (w 0x29c1ae437d88fe 0xe341be84431596 0xdf623f800307d6 0xdf423c8483000d) (w 0x27ec0138a2486fb 0x6321c6c4790906 0x340cb8309041e 0x110c23c84830016))) (q (q (w 0x83e23f837d071a 0x3821c6c44303b1 0x38656d838d04b2 0xd3a0a5c20b0295) (w 0x79c4b740e181c2 0x29c57d825102fa 0x93c111840504be 0xe3416c82590146)) (q (w 0x11fc070834f15b6 0x1e02070c37d041e 0x1cb2070c0e104be 0x820f3c46b08e2) (w 0x8c41340218046 0xe9c1438a3e841f 0x7b645781ec8447 0x26b2128c239107d))))) (q (q (q (q (w 0x194397425982de 0x110445b42878e5a 0x20fc2c885b91016 0x15142c28aee869f) (w 0x18b43ba437d828a 0x1e143c487810f56 0x5643bd82390536 0x169c459891b06a2)) (q (w 0x13e4137825d00a2 0x50a1a8c26304c2 0x11fc13783510892 0x70c11c435184de) (w 0x1eec1a487410782 0x1ec40a1843f090e 0x13e445980511266 0x70e1a885a704de))) (q (q (w 0xd440e182690ef1 0x70c49989388387 0x1eea160c2c10693 0x21ba1a8c2c10912) (w 0x138c0f983a7830a 0x1de42a2848d0866 0x1f2411f82c10f76 0x7ce1a884f90692)) (q (w 0x7ca160c3a709c5 0x17e444d434984c6 0xe9e2fc877a86a3 0x7cc1a483670f25) (w 0x4fc40b436789f2 0xd241d381c2827f 0x70e0f9836704c2 0x7ce2a3835709c5)))) (q (q (q (w 0xd26032885d01a1 0x4b21abc26900a1 0x46c2f5865d05de 0xbbe2cb8a9c825b) (w 0x2a721b3c16f0841 0x16544dc43a78876 0x82443788c48773 0x113638485010a8a)) (q (w 0x6fc104811f128d 0x113401182d30a8a 0x14040e182410e12 0xe4c0df444d8852) (w 0x14040e1826900a2 0x19ec1c9c62b10da 0x70c05d87cf089a 0xd7c1a4889a889b))) (q (q (w 0x11360e185b9089a 0x2b3412488d10461 0x84405d86650cba 0x11362268142889f) (w 0x184a198c331000d 0x11340e180bb0726 0x964491439384d6 0x172445885e70866)) (q (w 0x14212cc5910a02 0x26444ce42ef85de 0x246458d81fe889b 0xc5c3c141ff927e) (w 0x2ec51744758f02 0x12ae003830c893f 0x12c63e880650fa5 0xdf2260c16314dd))))))))) (q (q (q (q (q (q (q (q (w 0x9a43c144c78592 0x72404144d380a2 0x276c2af8919041a 0xd6c24d849d0086) (w 0xf1c2a2844b073a 0x11241ba81fe8107 0x92c0b184e30106 0xdf442f86a90cce)) (q (w 0x13e4263891b0a8a 0x70c05d84290baa 0x134c028826905de 0x1f5421f87d28107) (w 0x1e1421f878683ff 0x9a41778083041b 0x8c106408380a2 0x144134808304a2))) (q (q (w 0x9a43c3408385de 0xbbc041844500a2 0x6fa041c05104ce 0x9da106c08309f2) (w 0x17e43c9424b8176 0x12340c68a1b04d3 0x49412587850912 0x83416480510ef6)) (q (w 0x20c0e1827506ae 0x92e00584aa841b 0x9d43bd85f903d1 0x1cf20f4c7850106) (w 0x11b4263848f138a 0x7a421d871f0f06 0x8344af82ef0386 0x20e1ab808304ea)))) (q (q (q (w 0x7a6223843b027d 0x83611d8441102d 0x8361068447102d 0x10cc24482c116bd) (w 0x151427c8441091a 0x89c1ba876884ef 0x4fc2e4889d150a 0x13e40df826d04ee)) (q (w 0x70c12085a7008a 0x20c11485910baa 0x4fc2248826844f 0xd3a09fc0230baa) (w 0x132c113813f087e 0x1143e9413f8baa 0xa1c1b3894c844f 0xa3c0ff888d03ee))) (q (q (w 0x1eac280826b1602 0x209c222881902b2 0x20a409f85910b4e 0x230c47a80830046) (w 0x7fe2c88ade83ef 0x1e142808a85037d 0x1cbc249849f05ce 0x209c2e485910386)) (q (w 0x8c0ff87d3088a 0xf1c0b042778106 0x79427c8a6f04da 0x1e3c2a9897d03c2) (w 0x9042d38277105e 0x8a409f835f0386 0x5860ff85c90106 0x121c3a6849f0a79))))) (q (q (q (q (w 0x112c24a81f70c5a 0x70c0ff87d302c2 0x586011813f06be 0x112c441853b0561) (w 0x8c0b0813f06be 0x1114279882683c3 0x586011816103c2 0x162207ac22301e9)) (q (w 0x14e02980d90cae 0x9ac3ea8a6308b1 0x58421f81c30f0e 0x96438d41e18106) (w 0x2cc532848f0e7a 0x18b432e86131206 0x7840b087ab0bd6 0x4fc18b81c30106))) (q (q (w 0x7de2e4859111d2 0x240c53282590e49 0x2cdc2f5877b0cba 0xc5c0fb8a8b051e) (w 0x20c0b0813f0386 0x2cc163413f83c2 0x123c14787510bd6 0x172456f85e70fae)) (q (w 0x70c04181e1027e 0x3d60b080f50b22 0x3d444184890341 0x8fc0b0843b091a) (w 0x74c017816a81eb 0x199c319887f01aa 0x25b415082950d52 0x2ec1fb84d1085e)))) (q (q (q (w 0x84441388391036 0x209c2fc8226805f 0x17ac2b48654827f 0x1e0c268878482c3) (w 0x78615b81c28343 0x17ac0a4829502d5 0x186456681d30466 0x132c0f086a90cce)) (q (w 0x3d40a1820d0422 0x5ae0e1808306be 0x21740e9c3930f05 0x111c22484cb005e) (w 0x3d40a1820d0882 0xbe0e1808306be 0x7840b583970d45 0x70c120802f006e))) (q (q (w 0x4fa017c0830452 0x50c10684410892 0x206a09fc35f01ea 0xbc121416b83a6) (w 0x20c108813f0176 0xfdc0b5402f8386 0x111c224802f027e 0x11240b5402f8286)) (q (w 0x1f520b5c143088e 0x129c0b0829b04d6 0x5ac42e8787106a 0x112427f81c30b4e) (w 0xd7c07a8143041a 0xbe09f802f0106 0x6e402a80450f9d 0x189406f85e10bf2)))))) (q (q (q (q (q (w 0x4c00086010c6a 0x3bc05980ad016e 0x1bdc06c80d3121e 0x197430c86310c72) (w 0xc0455a82a308e2 0xbc0e182110482 0xe9a000c11d0106 0x298c4ec40ad8b2a)) (q (w 0x70c04180f5016f 0x1e4c13580f50fc2 0xb0407640df81ea 0x1514219848d0912) (w 0x1dec2808143028a 0x26c209fc0df0bf2 0x5863c1847508d6 0xdf20b5c26b0f11))) (q (q (w 0x2a6439e41b985ba 0x11ac18b826b0372 0x37e0b580df0386 0x2b406f826b0f05) (w 0x37e09f891b008a 0x206a09fc26b08bd 0x10fc0a140ad815a 0x248421984c082d7)) (q (w 0x14043318143098e 0x202c0e187870f56 0x20c14d8835005e 0x1f5405680f504a2) (w 0x37c48d813f02d6 0x37e1358784815b 0xfc44ed413f815a 0x1c3c3c285010412)))) (q (q (q (w 0x17ac32e86310312 0xa6c01788090386 0x20cc041813f0fa6 0x1f4a09fc0f5015a) (w 0x20cc2fc816b81be 0x2b409f882701ea 0xa8c083822a815b 0x626396874b027f)) (q (w 0x94405683930f25 0x3ec38f41b981ea 0xf0c07681c908ba 0xbd42b2886f0ac2) (w 0x6fc1368a0305e6 0xe4c16981450a8a 0x8a412085a70002 0xbc07a81c30106))) (q (q (w 0x13e405681b90852 0x251c15f811e8003 0x90413581850582 0x10a4169800101ea) (w 0xcf45378545005e 0x2b3433289270862 0x2ec041837d0592 0x627c80ad0386)) (q (w 0xf0c1f981c90081 0x159443785610936 0x9b40bd8a4305ea 0xcf453781e50002) (w 0x2b3433289270862 0x50c2a2837d0592 0x20c114824105a6 0x2ec214802f01ea))))) (q (q (q (q (w 0x627c80ad0386 0x1dea017c0b51025 0x121c130873d021e 0x10bc354863301a6) (w 0x1e2c1a183f7005e 0xf64382402f8002 0xbf438f81350bba 0x18cc14782a30d6a)) (q (w 0x1e4c06982c90456 0x14408888d310e2 0x99c39e8787031a 0x123c23f8489091a) (w 0x1062d2855b008a 0x183c1c58a5906d1 0x17142b9821507fa 0x2b341648aed0b0e))) (q (q (w 0x1df413380510422 0x1e2c06185950f1a 0xc541b685c10002 0x199c43186850d86) (w 0x150435486a30d4a 0xd0c3c98a570862 0x139c02087850046 0x14143c484a5008a)) (q (w 0x1065a280010f16 0x193a041c2b500a1 0xb341fd860d0542 0x8ac4d88019059e) (w 0x31c43887dd009e 0x123c39e80b30222 0x1e2c3c6877d08d6 0x14410880450002)))) (q (q (q (w 0x2b621482d704ce 0xed4061c4890319 0x3d62d2848d15d6 0x3d43c980ad1689) (w 0x2cc0208160815b 0x141413087890ef2 0x1141af8111015a 0x11fc3c380f50f26)) (q (w 0x1e6a056c48f0e7a 0x11d418c865d0c16 0x25b41898a8f02ca 0xfdc06882950542) (w 0x1e343c181590342 0xd0c05d821106be 0x1e449d40f58f0a 0x15340f78aed00ea))) (q (q (w 0xb240b1843d0552 0x2ec1088acd0492 0x19ec38282750416 0x10c435486670c66) (w 0x114000878b0686 0x1d63c387850176 0x1c7c03cc11d05c1 0x1e2c1a1878700ea)) (q (w 0x1e1405d80450002 0x3d402088b280eb 0x1142d280010f16 0x9d403a87850176) (w 0x632020c0ad168a 0xc6c23d86c5090a 0xbea03ac2eb0e7a 0x1aea056c60d0c7e))))))) (q (q (q (q (q (q (w 0x239a07ac31f029a 0x8c3c285af15d6 0x1043c888590b92 0x1e440328858823f) (w 0x17d43c841438082 0xcc18241458082 0x11d4053878b077a 0x106424c856d095e)) (q (w 0x1af4358814d1256 0x1b9437a86671186 0x1e3437386dd0db6 0xe843c1821108da) (w 0x139c4e7869a82c3 0x12240c681610b76 0x1234575898f0f12 0x1cf408588ab00a2))) (q (q (w 0x5143c985c9091e 0x1e0c0a187850b5e 0x47e0208791023e 0x12340a1c5350185) (w 0x294c0ac82bd0bd2 0x4d410587f6828b 0x1c7c0a28858826b 0x47e08f80410f22)) (q (w 0x179401081430bd1 0x1e442fa879315d6 0x47c3bc85b10082 0x47e05a82708043) (w 0x1e1c21b87851026 0x8438280410f22 0x292410e86ac8287 0x3e41e6871e828b)))) (q (q (q (w 0xb740e380e70e7a 0x2b62073c86105aa 0x7c0738aef0aee 0x1401c80630036) (w 0x72404580870096 0x15140c781a909e2 0x4ec1f8802308f2 0x18cc3c081430416)) (q (w 0x1e140a285bb0dce 0x1e440108787086e 0x223c39e40058082 0x143c58343090e) (w 0x5142dd86db10d2 0x1043c884370f0a 0x163c080210f0e 0x7e01085cb0f0d))) (q (q (w 0x12841ef84790319 0x2cc13840398d8a 0x1e140a2811e80c7 0x1400f870500ea) (w 0x1e443c080210f0e 0x843c3847f0082 0x7e23f8784800b 0x21e3c18075804e)) (q (w 0x1e1c0208791000a 0x1dc404340058042 0x1d43c8408787d6 0x1d601087870082) (w 0xfd459787650d35 0x1e0c23f878504e6 0x4e4059871f00ea 0x1de404381050636))))) (q (q (q (q (w 0x141af819701c2 0x1e4417580210f0e 0x12b411940058082 0x1b9c30c856f0ada) (w 0x1e42010c6dd1186 0x1d6224844305ee 0x142043c4fb0665 0x2b0c39e409f813e)) (q (w 0x1e0c23f84870f0a 0x1694020877b046e 0xb2c21582d081cf 0x256c098873d01f3) (w 0x1043bd80bb06fe 0x43c581050686 0x1c7c09b895a823f 0x1cf405a836506fe))) (q (q (w 0x1de412e8051090e 0x1e0401c8105023e 0x1e14000878b01ce 0x286201cc0410ef6) (w 0xd0c52f86a90c66 0x1043bd881307ee 0x1e143c180010f16 0x39c017877881cf)) (q (w 0x1d422287810f06 0xbe23f87850072 0x17dc002c0050ef5 0x1e4c011801e8073) (w 0x7e01787910072 0x7c3c385fb0009 0x15343fd85f2800b 0x1e4429a8882805f)))) (q (q (q (w 0x12340614039800a 0x9a401c80230f0a 0x143c880410ef6 0x142002c01f0f0e) (w 0x8a4051401f8566 0x1062ce80508073 0x14203ac5a300a1 0x96c02840a38b42)) (q (w 0x39e15680508187 0x57208fc15500a1 0xb0c02841318452 0x50e45480508277) (w 0x14202ec05d00a1 0x8a41c441459156 0x29611480a482ab 0x1420acc32d00a1))) (q (q (w 0x108c028415d8a46 0x5ee114818082c3 0x1420c0c229049d 0x2724028409b8136) (w 0x616018883080a3 0x6364118001103d 0x14c42b383af0985 0x137c43780ec831f)) (q (w 0x2f605e87de8343 0x25920d4ca751041 0x2641c741b98046 0xcac18441bf94ea) (w 0x19603280d08387 0x1f7c27781ad0fad 0x230c25e40d18002 0x40412341c791ea)))))) (q (q (q (q (q (w 0x141c25f40ff81fe 0x20c2080c3250a62 0x6f42b040df81be 0x76c30d41bd92fa) (w 0xc1458041d383ae 0x37e01880de83af 0x1d2401c41db8fa6 0x107420f858b080a)) (q (w 0x78628383290b3e 0x40402d8ab70015 0x162c2018155061a 0x167c20e81a70376) (w 0x69e0f085070652 0x55418683dd0211 0x141c19484050496 0x2c1ee81408213))) (q (q (w 0x584186815c8283 0xce20aac329034e 0x1720a0c14107ca 0x55202ec1590b16) (w 0x69c02e83290282 0x17d43e4405d8a0e 0xca40d3815c82ab 0x1eea02ec05d0806)) (q (w 0xc20acc3c1093e 0x81402e415d8046 0x8c091870e82c3 0x70431541a7866e) (w 0x1d640ddc5150992 0x97c3e4848b0176 0x8c3f08b0b10a2 0xf741f280310bf6)))) (q (q (q (w 0x17d40d38161000a 0x58602e843907de 0x69e20284030495 0x18ac12f81c10f79) (w 0x43405a80d313aa 0x1f5441b82bf0e9e 0x1c441ba85f715ae 0x83c41f882707de)) (q (w 0x110c1f281610872 0x5843c341e180ba 0x5860f0805d0886 0x1f5413282790ca5) (w 0x1c441e5874e83c3 0x7840828119020e 0x104421c88270546 0xca4283820704ca))) (q (q (w 0x46602e84430faa 0xbf43de81050375 0xaa4072874f02b2 0x6ac08c87310916) (w 0x10442b288370a9a 0x17dc3ea820710c2 0x20fc41381610a0e 0x1742218439041e)) (q (w 0xc1a072c3290b8e 0x141c2fb87d5040e 0x110c21c820f107e 0x280c3ea411980ba) (w 0x5662a585f7060e 0x14c42fb8abb0fa9 0x141c07281191416 0x10e4107883f02c2))))) (q (q (q (q (w 0x95a072c05d0886 0xee1c0803d0076 0x157201ec2df0be5 0x3943c34047808e) (w 0xc2072c05d0886 0x17ca08cc05d0872 0x6ee2a585850b02 0x171c0f0c86113e9)) (q (w 0x8c0728329000a 0x7820ddc1bb0232 0x19bc13241e18046 0x153422e811104f6) (w 0x163401189f50be6 0x171c0f0848b093e 0x16042c280e5000a 0x22540dd80ed0652))) (q (q (w 0x23e402e84390232 0x22540dd80ed0916 0x3b607281190046 0x3b425c8abb13e9) (w 0x1407281610a0e 0x422076c1190046 0x7042dd41098806 0x235c32a88f50dba)) (q (w 0x17d44fa841110a2 0x8c07281610176 0x228c08f81470232 0x3b607680050a0e) (w 0x27d402e843902b9 0x1eec01181548233 0x3b4072805d0872 0x5562fa80e481db)))) (q (q (q (w 0x1c9c0aa84910815 0xb1404880c882ab 0x554080889502f6 0xb940b083290b3e) (w 0x28e41c040c981da 0x9400d84f502ab 0x141c19480c90006 0x9602e81610872)) (q (w 0xca429985cd0985 0xea064c1610a0e 0x10c1c0403b808e 0x7e40b6805b03de) (w 0x228c0d581310a9a 0xca401d858d0442 0xb7c2d881610a0e 0x95a021c0ed0192))) (q (q (w 0x64c0c183810126 0x58428383290262 0x3b406482df0b62 0x10e4012804307c6) (w 0x289c0be404780ba 0x95c51c83810316 0x11c45185850b1a 0x141c194804307c6)) (q (w 0x16c40b0805d0872 0x3b406482df004a 0x6e00d8154804b 0x141c19480250006) (w 0x960b0805d0872 0x32401284a703d9 0x106c07685070b3e 0x740aa402580ba)))))))) (q (q (q (q (q (q (w 0x69c084834d0006 0x2b1445181010b06 0xca42cf802513c6 0x58402e84390a0e) (w 0x741468118803b 0x1e4200ec0e501da 0x7402e844704ca 0x20f4207835f06a2)) (q (w 0x174223801d0886 0x103c1af8350804b 0x110c223801d107a 0x942d9404380ba) (w 0x10e4223801d1062 0x8c418402580ba 0x4741518278808f 0x20c402185b28127))) (q (q (w 0x17421c8447003a 0x1d5c07b81328087 0x1cdc02582fd0e2e 0x41409181110592) (w 0x9e408d802901aa 0x2ec11a865d0c62 0x2b344e680d28053 0x195432e886d0c62)) (q (w 0x8440148233051e 0x2b1412f87c70176 0x110c41e827d0212 0x740a384391062) (w 0x55c012805d088e 0x111c3c88043040e 0xb8a014c01d00ba 0xee2f985570076)))) (q (q (q (w 0xfbc105842500b1 0x47438b87570e6e 0x7441e81230222 0x16602e8443088e) (w 0x17cc57e854d0829 0xa8c13c87c710c2 0x24604c80910e6e 0x6e0c0801b0071)) (q (w 0x27440088610075 0x6e41880910036 0x6c2ab88610be5 0x13d447e843900b2) (w 0x16342c28aff10b6 0x228c4f184c30a66 0x9419485070052 0xd4400e805d088e))) (q (q (w 0x110c41e840f06be 0x111c00e8aff10b6 0x6e194802900ba 0x58c1c2403984be) (w 0x2743b9819b01a6 0x9e41518737084a 0xe43e380bb0422 0x20c40128043040e)) (q (w 0x7457f885b0872 0x228c4f1805d088e 0x6c19485070052 0x49402c87de8037) (w 0x110c00e883d0036 0x5a200dc05d088e 0x1354445401d806e 0x10641d182f8804b))))) (q (q (q (q (w 0x23dc01789228053 0x37a017c3e50a6a 0x9ac00240378046 0x145c1d581d68073) (w 0xc5c010814d12a6 0x8636e88631186 0x17a201bc47f006d 0x1201dc53515aa)) (q (w 0x8c0c2404384ca 0x94c3ef405986ae 0xeda02ec35f0962 0x174011809194c6) (w 0x8202cc059006e 0x186418b88d706d2 0x199c01986e50d0e 0x1af410884a50dce))) (q (q (w 0xc402c40218db6 0x2202019c0050046 0x30c0024059859a 0x266275834a80bb) (w 0x1ce2061ca1d0f71 0x1eea064c1e7024e 0x37e3de87b9004e 0x1d32072c3570009)) (q (w 0x19544368a310922 0x3b600282630f76 0x27ea07bc28f1515 0x14d43a680ed0916) (w 0x220c1088a630bd6 0x1413187bb06ae 0x1b72076c16b01ee 0x81c00240f7838e)))) (q (q (q (w 0x42608f80048203 0x1208cc5f50dd1 0x290c49e411b8a22 0x13c456b854507a2) (w 0xec42468a0a823f 0x122452187f50822 0x13bc43e4123800a 0x3041648001107a)) (q (w 0x48c41382dd0e9e 0x209a093c2d90f7a 0xcf45678163075a 0x21fc33289270862) (w 0x304164800504ca 0xb643de88270e9e 0x13ec4ed83ef0e22 0x202c521812305ba))) (q (q (w 0x10341c14123824e 0xb6c16c8123106a 0x276c1e18a0a8247 0x17cc2e78a4310de) (w 0x48e2a285ad0246 0x12060c0c111e5 0x48e091812789fa 0xa94119856f036d)) (q (w 0x218417e41318362 0x53629b86688267 0x12a40d383710355 0x166c56985350a9a) (w 0x494087874e82ab 0x576092860882af 0x1c42089c1170225 0x43c3ab4117824a)))))) (q (q (q (q (q (w 0x5a62cc819482c3 0x1b5a0b6c6710009 0x1a2c0aa84e90a2a 0x2bac4be88db1196) (w 0x1b3c24785af0e8e 0x47401c88010046 0x1b640a6800f10c2 0xe5456f85c914a6)) (q (w 0x1b2401b86e90b36 0x5562fd8800829b 0x1eca0bdc0230d91 0x1ba418681550876) (w 0xc240a686b31262 0x5360bd86cf0d92 0x1b5a0aac5130009 0x123c12f87470556))) (q (q (w 0x1ba42fd86b3000a 0x5a434584e908fe 0xc3c4f086d90612 0x1345af84271002) (w 0x1b241ca838f0736 0x97c0024169829a 0x123c21a80cd02f7 0xc2c2fd86b30b5e)) (q (w 0x1b241cd804d061a 0x5342298395071e 0x16e424a816906be 0xe6c23f804c819b) (w 0x1ba40a68395071e 0x1d1a0b4c6c9019a 0x98c36b8a63091e 0x1340b4870d000a)))) (q (q (q (w 0xe541c786c90736 0xe4359417d829a 0xe6c0b4870d02fa 0x5a60728395071e) (w 0x45a0bec02301d9 0x27419841178242 0x4861f8814a813b 0x1420a5c4430d4d)) (q (w 0xfa409a405180ea 0xf62d8803c80eb 0x1209ac4e90f31 0x142400241818402) (w 0x61613180048307 0x120c5c2090009 0x61c002419383f2 0x1860308004830f))) (q (q (w 0x1202dc05b0009 0x5bc00241958332 0x5ce0b9800482df 0x120a9c1530009) (w 0x66c002405f80be 0x5a40668800800b 0x5a623f86e8819b 0xe541cd804d019a)) (q (w 0x1360a686c9071e 0x132066c28d0d65 0x17dc026414d8bea 0x28c08484c48333) (w 0xe42fc86b28147 0x20020dbc04d0337 0x66c40041bb8bee 0x66e0b4804d0bea))))) (q (q (w 0x28a0ebc14d0dd1 0xc3c0bc40a38306 0x1b5c531848082f3 0x1ba401c81850d66) (w 0x49c0bc41b7836e 0x6dc0a6880082f3 0x121c3a3414d82d2 0x13bc444810d02d3)) (w 0x1074400859f0d16 0x1bb40d3805504aa 0x172c3628ae30d22 0x156184813915b6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(2,1044931881714614408),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(13,15369674953),(14,32039153918684608174850087),(15,106115557072948),(16,933438225492970897113157656629),(17,2072663),(18,841892323337252785723164499997),(19,123703179010133),(20,841883855432555732500457570336),(23,9335178536457564922013),(24,14362288214),(25,9335079445721493610551),(26,66527433515093),(27,16980385985),(28,2040001),(29,1387247787208794165),(30,137454926880940),(32,16980549684),(33,1581108),(34,16711688264),(35,139104865665144),(36,15504023687),(38,80273342496892),(39,3800358072196891148295),(40,972894631594532916),(41,3726571094802541314053),(42,557138307531862570129853300868),(43,9261337509272361509036),(44,11437373171306787676191),(45,13490004103),(46,1499188),(47,13490004101),(48,13490069641),(49,4464580480334823677969),(50,8322211925),(51,262474421489161483201370275844),(53,14647106643980540108804),(56,227054990180407),(57,62870636594538024132509831),(58,923344037020311688),(60,436896997308604438),(61,131402243891334),(64,207263780880439),(65,106115556941876),(67,127008694149296),(71,15384953880132746133523),(72,8301998650772918034485),(73,4612122915423690072093),(74,1130530513351966886),(76,13134568225872584286281),(77,9298118361792853803060),(78,8043753310768690602117),(79,117108525670452),(80,7261357684284088551168453196193858),(81,125909249589300),(82,116558702747701),(83,127007351972033),(84,16980566252),(86,762601289780502559914660511748),(87,5838733331),(91,9298127355243582119989),(92,47833655017479),(94,9335169497916523413556),(95,1697913690206576695),(96,1860034478551121951),(97,9298113876332685008950),(98,959367336615452819),(99,37782510914142569163390998),(100,1135023664799686749),(101,107598382910851810972770309),(102,6752165930199429939252),(103,70126110122245297188110493),(104,571994192466255506777087483968),(107,2068969206700267029874852973559812),(111,7896161326732369723446),(112,1013416031312355400),(113,9298230997419579539653),(114,2039860),(115,103916399468596),(118,139104932773974),(121,619027450555939875047811031189),(122,31435797993682744155455493),(123,1697907642758299701),(124,3210048756537197060118),(127,11437229051169432920091),(128,1581233),(132,15369281588),(137,1008893187613794337),(138,711654512695975969),(139,123154966519841),(140,8264798944243613671545),(141,2040041),(143,1040457422366900417),(144,1013416028762390664),(145,127008626974816),(147,1908967),(150,391848905736118325),(151,9187491964187369340992),(152,3969951893819681642986583746884071596648415260),(153,869298093988085920),(154,110629920908487532063866950),(157,139100905775156),(159,4611933745546032029718),(160,8560271153680745005191),(161,16980082740),(162,16980123700),(165,1013427027905683616),(166,968354193227153461),(167,136353871921272),(168,136902083084342),(169,15369347237),(170,1908937),(171,123155906043937),(172,609136625291018444396555083872),(173,71335183677961896652873934),(174,123155771826209),(175,15385071003415039746116),(176,1116979577060073505),(180,1013390189500858398),(181,136903559659584),(182,16711868629),(183,15503581351),(184,123709285892126),(185,15503515783),(186,1008923972664475713),(188,1108012511725142148),(189,1581239),(190,16980582614),(192,1450157),(193,1908965),(194,2039991),(195,11879637129),(196,524934334982823161543610769430),(197,1450129),(198,116556286443604),(199,1044961021390094500),(200,9150598488138068787264),(201,1450159),(202,1908873),(203,127008694149313),(204,657599221734514753),(205,118207298977924),(206,1806001728584532012),(208,609138438975003867262011965606),(209,2150190460839210870385625299820553),(210,589329584920166268654061879304),(211,117112150016204),(212,614083549339026091572433305720),(213,12483674284),(214,69823915673432424395046976),(216,307041168638452088749129244700),(218,37480722203628425615786021),(220,1116958684795822145),(221,9150242659781672149057),(222,9335160517663089557693),(223,65289853495513810769977478),(224,15237483539475651289110),(225,959377234770149510),(227,1878051627853119541),(228,138554371768461),(231,13208337187768912715823),(232,36573991008493446672064585),(233,4464612022574645682223),(234,1396146124410445839),(235,1008886589873487993),(236,972894631259349140),(237,14362001472),(238,2231322579063310801896093310566414),(239,139103657705574),(241,8486529200182671515712),(244,1121515618522071112),(245,4612077878327770497053),(249,1044962121573064870),(253,7121240437007643189388),(254,9297870650064822001717),(257,13023838211936069525533),(263,139103255052384),(269,1139547059529613432),(271,1117015861279785025),(277,270246217769025558),(278,227799103071384261606997467148),(279,8376892688969767052955846305038345),(284,138555177050236),(285,138552828133500),(286,3210116313280856645670),(290,127558852550839),(294,136354542321694),(296,138555176222816),(298,1121520016569286852),(311,136904230830134),(312,4464580480333212991505),(316,391846156621488160),(318,125907840344240),(321,136904768757973),(324,126034354072506568654004260),(325,9298194951023394496617),(326,12953509940),(331,1387164214929825837),(339,106115557081140),(340,106115557081245),(341,544992736026484767),(343,47832447107104),(349,9298194966416557285481),(351,13691510880),(368,47833453690902),(372,136904567431383),(374,391859901187940405),(383,80273342496835),(384,1491011),(385,1261048032200409105),(387,127557242003632),(388,108311694327940),(391,124804368744580),(393,3800421139085892550678),(394,107599010100150317097787465),(398,841831266974935055394060419076),(400,20771337624603474639971722296952266783),(410,1031444175731146949),(411,1134986279256858657),(412,8560262142083443753095),(413,41210915939701364537398862896816529604),(415,16779108542),(418,139101979730077),(420,53332153114679),(425,544992733543456821),(430,1035945575865442438),(432,6896593732291355463455466140115026),(433,1117002668415320073),(434,31133049917344037193621526),(436,886464203882927368394676707396),(437,127557309161648),(438,12101532542244949114885),(441,4501446954581060010003),(443,4464580486932766097461),(444,19647332212729983858376733),(445,119860794826885),(454,1013427027905683604),(456,188022327271443),(460,22951944211),(463,1139531116745236680),(476,136903627808964),(477,108211478896886720404004943),(478,13208337187768711651407),(480,100066162040855),(484,138551418126390),(487,7181353014),(488,1040457422366949576),(489,586846752337617685906125824068),(492,12986944727637813362705),(493,123709555343393),(502,70125999545369695016329352),(508,1531277205727518788),(512,137455463833775),(515,16711852233),(521,229251865813028),(523,227806659927749087301925576716),(528,9076843046387410395302),(531,139104932782281),(533,15237402456538739040278),(542,869299194304897169),(550,609136625549358438073316745351),(551,1059714456471250064457429590046),(554,31435023117833409923301384),(556,123159731503134),(563,3800484190580992712726),(571,186923151433747),(574,15385071003414905135109),(602,13134550211474074664996),(609,1062977070777794724),(615,8560316177031829520541),(616,3210116313280722427957),(620,16845750444),(625,1071984270166769830),(650,544992733207724063),(656,13208337187768711503919),(662,37480722203628425615786028),(671,1135037413527748780),(673,201218077605934),(679,544992733543440434),(693,136904567349461),(702,7121298993149788815517),(708,1387164214124494853),(729,136347764326487),(734,47833453879328),(735,1022440824767094985),(748,391846156487098399),(756,16980476092),(757,169328817659957),(766,15384967400829850394653),(767,933438225492970886117168898080),(768,1751936540138848260),(770,544992733207896100),(771,1787965337157812228),(774,1823994134176776196),(776,1031442526463623316),(778,544992736026271766),(780,3547445),(782,21763099804354644795244548),(787,1396146124410372127),(788,153938137899039),(791,544992734415683601),(792,3514649),(793,3547417),(795,2793757),(797,3547421),(800,544992735355478047),(801,8302007725043858710583),(805,1783483730447679532),(807,1819512527466643500),(819,3547447),(828,3547457),(829,1261061226876813329),(830,6715326459404184100896),(832,18791604246),(835,3514697),(836,544992736026746911),(837,1026900988382969956),(838,3800421139086295097376),(839,262470492037476332793191841836),(840,900800198816596040),(841,3088743),(843,1012738319093439253098075930628),(846,105015240130715),(853,954843394345042004),(856,3514721),(857,864771401797632064),(859,126034501659974905484714052),(860,3481957),(862,3383655),(867,106115489849489),(871,963850593599782998),(874,1860053722890649650),(875,819735405523927094),(876,1035908187637710950),(884,1008886589873487968),(886,657604719426961424),(888,3121473),(889,1135034664748851407),(901,270245118056071190),(902,1117012568181407864),(906,9298203973619302129836),(910,954875284611965093),(913,391846156487090205),(915,2072805),(916,11437373174605322534943),(917,8486529217774857560160),(925,1139538264174731440),(931,711649014467035166),(938,8560302678878136615108),(941,139101979811997),(942,13208413748962578186278),(943,13208413752811003355174),(949,1117003217701371920),(950,9150553451591300604024),(959,1035953272043544681),(986,1071984270032773325),(1012,136904768790744),(1015,1116971880478941217),(1022,9298185943824139755625),(1024,1116972980930379896),(1053,8301899612812734611484),(1058,153938138161183),(1062,869291495843684413),(1066,869283249305419806),(1070,563003285574426679),(1072,12953575596),(1073,3416421),(1075,391851652635869192),(1076,3383639),(1078,3383607),(1079,130857454641328),(1080,279253417023766550),(1085,3210116307782828728342),(1087,1396149973036736534),(1089,16980582636),(1091,3800443658184346378295),(1092,66527433064456),(1093,1387144422915194909),(1095,188022327394335),(1098,125907840344228),(1100,13208364209916567396422),(1104,9150310206077084893214),(1113,1121531562716569813),(1116,391859901187940381),(1121,3416405),(1129,16980287693),(1131,169328482099236),(1133,16980418748),(1137,968384434159108228),(1141,188022595969055),(1146,3416373),(1147,16980222140),(1149,2793781),(1151,7969952819276588228755),(1154,136354543009912),(1156,16980287676),(1164,130857454665901),(1167,1540287703248609299),(1169,139100905914525),(1172,2398324448454615752712),(1178,8412616123095850721344),(1179,136904768676053),(1185,1396146124611698710),(1189,3800421137435417001991),(1194,1387144423049437213),(1196,1139538264443338916),(1201,2535563671855448907461402672087084),(1202,1135043453593067585),(1205,391859901523484704),(1206,26297162157928486757777430),(1208,136350113136736),(1209,414377900465455126),(1219,8560302678878136598664),(1221,13208620918393929523298),(1223,139105000005820),(1228,421967749342159459622661963987299036446724),(1232,8301827554674377588872),(1235,12618036865013211799574),(1236,8523409190730717003911),(1237,139101174472878),(1239,11437373174605322436639),(1240,414377899525931030),(1241,414377899525931016),(1242,1878047778421571637),(1246,153933775626259),(1248,9335169512215812751480),(1250,3394583749619435700255),(1253,981897982156210240),(1256,869298093987979421),(1257,118210385412126),(1259,544992731664138248),(1260,138552894521374),(1261,127558852673712),(1274,138551350992993),(1279,30225580658762184805892100),(1280,136353871233054),(1282,1117010913141383191),(1285,1008926177124515936),(1288,9298203975272059240620),(1289,1139541563179376841),(1295,118210385682465),(1296,7563957791726800871560),(1301,136905574121688),(1307,1531279404817883141),(1310,591805464962424588981524570308),(1311,16980590821),(1313,15503728817),(1319,1531279404817883209),(1320,1540287703248609302),(1326,1062977070509400240),(1329,35737819324447),(1330,1531277205324726301),(1335,127558852591782),(1337,23019331688),(1348,153933708501014),(1350,47834460323871),(1351,235851083325462),(1354,1400686560898859058),(1360,1387177409069375541),(1370,1387177408264028189),(1372,1387177408398270493),(1379,83021248921632),(1382,1396163717401862197),(1384,16980541645),(1394,123709353959584),(1397,139104731275453),(1399,137454927274174),(1413,1135026966690889852),(1420,9298203975272059502796),(1429,153937466613789),(1437,123707272380446),(1441,123157584019520),(1445,139100905988253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1b3c24387230e8d 0x3c02682a3029a 0x46c2e1405580aa 0xc242ca82550b06) (w 0x13402a86b30376 0x1b6408f868a80ab 0x1a442dd84ed09de 0x60c29f41b7829a)) (q (w 0x1ec03685650ac6 0x4041f881210116 0x43402586ed00ea 0x34c06a800f020a) (w 0x6dc37386331656 0x1acc2438747016a 0x1b3c02685d50332 0x11144008443029a))) (q (q (w 0x1560eb800f80aa 0x1acc02a80391001 0x22e2d6817880ab 0x1ba402685f900a9) (w 0x298c0b4400f801e 0x15602685f90dd2 0x1acc02a81850dad 0x9c08c40558072)) (q (w 0x534367804d0243 0x2002007c00f0d56 0x394007c00f00aa 0x17dc06640559002) (w 0x1340908054819b 0x1b62090c19b0d9e 0x53602a84e90116 0x1b42038c34300e1)))) (q (q (q (w 0x28409a83fd0d2e 0x21a448f83430d7a 0x8bc1b783bd0143 0xd0c18a836d00e2) (w 0x1af436e886305fe 0x1b6425286e50d0e 0x5342dd86db0116 0x1540cd86cf009a)) (q (w 0x22e221875480e3 0x1aac184833d0232 0x1c434881550242 0x16ec0408055009a) (w 0x1540cd86cf029a 0x1c406686d680e3 0x13602a800f009a 0x156379835d0115))) (q (q (w 0x3c051804d0d15 0x2682026c309061e 0x1d7a038c18b026e 0x22e42485bb0d26) (w 0x6c26582bb0d11 0x28e214823b102e 0x33606a80150465 0x1f1a08cc4770c19)) (q (w 0xa3c09d85eb1696 0x1abc24c41218c32 0xe941d48a651186 0x4d6147846901e2) (w 0x4de2078a010435 0x1f44d582f10fbd 0xa3c3278069039a 0x2f2034c01310a6))))) (q (q (q (q (w 0x6bc0d982f1046a 0x40c06d813500d2 0x18043068625026e 0x3c40778013011a) (w 0x364069802d08da 0x186431d81210e6e 0x1a614786790c66 0x4c1168571082d)) (q (w 0x1f6a009c015002e 0x1f3a00ac853008a 0x1143f087d3084e 0x162447d8a36802f) (w 0x64c0d5407d8422 0xd0c447408d8302 0x130a05ec8151062 0x159a06dc531065e))) (q (q (w 0xf9c29881010306 0x1ce0fd807281df 0x1eec3e08a510f6d 0x4862fb8b428207) (w 0x4d62fb81230fa9 0x138a09bc8d31415 0x266209dc35502e6 0x6c405414d87f6)) (q (w 0x14ac0a484b282d3 0x1cac276816882f3 0x122409b4169906e 0x14d40de85e8826f) (w 0x15142448a0b0333 0x83c0cdc48d0b5a 0x6be2738135107e 0x6ce1c384330701)))) (q (q (q (w 0x9f40dbc4891415 0x17dc0ac87d50202 0x139c2d78727107e 0x20dc276880b0e56) (w 0x4140994159835e 0x1d3c2c78a8d04fe 0x6ac15f845b0bde 0x14cc25b881b0b9e)) (q (w 0x1cac0b48a0b0976 0x20fc09a83070a9a 0x4d61d984e70046 0x1f5409a81590061) (w 0x4d627385670aca 0x17dc41f8159041d 0x1f5408081350377 0x6bc41b41358376))) (q (q (w 0x5640b4833a839b 0x40409a8565035e 0x6ec3ea84e70b72 0x1d3c0868a8c826b) (w 0x5a4413881b057e 0xfbc38881af02b2 0x732086c13507ca 0x436086880b09da)) (q (w 0xb3416781310a9d 0x2cc108887f1512 0x1b9c30c86330cce 0x5142dd86dd10c6) (w 0x1d3c575898f106a 0x20e42e4848f0b5e 0x83c2ea82eb021a 0x41e08385148263)))))) (q (q (q (q (q (w 0x123424488f71415 0x1ef42db8aeb041e 0x2baa098c20f0262 0x41c3a741358b5e) (w 0x1ef4041848f0e62 0x1b9c30c85eb02f6 0xa3c0bd87bd0b76 0x41428a88548107)) (q (w 0x21fc164810105fa 0x186455a87310cce 0x41e10885bb0dce 0x10c08380b308b1) (w 0x5140bd87bc828b 0x10a041c83f0106 0x5ec3de80bb020e 0x7c38a82a6820f))) (q (q (w 0x55426787311572 0xd0c405801b0202 0x16ec37380810c32 0xd440d8123106e) (w 0x1ef200fc83f020e 0x20c413801f0242 0x7e098810d107e 0x66a01ac04115a1)) (q (w 0xd140db4041824e 0x282a040c731091a 0x2043de84890076 0x16ec3738619091a) (w 0x4da01dc83f041e 0x17fc00e4081891a 0x1d7c44c848f0226 0x284c2b385410316)))) (q (q (q (w 0x1b6c35e853507ca 0xa5c40581b702aa 0x17f444583170426 0x20d401d829912aa) (w 0x20440d848d1072 0x16ec36e86e70c32 0x20fc1078041106e 0x1534491401d8faa)) (q (w 0x940c181bd0e62 0x230c00e852f11b6 0x16ec37386dd0c32 0x20440d85af0faa) (w 0x6da00ec83f041e 0x83c246801d006a 0x7c3ea85f7107e 0x12244e5401d821a))) (q (q (w 0x4d42468035003f 0x1af44c58256804b 0x25c36d87b1050a 0x2942dd8515158e) (w 0x123c1128743022a 0x157c046818b0a82 0x13a420485af0ace 0x272a01dc7d7094a)) (q (w 0x151409384890332 0x132020c48d0b5e 0x24d41bb403b8076 0x248c01d83e50103) (w 0x1f5c27481bd0a9a 0x16bc01a85350fb2 0xee14788d30fa2 0xa3c01d81550101))))) (q (q (q (q (w 0x14d401a87d10bd2 0x1043ec84e911a6 0x1c9c246801f0fae 0x5241b4852c803f) (w 0x1adc35e868707f2 0x1b6c37288c30512 0xee18b84a50dba 0x7c040c13511ed)) (q (w 0x7c244800c803f 0x6ca00fc48d009a 0x17a2041c15500be 0xaac3a14097826a) (w 0xc9c04140a58102 0x1c052877f06f6 0x1c9c2468489091e 0x12d41b481b48107))) (q (q (w 0x7a04cc4a50132 0x17ec01180310106 0x12240034083803a 0x20c3d88081014b) (w 0x8c018801f091a 0x16ea041c01d0bf6 0xf5c24c40f781ee 0x230c358831d0c3a)) (q (w 0x1b9401d80b10156 0x16ec30a88890dba 0x1f44392846d0216 0x1f5c3ec81e313a6) (w 0x234c1d080110f96 0x12342448007068a 0xf3c24480070102 0x1c9c24680830482)))) (q (q (q (w 0x17d40118031003e 0x292008c01d0bf6 0x7c2468011006a 0x742fd80230062) (w 0x14d404b80408023 0x4424480070077 0x8c018848d003e 0x2a008c01d0bf6)) (q (w 0x7e24684890076 0x20401dc4890015 0x8c0188011091a 0x1c9423680f68083) (w 0xd4c14787b11696 0x7c0f185e9051e 0x7c29a803a803f 0x14840ee401f891a))) (q (q (w 0x7540e981cf02ca 0x11dc14986070c96 0x199c46181c70d7a 0x1b9c36e86db0292) (w 0x8442dd860501ea 0x1c9c00f4081894a 0x1234469803a803f 0x7c01281428107)) (q (w 0x4402080830fa2 0x742fd80230062 0x6c4209862c8023 0x1c2c06982cd059e) (w 0x84408880b3138a 0x3a442b817b0f92 0x103c11d848f0eb2 0x9628a83c8803f))))))) (q (q (q (q (q (q (w 0x103c11d848f0eb2 0x27d42fd801f092e 0x14543e4401f8bea 0x139c00f828d0222) (w 0x8ec24787590ace 0x1062fa89f5081e 0x7c14680630f91 0x8ec24787590516)) (q (w 0x17d440b89f5081e 0x151409385608107 0xf941f487190106 0x2a020c5f50082) (w 0x8ec0208489091a 0x742fa8011081e 0xecc02d83808083 0x238c2aa85570076))) (q (q (w 0x24207823b0006 0x2c0aa886e8007 0x8ec00180098912 0xea001c5f5081e) (w 0x7c0214083814e 0x7e2fa89f50516 0x14e443084d915dd 0x7c2a284890016)) (q (w 0x103c11d89f50006 0xd6404a40978bea 0x7c0cf840102ee 0x1042468003012e) (w 0x27d4207823b0b5e 0x40400e85f50022 0xe008801d13ea 0x11dc14f831913fd)))) (q (q (q (w 0x1b7446181c70832 0x10c04085bb0c0a 0x215c40188510516 0x205c39c80c90056) (w 0x7e207817b0f92 0x5cc24481f30341 0x40400f8545024e 0x7e207823b0b5e)) (q (w 0x212401dc27d0075 0xac42b88030102 0x554183840f0476 0xac01d82ba8057) (w 0x1f2404188510086 0x4040aa817b060e 0xc0648739003e 0x27d42fa840f0476))) (q (q (w 0x235a001c01d0022 0x1b3200fc005028e 0x242a181db00d6 0x1d742a081d3077e) (w 0x7c0b1808b1286 0x199c30c86bd0b12 0x8442dd86e70db6 0x554183805b1006)) (q (w 0x1f2442484e90202 0x151409d400982f6 0x24021402b82aa 0x2600d802b10a2) (w 0x2fc01882ab13b1 0x5ec2dd87c90057 0x27d4004881709da 0x17d441285f50bf6))))) (q (q (q (q (w 0x71401f80048013 0x5cc508856114de 0x21442a28049024e 0x27d42fa81010012) (w 0xee19a86108013 0x7400880030011 0x21bc2468b0a8007 0x4042a281270912)) (q (w 0x74442440098476 0xfe40b85270a62 0xfa438c83370c5d 0x1234585803f0ace) (w 0x40440b828b0912 0x103c00488510476 0x1d640888024807f 0x40413e82bb091e))) (q (q (w 0x103c244823a804b 0x1040128b0a8083 0x404183840f0476 0x962078009007e) (w 0x10c2dd80210791 0x60c0aa8849102e 0x24428802509ce 0xac2dd4009881e)) (q (w 0x21441e485f5102e 0x17d4273812702aa 0x6c145402193ea 0x276401840258576) (w 0xae2fa80bb0166 0x1f2401fc2c910e1 0x186400f404182f6 0x16ec4eb86e70096)))) (q (q (q (w 0x15342a2817f004a 0x7e0bd87c90202 0x9405180bf0b75 0x1d640ed8aef10a2) (w 0x2c2c24584890b9e 0x7c2b2886f0786 0x5ec3e481010082 0xaa42a6886e803f)) (q (w 0x124424586c71616 0xcdc08887390eb2 0x1f24015801f023a 0x4042fd802102f6) (w 0x27d40018009104a 0x10c00e85f50022 0xe00e801113ea 0x26093816f0841))) (q (q (w 0xc4008c47f0005 0x1cec38e401d8046 0x161404684bf12b2 0x14bc46d8a3f0502) (w 0x159200fc1830b32 0x138c251856107a6 0x5bc2a480090326 0x6042b34009824e)) (q (w 0x642010c1830a66 0x16e4008823b0bee 0x223a015c01d0006 0x121c3ac804194e6) (w 0x214440b828b0686 0xc400e80030bee 0xeec05040498022 0x1a1c18a836d06de)))))) (q (q (q (q (q (w 0x218c43486bd045e 0xd0c36e86db0dca 0x1d0a035c4a509da 0xd0c27684870082) (w 0xc02487cf0fb2 0x1d62020c0110062 0x17dc01284870c82 0xac00180110062)) (q (w 0x50402a4025803a 0xc8c0aa801b0886 0x11e424180251396 0x74020802b0022) (w 0x190401840258006 0xf443fe84870eb2 0x942fb848308fe 0x1ce2020c01d0006))) (q (q (w 0x6fc082809b06f2 0xe342df814b089a 0x1f2411d8b0b0886 0xf4164847f0906) (w 0x24640f88057067e 0x1041f584fb010e 0x151400184790bee 0x10600e80250b5a)) (q (w 0x15a024c4f10f69 0x1562a289db1232 0x1c243d880bb04e1 0x246402a818b007a) (w 0x1d0c2a2812710de 0xac3e780d1090e 0x272c1f3847f0062 0x9423c80410906)))) (q (q (q (w 0x61c26f402b8006 0x110c07185bf070e 0x120c0c881ad1396 0xfac27d808708fe) (w 0x15142d680410056 0xc2dc802508f2 0x2c0074025803a 0x1cd2007c007001a)) (q (w 0x3a015c8511572 0xf6077800f88f2 0x1edc3e0806b0f7e 0x16ec24183010f92) (w 0xc00e80250062 0x4e42be40418022 0xc241800e80af 0x2044066806680d7))) (q (q (w 0x10c4216834307fa 0x1b9c30c86330722 0x8442dd86db10d2 0x65451040818742) (w 0x18c17e8713099e 0x203c01587530272 0x3bc24380bb0102 0x1b9c30c804100d6)) (q (w 0x4401881010b76 0xae001801d004a 0x120c015803d0efd 0x40a015c003004a) (w 0x199c4348acd0782 0xc42dd86e70db6 0x9416e82c90022 0x841ef800e8023))))) (q (q (q (q (w 0x2184008877f01de 0x10c00180250056 0x1c026400f804a 0xf7c003c00d0016) (w 0x4044ed886f0017 0x362a28479024e 0x5ec0128003001e 0x17c402b400f804a)) (q (w 0xfac2b2854d004a 0x622008c00f0006 0x37c05d8011090e 0x20940aa810101c2) (w 0xd7c012801d092a 0xc23f8031004e 0x11e40034011801e 0xc1c2b28a3d0646))) (q (q (w 0xfac0cb81550202 0xc008847f0886 0x94021800f004a 0x122429a80068007) (w 0x4603b8006801f 0x63c00383df06d5 0x1a00ec1830212 0x17242468489005e)) (q (w 0x122400340258b5e 0xd14015c48d004f 0xc62fc87bc805f 0x9e2468035004d) (w 0x1514093886f0055 0xfec36a402b8202 0x12400340358432 0x22201ec54508f2)))) (q (q (q (w 0x460948a210022 0x288400883e1000d 0x3c44140118316 0x4a4008400f891a) (w 0x262020c04b0023 0x196c34186bf0d72 0x213c18b8231136a 0x23dc14789230012)) (q (w 0x1c3440a8211062e 0x9424487c7108e 0x16bc0178727091a 0x11842ea800f0ffe) (w 0x1524427400988d2 0x23dc2758923037a 0x211c38688150a6a 0x1c9c24680250912))) (q (q (w 0x3c00484e70b5e 0xbe469814e8013 0x3c00480499046 0x1cdc23680488013) (w 0x2594004c00f0012 0x6a40ec870c8093 0x10e43b6848d0912 0x61405b80c280af)) (q (w 0x1242fc811b126e 0x298c13740098012 0x18e24780498e9e 0x20f2035c47f0012) (w 0x26004806b08fe 0x1f443ea846b0fc1 0x177c0af862c80d7 0x1ec4059822b01a6)))))))) (q (q (q (q (q (q (q (w 0xc8c3e784eb030a 0xc4419a80070fae 0x287c4e98489091a 0x1f843ec806b0772) (w 0x2400780390002 0x1ac01c87d480d7 0x5ec3e3406b8012 0x206035802e80ef)) (q (w 0x11b439b875b029d 0x1f7c41e80811046 0x1ca040c06b0012 0x1be09583e900de) (w 0x36c1e2806d07e5 0x54c01085610396 0x60c08082b90a66 0x6ac07981328043))) (q (q (w 0x15342f6858d0552 0x14c4437803b02b6 0x21840a78489091a 0x40402b81830042) (w 0xa54167868e8043 0xee059822b10e2 0x2cc01d82a10455 0x12c03a83628077)) (q (w 0xd041ea845480db 0x1dc08880b30076 0x1ffc429814f00da 0x123c3ab846308de) (w 0x2054010884709d6 0x208c238873700ae 0x20f4040885b08d6 0x243ef802b109e)))) (q (q (q (w 0x25ca004c47f00d6 0xb3414f886d029a 0x1c2c315807d059e 0x2a24423882310e2) (w 0x1d5c4c789090166 0x16bc24785c915d6 0x4743ff88530012 0x1c2a010c2110e6e)) (q (w 0x8442d82a3140a 0x1dc1088737023a 0x86015883d109e 0x44443882c91381) (w 0x1d6c24787570166 0x1ae03b883d0042 0x1c5c08883d91029 0x26cc00c811880e7))) (q (q (w 0x1402b804b1046 0x58c0b3807302aa 0x193c1198627028e 0x230c43686b5087a) (w 0x18cc16482cf11ea 0xa54150862d0c56 0x8ac0698871051e 0x4043ff88530012)) (q (w 0x213c05981110422 0x20f424787570056 0x1dc035885b0042 0x1a434f8a4e800b) (w 0x208c39388f7108e 0x123401784890e1a 0x1ffc00485f910b6 0x205441e87df024a))))) (q (q (q (q (w 0x18dc0784021800a 0x12641eb807f0052 0x123c3ab89bd0c3a 0x34c06c802d0026) (w 0x208c10181c70c5a 0xa642fc885b005e 0x4943ff88530012 0x216a009c35f0fbe)) (q (w 0x4c39b85f9004a 0x143ef883d0042 0xfec056400588fe 0x26c44b988f5062e) (w 0x4e31480b30c5a 0xfb2010ca4f1035 0x3c3f0402580c2 0x6400940298072))) (q (q (w 0x2cc02780c71362 0x1f3c4e982110222 0x1f640a887d10f96 0x24dc00080290072) (w 0x11fc3ea40138236 0x1400480130072 0x6601887c88027 0x123c014c5f903f9)) (q (w 0x12540c2800f0032 0x18a015c0050026 0x2a84137402d85d2 0x202c010869f0c32) (w 0x3c128847f106a 0x24015802d02da 0x542004c0050026 0x1f443eb87430642)))) (q (q (q (w 0x5400b87cb0fb2 0xd7c02280010852 0x143c22087e9126e 0x3e0028009091e) (w 0x3c01481850031 0x242478427092a 0x1243ea400f800a 0x123c1af8045001e)) (q (w 0x16002800908fe 0x2600285b31061 0xe7c24888d30e19 0x1f7c002803708a2) (w 0x10ac42685ea801f 0x354316862b11ea 0x9e408e89708027 0x5600288310546))) (q (q (w 0x1c34009c06d0025 0x5439b812b0916 0x1441883430202 0x1e200ac491102a) (w 0x205400288310686 0x219c03787ee802f 0x314036809d1002 0x20f422880170e6e)) (q (w 0x1f1c245870d090e 0x3c42d8491002a 0x1f7c418884f0686 0x133a007c005102a) (w 0x47c52189d1024e 0x216c3e380930e6e 0x5600288310046 0x1f7c00a81270489)))))) (q (q (q (q (q (w 0x3441e4015801e 0x3e3ef800f002a 0x2b342f581011099 0x2174332865d1142) (w 0x1943ef87c7151e 0x208c0bd80051062 0x3e07e87df001e 0x1f7c00780bb00ed)) (q (w 0x16ca007c0051062 0x1441887c70126 0x4ac16e80ce802b 0x55400d80150e6e) (w 0x208c3ef8101001e 0x1441887c70692 0xbf4147887a802b 0x2b9441181010176))) (q (q (w 0xb7400bc0051062 0x5441e88a10f8e 0x3e00780fd0fbe 0x3c00ac17b0fbd) (w 0x3c4228756801f 0x1aa431980051062 0x3c3ab884f017a 0x2bc06b4019800a)) (q (w 0x44405a8871055e 0x2e408f884700a6 0x4443ff87c70422 0x132c40a800f0eae) (w 0x643ef80051062 0x11f200cc7df02f6 0xd1c01d89990a52 0x23ac1cc816502f2)))) (q (q (q (w 0x3040e08059111e 0x18ac431886d10d2 0x84408880b50c5a 0x211c00480d3094a) (w 0x1ffc1a488230036 0x1d5c08880b510a6 0x20c44278019001e 0x543e34021800a)) (q (w 0xcfa010c021002b 0xc1c38685cf007e 0x44405a87c7014e 0x640aa800f0eae) (w 0x20c401087df0202 0x5540108245000a 0x241200cc0190fbe 0x4e440a83430026))) (q (q (w 0x20c405a813f0e6e 0x1f7c01b885b000a 0x6441e800f0eae 0x1f7c080884f00ee) (w 0x1f7c00c883d001a 0x5c2f88564801b 0x4e41f581550202 0x1cdc00c883d0fbe)) (q (w 0x3c3ab80b5027e 0xdc42d80051062 0x343ef8019107a 0x14023400d802a) (w 0x92007c00d12ca 0x5842ec401382aa 0x1441884870eae 0x20f400680090536))))) (q (q (q (q (w 0x115c06e4009801e 0x18341ff808f01d6 0x360ce864f0c6a 0x24c05d83650fc1) (w 0x560768832801f 0x5e02f805b0099 0x66004800502d5 0x5400c809102e9)) (q (w 0x1eea00ac009000a 0x240028015030a 0x140ef8850802b 0x1f2200cc0090002) (w 0x86004800502fa 0x24002817d0fc1 0x22012c0090072 0x10438440298072))) (q (q (w 0x113c318867b01aa 0x2ec3ed80fd0916 0x1d0c08885bc8057 0xd0c00787250056) (w 0xa43ea87d90f62 0x2400a8001030a 0x1f42007c0250baa 0x3c02287cf080e)) (q (w 0xa0c3e8400f8012 0x2408d800f0052 0x1f541a48150801f 0x240078029002a) (w 0xa840b2800c804b 0x25b43518319052a 0x269c18984d112d6 0x2ec0328343110e)))) (q (q (q (w 0x4bc1fb82111296 0x43ec87cb1076 0x8440f587db0012 0x3600a80650f62) (w 0xc6407f808f0159 0x25ac35186650cba 0x269c54784670626 0x8444a580bb0686)) (q (w 0xfac321402b87ee 0x3401587cf0892 0x1f643e580150f62 0x3c01480090002) (w 0x60048185004a 0x5405d812505c1 0x340be8250801b 0x5400c8343000a))) (q (q (w 0x28aa006c0090002 0x2408d859503d2 0x3c0be8824801f 0x360048005001a) (w 0x18c424586810021 0x19740ae8157022e 0xa6c05d8aa104f2 0x360068001002a)) (q (w 0x343de85f90042 0x2a4459400d8002 0x14019852f003e 0x3e1af80090236) (w 0x46004811b0505 0x5c200cc29b04f1 0x9440088019021e 0x12540048001001e))))))) (q (q (q (q (q (w 0x8e2007c015001a 0x34004800502fa 0xa6c13c8014800b 0xfac1ed80050002) (w 0x3c00888070892 0x1ee2002c00d0012 0x61400680050022 0x4b43de40058012)) (q (w 0x4032829b0bf2 0x121c33e400d802a 0x1400680650536 0x2cea007c0150002) (w 0x34176800f021e 0x6140028001002a 0x2a000c0030012 0x26a40e1400587ce))) (q (q (w 0x110c0aa8017130e 0x62c47f813c8013 0x24379800715ca 0x121c0cb80870886) (w 0x1e00d815508f2 0x10a004c4830079 0x4072400b8002 0xc2b5885a801b)) (q (w 0x216c0238001004e 0x3e2fc800d0006 0x20f400780430fbd 0x1f7a007c0010006) (w 0x36c48240118016 0xc00781830212 0x3e00080e50002 0x20c200ac00100a1)))) (q (q (q (w 0x17e4032885b004e 0x3c411800b0fbe 0x5e00680030002 0x27a00cc0031045) (w 0x4073401b8002 0x860008108803f 0x72012c00100b9 0x4013401d8002)) (q (w 0xc006883c8003 0x9e23f8017802e 0xa63ab81611251 0xae0b2896312e5) (w 0xb616585d71389 0x8400688951209 0x62c23c801c8043 0x1aa431983030e2e))) (q (q (w 0xfdc004884f134e 0x208c41888150176 0x260078021001a 0x2200ec2cb0499) (w 0x2600b80270006 0x642008c0030021 0x5c005800f001a 0x1f1a004c0270012)) (q (w 0x260048003001a 0xfdc032868d0055 0x94004400b8176 0x6000885a8013) (w 0x11fc001821f0006 0x240018846801f 0xc0008830802f 0x6001885b0046))))) (q (q (q (q (w 0x120c0d340218bf2 0x110c00d8015071a 0xc0078830802b 0x1ec0e48084801f) (w 0x4c0c580e30ace 0xfac0aa813d00c2 0xc8c19c40138012 0x5545728013120a)) (q (w 0x175400a82eb07d6 0x4e2fc883d0886 0x400985f912e1 0xdcc0d140138006) (w 0x3f44298029047a 0x32c03340158596 0x10ac01a8863099a 0x7d417886730cea))) (q (q (w 0x2a54394401b894a 0x6c013c00b042e 0x175c23985db002a 0x2ec25285dd08ca) (w 0x214c165810f07ee 0xcf44618360802b 0xa411e86630096 0xb2c07e83f7135e)) (q (w 0xa4414e800a8037 0x178437882f08017 0x2c013852b03ea 0x129400a801b005a) (w 0xfac165810f07ee 0x640aa8021107a 0x442987c70026 0x3c0018301002e)))) (q (q (q (w 0x1c40e48a5c8017 0x2c38b876b0316 0x22e439b85d502aa 0x1f1c00780130032) (w 0xc010883d0002 0x8441e824d0012 0x2ec07c40018006 0x440a800f0686)) (q (w 0x25c2000c0030f8e 0xc00087570372 0x2c62000c025001e 0x151423c800510de) (w 0x692005c009024e 0x1d5c0b083630596 0x49c2a284870316 0x1f1c01180070016))) (q (q (w 0x20f40078001109e 0x3ea003c0030042 0xd8c34e8987093a 0x6942f9801f0096) (w 0x154046818b0392 0x24642af80e302c2 0x11e4002800b003a 0x1cdc0938545090e)) (q (w 0x1c0c6821b1172 0x3c2148021107a 0xc3e3884f0b5a 0x3401280090002) (w 0xd0022 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h20 h28 h44 h58 h59 h64 h81 h92 h110 h111 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720959 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4098,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u120 Z1221 120),(R u121 Z2093 121),Z3317⟩,⟨Z400,(R u85 Z1482 85),(R u111 Z2415 111),Z3652⟩,⟨Z727,(R u37 (R u1 Z1666 1) 37),Z2682,Z3896⟩,⟨Z1016,Z1867,(R u121 Z2936 121),(R Z4022 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4119,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1274 121),(R Z2166 u110 110),Z3353⟩,⟨Z505,Z1518,(R (R Z2487 u110 110) u128 128),Z3716⟩,⟨(R u12 Z794 12),Z1735,(R u101 (R u85 Z2742 85) 101),Z3944⟩,⟨(R u85 Z1062 85),Z1905,(R u121 Z2981 121),Z4040⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4141,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1341,Z2257,Z3500⟩,⟨Z531,Z1544,Z2589,Z3787⟩,⟨(R u21 (R u1 Z842 1) 21),Z1771,Z2806,Z3965⟩,⟨(R u85 Z1107 85),(R u101 Z1985 101),(R u92 Z3098 92),Z4058⟩⟩,⟨⟨Z186,(R u92 Z1427 92),Z2330,Z3572⟩,⟨Z645,(R u127 Z1595 127),Z2644,Z3861⟩,⟨(R Z934 u81 81),Z1822,(R (R u120 Z2907 120) u128 128),Z3987⟩,⟨(R u85 Z1157 85),(R u120 Z2047 120),(R Z3183 u58 58),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u120 Z1227 120),(R u121 Z2106 121),Z3322⟩,⟨Z404,(R u85 Z1490 85),(R u127 (R u111 Z2420 111) 127),Z3661⟩,⟨Z780,(R u101 (R u65 Z1692 65) 101),(R u120 Z2686 120),Z3903⟩,⟨Z1022,(R u37 Z1882 37),(R u121 Z2941 121),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1288,Z2170,Z3403⟩,⟨Z512,Z1529,(R Z2537 u81 81),Z3724⟩,⟨Z805,Z1752,Z2770,Z3948⟩,⟨(R u85 Z1073 85),(R u37 Z1912 37),(R u121 Z3028 121),Z4044⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1365 u28 28) u59 59),Z2266,Z3519⟩,⟨Z555,Z1553,Z2593,Z3818⟩,⟨Z901,Z1785,(R u120 Z2839 120),Z3969⟩,⟨(R u85 Z1112 85),(R u101 Z1996 101),(R u127 (R u121 Z3132 121) 127),Z4063⟩⟩,⟨⟨(R Z270 u5 5),(R u92 Z1435 92),Z2340,Z3598⟩,⟨Z671,Z1600,Z2649,Z3865⟩,⟨(R Z957 u20 20),(R Z1839 u44 44),(R u57 Z2924 57),Z3997⟩,⟨(R u85 Z1169 85),(R u120 Z2053 120),(R (R Z3208 u110 110) u128 128),Z4082⟩⟩⟩,⟨⟨⟨⟨Z35,Z4108,Z35,Z35⟩,(R u57 Z1239 57),(R (R Z2138 u44 44) u58 58),Z3328⟩,⟨(R u65 Z434 65),Z1504,(R u127 (R u111 Z2428 111) 127),Z3670⟩,⟨(R u12 Z784 12),Z1712,(R u120 Z2691 120),Z3909⟩,⟨Z1027,(R u101 Z1891 101),(R u121 Z2973 121),(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4130,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3437⟩,⟨(R u12 Z517 12),Z1536,(R Z2562 u58 58),Z3762⟩,⟨Z812,Z1756,(R u120 Z2791 120),Z3952⟩,⟨(R u21 Z1081 21),(R u101 Z1934 101),(R u127 (R u121 Z3038 121) 127),Z4050⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4152,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u92 Z1372 92),(R Z2274 u76 76),Z3525⟩,⟨(R (R u12 (R Z587 u10 10) 12) u44 44),(R Z1577 u63 63),(R Z2616 u59 59),Z3825⟩,⟨(R Z906 u20 20),Z1799,(R u127 Z2849 127),Z3973⟩,⟨(R u21 Z1133 21),(R u101 Z2000 101),(R u127 (R u121 Z3144 121) 127),Z4068⟩⟩,⟨⟨(R Z298 u69 69),(R u92 (R Z1444 u76 76) 92),Z2345,Z3613⟩,⟨(R Z697 u10 10),(R Z1627 u28 28),(R u120 Z2674 120),Z3874⟩,⟨Z971,(R Z1844 u44 44),(R u57 Z2928 57),Z4006⟩,⟨Z1182,(R u120 Z2057 120),(R u127 (R u111 Z3257 111) 127),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1251 57),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3339⟩,⟨Z492,Z1512,(R (R Z2457 u44 44) u47 47),Z3710⟩,⟨(R u12 Z788 12),Z1727,(R u37 (R u21 Z2716 21) 37),Z3916⟩,⟨(R u92 Z1035 92),(R u101 Z1896 101),(R u121 Z2977 121),Z4036⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4135,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 Z1325 92),Z2251,Z3456⟩,⟨(R u12 Z521 12),Z1540,Z2574,Z3780⟩,⟨Z819,Z1761,(R u120 Z2795 120),Z3959⟩,⟨(R u21 Z1086 21),(R Z1957 u110 110),Z3052,Z4054⟩⟩,⟨⟨⟨Z174,Z4159,Z174,Z174⟩,(R u92 Z1421 92),(R u37 Z2296 37),Z3566⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R u127 Z1586 127),Z2636,Z3854⟩,⟨Z927,Z1811,(R u120 Z2889 120),Z3979⟩,⟨(R u21 Z1143 21),Z2029,Z3168,Z4072⟩⟩,⟨⟨Z336,(R u21 Z1456 21),(R u127 (R u111 Z2411 111) 127),Z3619⟩,⟨Z718,Z1646,(R u120 Z2678 120),Z3881⟩,⟨Z982,Z1857,(R u121 Z2932 121),(R Z4018 u20 20)⟩,⟨(R u120 Z1215 120),(R u57 Z2070 57),(R u64 Z3280 64),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4099,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1222,(R u121 Z2096 121),Z3318⟩,⟨Z401,(R u85 Z1484 85),(R u127 (R u111 Z2416 111) 127),Z3653⟩,⟨Z736,(R u37 (R u1 Z1672 1) 37),Z2683,Z3897⟩,⟨(R u92 Z1017 92),Z1868,(R u121 Z2937 121),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4121,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1277 121),Z2167,Z3359⟩,⟨(R Z506 u76 76),Z1519,Z2488,Z3718⟩,⟨(R u12 Z795 12),Z1749,(R u101 (R u85 Z2745 85) 101),Z3945⟩,⟨(R u85 Z1064 85),(R u37 Z1906 37),(R u121 Z2982 121),Z4041⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4142,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1362 u28 28),Z2260,Z3501⟩,⟨Z532,Z1545,Z2590,Z3789⟩,⟨(R u21 (R u1 Z847 1) 21),Z1773,(R (R Z2830 u56 56) u63 63),Z3966⟩,⟨(R u85 Z1108 85),(R u111 (R u101 Z1986 101) 111),(R Z3099 u128 128),Z4059⟩⟩,⟨⟨(R Z191 u76 76),(R u92 Z1429 92),Z2332,Z3574⟩,⟨Z647,(R u127 Z1597 127),Z2645,Z3862⟩,⟨Z936,Z1825,(R (R u120 Z2909 120) u128 128),Z3990⟩,⟨(R u85 Z1159 85),Z2048,(R (R Z3205 u110 110) u128 128),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4105,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u120 Z1228 120),(R u121 Z2109 121),Z3323⟩,⟨Z405,(R u85 Z1493 85),(R u127 (R u111 Z2424 111) 127),Z3663⟩,⟨Z781,(R u101 (R u65 Z1698 65) 101),Z2687,Z3904⟩,⟨(R u92 Z1023 92),(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,Z1293,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3432⟩,⟨(R u12 Z513 12),Z1530,Z2541,Z3756⟩,⟨Z806,Z1753,Z2771,Z3949⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1913 37),(R u121 Z3029 121),Z4045⟩⟩,⟨⟨⟨Z141,Z4148,Z141,Z141⟩,(R (R Z1366 u28 28) u59 59),(R Z2271 u76 76),Z3521⟩,⟨Z558,Z1559,Z2594,Z3820⟩,⟨Z902,Z1796,(R u127 (R u120 Z2840 120) 127),Z3970⟩,⟨Z1128,(R u101 Z1997 101),(R u121 Z3137 121),Z4065⟩⟩,⟨⟨Z284,(R u92 Z1438 92),Z2341,Z3602⟩,⟨Z675,Z1606,Z2650,Z3866⟩,⟨(R Z959 u20 20),(R Z1840 u44 44),(R u57 Z2925 57),Z3999⟩,⟨(R u85 Z1170 85),(R u120 Z2054 120),(R (R Z3210 u110 110) u128 128),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4109,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1242 57),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3331⟩,⟨(R u65 Z440 65),Z1506,(R u111 Z2430 111),Z3696⟩,⟨Z785,Z1723,(R u120 Z2692 120),Z3911⟩,⟨(R u92 Z1029 92),(R u101 Z1892 101),(R u121 Z2974 121),(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u111 Z2201 111),Z3439⟩,⟨(R u12 Z518 12),Z1537,(R Z2563 u58 58),Z3763⟩,⟨Z813,Z1757,(R u120 Z2792 120),Z3953⟩,⟨(R u21 Z1082 21),(R u101 Z1937 101),(R u121 Z3039 121),Z4051⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4156,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u92 Z1373 92),(R Z2275 u76 76),Z3539⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z1580,(R Z2618 u59 59),Z3830⟩,⟨Z922,Z1800,(R u127 Z2850 127),Z3974⟩,⟨(R u21 Z1140 21),Z2011,(R u121 Z3150 121),Z4069⟩⟩,⟨⟨Z331,(R u92 (R Z1445 u76 76) 92),Z2346,Z3614⟩,⟨Z698,(R u92 Z1633 92),Z2675,Z3875⟩,⟨Z972,Z1846,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4011⟩,⟨Z1190,Z2059,(R (R u127 Z3259 127) u128 128),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4115,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1265 121),Z2147,Z3341⟩,⟨Z495,Z1513,(R u111 Z2466 111),Z3712⟩,⟨(R u12 Z789 12),Z1728,(R u37 (R u21 Z2719 21) 37),Z3940⟩,⟨Z1038,(R u101 Z1898 101),(R u121 Z2978 121),Z4037⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4136,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1326 92),Z2252,Z3458⟩,⟨(R u12 Z522 12),Z1541,Z2584,Z3783⟩,⟨Z823,Z1763,Z2796,Z3961⟩,⟨(R u85 Z1103 85),(R u37 Z1959 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4055⟩⟩,⟨⟨⟨Z177,Z4165,Z177,Z177⟩,(R u92 Z1422 92),(R u111 (R u101 Z2313 101) 111),Z3568⟩,⟨Z621,(R u127 Z1588 127),Z2639,Z3858⟩,⟨Z929,Z1813,(R u120 Z2892 120),(R Z3981 u20 20)⟩,⟨(R u21 Z1144 21),(R Z2034 u56 56),(R u64 Z3172 64),Z4073⟩⟩,⟨⟨(R Z352 u69 69),(R u21 Z1467 21),(R u111 Z2412 111),Z3620⟩,⟨(R Z721 u110 110),(R u92 Z1649 92),(R u120 Z2679 120),Z3887⟩,⟨(R Z983 u81 81),Z1862,(R u121 Z2933 121),(R Z4019 u20 20)⟩,⟨Z1216,(R u57 Z2074 57),(R u64 Z3283 64),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u120 Z1223 120),(R u121 Z2100 121),Z3319⟩,⟨Z402,(R u85 Z1487 85),(R u111 Z2417 111),Z3656⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R u120 Z2684 120),(R Z3900 u20 20)⟩,⟨(R u92 Z1020 92),Z1869,(R u121 Z2939 121),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4122,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1280 121),(R Z2168 u110 110),Z3372⟩,⟨(R Z508 u76 76),Z1524,(R u57 Z2490 57),Z3721⟩,⟨(R u12 Z796 12),Z1750,(R u101 (R u85 Z2746 85) 101),Z3946⟩,⟨(R u85 Z1066 85),(R u37 Z1909 37),(R u127 (R u121 Z3026 121) 127),Z4042⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4143,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1363 u28 28) u59 59),Z2261,Z3505⟩,⟨Z550,Z1546,Z2591,Z3791⟩,⟨(R u21 (R u1 Z849 1) 21),Z1774,(R u127 (R u120 Z2837 120) 127),Z3967⟩,⟨(R u85 Z1109 85),(R u101 Z1987 101),Z3105,Z4060⟩⟩,⟨⟨Z258,(R u92 Z1431 92),Z2335,Z3578⟩,⟨Z654,(R u127 Z1598 127),Z2646,Z3863⟩,⟨Z954,Z1828,(R (R u120 Z2910 120) u128 128),Z3993⟩,⟨(R u85 Z1166 85),(R u120 Z2049 120),(R Z3206 u128 128),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4106,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1229,Z2112,Z3325⟩,⟨(R u1 Z417 1),Z1496,(R u127 (R u111 Z2425 111) 127),Z3665⟩,⟨(R u12 Z782 12),(R u101 (R u65 Z1703 65) 101),Z2689,Z3905⟩,⟨(R u92 Z1024 92),(R u101 Z1889 101),(R u121 Z2943 121),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4127,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1309 u10 10) u28 28),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3433⟩,⟨(R u12 Z515 12),Z1532,Z2551,Z3758⟩,⟨Z807,Z1754,(R Z2777 u56 56),Z3950⟩,⟨(R u21 Z1077 21),(R u37 Z1915 37),(R u127 (R u121 Z3036 121) 127),Z4047⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4149,(R u12 Z146 12),(R u12 Z146 12)⟩,(R Z1367 u59 59),(R Z2272 u76 76),Z3522⟩,⟨(R Z559 u76 76),Z1565,Z2604,Z3821⟩,⟨Z903,Z1797,(R u127 (R u120 Z2841 120) 127),Z3971⟩,⟨Z1129,(R u111 (R u101 Z1998 101) 111),(R u121 Z3138 121),Z4066⟩⟩,⟨⟨Z287,(R u92 (R Z1441 u76 76) 92),Z2342,Z3606⟩,⟨Z687,Z1609,Z2655,Z3868⟩,⟨Z967,(R Z1842 u44 44),(R u57 Z2926 57),Z4001⟩,⟨(R u85 Z1171 85),Z2055,(R u127 (R u111 Z3251 111) 127),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4111,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1245 57),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3335⟩,⟨(R u65 Z450 65),Z1507,Z2435,Z3707⟩,⟨Z786,Z1724,Z2693,Z3913⟩,⟨(R u92 Z1030 92),(R u101 Z1894 101),(R u121 Z2975 121),Z4034⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2220,Z3446⟩,⟨(R u12 Z519 12),Z1538,(R Z2565 u58 58),Z3764⟩,⟨Z817,Z1758,(R u120 Z2793 120),Z3954⟩,⟨(R u21 Z1083 21),(R u101 Z1938 101),(R u121 Z3040 121),Z4052⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4157,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u92 Z1375 92),(R u37 Z2284 37),Z3563⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u127 Z1583 127),Z2623,Z3833⟩,⟨Z924,Z1801,(R u120 Z2886 120),Z3975⟩,⟨(R u21 Z1141 21),Z2016,Z3158,Z4070⟩⟩,⟨⟨Z334,(R u92 (R Z1446 u76 76) 92),Z2348,Z3615⟩,⟨Z709,(R u92 Z1638 92),Z2676,Z3876⟩,⟨Z980,Z1849,(R u121 Z2930 121),Z4013⟩,⟨Z1196,Z2064,(R u64 Z3276 64),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4116,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1268 121),(R Z2164 u110 110),Z3351⟩,⟨Z503,Z1515,(R u111 Z2468 111),Z3713⟩,⟨(R u12 Z790 12),Z1729,(R u37 (R u21 Z2720 21) 37),Z3941⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R u121 Z2979 121),Z4038⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4138,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1328 92),Z2254,Z3488⟩,⟨Z524,Z1542,Z2586,Z3784⟩,⟨(R Z824 u76 76),Z1765,Z2797,(R Z3963 u20 20)⟩,⟨(R u85 Z1104 85),(R u37 Z1961 37),(R u92 Z3088 92),Z4056⟩⟩,⟨⟨Z180,(R u92 Z1424 92),(R u111 (R u101 Z2317 101) 111),Z3569⟩,⟨(R Z642 u5 5),(R u127 Z1589 127),Z2641,Z3859⟩,⟨(R Z930 u81 81),Z1817,(R u120 Z2898 120),Z3983⟩,⟨Z1154,(R u120 Z2043 120),(R u64 Z3174 64),Z4074⟩⟩,⟨⟨Z365,(R u85 Z1475 85),(R u111 Z2413 111),Z3632⟩,⟨Z724,(R Z1656 u128 128),(R u120 Z2680 120),Z3888⟩,⟨(R Z985 u81 81),Z1865,(R u121 Z2934 121),(R Z4020 u20 20)⟩,⟨(R u120 Z1217 120),(R u57 Z2076 57),(R u64 (R (R Z3286 u56 56) u63 63) 64),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4103,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u120 Z1226 120),(R u121 Z2102 121),Z3321⟩,⟨Z403,(R u85 Z1488 85),(R u127 (R u111 Z2418 111) 127),Z3658⟩,⟨(R u12 Z778 12),(R u37 (R u1 Z1678 1) 37),(R u120 Z2685 120),Z3901⟩,⟨Z1021,Z1870,(R u121 Z2940 121),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1282 u81 81),(R Z2169 u110 110),Z3380⟩,⟨(R Z511 u76 76),Z1527,(R u121 Z2516 121),Z3722⟩,⟨Z797,Z1751,Z2753,Z3947⟩,⟨(R u85 Z1068 85),(R u37 Z1910 37),(R u121 Z3027 121),Z4043⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4145,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1364 u28 28) u59 59),Z2263,Z3517⟩,⟨Z554,Z1547,Z2592,Z3810⟩,⟨Z883,Z1782,(R u120 Z2838 120),Z3968⟩,⟨(R u85 Z1111 85),(R u111 (R u101 Z1995 101) 111),(R Z3129 u63 63),Z4062⟩⟩,⟨⟨Z262,(R u92 Z1433 92),Z2336,Z3579⟩,⟨(R Z670 u69 69),(R u127 Z1599 127),Z2647,Z3864⟩,⟨Z956,Z1834,(R (R u120 Z2911 120) u128 128),Z3995⟩,⟨(R u85 Z1168 85),(R u120 Z2051 120),(R (R Z3207 u110 110) u128 128),Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4107,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1235,Z2117,Z3327⟩,⟨(R Z429 u10 10),Z1500,(R u127 (R u111 Z2427 111) 127),Z3668⟩,⟨(R u12 Z783 12),(R u101 (R u65 Z1704 65) 101),(R u120 Z2690 120),Z3908⟩,⟨(R u92 Z1026 92),(R u101 Z1890 101),(R u121 Z2945 121),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4128,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3436⟩,⟨(R u12 Z516 12),Z1533,Z2557,Z3759⟩,⟨Z811,Z1755,(R u120 Z2790 120),Z3951⟩,⟨(R u21 Z1079 21),(R u101 Z1932 101),(R u127 (R u121 Z3037 121) 127),Z4048⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4151,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u92 Z1368 92),(R Z2273 u76 76),Z3524⟩,⟨(R Z560 u76 76),Z1570,(R Z2615 u59 59),Z3823⟩,⟨(R Z904 u20 20),Z1798,(R u120 Z2842 120),Z3972⟩,⟨(R u21 Z1130 21),(R u111 (R u101 Z1999 101) 111),(R u127 (R u121 Z3143 121) 127),Z4067⟩⟩,⟨⟨Z288,(R u92 (R Z1443 u76 76) 92),Z2343,Z3610⟩,⟨(R Z694 u10 10),(R u64 Z1616 64),Z2661,Z3872⟩,⟨Z969,(R Z1843 u44 44),(R u57 Z2927 57),Z4003⟩,⟨Z1180,(R u120 Z2056 120),(R u127 (R u111 Z3254 111) 127),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4112,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1248 57),(R (R Z2142 u10 10) u58 58),Z3337⟩,⟨Z455,Z1511,(R u64 Z2451 64),Z3708⟩,⟨Z787,Z1726,(R u37 (R u21 Z2710 21) 37),Z3915⟩,⟨(R u92 Z1032 92),(R u101 Z1895 101),(R u121 Z2976 121),Z4035⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1317 92),Z2250,Z3454⟩,⟨(R u12 Z520 12),Z1539,Z2573,Z3776⟩,⟨Z818,Z1760,(R u120 Z2794 120),Z3958⟩,⟨(R u21 Z1085 21),(R u101 Z1941 101),(R u121 Z3041 121),Z4053⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4158,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1393,(R u37 Z2285 37),Z3564⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1585,Z2630,Z3835⟩,⟨Z925,Z1808,(R u120 Z2888 120),Z3978⟩,⟨(R u21 Z1142 21),Z2020,(R u64 Z3161 64),Z4071⟩⟩,⟨⟨Z335,(R u21 Z1449 21),(R u111 Z2409 111),Z3616⟩,⟨Z714,(R u92 Z1644 92),Z2677,Z3879⟩,⟨Z981,Z1855,(R u121 Z2931 121),(R Z4017 u20 20)⟩,⟨Z1213,(R u57 Z2067 57),(R u64 Z3277 64),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4117,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1271 121),(R Z2165 u110 110),Z3352⟩,⟨Z504,Z1517,(R u111 Z2470 111),Z3715⟩,⟨Z792,Z1732,(R u101 (R u85 Z2736 85) 101),(R Z3943 u20 20)⟩,⟨(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2980 121),Z4039⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4139,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1339,Z2255,Z3495⟩,⟨Z528,Z1543,Z2588,Z3786⟩,⟨(R u21 (R u1 Z836 1) 21),Z1770,Z2804,Z3964⟩,⟨(R u85 Z1106 85),(R u37 Z1970 37),(R u92 Z3093 92),Z4057⟩⟩,⟨⟨Z183,(R u92 Z1425 92),(R u101 Z2320 101),Z3570⟩,⟨(R Z644 u5 5),(R u127 Z1592 127),Z2642,Z3860⟩,⟨(R Z932 u81 81),Z1818,(R (R u120 Z2906 120) u128 128),Z3985⟩,⟨(R u85 Z1156 85),(R u120 Z2045 120),Z3178,Z4076⟩⟩,⟨⟨Z366,(R u85 Z1478 85),(R u127 (R u111 Z2414 111) 127),Z3641⟩,⟨Z725,Z1659,Z2681,Z3892⟩,⟨(R Z988 u81 81),Z1866,(R u121 Z2935 121),(R Z4021 u20 20)⟩,⟨Z1219,(R u57 Z2080 57),(R u64 (R (R Z3288 u56 56) u63 63) 64),Z4097⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
