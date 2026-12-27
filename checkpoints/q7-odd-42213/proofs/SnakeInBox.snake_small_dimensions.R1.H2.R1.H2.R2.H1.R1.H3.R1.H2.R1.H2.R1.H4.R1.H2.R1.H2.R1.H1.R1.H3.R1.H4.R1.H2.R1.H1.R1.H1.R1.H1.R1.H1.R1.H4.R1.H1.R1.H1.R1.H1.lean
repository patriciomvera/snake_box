import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2695236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (lf 2214830097) (lf 9298023808194401697964) (lf 6376087639)) (node (node (lf 11342585993) (lf 3211631) (lf 11342585993) (lf 11342585993)) (lf 127005875314855) (lf 56630687883271) (lf 68727060930661)) (node (node (lf 29139004497941) (lf 131956428636256) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 16040714383) (lf 2007219)) (node (lf 10330320810210796666888) (lf 1499191) (lf 1108003719927611542) (lf 141304224555201))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (lf 53328528744465) (lf 4228309039) (lf 1585320401457348640)) (node (node (lf 918828892453732493) (lf 3506557) (lf 918828892453732493) (lf 918828892453732493)) (lf 97318121824421) (lf 13960265924) (lf 1080994217999302828)) (node (lf 117108525670547) (lf 91882494582086001678942224) (lf 16174948557) (lf 16443547829)) (node (lf 1946378259) (lf 4094124083) (lf 68725987057755) (lf 3416479))) (node (node (node (lf 4764917767) (lf 3342667) (lf 4764917767) (lf 4764917767)) (lf 1008911880453062800) (lf 1441187618913386528) (lf 194620404039779)) (node (node (lf 44533509398537) (lf 92369446043676) (lf 44533509398537) (lf 44533509398537)) (lf 4094042157) (lf 6241787981) (lf 131957436039342)) (node (lf 7822230220957885309060) (lf 132504104607889) (lf 12470404365078758055954) (lf 68726792364093)) (node (lf 33537319477269) (lf 68723839311931) (lf 105181121531399715726917660) (lf 3424537))) (node (node (node (lf 22541666164741) (lf 3342685) (lf 22541666164741) (lf 22541666164741)) (lf 125906229436549) (lf 55531042086981) (lf 7449927751)) (node (node (lf 10134659219) (lf 126456051843126) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 8707854109071898083468) (lf 132507057660081)) (node (lf 5838921751) (lf 12550824083) (lf 1098999269653364932) (lf 139104664527037)) (node (lf 121506840682637) (lf 106115557187741) (lf 139103053717661) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (lf 4362346521) (lf 35738356244535) (lf 778327)) (node (node (lf 15944059559941) (lf 3482023) (lf 15944059559941) (lf 15944059559941)) (lf 127005338427527) (lf 13893165191) (lf 68726792429613)) (node (node (lf 46732801155093) (lf 138553901154406) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715618958) (lf 53331750412305) (lf 2023603)) (node (lf 1261025489527685128) (lf 1396149973036613654) (lf 6376104027) (lf 141304157438144))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (lf 106113677893785) (lf 106115691405495) (lf 141302345490653)) (node (node (lf 3154255887) (lf 3408255) (lf 3154255887) (lf 3154255887)) (lf 96768366002340) (lf 13960265864) (lf 7584211047)) (node (lf 117108525703317) (lf 106114751783057) (lf 132505178579089) (lf 16577650871)) (node (lf 102814874558611) (lf 94905178124558541550665754) (lf 68725718605853) (lf 3383707))) (node (node (node (lf 13355786375) (lf 3391829) (lf 13355786375) (lf 13355786375)) (lf 29139809902597) (lf 141300197744817) (lf 7315693637)) (node (node (lf 6493974569610265067656) (lf 123155772080156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315365933) (lf 5167947789) (lf 62129856946257)) (node (lf 47830433718291) (lf 1466419) (lf 14698602707) (lf 14020088513050138345532)) (node (lf 51129237020685) (lf 68723839311925) (lf 123709890977949) (lf 3244315))) (node (node (node (lf 9731907719) (lf 3440993) (lf 9731907719) (lf 9731907719)) (lf 1026919682631049348) (lf 14295867589) (lf 1108016365720846534)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 5436465167) (lf 9445818464107209818288)) (node (lf 100615582834823) (lf 11363464594523139899412) (lf 9003002017000365523092) (lf 9445872513900345000124)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 9298154428528259072156) (lf 3457321)))) (node (node (node (node (lf 2483101701) (lf 3506487) (lf 2483101701) (lf 2483101701)) (lf 6510092321) (lf 4362592311) (lf 123160269373654)) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (lf 1035923583082487942) (lf 127008023109831) (lf 132507057823917)) (node (lf 46732801122309) (lf 62126769446959) (lf 12396716465226540220432) (lf 1859795)) (node (lf 88520954912905) (lf 855784546461073558) (lf 14832853147) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (lf 123708011454621) (lf 105015844192430) (lf 141302345375905)) (node (node (lf 113809185431687) (lf 85771570872336) (lf 113809185431687) (lf 113809185431687)) (lf 385069) (lf 745551) (lf 7449927727)) (node (lf 99516339626117) (lf 97318390276241) (lf 132506252353681) (lf 8389615675)) (node (lf 119857237680274) (lf 12819325083) (lf 68725987057741) (lf 3244303))) (node (node (node (lf 11208417415) (lf 3359063) (lf 11208417415) (lf 11208417415)) (lf 10773348923201055662084) (lf 141300197630113) (lf 1099008066820260036)) (node (node (lf 7674638256168252850312) (lf 138548935098396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906250925) (lf 15906513101) (lf 141303419363565)) (node (lf 30238247673863) (lf 3959873587) (lf 1531274456545771588) (lf 141304224768189)) (node (lf 85837127663781805736280076) (lf 33538661785629) (lf 123709890928845) (lf 3391773))) (node (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (lf 56628540153895) (lf 14295801989) (lf 1108016365720617126)) (node (node (lf 1220629) (lf 117661971955796) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 7449731087) (lf 1007667)) (node (lf 118209782145159) (lf 11363464594523139899412) (lf 1540282755446358038) (lf 210014909087838)) (node (lf 4228128791) (lf 106115557073053) (lf 6510338139) (lf 3244331)))) (node (node (node (node (lf 4630683653) (lf 3277117) (lf 4630683653) (lf 4630683653)) (lf 35736342732817) (lf 532543) (lf 1843297)) (node (node (lf 112710479093893) (lf 3375485) (lf 112710479093893) (lf 112710479093893)) (lf 22542605918217) (lf 1035945575865442438) (lf 139104127590605)) (node (lf 86321931657363) (lf 35737416572945) (lf 132506252353743) (lf 16980549861)) (node (lf 84122707067016) (lf 1107989974220062870) (lf 16846119067) (lf 3293443))) (node (node (node (lf 1543577607) (lf 3195211) (lf 1543577607) (lf 1543577607)) (lf 123708011454609) (lf 1441187619047702576) (lf 9445746397716005126304)) (node (node (lf 113261375783055) (lf 92369177608216) (lf 113261375783055) (lf 113261375783055)) (lf 1532079) (lf 1794255) (lf 132507192058031)) (node (lf 6641530511650192507012) (lf 132503030833297) (lf 6107603027) (lf 16980598971)) (node (lf 33537051025429) (lf 9224227824150620029082) (lf 51132995575837) (lf 3178773))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 9445602264933595480224) (lf 9003074083391570215076)) (node (node (lf 5570207763) (lf 1474612) (lf 5570207763) (lf 5570207763)) (lf 12684992653) (lf 13758931085) (lf 141303419363505)) (node (lf 5838659603) (lf 12550840499) (lf 1531274456545656852) (lf 141304224653533)) (node (lf 121506840682651) (lf 95507501207548606221221916) (lf 123709890863261) (lf 3359007))) (node (node (node (lf 10268778629) (lf 3309929) (lf 10268778629) (lf 10268778629)) (lf 100617059377319) (lf 125908377182341) (lf 7584145449)) (node (node (lf 29139004465171) (lf 1736788) (lf 29139004465171) (lf 29139004465171)) (lf 11879702671) (lf 14966972615) (lf 2023669)) (node (lf 963870385950048390) (lf 1098981675319574676) (lf 135804653068439) (lf 210014103650366)) (node (lf 10551960982613844508686) (lf 139100905971885) (lf 6510338127) (lf 3178801))))) (node (node (node (node (node (lf 141838207991812) (lf 3424565) (lf 141838207991812) (lf 141838207991812)) (lf 4362346525) (lf 9298023808194401632412) (lf 778331)) (node (node (lf 11342651529) (lf 3285391) (lf 11342651529) (lf 11342651529)) (lf 127004935774343) (lf 1468229558850871302) (lf 68727060930637)) (node (node (lf 46731190542357) (lf 1835104) (lf 46731190542357) (lf 46731190542357)) (lf 12819226767) (lf 8781650092566125265038) (lf 2056439)) (node (lf 10330320810210796666888) (lf 1396149973036711974) (lf 1108007568553853078) (lf 141303419248833))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (lf 53330676293657) (lf 4228309039) (lf 12986944728738600452128)) (node (node (lf 918828892453707908) (lf 3539325) (lf 918828892453707908) (lf 918828892453707908)) (lf 92919941079177) (lf 114362498449544) (lf 1135039063399170220)) (node (lf 117110136283283) (lf 106114751783081) (lf 14027432081) (lf 16443416757)) (node (lf 3959660571) (lf 4094124059) (lf 53332555816989) (lf 3449251))) (node (node (node (lf 9597689991) (lf 3178833) (lf 9597689991) (lf 9597689991)) (lf 1351717) (lf 106115691421857) (lf 15504023779)) (node (node (lf 82209907429036952849055752) (lf 98966515908636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7315267629) (lf 5436448781) (lf 131407076245678)) (node (lf 1237015) (lf 7084346957107568115856) (lf 14430150867) (lf 1711436586065690716)) (node (lf 51129505521685) (lf 68723570860085) (lf 105181121517887267174711324) (lf 3473689))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (lf 810742502202318980) (lf 55531042021381) (lf 61029808365639)) (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 1695823) (lf 1153054011731837136)) (node (lf 47832446984199) (lf 1482805) (lf 990909030104334484) (lf 139104127525053)) (node (lf 121508719763613) (lf 139101174472891) (lf 139103053652125) (lf 3326247)))) (node (node (node (node (lf 9798992004) (lf 3408183) (lf 9798992004) (lf 9798992004)) (lf 6509830169) (lf 4362592315) (lf 778319)) (node (node (lf 24740957921293) (lf 3359091) (lf 24740957921293) (lf 24740957921293)) (lf 127005875298439) (lf 15503909063) (lf 13429734148748914294828)) (node (node (lf 29139004465157) (lf 1966192) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 62128917192781) (lf 2056419)) (node (lf 1261025489527668744) (lf 11437260579116744491030) (lf 6376087635) (lf 141303352131776))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (lf 123705863938201) (lf 106115691372719) (lf 123710025212065)) (node (node (lf 5301739535) (lf 3441023) (lf 5301739535) (lf 5301739535)) (lf 92919873962120) (lf 13960249480) (lf 7584211023)) (node (lf 99516071190661) (lf 132504104607919) (lf 16175079633) (lf 2056315)) (node (lf 120407060603027) (lf 12819341499) (lf 53332555767885) (lf 3178761))) (node (node (node (lf 10134610055) (lf 3424597) (lf 10134610055) (lf 10134610055)) (lf 55528894308389) (lf 141300197744801) (lf 6778560549)) (node (node (lf 7674566190327676371080) (lf 126454307012636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686309) (lf 7315628109) (lf 7584211025)) (node (lf 1677910023) (lf 3691421747) (lf 14430134419) (lf 14020088513050138345532)) (node (lf 51131384569877) (lf 35738221912093) (lf 139103053766869) (lf 3277083))) (node (node (node (lf 92919001325703) (lf 3473761) (lf 92919001325703) (lf 92919001325703)) (lf 1368103) (lf 15369609413) (lf 1108016365720846502)) (node (node (lf 12013723795) (lf 125357211287616) (lf 12013723795) (lf 12013723795)) (lf 4228243495) (lf 6375989319) (lf 1153054011731607728)) (node (lf 118207768879239) (lf 1387141674136125476) (lf 1098999269653250196) (lf 9445872513899808129212)) (node (lf 8117414157133615939724) (lf 106115557138605) (lf 1826911) (lf 3522857)))) (node (node (node (node (lf 4630585349) (lf 3522871) (lf 4630585349) (lf 4630585349)) (lf 18143888220177) (lf 4362592311) (lf 123160269373646)) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (lf 1035927981531652230) (lf 118211393151111) (lf 139104396091597)) (node (lf 83417800140907063963435012) (lf 35737416605737) (lf 15101206735) (lf 1859763)) (node (lf 720660063086346376) (lf 1107989974220161190) (lf 14967070931) (lf 3227907))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106113677861009) (lf 1581121) (lf 1153045214564942032)) (node (node (lf 113811198713999) (lf 123154966773776) (lf 113811198713999) (lf 113811198713999)) (lf 163831125229612) (lf 181425459019852) (lf 7449731119)) (node (lf 117108525670533) (lf 132503030833321) (lf 8855446076609906966672) (lf 1007707)) (node (lf 119859250954395) (lf 16845889723) (lf 53332555702301) (lf 3457297))) (node (node (node (lf 13355901063) (lf 3408215) (lf 13355901063) (lf 13355901063)) (lf 99517413531813) (lf 869299194305052832) (lf 1099008066820260004)) (node (node (lf 7674638256168252833928) (lf 100066832859176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992677) (lf 14027432077) (lf 132507192107217)) (node (lf 47830433718279) (lf 3691405331) (lf 1531274456545771540) (lf 139105067180253)) (node (lf 85837127663781805736230924) (lf 68723570810925) (lf 139103322218709) (lf 3440925))) (node (node (node (lf 92918464454789) (lf 3228003) (lf 92918464454789) (lf 92918464454789)) (lf 56628540203047) (lf 15369543813) (lf 9076870067985174806694)) (node (node (lf 15944596496403) (lf 123159530176596) (lf 15944596496403) (lf 15944596496403)) (lf 7449468943) (lf 14027448519) (lf 811091)) (node (lf 819738705199775878) (lf 1387141674136010772) (lf 1540278906820018198) (lf 210014909087806)) (node (lf 6375858209) (lf 139101174472877) (lf 53332690001999) (lf 3260715)))) (node (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (lf 53328528777233) (lf 4228341815) (lf 53332690051153)) (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (lf 3288670247) (lf 14027382981) (lf 139104127590573)) (node (lf 99516071190675) (lf 62126769446953) (lf 123709085573265) (lf 16980549845)) (node (lf 87971199107208) (lf 9076653868811560468630) (lf 9224371956933029675162) (lf 3326211))) (node (node (node (lf 1543626759) (lf 3244363) (lf 1543626759) (lf 1543626759)) (lf 864779649611399312) (lf 1441187619047702560) (lf 1153045214564843680)) (node (node (lf 113261375774854) (lf 116558433779736) (lf 113261375774854) (lf 113261375774854)) (lf 12483674284) (lf 14631420108) (lf 132507191861423)) (node (lf 7822122132367603810436) (lf 106114751733905) (lf 5704933395) (lf 16846119099)) (node (lf 51129237069845) (lf 1548349) (lf 68725718556701) (lf 3277077))) (node (node (node (lf 13745036271623) (lf 3391835) (lf 13745036271623) (lf 13745036271623)) (lf 125906229469349) (lf 1153027620231053472) (lf 1099008066820014244)) (node (node (lf 1812127763) (lf 116560447045686) (lf 1812127763) (lf 1812127763)) (lf 15906349229) (lf 15906611405) (lf 132507191877809)) (node (lf 47832446984211) (lf 12148170899) (lf 121510330785941) (lf 141304224653501)) (node (lf 88521223348365) (lf 95509714830349899919622172) (lf 139103322218653) (lf 3440927))) (node (node (node (lf 11342520453) (lf 3342697) (lf 11342520453) (lf 11342520453)) (lf 96218610196615) (lf 1026937276964839556) (lf 7584129065)) (node (node (lf 46731190509587) (lf 138552693194836) (lf 46731190509587) (lf 46731190509587)) (lf 16040468655) (lf 16040714439) (lf 2056437)) (node (lf 1253401) (lf 1098977826827436180) (lf 1108007568553951430) (lf 1720442135247568958)) (node (lf 10551960982613844475918) (lf 139100905971869) (lf 6510338127) (lf 3326257))))) (node (node (node (node (node (lf 1106053) (lf 3506485) (lf 1106053) (lf 1106053)) (lf 6509830173) (lf 9298010295745849426076) (lf 6376054863)) (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 100617059360903) (lf 14430101703) (lf 68727060930605)) (node (node (lf 29138736029701) (lf 1867876) (lf 29138736029701) (lf 29138736029701)) (lf 16040583343) (lf 1712209) (lf 2023651)) (node (lf 1261025489527685140) (lf 1396149973036711958) (lf 9076798001593970114710) (lf 141304157569248))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (lf 53330676293649) (lf 516151) (lf 1585320401457250336)) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (lf 97318121808009) (lf 114362498449544) (lf 1135037413527748780)) (node (lf 86321931657349) (lf 97318524493969) (lf 132506252353741) (lf 16577781975)) (node (lf 6107144219) (lf 4228341811) (lf 68725718605909) (lf 3514795))) (node (node (node (lf 10134560903) (lf 3277139) (lf 10134560903) (lf 10134560903)) (lf 29140078370853) (lf 141300197744829) (lf 15436906723)) (node (node (lf 97317584773257) (lf 100066027552796) (lf 97317584773257) (lf 97317584773257)) (lf 4094009381) (lf 6241755205) (lf 1974385)) (node (lf 1677910035) (lf 8855301943827497320616) (lf 14698586323) (lf 1711436586065690684)) (node (lf 51131384602653) (lf 35738221977645) (lf 123709890978005) (lf 3490073))) (node (node (node (lf 9740061023700435124228) (lf 3375457) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1026915284316102788) (lf 1459212463857246212) (lf 131407143526599)) (node (node (lf 12013707411) (lf 1490998) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 5436465223) (lf 1153054011731837104)) (node (lf 100615582834835) (lf 33538661834789) (lf 1098999269653364884) (lf 9445872513900345131228)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 8265136760400524181660) (lf 3375401)))) (node (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (lf 4362346513) (lf 4362592315) (lf 123710025195735)) (node (node (lf 42333143965709) (lf 3391859) (lf 42333143965709) (lf 42333143965709)) (lf 819750800968704134) (lf 14430036103) (lf 139104396091621)) (node (node (lf 46731190509573) (lf 2064508) (lf 46731190509573) (lf 46731190509573)) (lf 35737416622121) (lf 53331750395921) (lf 2056403)) (node (lf 88520954929301) (lf 105015642841239) (lf 104576584825608357357961242) (lf 3162371))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (lf 106113677893777) (lf 864796144299327662) (lf 123710025113761)) (node (node (lf 9961593105863934074886) (lf 3506559) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 96768366002312) (lf 647245) (lf 7584210991)) (node (lf 117108257235077) (lf 132503030849681) (lf 15101206673) (lf 1024123)) (node (lf 120409073885339) (lf 12685107355) (lf 68725987057749) (lf 3293453))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (lf 55528894341157) (lf 106115557105825) (lf 13134568224772871192612)) (node (node (lf 7674638247921714299016) (lf 131951865233436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685025453) (lf 14027432133) (lf 62129856716849)) (node (lf 3691192343) (lf 3959857203) (lf 14698569875) (lf 1711436585126035516)) (node (lf 51131384569869) (lf 68723839311917) (lf 121510733455517) (lf 3293467))) (node (node (node (lf 10268778631) (lf 3490145) (lf 10268778631) (lf 10268778631)) (lf 30239724216359) (lf 13758931077) (lf 1071983720075411622)) (node (node (lf 14161207443) (lf 126456722931776) (lf 14161207443) (lf 14161207443)) (lf 3154436111) (lf 7449731143) (lf 1153054011597390000)) (node (lf 118209782161559) (lf 1387141674136125460) (lf 1761367) (lf 9335178535360133824700)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 53332690034775) (lf 3162411)))) (node (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (lf 35736342732825) (lf 4362592303) (lf 123160269340878)) (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 127007486173319) (lf 139104396091565)) (node (lf 83418980732527781374738436) (lf 35737416605713) (lf 16174948559) (lf 1728691)) (node (lf 720660063086346376) (lf 1107989974220161174) (lf 16846151899) (lf 3252619))) (node (node (node (lf 1105927) (lf 3342663) (lf 1105927) (lf 1105927)) (lf 123705863905425) (lf 35738356260897) (lf 1013431976714698912)) (node (node (lf 95667176464518) (lf 1179664) (lf 95667176464518) (lf 95667176464518)) (lf 1433773) (lf 1695949) (lf 13503521126143398363182)) (node (lf 117110136348821) (lf 106114751766673) (lf 1728595) (lf 1007675)) (node (lf 119859250946194) (lf 12550824091) (lf 68725987057693) (lf 3522833))) (node (node (node (lf 13356032135) (lf 3424599) (lf 13356032135) (lf 13356032135)) (lf 95119098552453) (lf 1153027620231151792) (lf 1062975421309026468)) (node (node (lf 1204243) (lf 1376296) (lf 1204243) (lf 1204243)) (lf 11611185293) (lf 14832738501) (lf 132507192107185)) (node (lf 47832447000599) (lf 11289668611578937106450) (lf 1531270608053633044) (lf 141304224719085)) (node (lf 88521223397525) (lf 68723570810909) (lf 123709890928797) (lf 3490077))) (node (node (node (lf 9731907717) (lf 3391845) (lf 9731907717) (lf 9731907717)) (lf 56628540137479) (lf 125908377247941) (lf 7584145509)) (node (node (lf 29138736029715) (lf 125358553464916) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 14966989007) (lf 679987)) (node (lf 963853893275631750) (lf 846776247694688404) (lf 1540282755446259734) (lf 210014908956734)) (node (lf 4228079639) (lf 139101174472861) (lf 6510338135) (lf 3309867)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3375425) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 53330676293661) (lf 4228341815) (lf 1585320401457348688)) (node (node (lf 918820095555379332) (lf 3416479) (lf 918820095555379332) (lf 918820095555379332)) (lf 2751766537) (lf 13356277897) (lf 130307497500845)) (node (lf 117108257235091) (lf 62125695639569) (lf 132505178595473) (lf 16980549813)) (node (lf 87971199090824) (lf 1531963) (lf 1810525) (lf 3350935))) (node (node (node (lf 2617368583) (lf 3260747) (lf 2617368583) (lf 2617368583)) (lf 1008894837687255184) (lf 11806208975238779502624) (lf 1153045214430625952)) (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 1679437) (lf 131407143362735)) (node (lf 7822230220957885309074) (lf 132504104607913) (lf 6107619411) (lf 138555311210682)) (node (lf 51129237069837) (lf 35738222026805) (lf 68725718491165) (lf 3375385))) (node (node (node (lf 22541666164743) (lf 3178845) (lf 22541666164743) (lf 22541666164743)) (lf 125905424130181) (lf 1153027620096835744) (lf 1892455)) (node (node (lf 5570224147) (lf 123157516910646) (lf 5570224147) (lf 5570224147)) (lf 15906218125) (lf 14832738445) (lf 141303419347153)) (node (lf 3691175943) (lf 12550856883) (lf 121510330671253) (lf 141304224522429)) (node (lf 121506840682645) (lf 95509714816837451367415836) (lf 139103053717709) (lf 3490079))) (node (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (lf 127005338443943) (lf 1630279) (lf 197919610028072)) (node (node (lf 46732801122323) (lf 123159664394326) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 16040845519) (lf 2007267)) (node (lf 18143619768341) (lf 9002857884217955877012) (lf 999917328870719638) (lf 141304224686305)) (node (lf 1318945) (lf 139100905906333) (lf 794719) (lf 3227955))))) (node (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (lf 2214797329) (lf 1564735) (lf 6376054863)) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (lf 127005875364007) (lf 15503843527) (lf 68726792429645)) (node (node (lf 46730922074117) (lf 1884262) (lf 46730922074117) (lf 46730922074117)) (lf 16040452239) (lf 62128917192783) (lf 2023635)) (node (lf 1261021641035644936) (lf 1396146124410372118) (lf 1794139) (lf 141304157569216))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (lf 88521223381137) (lf 516143) (lf 1585320401323032608)) (node (node (lf 1140973575) (lf 3383707) (lf 1140973575) (lf 1140973575)) (lf 792726454291169416) (lf 13289160840) (lf 1957999)) (node (lf 99516339658901) (lf 132503030849705) (lf 123709085556881) (lf 16577781943)) (node (lf 10404369013426366930962) (lf 4228341787) (lf 51133398294557) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3375445) (lf 11208302727) (lf 11208302727)) (lf 55528357437477) (lf 106115691323553) (lf 1876069)) (node (node (lf 114910844690577) (lf 116558702215196) (lf 114910844690577) (lf 114910844690577)) (lf 7315234853) (lf 7315497029) (lf 7584211053)) (node (lf 30238247673875) (lf 8855234388183685070992) (lf 14295916691) (lf 1711436586065559612)) (node (lf 33537050976269) (lf 35738221977629) (lf 139103322218715) (lf 3522841))) (node (node (node (lf 92918464454791) (lf 3408225) (lf 92918464454791) (lf 92918464454791)) (lf 1026919682362613892) (lf 1459221259950268420) (lf 131407143297191)) (node (node (lf 14161191059) (lf 116561118134336) (lf 14161191059) (lf 14161191059)) (lf 3288719375) (lf 7449747535) (lf 1085498367919390896)) (node (lf 118207768879251) (lf 33538661720085) (lf 1098995421161226388) (lf 9445872513900345131196)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 9298167940976811278492) (lf 3424553)))) (node (node (node (node (lf 1409359877) (lf 3473719) (lf 1409359877) (lf 1409359877)) (lf 6509830161) (lf 35738356211759) (lf 123710025162959)) (node (node (lf 9887797121270329483268) (lf 3506547) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1035927981531660455) (lf 15503777927) (lf 132507057823949)) (node (lf 46732801187861) (lf 35737416622097) (lf 62128917192721) (lf 2056371)) (node (lf 88520954929289) (lf 105015642742935) (lf 14967087323) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (lf 123705863938193) (lf 105565935583406) (lf 141302345490593)) (node (node (lf 96216999387271) (lf 3539327) (lf 96216999387271) (lf 96216999387271)) (lf 96768365985928) (lf 745549) (lf 7449927759)) (node (lf 117110136316053) (lf 106114751766697) (lf 16174948497) (lf 8389615707)) (node (lf 102265051635858) (lf 16845873339) (lf 53332555767837) (lf 3211535))) (node (node (node (lf 13355835527) (lf 3539285) (lf 13355835527) (lf 13355835527)) (lf 55528894275589) (lf 141300197728417) (lf 130307497435301)) (node (node (lf 7674638256168252850316) (lf 1277980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686285) (lf 14832771277) (lf 13577312605488510795824)) (node (lf 5838675991) (lf 3557187603) (lf 1744981) (lf 141304224768237)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 139103053766813) (lf 3326235))) (node (node (node (lf 11342520455) (lf 3514795) (lf 11342520455) (lf 11342520455)) (lf 30239321546759) (lf 15369674949) (lf 1108012517094375590)) (node (node (lf 7748434236364146507923) (lf 1572928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 7449862223) (lf 1007699)) (node (lf 118209782145171) (lf 1387137825643986964) (lf 1540282755446358086) (lf 9445872510601273245884)) (node (lf 8117414157133615890572) (lf 139101174472885) (lf 6510338139) (lf 3195179)))) (node (node (node (node (lf 2483200005) (lf 3178813) (lf 2483200005) (lf 2483200005)) (lf 53328528777241) (lf 4362592303) (lf 122610177982670)) (node (node (lf 95118293049477) (lf 3219847) (lf 95118293049477) (lf 95118293049477)) (lf 26940786663461) (lf 127008023044231) (lf 132507057627309)) (node (lf 83418980840616371454885892) (lf 62126769446957) (lf 14027448465) (lf 9224480056518695862450)) (node (lf 87971199107220) (lf 1107986125593821334) (lf 14967070875) (lf 3260675))) (node (node (node (lf 1006706695) (lf 3162443) (lf 1006706695) (lf 1006706695)) (lf 123708011454617) (lf 11806208975238779502624) (lf 1153045214564941984)) (node (node (lf 113259362508934) (lf 85772107743256) (lf 113259362508934) (lf 113259362508934)) (lf 1532077) (lf 1794253) (lf 132507192058063)) (node (lf 117110136283269) (lf 132504104607917) (lf 5839167571) (lf 16980599003)) (node (lf 1286173) (lf 16845856923) (lf 68725718556749) (lf 3522835))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125905692598437) (lf 1153027620231151776) (lf 1099004218327990436)) (node (node (lf 1543675923) (lf 116560312827956) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 15906480325) (lf 141303419363537)) (node (lf 3691175955) (lf 12282405043) (lf 12544200348022960848916) (lf 141304224719069)) (node (lf 103914654638235) (lf 68723570745373) (lf 139103322218701) (lf 3522845))) (node (node (node (lf 92919001325701) (lf 3211625) (lf 92919001325701) (lf 92919001325701)) (lf 10847144907794660253702) (lf 125907840311429) (lf 6913040425)) (node (node (lf 46730922074131) (lf 126458065109076) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 16040730831) (lf 1666398938913718322)) (node (lf 7896026202252887867526) (lf 1098981675319574692) (lf 12617996332616565440534) (lf 1720442135247568958)) (node (lf 10551960982613844508694) (lf 103915996946589) (lf 6510338135) (lf 3326251)))) (node (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (lf 35736342700049) (lf 516155) (lf 12986944728738600452128)) (node (node (lf 918828891648401540) (lf 3441021) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920688686960707141640) (lf 14027382921) (lf 139104127393965)) (node (lf 99516339626131) (lf 62126769446929) (lf 15101206733) (lf 16443547861)) (node (lf 1269787) (lf 4228358203) (lf 53332555817045) (lf 3375365))) (node (node (node (lf 2617434119) (lf 3293515) (lf 2617434119) (lf 2617434119)) (lf 1008911880453062808) (lf 1441187619047604256) (lf 6913040483)) (node (node (lf 44533509398543) (lf 1245208) (lf 44533509398543) (lf 44533509398543)) (lf 3288703013) (lf 5436448837) (lf 131957436235982)) (node (lf 7822230220957683957892) (lf 132503030800529) (lf 5839151123) (lf 2072701)) (node (lf 51131384569883) (lf 35738222026781) (lf 105180088500219139439820828) (lf 3408153))) (node (node (node (lf 13745036271621) (lf 3277149) (lf 13745036271621) (lf 13745036271621)) (lf 125906229502117) (lf 1613893) (lf 6913024039)) (node (node (lf 82814444134824463330082835) (lf 125356540198966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488437388) (lf 15906480269) (lf 141303419347121)) (node (lf 5838659591) (lf 12282388627) (lf 134704470204565) (lf 139104664527069)) (node (lf 103914654638221) (lf 106115557187765) (lf 121510330736797) (lf 3522847))) (node (node (node (lf 10268844169) (lf 3309933) (lf 10268844169) (lf 10268844169)) (lf 100616656707719) (lf 56630687948871) (lf 1941613)) (node (node (lf 15944596496389) (lf 1753174) (lf 15944596496389) (lf 15944596496389)) (lf 11745419407) (lf 14966972559) (lf 2007251)) (node (lf 18143619751945) (lf 1098981675319459988) (lf 1108007568553951382) (lf 141304224686273)) (node (lf 2214830105) (lf 7084401006900703232156) (lf 6376087639) (lf 3375413))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x80c487c4110875 0x1db42f088ce9223 0xe62489c3bb078e 0x21a21c8c3910e12) (w 0x18841ccc7c11126 0x245608485ad030a 0xdd61ba870106fd 0xdd248bc3570729)) (q (w 0x1dd248cc13104b2 0x2476212891b8e5a 0x79248fc5370ae1 0x1dd2490c2d305aa) (w 0x227443a49238dde 0x1ea4428857490eb 0x249e0c489258f7a 0x136404f49298bee))) (q (q (w 0x1dbc37d876a9257 0x1dbe2fb85748ed7 0xd2c496c10906d9 0x24c61f68378925f) (w 0x2022499c8a710a1 0x24de3de8935914e 0x24e61a58185070a 0x17f448e493b8212)) (q (w 0x24fe44e889a927b 0x18843a1894190ce 0x251634385b11287 0x136626c84d503d9) (w 0x195632a86fd0cb5 0x196e38487130cd5 0x1dca4a3c1550309 0x2c406649498d52)))) (q (q (q (w 0x6ba058c4bb0146 0x6d20eac1d501c6 0x252e0f381ef075a 0x15c44a6c9330f79) (w 0x1dd43788384929f 0x1e94455881112a3 0x254e42a88570f46 0x158a4aac6f50ae1)) (q (w 0x15922b1c56b0dfe 0x1c6c3b2856b8e1a 0x25661a5838492af 0xd7c216495b82c2) (w 0x14dc2a9442d86c2 0x257e45388a492bb 0x1d1c3ba89619132 0x2596396860912c7))) (q (q (w 0x58430489530ae1 0x1c1c2c149678a6e 0x183c242857d8afa 0x85408181808b07) (w 0x25ae238856692d3 0x4041b6496d826e 0x1dbe0a7876e92df 0x25c63d488a50ef1)) (q (w 0x1d924b9c71d1219 0x22743e849758e06 0x25de09785648fa3 0x25e621b89711039) (w 0x25ee42888a7108d 0x74c40188930fa5 0x227440f436986d2 0x20e644b883892fb))))) (q (q (q (q (w 0x21924bfc52b0c65 0x260e4528981914e 0x25ec2aa49858c4a 0x222c37b49878ade) (w 0x22943ba488b8f52 0x200a4c4c81d0f52 0x123402b498b9126 0x263e49a87fe931b)) (q (w 0x26463d488a50ee1 0x219c4c9c89d1091 0x26064c08850932b 0x25c443249978ade) (w 0x266e437886c9333 0x267e312899d904a 0x10dc4d0c97d1001 0x269639483949347))) (q (q (w 0x1dc24d3c48b0b01 0x224c42549a98e5a 0x1e94402836e9357 0x1bbc3b849ad909a) (w 0x26c64c28774935f 0x1dca4d9c4690ac1 0x1c8c4bb49b58e5a 0x26de246857c92ef)) (q (w 0x1cb44dcc4130ee9 0x26f6453881c9377 0x10fa4dfc52b0951 0x270645287a9103a) (w 0x24d440e49c38ee6 0x20844c58372938b 0x4bc46349c7886e 0x1c241bc49c99186)))) (q (q (q (w 0x273619782ba9397 0x10fa4e7c4690ac5 0xcf422e49d18826 0x275626f876c93a7) (w 0xdba4ebc52b0c79 0x4bc47c49d98696 0x1a343b549db91b2 0x1c04387876693bb)) (q (w 0x1f563d287d493bf 0x20fa4f0c71b11f1 0xacc25987f510c6 0x279638e88d893c7) (w 0x48c4f3c35b06f1 0x27ae19e845493d3 0x1da24f6c48d0015 0x27c638e89ef87de))) (q (q (w 0x1fde159879d0fed 0x16024f9c9230aad 0x150c2b249f58dfe 0x27e613f839093ef) (w 0x1da24fdc35f0729 0x15ba4fec3fb0e3a 0x1ce415d49ff88fa 0x280e2fa86249403)) (q (w 0x281631189831239 0x2724093812911ad 0x2726354877891af 0x281e2f0871b0ac9) (w 0x282625384cd0951 0x2002505c2cb0575 0x1bfc3b44a0d913a 0x2846349876a941f)))))) (q (q (q (q (q (w 0x21bc4024a138bc6 0x26b42aa4a15909a 0x177c0908562935b 0x165c3094a1788d2) (w 0x286e1fd83789433 0x229250ec2790721 0x27043bc4a1f937a 0x288e4d084409443)) (q (w 0x28961978253055d 0xaba513c86f1099 0x8a44744a29867a 0x18bc3b448e98456) (w 0x28b633f876a9457 0x652517c60d136d 0x1ccc3ba4a318456 0x28d634686e29467))) (q (q (w 0xe5a51bc77d0a56 0x1dd251cc7070e2a 0x1cdc2cd4a3b8de2 0x28fe2eb8632947b) (w 0xaca520c6f50aa9 0xa0c15647f58fea 0x291627d86c29487 0x12ea523c7830dd5)) (q (w 0x13e42c78a4989aa 0x1d92525c63b0c7a 0x6ac2cd4a4d8e02 0x1a9c3bc4a4f8a9a) (w 0x14ac19e86ea94a3 0x1dd4378836e94a7 0x1e84452880114ab 0x295e40e881f0f52)))) (q (q (q (w 0x229452cc9230ae1 0xab252dc7a910a2 0x5e415d80510646 0x297651280eb06b2) (w 0x297e11481270339 0xe5a530c5b503a5 0x1c7450d4a638e52 0xcf41564a1b86ae)) (q (w 0x8a41fa845c94cb 0x29a64e2843a94cf 0xdb44c5c98b113d 0x4042da83d50e8e) (w 0x29b61a58a6b8e5a 0xdcc537c98b0e8d 0xc6c511837294e3 0x207c4874a738496))) (q (q (w 0xd2c1b688010f42 0x29de2da874694eb 0x65253cc5df139d 0x227c3a34a7b80fe) (w 0x29f640187a30e5a 0x188a53fc72d0e8d 0x1fc0cd4a818436 0x2a164b087449507)) (q (w 0x22963d488a51235 0xe0a543c72d12c5 0x1ea44048a898826 0x104c53483829013) (w 0x2a2e4be889a94d3 0x4940ce4a8d8876 0x2744404881c951f 0x2a4623786569013))))) (q (q (q (q (w 0x15ba549c73b0e2d 0x1ea44288a958bea 0x2a6637a836c952f 0x1ad425988391101) (w 0x2152440c4171073 0x2a764558a9b9126 0x84454fc419087d 0x22ac449880c9543)) (q (w 0x2a8e3ba8383101b 0x1fc4552c8910f25 0xb5c3514aa78006 0xaba554c6510cae) (w 0x2aae35182d105ae 0x1f9a556c3f90575 0xf9c55647e79126 0xc552883a955b))) (q (q (w 0x226c3a34aa58966 0x25043a34aaf8f42 0x2ace1a5836a9563 0x211a55ac8911075) (w 0x1a643284a97952e 0x2ae61dd843c956f 0x32a55dc34b0705 0xff415d4abd812a)) (q (w 0x260c3ba4abf87d2 0x10642fe89b09583 0x1e6e3ce879a9363 0x1c5a3cec35b01dd) (w 0x24cc44c4ac386ba 0x215e4378856958b 0x47c4f34ac79022 0x2b26395877493cf)))) (q (q (q (w 0x286a565c35d0575 0x10d448d4acd8262 0x226445586210e8e 0x21543d487a310ca) (w 0x1cb429b856f10a2 0x1cb43a144358b5a 0x21562098aba8f53 0x2b3e2d7810f0aa5)) (q (w 0x1cb42fe84251545 0x2b464a086269547 0x1882569c42908ad 0x26543104997932e) (w 0x2b5e546874695ab 0xdb456cc9a10875 0x2ac6558862095b7 0x2b7637582d10dc5))) (q (q (w 0x1a9256fc9810c41 0x1d1256ec6e315ba 0x2b1c1c34ae19516 0x2b96342874495c7) (w 0x1f1a494c14f1251 0x143c31247c78f4e 0x230e08188c295cf 0x154a574c9ab113d)) (q (w 0x2134575c7470dde 0x20143d187a5113e 0x1e4c00148039006 0x212c2a947938f2a) (w 0xdb444f86f50f46 0x154a3cac8030e8e 0x11523d1c537152e 0x154a425c2fd05ea))))))) (q (q (q (q (q (q (w 0xbd422c484d8dea 0x13443524a9785fa 0x622576c6e50dd6 0x15245494aef80c6) (w 0x2bc626387429527 0x2bce1438acb0729 0xdda57ac0f10ab1 0x1e9c3f54af786ae)) (q (w 0x204e3d388128fd7 0x201a4ecc10913b1 0x2a9c15947a78f4e 0x2a9e33f8742900f) (w 0xdb257cc25f15ed 0xaca57dc6f11006 0x2ba42a947f18fe2 0x1bbc3a14afd8e86))) (q (q (w 0x20ee41d84b295ff 0xaea580c3df0575 0x1d321fbc3f707ca 0x1bbc3a34b039516) (w 0x221e4448886960b 0x1efa583c70f06f9 0xde2584c801113a 0x4241b74b0b85a6)) (q (w 0x534212893a961b 0x230e08488c2961f 0x26e2588c09305bd 0x82c5874b138de2) (w 0x2c5e04881ee962b 0x2c663d088490ab1 0x189a58dc821087d 0x194a58ec18b0732)))) (q (q (q (w 0x5341c44b1f8d36 0x2c8e49b81889643 0xa592c9930f7d 0x2c823c6c78f0f1a) (w 0x21242a9478f884a 0x2ca63df8b278f42 0x1e8a595c5af0f45 0x22243f447a388fa)) (q (w 0x251c4a685728fd3 0x14dc54a4b2d82aa 0x2cc62d78620965f 0x15d221ac5f50869) (w 0x2c940c24b338286 0x226c53f4b358aa6 0x243c59bc81f0f42 0x2cee0a881889673))) (q (q (w 0x1f02494c20b1251 0x224e41087c19126 0xd741dc4b3d830a 0x2d062088388967f) (w 0xa7a5a1c5f5132d 0x25f44244b458486 0x62c584836e9093 0x26f64de885092fb)) (q (w 0x622584c34b070d 0x14142554b4780b2 0x2d2e36686249693 0x25925a6c4790cad) (w 0x224c0c44b4f884a 0x18825a9c44116a3 0x1e944368b558bea 0x1d1a3d2c441104a))))) (q (q (q (q (w 0x226c436c36d0de2 0x10ea3d0c7a11002 0x26043124801903e 0x11e42b1489b8aea) (w 0x151c1af871696af 0x1d26396874896b3 0x2d6e450880510d9 0x2caa5aec99d0c4d)) (q (w 0x6a42174b2b821e 0x1f9645387e496bf 0x259a5b0c5e10ac9 0x2b641b54b63884a) (w 0xf541028ab095b3 0x2d9e340874296cb 0x1c5a5b4c5430afd 0x1d121dac3b7076a))) (q (q (w 0x10021dbc68507a6 0x20c0ce4401875a 0x2c061f58b0096d7 0xdb2201c2d30805) (w 0x27141c44b6d931e 0x24dc0c24b6f887e 0x2dce574855096e3 0x159a59ecb3d0881)) (q (w 0x8542204b758a86 0x10643ba4b77879e 0x16ec3ca4b798c12 0x2ba43a34b7b87aa) (w 0x5345918b2096fb 0xbfc05d4b238826 0x40c2dd895c85ff 0x2e06070813a96ff)))) (q (q (q (w 0x1d9c38782cb06ed 0x2df42a94b8385a2 0x1cb45c2c5bb16fb 0x2e263548770970f) (w 0x278a5c5c5bb0aa5 0x10ba5c6c1a3034a 0x5d25c7c2b5056e 0x15ea5c8c007000a)) (q (w 0x18342bd4b938c1e 0x152c2c04b958a92 0x2e66394816f172f 0x21425cdc16f0015) (w 0x25ec2a947e58fca 0xfc415d4851923e 0x1f1c0c143e187c2 0x25ee594818287e3))) (q (q (w 0xadc1ac826506ed 0x2e76118845c9653 0x2e7e0298055072d 0x2bdc070802d0015) (w 0x1b025d0c35706f2 0xb540f74ba389f6 0x1abc35889e2974b 0x2ea6321866a974f)) (q (w 0x66a5d5c2fd0521 0x2e7c5d54bad808e 0x5b42c08397072a 0x674011837a9757) (w 0x182448e4baf8256 0x117421583e09763 0xf845694bb388b6 0x2ecc19b832b0576)))))) (q (q (q (q (q (w 0x175c28f863c95a7 0x2ba6574874a976b 0x2ede28c860f0c75 0x2ee630685c90c6d) (w 0x2e32547c079151d 0x2a44034bbb8152 0x7ec0d181a1014e 0x1d12053c20103ee)) (q (w 0x11f43394bbd8d02 0x66c0108196977f 0x2f0e2ce85629783 0xdec1bc83ab0805) (w 0x2f1638783788807 0x10a421583370575 0xe4a5e3c45708ba 0x176c09d4bc9850e))) (q (q (w 0x2f2e3c087690ba6 0x247a5e6c4290575 0x8c1ba4bcf953a 0x1a9c3344bd18042) (w 0x2f5604284a897a7 0x282a5ebc68d0ecd 0x1243374a0b85ee 0xdfc1ac8a0a97b3)) (q (w 0x159a1bfc45d06f2 0x9432b4bdb825e 0x1bf4389837697bb 0x1bf4389837a97bf) (w 0x2f8e17d845a97c3 0x2f96391854317b5 0x28a5f3c52b0dd5 0x1e6c0014be989be)))) (q (q (q (w 0x74c0458b8c8f37 0x241a5f5c201039e 0x16ec5a74bed84e2 0xf5c5f54b4f91f2) (w 0x7dc05580a9171a 0x8043e987db03f6 0x190c392866e8fa7 0x2fbe1958b008fb7)) (q (w 0x2c025f8c28b072d 0x2fce22e845b0856 0x25925fac3ab085d 0x16ec3a34bf78832) (w 0x1c84130837a97f3 0x2ff6180839297f7 0xd5c48b82fd072d 0x25e6354897897ff))) (q (q (w 0x1c0c39c8bff0575 0x2f263938bc89803 0x2fd2601c727122d 0x12a25fac91717fe) (w 0x2c2c1bd4c05891e 0x1c00281789617 0x182420c8978980f 0xf3c2dd8bf69813)) (q (w 0x209e41488269817 0x7ba606c53101a5 0x2a742b84c0f8052 0x30463048b79153b) (w 0x2fd41bc4c138e5a 0x11bc1324bf586ae 0x2e1a60ac37b0ace 0x15925c3c1030a6e))))) (q (q (q (q (w 0x11ac3284c178ba6 0xf8c15d4c198d1e 0x11f45e94c1b87e6 0x2e2e0878b8a97a7) (w 0x101615a82b90809 0x19a260ec679120d 0x14dc4284c1f8c86 0x3086012856690a3)) (q (w 0x246a3efc8290fbd 0x123c4df4a85950a 0x30963968b789847 0x119c2598ab51059) (w 0x309420c89c0905b 0x2fcc5f78bc69383 0x2fbe3858658956b 0xdfe1f7837f08ad))) (q (q (w 0x2fce1ab835b02f1 0x992613c6091235 0x24aa614c02905aa 0x13417f402b8056) (w 0xbfe0938930809b 0x2a42495c06f1485 0x1c6458f49318e3e 0x2a4638f8b4c9487)) (q (w 0x2e0a58fc72317b5 0x1c9c5794b4d87f2 0x2dee0878b7a95e7 0x244a591c2091645) (w 0x16d45b249138e36 0x1e663cc800296cb 0xa3c8c7910005 0x1e7c00e40038f2e)))) (q (q (q (w 0x37e3db80de803b 0xaca3cbc7ed0565 0x1fcc159479f8fde 0xd563fe83548567) (w 0x12ca1d4c8150751 0x20f425947b7906e 0x1fbe41f84b28fdb 0x1502259c8410965)) (q (w 0x216c2c64541908a 0x190643986408b1b 0x1bda3f9c88d0ded 0x229c3ec46f7911e) (w 0xea645383a88fb3 0x1fca2c6c89d0b19 0x22243d947f3913a 0x1f1643787c48f67))) (q (q (w 0x1f5a3eec86f0fb9 0x20a43da47d79052 0x37e41480de8f6b 0x1eda3cbc8950f2d) (w 0x225c3c847b7912a 0x1e7e44b879e8f23 0xd523fec8911065 0x224432043559122)) (q (w 0xe44180028c83 0x1fb2159c8830565 0x218c3d647ed9106 0x1f3643187cc8f5b) (w 0x1e6240ac863105d 0x218c3f7479990c6 0x1f3e40d87ce8fdf 0x1fea3f1c81b0fc5)))))))) (q (q (q (q (q (q (q (w 0x1c745a647fb9036 0x20a657983909037 0x2eaa417c2111361 0x1405848338e52) (w 0x20de1ab8a5c8163 0x10444ad89c5086d 0x20fe0368c22907b 0x151c420c4710015)) (q (w 0x1c6c2e985650ac6 0xf1c1e488d0908b 0xd3c1a6880690b7 0x218e1b9836d0492) (w 0x14ac437c46f0955 0x2c2c011826490e7 0x11cc255488386f6 0x59400548898a56))) (q (q (w 0x1e8440f488d82d2 0xf1c2dd8441111f 0x5841c24891821e 0x1c9c33748958822) (w 0x204c1c248978502 0x2ec4453c8af113b 0x26c60b0834b084a 0x297635082db0ed1)) (q (w 0x15942b184d70e1a 0x255e2e989570e36 0x24ac15582cb04d1 0xd6c1bd4af38506) (w 0x18043f74b4d84b6 0xd2c44a4b838c0e 0x2f6e12c837a9757 0x1d92611c71d06ae)))) (q (q (q (w 0x14643194a5d94ba 0x30b62a3800a9857 0x2ac0fb8bbb03f5 0xf1c41e4bbb83f6) (w 0xd2c5b6895a907b 0x2f32617c41116db 0x117422b8329066a 0x30c6215845a979b)) (q (w 0x30ce5e68c1b0652 0x1dca61ac59d0c45 0xc0c0644c378d4e 0xb41bb40c985ee) (w 0x2ca659483591873 0x115c40d82f70576 0x7ba61dc37f08ba 0x2a9261ec3751852))) (q (q (w 0x239261fc53b0a72 0x2c942ac4c41927a 0x264c520836c9887 0xb445004c45941a) (w 0x1e52623c76b0ed2 0x1c7461d479595f6 0xb5c1324afb87de 0x1c3c1bb8379005a)) (q (w 0xde261dc76b0ed2 0xaea594c3591652 0x1e4a624c3350652 0x17bc5194c4b828e) (w 0x141c28584b29467 0x313e3868580989b 0x62a366c6cd0ef1 0x17c43104c5181fe))))) (q (q (q (q (w 0x10940a689508be3 0x315618d844098a7 0x1e6a62bcc491169 0x62408380f702a2) (w 0x3dc0c24c598316 0x1743cd4c5b828e 0x316662d8c5900c2 0x28cc62ec9830c41)) (q (w 0xe1262fc59f0bde 0x24121a9c14706a6 0x167c2f84c618cf6 0x3dc0a2818498c7) (w 0x319e26d86a098cb 0x264c4af89230aa5 0x31a6310886710ca 0x24d42a986f50709))) (q (q (w 0x6143df87bd1326 0x1ce43b44c6b829a 0x2066159881898db 0xc3dd43dd87ba) (w 0x17c62d185f08f77 0x1592637c2cb04c9 0x1c742f08c71826a 0x1de263ac54318e7)) (q (w 0x128a63bc4250bfa 0x50c4a84c798912 0x31ee2bd85810bd6 0x159263ec5dd1365) (w 0x3cc3cc4c7f826e 0x320e37883829903 0x3216048807501a5 0x1dd2643c50b0c4d)))) (q (q (q (w 0x52c0c44c89883e 0x5446254c8b80ba 0x32360a683849897 0x7da647c95f0f79) (w 0x2542648c8af0fbe 0x21c4432881312be 0x2ef264ac6231927 0x205c1ec4c978e5a)) (q (w 0x205e3c2845c87b3 0x25b2398c7310e8d 0x1a043d4496d8e46 0x2e6e0b88b9a8f53) (w 0x326617282e90ee5 0x320e17282e31906 0x326e28887b71085 0x3276392848b0af5))) (q (q (w 0x64232879b1061 0x20c61ab837888cb 0xd561d283550fe1 0xe221d2c7fb0965) (w 0x45a172c2e505c6 0x41c0c541178f76 0x118461f47bb80c2 0x20c23fdc5530ab2)) (q (w 0x7e264fc71d07de 0x5143c84ca1834e 0x2bda3c8cc8b0312 0x1442651c71d07de) (w 0x170a257c4b1095e 0x1e4c42f80f701e6 0x1da2258c83b0fda 0x1dd2288c37d0e1e)))))) (q (q (q (q (q (w 0x329e2068ca58e6a 0x23ea288c71d0a21 0x69c0fb4ca98e46 0x32b624586689957) (w 0x102c21d83a303f1 0xe8e64587930fe2 0x17e431284e70ee1 0x1c8c2a18c708817)) (q (w 0x32c6018800a995f 0x992650c2e71941 0x17459d4cb38d2a 0x3dc06e85529677) (w 0x32d62fe862081bb 0x32a265bc543134d 0x1f140c24ca98e3a 0x32ee39489169973))) (q (q (w 0x9940f680070369 0x17e43ba4cbd9852 0x105620a843e997f 0x179a660c7350ee5) (w 0xaea661c56709aa 0x21fc3454cc59652 0x221435a4cc78fde 0x221628284a88d6b)) (q (w 0x1fd2664c3990311 0x19aa665c30d0626 0x1152666c6b9050e 0xeec53f4ccf8856) (w 0x23e465788ce99a3 0x334e2ce85ad0b6a 0xc64376852f1169 0x1d0c33f8a9f0616)))) (q (q (q (w 0x209c49f872d0f12 0x17f4310887110ce 0x334c477873f0c32 0x3356630890b11fe) (w 0x335e3948b9b0afd 0xd6c0918b0b1829 0x160260ac96d0e46 0x3366394848d02e2)) (q (w 0x159c2cb84851491 0x48c0778b990aca 0x335c66c800b02de 0x150c4b6872306ae) (w 0x336e413843a9493 0xefc4c4c9890875 0x103439a85c319bb 0x337e3db89e310ba))) (q (q (w 0x278a670c8af0ee9 0x2ab46624ca7994e 0x1f04410843a998b 0x22bc3e38c5899c7) (w 0xc3465384b319be 0x31d44674cdf8626 0x337c2cf85a311f2 0xfc5a24c75921a)) (q (w 0x1eec07884b106fa 0x1f043f381890316 0x1f9e449818a8963 0x13c41ee87350eed) (w 0x106463283a30876 0x21c43ef87c7104e 0xc4c186886512be 0x209c54f84f186c6))))) (q (q (q (q (w 0x18452488f910e2 0x209c3ef83a29127 0x1fc439a8777115e 0x1740308c650f26) (w 0x1dde20c8313061a 0x10643bb89710f79 0x189427384e91442 0x23e42d784191126)) (q (w 0xc4c65347779492 0x209c4af843f061a 0x326c312887110ca 0x167c2d584190eee) (w 0x1dde0318a4911f2 0x12ea4b8c41918d1 0xe8a5a2c5e30b9e 0x1ec41868313015a))) (q (q (w 0x40c4498a9f0f26 0x1f1c3ef897101ee 0x1ddc3108871104e 0x17f4030805d00c6) (w 0x23e463088ef19aa 0x1dde47f88e51492 0x21c427887c70f75 0x1eec63283a289e3)) (q (w 0x22bc41387c70fbe 0x139c27484190ef2 0xc3418984f10c4a 0x9ac123829e89e3) (w 0x105c0a1839b07ba 0x11040c48407081a 0x209c3e387eb087e 0x1ec639c876c848f)))) (q (q (q (w 0x189427384191441 0x16bc278824710e2 0x23e41ab872906c6 0x13c412348939492) (w 0x21c43e3818b0206 0x1ca41b188930c42 0x224e52488f906ae 0xc4c64d8985194d)) (q (w 0x2a7a4b8c319061a 0xfec4b884b11042 0x167c2d585af119e 0x12c61ab8973121a) (w 0x1e441d187af0159 0xc6418683131916 0x1eec06e8103048e 0x1f7c4c981890316))) (q (q (w 0x21c443388270f8e 0x1ddc44984b10c42 0xd5c2fe8a4911f2 0x24141b188e50e52) (w 0x23bc47f8c6119aa 0x7dc0df843a815b 0x1ef43e087d91042 0x1594078814d030a)) (q (w 0x2a2206ec5430b3a 0x31ec378872517da 0x2194409895f1372 0x123406e862110e2) (w 0x25b4639800b119e 0x104c14a8543182a 0x16ac2788c7481bb 0x25cc06e88f90b5e))))))) (q (q (q (q (q (q (w 0x139c2594247921a 0x1f044cd8c590c4a 0x10fc5108821104a 0x23e462f85ab048e) (w 0x104c486897301ba 0xc4c39a83dc848f 0x10fc21d89b9061a 0x2194081882712be)) (q (w 0x91c3108c6910e2 0x104c2fe80dd11f2 0x25cc4868363015a 0x2b647788ff19aa) (w 0x24d44af8b130709 0x91e21f881d01bb 0x1c8c1f681351061 0x12c639b84ba8747))) (q (q (w 0x2c04017803106e9 0x1bac26b86b908f6 0x109c3fa44f18dda 0x1dd43cc8689083e) (w 0x24fc4af8c650e86 0x21c443388650f8e 0x24343968cd30c42 0x239452488f90efe)) (q (w 0x122c25284f10eef 0xd042978677120e 0x18402e8063116a 0x2924485890500b2) (w 0x1eec3bb44f191ca 0x188443887c71916 0x23e43bf890d19a6 0x15423c8c8e51492)))) (q (q (q (w 0x50c32485850a6a 0x264c49f81890e86 0x188443888670f8e 0x30d23d7c72d19a6) (w 0x1bb43b588690a0a 0x62c19b86950f82 0x328c078802d04ca 0x1ebc48683ef193e)) (q (w 0x19dc483848b0f22 0x1ca452488f909e2 0x242c482829511ca 0x1ebe2a18c9c89e3) (w 0x1a2420e84230fe9 0x224e3a187750f32 0x1f1c49f895f18b6 0x1884438886710ca))) (q (q (w 0x1dfc486872d19a6 0x140b9858492e3 0x12ec23d8549000e 0x1bac37686b709ae) (w 0x1ebc25288f912e2 0x19dc48387250916 0x18c45a83410a5e 0x5ec02c806100ba)) (q (w 0x13c41c0890b120a 0x318447f80ad0bfa 0x1884669890c953f 0x334c3104b138efe) (w 0x62449b878e97db 0x2cec3dd8970926f 0x25c658988710f8e 0x2cec62d87bb1125))))) (q (q (q (q (w 0x21943e3893f12be 0x334c5f6887110ce 0xc0415d48938e5a 0x1c2c39c866f0cd2) (w 0x2c4e3b587690d2a 0x178c33486b70975 0x161446787110a92 0x6240c581430206)) (q (w 0x101c6354b3b8e4a 0xd6446783b90206 0x12ec15d85cf0b22 0x1a4c3a986b70d72) (w 0xfbc37686eb0d2a 0x53449b4c358b3a 0xcdc1958cc4926f 0x21a430f8505186a))) (q (q (w 0x2c4c2ce8b3b0f82 0x224c486897307de 0x122c3d788f912e2 0x2a7c33b89070e4a) (w 0x23fc482829509e2 0x17f40568c611216 0xeec203845489e3 0x21a63968ab118d2)) (q (w 0x4ec27f80090175 0x333c614802d019a 0x24341f78c9f1946 0x233c2d7810310d2) (w 0x23e40bd8ab5045a 0x22d429787770682 0x164030805d00c6 0x23945248905052a)))) (q (q (q (w 0x154420389228eef 0x1d0c0a18649122e 0x264c49f895f0312 0x21c443388650f8e) (w 0x1ca43968cd317da 0x184a434ca4911f2 0x163c0ee85e5096a 0x25cc1f78c9f1626)) (q (w 0x2ad42458869121a 0x1ddc33b8791120e 0x186447287291492 0x122c2544777920a) (w 0x19dc434c9070f23 0x16403188b50a5e 0x318448589051493 0x1a9c3bd4a9f91fe))) (q (q (w 0x9ac1c286710de2 0x109449b893512be 0x16040a181890f7a 0x2cee24587250a86) (w 0x2fb628a85210975 0x1b54338826b126d 0xcac15d87390ece 0x163c5f68c35066e)) (q (w 0x24344b983ef1626 0x2cec47c89711126 0x241a36ac7250916 0x2a7c36a88938cee) (w 0x17f42788777120a 0x23fc630890b015a 0x13c6406893c815b 0x29fa056c20b0159)))))) (q (q (q (q (q (w 0x1ce43b346d5951a 0x24de62e891a8eef 0x1d9a3f3c7e7087d 0x25c615d8aad0d2a) (w 0x15fc2bd805302e5 0x31943dd8792951b 0x1cb455847bb9916 0x19a259dc5fd153f)) (q (w 0xf3c56b4c358e16 0x2b8421d4ad78b6a 0x17e42f787ee95c3 0x316e406835298b3) (w 0x17be2fc85ef1075 0x31762d7810318d1 0x2942635c8af0ef1 0x26743104a5192be))) (q (q (w 0x31d63e28180933b 0x1f040c04c7b9022 0x33162d686209917 0x334e2d5850d0c4d) (w 0x335619b832b0575 0x189266fc22d08b9 0x339e0c58ce58732 0x33a62c287110cdd)) (q (w 0x12ea675c1370015 0x24d41c24ced890a 0x150c4b64cef903a 0x1a14581844099e3) (w 0x2a2c2204b03879a 0x33d6245857c99e7 0x123467bc0690951 0x33ee23d84a699f3)))) (q (q (q (w 0x48c6754cfd9412 0x37620980dc99d7 0x12a258dc7c11635 0x14ca67fc0690a5e) (w 0x12a2680c4a91412 0x942504d0389ea 0x11ec2504d058952 0x91e20982469a0f)) (q (w 0x342620c85fd1441 0x159a685c27116dd 0x26542a94d0d8246 0xde2687c621132b) (w 0x1142514c399872 0x2dbe2088b6e9a23 0x344e24681710af9 0x1dc268ac54b0015))) (q (q (w 0x1aa44c1c6211306 0xde268cc72d1a2f 0x1b0268dc13507ee 0xc3c20a4d1d89ee) (w 0x347e2088384882b 0x205443f4d21829a 0x7ea40ac68b08ce 0xe0a691c14d0822)) (q (w 0x1102692c40f04e6 0x17ec3124d27862a 0x34a613c83928bf7 0x15625a0c14d1681) (w 0x250a695c463020e 0x28a696c2170b6a 0x34be06780d1003e 0x188a698c21d1661))))) (q (q (q (q (w 0x144c31d4d338a1a 0x34de27c84989a6b 0x34e603c812b0339 0xdfa69dc60910a1) (w 0x34f63c0837f8e3a 0x1d92515c62b1455 0x174c2b14d3f8efa 0x350e34687649a83)) (q (w 0xf8c60d8cd51861 0x22b43bc4bc7978e 0x2fc63938bf09a8b 0x2f626a3c16d032d) (w 0x1a3c32a4bd9808e 0x352e49985709a93 0x25043114d4d90ca 0x354637785709a9f))) (q (q (w 0x15fa6a6cd4d0c41 0x1cb45b24d5382da 0x2abc4544b658bfa 0x16d41ea8a86955f) (w 0x355626481d2950f 0x6725e3c77f178d 0x28e42c0407180e2 0x1b40054d5782da)) (q (w 0x10642fe89c89ab3 0x35762ce8d4c9ab7 0x357e0cb80450339 0x2ac46b0c6ef1a99) (w 0x35965f086569ac7 0x119e3c6882b08cd 0x992415cad10e99 0x359e1bd8ad19616)))) (q (q (q (w 0x13b4356873513c5 0x257c2b787790eea 0x15142b44d699266 0x35b639183789ad7) (w 0x35be348825f0ca5 0x2ff26b8c6430ca5 0x150c2c04bfd860a 0x21943778d4a9ae7)) (q (w 0xa426a5c625105e 0x2b043104d7580a2 0x35de35587709583 0x15826bcc5430ac1) (w 0x174c3b54d7b88de 0x35fe29586ec9afb 0x258a6c0c1bf03ed 0x258e39685bb07aa))) (q (q (w 0x2fea619c2391865 0x5c46b94d838262 0x361e29e8d4c9b0b 0x18ea6c4c5a10bda) (w 0x162c2a94d8b8a56 0xec45054d8d8b12 0xdb26c7c45d08ae 0x32e44024d918696)) (q (w 0x158401785649973 0x16bc62181849b27 0x1b52621c103042e 0x16ec1018411079e) (w 0x1f7c21281f69b2b 0x365e49e85fd115e 0xdd41bc835b1961 0x366e08081849b33))))))))) (q (q (q (q (q (q (q (q (w 0x15626cec2230309 0x254a6cfc1030b5e 0x29fa6d0c5f50826 0x2dce2dd83cf16e6) (w 0xdb2698c5f51a61 0x83c5734a15942a 0x17dc1028d4c9b47 0x158a6d3c1611b4b)) (q (w 0x243a6d4c13308e2 0x14b431a490f843a 0xf3c2dd86d49b57 0x36be24386689b5b) (w 0x18d204cc0991295 0x32b26d8c60f0a26 0x36ce3218cad8e4a 0xdb26dac46f0acd))) (q (q (w 0x1c845a64db7821e 0x36e63928580969b 0x1daa6ddc2d704c5 0x20c0cc4dbd87ea) (w 0x269e39289a69b7f 0xdd26e0c3f50ed1 0x1a7416f4d8f9b1e 0x17843b6409b8136)) (q (w 0x3414683469d8e36 0x35fc29586931a0f 0x37161f987669b87 0x21626e3c22d01a1) (w 0x190c498489d913a 0x305e38d8c169b93 0x4940f7801f0329 0x10fc36686249b97)))) (q (q (q (w 0x215c4138865115a 0x2cbc2fa88591266 0x373628d863a8d9b 0x373e2bf84f90b01) (w 0x10440a68c930c41 0x1ffc1b64dd18446 0xd2c6464dd39116 0x375e409895a9bab)) (q (w 0x376640f89931b3d 0x376e2b284d50acd 0x10ea661ccc30ac9 0xc6421f4ddd99de) (w 0x37861a587f29bbf 0x158a6f1c4251ba9 0x14c2bf4de58ba2 0x124c2be4de78af6))) (q (q (w 0x1044108843e8927 0x37ae0b589b69bd3 0x1b026f6c7dd1021 0x19bc334828909fa) (w 0x37be34686528513 0x26ea6f8c72b0fe5 0x1c7c6da4df38bea 0x31f638d8c7c9b6b)) (q (w 0x8845734df58a86 0x1c6c0948b609bef 0xdb26fcc54316c3 0x14542554dfb87aa) (w 0x283e3868a0e9bfb 0x129a6ffc20b0c41 0x1c646a14e01891e 0x1c0c3868de69a87))))) (q (q (q (q (w 0x7dc6f683849c07 0x37ee1a58dfa9bdb 0x128a702c51f0c69 0x10ea703c51f08d6) (w 0x382e2088e098412 0x3ba706c46f0ac5 0x59c08d835b0a96 0x160c51784ba9c1f)) (q (w 0x38462a38564945f 0x124a3bbc68d0eed 0x384e307849382d6 0x28ba444c0791111) (w 0x1b40b5848d1c0e 0x385616e86a29c0f 0x7a270bc5471b69 0x190c32b4e198776))) (q (q (w 0x28f63068a3c9c37 0x2f5a4f7c78113dd 0x1c343b24bd78e32 0x1c9424586709c3b) (w 0x388611b863a9c3f 0x347a572c3cd15c9 0xb6c3514e238696 0x2dee3968b7a9c4b)) (q (w 0x1b3a713c2cb1485 0x204c6354e29910e 0x38ae2a589a698d7 0xe12716c9850ef1) (w 0x20c4414e2f8286 0x38c604a80d29107 0x1baa719c3fb13b9 0x1b9271ac6bb0a2a)))) (q (q (q (w 0x194271bc6ed09ee 0x11bc2504e398c86 0x195271dc4850a2a 0x121c2544e3d8486) (w 0x390610e843a9c7f 0x1b4721c4f50945 0x7a2722c16b0afa 0x27da723c229024e)) (q (w 0x11bc6bc4e49825e 0x392e2a4857e9af3 0x1b0a726c7110ca1 0x36ec3284e4f85f6) (w 0x36ee37f87110cae 0xaaa728c52b0955 0x47470b4e538502 0x395e036819a9cab))) (q (q (w 0x1df44ee4e5982d2 0x225c5fe8ba29cb7 0x397e2c786129cbb 0x398629580830955) (w 0x398e2e9871b0ac1 0xdea732c281072d 0x662733c12f0e46 0x355a734c025005e)) (q (w 0x39ae39480470092 0x269a736c4b70c25 0x1c841bd4e6f82da 0x20c0cd4e7186ae) (w 0x220e44181989ce7 0x3ba73ac2d504c5 0x39c20d5c54d0356 0x1d4251454d84b6)))))) (q (q (q (q (q (w 0x341426b847a9cef 0x25541c34e798942 0x15fc24b8d149cf7 0x1b0268ac7250afa) (w 0xd641bb4e7d85f6 0xc8c4e64e7f84b6 0x1ae419386e4939b 0xe4a740c76b157e)) (q (w 0x12424c4e838e4e 0x3a1625084ab09f6 0x3a1e017855d08f5 0x16bc567820515a9) (w 0x132c2c484b295ab 0x32de3928cb69d13 0x278a561c7271585 0x250a745c41d0846))) (q (q (w 0x98a746c5ad0e5a 0x1cb44c14e8f8062 0x1dfc3b54e918b5a 0x2afc3d84e9387ea) (w 0x4443cd47b18576 0x48c3ce4e9581fa 0x152451e479d8a8e 0x147c25d4a3d8b8e)) (q (w 0xe1274cc5131d2f 0x24cc49a815512aa 0x366e0ff8d9a9d37 0x7e014801f054d) (w 0x29da6bcc71f1af1 0x15f253bc72d07aa 0x17444d94e9d82da 0x3a7e2fa8a589367)))) (q (q (q (w 0x16744284ea18826 0x16d41e78ab09d47 0x2fee0958bfa9d4b 0x62a671cce30309) (w 0xc643f34ea78f8a 0x76c06647e780c6 0x4dc5ed41db81a2 0x4ac6114bdb8e46)) (q (w 0x96401082aa9847 0x3aae101843a9d53 0x2ea2756c95f1245 0x122c3ed4ba9850e) (w 0x14c411a80d08fb7 0x26be4d785709d5f 0x66a758c0630315 0x1c541bd4eb39cd6))) (q (q (w 0x175c35087669d6b 0x2b8e57185709d6f 0x36d275cc25f1485 0x1fb42a04ebb8a86) (w 0x104c40687728a83 0x1cb42fa8b889d7b 0x1cb42fa87709d7f 0x3b0e2d6895c9d83)) (q (w 0x2daa762c95f1239 0x3052763c237025e 0xf7c73f4c158a8e 0x84c0c54ec98e42) (w 0x1c7c23785689d97 0x2d561058b549d9b 0xe4a767c4d10ca1 0xcec1564ed186ba))))) (q (q (q (q (w 0x137c16e86a09da7 0x3b5e04181929dab 0x1282643c5ab190d 0x18f276cc47d0a0a) (w 0x13042e14edb89ea 0x13943778a949dbb 0x1c9c5d44edf8816 0x3b8628286249753)) (q (w 0x38aa771c5ad0f29 0x13dc3614e2b82ce 0x1bb2772c6e50dda 0x18ea773c6930a4a) (w 0x305a774c2350a62 0xfd45094eeb8a86 0x8bc2968c849ddb 0x385626f8e149ddf))) (q (q (w 0x3922743c4d51d0d 0x1dfc7764e498e46 0x35ee38f8d7a9ddb 0x36123bbc7190eed) (w 0x1c744f74d858e52 0x31fe3918c7e93df 0x39fa723c3ed1c8d 0x80c41e4e7f8e42)) (q (w 0x355e3948d56907b 0x1052691c2091a45 0x145794415841a 0x2b5e10e8ad695e7) (w 0x30ea68dc7231a35 0x8446844c3b8e3a 0x30ce3c08c329a13 0x25c23f3c21f0fcd)))) (q (q (q (w 0xc5c58149718e3a 0x317610b8c5c9607 0x370a6a5c5f51a95 0x1c0a04dc38efa) (w 0x12e430a413d827a 0x1c1433841418c22 0x1bc57946118cda 0x129c0178cfc8c2b)) (q (w 0x235404088b48cdb 0x2bce037800a8ce3 0x3845cb4ef191aa 0x3bce1298ca2972f) (w 0x3bd62cf85ab0965 0x38ca640c0ff1901 0x15ac4fe4e338bb6 0x3bde38d85e1026a))) (q (q (w 0xdba77cced503dd 0xce43764efb849e 0x173c4fe4efd8d2a 0x191438b4eff8e6e) (w 0x3c0e26b876a9e03 0x39ee49a89331cf5 0x247a782c52d0c79 0x34724a6c185129a)) (q (w 0xfe43b54f0785f6 0x35c2324f098d2a 0x15c2232c18b0312 0x8c431e4f0b8292) (w 0x3c363c1852b0baa 0x16042bf84f91431 0x24002813e9433 0x3c4667585649e1f))))))) (q (q (q (q (q (q (w 0x119c25985a50aa1 0x2bc42a84f138f36 0x2bc649f89930b6e 0x44e3c687b90225) (w 0x65a038c12b00e1 0x399a78ac1670236 0x2b46097872315a2 0x25b278bc2370339)) (q (w 0x23fa78ccbdb0e2a 0x1441554f1b8bea 0x3c7e2da88ce9e3b 0x672790c27b054d) (w 0xab2791c44d054a 0x3c8e0978f230106 0xaea680c4991a01 0x2c03589cd1e42))) (q (q (w 0xdec1f583df06b6 0x3c64097872306ea 0x9f45768d009e43 0x330c25c82bb0602) (w 0x113c005854702ce 0x3c6439183ef07be 0x297c150825304b6 0x664028819d0466)) (q (w 0xa860978f210546 0xde46cc8be517e5 0xa8c0cc80510542 0xa86790812f0e46) (w 0x1ac0cc816b106d 0x3c641bc835b0016 0xa847918723025e 0x83c45842a19e42)))) (q (q (q (w 0x3b6c31b4837840a 0x56c0b1811295db 0x176c3b64cc382aa 0x35de3778d769a03) (w 0x349a4c2c9851711 0x33bc21c4d27843e 0x15f2677c4130696 0x15f276dc05100aa)) (q (w 0x2e5278cc0450092 0xe22790c7250916 0x39da1c4c42502c2 0x17fc3b84e7788e2) (w 0x18244d74f238e66 0x18042b84f25829e 0x20d42414f27829e 0x17fc30289e2906b))) (q (q (w 0x24b61a6892c9e53 0x3cae37e87110ad1 0x1882796c2090311 0x1bb2797c6250982) (w 0x10647044f318a0a 0x356e4578d5a9c13 0xab2799c1190015 0x2a79ac06b04fe)) (q (w 0x2b6a79bc119024a 0x10642fe8a3b0422 0x3cee79784b29e73 0x3b7479ec7ed10bd) (w 0x7e401d879a9e7f 0x42c0dd80f903ee 0x7dc01d81f88377 0x3b7407e8e95034e))))) (q (q (q (q (w 0x1edc3e7885d0376 0x189479784e70966 0x266c40e87d90c42 0x1de4108843b104a) (w 0x1dd439a8a331236 0xee79c84190bfa 0x6ee64d831513c5 0xe5a18ac15f0ae1)) (q (w 0x42456d47b78cb6 0x3d0604182ae9e73 0x22ba7a1c6c30dcd 0x106401d8cdb99b6) (w 0x9e41cb403b8422 0x1db43d887030e1e 0xb5c16586e69e8b 0x1943c687aa9e8f))) (q (q (w 0x9443cc87e080cb 0x1fd43e48ca084a3 0x31a23d5c7990f26 0x167c68747e18bea) (w 0x5544a64ca18bda 0x2e761f08b9c9e93 0x152c394816f0afd 0x3d3634686ec9e97)) (q (w 0x13547814f4f8a56 0x1dac39b85e49e07 0x92c1b745e58ece 0xaa27a9c34b1ea3) (w 0x29327aac2ad0046 0x4044634a4d8e1e 0x8dc31e4f578212 0xb7416d81ee9eb3)))) (q (q (q (w 0xdb400b82509eb7 0x53c4a6425186d6 0xffa7afc2091ebb 0x20ea7b0c2b50572) (w 0x21b27b1c5f30bda 0x24fc50685bb021e 0x28616e80a090db 0xe147b2c9c51221)) (q (w 0xf1c6db4f678822 0x39963938e649ed3 0x3dae238812d0ac5 0x11c42b180210945) (w 0xd2c0aa83849edb 0x3dc60a785709edf 0x1ff42414f738c12 0x5b41cb44839076))) (q (q (w 0x66c070819c8ffb 0x3dde1388aba9eeb 0x2522590c2711641 0x3dee4af8f798e5a) (w 0x1dcc48d8603174d 0x3dfe10381889efb 0xe527c0c7c7030d 0x2b426bac3931aea)) (q (w 0x4b478b4ad192da 0x3e163e28d9a9f07 0xa827c3c12d0339 0x8e431e4ec79d8e) (w 0x3e2e0aa85749f13 0x2cca41ac79b1069 0x247a599c39b08fa 0x3a3c3284f8d8286)))))) (q (q (q (q (q (w 0x14fc3f94f8f8ca6 0x3e4e09281929f23 0x65a7cac15b0ae1 0x1445d64f97823a) (w 0x59c08e8198975b 0x154400c8cc29f33 0xbc071800a9987 0x88c0aa82469f37)) (q (w 0x3cdc0ca42478bea 0x3ba7cfc2271f3b 0x150c7314b5f96be 0x1c6c2a18d929f43) (w 0x82421f4fa38ba6 0x28e42bf4fa58832 0x3ea617889e29f4f 0x3eae1de83c50fed))) (q (q (w 0x3a224d0c9a10871 0x1fc2544e899d2a 0x3eb62468cfe9d2b 0xe0a7d7c223087d) (w 0x5b41c84fb184e2 0x1be438483769f67 0x3ede04880ca9f6b 0x36844aa88a70ef1)) (q (w 0x3ee62fa81550826 0xdb41c280d704a1 0x2ef413a834b1eee 0x1cb41e4885515ca) (w 0x24fc45787a71026 0x9462098f791152 0x65a572c1091889 0x26742204bbd8252)))) (q (q (q (w 0x229e4aa88a6933b 0x5544dd8fbb92a6 0x92c1b54fbd8826 0x3f064068f789f7f) (w 0x3e2a7e1c2430cb1 0x2e9c3b84f8b8bea 0x17e435787709f8b 0x21f63cb887c9f8f)) (q (w 0x15ba4fbc71b13ed 0x31327e4c4e51aee 0x25541b74fcb8fee 0x18942d08c4c9f9b) (w 0x54c3cd4fcf8c42 0x1cb45c44fd18292 0x3f5662686249fa7 0x1fd231cc52d0c71))) (q (q (w 0x36f27ebc417081a 0x2d5a6dec7810bb6 0x14c43744b578266 0x3f6e03b8f929fb3) (w 0xdaa7eec12d0331 0x1e9c21c8abb052e 0x278a14bc8271026 0x2ef27efc4150a12)) (q (w 0x8946ef4bbd8452 0x3f8e08887929fc3 0x3f9602e8153030d 0x18142b784ed1351) (w 0x1fb442f85c09fcf 0x1fb634487448b83 0x4ea42fc4610aa1 0x4ee64f8ca3005a))))) (q (q (q (q (w 0x30ea7f4cfd11de9 0x38ca7f5c3ef0f02 0x104c3b94e338efa 0x3fbe00984669fdb) (w 0x61c27580131059 0x131448f8d8d0ae6 0x363629b85530aaa 0x3fc612583c706e5)) (q (w 0xdca1edc81907b5 0x1fb240cc3c5049a 0x1df44eb4ff3879a 0x3fde29584a09feb) (w 0x30f609383ed1879 0x11727fcc1271435 0x30f27fdc3ef0f02 0xa2c3374c3d8452))) (q (q (w 0x10a421582ba9ffb 0x3fea800c3951fff 0xf141b95003846e 0x1cd46445005848a) (w 0x13b439984b29913 0x3292803c7790eea 0xe7c3ba4ca5883a 0x139431250098e6a)) (q (w 0x403611589d6a017 0x403e2db85a51075 0x119a808c68d0ca9 0x404e2a98555098a) (w 0x403280ac1b9086d 0xf441b9500d8bb6 0x5a40055017848a 0x406e3858650a033)))) (q (q (q (w 0x10ea80ec69b04c5 0x232280fc1cb0386 0x2ad2464c229046e 0x1c8417f50218f06) (w 0x409620787f4a047 0x37a1ecc79707b1 0x1c846b240df8342 0x1ce475b4d6584b6)) (q (w 0x206c4e68c471d92 0xfbc7fd89d30646 0x10a44e64eb78e3a 0x30c27fdc45d08ae) (w 0x3fec1f18c1b139a 0x272e37c89ca9863 0xdaa3a6c3c90e99 0xf143fa50278de2))) (q (q (w 0x8ac5b55029877a 0x40b604189bea057 0xaaa817c3490fe5 0x254350503184f6) (w 0x40ce0f7876d0126 0xaea4fcc16913f1 0x366a81ac3270666 0x96c57b5037829e)) (q (w 0x96c81950398e42 0xfec1bc83750e1e 0x50c42850338e3a 0x40f626884a4a077) (w 0x37a2c6c72f0b19 0x306c22a40df869e 0x8ac11a88b08e5f 0x40fe1ab8e649163)))))))) (q (q (q (q (q (q (q (w 0x41067328713112d 0x3cbc7e884e50965 0x5f4083862518c6 0x1c3c4ea417d8bea) (w 0xde48198253013e 0x246438e837503de 0x3ade3c08eb693ab 0x40ce19e8e8517cd)) (q (w 0xaba821c26b0715 0x3b2612d8ec9139a 0x411613d806b054d 0x9da823c72717fd) (w 0x41c3cd42778fc6 0x1ab43b947e381ee 0x412e3c18ad2a093 0x41367aa82690551))) (q (q (w 0xf82827c22b1dad 0x3fee7fd8bb30646 0xf5457450518452 0x19aa574cb8b0b76) (w 0x40c45f50539746 0x117c2525055919e 0x385670a8032a0af 0x2e8a82cc1530f31)) (q (w 0x399432d8391060a 0x15ba5d1c2812082 0x215c4cd891f02fa 0x11b4251417d8a6e) (w 0x40045fa505b8a3e 0xf6282ec3571616 0x53c609505f8592 0x131626285c09827)))) (q (q (q (w 0x14dc69885af1329 0x1cb41e78b84932b 0xde45568402970b 0x41862d688508807) (w 0x260648f898115cd 0x2142831c00d0f31 0x3841c850658b5e 0xaa415582f71de2)) (q (w 0x96c2a682951d52 0x241481c8aad04f2 0x95c5214ea9921a 0xc7c33882aca0cf) (w 0x19aa834c2950616 0x149c25d506b8d72 0x2c944a3451b8a36 0x3532592c5370aaa))) (q (q (w 0xab2836c5f70422 0x18f2837c32704f6 0x41ce3be90718a62 0x247a83ac6bb0dd1) (w 0x233a83bc5f51b42 0x41e62ce85af13fa 0x1dd283dc15520ed 0x1cac2128609179e)) (q (w 0x34ea83ec16113de 0x41540b0907d0b3a 0x240c75b8231046e 0x22b45644d3b91de) (w 0x247c6a6885720f2 0x274c2fa840703fa 0x14dc19e877f08aa 0x8a44ea4ac987de))))) (q (q (q (q (w 0x3bd24eac3ef024e 0x1ab41c5827784ee 0x1de451d89c90d56 0x41f611088b4a0f3) (w 0x41e40fd803d0715 0x22fc212820b1476 0x204c3ef88ad13aa 0x17d448f885910ae)) (q (w 0xa542ce85af119e 0x22d201ecac91216 0x2734035804b01a2 0xd645f985050a1e) (w 0x21941bc8ed70c3a 0x353449980f103fa 0x14dc2b6891f10a2 0x242c1f785f513ab))) (q (q (w 0x82c6a64ac99592 0x17d445f853720f3 0x23bc4b9803d1592 0x363201ec90d1a76) (w 0x20444c987c510ae 0x1df46a14ac99016 0x41fe34d82ba9a77 0x2fca840ca430575)) (q (w 0x15b46df837b1e3a 0x8dc75b4f1d8106 0x420e25b86169d6f 0x14ac319847b09f2) (w 0x42163be8e61205a 0x398484285d708f5 0x39fc5ef9080a10b 0xaac15782f5155a)))) (q (q (q (w 0x421e12d80832103 0x2c15d8ef12061 0x195c521835b005e 0x39fc1ba8bdf06ee) (w 0x114a017c25b052a 0xfdc1ba4e7f845a 0x185c3195031824e 0x420612d9080a113)) (q (w 0xaaa845c31f1811 0x3e0442c508d84d6 0x423e23d84a49f03 0xbec73e8d1d096a) (w 0xa0c495848f0c22 0x94c15d492b80de 0x34761bc837506b2 0x17cc283847f1135))) (q (q (w 0x4236121908ca123 0x424e2e485d90975 0x1dca83cc5f720f1 0x143c45a509585de) (w 0x2c6e58d8188a12f 0x3fea84cc311087d 0x14ac5254ffb8462 0x426e730902d046e)) (q (w 0x42168428c071cd1 0x4276347846b0ca9 0x126284fc25b1f69 0x428625384ab09e6) (w 0x3dba851c6a70c21 0x1952852c1551592 0x97423982af0dbe 0x11cc32a50a780f6)))))) (q (q (q (q (q (w 0x9742398e1504ba 0x1f145138d8c9c2b 0x36363ff88051266 0x4282854c7111551) (w 0x5a412e84731ca6 0x233a855c083111a 0x413e078810f209e 0x17d453f8ac5123d)) (q (w 0x2e7c0054ac58b5a 0x42b60878994973f 0xa4a3d1c7a30cd9 0x42344ec50af85ea) (w 0x4245648d8d070e 0x1aac4f143878696 0x16dc2d289e29b1b 0x42c61af800aa11b))) (q (q (w 0x20d243ec87d0d15 0x1b2457e50b38d56 0x16b429b872d1d82 0x264c4af88670c3a) (w 0x16b429b8553108e 0x143c31350b58bea 0x112476850b78442 0x25846f94ed1939a)) (q (w 0x426c48150b994fe 0x149431e509b917e 0x42f610388b4a177 0x42fe2dd81ff1669) (w 0x375a860c5210dd9 0x214459a884f03e6 0x53c08485370aa6 0x375e104818483e7)))) (q (q (q (w 0x2142861ca0d1ed1 0x11fc55250c58bea 0x11f48514aa58902 0x22d41e3908aa147) (w 0x8ac11a8907119e 0x430e861880aa117 0x1de427482f3194d 0x215c3ef88ad03f6)) (q (w 0x41b448f84c110b2 0x317c2fa85371a96 0x259a836c4190422 0x15b485588e50826) (w 0x11f422f898692cf 0x12a42558609130f 0x259c8278e730c62 0x20c29b878111de))) (q (q (w 0x223483b88e48c63 0x240c477878b214e 0x2fb482b504f8286 0x415e2ce85cf0aa2) (w 0x1db47a2870b20cd 0x264c82b4f458e32 0x18845a1847d10ce 0xec1dd8f450b3a)) (q (w 0x17d404185370422 0x240c85688cf0d1a 0x404c00d85549e8b 0x419e506899306de) (w 0x27e64fc84491e69 0x8a476b8fdb1e65 0x3f6e18f843e9e6b 0x227448f50a7844a))))) (q (q (q (q (w 0x8944cf90a6913b 0x17d4481499f8a1e 0x3fa2855c8ef0f02 0x14dc2aa855308c6) (w 0x431e1878a209fd3 0x2212864ced10559 0x2cbc312805908fa 0x1f1c49988670316)) (q (w 0x221642788471326 0x3fbe0a981491fdd 0x21c42b78ed90c49 0x62c3de87c71266) (w 0x3b6622f85371fde 0x3fbe2e385d70975 0x2392865cbb51205 0xf1483650cd82c2))) (q (q (w 0x368c485506d8076 0x299c19d833d116a 0x264c4328acf119e 0x14dc48f88531266) (w 0x20743ec81f8a19f 0x2a420a90d1834e 0x1e643c987f50f92 0x57c1e283bd18be)) (q (w 0x89c45a803b0832 0x3f485688cf03fa 0x102481240a98222 0x34ec3858deea04b) (w 0x10644e450d38e32 0x435e1dd81eea1ab 0x299c1fa8323188d 0x7160e28d80a1b3)))) (q (q (q (w 0xaec62682e10fed 0x1ce4485869b105e 0x1da44ee876b0e56 0x2a476b482f8e32) (w 0x18742858d688153 0xcf47a64d819466 0x187c282850f1216 0x22d44c985f710ce)) (q (w 0x7f41198acf0b5e 0x14dc8288c31119e 0x3d7e3048f5e9e9b 0x131630086070989) (w 0x1a64235901b0ec9 0x16ac76c46018e32 0x17c23346078aaa 0x264c0c1855500b6))) (q (q (w 0x216442987c701be 0x14dc428891f0b72 0x24ba06fc14f0212 0x42f4592446787a2) (w 0x6dc11884c50c72 0x13162ce85eb1206 0x108450684670fe9 0x24ec3df8b830836)) (q (w 0x233c0ff8d9b0b72 0x42439f81f3098a 0xb141ed41f382aa 0x3ffc22a42c5873e) (w 0x106e19e869507b7 0x26042ce890b0ed6 0xfd411688b510a2 0x10862fa8c3103fa))))))) (q (q (q (q (q (q (w 0x53c2109065119d 0x2b9a210c1090bea 0x2c9c4054467844a 0x18e60a78dd6898b) (w 0x17d40b08a9d18ed 0x2a7617b8c469303 0x2c9622d81fd0c3d 0x2bba593c59d188d)) (q (w 0x82c4a64aef8442 0x3ac26ebc14f1707 0x2b9c1cc8ed98442 0x92c4ec42218442) (w 0x3dbc4058ac9141a 0x247a564c10902aa 0x53c3048ae79f02 0x18240ff894c9f03))) (q (q (w 0x109444e501b829e 0x17dc6eb489d8c12 0x2c1e6148b06a0a3 0x419624386b70c21) (w 0x264c4ec864b0aa9 0x247c42c88530f4e 0x42f6084853702aa 0x1baa86dc2d304c5)) (q (w 0x2fb466a90dd8d6e 0x437e39b87390976 0x12ec5f686b70dc5 0x1d7e2e7875f21c3) (w 0x11ac74790df1b89 0x1c6434686510ca6 0x1d640f74dc58c86 0x1d6632b86510052)))) (q (q (q (w 0xd2c44ec1611139 0x264c42f8d689d1f 0x1dac43388650b3a 0xaf41688c5f0c4a) (w 0x101c7ff820f0a1e 0x2f3422b890b116a 0x14dc1148a67178e 0x2b54467485f8bea)) (q (w 0x17d429b885f21bf 0x43c2d7903a90bf 0xfd47ff88cf1052 0x17d4483885f07e6) (w 0xc14375485f91ca 0x242c66a897108aa 0x187c38785050a1e 0x24cc078886506f2))) (q (q (w 0xfbc0b0891f10a2 0x16bc46749718bee 0x389e7138ffea077 0xdfe114812706fd) (w 0x1c64328846b0bc9 0xdfc6d388ce8bcb 0x115c713845ca1c7 0x3ffc5f18ba89c4f)) (q (w 0x190c71383f31836 0xbdc593885097c7 0x400c69e845701e2 0x58474788d907de) (w 0x1c643048be311ca 0x2c9e45f8903046e 0x2c69ec0791f25 0xe441ca828b06be))))) (q (q (q (q (w 0x368c45a4e278e4e 0x400e11490de9f27 0x1c6423981250eb1 0x257c4338d808eb3) (w 0x14dc2a888471326 0x5841078d4c9b03 0x3fe41ac88e518ae 0x50c6014c57a046)) (q (w 0x36966d38da511ca 0x204c1a490430cb5 0x1a9c46788592046 0x5844c08da7123e) (w 0x14dc2038fff11ca 0x233c2d78da4a087 0x120a225c2290896 0x142c7e486cb1e46))) (q (q (w 0x407432b46cb8c3a 0x3a3c42f4da58ca2 0x3d34866485f917e 0x217c4828dc5219e) (w 0x17d41b18907117e 0x235461888e490bf 0x17d4801867b1d1e 0x23926e2c537117e)) (q (w 0x24145f18fc99d1e 0x217c48590031b8a 0x241c29b88bf0bea 0x257c43386ca90bf) (w 0x211c4c980411266 0x43c5678b2b10a2 0x4322365c5f50a6e 0x20c7e487270502)))) (q (q (q (w 0x242c483867b11aa 0x1c646d24b2b8efe 0x1b2e2d786ca9b4b 0x16ac2cf8d69108d) (w 0xaf40788d810aaa 0x101c7ff845f032e 0x22345d18e271b4a 0x233c1fa87591f92)) (q (w 0x2cac48286430d96 0x217c3bf90031216 0x241c45f85370bea 0x2f1c7e446cb86c6) (w 0x217e45f8903046e 0x1e0446a8b2718c1 0x1c6430a4b2b9206 0x4fc0bc85db21b2))) (q (q (w 0x39cc6188f75180e 0x242c595808316d6 0x240c3c0823710be 0x22fc2b6854f0d96) (w 0x240a09fc363120e 0x369c47246cb846e 0x1e8a6c0cab51ad3 0x239464f80f10322)) (q (w 0xfbc2a78b2912e2 0x7f41bf88cf0b5e 0x17923d1c233116a 0x36022f2c6430d1a) (w 0x233c2d785370f46 0xfbc1bf86190bca 0x3ffc6b445e58a9e 0xcf451284550f47)))))) (q (q (q (q (q (w 0x14dc2d785e50106 0x17961bf88cf07de 0x426c11b8b2715f5 0x179645f85e51206) (w 0x327c601818d17c5 0x438c75c88e52086 0x16bc2fa85370c86 0x35a24b8c37f119e)) (q (w 0x23544ea8143207e 0x17d42d7897118c2 0xdfc46783ef0a6e 0x240c75b8b2a86ff) (w 0x22fc2f2890b06fe 0x1e0462b890286ff 0x25c653d88b48bcb 0x64c130835b1ab1))) (q (q (w 0x195a4eac37506f2 0x369a593c47304c2 0x300a595c9030a6e 0x233c59588e5111a) (w 0x14dc82184530bca 0x3ae43c0890307de 0x31844838643164e 0x19ba2f2c77f1216)) (q (w 0x2754005848f00a2 0xbfc09389e70e12 0xfbc2f285af119e 0x190c59387811206) (w 0x1dfc4858c61120e 0x112e29b844a85ff 0x46c2f2c92b0015 0xf4472492b8256)))) (q (q (q (w 0x24ac76b8c9f0286 0x112c17f88d5210e 0x1dfc3c090ab1206 0x241c39f854f06fe) (w 0x22fc09f88d913ca 0x11ac71b84ba827f 0xbfe328873719aa 0xab21bfc7191bdd)) (q (w 0x1c2c17f444b939a 0x1a3438c8bd70eee 0x1876433861c85ff 0x19dc48582ff1209) (w 0x106c79849d58cf2 0x58443388e50c3e 0x14dc56790cf1326 0x16bc22e81fd0bee))) (q (q (w 0x187e19e8a67119e 0x14dc46c8a250f45 0x1154467861f0b5e 0x20c84d833d14ce) (w 0x3a3c46c461f917e 0x30c47a686ca8f47 0x421c46c87a311ca 0x187c4858675120a)) (q (w 0x22fc09f89d511aa 0x240c29b89808c3f 0xcec7c946cb8f02 0x22b44e4840708a6) (w 0x400c499885710ca 0x437a3d1c5371206 0x1e8c2b881431e6a 0x236436588e513f2))))) (q (q (q (q (w 0x19d446a8905210e 0x242c48186a90cf2 0x187c3bf87812156 0x187e09f8537117e) (w 0xc1428288671649 0x2b3c37286ed1326 0x217c34685f50b5e 0x19dc485890519aa)) (q (w 0x240a365c5370cf2 0x239411b8161219e 0x182417e827908b6 0x23544e680830896) (w 0xf8c09f88bf0d96 0x23641fa88cf1836 0x240a09fc61f07de 0x4fc3c090ab15aa))) (q (q (w 0xfd429b88cf11b2 0x2faa09fc61f07de 0x240a30fc1d3011a 0x2ea2365c23120a2) (w 0x406c46747a385f6 0x19ba42fc1090d96 0x18c7c04981a0a6 0x2b244728bcd116a)) (q (w 0x42442f8457080e 0x17d40f9485f827e 0x2b9c02c838683e7 0x4240aa81f3217a) (w 0x3a0c214844a83e7 0x60c0ba80eb00b2 0x106c3e386151746 0x37c3b588590c8e)))) (q (q (q (w 0x233c45a8ea3123e 0x8c411c814f0c12 0x30c4140890303fa 0x15b40f988e50842) (w 0x4fc084836302f6 0x37e483885f11aa 0x3ae0fe86091e91 0x2a5c17d84870c21)) (q (w 0x176c34c8c470976 0x242a0f9ceff1b7a 0xd2444e438798c2 0x327c210c37911ca) (w 0x53c59a485f81e2 0x2bec61d81fd0b3a 0x20a24fcc13f0a6e 0x239464f813b01c2))) (q (q (w 0x153c22b86cb01d6 0x233a365c13f02f6 0x406c22e890303e6 0x3ffc47280eb20a2) (w 0x27e43218eb90d96 0x2794483885f027e 0x3ae14a80df11b2 0x1cfc01ec1550079)) (q (w 0x3ffc74141f3827e 0x1b2e1ab82811de6 0x235436581f311c9 0x241c06f88d901d6) (w 0x3ae461901a81bf 0x37c1f783f5119e 0x4246eb40df827e 0x240c855813f11b2)))))))))) (q (q (q (q (q (q (w 0x2d8c47241f38f02 0x375c0788c9f0d97 0x1e0448190ab03e6 0x240a06fc0df027e) (w 0x7ce08487811706 0x3d7242fc7191209 0x37c43b448c383fa 0x1674429865f0e32)) (q (w 0x214448f8ae3120a 0x14dc0aa834b217a 0x230c618465f8212 0x4fc084865f11ca) (w 0x3bcc7ff465f8c12 0x230c01e88e49187 0x19d4485833d08aa 0x279446c802f120a))) (q (q (w 0x235409f873f0cbe 0x19e4485403d93aa 0x343c44286068cbf 0x4240f986750416) (w 0x42ac09f853711b2 0x1e04481877f1216 0x24120f9c0df007a 0x235401786078cea)) (q (w 0x242c0f9871d0cf2 0xbe06f803d0efe 0xfd446780eb027d 0x404a017c02f07de) (w 0x1c6470d403d869e 0x3ae13c904c81bf 0x4fe37286b91835 0xdca0f9c77719a9)))) (q (q (q (w 0x214c3d38c450c96 0x9e4156464b90b2 0x27e62358ab693ab 0x4372512ce870949) (w 0xbc4774a978a2a 0x12ec2438b12805f 0x438255bc7370ea6 0x1da2564c76b0b9e)) (q (w 0xaec25d87390b9e 0x2b5650986b90d6e 0x2a8255bc703156d 0x415c4278ae7904e) (w 0xc2c17a834300fe 0x12ec3759065090e 0x2adc3b485cf17da 0x284c219869515aa))) (q (q (w 0x42b44678a131592 0x1bb255bc02f0a6e 0x15bc185847d1cf2 0x43c1e3864b138e) (w 0x233c30482030832 0x2adc481852b201a 0x153c46c88bf0496 0x3d7a325c02f0a6e)) (q (w 0xbc46c8ab78212 0x1a5415d464b8c96 0x1ce4666876b1593 0x241256ac7690e16) (w 0x402c7f4464b8c96 0x24cc513899b152a 0xdcc4a687ff100a 0x17d429b824b0212))))) (q (q (q (q (w 0x1f1431c4b138446 0xbc0848373100a 0x1fc7574b258496 0xc6454b88b50176) (w 0x43c10189c70616 0x20fc4678f610832 0xeec2198903201a 0xec4e3c8bf11b2)) (q (w 0xbc46c824b164a 0x192e32589050776 0x3f5c3fa86b31441 0x155423187991996) (w 0x22140a981491fd2 0x88c4a683c5077a 0x17d429b81091626 0x1b4435c87b0910b))) (q (q (w 0x2c04880b4929b 0x12ec14584870a06 0xec40d481ad0736 0x2d639382bb06ba) (w 0x123c0068a4f0015 0x419430887990976 0x2d417082870fea 0x2d63a786dd0d26)) (q (w 0x1db43d8870b1999 0x2d40f745038e4e 0x1c9c3db40b583d2 0x89c03c809e8f6f) (w 0xec405a81ed0332 0xa1c14582bb1e6e 0x253428186930f6e 0x57c0ac859d1052)))) (q (q (q (w 0xf141de87e10286 0x106401d821120da 0x42b4467856d0282 0x1df44818885117e) (w 0x434205ac02f120a 0x1f2c6848aa105e6 0x1e640018ccb0fea 0xf141de8c5f02be)) (q (w 0x106401d821120da 0x3f408890ad0bea 0x1df448180b50007 0x118c3d540b5805e) (w 0x1f7c4c98aa10aaa 0x2de445788a9104e 0x5642ce876d0e56 0x317c3f083bd02be))) (q (q (w 0x106401d821120da 0xbc85685f50a6e 0xbc0018695057a 0x24143be8903016a) (w 0xaf603c8d58816b 0x192c46c80b51f91 0xec61dd803a816b 0x1df446c8903016a)) (q (w 0x166a05ac02f0c96 0x140e37f86fb035a 0x140a325c6b71b5d 0x1dac34a82bb0282) (w 0x233c509875f0976 0xbc2b68619215a 0x1bf4666864b13ca 0x2adc45f475f8df2)))))) (q (q (q (q (w 0x1f864f2802f201a 0x117c2b7847d1fed 0x24cc51385550c12 0xf1c1b987ff100a) (w 0x240c3f088cf021e 0x92c01785370ebe 0x1d7e4f28fc913ca 0x41ac3f0c2f50dc9)) (q (w 0x42b44678abf0d72 0xeec3b08b25138e 0x1bf437c802f0ebe 0x38c23afc9e50496) (w 0xc6445a807f044e 0x1d8635386d91a12 0xd0c03f82271579 0x1d8433586e7009a))) (q (q (w 0xaec2818bed0976 0x1be437e864b0866 0x2c1138c84809b 0x12ec18c8a4f116a) (w 0x1b5c36c87611a12 0x22b452a43438d4e 0x15bc42c88570f4e 0xa2c1a1866908fa)) (q (w 0x50c0268b8f0736 0x50420c800320da 0x10cc29b856d199a 0x192c12587010df6) (w 0x233c2fa86f90dfa 0x240c44288bf215a 0x1d5c3aa8fc9120a 0x2794482875f0efa)))) (w 0x26c02f016a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,29319661241965288960106517),(14,124521868339641412000743429),(15,792726454290980997),(21,108313439240333),(23,139094060081216),(29,53330676514869),(30,6896266878942124191754822730432516),(38,5132046386646686779333900090646569),(50,1475820599486753849348),(56,815239503753126021),(76,544759511306622050728527675525),(77,69218567184781239748165789),(80,1067465272343003277),(83,708130114515592900495888490500),(84,1884621247010420227576701431708689010356576277),(86,8412530502476195242009),(88,4422080338314117699579800034803847),(100,7047444454062500708488),(110,1860038327513047062),(111,1139537714687279268),(117,68915524037109542349537449),(137,15717068780756244143063044),(139,25389360799403214108672004),(157,626461740068109465145184551058),(158,954862087519273109),(159,633901773564598946090261651632),(190,129660873245405478073344021),(213,8080475631340185878675),(221,2271852729299684337512623165022254),(226,86441664509200697686990870),(234,102265387180181),(237,62870636581021727692275848),(249,77380587593330981445533873),(272,34155733495824480477544465),(291,3579060199205053530137),(296,4612194981814492127285),(315,2069045968050753350854671383977990),(324,74357793383910848532627591),(331,1072075721353374567144484126761),(336,8265100717857529208985),(345,220455974060076),(350,10268852361),(354,37479061875055253954797596),(370,1396146124343336982),(383,9445872508951535820988),(394,1540282755446358023),(425,1396149973036507155),(426,19042574141505591390339090),(436,1866130252360779871084523250941964),(442,103366241058964),(447,1139543212245663908),(451,16107995177),(452,170430141227046),(456,104465886920854),(460,2892057),(465,959372835784401053),(466,167681563672652),(468,124826092160020613624643610),(472,103910358917173),(474,9076897086833086128283),(475,14020088513050473570349),(492,19345063877848428137775132),(493,9445602263833748308140),(494,37478951172067865758367772),(496,106115557081245),(504,15975024496765919461384),(507,103915996954781),(512,9298023808193998979227),(513,604172774658078561908974387348),(514,1135011022027219100),(517,14094897806459651350560),(522,175926222905361),(525,633901773564603428798832500905),(528,73751411792018742365053013),(534,864796143829500051),(538,4612122915425703477313),(549,869296994006646920),(562,693271812246240726328182636550),(563,12987016787982039916561),(577,3763541157889266212870),(585,999917328669024391),(599,1513271053555212304),(600,139105066926284),(601,224306412503116),(610,1400670067352027156),(620,7564052382712138514580),(632,170982447521847),(648,77380587498732848476881044),(653,123709689569425),(672,27204004159657838140555282),(678,1031424932129874068),(689,120960574849172),(693,1130537661654278292),(702,122060220711062),(705,123709488226454),(710,126035128804232467466305562),(736,37480242601799905253621788),(754,72544072599577078910828676),(759,217709812637772),(760,1585320401255530525),(765,1585320400517718048),(768,1153060608197492941),(771,15301746791),(776,130857387475110),(778,1040456870329131143),(782,1873550777609060432),(783,5760432131980570209328891848458257),(792,5213205735017662670336687591825461),(796,1261055728781828116),(800,218259904036963),(805,1108018014988288207),(810,129757741613220),(813,130857387319462),(815,16106971177),(822,1026937276561793160),(824,9194242064),(846,9335178530960543547549),(858,15053047628335000698926),(869,12214526037),(870,279803768539737910165746728992),(874,4612100385331395133472),(891,1927607717301207090),(919,9445872482560639369390),(920,1711436584052031547),(932,1711436585126035516),(934,14020088505352482988085),(940,5213205735017699649397080919842949),(949,1153060608667254972),(951,1540284404713701401),(955,9445872508951535780027),(966,213856219611140),(967,170427993604121),(968,127008023117960),(969,218254266122244),(970,4612100396326377136148),(971,213858904293420),(972,222652312633348),(973,224851335888900),(974,959366236768223379),(975,216057927548972),(976,15385147558008749203476),(977,1040457420286337199),(978,29319845718413225780183072),(979,3547445),(980,1711436585461653596),(981,3189134524514913987693455437427224362512072708),(982,3318029),(983,127008492937429),(984,76473561164703735578198173),(985,3481873),(986,3547409),(987,1071983717189468310),(989,14647975849153043628057),(992,3449113),(994,3514649),(995,3547417),(998,3318043),(999,3350811),(1000,3416349),(1001,69787005312669075269939830548326416401),(1002,3514653),(1003,3547421),(1004,3383583),(1005,127008962699430),(1006,3514655),(1007,3547423),(1008,9445818464107209547943),(1009,1842018978516606982),(1010,2810153),(1011,2398355975300804935697),(1012,3481897),(1013,3547433),(1014,14020088513049668321325),(1015,222657145061452),(1016,217707194990636),(1017,1878068121400131634),(1018,222105241501740),(1019,224854020571180),(1021,841829755485587614731245502468),(1022,9076766458802244731033),(1024,1873533183275270176),(1025,11400650838089163833364),(1027,2140029502323630850052),(1028,2398324455052759318560),(1030,3137847),(1033,3547447),(1034,33853944789819434383802372),(1035,76171182081789450612244640),(1036,11363649248705133256724),(1037,1153060604975915181),(1043,3547457),(1044,1040435979809554582),(1045,37782916796576829731733536),(1046,3689754181594427990020),(1047,42540427881790067654734725452986269740),(1048,1098981675453816980),(1049,69521167673649411661299865),(1050,3763487110841554223108),(1051,85771571437601),(1052,33854018585810625662386222),(1053,217709342736460),(1054,3210026233041367990301),(1055,1085494518890045575),(1056,117111210000518),(1058,1139534415078260870),(1060,2793793),(1061,1153027620096827559),(1062,1531274456545517588),(1064,3468402264857574031380),(1066,1396151622304178214),(1067,3514711),(1069,1134992872366907445),(1071,16980549732),(1073,762589200042650530363560067078),(1076,118211459743846),(1078,15385147554160458506269),(1079,125908377272456),(1081,1085493419378909320),(1082,3416421),(1086,33853944789819433645621292),(1088,277332120254960645426268086335),(1089,73752887527039390570430612),(1091,3481969),(1092,1085493419378417797),(1093,1860053722890649650),(1094,100615582834820),(1095,11843372695856515293204),(1096,37782068102212808392048669),(1097,15435866153),(1098,1396163717603188786),(1099,1040455772025577641),(1101,29319919505397767626555414),(1102,47834460512306),(1106,227057540513854),(1107,115767265224433358701256726),(1112,1013398437112283152),(1121,9334921801040758481065),(1124,869283249036984348),(1131,689132662241525788),(1140,725165861937872960),(1159,11806353092076122857501),(1160,1441187618913443869),(1161,76473782525628764486344757),(1162,309514329740841444447195701270),(1163,1107989974220185750),(1164,846776247090651269),(1165,210015110283326),(1166,210015110283319),(1167,1540282755446382614),(1168,6383316631413488566420),(1169,210013029818430),(1170,1265563178176659478),(1171,28412966809682178847457288),(1172,436896997308571656),(1173,594281042735735437036121956501),(1174,11363577188362718978073),(1175,11363577188362450542617),(1176,125909249728676),(1177,3383639),(1178,3383607),(1179,4612122919274463871008),(1180,18740379584583234373206036),(1181,25691961310803128658108438),(1182,210015110307895),(1183,3416445),(1184,3121505),(1185,37783433354953239219109920),(1186,37783433323428041827393568),(1187,10330568524683647590420),(1188,1720442135448969278),(1189,66498963579883003948712076),(1191,1265563178176757782),(1192,14094708639879789994006),(1193,1544786353395785750),(1194,1540282755446104086),(1195,77380587588826834210037908),(1196,1396149973036736534),(1197,1396163717401862197),(1198,1531274456680013844),(1199,3383679),(1200,3137917),(1201,4612109403525766094877),(1202,563000536795168828),(1203,69217238861568196035125313),(1204,84627943612266493228793864),(1205,1098995421160833157),(1206,117112082702469),(1207,11363464594523139842073),(1208,720660063086346256),(1209,16443154556),(1210,9445872512251077689564),(1211,990909030104211609),(1212,279805582186631672750512930848),(1213,227806659927586938473215590408),(1214,16020111946448387969286152),(1215,1153054010859307228),(1216,9076879075184429351078),(1217,4501501003276764282912),(1218,36876406926330942429200416),(1219,60151327966379042438529044),(1220,4501428928088392564768),(1221,3121461),(1222,7932847631706153353351),(1223,2548021),(1224,227057339318366),(1225,3416405),(1226,3579060210200840740884),(1227,29319919527919614859722784),(1228,194071185047614),(1229,3514721),(1230,29319919527907518755242016),(1231,4169401061503622692881),(1232,1391648023146627120),(1233,11400380605617169367072),(1234,968378385771675798),(1235,127008023134358),(1236,210015110414430),(1237,3449173),(1238,25692699239112873404039188),(1239,14094852763866106617878),(1240,68725315657781),(1241,1099002018432434381),(1242,210015110414398),(1243,122060220317831),(1244,1720442134173589559),(1245,1720443783441031223),(1246,2810177),(1247,132506252263560),(1248,562997786539589664),(1249,4501500985682430394400),(1250,2629943),(1252,1720437186975481918),(1253,135802303979668),(1254,106115355779241),(1255,120960574922900),(1256,1441187618577842208),(1257,9445818439364976648352),(1258,824255500577480840),(1259,1153054010859290784),(1260,11363577185613537116185),(1261,84122639433780),(1262,9445872508951536042172),(1263,1153060608666992819),(1264,16980549716),(1265,3320765255823988736044),(1266,16980549684),(1267,1098981675319402643),(1268,1098995419684708499),(1269,9445818439365111021737),(1270,118210855846020),(1271,9335178524913699397813),(1272,9445872513898734166197),(1273,945888952177100037259702812692),(1274,1108020212937572502),(1275,1139531666433941652),(1276,1139544861513105613),(1277,1107989974219931795),(1278,9445872513898734067869),(1279,1540340480276619346),(1280,139105066664108),(1281,1585320400987488288),(1282,37782510954696409239445536),(1283,1139527817807241364),(1284,13758939272),(1285,105015844151461),(1286,3416373),(1287,1153060607593439420),(1288,9445872508950931939516),(1289,9445872508949925167261),(1290,1535760461839351828),(1291,117111746961555),(1292,9076807008793224503446),(1293,1139511323186667668),(1294,855784546259771542),(1295,3137857),(1296,4058707070319363227680),(1297,1391648023012311072),(1298,8412710707491702481032),(1299,3514709),(1300,1085473624411111560),(1301,76473782561664169179316385),(1302,1153060607593250925),(1303,1013428127349784711),(1304,8301741982433502462088),(1305,210013231210558),(1306,9445872508952140095696),(1307,1139543212849668321),(1308,116010759012502),(1309,210013029646387),(1310,1139534415481462938),(1311,9445872500154973159629),(1312,1531270607113969684),(1313,1139536614974136484),(1314,131407076188334),(1315,8892402623948336406704),(1316,8892298972975977406473),(1317,9445746390018014355616),(1318,1153060608667254963),(1320,227065190924350),(1321,9445818464106471497897),(1323,11843233067774922489876),(1324,14094852755069543628822),(1325,1860038328989499414),(1326,633901773896676373164203933900),(1327,869294244422164616),(1328,703187724824897537175839735820),(1329,968374537145335958),(1330,1085473624411127944),(1331,9445872482559699689625),(1332,2398346975799809458208),(1333,4612122896731656658969),(1334,4612122897831369613337),(1335,1391681012522254396),(1336,37783433282875301464145940),(1337,279804976653788186213557207060),(1338,2398346975800010735636),(1339,1711436584387518493),(1340,117111746961556),(1341,720660063086346385),(1342,169882935853116),(1343,208915598639164),(1344,106389051217826614903808017),(1345,87971199107217),(1346,4612235516961863745596),(1347,4612122919272450531357),(1348,1396151622304153638),(1349,3121473),(1350,74357129229057802105979026),(1351,87971467567237),(1352,1031448573777313925),(1353,74357940935341591244529842),(1354,1540284404713799750),(1355,1153054011261837488),(1356,1387154318989631508),(1357,3449175),(1358,77380587606836832391102641),(1359,4612122919274463854624),(1360,175928370536496),(1361,563003283426656294),(1362,31133160660864922755940356),(1363,1711498158918287452),(1364,76171329727819428086251716),(1365,9298240007366002417800),(1366,139100905971886),(1367,1724947384947671100),(1368,37783433305411993916112928),(1369,1387141674270367780),(1370,9445818439364641202336),(1372,11806767423241975103520),(1373,1396149973036736550),(1375,139100905914525),(1376,4501442454832206561312),(1377,75566866777478066511241399),(1378,4612122915425703395350),(1379,2810167),(1380,1139543212782207150),(1381,100617327853740),(1382,1139511323186667653),(1383,12544222866021097578525),(1384,68916630976864702724112537),(1385,9445818439364641030301),(1386,5192923330552647033851778346483895),(1387,4612235510912603635741),(1388,19647332235247982129479712),(1389,19647332235247982129446932),(1390,77380550699847784177729740),(1391,1544788004811014176),(1392,37783433354935644885319712),(1393,28412966863738020437475350),(1394,15384967400829514850329),(1395,238050777505840),(1396,37783433354946641343717405),(1397,114860497212360430753120276),(1398,1153045214430617760),(1399,10330613552982870114321),(1400,15385147574503101579341),(1401,92918531563652),(1402,1531305793096949828),(1403,1098981675453816996),(1404,9003042535651304448173),(1405,77380587534764394274947232),(1406,37783433354950489835978772),(1407,1711436585126035539),(1408,106115557138606),(1409,4612194975767178092576),(1410,1711436584052219964),(1411,621519652608819464237596442765),(1412,1396146124611698710),(1413,1098977826827509908),(1414,11363577184513824161817),(1415,382836208453287961),(1416,71333560125763489279221905),(1418,436895896790540313),(1419,66497856775238581375606917),(1420,1878051627853185044),(1421,19647332181193240051105800),(1422,29319845686869884097691656),(1423,959382182505652377),(1424,11437445230550092947481),(1425,292764214899187720),(1427,1099004218327867525),(1428,9003038032051945513128),(1430,26297162157928485549711380),(1431,1540284404713824326),(1432,12986944728738130296861),(1433,6937193211099269804917620864696407),(1435,176480005619772),(1436,4612100385331260874784),(1437,563003285909766176),(1438,19647258394216945212899348),(1439,9224227824150620070042),(1440,1396151622304055321),(1441,3579082729299630407712),(1442,139103053660317),(1443,1261083214357930006),(1444,13154451537),(1445,106389641590200916993515552),(1446,1031423831812767891),(1447,7821982485039053987869),(1448,1445673074249875464),(1449,19647258394216945212899336),(1450,1585320401323089945),(1451,1031445275242373253),(1452,75566940623001156706558099),(1453,15790975927630359339028),(1454,1445708812874547232),(1455,4259781443474712086255924619149459),(1456,1139527817807241369),(1457,5839167543),(1458,68725986730013),(1459,14020088513050473963612),(1460,1108007568553975958),(1461,92919471218836),(1462,3210012724991399206932),(1463,2398324453952576552982),(1464,1400637077976170516),(1465,4612068869480255070237),(1466,1098996520874180756),(1467,11806479192864883712025),(1468,210014908899393),(1469,68725181423645),(1470,37783433282889047305846804),(1471,12544348967910376710169),(1472,7822122132367738052740),(1474,4612068869480053448724),(1475,4612077878328240087065),(1476,1720442135448969310),(1477,12544348966810663952413),(1478,2878034374362090676251),(1479,12886466733),(1480,117657945956485),(1481,9076811512392852299974),(1482,1108009218089869510),(1483,1108003719121903763),(1484,118210789040275),(1485,118209782145156),(1486,9445746381770133455005),(1487,9076694401208206639236),(1488,9002857885317668724870),(1489,1080990916444233878),(1490,66497856833789775383339156),(1491,4095641104608263618604),(1492,1071983720276615343),(1493,1396163717603188789),(1494,91819959591047),(1495,9002826357370088792197),(1496,210015110225975),(1497,9445602261084499345565),(1498,1153060607928934560),(1499,9445818456958974943392),(1500,9445746396066401747101),(1501,5801001902343641559859666943655953),(1502,959372834039341206),(1503,9076870067985174544455),(1504,87971199107205),(1505,117111142907997),(1506,1130537659506532500),(1507,1139543209829392544),(1508,1040435979809603759),(1509,42041906573281625768097754890753949828),(1510,9445602263833748177041),(1511,1724930340168572950),(1512,103366240837765),(1513,1108012517093662791),(1514,62871448287302216013889668),(1515,9445872513900143747260),(1516,1108012517093875847),(1517,959366238378991749),(1518,9003042556540749947013),(1519,124807187701924),(1520,124806717800596),(1522,968391031027835033),(1523,1153054011731746992),(1524,1067447680156934276),(1525,5760432131981160568197341918691345),(1526,16175022289),(1527,9261364533069014925476),(1528,1040432131183132807),(1529,963869838073323654),(1530,74357940782199410422628500),(1531,563000536795193404),(1532,14020088513048594579485),(1533,1031423832416788613),(1534,1108016912255041711),(1535,1107986125795221654),(1536,9335183005420965167254),(1537,1040435979809628310),(1538,127007552766087),(1539,117659959222405),(1540,34155954825241364089143328),(1541,562997787881906205),(1542,72846082459336082153635976),(1543,66497856797758229383905413),(1544,549486988798468118),(1545,562997787680579609),(1546,117110136438931),(1547,1139534415078768788),(1548,1099010815599329485),(1549,139101174472878),(1550,15435964457),(1551,1108016365720871110),(1552,9002970490149545255045),(1553,9334876759545986883717),(1554,210015110225985),(1555,210015110225982),(1556,125355601207437),(1557,9445818456959444811983),(1558,117112149426308),(1559,3210026235790281318420),(1560,9445872482560169549984),(1561,1139534413736370321),(1562,1130538762374013126),(1563,210022760923198),(1564,1098981675319574661),(1565,77380587534779238151790760),(1566,68916889154720540321357977),(1567,3136320334185749331972),(1568,210018935742561),(1569,3579051193653321211926),(1570,15384967400829514850324),(1571,77380587606836832189685934),(1572,106115355779217),(1573,1787959290313760772),(1574,1837530776884428881),(1575,1130538760830238870),(1576,10330320812410021150725),(1577,1720545488266518553),(1578,11806425149670160670752),(1580,222657614962764),(1581,1724912745834553363),(1582,3579091735398031007769),(1583,436899197338763296),(1584,15301746729),(1585,1585320401255964704),(1586,1261054627055607827),(1587,1080994217999442092),(1588,29319919527918514005606420),(1589,170981440864318),(1590,9445872510600199241915),(1591,1026918033095172228),(1592,9003002017000365400221),(1593,1139527817807437981),(1594,15827450544176243048456),(1595,210014103674935),(1596,936862535100989575),(1597,11474018942780788867080),(1598,139102516822221),(1599,990909030104211589),(1600,1823973793681547270),(1601,1720545485649223727),(1602,7674638256169058181253),(1603,12987016787981436035104),(1604,25636356155),(1605,15532302638996890222600),(1606,1396149973036711961),(1607,3137817),(1608,14130629332913497522198),(1609,1589822349669490710),(1610,240188780772685948737334542358),(1611,1711436585461653564),(1612,210014908588079),(1613,4132476041012858945552),(1614,127008492937426),(1615,1139516820879220884),(1616,29319808824936074953621524),(1617,1139516820879220900),(1618,210013029621815),(1619,945814603091556729632995000364),(1620,134702322122836),(1621,47525620721578902731620967879788380178),(1622,130857387704535),(1623,990910129817165981),(1624,108312969494662),(1625,76473450488747290592059524),(1626,193520556802080),(1627,127008023158934),(1628,1391629878721429524),(1629,968378385771700374),(1630,37887460549781589250162963966414004372),(1631,1720442134375030846),(1632,210014103388219),(1633,56494056017969720086927536568496480277),(1634,12987070831177568526368),(1635,33853944789827131569438764),(1636,1589788262325731336),(1637,1819489987478298665),(1638,9076883578784056795311),(1639,9445602263833748308143),(1640,208919893876828),(1641,12986944723789791100945),(1642,132504104681649),(1643,999917328870596740),(1644,118211594346631),(1645,1724914395572043808),(1646,36875705778900111823470621),(1647,9445602263833278390417),(1648,237502699651134),(1649,19647332235236435579551764),(1650,1265564827913945120),(1651,29319919473846178935898120),(1652,74357461301979076122427542),(1653,117110136283270),(1654,119861197504711),(1655,2398346975800010866710),(1656,118211795656837),(1657,1715907196182986784),(1658,127008492937366),(1659,114362498031751),(1660,118211459817607),(1661,8412670172896032784516),(1662,1026937276561686660),(1663,132504439890055),(1664,76473782561670216627486877),(1665,122609439654024),(1666,13960265861),(1667,1026937277233332422),(1668,60479649620016),(1669,255035295425001063863829135382),(1670,9002970490152766840979),(1671,29319919527918515347783700),(1672,936857587298787463),(1673,122060220588167),(1674,1040453574142902404),(1675,36876406926330942429298720),(1676,37783101291041914310328352),(1677,959366238379032733),(1678,9002857884217687482516),(1679,1396151622304153622),(1680,1396151622304153625),(1681,10551960984264655446030),(1682,11437445232199360462895),(1683,11806208974138261053457),(1684,9076653868811560542377),(1685,12544240884268098854917),(1686,37783433354953239218593817),(1687,515044718053547161499015979150),(1688,12986944724889839869981),(1689,106389051217826614702506001),(1690,1153045214564835488),(1691,1035950524204638342),(1692,99516540985477),(1693,9335178533710396661980),(1694,720662262310944901),(1695,76473782561672966145056988),(1696,1139534415078654100),(1697,9445872513900143747292),(1698,235302871089214),(1699,968374535937269908),(1700,1085493418036592804),(1701,3579060207452061696022),(1702,29319919527919614859411478),(1703,14056855885013754445856),(1704,1540298698834763798),(1705,9076798001593969991833),(1706,703177750449056501326776868884),(1707,968382783818088601),(1709,1945617168344031297),(1710,66796730625444760787353622),(1711,87971199090823),(1712,37178048044889095121666070),(1713,309514329740872988338164072470),(1714,1031432078955454612),(1715,73752887527039391577047172),(1717,9003002020299101733012),(1718,959370086871089300),(1719,9003096601389706944685),(1720,1099008066954502308),(1721,1108003720128938134),(1722,74357424264358147099312296),(1723,1720437186371412047),(1724,125908847091925),(1725,125908847075538),(1726,9445872506202488479932),(1727,1153054011597529264),(1729,1031423832416821381),(1730,968391031162069127),(1731,29319919527921814218211350),(1732,4612122917624860639254),(1733,1153054010859307168),(1734,34156249986663389503799340),(1735,77378373745324965554774164),(1736,1387141674270367764),(1737,1098999269653364869),(1738,562996687028019229),(1739,4612122897829960302614),(1740,9002898420463094104198),(1741,1261037034668236822),(1742,10330613566177009647636),(1743,12544222866020157857817),(1744,12654903331561725681686),(1745,1585329197751713809),(1746,76473007717332334281031812),(1747,3579082729299630284829),(1748,120960574529669),(1749,1013431976714305681),(1750,4612068860134003310621),(1752,1013430876867518624),(1753,130857387729111),(1754,125908377288852),(1755,11363577188362316300317),(1756,1040449725517054102),(1757,8449559153044570308740),(1759,92919001432212),(1760,77380587633871626241056925),(1761,76473450448213247631343792),(1763,62871263855893024783581320),(1764,127008962683044),(1765,66497856775238581711192197),(1766,9445746397715132317841),(1767,1108003719927685270),(1768,3579091739246523244569),(1769,36875853429412795251048468),(1770,1396149973036736537),(1772,11843246591219194896409),(1773,1098995421161300116),(1774,19647332235249081641074710),(1775,11806208975237504303121),(1776,15385134050509878386741),(1777,170427993727001),(1778,1013427027905642644),(1779,1108007568553951367),(1780,1441205211435032624),(1781,122060220342407),(1782,28412044404934395033763862),(1785,14093875475599671697463),(1786,139102651064525),(1787,12987016787982039588881),(1788,1139528917520195737),(1789,11363757329598631878676),(1790,132505044287624),(1791,1585320401457348633),(1792,127006747459719),(1793,138003609215111),(1794,1013431976714674336),(1795,1031448024155627655),(1796,175926223011865),(1797,1441187618913443865),(1798,125908847075476),(1799,968373436022988947),(1800,1098999269652856979),(1801,1013428127551135879),(1802,76171182104294251924881541),(1803,125908376780947),(1804,8117288054694580748349),(1806,9445872510601273245907),(1807,130857387614374),(1808,9445746397715199697049),(1809,1396151622304178198),(1810,1135039063399170237),(1812,15680241429891399680048),(1813,127008022667411),(1814,4058720597062372016160),(1815,1396198901773951026),(1816,62871706577752443885592712),(1817,9335137994716411764893),(1818,1153054009650970799),(1819,1153054011597381808),(1820,1099008066954502340),(1821,1085493418707820751),(1822,129757741613093),(1823,127007553347720),(1824,11806353092076257116189),(1825,1004416529646256264),(1826,7933032305682778628231),(1827,8117436686676624883865),(1828,990910129817165977),(1829,1108007568822427798),(1830,1099008066820137156),(1831,131407076245681),(1832,132506252247176),(1833,1040432130579267720),(1834,125908376821907),(1835,87971199107207),(1836,100616052613255),(1837,9335137994716412084412),(1838,609139043696168096005036064937),(1839,123160269398222),(1840,1085491218409136281),(1841,1139534415078768836),(1842,1040432131183288470),(1843,959366238378950809),(1844,108312164221061),(1845,968374535467376775),(1846,123160269275341),(1847,1040449725516931225),(1848,1031424932129833108),(1849,92919471218838),(1850,810740302977540228),(1851,959381083127947397),(1852,1067478470241157318),(1853,15237433991081509568534),(1854,131957436039345),(1855,7121298999746992775313),(1856,633901773564598946092073427101),(1857,1040435979809603750),(1858,1076486769141743812),(1859,125359158239381),(1860,269899643983905993933721870342),(1861,3320765255824324354092),(1862,4612172460519766794272),(1863,47834460512309),(1864,4612181467719021535264),(1865,9335137998564367016093),(1866,114362498097297),(1867,123709689569486),(1868,15101280465),(1869,15237433991081979469849),(1870,999917328065290393),(1871,14094852756718811070486),(1872,115465033783040500491018262),(1874,37783433305411992103944221),(1875,1932061834005872648),(1876,824258248953528420),(1877,1441187619047702557),(1878,227055460048958),(1880,10330361346455935025169),(1881,7932924198398115102855),(1882,1098994319703179412),(1884,1139536614974202029),(1885,125908511531156),(1886,1400686561704026167),(1887,14093875484396838723671),(1888,1720443784515035223),(1889,12544348973408069525524),(1890,227057540513847),(1891,959372835650085017),(1892,1031430429688012936),(1893,10330307299411780313096),(1894,1031445275242807444),(1895,9003042556543770403012),(1896,77682560577619534850367654),(1897,869287647956312200),(1898,131957302001805),(1899,761196308224721044),(1900,10330613552982870097937),(1901,122060220457095),(1902,105181121517887267174752284),(1903,945892588104166460805685567520),(1904,1585381974309847072),(1905,4612122914324513988628),(1906,9445818463007295275182),(1907,9445872508951267483824),(1908,9445818456959444263057),(1909,1139534415213011092),(1910,1139543210634780829),(1911,1013406683718885509),(1912,80273543823400),(1913,9334921796642577686697),(1914,1837521980522930254),(1915,1153060607123431581),(1916,594282856124500891624589729940),(1917,11363649242107861958661),(1918,9445872508950126370961),(1919,1153060607526084765),(1920,75566940623003356736667826),(1921,1153060606586691772),(1922,1153045214430232721),(1923,131957436063921),(1924,9445872508950931742893),(1925,12617996332616565071891),(1926,1085491219550183581),(1927,954862087519248519),(1928,9003002017000365400198),(1929,56494725369673081613575009960063975428),(1930,968373436425642131),(1931,1013416029299310728),(1932,122060220211335),(1933,14362091615),(1934,73751153479045569762721879),(1935,85770296369245),(1936,127008694296791),(1937,210014103625815),(1938,1720563081526566937),(1939,1540281106178916377),(1940,3505273228957730586668),(1941,1022438075987951764),(1942,1261043631469543432),(1943,1585320401457225760),(1945,707149264137011332),(1947,86321931657350),(1948,210469454010749894714980565017),(1949,123323420545420914286247968),(1950,191870819483724),(1951,307037240588872628475169177628),(1952,96768365985945),(1953,72846488530926476014780590),(1954,2821372337869530704314619030365196269275062325),(1955,1085498366040055973),(1957,122060220588179),(1959,9445872508951536083120),(1960,11363649242107862130708),(1961,11363649243207575085076),(1962,96768366002309),(1963,954848886466486293),(1964,9445746396615688069273),(1965,8744747577974843482260),(1966,3468379745756368805908),(1967,391859901187694612),(1968,864795044384989340),(1969,1783478785128718412),(1970,1400655222267109405),(1971,2398346975799809384470),(1972,11363577191111095369757),(1973,120960574496901),(1974,990909029970133125),(1975,11437373172956055117849),(1976,1540282755446358041),(1977,188022327492633),(1978,87971199082632),(1979,11437445230550093045801),(1980,1720443784716410942),(1981,1860055373164896318),(1982,945823973447362953716993310764),(1983,1261021641035620360),(1985,8301994206003068993669),(1986,1932073379146440726),(1987,959354691828908165),(1988,9445746396615688069265),(1989,12618009843414642122777),(1990,1540314091997552725),(1991,73753182891143742128226472),(1992,15385134050510213890067),(1994,12617996332616565317651),(1995,959354691829022867),(1996,968391028141875336),(1997,108312298430598),(1998,5903665252851260653702),(1999,5792966772360890876038),(2000,1139534415213011140),(2001,1139534415213011077),(2002,175926222913561),(2003,9076798001592157913238),(2004,33551012259561783922475052),(2005,1842007985816510510),(2006,132505580740743),(2007,11806353092076257017881),(2008,11437445230550093021225),(2009,968378385771577497),(2010,135802303979684),(2011,62870046285209169761992837),(2012,4058720593213074628633),(2013,14130629346659406372886),(2014,4612109404625479065625),(2015,11363649245956354228265),(2016,1400688211173105726),(2017,9003074083391570214949),(2018,945823066051981443245023903788),(2019,1720442134777831503),(2021,34155733477832074415423532),(2022,846844077627690162641904517140),(2023,123323420671532149682978848),(2024,1842020078028251140),(2025,1720443784716410974),(2026,123323420617480157860151328),(2027,222105711403052),(2028,77380144857966263972266129),(2029,11806425149670294814737),(2030,959350843336884357),(2031,6490611260739975555614857920610321),(2032,11806353092076256960529),(2033,14647097629632178044934),(2034,10330568516986596392967),(2035,14094852772111974023247),(2037,76472970819353782246613160),(2038,1720442135247331383),(2039,139103322218702),(2040,93091014645392451370721300),(2041,14020088513049668362285),(2042,1139543211977179296),(2043,132506252263620),(2044,1139511323186667673),(2045,9445746381770603176093),(2046,9076838540037124972679),(2047,106115691372716),(2048,9076667379610442629270),(2050,11363487112520941248532),(2051,15054263590886797008958),(2052,210013029638203),(2054,9445872508951267090585),(2055,1783494178157273166),(2056,1139543212245418148),(2058,792301272474824569175759085589),(2059,11363433064927097757716),(2060,824242854582960260),(2061,391859898771775508),(2063,11806335077677747380245),(2064,8892344059559316725920),(2065,8449478080004806123673),(2066,1819489987813892140),(2067,1387176309222187044),(2068,1819489987679658030),(2069,1013402835428253844),(2070,1085491218543354009),(2071,1878099459092267090),(2072,815247201072816281),(2073,5192893615155299808382027172421801),(2074,132503634845865),(2075,1261055727976554521),(2076,1031427681043259561),(2077,85768417288277),(2078,1067465824917815432),(2079,1040432131384615062),(2080,1040440377856041110),(2082,6494042136800291659911),(2083,1040432131384664214),(2084,1720442135448633391),(2085,8892344059559316553885),(2087,5213146312383402212456345430057045),(2090,85772108210197),(2092,14942254526617757040644),(2093,1013422629388877957),(2094,9076897063191639670932),(2095,32945590042491546430193692),(2096,37782510954693660795650068),(2097,222660030251014),(2098,132506654990502),(2099,8458012418423302814398211323740166),(2100,761199604074553393),(2101,9076883578784056729766),(2102,3579060210200840937494),(2103,1085463728806232199),(2104,9445818456959310102673),(2105,9335137992517052792977),(2106,77380144848943670346776751),(2107,3579060210200840953878),(2108,3579082729299630039062),(2109,3579060210200840953881),(2110,79171347030041),(2111,1139541013222080686),(2112,1139536611954204808),(2113,122609909481677),(2114,42041723991981112420803132796804866201),(2115,1139536611954204825),(2116,77379554481081215631360206),(2117,4665511330522472070761542817587232),(2118,37782363340203724858834988),(2119,68916594074382001775902852),(2120,34155954870289456265691158),(2121,123709890871453),(2122,1720442132025958439),(2123,79172421296209),(2124,11806425149670294937632),(2126,132506520756388),(2127,1112515014659842217),(2128,1035945575193837702),(2129,127004733988935),(2130,247614305129878419112022188052),(2131,11806425167262682431505),(2132,76171329727819427079618756),(2133,1157564198831185984),(2134,3579060210200840937501),(2135,1035927981732978822),(2136,100617327526020),(2137,34156250040703833568493572),(2138,4612194978517433884692),(2139,12987016787981905371153),(2140,37782510945686460199043127),(2141,9445818456959310471328),(2143,37782068178760806374227988),(2144,1153054011597365424),(2145,11474257655553352679453),(2146,3579082729299831341076),(2147,33248928320056223494045713),(2149,1153060606586388576),(2153,9335137994716412084388),(2154,1720437186975481921),(2155,8117288054694178029629),(2157,851279296895164548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695236,get4 s2695236 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695236 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104c7b4898f1eed 0x1aec37140b58696 0xd0e18087e08283 0x10ec281ca1f1475) (w 0x1b662098a690daf 0x1343aac8931209 0x194c16586ec809b 0x173c3858bed1f1e)) (q (w 0x1a3438c876b0ece 0x42b446783b10eaf 0x194a3afc8d9005e 0x35d23b0cf8f0596) (w 0x176c16683ff0756 0x1c4c3218d4317ae 0xbec3b087050e16 0x240c7a7852b0dc6))) (q (q (w 0x10cc3af868d0e32 0x12ea3afc04d005e 0x178c2e78bed0282 0x2afc7c7870b1a86) (w 0x1a3438c875707fa 0x43c1e38c2e8eaf 0x1d7c4728757119e 0x1d5e46c804d005e)) (q (w 0x1d7e39b85cf0ed9 0x1d862ce82111a1d 0x211a3f0c77d1206 0x3d1c2aa86a71322) (w 0x3e3c328865308be 0x1f843b6870b0e56 0x1a3438c875f17da 0x233c2fa85370762)))) (q (q (q (w 0x1df4481802f215a 0x1df4481800311b2 0x428a001c02f11b2 0xc3ab43b184d6) (w 0x2e9a001c8d5009a 0x1363ba8771081a 0x1c2c39c8ccd0575 0x7bc6e58e748eaf)) (q (w 0x9b43cc90288fc3 0x25363568d8c910b 0x1b3a4c8c73920fd 0x1d843b449c78cfe) (w 0xbc2fa85370776 0x22a421c89b90e56 0x58c0ad9067103e 0x14dc1a5841320ee))) (q (q (w 0xa7a0adc02f0bea 0xfc01c8a950fca 0x20344e447618082 0x1fdc7ea47e59eee) (w 0x40a43568d08949f 0x295607e81110f32 0x62255bcac70ae1 0x134452e4abd80ba)) (q (w 0x1da44c8876a958f 0xeac1ff4991957e 0x2b1e563876487ff 0x40a2589c34b1ed1) (w 0x2542704b258622 0x1a6423585e30a46 0x22d42ed8f048bc7 0x7f4101820d119e))))) (q (q (q (q (w 0x9141b54b2b9206 0x1b345e98a20966b 0x1c9c10884190bea 0x1c64321815b11ca) (w 0x242c18d867b120a 0xbc21986190f16 0x29ca0adc90b183a 0x49458b46cd842a)) (q (w 0x2e0e4d08372962f 0xc46a867b1215 0x123c24e8f9c97a7 0x1da457684b097c7) (w 0x22fc11585db2196 0x294442344b19206 0x117c5f185550cd2 0x1c9c3218da5111a))) (q (q (w 0xa486b8b8294a3 0x11cc09286570486 0x23642ed822b14a2 0x2b6a528c6430e32) (w 0x80c21c85038a06 0x22fc52888cf078e 0x3a3c7af841911ca 0x14dc5e989050c12)) (q (w 0x56c481890b0636 0xc46c88d5005e 0xc48588d5183a 0x15c4573885882b7) (w 0xc6c29b8a550ec2 0xec01783670bea 0xc48588d502b6 0xaa3b0c02f11b2)))) (q (q (q (w 0x6543f0807f1486 0x357c0bc402b83de 0x3694015888d01d2 0x1c6432184b10eb2) (w 0xeec0f4867b120a 0xc48588d50ada 0x240c11585db01e2 0x233c08488bf0ec2)) (q (w 0xae46c815b021e 0xc542b790b30ef1 0x10e440e893312be 0x197401586090832) (w 0x242c46a831b0a6e 0x3f4088802f0006 0x242c60e88d902b6 0x6d2001c8d50006))) (q (q (w 0x28ec1b6402b8b2e 0x207c4af8a0d02b7 0xdb218ac439103a 0x12c61a584131342) (w 0x2f6a050c4df0141 0xd5c5fd475986ae 0x1f863be8ee68ec3 0x36aa521c77d2019)) (q (w 0x1c845934a51846a 0x2b9e3be8f4e94ab 0x3c9a593c7271999 0x1c946744b838a7a) (w 0x2f8e3948fa697b7 0x38525fdc2312095 0x17f46d14c2f80f6 0x264638c899098af)))))) (q (q (q (q (q (w 0x3c42666c2111a95 0x1dfc20d4ce98e46 0x352e5738dc28837 0x2eea650c53d1941) (w 0x30fc7894bbb8402 0x1c741fd89e69ab3 0xde438a85649ad3 0xfec09a871d0bc2)) (q (w 0x21b61ea886c9aeb 0x41e26c0c1032035 0x11f42504d8d829e 0x176c61d4da388be) (w 0x27fc3344daf87f6 0x1dac39c8ac893ff 0x36f655f8ac98ed2 0x35126e1c80d12b5))) (q (q (w 0x2cbc3cf8857082e 0x11f443b86a70bea 0xa0444b867d0cd6 0x1e7e36282950cba) (w 0x21de45f8f5f005d 0x1eda6a2c70b0ed9 0xa04820879f0cca 0x118c55246658e4e)) (q (w 0x264c54d8555152a 0x2e9c3bc88a91156 0x50c0ac8665120e 0xf14650841920da) (w 0x343c2d5803b077a 0x199630485370422 0x241c5d1814320d9 0x240c332890b0cea)))) (q (q (q (w 0xc472802f11b2 0x40b44c38e608ccb 0x714467479f8a6e 0x8ac41387df087a) (w 0x15c45b5885903fa 0x50c446802d10a2 0xa045d18e5320d2 0x1e7c4858675120e)) (q (w 0x14dc47286650106 0x1064304800310ee 0x413c7a241c5805e 0xf142ce882f0f16) (w 0x317c63483bb077a 0x10cc48182110076 0x21dc47284190c12 0x3a3c0e289050006))) (q (q (w 0x1e7a332c8d9005e 0x199400188770c12 0x2cac5d1908a8f6f 0x23944b38e730c62) (w 0xbc48586191d1e 0x71448286650f6e 0x21dc00188d91d1e 0x3fe44ca88ce838b)) (q (w 0x240c43b802f038a 0x82445f463191ca 0x1ede03684a88ccb 0x4ac2b7800b08fa) (w 0x211c44189330236 0x14dc42885530286 0x15bc6d18554905f 0x207440f89331326))))) (q (q (q (q (w 0xeec45a8319086e 0x16747fa8c3b046a 0x1c740178537105e 0x2354295877d038a) (w 0x182420c82030f3e 0x191c43b8ff9119e 0x7144728357005e 0x1c2c75c479f8c62)) (q (w 0x2ab43bb8bd70576 0x2b9c34686e305f6 0x714295879f120a 0x3002318c6310efa) (w 0x1c745eb837704be 0x1aa441a479f86ae 0xf2c4a6482f8d56 0x22b421e8779077e))) (q (q (w 0x215c2dc85a7104e 0x14dc2b8885110b2 0x1554231882e92cf 0x56449989930ade) (w 0x259c40e881f02be 0x235418d8a21087e 0x56610184190a6e 0x22340cc892b120d)) (q (w 0x56461180830cea 0x242c017854f0c8e 0x21dc7fc88cf0c62 0x27fa0acc1c511ca) (w 0x241c49986430e4e 0x10fc35386a9103a 0x3aa446a831b1442 0x14dc39f8159120a)))) (q (q (q (w 0x80c20c86311216 0x239443b8ff9119e 0x2d8c304802f038a 0x3474837800a82b3) (w 0x57e1fd891913ce 0xfec48c89e70bc9 0x8540c241c58e3a 0x926124836e8bcb)) (q (w 0x15da318cf37032d 0xc6423e8437137a 0x8d401888b50946 0x30e45d7837b0776) (w 0xd5c46a80790256 0x2a5c17a828c90ef 0x13fc7f74919a0ca 0x8d4774907301a2))) (q (q (w 0xc2c18c88b500fe 0x2462495c52b0efa 0x140c21d4919907e 0x259e8428e608a07) (w 0x261e031821f1635 0xc34189900907b9 0x10641118faf0876 0x40c0be8825115a)) (q (w 0x56439f88bf0212 0x265601785f511aa 0x10646448ccb0879 0x209c4af80410f32) (w 0x21c44328b431a9a 0x34c410e85af0776 0x233c1bc810d01f6 0x3c429b8ff906ae))))))) (q (q (q (q (q (q (w 0x1c7401785f502b2 0x240c4ca80030d96 0x164252443d91aa 0x429a4ffc189132b) (w 0x896112850f16ba 0x144439c82d71979 0xe2258dceff0ed6 0x2ade3048161156e)) (q (w 0x2412595c6ad1441 0x2c6c4fe4b5d97a6 0x340258dc3fb0bb6 0x1c7477c81ef160e) (w 0x2c6c3be83fb0bb6 0xc6c20c8986960f 0x22fc45a814f005e 0x242c583822b045e))) (q (q (w 0x5640788b1b0efa 0x2c1e5ae88d5087a 0x220c132814310ed 0x21de1ab837b1616) (w 0x209c3f883cb086d 0x9bc13688590f26 0x58455b83510ae2 0x106443b88e5113a)) (q (w 0x14ac49586090406 0x235421e80f10a6e 0x43482a8b5d0e3a 0x56458388cf01f6) (w 0x318446a4877805e 0x21de43b88839216 0x1f7440e901503ed 0x7de1018811126a)))) (q (q (q (w 0x7ec2bb80ab1069 0x8d43ec8933116a 0x3fbc21b89d7103a 0x241c3f889190796) (w 0x9c413683510f26 0x7dc1c4889504de 0x182446a82031256 0x7de21281610702)) (q (w 0x27f244ac14f1821 0x176c46c83fb178a 0x3c445f90550212 0x21dc38c843d02b2) (w 0xbec556879e913b 0x14ac47286e3111a 0x1a340fb8ae71112 0x43407d8e33119e))) (q (q (w 0x56429b8e33119e 0xc44e8877087a 0x411c48341f7805e 0xeec55682031812) (w 0x1d841bc88cf111a 0x2d8c47283571ff2 0xbc0fb890b0636 0x1c6446a815901e2)) (q (w 0x7de001889d10ee 0x106421f89bd123d 0x22fc0a782090c12 0x23543c088ef0636) (w 0x10f40fb877d1216 0xc7fc86ca8f3f 0x1c9c5fa489d8f3e 0x1aa43b0888d120e))))) (q (q (q (q (w 0x2d8c1018a2111ca 0x227446786090832 0x1c640ac80f10f3e 0x1e04477831b10ee) (w 0x7dc3be890b11aa 0x3492001c003087a 0x7de20986b118d6 0x2d34840847315e5)) (q (w 0x1a843d8443d9aca 0x3c40a180a88f3f 0x240c2fa8109117e 0x240c001802f20da) (w 0x2392054c15911b2 0x22fc82a907b1436 0x275243bc15901e2 0x20c41f38aad206a))) (q (q (w 0x1c740af489d8e3a 0x1e6c230900682bf 0x264c4af81630aa2 0x219c4328b431a9a) (w 0x3ec698821d0b5e 0x104c0af88cf021a 0x21dc041889d11ca 0x14dc21e89050bea)) (q (w 0xc017815901e2 0x12ea0afc0a91206 0xc443fb41638d3e 0x10f40e2469f862e) (w 0x23942098778838b 0x1044af903f105e 0x2d0c6a688650286 0x87429b85f51a62)))) (q (q (q (w 0x233c08680fb0b5e 0x241433a8907038a 0x2a40af890b087a 0xbc0ac80f10a9e) (w 0x233a054c9030006 0x42445f810f2056 0x56407880030152 0x286c21040fb91b2)) (q (w 0x1c740ac80f107f6 0x22744b3415f81f6 0x3c405490870106 0x4154001856d0a9e) (w 0x71607d815902be 0x21641bc88271571 0x14c208857317e6 0x33f418f88e508fa))) (q (q (w 0x50c12c88b5111a 0x421c78e81fd046a 0x242c5b58dbf0106 0x1c740af9055038a) (w 0x15b401780a901f6 0x56407885370a9e 0x1c4c1ca40038006 0xb4c7c7402f8e0a)) (q (w 0x1de2054c6431ae2 0x1c4c353839b080e 0x11f40a1866f0c22 0x24cc4af8a950ae2) (w 0x3a0207dc5f50e4e 0x5663be868d0bb6 0x1c745568c6d0575 0x1c2c37e876882bf)))))) (q (q (q (q (q (w 0xe6e23484ba838b 0x18e2210c5f51ee1 0x108621088590f8e 0x3b647978c9b0c49) (w 0x257c3e2899b0816 0x92c1b787ff100a 0x14f446c88d5120a 0x17d421086f50dde)) (q (w 0xea210c2230d8a 0x21de467843d878e 0x17ac44ec4190a05 0x275c4bf83bb03fa) (w 0x23e446c85d315aa 0x278421089030efa 0x253a210c7270006 0x22fa48cc639029e))) (q (q (w 0x102c44044218842 0x22bc79789230ee2 0x25f2205c6ef10e2 0x108447248818496) (w 0x24ae4a781848843 0xdba4a7ca571f5d 0x259e1a781491972 0x3f5c8148a232009)) (q (w 0x259c4a78799082e 0x18402e85f50446 0x3f5c59587f4929f 0x14fc0a4892a92cf) (w 0x259c1de83149257 0x253c12287991fae 0x24ac18d805d00c2 0x259a4a7c2230bea)))) (q (q (q (w 0x6124b3c3bd078a 0x2c944b34925924a 0x1086210888292cf 0x2972441c6f12091) (w 0x3c8c527497d8e6e 0x28344af8871200a 0x105c3df87bd0f8e 0x253c510818b081a)) (q (w 0x253e18d82230bea 0x2b0c4dec5450975 0x19a415d84870e72 0xb5c4fc87271752) (w 0x190c23786511262 0x2754353894e93ab 0x11bc328868d1216 0xc47c864313c2))) (q (q (w 0xb46a0494f91ca 0x190c23789311b4a 0x1a340548e5a93ab 0x253c4ea89028153) (w 0x2354210800311f2 0x281a210c8bf11b2 0x280a4a7c1210a8e 0x280e0c587c710e2)) (q (w 0x53c31283990309 0x1eb43fa4a1b8bee 0x288e35c86ea8f5b 0x3f32527c14f0309) (w 0x1efc3de8a0d1266 0x2414125814f030a 0x3ffc4144a578bea 0x194416b8b911053))))) (q (q (q (q (w 0x190c23789311b4a 0x23e44f0856d14ae 0x22fc46a88d90006 0x23bc47288bf0416) (w 0xb46074a578842 0x178423789311b4a 0xb42b14ab78c86 0x2b0e23c8a911573)) (q (w 0x2b5460d844d1445 0x174c393852b13ae 0x23e44f08ad58f02 0x27546304af38006) (w 0x23e446a8af31216 0x2bce47789030006 0x81c583c52d1169 0x240c3c085d30c7a))) (q (q (w 0x2bca58dc1fd11de 0x108621088e514ae 0x189252bc79b1899 0x13b47d44af39dbe) (w 0x10ec592843e9657 0x4e42b24b259fae 0x1cdc2a28b591b26 0x2a7422e4b4d8e36)) (q (w 0x18246a84a9d88ae 0xc47c4b5996f2 0x3d5416b826896bb 0x14f42054b638552) (w 0x1e2c2fa85710d8a 0x177425d440b91de 0xbdc15d4b918b96 0x257c35389ae9747)))) (q (q (q (w 0x11f443286111266 0x2ea62fa889b0c4a 0x1c3439b8c7d0975 0x2f161dd8e08975f) (w 0x27843b4872b16f1 0x2f4e00188f90ba6 0x364c25585451d31 0x1ef2607c47100f6)) (q (w 0x182431c89191d5a 0xaa248cc8ef0832 0x106c3764c1185ae 0x19c47694c23867a) (w 0x308c485850f116a 0xa0414a8ba90a0a 0x8f4040844a9847 0x30c461183f507c6))) (q (q (w 0x19c2611c9030502 0x242c5d482ad0a1e 0xa54611877f1da2 0x82c48182810e4e) (w 0x19aa5d4c903029e 0x1da40e2870f1cba 0x42c2611c2810e4e 0x28741c98f55008a)) (q (w 0x306c221844d0896 0x1c9c56a8c2307c6 0x1e0461885d30502 0xc4f088f91752) (w 0xf8e210891911ca 0x2cca210c3171fad 0x101c35386110cb6 0x3ec37789230ee2)))))))) (q (q (q (q (q (q (q (w 0x257c49987270bea 0x174c2ed88c681f7 0xefc1e587f48897 0x10ec21084409233) (w 0x31f43868d3e8843 0xac48144ad58d26 0x1e64210cb250842 0x3ee14080fa964b)) (q (w 0x3a0a599c34d06d9 0x1a9c20386730e26 0x15d44d7892308fa 0x1c9c499895f0ae2) (w 0x1a9c5df856e9847 0x22fa5dfc7791246 0x14b425543e387c6 0x39ec1d889ae98d7))) (q (q (w 0x370409c43b19f16 0x35ec2b1870d0a8e 0x31b623787810ba6 0x1102650c1210015) (w 0xafe1e28373057e 0x18e43de89351c45 0xec265cc3e302aa 0x17d40aa893312be)) (q (w 0x32f610581848763 0x338265cccb911dd 0x109474d4ccb9026 0x2c6c0c287bd0c12) (w 0xc0aa861911f2 0x55465e4ce18866 0x1ef265ecce11206 0x33844818cbd0762)))) (q (q (q (w 0xf8e46c83e31972 0x12c61e283170961 0x23121f1c3e3117d 0x32e6140827d1b7a) (w 0x36f459387110ac9 0x255a65ec5e10e36 0x12d4841495781e2 0x3c4706895699c3)) (q (w 0x185a680c5d307c6 0x25fc8328a070a8a 0x233c2b68d1d8ba6 0x3c42e98d011972) (w 0x240c38d83e30202 0x34c623a84ba9a03 0x36f24abc9d512ad 0xa1c68e4d3f850e))) (q (q (w 0x1c6c2b688e51b7a 0x4044ab88cf0ba6 0x2c924abc3e301e2 0x3d4082817f00ba) (w 0x34044ab890282ff 0x22524abc00311f2 0x141c3f7853d0e66 0x219479786250842)) (q (w 0x242c07d8223103a 0x3ee2fa88e511de 0x1a34592c32716c5 0x17847408dbd1972) (w 0x233a462c71b118a 0x3c407d88c5197a 0x3ee4ab83e30202 0x5fc21090590311))))) (q (q (q (q (w 0x3d4082881d0f7a 0x257c0a78b58918b 0x235411188c51266 0x308a462c8ef1216) (w 0xbdc3754cb9829e 0x1894282865b1d06 0x36f435c8cb910ca 0x23bc2f082231a7e)) (q (w 0x3ec46288e5119e 0x17d41f181010e36 0x3ee00188f912ae 0x281c2478711112d) (w 0x1854422465b908a 0x196c46746159c1a 0xf8c08080f111ca 0x1e7a32dc0fb0f16))) (q (q (w 0x12ec74186bd171e 0x1c5438885450ce6 0x305c145848f08d2 0x1c9c4ea88450ac6) (w 0x1c6c32d88e5119e 0x3ec3c5844b01e2 0x2d7400183e30202 0x112c3be89028897)) (q (w 0x1b443b6444b81f6 0x1c44835866b157e 0x233c2f08a070e1a 0x239438d87270502) (w 0x18643c5810101e2 0x20d232dc00311f2 0x1f1c276818900ba 0x257c2058575135e)))) (q (q (q (w 0x88c2fa86191266 0x12bc76e440b91de 0x1743c6884310ba 0x62457786210c4a) (w 0x1cfc20587bd10ca 0x1e2c36285f50006 0x53c47782230c32 0x414080865d11aa)) (q (w 0x3ec225865b01ea 0x8c454e40fb87c6 0x1da43868a068817 0x23e446783f50bc2) (w 0x404078800313c2 0x3182225c0fb07c6 0x17842b885351d9a 0x12be499800311f2))) (q (q (w 0x196e06187b510e1 0x1af419480b30611 0x1d7c3d884bb050e 0x24c7ff8ab71df2) (w 0x22d411681ef012a 0x53c25787bd15de 0xfd42f08ba911aa 0x233c85589031216)) (q (w 0x1dfc4f088e511f2 0x3ec219844b0f02 0xf8c07880030202 0x3ee0a98abc8167) (w 0x240a059c0b311b1 0x23e446785e10c2a 0x215c4578ea10006 0x23bc71188111026)))))) (q (q (q (q (q (w 0x9bc442444b82aa 0x20741b3817f053e 0x203c49a8cef0fd2 0x242c46a8e230636) (w 0x554078844b11de 0x5fe07a81050202 0x36f4740827d1649 0x3a820acc77d02b2)) (q (w 0xeec5e9426f82aa 0x2a4482824b06d6 0x240c3be815911aa 0x283442b88af04de) (w 0x388c40588111026 0x23e446788ef0bc2 0xd2c080817f13c2 0xf8c46c81550006))) (q (q (w 0x22bc74f40a98166 0x5547b789531026 0x56648184250bea 0x5fe1fa87810815) (w 0x278447c85e102b2 0x2cc05488cf0006 0x2a646c83e30202 0x15a2059c34b1a41)) (q (w 0x33940c4415988d2 0xd9e3818c3484df 0x17fc1b5c53d0ae1 0x1e343dc811487c7) (w 0x102e29f8f94822b 0x15a225c0a9117d 0x125624a86730a02 0x12be3be85d313ad)))) (q (q (q (w 0x218a30ac7f70d69 0x26847df46b5806a 0x1e7e1a58fbe8f1b 0x202c0dc8a0d1ea1) (w 0x3d0446a41b99bda 0xbf460d47b5917e 0x15923dcc45b08ba 0x1c2456847e9823a)) (q (w 0x39346da480f8e0e 0x20d638d868d08de 0x1582421c10b1df5 0x217638d85cb0a8a) (w 0xdb2431c08314c9 0x1ef4506893312aa 0x4046cd88858f7e 0x19dc4824897829e))) (q (q (w 0x22164428184918b 0x5847b78f851021 0x2686129837692af 0x275615a82b70861) (w 0x12ea55bc7ff1ea1 0x10944ab4abd8d32 0x2f5a4abc8c11172 0x17846e04ad18e16)) (q (w 0x8dc2574aef8e36 0x2ea63868560964b 0x225a5e9c7270c95 0x234a44bc3bb0c12) (w 0x33544ab84551ffe 0x35f43b486950e72 0x22e40bf88c1112e 0x225e59285d30e36))))) (q (q (q (q (w 0x20143e281ff149d 0x22e608083bb06e6 0x3ffc49a895b11c9 0x293c22a87bd080e) (w 0x1a5439c81fd19aa 0x22e46be8769153a 0x5fc12588cf0202 0x1c6c44b8905117e)) (q (w 0x1ba244bcb250ba6 0x2bc06648b989fa 0x2b22460c32d00d2 0x4046c848d39836) (w 0xad419e80ea92af 0x293e1f7909e81d7 0x18ca54ec23715d9 0x121c289866909fa))) (q (q (w 0x2c9628986329593 0x26f261ac0e10271 0x3bc265ccd7b164a 0x31f42558c0f0a8e) (w 0x2b1c63084d711aa 0x242c2e9871b14ba 0x26843508d7c981f 0x174c52e870f07de)) (q (w 0x2b245d749a18e36 0x2b262e987030e16 0x241c5648c0f0ec9 0x174c38d89050cea) (w 0xc6441e4ac99216 0x2af470e8e62981f 0x2af62e9871b1a62 0x306a65ecf0902bd)))) (q (q (q (w 0x8cc5e34ce58656 0x34062d9862699df 0x296268ec30d087d 0x10940b08953114e) (w 0x296620b8d1c914f 0x251a68ec32d0575 0x1fc2554947842e 0x2ea65d487689a7f)) (q (w 0x2ea26a8c28b1d05 0x18244534ba98e36 0x10ec18b9024914f 0x142c6804d658882) (w 0x170e79e85c29a03 0x31426cdc0611fa1 0x24cc5794c5180c2 0xc4c2204af392be))) (q (q (w 0x1042414da38796 0x3132241c56f0ae2 0x370631286210b46 0x42626e2c4270ef1) (w 0x1fbc6b28919081e 0x35964468198881f 0x1e6a6e5c5171c7d 0x12926ebc10501ea)) (q (w 0x1dfc4f54def88de 0x1fa24f5c3ef1186 0x133432847e98a8e 0x48c2b24df189a2) (w 0x1c6c56a4e158a8e 0x8d431a4ad58ba6 0x12ac02484a09c37 0x306c2218d289c3b))))))) (q (q (q (q (q (q (w 0x2ea2694c7150e0e 0x174c4d083ef08d2 0xf1c7554e278f02 0x18240b080dc9c67) (w 0x394e07a892a9c9b 0x54e0a984810ae9 0x36aa29fc53f1e15 0x10a459f4dab845e)) (q (w 0x396e5ec8194967f 0x32f272ec4d70ed9 0x1dfc4774e758572 0xc843cb87f89cf7) (w 0x3a7e33b88d49d03 0x2072750c4071d05 0x1c0c3ab4e4d9c9a 0x3a8e1e48ae08eaf))) (q (q (w 0x15ea754c0791fb9 0x150c5034eab8a86 0x307e35b8c1e9d5b 0x26fa757c6ff0af5) (w 0x10647514eb788fa 0x4240c24ea38412 0x3b463408e8c9d73 0x2ac62da83d51561)) (q (w 0x12d429086c31e8d 0x16a408a4ed3856a 0x4563c9883b201e 0x19ac33480550519) (w 0xdb44c5874a9dbb 0x3b7e1ea810f0b76 0x28560878a151715 0x3a41d681d7035d)))) (q (q (q (w 0xb5c0ea8032835f 0x127c00582b705ba 0x15ec6f386a10936 0x1da43b586f90e32) (w 0x2b1a0d7c0e9035e 0x171c39b852b1af6 0x2b1e47c89e10a8a 0x1da41d681d50331)) (q (w 0x15fc2be86f9093e 0x12dc2a48a3d035e 0x18dc319852b0e6e 0x263c4974b8b8b8e) (w 0x8ec4f888d91bc6 0x1da447283bb03ae 0x6bc2bf86f90e52 0x22fc47f8549147a))) (q (q (w 0x1cdc25b852b0a5a 0xc2e386330c6e 0xc5c588fe835f 0x430c71141af835e) (w 0x2b1a0ebc8e50696 0x6be2e38633035e 0x6ba047c7ad011d 0x1eb63c081af8c1a)) (q (w 0x28f634a83f30ed5 0xc2435f8d3b01d5 0x9e4156806f016e 0x1da4221844d1836) (w 0x27c425c86f90e4e 0x8e43c087370b8e 0x23fc00189e0816f 0x35ec3228b4c9717))))) (q (q (q (q (w 0x34ee3d688fe969b 0x112c47c85451699 0x171c4f88d3b0006 0x2d3611b87810e6e) (w 0x23e46bd889714b9 0x1e044f8800311b2 0x1be438380b711fe 0x1cdc2e384b7169a)) (q (w 0x2b1c31e40b78f5a 0x1e0469d8003016e 0x2e2c3b440b78b8e 0x171c3d680b707ea) (w 0x2bea05bc7810e6e 0x3ac46947ad9862 0x1c6c2e9878113d6 0x35f43278ba881d7))) (q (q (w 0x174c3c08ca307de 0x225e27c8f6c8c9f 0x1e0465c8c6d0a26 0x2af425a871b0ba6) (w 0x193e05b87810c9e 0x3a7c3c080eb1591 0x193c482844b120e 0x2b1e4e6845481d7)) (q (w 0x3fac1f788c30e72 0x174c32780eb13de 0x2f2a075c8f90f02 0xe4c1c8870301c2) (w 0x11540f983471096 0xfbc3c0825f1ffe 0x327c651802d06ae 0x3d2c09d43479866)))) (q (q (q (w 0x3fac2e9862b11e2 0x32a41a387ad1b5e 0xd1e07587810e7e 0xad41488cb711f1) (w 0x1ca40b79001072e 0x3ac47f835f0012 0x1eb6242857a8c9f 0x150c7d18139182d)) (q (w 0x174c0bf88ff1187 0x3ac32789e111f2 0x183c592417f868e 0x30c46948d7a868f) (w 0x2b1a327c7810ba6 0x1da434d87391ffe 0x5fc3c0864f1afa 0x23fa327c71b0ba6))) (q (q (w 0x3c0c4d040eb81d6 0x23c63c083ef13d6 0x183c2218f030975 0xd7c0b78f4b072a) (w 0x23c47fd8c311186 0x193c07587291f42 0x3ae0bf80b70f02 0x3bcc09d816f2001)) (q (w 0x3ac47c413b86ae 0x4ee394813a81d7 0xe5407784290365 0x1ca41af854b02de) (w 0x18ac0b1876a82ff 0x242a0b1c5830afe 0x241448384298cea 0x106e34d841b0c9f)))))) (q (q (q (q (q (w 0x30c439480b702c5 0x106c3b341638f02 0x110c0b1870d0dfe 0x1ca473283952002) (w 0x306a0b1c7811862 0x15fa20dc443143a 0x1c0438a841b1456 0x30c439481630e1e)) (q (w 0xe3456341638f02 0xee44e6438d86ba 0xe3c608441b88aa 0x1d9c20d8fff088e) (w 0x2dc7fd81b11862 0xb7a478c781071a 0x7e0058255003e 0x1a6c5b147538ea6))) (q (q (w 0x3ffc1c787530ed6 0x23c439c89cd08aa 0x2d8a3a9c1710f02 0x111c1c7801f0e32) (w 0x1d4c37d841b1ffe 0x5fc0d88c31071a 0x5c405b87811ff6 0x3d54005401f82c6)) (q (w 0x7c2268c1b04f2 0x4f40bf816302e2 0x1e047fd8c310276 0x7e075854f016e) (w 0x23fa09dc4fb0dd1 0x5fe07581638006 0x183c3d6401f803e 0x352c226876a871b)))) (q (q (q (w 0x2fb4245863d1cf2 0x318433b890b120e 0x12ea20dc781120a 0x1e0420d8601068e) (w 0x3414005434791aa 0x12146898f4b0837 0x3fbc300c60f0a26 0x3ac2a780b7068e)) (q (w 0x34d200fc17f003e 0x18c7bf40eb8c1e 0x8dc07584ba82ff 0x1d4e5ae88fe868f) (w 0x1e045da80b7068e 0xd1e2e9801f046e 0x2ed41a38aed0975 0x7c11b80b70f02))) (q (q (w 0x2de388857a803f 0x25d21a3c60f1b99 0x1be475747ad8df2 0x3ac5da84ba91e3) (w 0x25d611b8781035e 0x183c4d0cf190951 0x33b40058e990976 0x28224e6c781035e)) (q (w 0x313a4f7c48d008a 0x27d43b24a1d8e06 0x39e24faca1d0f5a 0x175c4fa8df50d32) (w 0x27bc246851f0f02 0x12ea4e6c9cd0016 0x5ca4f7c781035e 0x164c3094a2b800a))))) (q (q (q (q (w 0x1de22c9c57d0b02 0x1562563c5f90d56 0x1f1c083818b0026 0x2b26433899310e2) (w 0x6124abc3d512ad 0x34a57dc189001e 0x1fea5a6c52f0672 0x34ac0c2818b0072)) (q (w 0x1c942438c1e8ff7 0x2cd61e98b349717 0x2f2e1308be11521 0x154c01c8013187d) (w 0xe60c2818b0ab2 0x304618783111935 0x152c1af816f01dd 0x1c2438a857a9863))) (q (q (w 0xf3c46b83789867 0xea46bc3630776 0xf8422b4c3f8792 0x3840ba4c4f8462) (w 0x12d42668f4282eb 0x31b67e18372899b 0x3f8a651c5d91c09 0x262c53b4cb981fa)) (q (w 0x34ae7bd881c9a53 0x158a660c41d1981 0x10943f24d358baa 0xc7c10f84408fcb) (w 0x35f610f8eb09a77 0x37726d7c5d5195d 0x1e626e6c34b0792 0x1b02702c0f7020e)))) (q (q (q (w 0x399633786690602 0x3abe22b8a0b08b9 0x409a758c7230ac1 0xede1db83d3049a) (w 0x3d6c32c82d31749 0x19663078de685a7 0x27025d2c60d1bcd 0x1c8c6b549c1841a)) (q (w 0x12847678aa89ad7 0x98c01184a49d9f 0x2aa432882d709a2 0x1e0c2988f889dcf) (w 0x1c2c26a8e5c9dd3 0x4b42b34e5d8dfa 0x35b60978d6c9de7 0x8543a48a8b18a9))) (q (q (w 0x1bd45be4a8b879e 0x200e40183710de2 0xde250ac3d51429 0x1d4638e870f0ea2) (w 0x3b925bec5b10c4d 0xb2e15a82cb05ae 0x2ae2584c2711611 0x11bc6dd4ab98062)) (q (w 0x3c0e19483e09df3 0x2b6277ccef91b69 0x2b2c8004ad98792 0x3c2e721857c9597) (w 0x3c462ef85cd0975 0x2e4e39284911725 0x3432789c6a51afd 0x174485d4d0d8e46))))))))) (q (q (q (q (q (q (q (q (w 0x4041ea83729e3b 0x6d62c881b49e4f 0x7ba686c5471a19 0x392a0f3c1e70802) (w 0x122c7fb44018c1a 0x3bce2388ef29e63 0x34d279ac5cd0ac9 0x1c8c70a4d358252)) (q (w 0x1bc437a8ae89c2b 0x28543778ede9e7b 0x38961f78e249dbf 0x3d0601680e50015) (w 0xd2c10a810115b5 0x26ec27787729e87 0x3e401f895f022a 0x37742de881d002e))) (q (q (w 0x2ce421d8ad915b6 0x3d0c396834b14d2 0x30b200bc3cf0826 0x357c0ce8565004a) (w 0x9611585d51a6a 0x430207cc20d1bbd 0x59c2c041158d2e 0x12d425c85e68d2f)) (q (w 0x2a7e2fa8a9e95b3 0x14ca616cd611305 0x11d46f2453389ea 0xe26406838888eb) (w 0x26625b85d90131 0x1b5269ac3070175 0x25845b34d618832 0x35826efc72d123a)))) (q (q (q (w 0x3d0e2dd8de5879e 0x41c27a2c6ab2119 0xc644e04f49846a 0x3b866498ee09383) (w 0x4e27a6c0dd1039 0xcac3614f4f800a 0x125c6c24f558dc6 0x16b429b8d0e9b0b)) (q (w 0x11661f084589eb7 0xf6620e842307b1 0x246a7aacf550dd9 0x3c0c5e64f5f9f76) (w 0x166439e4f039766 0x7ca1dac3b50e2e 0x3ba0f9c32b1836 0x165438b436186c2))) (q (q (w 0x39607080e50afe 0x34d22ccc68f1c71 0x1ca46a9473d8a02 0x354e3928eaa9a6b) (w 0xf62502c5fd1409 0x143c54043d98826 0x2cc42fc87fa9503 0x1b443b447fb8b5e)) (q (w 0x32b438686d18eda 0x1de2598c6ff0e22 0x7ca755c5fd0832 0x82c31241f38efe) (w 0xc043374f718bfa 0x1b04392848b0c86 0x32c425346bf8d7e 0xea61a883a88d83))))) (q (q (q (q (w 0x1502736c4b51cd9 0x36e206cc58b01b2 0x5bc1cb4541892e 0x37ba2c5c72906be) (w 0x15a26dcc06f0912 0x1c7c23785470242 0x16b429b8d8c8ad3 0xd043c18fd89ef7)) (q (w 0x30860968c209eff 0x37fa518c1291461 0x1e0c78e4dff8bfa 0x3d3e0048f4e9f03) (w 0x3e162b08f9b0b35 0x3f827c4c3e108a5 0x1cb45584f8b8826 0x43c54c8ace9563))) (q (q (w 0x219c4c988710f4e 0x11c45cd8cb69533 0x1c09280989f1f 0x11400540998456) (w 0x3e5607080211f27 0x1b06715848b0d81 0x2e8a579c5f515e5 0x5ca5d1c3ab059a)) (q (w 0x8747524f9b8a96 0x5140a587929d4b 0x8bc2ea8f049f43 0x1c9c2478ffc9e0b) (w 0x3ea61d588309f4f 0x39c7d480ed1805 0x38460140ed8e42 0x1c5c1d783b31062)))) (q (q (q (w 0xd5c321872701da 0xb6c57b40ed8e42 0xa1c15d825f0ca6 0xebe07687210c86) (w 0xebc1ab80e1072d 0xb6c1be43b38e4e 0x300e390825f0ca6 0xecc6018bfd0575)) (q (w 0x1c9c07683af0cd6 0x2a076c3570c86 0x29545cf866f0516 0x3b41ab86430e4e) (w 0xebe3908d6e81db 0x2c1308a910015 0x1c9c24b8ffc8767 0x97c1fc837c892f))) (q (q (w 0x2c0457c4a918e42 0x2fc257cc7211ffe 0x4c40054bf182d2 0x8245a84c03823e) (w 0x17347a74b519f4a 0x35be2a285670ac2 0x14e629c85a50b19 0x11a47d4c5210955)) (q (w 0x3eee1cf905e9f5f 0x3b2a1a3c239068d 0x3ec3c94ecb8202 0xd6c0054fbf98a2) (w 0xdd4390826106f2 0x10e416187449f87 0xbc44d442c3879a 0x174425d4fc99236)))))) (q (q (q (q (q (w 0x2cdc21c4fcd8b8a 0x27a259bc413079e 0x89c58b49e98e46 0x27e638c89f8962f) (w 0x2e925e5c1371795 0x152c34b4ba58a92 0x2be62158af88d2f 0x234a17fc77f05fd)) (q (w 0x5a475948d38efe 0x133626b84cc9d67 0x286a4c3c319130d 0x130479f4a1b8416) (w 0x187e100861e9e7f 0x2ea0ddcc110375 0x2ee06980cb05f2 0x309a17cc78317cd))) (q (q (w 0x2cfa5e7c609179e 0x6b639d83e1035a 0x1cee3c182371b15 0x3046353834117cd) (w 0x3b722ccc46b0b31 0x362e373866b05ea 0x6aa50acf3d1429 0x163c4eb41ab86be)) (q (w 0x275e3c182370e76 0x265276ec3cd1a4d 0x11ac25d499588be 0x3cf67988b8b1e42) (w 0x3f566128a1f1c11 0x25ba7eccfff0725 0x5ac005496f87aa 0xe127f1c1671fc3)))) (q (q (q (w 0xdd21d0c3a1073e 0x30dc3734fe98256 0x2b8440e867f12be 0x336c7f64c378876) (w 0x384210ac2150826 0x126c6c54e118242 0x190c392866904b6 0x126e3908e391ae2)) (q (w 0x2622334c4190629 0x3cac32b4d8b8832 0x11e638f825d08f2 0x274263acc751009) (w 0x2b7271cc21f063e 0x13546834feb8d4e 0x292c7284fed8942 0x3fd62ea8da89497))) (q (q (w 0x35ea651cca319d9 0x2bca7fbc5450b8a 0x3ff63de87c710e2 0x2762202c4051095) (w 0x1f1c3d381870532 0x42448f8ae310b2 0xa661a5853702aa 0x2a4ecc1091eb9)) (q (w 0x122c74a4ae39abe 0x11ac81e86509ebb 0x1e6c7b18dc0a007 0x3ad208bc1170f26) (w 0x1c8c0978c210046 0x4ac08d8b9e9843 0x1bd47d8500586ae 0x1b6e36d8cac9f63))))) (q (q (q (q (w 0x3ad2803c0c70481 0x165c0d950098dfe 0x395e0b58e56a017 0x2542531c35714c5) (w 0x366c0c54951884a 0x31345be4d9b830a 0x3f3c2f985ed0966 0x2df6094819c8be7)) (q (w 0x3f3e16e84df0d49 0x2a0a806c5f51f91 0x123c67b4a838466 0x3ef62fa8fbc99ef) (w 0x403e1e083511bb9 0x404e2b7847d1cc9 0x2b7268ec3391a39 0x16ec59b501589f6))) (q (q (w 0x381670287f4966f 0x2b0280dc5bb1671 0x407620c82110bfa 0x3e7a812c0591915) (w 0x3d8a7cfc48d00fe 0x8c4984f639f7e 0x3fca813c7111b76 0x33ce1e6831319e6)) (q (w 0x2bca50fca1f14b1 0x2bce40e88251336 0x40ae2d685370aa1 0x3a72816c7bb1075) (w 0x2aa274ec4910c1e 0x98a81ac65109b6 0x11ac4448ed31cc2 0x1c043b64e61a13a)))) (q (q (q (w 0x1423890a08e03 0x2a6c4aa838a9da7 0x40f645788ab1026 0x32b216ec2dd17d1) (w 0x2de392848b016e 0x28a5f4c0470525 0xca406480d109a6 0x2ca466a4329856a)) (q (w 0xcf41f7871d03e6 0x1c764ee8c3a89a7 0x37ea51ac77d1469 0x2c0446c4b29821e) (w 0x30ee29590329603 0xd2c1e389a306d9 0xfbc46c49a3821e 0x2e9432c84ba9bf7))) (q (q (w 0xebe32183ae8cb3 0x28fa5d2c5af11f5 0x1c1c5fa4a3f8efa 0x25546ee50338dfe) (w 0x36861118da10bea 0x13bc4f19049198d 0x187281fc91b0ee6 0x154c57e89930d92)) (q (w 0x1504005461d8b5a 0x410608e800a8d93 0x305e2a18c171f46 0x399a2a0c16b0a81) (w 0x134c22e4e6786ae 0x40347dd504387de 0x22b47af87430e8e 0x17d4428817d1142))))))) (q (q (q (q (q (q (w 0x411e2d685529ebf 0x37fa825c13312d5 0x1cb4542504d90ce 0x3b8e0848ee2950b) (w 0x21422f7cc4b0bdd 0x81c0c048518212 0x413e1258f269897 0x31a2828c2fd0525)) (q (w 0x13c46f150538bfa 0x415e4c78de289e3 0x25ba82cc9351bc5 0x1ef282bc34b20ae) (w 0x17d47ad5059a0b2 0xbc40208806a0bf 0x44456083d30786 0x2a7c7488d4d01fa))) (q (q (w 0x17d482f8b430e5a 0x2b0207ec5ad0a6e 0x201e2fa8d4d0dde 0x2472694cd291e4d) (w 0x2052833cde3101a 0x42a46da44c7898e 0xf542dd8a6e902b 0x273e2e889ce94df)) (q (w 0x34e478a8e570015 0x41b624484a0a0d3 0x2dd63918d9916e9 0x41be08d81671b7d) (w 0xd7c715854b1065 0x395c7398bc10016 0xd3c7c8483382da 0x3e462458d049ce7)))) (q (q (q (w 0x32ec1c884051595 0x1a92202cfff0e52 0x18c765507189b6 0x45619b81149d97) (w 0x41ce31d858f0c79 0xe4255acab511b1 0x12ea83cc047008a 0x1004676507b8802)) (q (w 0x41fe394816f1732 0x420e08a8b9b0809 0x3fee3c1801f1ff6 0x1c721d1c3a311b1) (w 0xfbe3bf89eb07de 0x1c7670a8ab90015 0x231e2d685b5118d 0x2a45cc5151171))) (q (q (w 0x3cbc2e149eb8042 0x421e4af8ec0a10b 0x3b0a496c3bd1259 0x11dc25d508b8212) (w 0x3a8e3968ea288ef 0x304a4ccc9990c41 0x2b7c2ba50998a6e 0x108662c84208aeb)) (q (w 0x2b7e6d48e110015 0x18f284dc53f1f7d 0xf343fb509f8a4e 0x42b64518c96a157) (w 0x1b22858c42b1791 0x1e6c2f946c99736 0x2c1458a38a167 0x2b446c46c98d92))))) (q (q (q (q (w 0x247c020882e815b 0x20be2fa8b2f1d82 0x424423861d210d 0x1cb42fa85372116) (w 0x2a2e2da8a8a8c3b 0x1b32843c53715f9 0x292a366c3c70202 0xf247ea4a4b8a56)) (q (w 0x2276104889ca117 0x42ee35b84910c21 0x243285ecb9b134d 0x1a92861c0031d86) (w 0x48c1be50c985b6 0x17b41b550cb86b6 0x1026204900e86d7 0x102c2a88019105d))) (q (q (w 0x227c499895f1356 0x42d429b85ad1132 0x1e9c856440b8bea 0x403e2088ddc905f) (w 0x3b0a4a6c3c51299 0xf244c990771986 0x14dc6f990b91152 0xf3c85c4cc38b5a)) (q (w 0x50c1358bda9be7 0x28aa5edce2310aa 0xd2c14b4a2b800e 0xc343c6868a852f) (w 0x1fbc41c887f0562 0x1dcc2c484cb09de 0x22bc53f87451376 0xd2c39682971146)))) (q (q (q (w 0x3f8468a42978792 0x1a2e5ba88d889df 0x13be27781671a29 0xfb478a8bd115c5) (w 0x1dce1148a5f024e 0x17f421282051581 0x16b420587a890ff 0x2b8e2a28f348817)) (q (w 0x301214bc413052d 0x324c5a54b7597b2 0x2f6674c8d049697 0x30161118413100d) (w 0x31fc09b8ab91d69 0x3ad606e87bc98ff 0x427a602c1551809 0x1aac7164ec3845e))) (q (q (w 0x3cb60a68f2c9e6b 0x1bd43778ebd0709 0x168c6c34ebd8826 0x1cb456b45ed8bda) (w 0x407e80f81849b0f 0x2b6a3fdc2170ff5 0x324c7b85077877a 0x427e0a685fd084a)) (q (w 0x42b66f1898f1ea1 0x42e645788131bc5 0x42da82cd0590309 0x337a76cced90732) (w 0x81c5874cdf8676 0x1d144c58d90961f 0x262e08083d50e8b 0x3f4c866c961192d)))))) (q (q (q (q (q (w 0x29fc0e1836ca19f 0x70e1e7834b002e 0x3c4a63ecc7d14b9 0x2b7452282fb056a) (w 0x3842522c52b1a0e 0x34ac7044add8baa 0x10947e04d2b8832 0x104c6e64f139bc6)) (q (w 0x3fdc74c84aa9b9b 0x38b2868c46f1f83 0x104c35481f71f96 0x3b0e2ec8ec29f97) (w 0x236286bc5e11b51 0x12dc4be43ed87da 0x25f607890b4896f 0x12da85ac8131575))) (q (q (w 0x42e463b44b78b96 0x43663778982a173 0x17d40aa82171859 0x43766498a80985b) (w 0x38c286fc12914f1 0x2362870c22d0682 0x9d47024c399872 0x14e44f14e0584e6)) (q (w 0x116c67284568a73 0x37544c7895699cb 0x37562428e4492af 0x2362722cf2117b1) (w 0x4d446c4daf9b5e 0x28fe2928a3e826b 0x2362093c12711b1 0xf2459c435b86b6)))) (q (q (q (w 0x2fbe37d8beea1c7 0x32da51ec77f1479 0x228c57550e582d6 0x1f5c0e94aeb909e) (w 0x2362873c5bb15d6 0xddc46c425384a6 0xdee1bd88d886ef 0x236248bc91711b1)) (q (w 0xf7c46c437986f2 0xfae1f588d887bf 0x2362097c12f11b1 0xdd446c437d86fa) (w 0x4e61b1813886eb 0x2362098c13111b1 0x46c46c411f823e 0x48e09188d88237))) (q (q (w 0x2362095c12b11b1 0x1c8c46c4137826e 0x1c8639088d88e47 0x236212cc25911b1) (w 0xd6446c435786ae 0xf961f288d886b3 0x23621f3c3e711b1 0x97c46c425b84b6)) (q (w 0x98613088d884bf 0x99a131c36304c5 0xd8c134426786c6 0xfee1fd88d884d3) (w 0x23621fcc3f911b1 0x25cc46c497792ee 0x297e52f88d892e7 0x23624fec9fd11b1))))) (q (q (q (q (w 0x2b3446c4af795ee 0xfde1fb88d8959b 0x23625e8cbd111b1 0x2f9446c4b1f963e) (w 0x206e40d88d897cb 0x2362585cb0b11b1 0x2fd446c4aad955a 0x2e865d088d897eb)) (q (w 0x23625ffcbff11b1 0x2f8446c4bdf97be 0x31ce63988d897c3 0x23625f9cbf311b1) (w 0x32ec46c4ca99952 0x327e64f88d89977 0x2362418c83111b1 0x25b446c4c15982a))) (q (q (w 0x144628888d892db 0x236268dcd1b11b1 0x34e446c4ceb99d6 0x32be65788d89a73) (w 0x23626cccd9911b1 0x27c446c4d8f9b1e 0x383e70788d893e3 0x23626c1cd8311b1)) (q (w 0x1e7446c4e479c8e 0x36ee1b18dba8f3b 0x2362678ccf111b1 0x39c446c454d8a9a) (w 0x392672488d89ce3 0x2362784cf0911b1 0x3bfc46c4ce999d2 0xa8615088d89dff)))) (q (q (q (w 0x236278acf1511b1 0x3bdc46c407180e2 0x3c3e1b18f0e9def 0x236209ec3630279) (w 0x1d6446c4ec79d8e 0x3ed67da88d88eb3 0x3d823b0c76111b1 0x300446c4f6186c6)) (q (w 0x3fe67fc88d89803 0x236261ecc3d11b1 0x408c46c505da0ba 0x3b2676488d8a047) (w 0x2362201c40311b1 0x408446c5039a072 0x272e4e588d8a043 0x2362818d03111b1))) (q (q (w 0x420446c49e793ce 0x35d66ba88d8a103 0x23626d2c3631b49 0x295446c4d699ad2) (w 0x35b66b688d894ab 0x2a2527ca4f11b1 0x57c46c40a986c6 0xffe1b183fe82bf)) (q (w 0x23625b1c36316c5 0x39d446c480f901e 0x32f665e88d89ceb 0x2362713ce2711b1) (w 0x2f2c46c48d791ae 0x112e1b1844a9797 0x230a61ac3631869 0x385446c48c386c6)))))))) (q (q (q (q (q (q (q (w 0x79e1b181e69c2b 0x2362773c3631dcd 0x389446c4eb19d62 0x436e1b190da9c4b) (w 0x23626b3cd6711b1 0x343446c47518ea2 0x27a64f488d89a1b 0x23626b5cd6b11b1)) (q (w 0xecc46c4af995f2 0x2a4654888d88767 0x23626b7c3631add 0xd8c7a74c039806) (w 0x3f0e7e188d89e9f 0x3982076c0ed11b1 0x126c46c4e6186c6 0x298e53188d88937))) (q (q (w 0x2362813c363204d 0x3fa446c5009a012 0x401680288d89fd3 0x2362610cc2111b1) (w 0x41a446c4e679cce 0x410e82188d8a0d3 0x2362819d03311b1 0x1c7446c50cba196)) (q (w 0x134e26988d88e3b 0x3be21f7c3ef11b1 0x41bc46c436386c6 0xebe1d788d89df3) (w 0x23623b9c77311b1 0x31c446c4c7f98fe 0x1be4317857e91b3 0x290477d4c718dfe)))) (q (q (q (w 0x1bd45864a4188c6 0x4c00885558aaa 0x41be29480d28023 0x36da874c6cb11fd) (w 0x11ac2704db78696 0x9141b950eb812a 0x9260828248a1db 0x202613983111011)) (q (w 0x316477a8ac9190d 0x3eac3cc8fcb0bf2 0x5442589029077a 0x317c0848f39028e) (w 0x223c62a44b19276 0x90c1dd837c911f 0xf941be493b8e96 0x8c44674c5986b2))) (q (q (w 0x16462c881b29f97 0x40a608783d516d9 0x424c5dc8e970c79 0x1c446da4e9781d6) (w 0x12ac0248ceb0766 0x195a877cd0d0942 0xf0485550f197c2 0x1d741938e34a157)) (q (w 0x3bc41ad8379155a 0x19c271ac8d50952 0x38d448584a921ba 0x534212859d015a) (w 0xdc05380649c6b 0xdb40c081fb07a2 0x1f143ee8f511086 0x202c40881a1141a))))) (q (q (q (q (w 0xd2c0808de31bda 0x27842b384711c6a 0x5342f38ced09ea 0x153c7368e5f084a) (w 0x18642c785eb0a86 0x3aec48288cf042e 0x1234250484391fe 0x29b40918cf10016)) (q (w 0x23fc6fa84cf121a 0x24d45904e358aba 0x32dc0c089070f7a 0x5340058ef1008a) (w 0x31ec6f150dd80b2 0x8486e812318f7 0x128c212814d00b2 0x38d425d8ced09ea))) (q (q (w 0x163c47f80f10aba 0x233c4218e35842e 0x16d46a78a769087 0x43ce6d48ca0a1bb) (w 0x426a87ac2371a71 0x207441089330f82 0x39046d18fd6a137 0x8743f7883b2136)) (q (w 0x43de2d985a30bea 0x3ec3c98c811255 0x31442068fd70fe2 0x3ff47208da314b2) (w 0x17d410e90f715e6 0x17c47978ca69903 0x1f1c7fe895f10e2 0x17c652c8da30f7a)))) (q (q (q (w 0x3efa495c0f31255 0x17c6495909b0be2 0x257c499814316b1 0x151c7a789ea994f) (w 0x368e6bd90d11c1a 0x433c4858ffb1d3d 0x35e41ea8905120e 0x1c2a184691d62)) (q (w 0x2e5c2458f4b0bd6 0x37d448689cf0e52 0x3a62720ca17119e 0x241a5cacf6d172a) (w 0x426e2458ffb8cea 0x241484d8e511215 0x11c42b180211af2 0x2e542a18cd90016))) (q (q (w 0x150c66c87290016 0x426c720907ea137 0x434644e88be9c83 0x285c078811d10b6) (w 0x17ac6fa89cf11de 0x390470a8f4b20fe 0x3c84483485ba136 0x3844d0800a9c83)) (q (w 0x12147b686f90aca 0x160c289860f071a 0x390425d49a18a86 0x3e4c25149a19342) (w 0x32dc2458b9501c2 0x273c4d986f9120e 0x150c4d0851f08d2 0x12346888d729343)))))) (q (q (q (q (q (w 0x34467b59040972b 0x23948799057119d 0x37d442d890d117e 0x1be45ca8d111d62) (w 0x147c23485431366 0x3e1425d49cf939e 0x1c0c6c98c350b06 0x2e564e785430df2)) (q (w 0x5cc2008ced0b01 0x3eb411d4d118cb2 0x14ac4bf86350f06 0x18dc296823a9c83) (w 0x242a7b6c7870c66 0x28bc2bc8e410c0e 0x344437c8d930016 0x268442d8d790a86))) (q (q (w 0x2e547254e41939e 0x3842c184bb0c1a 0x39044e780091c2a 0x2c0b58a2e972b) (w 0x39064e78f6b023a 0x273440e8e3911dd 0x3c4c6f1890d126a 0x36a4472890b116a)) (q (w 0x22fc2bc8dab0242 0x2e546d789cf145e 0x26fc42d89a11c82 0x273c2468a2f008a) (w 0x2e540908da90016 0x2e540908d111c82 0x273c42d85431c82 0x196442085628af3)))) (q (q (q (w 0x150c2bc85650df2 0x3a42cd4659939e 0x196425d860d1c96 0x159437c86fb071a) (w 0x15e62a189cf0af2 0x239446790571219 0xbcc5c6459b917e 0x3646f681fb0ef6)) (q (w 0x109439686890d0e 0x21d449d864c81b3 0x3643f942f3927e 0x1cb47be40d98e5a) (w 0x2dc406c83510cb3 0x204440987dd115e 0x160c0a184e30ada 0x1a2421281ff0c7e))) (q (q (w 0x180c2c640d98d0e 0xd441398b8d13c6 0x3641c2878f0dea 0x153c17986890d0e) (w 0x117c2cd8c3309c6 0x150c0a188f10ace 0x22fc2ce8ced0c1e 0x18fc2ea88cf02ce)) (q (w 0x1cb40708ebb120a 0x160c21285d3121a 0x41fc2e284bb11ca 0x26fa06cc5790ba2) (w 0x33b406c87bf168e 0x175446781ff0286 0x12ec2c18167117e 0x3662bc85d10b8a))))) (q (q (q (q (w 0x9ce3c1833d1afd 0x432459c88ed1ace 0x255c6cc89090776 0x238445e81ff084a) (w 0x167406c89091196 0x2400385d50ba6 0x59c6198b9320fe 0x183c47885671d76)) (q (w 0x12ec2c180e119da 0x150c2bc85d10b8a 0x2e4c0708ebb0c9e 0x17142a184bb0b06) (w 0x3b3a06cc5790ba2 0x242c33a890508de 0x3c644f542f391e2 0x241a1a8c55d0946))) (q (q (w 0x2e4c1c6870505e6 0x150c25d8ced0c1e 0x15e42e885c50ba6 0x5cc02284a885e7) (w 0x160c179852b01b2 0x150c1c68729090a 0xd444b5800a808b 0x124c24288f10a86)) (q (w 0x3642bc860f008a 0x174425d82f30a56 0x33b2022c5790b8a 0xde206cc5c70bae) (w 0xbfa0b9c9e51bf6 0xd6c68842f39bf6 0x13621a8c7090e2a 0x3cbc41d456781d2)))) (q (q (q (w 0x1636001890c8af3 0x2fe22cdc6bf1b65 0x22340cb45c787aa 0x210661e88ce8c9f) (w 0x243242dc2051969 0x17a457648cb8efe 0x18f22f4c4b50972 0x652470cbb71fde)) (q (w 0x3392476c06d02d6 0xa404f49098efe 0x388c1d083dc9277 0x104c41388130876) (w 0xd2c1e38ddc8743 0x25ae12d865492af 0x70a4d0cbed0955 0x11ea0e1ca0d127e))) (q (q (w 0x81486e44cd899a 0x27ae6038bc0939f 0x129a557caaf1279 0xd6c1bc4b4780a6) (w 0x2e36093819c96e3 0x21ba5c9c1291b69 0x1a8a437ce55057a 0x16d43d046a389a2)) (q (w 0x13cc25d4b9587aa 0x1c7c32884a709a2 0xaf42a2871108de 0x12ea437c86f1caa) (w 0x3fdc2e88e9918f2 0x2c0368d7b08de 0x1c7c4378ef31caa 0x2fe628b8c788ba3))))))) (q (q (q (q (q (q (w 0x24344e7c5fd139d 0x13cc5c88903119e 0x11bc5c985d1163e 0x129c4378d7b0a0a) (w 0x3bcc72a800b00da 0x2c7e237886f0e3e 0x2e4e287821b0c4d 0x2c0368b1f0955)) (q (w 0x1c7c779846f1caa 0xf5454f486f90de 0x240c46788ff042e 0x14ac43788bf121a) (w 0x36d40108c350afa 0x12ec2a2858f0b96 0x129c25084cf0a2a 0x133e2ce886f08de))) (q (q (w 0x11bc6fa885d0975 0x1e0c61d4b1f9c76 0x36d401080849877 0x30ec31d90270472) (w 0x14ac437846f1a6e 0x36d2042c78310e6 0x11bc03d8021204e 0x30ee15282628c77)) (q (w 0x233c10b85fd21b9 0x141445f890d1206 0x21bc23780210956 0x239263cc0451d76) (w 0x243448188cf14da 0x31e40058f4b117e 0x34a2536c04510de 0x163c2f3909d0486)))) (q (q (q (w 0x233c4818045163e 0x2c7c53688bf121a 0x1d32536c86f008a 0x1e9c37388a30cfe) (w 0x23bc1318f27054a 0x2b6427d80851e8e 0x428424c849f0c76 0x29b4267859d08de)) (q (w 0x90c467886f117e 0x85c54f42a5921a 0xa942438fcd1206 0x133c2ce890d07aa) (w 0x23fc467886f117e 0x30ec37342a594da 0xb427d90a11e8e 0x1a345c880a917da))) (q (q (w 0x11bc152885d106a 0x23fc43788bf099e 0x22a45bc42a594da 0x4042ce87a10e5a) (w 0x2b6404288ef07aa 0x37248088499121a 0x22fc46788ff054a 0x29b4267886f08de)) (q (w 0x306443985e6810b 0x20d41b1871100de 0x147a78d6f1b6a 0x21bc237871f010a) (w 0x151c5618138810b 0x2142b085630e22 0x216437846f0e3e 0x30640378dfd0975))))) (q (q (q (q (w 0x1c442a28dbb0016 0x1c7c2b08b571c22 0x36e2152c08508de 0x12ec6dd800b0a2a) (w 0x41b21b1c46f0a8e 0x36d224cc4bb0a2a 0x173424c83631942 0x11bc04282a50bbe)) (q (w 0xd8c31d89a086c7 0x11bc04282a50b9a 0x126452a800a810b 0x29e46da8ae30e22) (w 0x214686871f026a 0x343400542a588de 0x127e237808506c7 0x126624c85211c39))) (q (q (w 0x2145e5846f093e 0x189c1cc8946893f 0x22fc48188e5042e 0x2e7c43788ff119e) (w 0x36d40788ff7054a 0x1c4c70e85050b3a 0x2f2c00587051bce 0x214758858f1a1a)) (q (w 0xe6624f854508de 0x22fc48182171405 0xa9443788ff119e 0x379c28280f11fee) (w 0x38743828eb10b1e 0x129c02c85451b6a 0x2f2c24f800b0732 0xe6623780851a1a)))) (q (q (q (w 0x133e45f80631639 0x13ee2468f19094d 0x22d446a8217099d 0x96c46788bf1206) (w 0x141429783991262 0x3ac4078859d1c3a 0x3fdc2a2800b1b6a 0x34341528bcb093e)) (q (w 0x216437846f010a 0xa96348825f0ca9 0x2a1ccc06f1d91 0x15343ac849f8246) (w 0x1cb42fa8942899f 0x11f43e389fe8a43 0x1536310857510e2 0x2ab22e6c2dd0199))) (q (q (w 0x2a0a0c75d0282 0x3fd456e863b9c3a 0x3fdc74c846f0e3e 0x7fc46747599206) (w 0x1d6643788bf0eb2 0x2fe241ac1211c2d 0x82c3ac487380d2 0x26ba3acc86f117e)) (q (w 0x15324d0c93312be 0x30722a6c5f7029e 0x177c2f08aa90c86 0x1a4338800b0ad2) (w 0x11bc38f80bd00ea 0x23fa05ec0851216 0x11bc0908ebb0a9a 0x16743ac886f117e)))))) (q (q (q (w 0x2d522a6c5d51206 0x3aec47f814f1992 0x16743ac886f117e 0x3bc24ffc5d51206) (w 0x27fc07881331db2 0x16742ea89030a9a 0x21bc45f80851216 0x286a2a6c8b500b2)) (q (w 0x4cc31d4a6d8a1e 0x2f42a6856908de 0xb4c49d89308c77 0x15a431d8f2b1296) (w 0x2f4237871f0a9a 0x158a169c4b9096a 0x23fa2a6c46f13fe 0x2c27d863b94da))) (q (q (w 0x20d42a680f10266 0xb4c74c84f51206 0x22fc042890b08de 0x2f445a805910de) (w 0x143c50140bd8972 0x13ee2f090a885a7 0x7bc03790db07d9 0x194401184df0016)) (q (w 0x3b3479589bd1262 0x3c442b4846f0e3e 0x3b9c49844df817a 0x214237871f13f2) (w 0x4cc005806f0092 0x4d405e8f110ad2 0x54d89be 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(8,841892317138354110433968857093),(11,4611978782643293782045),(14,124521868339641412000743429),(15,139103321989303),(18,9003024534994945253524),(21,122608030015634),(23,124807321936022),(28,6896712539471997906047565113270292),(29,53330676514869),(30,6896266878942124191754822730432516),(34,15101255893),(38,945823066051981443245023961132),(50,1475820599486753849348),(56,720660062750679092),(66,16175112405),(71,22971730602180277816107012),(76,1013422626637553797),(77,69218567184781239748165789),(80,130302598054029),(83,708130114515592900495888490500),(84,9335092916379678318617),(86,8412152194057900466201),(88,4422080338314117699579800034803847),(89,1396151622304178201),(90,31132976094333447778410525),(91,130857387671767),(93,62871743399174749788635270),(94,8449568166289796735113),(100,7047444454062500708488),(108,1139534415615680711),(110,1860038327513047062),(111,1139537714687279268),(114,609140252142318315476731732115),(117,1153045214095073440),(118,127008962437172),(124,1441187619047546897),(125,10330568516987066195975),(126,4612122915425703338016),(137,15717068780756244143063044),(138,1153054009516892333),(139,3925084978689892163620292624716289338366803972),(141,84122639949876),(143,86321663205428),(145,117107988783156),(147,86321931657268),(149,84122639835188),(151,117108257234996),(152,86321663090740),(154,117108525670452),(155,117107988668468),(156,5756068780064155664437),(157,77380144848943670346965168),(158,954848893111279669),(159,633901773564598946090261651632),(160,626470506366892813178392518708),(169,12618036868861837647879),(172,9003002017000365596820),(173,115463779390918945128488980),(175,9445872497402972569652),(177,16980295765),(185,1139516820543406132),(186,963853893275656326),(190,129660873245405478073344021),(191,1261030437330010129),(213,8080498149338322731155),(214,8080543201829485658269),(215,1153060607929049303),(218,121508518387858),(220,3467903368067434568561540783340409361973616662),(221,277325772619590373231521382449),(225,15385147543165006684189),(226,1153060608063275196),(234,102265387180181),(235,6714997684536288190486),(237,62870636581021727692275848),(243,5111711971772292256281481385705525),(249,1139543212245393585),(251,3800452653286959759407),(266,36876296074709370749034521),(272,34155733495824480477544465),(274,4169401060404111065105),(291,3579060199205053530137),(292,11363433067675876794373),(296,4612194981814492127285),(297,95119098552372),(300,92919806599220),(301,125905424130100),(303,125905692565556),(304,125905155432500),(305,774711505958502453),(307,1026913085091250229),(308,1026915284114505781),(311,29319919473846178935914504),(313,1085497267669442729),(315,2069045968050753350854671383977990),(324,74357793383910848532627591),(331,37783064393032572460245033),(332,28412966877248819520938009),(336,8265100717856723771444),(338,1085493417432424500),(345,220455974060076),(350,10268852361),(351,96725429056282854917668884),(353,114859759342613973703311405),(354,37479061875055253954797596),(357,1153054011194450085),(361,279803768539499194643464200200),(366,130302598029444),(370,1396146124343336982),(377,1139543212245393460),(380,1085498367181070512),(383,1139543212245393596),(394,28412155116929533650272276),(404,3914977999496187675971710406951044),(417,1153054011597119655),(419,9445746393866841890961),(424,68010010372108977739857972),(425,1396149973036507155),(426,19042574141505591390339090),(427,12282388532),(428,12550823988),(429,12013690932),(432,7748474768760792842387),(433,959374481763106868),(435,138004683088070),(436,1866130252360779871084523250941964),(437,1540284404982276118),(442,103365100077108),(443,1098981675118133300),(444,1098981675118002228),(445,1098976176620339252),(446,9002857882567748780084),(447,1139543212245663908),(451,16107995177),(452,210562315640870),(454,1108009217821393103),(456,104465886920854),(460,1031430428882427956),(461,119861063303365),(464,8782590387157989985652941191872534),(465,959372835784204340),(466,167681563672652),(468,124826092160020613624684570),(471,1085494519158644788),(472,15238050989730165088281),(473,8449626716382547722292),(474,76171403532808471092543643),(475,114859316620751259287593005),(492,2324564503104732889116),(493,9445602263833748308140),(494,37478951172067865758367772),(495,106115557187636),(496,106115557081245),(497,188022595969046),(498,103916399468596),(499,139100906020916),(501,106115557072948),(502,106115556941876),(503,9335137989766461972532),(504,15975024496765919461384),(507,103915527053364),(508,139100905906228),(509,139100905775156),(511,7084410015748688412725),(512,1108009218089869462),(513,604172774658065048909860995124),(514,633901470373719669426405736598),(516,4611978784842451255318),(517,37783101282034714585767991),(519,6490650874821122007319212233850909),(522,175926222905361),(525,114362498039942),(528,792315780876143723259682529312),(532,16106971237),(534,864796143829500051),(538,4612122915425703477313),(542,53330676457501),(549,1139537709519003701),(556,77378373754329416970010781),(562,693271812246240726328182636550),(563,12987016787982039916561),(570,1031448024021835924),(571,1031444175261311109),(572,8449599694786327117957),(577,846781817947993538733074399308),(585,999917328669024391),(586,609136323133350497794323972231),(587,1040455773166428295),(588,132505782485127),(589,596759038729724023150615117876),(591,959348643239854132),(599,1139543211977121952),(600,1260132316170765248803075830371619304122875929),(601,224306412503116),(603,77380587606847829990662357),(610,1400670067352027156),(611,4132561619850535206916),(614,596756620582851302725189484676),(615,8449568153096260993076),(617,1139543209829343284),(620,7564052382712138514580),(623,69218862355195620070949001),(631,1040453574142926980),(632,563003283426680857),(637,4949502223729022159175913565618333),(641,28412155116929533650141204),(648,77380587498732847335899188),(653,123709689569425),(656,4612172460519632592928),(665,8855446084306689687696),(668,69288544814247616271266619933816356890),(671,1540282755445891091),(672,1040449725516685447),(678,567044850160748711889660518537),(682,841892317138421679822616076308),(689,120960574849172),(691,61964717119177838510112915),(692,1031445275242373267),(693,1130537661654278292),(698,29319919527919614054105110),(700,119696643086577026762129440),(702,122060220711062),(705,123709488226454),(709,118209782268051),(710,8322211925),(712,121508518396059),(713,9076807008792956420246),(716,1099010815733571789),(717,1080990919531618510),(736,37480242601799905253621788),(737,37480131907821365579317276),(739,14020088513048594522141),(742,586846449257846766231025156228),(744,125909182619801),(753,1139536613564719249),(754,10330469431197724491796),(756,77380550627775895078961308),(758,3579078225696647258134),(759,29319956349332572229263364),(760,8052356801430301309249518173397017),(761,123323420671532149682921504),(765,1585320400517718048),(768,123709488226487),(771,15301746791),(776,130857387475110),(778,33854018585804027250196524),(782,37783101264014818383667225),(783,703177750485909449380766842897),(792,720662262310944902),(796,1261055728781828116),(797,7895715423633572790289),(800,218259904036963),(805,1108018014988288207),(807,824246703007891588),(810,129757741613220),(812,115457027923128060794585132),(813,106690655276233193636855816),(815,16106971177),(818,10201079841),(820,3468280652822080782356),(822,1026937276561793160),(824,9194242064),(837,7933059321779763331124),(843,1108003719121936531),(846,9335178530960543547549),(847,1842034374364053553),(849,1135039063399211180),(858,762611867660054247989624250388),(863,1080995317578129614),(864,8523364126693675565190),(868,8523364136589078970500),(869,12214526037),(870,34155880939179279103795225),(872,76473782561672966346342588),(874,4612100385331395133472),(875,3468280653922062196768),(876,3468280652822214918176),(877,8892371099301170520241),(891,1927607717301207090),(896,9335178530961013309619),(910,990909027083927604),(912,16443547700),(913,16443416628),(919,9445872482560639369390),(920,1711436584052031547),(925,1085491220154163353),(926,16040190086),(930,37783433354932895636430868),(932,1711436585126035516),(934,14020088505352482988085),(936,1157564209300668468),(937,16980295892),(938,15436906537),(939,9335183037310157906092),(940,15369674785),(943,9335151509363181977757),(944,1031424930250530868),(949,1153060608667254972),(951,1540284404713701401),(953,968380033294082100),(955,9445872508951535780027),(966,250083535267882063511752671273),(967,170427993604121),(968,127008023117960),(969,218254266122244),(970,4612100396326377136148),(971,213858904293420),(972,222652312633348),(973,224851335888900),(974,959351393092788276),(975,11363649245956488470569),(976,15385147558008749203476),(977,1040457420286337199),(978,29319845718413225780183072),(979,3547445),(980,1711436585461653596),(981,3189134524514913987693455437427224362512072708),(982,1153060609405583580),(983,127008492937429),(984,76473561164703735578198173),(985,3481873),(986,96768029425688),(987,114362498097287),(988,9445872482559699771552),(989,14647975849153043628057),(992,3449113),(994,3514649),(995,3547417),(998,3318043),(999,3350811),(1000,3416349),(1001,69787005312669075269939830548326416401),(1002,3514653),(1003,3547421),(1004,3383583),(1005,127008962699430),(1006,3514655),(1007,3547423),(1008,1139543211977056432),(1009,1842018978516606982),(1010,4169428083100715753513),(1011,2398355975300804935697),(1012,1098999269652897939),(1013,3547433),(1014,14020088513049668321325),(1015,222657145061452),(1016,217707194990636),(1017,1878068121400131634),(1018,222105241501740),(1019,224854020571180),(1021,7140250064340636100039190461489172),(1022,9076766458802244731033),(1024,1873533183275270176),(1025,37782326446705681499455508),(1027,3579082729298287919126),(1028,34155954726156674057756704),(1030,3137847),(1031,9113718510236822872116),(1033,3547447),(1034,623995533130296747735748477076),(1035,76171182081789450612244640),(1036,11363649248705133256724),(1037,1153060604707446836),(1043,3547457),(1044,1040437629076996246),(1045,37782916796576829731733536),(1046,3689754181594427990020),(1047,1391681011918348348),(1048,1098981675453546548),(1049,118209782218905),(1050,125908376854675),(1051,85771571437601),(1052,33854018585810625662386222),(1053,217709342736460),(1054,3210026233041367990301),(1055,1085494518890045575),(1056,68916889154713392488284188),(1057,552188058531828901141136465945),(1058,1139534415078260870),(1060,2793793),(1061,1153027620096827559),(1062,1531274456545517588),(1064,28413151353713248545480726),(1066,1396151622304178214),(1067,3514711),(1069,193520556802077),(1070,139102919499972),(1071,16980549732),(1073,1085473624411127961),(1076,118211459743846),(1078,1878069769794920477),(1079,15369674905),(1081,113812608000135),(1082,3416421),(1083,85768417058869),(1086,33853944789819433645621292),(1087,549492487027613725),(1088,250079908047615781915729231880),(1089,1720437184223666223),(1090,232759023736076107084845989908),(1091,3481969),(1092,1085493419378417797),(1093,1860053722890649650),(1094,100615582834820),(1095,2535581002713029497046704324870164),(1096,37782068102212808392048669),(1097,15435866153),(1098,549486988798468121),(1099,8228238765904430227589),(1101,29319919505397767626555414),(1102,3468280652822080593940),(1106,227057540513854),(1107,712759),(1112,1013398437112283152),(1116,9445818463006825767088),(1120,8892267488467496304775),(1121,626465669888815046177879900213),(1122,15301664809),(1123,954848891298914397),(1124,869283249036984348),(1125,141303418986620),(1129,9335151512112028197038),(1131,604168542015505107841442095156),(1132,9003002017000365203508),(1136,77380587593328783898837152),(1140,725165861937872960),(1142,968361891083747463),(1144,134705074331846),(1156,1139543209829449888),(1159,11806353092076122857501),(1160,1441187618913443869),(1161,76473782525628764486344757),(1162,309514329740841444447195701270),(1163,1107989974219931700),(1164,1819489987679600669),(1165,210015110283326),(1166,210015110283319),(1167,1540282755446382614),(1168,6383316631413488566420),(1169,210013029818430),(1170,28412966809682178847457300),(1171,28412966809682178847457288),(1172,436896997308571656),(1173,3468379716619109343251),(1174,11363577191111498047513),(1175,11363577188362450542617),(1176,125909249728676),(1177,3383639),(1178,3383607),(1179,4612122919274463871008),(1180,18740379584583234373206036),(1182,210015110307895),(1183,3416445),(1184,3121505),(1185,37783433354953239219109920),(1186,37783433323428041827393568),(1187,84628386433217747979804692),(1188,1720442135448969278),(1190,279807999890746490664421638197),(1191,139102516387987),(1192,1720545488266518550),(1193,1544786353395785750),(1194,1540282755446104086),(1195,19647332212729982784610326),(1196,1396149973036736534),(1197,1396163717401862197),(1198,1531274456680013844),(1199,3383679),(1200,3137917),(1201,4612109403525766094877),(1202,563000536795168828),(1203,122105677168612308198793248),(1204,84627943612266493228793864),(1205,1062975419295539252),(1206,117112082309172),(1207,11363757328498918924313),(1208,720660063086346256),(1209,16442687540),(1210,1139534415212847257),(1211,990909030103982132),(1212,279805582186631672750512930848),(1213,227806659927586938473215590408),(1214,5497692746047784935509),(1215,1153054010859307228),(1216,9076879075184429351078),(1217,4501501003276764282912),(1218,36876406926330942429200416),(1219,2398355975300804952081),(1220,4501428928088392564768),(1221,37783433354930146722947097),(1222,7932847631706153353351),(1223,2548021),(1224,9445872502353861918877),(1225,3416405),(1226,114362497409033),(1227,29319919527919614859722784),(1228,4058720597063177322528),(1229,3514721),(1230,29319919527907518755242016),(1231,4169401061503622692881),(1232,1860047125552488470),(1233,210469454010727376716709494813),(1234,968378385771675798),(1235,127008023134358),(1236,210015110414430),(1237,3449173),(1238,25692699239112873404039188),(1239,14094852763866106617878),(1240,68725315657781),(1241,1099002018432434381),(1242,210015110414398),(1243,122060220317831),(1244,1720442134173589559),(1245,1720443783441031223),(1246,117112150016204),(1247,132506252263560),(1248,562997786539532305),(1249,4501500985682430394400),(1250,2629943),(1251,13577871053491706396720),(1252,1720437186975481918),(1253,135802303709236),(1254,9335065929423644672132),(1255,563003285104402461),(1256,1441187618577842208),(1257,9445818439364976648352),(1258,12819284141),(1259,1085491219952836761),(1260,3468379745757778149401),(1261,84122639433780),(1262,9445872508951536042172),(1263,1153060608666992819),(1264,16980549716),(1265,3320765255823988736044),(1266,16980549684),(1267,1098981673708707892),(1268,117110606028852),(1269,963870386554085509),(1270,118210855846020),(1271,9335065929424517562561),(1272,9445872513898734166068),(1273,945888952177100037259702812692),(1274,77380587570808036982833302),(1275,1139531666433941652),(1276,139103590695117),(1277,1107989974219931795),(1278,9445872513898733871156),(1280,139105066664108),(1282,4612122918174146879520),(1283,1139527817807241364),(1284,13758939272),(1285,105015844151461),(1286,3416373),(1287,1153060607593439420),(1288,9445872508950931939516),(1289,9445872508949925167261),(1290,4612172453921891459101),(1291,117111746961555),(1292,9076807008793224503446),(1293,436896997979660308),(1294,138003139313814),(1295,1724914394565255200),(1296,4058707070319363227680),(1297,9445818460257039810735),(1298,8412710707491702481032),(1299,3514709),(1300,1085473624411111560),(1301,100065759912069),(1302,1153060607593250925),(1303,1013428127349784711),(1304,8301994186211859808392),(1305,210013231210558),(1306,9335137999664482885840),(1307,1139543212849668321),(1308,116010759012502),(1309,210013029646387),(1310,1139543211641413805),(1311,1139543211977195725),(1312,102770058316503180099354629),(1313,1139543211976663193),(1314,633901471333117019188083982540),(1315,8892402623948336406704),(1316,8892298972975977406473),(1317,9445818456957900816520),(1318,1153060608667254963),(1319,9335165016312028405812),(1320,1013431976714248337),(1321,9445818464106471497897),(1322,125909249073204),(1323,34155733477832071730741252),(1324,1441187618040913952),(1325,1860038328989499414),(1326,633901773896676373164203933900),(1327,869281050014056500),(1328,703187724824897537175839735820),(1329,968374536339898420),(1330,1085473624411127944),(1331,9445872482559699689625),(1332,2398346975799809458208),(1333,4612122896731656658969),(1335,11400650854581838192669),(1336,37783433282875301464145940),(1337,279804976653788186213557207060),(1338,2398346975800010735636),(1339,1711436584387518493),(1340,117111746961556),(1341,720660063086346385),(1342,169882935853116),(1343,208915598639164),(1344,106389641527148872808505361),(1345,106113140965521),(1346,563009333357953084),(1347,4612122919272450531357),(1348,1396151622304153638),(1349,309519165960682786820964196377),(1350,74357129229057802105979026),(1351,87971467567237),(1352,9335083923479846879284),(1353,74357940935341591244529842),(1354,1540284404713799750),(1355,1153054011261837488),(1356,13023838211936069525533),(1357,3449175),(1358,9445746396615620960409),(1359,4612122918174616682528),(1360,175928370536496),(1361,563003283426656294),(1362,31133160660864922755940356),(1363,1711498158918287452),(1364,76171329727819428086251716),(1365,9298240007366002417800),(1366,139100905914420),(1367,4612235510914415558711),(1368,4612122919271846379549),(1369,1387141674270367780),(1370,9445818439364641030196),(1371,15200572009439448866836),(1372,120960574595205),(1373,1396149973036736550),(1374,77380587539285588571758798),(1375,139100905914525),(1376,4501442454832206561312),(1378,4612122915425703395350),(1379,1720437186572705854),(1380,13023815693936053395461),(1381,9076667379610174193814),(1382,1139511321575858228),(1383,12544222866021097578525),(1384,9445872508951536099516),(1385,9445818439364641030301),(1386,1139543211977121997),(1387,4612235510912603635741),(1389,19647332235247982129446932),(1390,1099002018432000147),(1391,1098999269652930694),(1392,37783433354935644885319712),(1393,1098998719897116820),(1394,15384967400829514850329),(1395,1139543212245655728),(1396,37783433354946641343717405),(1397,15938549880221713530900),(1398,1153045214430617760),(1399,9445872513898264404125),(1400,15385147574503101579341),(1401,1445708812538994720),(1402,1531305793096949828),(1403,1098981675453677620),(1404,1031430430359216180),(1405,1261025489527685125),(1406,37783433354950489835978772),(1407,1711436585126035539),(1408,106115557081140),(1409,4612194975767178092576),(1410,1711436584052219964),(1411,15101206544),(1412,11437445226701668032534),(1413,1098976177224319028),(1414,11363577184513824161817),(1415,382836208453230609),(1416,71333560125763489279221905),(1417,11363577191111229612061),(1418,436895896790540313),(1419,8117414155484079988869),(1420,1878051627853185044),(1421,9335011820798516404249),(1424,11437445230550092947481),(1425,292764214899187720),(1426,1153045214564942031),(1427,1085494518957400239),(1428,11363757346091440709661),(1429,33551012250551835888664620),(1430,26297162157928485549711380),(1431,1540284404713824326),(1432,76473450461721297935818940),(1433,1387141674538803220),(1434,11363757328498919055401),(1435,4612068860133533679645),(1436,4612100385331260874784),(1437,563003285909766176),(1438,19647258394216945212899348),(1439,9224241334949502181530),(1440,1396151622304055321),(1441,3579082729299630407712),(1442,139103053660317),(1443,107762274074759),(1444,13154451537),(1445,2292187137221279505121098638557206),(1446,8892109854234201129096),(1447,7821982485039053987869),(1448,292760365736050696),(1449,19647258394216945212899336),(1452,1720563079982882838),(1453,15790975927630359339028),(1454,16980279383),(1455,4259781443474712086255924619149459),(1456,1139527817807241369),(1457,8744783608421733941301),(1458,68725986730013),(1459,14020088513050473963612),(1460,1108007568553975958),(1461,92919471218836),(1462,3210012724991399206932),(1463,2398324453952576552982),(1464,1098981673104728116),(1465,4612068869480255070237),(1466,1108012517094457479),(1467,11806479192864883712025),(1468,210014908899393),(1469,68725181423645),(1470,959354692097482888),(1471,12544348967910376710169),(1472,7822122132367738052740),(1473,188022595969049),(1474,4612068869480053448724),(1475,4612077878328240087065),(1476,1720442135448969310),(1477,1085494519158989007),(1478,720662262310830132),(1479,12886466733),(1480,139103053717710),(1481,12987016787981905403921),(1482,15385147560757058314260),(1483,1108003719121903763),(1484,118210789040275),(1485,118209782145156),(1486,9445746381770133455005),(1488,9002857885315655319604),(1489,12819341489),(1490,9298113844446847803421),(1491,4095641104608263618604),(1492,9445872497405590012092),(1493,1396163717603188789),(1494,91819959591047),(1495,139105066983630),(1496,210015110225975),(1497,9445602261084499345565),(1498,1153060607928934560),(1499,9445818456958974943392),(1500,9445746396066401747101),(1501,708130115032182807599855616017),(1502,959372834039341206),(1503,7748727293939270622022410609287230),(1504,87971199107205),(1505,117111142907997),(1506,175934544551961),(1507,1139543209829392544),(1508,1040435979809603759),(1510,9445602263833748177041),(1511,562997787881881622),(1512,103363288014900),(1513,1085494518957596855),(1514,62871448287302216013889668),(1515,9445872513900143747260),(1516,123709689479301),(1517,767592648014341266775235551285),(1518,9003042556540749947013),(1519,124807187562548),(1520,124805576818740),(1521,999917327058518166),(1522,968391031027605556),(1523,1153054011731746992),(1524,1035927981531652233),(1525,5760432131981160568197341918691345),(1526,16175022289),(1527,1130533264211607716),(1528,1040432131183157383),(1529,963868736682508340),(1530,74357940782199408342237236),(1531,563000536795193404),(1532,932352884737114247),(1533,1085491218207924381),(1534,1108016912255041711),(1535,1107986125392363572),(1536,9335183005420361007156),(1537,86321663098932),(1538,3579082729298489434137),(1539,117659959222405),(1540,34155954825241364089143328),(1541,562997787881906205),(1542,72846082459336082153635976),(1543,26296534901074886106783761),(1544,9445818456957498040431),(1545,562997787680579609),(1546,117109263851572),(1547,9335065929424986906758),(1549,139101174472878),(1550,15435964457),(1551,9076883578784258318534),(1552,959350842464444468),(1553,124830114095222513684111382),(1554,210015110225985),(1555,210015110225982),(1556,125355601207437),(1557,9445818456959444811983),(1558,33249039122131600122552345),(1559,9298240002965606924421),(1560,968374535534575763),(1561,122060220711091),(1562,5756068781163868618805),(1563,4888575750733743588902649498927136),(1564,1098981675117879348),(1566,68916889154713392757547060),(1567,68725986828341),(1568,210018935742561),(1569,3579051193653321211926),(1570,15384967400829514850324),(1571,77380587606836832189685934),(1572,106115355779217),(1573,10330289283364003389448),(1574,1837530776884428881),(1575,9445746381771072979101),(1576,10330361346456203501573),(1577,1720545488266518553),(1578,11806425149670160670752),(1579,193521630584849),(1580,9002853371271070253108),(1581,1724912745834553363),(1582,3579091735398031007769),(1583,436899197338763296),(1584,15301746729),(1585,1585320401255964704),(1586,1261054627055607827),(1587,1080994217999442092),(1588,29319919527918514005606420),(1589,123708212650120),(1590,6247586343998958740120056403238932),(1591,1026918033095172228),(1592,9482729959504903151766),(1593,1139527817807241268),(1594,11400231966485950660616),(1595,210014103674935),(1597,16624685518701897812443144),(1598,5192923331761572848961158626582738),(1599,1098999269652734004),(1600,240188478356696049248083615769),(1601,1720545485649223727),(1602,7674638256169058181253),(1603,12987016787981436035104),(1604,25636356155),(1605,15532302638996890222600),(1606,1396149973036711961),(1607,3137817),(1608,14130629332913497522198),(1609,1589822349669490710),(1610,240188780772685948737334542358),(1611,1711436585461653564),(1612,210014908588079),(1613,4132476041012858945552),(1614,127008492937426),(1615,1139516820878950452),(1617,68010268689594547740868765),(1618,210013029621815),(1619,227059285286977),(1620,134698496589876),(1621,47525620721578902731620967879788380178),(1622,130857387704535),(1623,990910129816969268),(1624,108312969494662),(1625,76473450488747290592059524),(1627,127008023158934),(1628,1787975784867209222),(1629,968378385771446324),(1630,9445872508950931685428),(1631,1720442134375030846),(1632,210014103363639),(1633,37782510923167362550521884),(1634,12987070831177568526368),(1635,33853944789827131569438764),(1637,170982246170686),(1638,436896997979987990),(1639,9445602263833748308143),(1640,208919893876828),(1641,12986944723789791100945),(1642,132504104681649),(1643,999917328870596740),(1644,118211594346631),(1645,1724914395572043808),(1646,36875705778900111823470621),(1647,9445602263832808628369),(1648,14967029965),(1649,19647332235236435579551764),(1651,29319919473846178935898120),(1652,990909030103826484),(1653,117107988676660),(1654,119861197504711),(1655,9335137974922383663249),(1656,118211795263540),(1657,37783433323410446352719904),(1658,127008492937366),(1659,127007552839815),(1660,118211459817607),(1661,8412670172896032784516),(1662,1026937276561686660),(1663,132504439890055),(1664,12987016787980898795549),(1665,122609439654024),(1666,13960265861),(1667,1026937277233332422),(1668,60479649620016),(1669,255035295425001063863829135382),(1670,117111142899764),(1671,29319919527918515347783700),(1673,122060220588167),(1674,1040453574142902404),(1675,36876406926330942429298720),(1676,37783101291041914310328352),(1677,959364588843016244),(1678,132503634845841),(1679,1396151622304153622),(1680,1396151622304153625),(1681,10551960984264655446030),(1682,11437445232199360462895),(1683,11806208974138261053457),(1684,4612122896730717134873),(1685,4612194981814492168217),(1686,37783433354953239218593817),(1687,515044718053547161499015979150),(1688,1031444175731146949),(1689,106389051217826614702506001),(1690,999917328870596761),(1692,87971198967860),(1693,11806425149670160539665),(1694,720662262310944901),(1695,114362363879569),(1696,1139534415078654100),(1697,9445872513900143747292),(1698,9335151509363719110844),(1699,968374535937269908),(1700,1085493418036592804),(1701,9335137992516516233392),(1702,29319919527919614859411478),(1703,14056855885013754445856),(1704,1040435979809603719),(1705,1040453574143418566),(1706,703177750449056501326776868884),(1707,968382783818088601),(1708,6896328780477671077391603794493444),(1709,1945617168344031297),(1710,66796730625444760787353622),(1711,87971199090823),(1712,563000535318757408),(1713,309514329740872988338164072470),(1714,824242854381551748),(1716,139098758209588),(1717,8117553797861739757620),(1718,959370086669557812),(1720,1099008066954502308),(1721,1108003720128938134),(1722,139102516387892),(1723,1720437186371412047),(1724,125908847091925),(1725,125908847075538),(1726,10330469437794794242065),(1727,1153054011597529264),(1728,47834460299289),(1729,1031422181739896884),(1730,1040449725718257799),(1731,563003284097843229),(1732,4612122917624860639254),(1733,549490835948273696),(1734,436899747228958745),(1735,77378373745313420347080756),(1736,1387141674270367764),(1737,1098999269653364869),(1738,562996687028019229),(1739,4612122897829960302614),(1740,9002898420460879396916),(1741,123622995624112820179902484),(1742,10330613566177009647636),(1743,12544222866020157857817),(1744,240186664156296377263158665238),(1745,69219305198679716030251061),(1746,76473007717332333475430453),(1747,3579082729299630284829),(1748,120960574529669),(1749,1013431976714281105),(1750,4612068860134003310621),(1751,1013428127953821748),(1752,1013430876867518624),(1753,130857387729111),(1754,125908377288852),(1755,11363577188362450542621),(1758,77380587606848379209236637),(1759,92919001432212),(1760,123323420617480157859676189),(1761,1724926490199908405),(1762,210014103650351),(1763,62871263855893024783581320),(1765,127007485730952),(1766,4611978782643293782038),(1767,1108003719927685270),(1768,3579091739246523244569),(1769,36875853429412795251048468),(1770,968387732492722311),(1771,1842001386330562566),(1772,11843246591219194896409),(1773,1098995421161300116),(1775,4612194980716926959671),(1776,15385134050509878386741),(1777,170427993727001),(1778,563000535318528029),(1780,1441205211435032624),(1781,122060220342407),(1782,28412044404934395033763862),(1783,1031441426616467592),(1784,1099004218328096973),(1785,37782510945686460199002141),(1786,139102651064525),(1787,12987016787982039588881),(1788,1139528917520195737),(1789,139101174472756),(1791,193520556802073),(1792,127006747459719),(1793,138003609215111),(1794,255041339906525182220868722709),(1795,1031448024155627655),(1796,175926223011865),(1797,1441187618913443865),(1798,125908847075476),(1799,968358592548855860),(1800,1098999269652930707),(1801,1013428127551135879),(1802,120960574447668),(1804,8117288054694580748349),(1805,8302034753246813429905),(1806,13960249479),(1807,130857387614374),(1808,9445746397715199697049),(1809,1396151622304178198),(1810,8855504620655411175476),(1811,626470203840308021488094879796),(1812,15680241429891399680048),(1813,127008022667411),(1814,4058720597062372016160),(1815,1396198901773951026),(1816,62871706577752443885592712),(1817,1441187619047645213),(1818,4523524575492484103731157995331609),(1819,1153054011597381808),(1820,11806425149669824995345),(1822,129757741613093),(1823,127007553347720),(1825,1004416529646256264),(1826,1040455223410737285),(1827,8117436673482284015668),(1828,990910129816936500),(1830,176477455261751),(1831,131407076245681),(1832,132506252247176),(1833,3468379728164182761491),(1835,118208238657671),(1836,100616052613255),(1837,609136323133138821465012076679),(1838,1139535514053419196),(1839,123160269398222),(1840,72846267165503337654329397),(1841,1139534415078768836),(1842,9076879075184429613254),(1843,959367336950964276),(1844,108312164221061),(1845,968374535467376775),(1846,15034212557),(1847,1040449725516931225),(1848,1031424930988851252),(1849,15385134050510213914643),(1850,9445872508950931791924),(1851,959381083127947397),(1852,1067478470241157318),(1853,141304224686144),(1854,131957436039345),(1855,7121298999746992775313),(1856,33852062992223840661471248),(1857,1040435979809603750),(1858,1076486769141743812),(1859,125359158239381),(1860,269899643983905993933721870342),(1861,3320765255824324354092),(1862,4612172460519766794272),(1863,47834460512309),(1864,4612181467719021535264),(1865,9335137998564367016093),(1866,114362498097297),(1867,1153045214094688413),(1868,15101280465),(1869,15237433991081979469849),(1870,8523409190181364228249),(1871,11275133029),(1872,1040432131183263807),(1873,563009331411722265),(1874,4612235510914549817373),(1875,1932061834005872648),(1876,117108257243269),(1877,210014103674945),(1878,1139528917520195732),(1879,9445602263833949544608),(1881,968374535937269895),(1882,1265563176700141590),(1883,132506251755591),(1884,10330559516384881221654),(1885,125908511531156),(1886,495441593105834006),(1887,14093875484396838723671),(1888,1720443784515035223),(1889,1153045213423575185),(1890,227057540513847),(1891,959372834844647476),(1892,1031430428882436148),(1893,10330415394599534272529),(1894,1031445275242807444),(1896,37783101282034715055530016),(1897,1035945576334688389),(1898,131957302001805),(1899,761196308224721044),(1900,34155733486817281222803473),(1901,122060220457095),(1902,11806479192864682352657),(1903,4612172453919945277469),(1904,63169953166587127555948566),(1905,4612122914324513988633),(1906,9445818463007295275182),(1908,1085491220019945617),(1909,1139534415213011092),(1910,1139543210634780829),(1911,1013406683718885509),(1912,80273543823400),(1913,1098995421160874117),(1914,1837521980522930254),(1915,1153060607123234868),(1916,968366838886064180),(1917,11363649242107861958661),(1918,9445872508950126370961),(1919,1153060607525888052),(1920,75566940623003356736667826),(1921,9445602261083425579153),(1922,1153045213960446097),(1923,131957436063921),(1924,9445872508950931677236),(1925,7933032305682778603656),(1926,1085491219550183581),(1927,954848892909838389),(1928,121510330744989),(1929,4612194981813821022233),(1930,968361891083739188),(1931,1013416029299310728),(1932,122060220211335),(1933,14362091615),(1934,9445818456958840709280),(1935,85770296369245),(1936,127008694296791),(1937,210014103625815),(1938,1720563081526566937),(1940,3505273228957730586668),(1941,1022438075987951764),(1942,1261043633482833928),(1943,1585320401457225760),(1944,1085494518890553540),(1945,707149264137011332),(1946,34155733495845924578508832),(1947,86321931657350),(1948,210469454010749894714980565017),(1949,123323420545420914286247968),(1950,1085494519159070935),(1951,37480131907821365780660252),(1952,98417364869254),(1953,562996687027830813),(1954,309519166071345247860969291820),(1956,9445818456959310045329),(1957,122060220588179),(1958,1445707161794961430),(1960,11363649242107862130708),(1961,11363649243207575085076),(1962,77380144848955765042036929),(1963,954848886466486293),(1964,9445746396615688069273),(1965,37782510954693660795731988),(1966,1040449725382467729),(1967,1393962648821977010319052302240559755948138518),(1968,864795044049289269),(1969,46524947481438514168553004791276707858),(1970,1400655222267109405),(1971,2398346975799809384470),(1972,11363577191111095369757),(1973,120960574496901),(1974,623994323651043289545380692120),(1975,11437373172956055117849),(1976,193520556703769),(1977,188022327492633),(1978,87971199082632),(1979,11437445230550093045801),(1980,1720443784716410942),(1981,563003285574426649),(1983,8892402629996791210129),(1984,8892344070555909496992),(1985,8301994206003068993669),(1987,959354691828908165),(1988,7121298993149788815517),(1989,11806353092075787198481),(1990,1540314091997552725),(1991,1040449725718372535),(1992,127008023117957),(1994,10134659209),(1995,959354691829022867),(1996,968391028141875336),(1997,7933050311282242281606),(1998,5903665252851260653702),(1999,7932996254342885589137),(2000,218254736023556),(2001,1139534415213011077),(2002,175926222913561),(2003,127008761110663),(2004,132504910069896),(2005,1842007985816510510),(2007,132505447014536),(2008,11437445242095434915881),(2009,968378385771577497),(2010,135802303840308),(2011,62870046285209169761992837),(2012,4058720593213074628633),(2013,32945590051500394952376348),(2014,4612122915424361177113),(2015,983009019209883096316450643986),(2016,1031448024021762184),(2017,1031427678694064180),(2018,945823066051981443245023903788),(2019,1720442134777831503),(2020,210015110283311),(2021,123708011454492),(2022,123709890928846),(2023,138554371768461),(2024,1842020078028251140),(2025,1720443784716410974),(2026,562997786539687961),(2027,222105711403052),(2028,9076667379610442629286),(2029,11806425149670294814737),(2030,959350843336884357),(2031,6490611260739975555614857920610321),(2032,968358042658816132),(2033,118207768879236),(2034,10330568516986596392967),(2035,14094852772111974023247),(2036,846766900167876660),(2037,77380550699842285277380719),(2038,1026942225304125638),(2039,139103322218702),(2040,93091014645392451370721300),(2041,14020088513049668362285),(2042,123709353599109),(2043,125909182669013),(2044,1139511321576022068),(2045,15435964517),(2046,1265564827444174880),(2047,106115691372716),(2048,9076667379610442629270),(2049,9003042556543501910152),(2050,9076694401206528942132),(2051,8265082702908995412124),(2052,116009483796532),(2053,122608030023835),(2054,1720443783642538031),(2055,2398346975799809409046),(2056,1139543212245418148),(2057,6937193223492272282651786396491858),(2058,633901471333108000992504938695),(2059,11363433064927097757716),(2060,824242854582960260),(2061,37782068102216657152507933),(2062,67076719607873),(2063,6491064347700458010627545504096278),(2064,8892344059559316553780),(2065,8449478078354129362996),(2066,15532775520806256164884),(2068,37782141979266044049924125),(2069,12544348973408069525572),(2070,693273625967052098185692708889),(2071,1878099459092267090),(2072,783716505653289012),(2073,7785390790849267400756),(2074,76171329727819428086390980),(2075,1261055727976554521),(2076,1031427681043161140),(2077,85768417288277),(2078,115758115607833857006813206),(2079,63473172402020505893931246749171007532),(2080,959350843269759108),(2081,9445872508949119631412),(2082,6494042136800291659911),(2083,12544348973407935283220),(2084,1720442135448633391),(2085,1098995421160906885),(2086,228704928890905),(2087,93091900251237576014536729),(2088,1035932929870848134),(2089,3579082728198776291348),(2090,85772108210197),(2092,2029380556482165260308),(2093,1013422629388877957),(2094,9076897063189559279668),(2095,4612122915425703165972),(2096,37782510954693660795650068),(2097,222660030251014),(2098,132506654990502),(2099,563001634159239193),(2100,118208238657588),(2101,9076883578784056729766),(2103,72845344589573133771571336),(2104,1135037413527888044),(2105,1153045214363517088),(2106,77380144848943670346776751),(2107,19647332230744382502076436),(2108,104465886683271),(2109,9076811512392583839894),(2110,79171347030041),(2111,1013428127350055059),(2112,1139536611148628020),(2113,5192920853160341115266187136303236),(2114,58488547073515932024524565088693387292),(2115,37783433354950489970221076),(2116,77379554481081215631360206),(2117,562997786539630617),(2118,37782363340203724858834988),(2119,68916594074382001775902852),(2120,34155954870289456265691158),(2121,123709890871453),(2122,1720442132025958439),(2123,79172421296209),(2124,562997787881906201),(2126,132506520756388),(2127,53331683106841),(2129,127004733988935),(2130,247614305129878419112022188052),(2131,11806425167262682431505),(2133,1842040971433844782),(2134,30527406325835765505007636),(2135,1035927981732978822),(2136,1040437629077045423),(2137,7139717699650942798592492047482884),(2138,1950092727203307558),(2139,12987016787981905371153),(2140,495449289016123417),(2141,1085494518219399334),(2142,1040449725516931204),(2143,37782068178760806374227988),(2144,1153054011597365424),(2145,1531277205459083284),(2146,3579082729299831341076),(2147,33248928320056223494045713),(2148,1135037413527748797),(2149,9002970478055991173172),(2150,1724947384343765052),(2151,4612194981816908365884),(2152,5608233572510831386644),(2153,9335137994716412084388),(2154,1720437186975481921),(2155,139102516387973),(2156,4058720597063177494560),(2158,37782510954689810357551133),(2159,117111746961561),(2160,72845455400660107969831048),(2161,4612100385330925314080),(2162,1040449725718012039),(2163,37782068079683264107937804),(2164,14362787925),(2165,71335072956955161271705745),(2166,11363464594522804396052),(2167,1031441426616451124),(2168,9003042540048075620404),(2169,990909026547179654),(2170,1013416029299187764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695236 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7c2a68da51551 0x2c037813508de 0x3c442b484df0266 0x35ea26fc085017a) (w 0x2f478884df0e22 0x24341e4888e817b 0x3c4778859d0bc2 0x20d46da904b0ac2)) (q (w 0x242c237871f0e22 0x137e4778759010a 0x15a42ef85e11551 0xb5c13182951de2) (w 0x137c49886510046 0x98e042846f0e3e 0x158c6da8a7909f5 0x11bc38f8263026a))) (q (q (w 0x17dc1374263810a 0x22fc75d88ff029e 0x143c02c875910de 0x8b445a80851216) (w 0x98c05e82311206 0x7746bc863a84df 0x240c45a826f01e2 0x98c05e8231045a)) (q (w 0x21bc45f80851216 0x24340548c1c817b 0x1640c587bf172a 0x19c2131c8bf0202) (w 0x1643ac826305a6 0x242c05e88cf0202 0x98e43788bf010a 0x23941dd815516a5)))) (q (q (q (w 0x133c18f8ef12196 0x19c4037807b04b6 0x214485871f11aa 0x1643ac886f117e) (w 0x30c0e490b684df 0x1ecc4cd8d7d0393 0x208441188250f82 0x42da169c50f0636)) (q (w 0x143c0e581c70cb6 0x7343d980c2838f 0x71c0c58ed90f86 0xc6c28782d31a76) (w 0x71e68081168187 0x71a0e5c0ed1839 0x266c628818b01f6 0x315441088250f82))) (q (q (w 0x2c06a89e90776 0x30c45a807500d2 0x1d642a788ef04de 0x22fc05e88cf00b2) (w 0x98c042890b10de 0x98c2378d0c8187 0x143c18e81c881ab 0x3540058075116a)) (q (w 0xd407d87c30f66 0x1d642a78d01022e 0x98c042890b00b2 0x2f446780ff01e6) (w 0x241a06ac86f117e 0x327c076890d1d7e 0x257c0c4815511ca 0x35443888650f8e))))) (q (q (q (q (w 0x1d64042890b01e2 0x98c43788bf00b2 0xec448340d58186 0x62c3de88e50cf2) (w 0x21bc45f805901aa 0x72c042890b0eb2 0x35613180851216 0x96c005812321e1)) (q (w 0x35446a839900f6 0x11bc38f82630186 0x2e44535890c8187 0xd2c71a857d090a) (w 0x22a47e940d591fe 0x17ac5c8890d172a 0x23943948cd71b9e 0x3844d380d5120e))) (q (q (w 0x214485846f1a1a 0x2f4467886f117e 0x8407885431af2 0x35606188ff1d76) (w 0x336478c884311c9 0x150c01080d50016 0x30c47f8ebb1af2 0x30e05e886f117e)) (q (w 0x43ba06acaf90721 0x21bc23780210272 0x240c7fb8e99017a 0x350440a40218186) (w 0x11bc38f802108ea 0x860618903010a 0x1643ac8ea716b5 0x167443788bf0202)))) (q (q (q (w 0x24341ea871f0ac2 0x2f446785471cc6 0x240c23780211a1a 0x72c48540218186) (w 0x8476488d5010a 0x34040798116817b 0x1ef4432894718a2 0x842378b468187)) (q (w 0x3aec678849e81c3 0x241c321903481e7 0x3b346fd867901ff 0x5dc2a389e90246) (w 0x11bc38f80e101e6 0x21bc05e80851216 0x3860108ec911aa 0x48c76684db1c49))) (q (q (w 0x45e042854713d2 0x35d446783b10185 0xd424790031552 0x295432881170016) (w 0x11bc38f854f0c86 0x2f44728759117e 0x8476488d510de 0x235460e80851216)) (q (w 0x21448580211d92 0x4d442189b68187 0x23fc75d8d7901e6 0x21bc45f80e10186) (w 0x43ba05ec0bd11ca 0x240c061cff71d32 0x30a05ec46f017a 0x2cb447240c388de)))))) (q (q (q (q (q (w 0x158407885351472 0x1c7c02980550ac6 0x35e447f875908de 0x14e23e886f117e) (w 0x33a479585470765 0x14e237805319d6 0x25ac84084d11555 0x2392070c08508de)) (q (w 0x241c0768117848e 0x38446a831b0cbe 0x214485846f094a 0x23bc010886f117e) (w 0x23fc0618903017a 0x1e92029c0531af2 0x96c1dd88d50636 0x156c804837911fe))) (q (q (w 0x1d6438f87150a86 0x21448580c31206 0x14c2ce80bd11de 0xde41dd87a481c3) (w 0x1d6408b871f06ae 0x23bc18d80530b3a 0x240c042890b017a 0x45e43788bf0186)) (q (w 0x1a0c0a487c11ec5 0x2a2c4ce8b3d1042 0x2e4448683cf16ee 0x233c00588b517f2) (w 0x4d409b81231db2 0x1d64237811701e2 0x167406189030042 0xc6c43788bf00a6)))) (q (q (q (w 0x21448580bd11de 0x15f40a18b6e822f 0x241c4728e3504e2 0x12347008cd9119e) (w 0x23fc75d80f3026a 0x22fc237831b022e 0x240c010875910de 0x23bc042890b0186)) (q (w 0x2f60708053017a 0x25ac84084db1555 0x11bc02980bd11aa 0x3462029c021010a) (w 0x307448540bd8bea 0x11bc7e089028187 0x3ec6eb40e18042 0x121425341179b36))) (q (q (w 0x241c05e88ff0293 0x11bc38f8aa90c86 0x38401087591216 0x214788859d121a) (w 0x17f47e940bd8bbe 0x29dc44c895f01fe 0x11bc38f80bd119e 0x38402980851216)) (q (w 0x148448640bd921a 0x226c02e8a5681ff 0x5de0a785f71252 0x1f1c43281170be5) (w 0x14d454a88591266 0x4cc23c8ecd11aa 0x16d446785690016 0x19fc23e848f01fe))))) (q (q (q (q (w 0x190c55486512006 0x843ac846f0e3e 0x14c48680851216 0x38405e8d7911fe) (w 0x42ca07fc86f117e 0x71e3e2899b15f6 0x5dc0998c2f11a9 0xd400084810016)) (q (w 0x24340a78d89120e 0x22fc07080851216 0x35e447f80ff10de 0x605e85690eb2) (w 0x249444d800f14ad 0x3e2fb814f1252 0x16c43418aff1b19 0x215c0a981c68267))) (q (q (w 0x478f857482ef 0x241c48687590902 0x21bc45f814f01fe 0x35e447f80e10bee) (w 0x14146f74001817a 0x1e4c23e81051436 0x4cc41d8001001e 0x14c01081771142)) (q (w 0x53c8488d890bee 0x214485890d0eb2 0x38405e8d7911fe 0x3fc483886f117e) (w 0x22fc02987591ca6 0x23fc07085f710de 0x2492000c0bd1af2 0x1bbc4c2400f820a)))) (q (q (q (w 0x189443289330ae2 0x3c23e8def0a0a 0x242c07080210eb2 0x14c0548907010a) (w 0x3e000886f117e 0x3a05ec78b1321 0x17d443788bf029e 0x30d4785400f81c2)) (q (w 0x35e45c885e1090a 0x3400788ff1d76 0x14c010886f08de 0x5245c8400f8002) (w 0x4010846f1af2 0x17d435489ae8043 0x26ba07fc93312be 0x4ce4af89330bea))) (q (q (w 0x3fe0c280ff0f79 0x3cbc4568f230b85 0x15c46a6886510ae 0x42442fa86a91342) (w 0x37047e881848293 0x14c3ac81010bea 0x23fc43788bf001e 0x21448580e10042)) (q (w 0x522007c8650f7a 0x141c79f853d029e 0x3c2fa86210c4a 0x1cfc3ac854f10ca) (w 0x241c042890b01c2 0x22fc00080530152 0x3e01088ff10de 0x24cc48586a91e49))))))) (q (q (q (q (q (q (w 0x2a4483808512be 0x21bc45f800100a6 0x3e007802111fe 0x255a010c5fd1911) (w 0x336a029c41102c2 0x80c070cc250832 0x117c12185548293 0x5de08486510ca6)) (q (w 0x71e301860b0965 0x16320e4c77d12fd 0xf1c53a41cb9816 0x152c0b78584839b) (w 0x376448742638e52 0x156425f803884df 0xb4e661858c8073 0xe660368d030925))) (q (q (w 0x29021d8caf506f9 0x29bc7b441118222 0x289c2ab86f50dde 0x149c70d43b396b6) (w 0x11e62eb8a1088eb 0x2a7425784b70975 0x8dc5da85d310de 0x58c4f087530f02)) (q (w 0x25d445f4163917e 0x18ac2bd416382c6 0x1d9c3b587030e1a 0x1142458e78893f) (w 0x241225fc6990a3e 0x242c34c84cf9ff6 0x39e225fc4bf0d26 0x1144f78513090a)))) (q (q (q (w 0x12a402c8c7a89a3 0xe345ea8a4f1eae 0x273426880090a96 0x50c0fe82311456) (w 0x144c2c180eb068e 0xe0425f89ef090a 0x1140b1817b0f02 0x10944c78c8c8013)) (q (w 0x37ec1a588f9125e 0x23c424f83478776 0x1e04242860f01d6 0x127e004804502c6) (w 0x27bc2eb83470ed5 0x1e040228009093e 0xd1e3a9800982c6 0x22d4457806307e1))) (q (q (w 0x182421282390eea 0x12ec58d815515da 0x58c219861911fe 0x11a439b872b0012) (w 0x15940788dfb1752 0x174c3c089f10e1a 0xfc646a83470e36 0x25fc5f384fd0975)) (q (w 0x11bc1f88e27067a 0x27c45d4873708d2 0xd1c2e987811bf6 0x13e41b384ce87e3) (w 0x13f45298a5d1216 0x1e0438d84b5164a 0x8c46d183470ba6 0x58c0bd878115da))))) (q (q (q (q (w 0xd9e1f883470ba6 0x4222237cff71579 0x174c3c084b71d32 0xc045b1449f8e36) (w 0x185c39b87691836 0x25fc139833d14a6 0x1e041b3846f093e 0xd1c38d85d30012)) (q (w 0x2a43aa427387e2 0x240b1817b11fe 0x2613988d507e2 0x2c9457788970271) (w 0x11bc38685471d32 0x246bd8ff71c1a 0x5ec1a385d307e2 0x1d4a004c78102c6))) (q (q (w 0x183425d40a9895e 0x2f5c659876682c7 0xd1e12c837484e7 0x25dc55c888d2065) (w 0x14a1b3ce67025e 0x319c3b440538406 0x53482c43f18ece 0x425455d446f8416)) (q (w 0x127e211893512be 0x12fe64b89611849 0x133e3fb88610b7d 0x2342268d03911a9) (w 0x352226fc8c7174a 0x17ba27cc4bb08ee 0x13ee671846108c6 0x12c2289d0d91a1d)))) (q (q (q (w 0x88c1a588090826 0xece08783b28963 0x148630580ab03f1 0x1dd2293c7df115d) (w 0xf1c281454d9922 0x3f8c2468d728aab 0x30544b6855b8016 0x150c763886f101e)) (q (w 0x1644707456991fe 0x366400583ed07be 0x4bc5f28e490e46 0x272c6fd85e68b63) (w 0x12478c8d730b1e 0x357c0cc8bbd046e 0x2f9426a812f02d6 0x2fb425144d59c92))) (q (q (w 0xabe15788d48b1f 0x2a2dfd0f51205 0x175e11b85c39e2a 0x170a2efc3ed06e9) (w 0x278a2f3c8ff0b7e 0x744046808b0752 0x22643ef87d70a42 0x1cb421287471146)) (q (w 0xb8465d858711ba 0xf7c58084430366 0x6ce0fe819f0776 0x6cc4e5854b1431) (w 0x232411988b30b76 0x23cc2f3843311d2 0x3f8c7078173121a 0x175c005811b06b6)))))) (q (q (q (q (q (w 0x6ce47f85690b7e 0x7462c987110c95 0x1234002908119f5 0x1c4c1bc43a980da) (w 0xc1c05c43df8dfa 0x15e02b84950ce6 0x117212dc25b11a9 0x395a183c7830656)) (q (w 0x23fc0d98903046e 0x1bfc38a83788367 0x15a609385de892b 0x16fe08d835b06f5) (w 0x410a2ebcfff1975 0x21fc46645df8efe 0xd6c0b945e791c6 0x9847f445ef8236))) (q (q (w 0x18ae57c8cba8be7 0x18ee09784d50d15 0x3b2412c89ed19f9 0x194677c80831452) (w 0xfb41148d8f1c8d 0x18643c284df024e 0x3f846df465b8b3a 0x39b42be4347868e)) (q (w 0x63400589ed0752 0xa8483483470256 0x2a020c6c5ef1bf6 0x22d42fe87a91282) (w 0x2414486865b119e 0x63448587730466 0xa8483480831d92 0x194447f81b30c32)))) (q (q (q (w 0x6cc30c82a111fe 0x1c943218288831b 0x37ac33c89ed120e 0x242c2f985ef0016) (w 0x24140c688d505fe 0xd64505428991fe 0x15a4811845d08ae 0x5b431543478452)) (q (w 0x15a672b85c28753 0x15a22e1c11b16e1 0x27b425445ef8be6 0x64450285050c57) (w 0x16b41d488e503fa 0x18ec47c85f30bde 0x6622f7c7210b86 0x2c0b585ef00da))) (q (q (w 0x17cc144890d0b86 0x241439081b311fe 0x17be3968aae8513 0x17ba26ac4d50b61) (w 0x24341f688cf0b6a 0x16c647283bb1bf6 0x1c445a43a98752 0x24141d4828880e3)) (q (w 0x3102144c1b311fe 0xea603c819902da 0xea22f7c16d17fd 0x16d43a3889912be) (w 0x4ac1dd83ed119e 0xf5c5dd45f38e5a 0x23943a3850d084a 0x24fc4cd8623116a))))) (q (q (q (q (w 0x233c0a1816d0fbe 0x22a445681fd0466 0x34e452f8199115e 0x23e42d685fd0752) (w 0x1cb42f9863b17a2 0xea609581b311fe 0x50c2d78b491929 0x297c0cc81fd119e)) (q (w 0x37ec31d88f920d2 0x327c47284250bfa 0x25cc6fd8d9917a2 0x1409583a9121a) (w 0x16021d4c1b311fe 0x17ce005816b13da 0x17cc37f871506ed 0x23fc7da83750236))) (q (q (w 0x1c94394828e8be7 0xe6405c8593131a 0x46c005816b13da 0xad447f81b30c32) (w 0xa2432383a904ca 0x23fc7f18199031a 0x210205cc3a90be6 0x15fa1ccc59d0b5e)) (q (w 0x383c0ea89cb2016 0x1b4114800b0a96 0x99415b80b90ad2 0x23fc1d48fe30be6) (w 0x2e60c682890c8e 0x239444c895f1279 0x24342eb872d0e8e 0x2e41dd8dfb07d6)))) (q (q (q (w 0x135447c83991fc6 0xa2432388ff0752 0x15a205cc1b3031a 0x23fc1d480b90466) (w 0x12424a85808173 0x4112024c16b0332 0xbc429c418d8646 0xb2420f81f509da)) (q (w 0x265c54f894510ce 0x3a3456089831a9a 0x14dc2d681fd198a 0xde20d9c5f50e5a) (w 0x369a0eac6fb0e1e 0x240c47288cf0b5a 0x30f20fac5370b1a 0x31820dac1e5036a))) (q (q (w 0x23e415088d510de 0x242c05c858d0513 0x1cb42da85e68733 0xa221d4c901119a) (w 0xe641d480b903ea 0x17d41028ed083eb 0x242c46788f9120a 0x20c46b687211206)) (q (w 0xe6405c81f506ae 0x137466f809e83eb 0x391c0f280291852 0xd1c7578d8f056e) (w 0x6d204fc22906ea 0x6d611483751852 0x27e0fa8785013d 0x35d40f2c8a711b5)))))))) (q (q (q (q (q (q (q (w 0x7d404f8003193e 0x43a447c40038172 0x9944ea8452813f 0xde40b2872118de) (w 0x65c0118bf30016 0x2e42b68d5f033a 0x2dac001823706ea 0x2372001c003046e)) (q (w 0x16d443f4023914e 0x7d639688e5119e 0x240c47c81b31209 0x8e01180b88367) (w 0x24f421281612079 0x3e3476b428991b6 0x24dc45581fd1536 0xd1e2d6872d0eea))) (q (q (w 0xe7c27686610c29 0x2a7c5a184270592 0x7f41ccce8d1d22 0x16b41a3840708a6) (w 0xa8413582890a6e 0x17f43628863067a 0xa2600180230172 0x14dc0fe8399126d)) (q (w 0x4343c942a18b5a 0xe7c7dd80410fe2 0x353406b82c905e2 0x3a347488a9f1686) (w 0x16b429b893720be 0x31bc6038d3c821b 0xd041ac88372046 0xbc605c856d19aa)))) (q (q (q (w 0x640e080410225 0x1d1c48f8b2f01ae 0x24fc54d90c32056 0x1dd445488ab1326) (w 0x4341788453080e 0x5ec21985ad0542 0x6639686c50172 0x21bc1ac81b503e9)) (q (w 0x640f289e91ada 0x8c2fe83750512 0x223200cc0b90006 0xd0453d852f190a) (w 0x81410788cf116a 0x6cc47c85fd021a 0x20c46b687211206 0x2e4219801906ae))) (q (q (w 0x25b43a940198006 0x10c4425886304e6 0x5cc22a871506b2 0x27943bf84d3193e) (w 0x2e42b68019121a 0x66001837503aa 0xde439090f518dd 0x3abc22e89d306b2)) (q (w 0xc00c82370f06 0x2d3c472400386ea 0xfb41dd80b9119e 0x2c60a8dfb121a) (w 0x2dac6af90f50006 0x1b2c05c4019846e 0x43600789048083 0xa00cc0190045))))) (q (q (q (q (w 0x243200cc0190b62 0x8e0018dfb0e5a 0x1d1c450899b10b5 0x3c7c1dd88cf0046) (w 0xc1f68dfb121a 0x1d8432740239206 0x181c00c8023046e 0x4084858890b120e)) (q (w 0x8dc1ab80031602 0x276a001c0190046 0x8dc72c80030082 0xc095811b0016) (w 0x2434102905e8033 0x240c3a988cf13b6 0x49c07880b90ada 0xe00c8003025e))) (q (q (w 0x171a00cc06b11a9 0x14947ac40238e5a 0x4a401240418bb2 0xf542da8748804b) (w 0x2e634886e880d7 0x156a089c9ed1ae5 0x3a1c24c41739f32 0x6320d9c8d30b96)) (q (w 0x63600182b504d2 0x5ce0b9872911c9 0x5ac7cc86f90225 0x1d94227876c8227) (w 0x70615588d4836b 0x10a20f2ca6511a9 0x24140cc818d0366 0x1094543890d10de)))) (q (q (q (w 0x233c0cd82371206 0x15f42f58003177a 0x3a7c0b58f9913da 0x44c4378907120a) (w 0x2a089c1730a82 0x1ae470f41739c56 0x6ce19b82de831b 0x3cdc8618e5711fd)) (q (w 0x22a446789930452 0x17f4212893d150e 0x211a139c00301e2 0x430c86281f1114a) (w 0xa262d685fd1eb6 0xa861148e571e6d 0x257c5f5842702b5 0x143428487a70fae))) (q (q (w 0xf5486e88a31132 0x83c15088cf14ee 0x23fc0b68a83116a 0x16b413988e50512) (w 0x56e00180f10bfa 0x9ce5c88baf0ed1 0x2a144cccb12b1 0x82445b407180e2)) (q (w 0x80c46742a18406 0xbc629b8b848557 0x7f41558127032d 0x7f410680708557) (w 0x1994155816902ca 0x5a6301883a80e3 0x1db2155c77d08f1 0x1b0c371433797de)))))) (q (q (q (q (q (w 0xe6639190ca868f 0x16321d4cb7f0b19 0x417c2c64429886a 0x10d600190328863) (w 0x12da227c72311b1 0x1c8c63f44798e36 0x126629490e0892b 0x163225bcb870b19)) (q (w 0x8b478144d3998a 0x13767bd858c89ab 0x163229cc3571fb1 0x102c2c6455b8c3a) (w 0x16c610489d08817 0x235a2e3c0451a95 0x39c07245d78792 0x39e2098da081cb))) (q (q (w 0x1632194c3030651 0xc1b345e7a052 0x5f62fa817c86cf 0x16322f9cb9b0d91) (w 0x10b45af40fd81fa 0x5063b18140885b 0x429230ec71b18f9 0x41c008463b8212)) (q (w 0x41e1ea83b28023 0x2352197c32f11a9 0xccc46a43318662 0x95612a88d48667) (w 0x2352129c25311a9 0xcec46a43238646 0xcf619e88d48677 0x235219fc33f11a9)))) (q (q (q (w 0xc9446a4327864e 0x1f603e88d4864b 0x2352040c08111a9 0x1dc46a40838106) (w 0x1ce03988d480ef 0x2352033c06711a9 0x96446a406f80de 0x9e613c88d484b3)) (q (w 0x235213dc27b11a9 0xa0c46a427d84fa 0xa0614088d48507 0x235212bc25711a9) (w 0x1ec46a425d84ba 0xa8e15188d480f7 0x235213fc27f11a9 0xa9c46a42a98552))) (q (q (w 0xab615688d4854f 0xa32147c295051d 0xa54148428d852a 0x99614a82648523) (w 0xd12133c29504cd 0x88c2f84295852a 0x40e08187fa868b 0x195a1d9ce990941)) (q (w 0x19ba2f8c72104b6 0x20c25346518502 0x196e7ff8f88894f 0x1942330c3571ad9) (w 0x37cc16946518e4e 0x19be13c83e085a7 0xcfc339c22f1819 0x1bd401e40918122))))) (q (q (q (q (w 0x1b2604182ac807b 0x1e42365c0830381 0x9547ff47558a56 0x1a8a3acc1c11d06) (w 0x1ca43fe46a38dc2 0x1d96391837c8dc3 0x41ba3b3c27f0015 0x17f46e84773867e)) (q (w 0x3214131800a8f03 0x1afc27b84fd1f4e 0x98e24586431b66 0xcce19983270575) (w 0xdba3d2ce7b13b9 0xa9c3f882431972 0xc5c1de826b04ea 0x10ec69288550616))) (q (q (w 0x209c40987a71bd2 0x356c208834b0422 0x27146f442758106 0x9d4208831b1eee) (w 0x123413f8d5684eb 0x20c0b681991e6e 0x1f0e1e48d908f67 0x43423fbc0830951)) (q (w 0x183c0b147fb8792 0x281c66c90f282c7 0x1eaa3fec5430bc2 0x318c75c814b028a) (w 0x23943fe88f90222 0x264c4cd8aa11bc6 0x204c3e387df0f4e 0x22bc45488ad104e)))) (q (q (q (w 0xef461f890d0832 0x10f4467803b078a 0xa9c1858c088223 0x33a0a2c27f20f2) (w 0x3e0a021c0d30086 0x40640cd47ab80ee 0x5947cb480f9eea 0x9e4049865a82cb)) (q (w 0x196e19d82a701a6 0xa2c15d81a90015 0x1c4c5df4287850e 0x50c1c88397080e) (w 0x24cc39382811846 0x64005481592be 0x9741544831901e 0x2f047598f32906b))) (q (q (w 0x5b411488419a8e 0x212e00c81129087 0x215613f81710721 0x66c0cb8e6b1e65) (w 0x2dd420d486182da 0x36cc32186bf09ee 0xd8a20dc48b0e4a 0x157c618436399e2)) (q (w 0x33b42ca85970e2e 0x2c6b9864506be 0x11a45cd8f8f0afe 0x150c66c872908e2) (w 0x157e7888da889ef 0x3bc21b0c1a906c1 0x28242a5859580f6 0xc2c15347178b02))))))) (q (q (q (q (q (q (w 0x123c141861090c7 0x223e12c8e6690df 0x6640cb807d0481 0x226e03b8fdc912f) (w 0x30d2452c33f055d 0x13dc1b148b39b26 0x13de17a828c86c7 0x150c0028e6b0225)) (q (w 0x142a1884a8227 0xaec1ae87589097 0x704197832304d2 0x28e21aec281055a) (w 0x1d660b68e6f0502 0x106a45bc46b1f51 0xf3c80d48c79c56 0x23367c3880e9193))) (q (q (w 0x2346095825906e9 0x150c66c80f306c5 0xd8e391905c81e7 0x162c1ca82fd0521) (w 0x67217ec35f02de 0x42bc0e048d580ee 0x96c73848d7855e 0x236e19782ac91b3)) (q (w 0x70246ec2810559 0xf0c59948e38486 0x15cc275857091d3 0xe4c5d182a889d7) (w 0x1ce03988a48ae7 0x299a09dc4f30275 0x9e429c44f3867a 0x79229cc3eb1602)))) (q (q (q (w 0xaba452c06f04fe 0x9ec02382bb04a6 0x23c64ea8454808f 0x4fc17f43f387e6) (w 0x41aa09fc1f30d1a 0x183c615490184fa 0x1b8c19386c2921f 0x2b441bf4925a182)) (q (w 0x2224703800a9253 0x116611884589113 0x12ea023c0470551 0x3c7431b85190b8a) (w 0x20c22e2c2371c42 0x20c611b81650f56 0x2edc5dc80410975 0x136c25d4041846e))) (q (q (w 0x3ae07590730c7a 0x95c049833105bd 0x1a6c12b865289b7 0x1dc00542578e32) (w 0xb4416b82ae925f 0x24c61298af685a3 0x24ee13f817114c5 0xfe64f283f91261)) (q (w 0xaba34fc69f0965 0x31641938047125e 0x1c842df81272062 0x141c2fd404784b6) (w 0x19420a87f08bf7 0x44632814b1f42 0x4608482bf125a 0x20c15fca8f101d))))) (q (q (q (q (w 0x1a6c26d480f8456 0x12a42e48ca289b7 0x14b40408dab045e 0x117c38983b08b93) (w 0xec639086550ca6 0x2e32431c26b10c5 0x164157492f8456 0x2c1482349318616)) (q (w 0x25062d68993127e 0xa9a4a3c083125d 0xe3e1c7894b9746 0x1560e0805511ad) (w 0xab24abc33b1cfd 0xcec04089570cde 0xcec04082ae8cdf 0x116c1918c4e92b3))) (q (q (w 0x292c4df49618462 0x2f8a4b5c083046e 0x11cc0b9498582da 0x1f6c141848b094e) (w 0x265e1ac83769323 0x1d40348f4b0015 0x17ec631902c80eb 0x300c7e145fb990e)) (q (w 0x269e1ac8a929343 0xfec12f869b1621 0x26861f689a08d37 0x1eea4d7c16d122d) (w 0x3c40f349b78f8e 0x26fe1a58b3483cf 0x1cc24e6c7bb0fe1 0x14bc7ae47318786)))) (q (q (q (w 0x1d74024868a93a7 0x27b2024ce49025e 0x20c75485811f32 0xa9a3aec54302da) (w 0x97415749ef84d2 0x2543b949ff80f6 0x4b6096800a8ee7 0x27ee5cd89fb0015)) (q (w 0x1c8c2a1812f1bb5 0x282e0418fae9407 0x255c06982d51ffd 0x255e19d865b8cb6) (w 0x7e406dc0db034d 0x1dfc27941f983f6 0x28466a2837e89e7 0x28665d38dc513c5))) (q (q (w 0xb161b682c506dd 0x3cd21b7c34d20ed 0x4475c4a298bf2 0x209c3e387a71326) (w 0x1894673887110ce 0x1a7a008c2230212 0x25347168a210a0e 0x22fa4a6c36f0a06)) (q (w 0x36c0fd4a398f66 0x6e00d882c81b7 0x7dc51085091d01 0x20b620985f91c5a) (w 0x288445782e32169 0x104c2fc86b30ef2 0x20b65d3882c85c7 0x22bc17387df03f1)))))) (q (q (q (q (q (w 0xac43588a191442 0xac6387870083f3 0x31141b988190035 0x278c7d58801141a) (w 0xdbc2d5859f1dea 0xa043538e1e8037 0x7e40dd89071a12 0x3bd43e785fd0022)) (q (w 0x1b142d5859f036e 0x28e4084821106de 0x1ec438582568023 0x241442f868d0eda) (w 0x20b433e41bb957e 0x167c7d589e310f6 0xf141a586c50b56 0x7da0fcc03b077a))) (q (q (w 0x1fbc43c867d0bfa 0x23941a581f905c6 0x84436285ab0b3e 0x14241e28e8083f3) (w 0x1abc71685031442 0x95e1b7801b0bf2 0x19f42818fab10f5 0x106400d82570bf2)) (q (w 0x28e408482110d8a 0x4443bc425783f2 0x440dd85f90d66 0x28e412b82e1082e) (w 0x462ce821103f2 0x3eac4f18c4d1451 0xf1420985ab0b3e 0x186c71441bb877a)))) (q (q (q (w 0x1ab421f8a211046 0x1dac33f81bb0622 0x1674209803b0776 0x2afc51686ce8377) (w 0x208c17086ad110e 0x186c210801b0d3e 0x16744a6836f0bf2 0x42420c85ab0b3e)) (q (w 0x1e2c0dd88e51472 0x4448586190866 0x37c425d40118422 0x1bb4372870b0d76) (w 0x1d7c36e82728037 0x12a41dd8bed0a2a 0x3bc44f688e514ea 0x435c3fe8e1101e2))) (q (q (w 0x88c4f0859d13ee 0x4447c8df9117e 0x50c2f582888377 0x1cac50e8e030826) (w 0x384430e89ed11ca 0x3c86b8adf0ffa 0x6ec0fcc78b0a86 0x1864219859d11f2)) (q (w 0x3d9a008c01113c2 0x6ee1e3834b029a 0x241c086c6750219 0x4742a0800a84af) (w 0x4443b42e38a86 0x12ec32280e48023 0x4e46e78df51af2 0x403a072c543186a))))) (q (q (q (q (w 0x30fc4864139829a 0x2ada008c01105cf 0x23940a1834b01ba 0x1ff465b890501e2) (w 0x16742f5800f13ee 0x233c61f890d0022 0x186e48387af120e 0x186c30ec00f1189)) (q (w 0x22cc65b461b8022 0x1c6c2a1817b13ee 0x18744834645836e 0x442ce861b0c8a) (w 0x2f230dcc3f121a 0x31846d987db0602 0x233c30c84331216 0x186c47c89070b5e))) (q (q (w 0x16740088c3f121a 0x26b44ca8880817b 0x92c08889231476 0x187620c81090446) (w 0x1a342cc875f0975 0x18744828c1f10be 0xeec3f388b50a5e 0x1c94084803b0832)) (q (w 0x2f42fe89070916 0x186c47c85af119e 0x2f60088c3f121a 0xc3445789b70fe1) (w 0xef45d38d091d56 0x16ac111803b078a 0x186c47c80bd0b3e 0x37e443b40bd8022)))) (q (q (q (w 0x22fc61f88f9121a 0x106c4824599817a 0x1876715861b8cf6 0x22fc008890b120e) (w 0x3b846824645817a 0x39bc005814311ca 0x38ac39285410b02 0x10641dd8b310916)) (q (w 0x1674108803b0bfa 0x2f445f8c3f121a 0x29ea322c9070c8a 0x3e7c2c9467d844e) (w 0x2c5c4728fe30e52 0x278c45a8f7709c6 0x22bc18683191026 0xef45d38eab1a12))) (q (q (w 0xec20c83bb078a 0x22fc008859d0c32 0x233c2d5859f017a 0x4632285990b5e) (w 0xa3a05ec16d1081 0xf24334459985ea 0xff61fe84da8c8b 0x2a26dc4cb0b81)) (q (w 0x20c5478e571eea 0x1ace02288f88cd3 0x207a372c0111206 0x138421b845f15ca) (w 0x238445a81df0632 0x1a4c2928ec30776 0x199425d84191426 0x1df445f81af121e))))))))) (q (q (q (q (q (q (q (q (w 0xfa419987e083bf 0x6bc48784bb1426 0x77e0ef83e98efa 0x241c2458b990c35) (w 0x24d46f188e50cf2 0xc6c45f8fa5103a 0x240c37281df1216 0xa9a21bc59d0022)) (q (w 0x2c3d1825d17ba 0x1c6432184971302 0x38c2270c2810e52 0xc7c33888b5045e) (w 0x58c5108e990616 0x1b3a30dc5eb0c1a 0x221c2e084c10996 0x288441185890c16))) (q (q (w 0x36ac45a831f1f4a 0x6dc481859d0c36 0x2afc72e44c18832 0xecc656816304fa) (w 0x122c79080b70c22 0x130435386a9120e 0x242c39f88bf0cca 0x4448186e503be)) (q (w 0x241a1d9c4370b3a 0x1a9c1638ba7016e 0x257c50689b506e6 0xdbc2f5881d103e) (w 0x434420c8ea31c12 0xf2445f81090cca 0x243437285b70b4a 0x8344c442c78766)))) (q (q (q (w 0x14940b143b3916a 0x10de3be88e10c6e 0xc2c19c81e70c89 0x10c31841e78866) (w 0xecc486809503ce 0x149439684191fc6 0xf242f581630132 0x79e1158437121a)) (q (w 0x239449a8f77052d 0x152407c8d35103a 0x14c425d88b50832 0x79c31a85190a4a) (w 0x8ac21b890d0d8a 0xecc03e877283cf 0x17ac0b1872d0832 0x3a2214bc3c90456))) (q (q (w 0x2b844c4803f0c16 0xd2c53a8a691b9a 0x15241068d3511ca 0x12ec45a872d0832) (w 0x18d428c85250a62 0x24341e481e7052e 0x8ac02288f9086e 0x16740088903058e)) (q (w 0xc54078867c807f 0x2647f184190bd6 0xb1c008890302c6 0xa5e01f890b0636) (w 0xadc15c82950085 0x7bc071802b1e6e 0x10cc14b83bb03d6 0xfc2ce82c70456))))) (q (q (q (q (w 0x58c04a860d0a36 0x3a52015c0111206 0x1f406580bb009e 0x8ac28d80950056) (w 0x240c0b1860d0c1e 0x1702015c2c70022 0x257c4dc8733123a 0x10fc510881d0d56)) (q (w 0x83418f886111ca 0x26420c802b116a 0x6dc2f58163097a 0x4448182c70456) (w 0x136a015c03f1216 0x435436785890c16 0x33d4483404f8d52 0x221c7118143009e))) (q (q (w 0x2074411893512be 0x22d4106831f087e 0x10643c3873f1b56 0xfc48581b70866) (w 0xac31a85050c6e 0x8ac05e88e50b3a 0xae16380111206 0x227201fcb8f07fd)) (q (w 0x22fc08083c70bd6 0x243c25d404f919e 0x2563be8a3f035e 0x15fc41081431915) (w 0x5c47287291c12 0x22fc08082a1078e 0x16ec47c8543009e 0x1aca05dc02b119e)))) (q (q (q (w 0x7ae48680e38b76 0xac02788cf012a 0xa562ce80111206 0x3da4496888313c5) (w 0x3d2c46188f90b72 0x227447285890c16 0x240c02784190376 0x405c40e895f0022)) (q (w 0xa8462a881f141a 0x4041e382951216 0xa5e01588cf117e 0xa5c486829d0175) (w 0x315440f8a0d06e6 0x22fc08082a1078e 0xa54485802b119e 0x206427089048177))) (q (q (w 0x41244a489e3120e 0x16e479c892d0de2 0x28347a588c311f2 0x23942c4860b12be) (w 0x6ec44e881d103e 0xa841e384191c12 0x13c46788bf0202 0x2ec00889030056)) (q (w 0x10cc7b682951216 0x44481802b009e 0xd1a05dc2950b3a 0x23e47758fa305c6) (w 0x10dc316860f0efa 0x6ee04a81630d26 0x2394374830b1345 0x239214ac9a50d86)))))) (q (q (q (q (q (w 0xc2c33389a30dc2 0x27d414a86ed0dc6 0x75a14ac693149a 0xa540ebc14302da) (w 0x10647b0803f0376 0x58c0fe862d0556 0x25421b877d0c1e 0x155201fc8cf0866)) (q (w 0x6ee20c82030bd6 0x3c40878eeb11f1 0x305c2a08256852b 0xfc48588f90a86) (w 0x9141408984852f 0x25241b987f5120e 0x257c50687ef2092 0x207440f86f10c16))) (q (q (w 0x38cc56d850306de 0xf1c53a88e50832 0x2c1c31a42459216 0x16e412281fd0432) (w 0xa540dd82970b4e 0xac467859d007e 0x7ac00889030176 0x44481802b119e)) (q (w 0x350c346801a8023 0x1f1c4cd85fa8037 0xb12015c8af115a 0xf4c4f140bb8f4e) (w 0x43b214acd9111d2 0x3e3c072429787a6 0x3964fb85611b26 0x242c15cc00f18c1)))) (q (q (q (w 0x1c6c2a180e4858b 0xc8c66740e58e52 0x27dc078846e858f 0xc562ce87fd11ca) (w 0xce627082810b15 0x6a18ac3151205 0x234c19e8d430e6e 0x6fc1b6401b9cf6)) (q (w 0x10944058ded141a 0x4041a58de3029a 0x6fc07288e4837f 0x233c10b859d0bfa) (w 0x6fe48188bf062a 0xc5647c8b15117d 0x271a1a3c903037e 0xc2c19b836d910e))) (q (q (w 0x27fc239825d10d6 0x22d44fd850f18ae 0x1c641fa866f10aa 0xce448386a90e52) (w 0xff484b43379216 0xcdc2038fff1c5a 0x241c2fe820b0d52 0x16741a388e50672)) (q (w 0x233c45f801111de 0x242c0df88f90b5e 0x2c5448143379206 0x1641ae8ffa8673) (w 0x242c47c810919ce 0x8b44ab4347920a 0x141428788b50ce2 0x17f4105890b068e))))) (q (q (q (q (w 0x233c1fa833911ca 0x23bc48188f90b5e 0x162c2ca43478022 0x3fec1b9c28106ba) (w 0x2394482890b0767 0x22fc19b834687fb 0x17f44814337837e 0xf414e8b0c868f)) (q (w 0x18402e87a71326 0x1894673887110ce 0x1d47db403d8212 0x14043a78b3f050e) (w 0x312419a8c4709fa 0x98c35f86bd02ee 0x241c6d986430fb6 0x1efc50689930cf2))) (q (q (w 0x1414283883b0f76 0x22d411683f5007a 0x191c48581090442 0x22fc47c820b0e32) (w 0x23941a383871206 0x23bc2ce8337062a 0x233c2d5859f0022 0x240c0df88f90b5e)) (q (w 0x2c541ed88e4807b 0x17651e83f5067a 0x192c15d81ad0975 0x1ca433b8907164e) (w 0x241402e8b1511ca 0x28f477687a5038a 0x22fc2ce803d1cf6 0x23e42d788cf07ea)))) (q (q (q (w 0x444778903037e 0x1761e98e8a807b 0x16b447c859d1b51 0x1d648685b5119e) (w 0x23e403a8b9b16d1 0x13c447287290b5a 0xf44868903117e 0x5de0d58cec80eb)) (q (w 0x160466c90f313da 0x1d47368da91736 0x167427888e50e52 0x23e42a185b5119e) (w 0x22fc01e890d0b5a 0x7c472403d9206 0x38c467401f8012 0x44477801f121a))) (q (q (w 0x412414a4075807a 0x202c4098a0d115e 0x419c6f184250c16 0xcbc35140e38e5a) (w 0x97423989ff0caa 0x344c31a8f4b0016 0x2c73e88348357 0x125c2c5866b0922)) (q (w 0x1ca432182810ca2 0x38c0d588e4837f 0x424118890b0b3a 0x11447c85b70b4a) (w 0x7c48688bf00ea 0x6ae01e801111de 0x241407183b311c9 0x1694084890b0356))))))) (q (q (q (q (q (q (w 0x22fc02288f90b6e 0x44477801f121a 0xa8c04d41ab807a 0x162c7ff84450892) (w 0x12ac03d8ef113f6 0x3a5c74c846b1c3a 0x1ca40b1860d0462 0x16942db80e311ca)) (q (w 0x242c02288f90212 0x44477801f121a 0x26c1d989048137 0x16dc0d580e311ca) (w 0x11447c81090b4a 0x243448588bf00ea 0xf400888ef003e 0x38e30589e28137))) (q (q (w 0x6ae4858c1d0135 0x2da110c6ad1e89 0x16740d58db10d7e 0x4447780750462) (w 0x36cc60e4075807a 0x6ae30780b78d7e 0xf4485809b00ea 0x1d604d890b18c2)) (q (w 0x23e431e85bb1f95 0x24342ce80450a56 0x23bc03a8783003e 0x3ffa01ec03d0022) (w 0x410203acbb3065e 0x150c2b28d931096 0x3f8a04dc8f913c2 0x8a4334426380ee)))) (q (q (q (w 0x26c2d788cf050f 0x44477803d0b3a 0x242a14ac90d1206 0x17f43f2429d84ae) (w 0x364c171829c8547 0x23e44f085430aca 0xc56486803d0b3a 0x239415188c7120d)) (q (w 0x16bc467890b1086 0x23bc4818295062a 0xa54630803d0022 0x40ec04d42959216) (w 0x373a04dc59d09e6 0x364c2b08d311fc6 0x1cdc46785af11f2 0x350c1fa87ad0e1a))) (q (q (w 0x167438c87a50d1a 0x224a151ce7b11de 0x150c2b28d9305c6 0xf42ce88f913c2) (w 0x15fc2cb84ba85c7 0x83c45a43159b9e 0x50c7f18ded162e 0x3cdc0f4819f062a)) (q (w 0x241c3928a0f0a82 0x10942fe834b0cee 0x3bb41148ad311ca 0xb8c2d788cf07ea) (w 0x39ec04d82a3120a 0xf42ce890d052a 0x26e481801111de 0x6740f4c263032d))))) (q (q (q (q (w 0x3f8c65b4263807a 0x98c33b89071ed6 0x8a42b2871f120a 0x23e446785430252) (w 0x240c04d85ad0b6a 0x44477803d0b3a 0x212c3d590408137 0x3f8c00c819a852b)) (q (w 0x16ec46781251e6e 0x8dc131829511f2 0xf404d8975121a 0x7aa131c01111de) (w 0x44477803d12ea 0x1e0c02041eb8136 0x242c60e82628083 0x26c0f588cf0082))) (q (q (w 0x231c01e801111de 0x26c0f588cf0082 0x318400888ef007a 0x7ac46780411216) (w 0x44477809b04c6 0x5340c24011807a 0x40410b88710f8e 0x14140408790807b)) (q (w 0xf485b8627116a 0x233c10b890b0022 0xdca01ec8bf1206 0xf4472809b837e) (w 0x7ae12b88f8807b 0x4435485fd0a25 0x240c08082171216 0x233c14e88f9117e)))) (q (q (q (w 0x42e201ec03d120e 0x2b7c02886110d4e 0x1c6c14e8cb70916 0x2392131c9030bc2) (w 0x23e2131c2630ffa 0x22fc01e82630672 0x257c5c48906852b 0x343c43281bf0dde)) (q (w 0x442fe8dff07fa 0x239410581091216 0x22fc13188f9052a 0x243201ec03d1206) (w 0x22fc481803d09e2 0x1cb42fe8d1684c7 0x241c105890b0022 0x24143408942852b))) (q (q (w 0x242c0df872d0bfa 0x239414a820b0022 0x22fc01e890d04c6 0x38dc5c8403d9206) (w 0x39ec19e801b0d1a 0x11ba00dc71b0866 0x1cba0dfc8cf0202 0x79477e82791ffe)) (q (w 0x8f419e852f0102 0x10cc73d8263978e 0xa545b2890c852b 0x233c48181bf11ca) (w 0x326a0dfc03d117e 0x3f1c0d284c30c3e 0x257c21381cf03a6 0x226486e8a870fae)))))) (q (q (q (q (q (w 0x29dc39685fd1146 0x3ab447c429587aa 0x6fc23780f10212 0xe5a151c8bf1206) (w 0x9545cd800b04fe 0x7644ef82df1862 0x28f434a81dd03c2 0x1ca45e384551ffe)) (q (w 0xfd473d82a311ca 0x6fc01e833d0866 0x240c27888be83b3 0xb7a0eec1d9121a) (w 0x2b2c005809704aa 0xe441ca827906be 0x1b9a04bc72910aa 0x2864353858717da))) (q (q (w 0x25144838fc71306 0xf0c19e890506e6 0x250c33f8b3b07a6 0x7862fe80110e5a) (w 0x2e6c6348407012d 0x78404289ff11f2 0x37fc432895f067a 0x17f439689430cfe)) (q (w 0x441058b3b0776 0x23e404281e0812f 0x21944af80970212 0x25e10580111bfe) (w 0x12d4736855f19ad 0x12142c741e18a86 0x157c03d84710972 0x77404b88e484ab)))) (q (q (q (w 0xf40df81d9121a 0x73201ec903117e 0x22fc11188bf0202 0x178438d81f8812f) (w 0x438c48641bf91de 0x22fc1118011037e 0x6fe481803d11de 0x16145ed85350989)) (q (w 0x50c2f587250916 0x12c449c8c69120e 0x242c11180110826 0x233c0df88f90212) (w 0xf447788bf012e 0x108431040979206 0x228428588271336 0x1a043a6882b1146))) (q (q (w 0x3c48689050792 0x242c11180110ffa 0x414a0dfc90311de 0x76611181cd8832) (w 0x6fc47c81dd8212 0x25c472843d119e 0x22fc01e88ef0022 0x10f447740979206)) (q (w 0x23bc0088780837f 0x48450b817683f3 0x33645cd800b0b02 0x9540fc88e50e52) (w 0x5de0df88cf0a86 0x5dc47c81090399 0x25c47782230022 0xf601e8903117e))))) (q (q (q (q (w 0x307204bc90b0572 0x2c34482824301be 0x156437a845f1ea2 0x243450689930aa6) (w 0x219c47c810916f6 0x3d4206fc01110b6 0x5de5068993109a 0x37e48180df1215)) (q (w 0x21c421386f50175 0x17f46ff8c691a1e 0x240c00888f90212 0x22fc01e809701be) (w 0x22fc481820b0e7e 0x52c4c98d588177 0x2b246bb86830a76 0x250c687891510ce))) (q (q (w 0x82c2fe8dff0056 0x24343968c610c8e 0x4447c81090176 0xf404b89031216) (w 0x77448140bb917e 0x22fc04b88f90022 0x19dc30a40978176 0x3946e78b908177)) (q (w 0x50c0a688e50e52 0x2ea06fc543117e 0x28ec3b8842709ce 0x3d4431186f1069a) (w 0x28344af8871202e 0x443df87bd0f8e 0x17f400789050d8a 0x394524818081cb)))) (q (q (q (w 0x240c10b803d01be 0x3c48288bf0202 0x243206fc097119e 0x241412580df1a52) (w 0x240c45f88cf001e 0x2a5c48340df807a 0x36f433b82730656 0x178438d8e7b07ea)) (q (w 0x396007890511de 0x109c28480bb1351 0x21c47a88a3b0c46 0x1ef43e38a0d12be) (w 0xf4c1e185fd0f7e 0x44125872d14e2 0x43cc618800a8177 0x373c18a8e5f0abe))) (q (q (w 0x33640f0872916d2 0x2ec0c0414b8a86 0x128c73b8059116a 0x157c23884850a2a) (w 0x23940a581431736 0x82c072890d09e2 0x240c45f800f120a 0x37c04b86c5007a)) (q (w 0x28ec85688e48177 0x17f448681110ffa 0x3c4828c3f0832 0x240c45f80bb0446) (w 0x128205dc0df007a 0x157c23884850a2a 0x13c4472814b1736 0x39648180e5121a)))))))) (q (q (q (q (q (q (w 0x3c40728a0705cd 0x22fc2a180df0176 0x2ee04b803d1206 0x109c3e383d11399) (w 0x31744388a99083e 0x4410b85fd10b6 0x23e401e88bf1206 0x92426340df8176)) (q (w 0x154c2ac87430dea 0x4245068993127e 0x24140bb904c81cb 0x42400883f505fe) (w 0x219c0bb80e48223 0xf4c0848dff0e5a 0x23bc088890d1dc6 0x25c362803d0022))) (q (q (w 0x22fc05d88f91206 0x4240ec80df119e 0x22fc00880bb11f2 0x22e42bd403d9206) (w 0x2d14381870d0276 0x1a340f989dd17ae 0x1aac30f409787ea 0x40463a8d908177)) (q (w 0x172445a40df87aa 0x22fc8338b0f0bd6 0x11447c8b7b119e 0xf4477801f121a) (w 0x19fc71e8b0c81cb 0x1d0c37a845f120a 0x24fc2a985590f52 0x1cb40848a0d1326)))) (q (q (q (w 0xcec296865a8223 0x61402c8207116a 0x241a09dc231030e 0x18d42f58b890136) (w 0x160c20090931d32 0x1efc454813b0286 0x39447287290222 0x1e5446783bb0462)) (q (w 0x424485801116f6 0x1cb445f804511f2 0xf4477801f121a 0x3962c1907a8137) (w 0x44633c841b120d 0x241c64e854b0835 0x22fc4728c611e26 0xf400f890d1216))) (q (q (w 0x4ec2f590668277 0x7c48688bf11ca 0x18c625413b807a 0x31847a581108297) (w 0x31840d5813b1216 0x37a09dc03d1216 0x4ec04d40df829a 0x1cf47bf409b91de)) (q (w 0xb6416d8043019e 0x8e45e6845b1ffe 0x3b7a067c7830a62 0x7c48688e50696) (w 0x233c33f804511f2 0xcf46bf80eb0462 0x23bc04d852b0f06 0x32c4728413b807a))))) (q (q (q (q (w 0x5de005807b055e 0x41fc0b781150809 0x8c409d88a502ee 0xcf42958d7f01d6) (w 0x23bc04d8783003e 0x182c0534115807a 0x23443e8cc7084e 0x23a43a581a50112)) (q (w 0x1f640e781d3052e 0x1ef43e88a0d127e 0xf5408081810f7e 0x263c584413b8e5a) (w 0x4ea0d2c14d1652 0x39445a814300c6 0x3d54075868f0472 0x14ac3c186c50022))) (q (q (w 0x1804394864703fe 0x3cf448381a511ca 0x243408a804511f2 0xf445f88ef003e) (w 0x16443440eb8136 0x37e0ff80df034a 0x122c7c890831a0d 0x1143c18677120e)) (q (w 0x2394482801f0a56 0x243446780eb01be 0x23bc2958115003e 0xf402288f90136) (w 0x8c474b40df917e 0x26c3c180df01d7 0x22fa04dc03d11de 0x233c1e382a10272)))) (q (q (q (w 0x28206fc34b0136 0xcc25586550a5a 0xce03d847304ba 0x13c4fc871119ad) (w 0x26c3948b9b01ca 0x37c47240a1807a 0x4f401980a0822b 0x278a019c03d008a)) (q (w 0x412440c855708c2 0x1bd44af8a0d1326 0x207c301860b0de2 0x22741b78f39103a) (w 0x4408484191c12 0xf402288f9117e 0x26c46783c70542 0x45401989051216))) (q (q (w 0x1f8467685c68067 0x3fb2050c77d035e 0xcfc11d40d981b2 0x1df429588e10142) (w 0xf404d84330066 0x54264808e8067 0x10ec0e781d3074e 0xc7c188881f0faa)) (q (w 0x2244083886d16b6 0x24341e3890b1606 0x24341e38d60802b 0x26c46782a10066) (w 0x90c49840338022 0x207458681811f4a 0x204449a8a0d0f8a 0xd2c059814d1016)))))) (w 0x23e45f810911ca 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16913309909),(1,12953264180),(4,139103321989175),(7,1876181),(8,14429167669),(10,5111761459147508019758775530659860),(11,4611978782643293782045),(12,84121834545192),(13,9335137994715606556712),(14,124521868339641412000743429),(15,16980385985),(16,25636380731),(17,1711436583582212125),(18,1099002018432000153),(21,115758816629157297687625753),(23,124807321936022),(25,968359691992604712),(28,6896712539471997919559463507009556),(29,53330676514869),(30,123159731961909),(31,5132046384833003059626171292983349),(32,8892344071654615523481),(33,7674638256168252833927),(34,15101255893),(35,8892362054164602585128),(36,77682819070744941636558900),(38,945823066051981443245023961132),(39,1004388489011666997),(41,391848905400557597),(42,8486398590298805567528),(43,4990044759108075236537775745466503),(46,309512213530320781590292521013),(50,1475820599486753849348),(51,79723788034088),(53,14020088505352818434077),(55,9195020328),(56,100609676443681),(57,1085457679881642024),(58,77378373758836863948529704),(59,84121834528808),(61,9195003944),(62,84122371432488),(64,9731907624),(65,10268778536),(66,16175112405),(71,55011732985505741164314656),(72,72846082373759442292351016),(74,9335137992517187502295),(75,77380587593330982921969821),(76,1013422626637553797),(77,118207701057589),(79,14363033782),(80,1139543211977138352),(83,708130114515592900495888490500),(84,1139543211977130144),(86,8412152194057900466201),(88,4422080338314117699579800034803847),(89,1396151622304178201),(90,31132976094333447778410525),(91,8855468597906577956905),(92,77380144857962414540718253),(93,5760484135437038861799937078886417),(94,968374535937302681),(97,16108011561),(100,7047444454062500708488),(103,8892344059559316684945),(106,8449478081103512387636),(108,76472970819354333479076048),(109,47525620721578902731620967879788421134),(110,1860038327513047062),(111,968359691992621109),(112,562997786539687968),(113,3505286739756612698156),(114,1108009217821343894),(115,29319661151890547767713814),(117,1153045214094958749),(118,127008962437172),(121,118211795673140),(124,1441187619047546897),(125,10330568516987066195975),(126,436896998315434016),(127,279805582297411199889548951572),(129,871612556682206555180565241881),(131,37782326446710080351412253),(134,14295113831),(136,8855468597902551425065),(137,7933059324530891366535),(139,123622995624119417853706265),(141,84122639949876),(143,86321663205428),(145,117107988783156),(147,86321931657268),(149,84122639835188),(150,959350843269857414),(151,117108257234996),(152,86321663090740),(153,1860047125753815062),(154,117108525670452),(155,117107988668468),(156,2398346975799809409049),(158,954848893111279669),(159,9445872508951670333633),(160,76473450416678704055296052),(162,258645008276966265148193203677583817113632),(164,562997786539687965),(165,10330361342607443001361),(169,12618036868861837647879),(172,9003002017000365596820),(173,7121132345116880281685),(175,9445872497402972569652),(177,123710025162956),(178,959367336682528915),(180,217709678280780),(185,1040449721691324548),(186,963853893275656326),(187,8892344050210984476712),(190,15827743312241110491157),(191,1261030437330010129),(198,1085494518219137190),(214,8080543201829485658269),(215,1153060607929049303),(217,72846488364282292471103628),(218,76473782561670216291983521),(220,3467903368067434568561540783340409361973616662),(221,1004338454588530708),(224,91270472073256),(225,15385147543165006684189),(226,1153060608063275196),(227,27381194828),(228,1139543211977195740),(229,47834460594205),(232,609139345632443563240150581398),(234,138001326964788),(235,64985408188063150602887197),(237,62870636581021727692275848),(239,42041723984551961064462098283333427253),(242,1085473624209555496),(243,4888617853996583879200550381068329),(244,7932820611758059233320),(245,15435964500),(249,1139543212245393585),(250,100066028134497),(251,3800452653286959759407),(266,36876296074709370749034521),(272,37783101327068511701778476),(274,4169401060404111065105),(290,326707962682080857981078310484673688739860),(291,3579060199205053530137),(296,4612194981814492127285),(297,95118829191208),(299,15436783729),(300,90718635196456),(301,125905154768936),(302,125905155432488),(303,125905692565556),(304,125905155432500),(305,5192923329040751673371368807923752),(306,1026915284114505769),(307,1026911433608568873),(308,1026915284114505781),(311,240186059804080545189710766105),(313,9445872510599729627324),(314,378843807976196652474946740277),(315,2069045968050753350854671383977990),(316,100617059360808),(317,96218475716648),(318,127005338427432),(319,100616522227752),(320,127005875298344),(321,127004801294376),(323,968380033294082088),(324,4501428926438655303702),(326,819750800901324841),(327,1035927981531652137),(328,1035923583015108649),(330,2535578530158677665962289640218644),(331,11363757328498583478292),(332,28412966877248819520938009),(334,16108011733),(336,85772108046369),(338,1085493417432424500),(339,792724804889280552),(340,96768164659240),(341,1139543211977056444),(342,96768164429864),(343,96768030212136),(344,1139540462862303411),(345,220455974060076),(350,10268852361),(351,824246703276368008),(353,114859759342613973703311405),(354,16107872297),(355,9445602263833748299816),(357,1153054011194450085),(360,130303738839080),(361,37782510945686461541261367),(366,130302598029444),(370,1396146124343336982),(376,4612077878328575631380),(377,1139543212245393460),(380,1085498367181070512),(382,74357424376948135702872105),(383,1139543212245393596),(387,8892344059559652221088),(394,9076766473647396446358),(401,106114751782952),(402,97318524297256),(403,132503030849576),(404,477902587829124472164515381380),(407,106114751766568),(408,97318390079528),(409,132503634845736),(413,106114751537192),(414,132504104607784),(417,1153054011597119655),(418,982953711112097327789247799321),(424,68010010372108977739857972),(425,1396149973036507155),(426,19042574141505591390339090),(427,12282388532),(428,12550823988),(429,12013690932),(430,69823878667337788918505512),(432,7748474770410060284051),(433,9076757451601110794292),(435,990909028292042804),(436,1866130252360779871084523250941964),(437,1540284404982276118),(438,15680799877894595280944),(441,69823878766422481432911912),(442,103365100077108),(443,1098981675118133300),(444,1098981675118002228),(445,1098976176620339252),(446,9002857882567748780084),(447,1139543212245663908),(452,210562315640870),(454,1108009217821393103),(455,57733181580107307199561768),(456,104465886920854),(460,959370085729984564),(461,119861063303365),(464,8782590387157989985652941191872534),(465,959372835784204340),(466,167681563672652),(468,1531271707766267929),(471,1085494519158644788),(472,841870561786871402707760619572),(474,76171403532808471092543643),(475,114859316620751259287593005),(492,2324564503104732889116),(494,37478951172067865758367772),(495,124807187431476),(496,106115557081245),(497,188022595969046),(498,103916399468596),(499,139100906020916),(500,76473450434699700171153448),(501,106115557072948),(502,106115556941876),(503,9335137989766461972532),(504,633901773896676373164203671724),(505,9445872482560102498477),(507,103915527053364),(508,1139511322648936488),(509,139100905775156),(512,1108009218089869462),(513,604172774658065048909860995124),(516,4611978784842451255318),(517,4169419077552876199991),(519,6490650874821122007319212233850909),(522,175926222905361),(525,1080990919531618450),(532,436896998315573313),(534,519992851986641166471959576723),(536,436896998315261972),(538,7785350241959946649652),(539,9335137992517053243552),(542,53330676457501),(549,1139537709519003701),(551,990909030104014900),(556,77379554359468629979152541),(562,693271812246240726328182636550),(563,12987016787982039916561),(570,8302034753246612103313),(571,1031444175261311109),(572,9445872508401713111253),(577,846781817947993538733074399308),(585,999917328669024391),(586,120960574332980),(587,1040455773166428295),(588,8892253987565024190600),(589,596759038729724023150615117876),(591,1860053720004730927),(595,108864805740584),(599,1139543211977121952),(601,224306412503116),(603,391859900852183065),(607,4612194980716456976444),(614,596756620582851302725189484676),(615,1947341606001797778069067600855068),(616,1031427681042202664),(617,12986944728738264948768),(618,1153027619761135761),(620,7564052382712138514580),(622,53332153114649),(623,1135023664799686749),(629,1540278906820091926),(631,1040453574142926980),(632,563003283426680857),(635,819752450168766505),(636,8892362087703264919685),(637,1126319677870468418388936698452897155818659860),(648,77380587498732847335899188),(656,10551893428619433951249),(659,3137823),(665,8855446084306689687696),(668,9076667382909312073768),(671,1540282755445891091),(672,1040449725516685447),(678,4501428926437111578646),(685,4169401057656674099225),(689,120960574849172),(691,61964717119177838510112915),(692,968361891083616308),(693,1130537661654278292),(697,74355911599816155940028456),(698,29319919527919614054105110),(700,119696643086577026762129440),(702,122060220711062),(705,123709488226454),(709,118209782268051),(710,8322211925),(712,121508518396059),(713,9076807008792956420246),(714,9799016488),(716,1035927981732978729),(717,1080990919531618510),(728,1441187618577842201),(735,1098968479300739124),(737,1098981673440272436),(738,77380144799411771429888153),(740,8302034750494611742760),(742,586846449257846766231025156228),(744,125909182619801),(747,73751042726502088359551037),(751,1139543209829204020),(753,1139536613564719249),(754,10330469431197724491796),(755,3210116308882340356125),(756,77380550627775895078961308),(758,3579078225696647258134),(759,9076766458802043297844),(760,1031448572635545640),(761,1040449723704688772),(768,123709488226487),(771,15301746791),(776,130857387475110),(781,37389060891154044648517098564810506272),(782,8855477605102275928105),(783,703177750485909449380766842897),(789,968388278892953732),(796,1261055728781828116),(797,30226355606674611708010521),(800,218259904036963),(805,1108018014988288207),(807,824246703007891588),(808,1040455772025577512),(810,129757741613220),(812,115457027923128060794585132),(815,16106971177),(816,959370087005102132),(818,10201079841),(822,1026937276561793160),(824,9194242064),(825,72846082459334432886194312),(830,707149264204234897),(837,7933059321779763331124),(843,1108003719121936531),(845,76473007492139706985095220),(846,9335178530960543547549),(847,34155475169369098644045873),(858,762611867660054247989624250388),(863,1080995317578129614),(864,8523364126693675565190),(868,96768164569128),(869,91270472212520),(870,34155880939179279103795225),(872,76473782561672966346342588),(874,4612100385331395133472),(875,3468280653922062196768),(876,3468280652822214918176),(877,8892371099301170520241),(891,1927607717301207090),(907,9076766470898214682664),(910,990909027083927604),(912,16443547700),(913,16443416628),(920,1711436584052023349),(925,1085491220154163353),(926,16040190086),(930,37783433354932895636430868),(932,1711436585126035516),(936,1157564209300668468),(937,16980295892),(938,1085494518890553480),(939,9335183037310157906092),(940,1040449723704746024),(942,9076766475295254585384),(943,9335151509363181977757),(944,1031424930250530868),(946,7859159749997756579892),(947,824250550828695592),(949,1153060608667254972),(951,1540284404713701401),(955,9445872508951535780027),(960,436899745752342553),(966,250083535267882063511752671273),(967,170427993604121),(968,127008023117960),(969,218254266122244),(971,213858904293420),(972,222652312633348),(973,224851335888900),(974,959351393092788276),(975,11363649245956488470569),(976,15385147558008749203476),(978,9335137994716076277824),(979,3547445),(980,1711436585461653596),(983,127008492937429),(984,76473561164703735578198173),(985,968374535735943208),(986,96768029425688),(987,114362498097287),(988,9445872482559699771552),(989,14647975849153043628057),(992,3449113),(993,11363757335096324431892),(994,3514649),(995,3547417),(998,3318043),(999,3350811),(1000,3416349),(1001,69787005312669075269939830548326416401),(1002,3514653),(1003,3547421),(1004,3383583),(1006,3514655),(1007,3547423),(1008,1139543211977056432),(1009,1842018978516606982),(1011,2398355975300804935697),(1012,1098999269652897939),(1013,3547433),(1014,14020088513049668321325),(1016,217707194990636),(1017,1878068121400131634),(1018,222105241501740),(1019,114362498097192),(1021,5608373200042534019092),(1025,37782326446705681499455508),(1027,3579082729298287919126),(1028,34155954726156674057756704),(1030,3137847),(1031,1013410532009648168),(1033,3547447),(1034,15238051037009635106856),(1035,76171182081789450612244640),(1037,1153060604707446836),(1043,3547457),(1044,1040437629076996246),(1047,1391681011918348348),(1048,8301994206005082398760),(1049,118209782218905),(1051,85771571437601),(1052,33854018585810625662386222),(1053,217709342736460),(1054,3210026233041367990301),(1055,1085494518890045575),(1057,968380035038945433),(1058,1139534415078260870),(1060,2793793),(1061,7933059324528877953064),(1064,28413151353713248545480726),(1066,968378385771323432),(1067,3514711),(1070,139102919499972),(1071,16980549732),(1073,738665108968112167),(1078,1878069769794920477),(1079,130857386958888),(1081,113812608000135),(1082,3416421),(1083,85768417058869),(1087,549492487027613725),(1090,232759023736076107084845989908),(1092,8892362091552159506578),(1093,1860053722890649650),(1094,100615582834820),(1095,7859137218253643218984),(1097,15435866153),(1098,549486988798468121),(1099,67706930150789202828230696),(1101,959350843336859688),(1102,3468280652822080593940),(1106,1085473625350397992),(1107,712759),(1112,1013398437112283152),(1115,132506520756360),(1120,8892267488467496304775),(1122,15301664809),(1123,1080990919531618457),(1124,4612068860133533548573),(1125,141303418986620),(1126,959367336682528904),(1128,846760851511083048),(1129,9335151512112028197038),(1130,720660062952005672),(1131,8486322019207656554536),(1132,1031424929914322984),(1133,869289846979493928),(1134,1040432131048800296),(1136,77380587593328783898837152),(1137,91268592238629),(1140,1387177408666705940),(1142,968361891083747463),(1144,9445602263833681199277),(1152,9076883578784056729640),(1156,1139543209829449888),(1160,1441187618913443869),(1161,76473782525628764486344757),(1163,1107989974219931700),(1164,1819489987679600669),(1165,210015110283326),(1167,1540282755446382614),(1168,6383316631413488566420),(1169,210013029818430),(1170,633898146602645627224366620712),(1171,28412966809682178847457288),(1172,9445872508951535780004),(1173,3468379716619109343251),(1175,1013396238089912372),(1177,3383639),(1178,3383607),(1179,4612122919274463871008),(1181,968374534258720808),(1182,210015110307895),(1183,3416445),(1184,15385147560759206051860),(1185,37783433354953239219109920),(1186,37783433323428041827393568),(1187,1013396238089224232),(1188,1720442135448969278),(1189,7047507507757093814312),(1191,139102516387987),(1192,1720545488266518550),(1193,1544786353395785750),(1194,1540282755446104086),(1196,106113879121960),(1197,1396163717401862197),(1198,1531274456680013844),(1199,3383679),(1200,9445746381771072839720),(1201,4612109403525766094877),(1202,563000536795168828),(1203,122105677168612308198793248),(1204,84627943612266493228793864),(1205,9445818456957498105896),(1206,117112082309172),(1207,11363757328498918924313),(1208,720660063086346256),(1209,16442687540),(1210,1139534415212847257),(1211,990909030103982132),(1212,279805582186631672750512930848),(1213,227806659927586938473215590408),(1214,5497692746047784935509),(1215,1153054010859307228),(1216,9076879075184429351078),(1217,4501501003276764282912),(1219,2398355975300804952081),(1220,4501428928088392564768),(1221,37783433354930146722947097),(1222,7932847631706153353351),(1224,1040457422433624104),(1225,3416405),(1227,1098981675722113076),(1228,4058720597063177322528),(1229,3514721),(1230,29319919527907518755242016),(1231,4169401061503622692881),(1232,1031430428077113396),(1235,74357940935341591244529716),(1236,210015110414430),(1237,3449173),(1239,9076766462650870865972),(1240,68725315657781),(1241,1099002018432434381),(1242,210015110414398),(1244,1720442134173589559),(1245,1720443783441031223),(1246,117112150016204),(1247,11363757329598632009769),(1248,562997786539532305),(1249,4501500985682430394400),(1250,2629943),(1252,1720437186975481918),(1253,135802303709236),(1255,563003285104402461),(1256,1441187618577842208),(1257,1085494518218956945),(1258,12819284141),(1259,1085491219952836761),(1260,3468379745757778149401),(1261,84122639433780),(1264,16980549716),(1265,3320765255823988736044),(1266,16980549684),(1267,1098981673708707892),(1268,117110606028852),(1269,963870386554085509),(1270,118210855846020),(1271,564553856996624082707566469160),(1272,9445872513898734166068),(1273,945888952177100037259702812692),(1275,1139531666433941652),(1278,9445872513898733871156),(1280,139105066664108),(1281,968391031631585332),(1282,4612122918174146879520),(1284,13758939272),(1285,1085484621943218216),(1286,3416373),(1287,1153060607593439420),(1288,626471413245792530427524120740),(1289,9445872508949925167261),(1290,4612172453921891459101),(1292,945817323322278859434092871724),(1293,436896997979660308),(1294,138003139313814),(1295,1724914394565255200),(1297,9445818460257039810735),(1298,8412710707491702481032),(1299,3514709),(1300,4169401053807980822560),(1301,100065759912069),(1303,1013428127349784711),(1304,8301994186211859808392),(1305,210013231210558),(1306,9335137999664482885840),(1307,1139543212849668321),(1309,210013029646387),(1310,1139543211641413805),(1313,1139543211976663193),(1314,633901471333117019188083982540),(1315,8892402623948336406704),(1317,9445818456957900816520),(1320,1013431976714248337),(1322,125909249073204),(1324,1441187618040913952),(1325,1860038328989499414),(1328,703187724824897537175839735820),(1337,279804976653788186213557207060),(1339,1711436584387518493),(1342,169882935853116),(1343,208915598639164),(1344,106389641527148872808505361),(1345,106113140965521),(1346,563009333357953084),(1347,4612122919272450531357),(1348,1396151622304153638),(1350,74357129229057802105979026),(1351,87971467567237),(1352,9335083923479846879284),(1355,1153054011261837488),(1357,3449175),(1359,4612122918174616682528),(1361,563003283426656294),(1362,31133160660864922755940356),(1363,1711498158918287452),(1366,139100905914420),(1368,4612122919271846379549),(1369,1387141674270367780),(1370,9445818439364641030196),(1378,4612122915425703395350),(1379,1720437186572705854),(1380,13023815693936053395461),(1381,9076667379610174193814),(1382,1139511321575858228),(1383,12544222866021097578525),(1386,1139543211977121997),(1387,4612235510912603635741),(1390,1099002018432000147),(1391,1098999269652930694),(1392,37783433354935644885319712),(1393,1098998719897116820),(1395,1139543212245655728),(1396,37783433354946641343717405),(1397,15938549880221713530900),(1399,9445872513898264404125),(1400,15385147574503101579341),(1401,1445708812538994720),(1404,1031430430359216180),(1406,37783433354950489835978772),(1408,106115557081140),(1413,1098976177224319028),(1417,11363577191111229612061),(1419,8117414155484079988869),(1420,1878051627853185044),(1424,11437445230550092947481),(1425,292764214899187720),(1428,11363757346091440709661),(1429,33551012250551835888664620),(1435,4612068860133533679645),(1436,4612100385331260874784),(1437,563003285909766176),(1440,1396151622304055321),(1442,139103053660317),(1445,2292187137221279505121098638557206),(1446,8892109854234201129096),(1448,292760365736050696),(1452,1720563079982882838),(1453,15790975927630359339028),(1454,16980279383),(1456,1139527817807241369),(1458,68725986730013),(1459,14020088513050473963612),(1462,3210012724991399206932),(1465,4612068869480255070237),(1468,210014908899393),(1469,68725181423645),(1470,959354692097482888),(1472,7822122132367738052740),(1473,188022595969049),(1474,4612068869480053448724),(1476,1720442135448969310),(1477,1085494519158989007),(1479,12886466733),(1480,139103053717710),(1481,12987016787981905403921),(1483,1108003719121903763),(1484,118210789040275),(1485,118209782145156),(1486,9445746381770133455005),(1488,9002857885315655319604),(1489,12819341489),(1491,4095641104608263618604),(1493,1396163717603188789),(1494,91819959591047),(1495,139105066983630),(1496,210015110225975),(1499,9445818456958974943392),(1500,9445746396066401747101),(1501,708130115032182807599855616017),(1502,959372834039341206),(1505,117111142907997),(1506,175934544551961),(1507,1139543209829392544),(1508,1040435979809603759),(1511,562997787881881622),(1512,103363288014900),(1513,1085494518957596855),(1516,123709689479301),(1519,124807187562548),(1520,124805576818740),(1522,968391031027605556),(1523,1153054011731746992),(1524,1035927981531652233),(1526,16175022289),(1528,1040432131183157383),(1530,74357940782199408342237236),(1531,563000536795193404),(1533,1085491218207924381),(1534,1108016912255041711),(1535,1107986125392363572),(1536,9335183005420361007156),(1537,86321663098932),(1538,3579082729298489434137),(1539,117659959222405),(1540,34155954825241364089143328),(1543,26296534901074886106783761),(1544,9445818456957498040431),(1545,562997787680579609),(1549,139101174472878),(1550,15435964457),(1551,9076883578784258318534),(1552,959350842464444468),(1554,210015110225985),(1555,210015110225982),(1558,33249039122131600122552345),(1560,968374535534575763),(1561,122060220711091),(1563,4888575750733743588902649498927136),(1564,1098981675117879348),(1567,68725986828341),(1569,3579051193653321211926),(1571,77380587606836832189685934),(1574,1837530776884428881),(1577,1720545488266518553),(1578,11806425149670160670752),(1579,193521630584849),(1580,9002853371271070253108),(1581,1724912745834553363),(1582,3579091735398031007769),(1583,436899197338763296),(1584,15301746729),(1588,29319919527918514005606420),(1589,123708212650120),(1590,6247586343998958740120056403238932),(1592,9482729959504903151766),(1593,1139527817807241268),(1595,210014103674935),(1600,240188478356696049248083615769),(1601,1720545485649223727),(1602,7674638256169058181253),(1603,12987016787981436035104),(1607,3137817),(1609,1589822349669490710),(1610,240188780772685948737334542358),(1611,1711436585461653564),(1612,210014908588079),(1613,4132476041012858945552),(1614,127008492937426),(1615,1139516820878950452),(1618,210013029621815),(1619,227059285286977),(1620,134698496589876),(1621,47525620721578902731620967879788380178),(1622,130857387704535),(1623,990910129816969268),(1624,108312969494662),(1628,1787975784867209222),(1630,9445872508950931685428),(1631,1720442134375030846),(1632,210014103363639),(1634,12987070831177568526368),(1635,33853944789827131569438764),(1638,436896997979987990),(1640,208919893876828),(1641,12986944723789791100945),(1643,999917328870596740),(1646,36875705778900111823470621),(1648,14967029965),(1654,119861197504711),(1655,9335137974922383663249),(1656,118211795263540),(1657,37783433323410446352719904),(1659,127007552839815),(1660,118211459817607),(1662,1026937276561686660),(1663,132504439890055),(1665,122609439654024),(1666,13960265861),(1667,1026937277233332422),(1668,60479649620016),(1669,255035295425001063863829135382),(1671,29319919527918515347783700),(1673,122060220588167),(1674,1040453574142902404),(1677,959364588843016244),(1678,132503634845841),(1679,1396151622304153622),(1680,1396151622304153625),(1681,10551960984264655446030),(1683,11806208974138261053457),(1685,4612194981814492168217),(1686,37783433354953239218593817),(1687,515044718053547161499015979150),(1689,106389051217826614702506001),(1690,999917328870596761),(1693,11806425149670160539665),(1694,720662262310944901),(1695,114362363879569),(1702,29319919527919614859411478),(1703,14056855885013754445856),(1704,1040435979809603719),(1705,1040453574143418566),(1706,703177750449056501326776868884),(1710,66796730625444760787353622),(1712,563000535318757408),(1713,309514329740872988338164072470),(1714,824242854381551748),(1716,139098758209588),(1717,8117553797861739757620),(1720,1099008066954502308),(1721,1108003720128938134),(1722,139102516387892),(1727,1153054011597529264),(1728,47834460299289),(1729,1031422181739896884),(1730,1040449725718257799),(1731,563003284097843229),(1732,4612122917624860639254),(1733,549490835948273696),(1737,1098999269653364869),(1738,562996687028019229),(1739,4612122897829960302614),(1740,9002898420460879396916),(1742,10330613566177009647636),(1743,12544222866020157857817),(1749,1013431976714281105),(1750,4612068860134003310621),(1751,1013428127953821748),(1753,130857387729111),(1755,11363577188362450542621),(1758,77380587606848379209236637),(1761,1724926490199908405),(1763,62871263855893024783581320),(1765,127007485730952),(1767,1108003719927685270),(1769,36875853429412795251048468),(1770,968387732492722311),(1771,1842001386330562566),(1775,4612194980716926959671),(1776,15385134050509878386741),(1777,170427993727001),(1778,563000535318528029),(1781,122060220342407),(1782,28412044404934395033763862),(1785,37782510945686460199002141),(1786,139102651064525),(1787,12987016787982039588881),(1788,1139528917520195737),(1789,139101174472756),(1791,193520556802073),(1793,138003609215111),(1794,255041339906525182220868722709),(1795,1031448024155627655),(1796,175926223011865),(1797,1441187618913443865),(1799,968358592548855860),(1801,1013428127551135879),(1802,120960574447668),(1804,8117288054694580748349),(1813,127008022667411),(1815,1396198901773951026),(1820,11806425149669824995345),(1823,127007553347720),(1825,1004416529646256264),(1826,1040455223410737285),(1828,990910129816936500),(1830,176477455261751),(1831,131407076245681),(1832,132506252247176),(1836,100616052613255),(1837,609136323133138821465012076679),(1839,123160269398222),(1840,72846267165503337654329397),(1842,9076879075184429613254),(1843,959367336950964276),(1844,108312164221061),(1846,15034212557),(1847,1040449725516931225),(1849,15385134050510213914643),(1850,9445872508950931791924),(1853,141304224686144),(1854,131957436039345),(1857,1040435979809603750),(1858,1076486769141743812),(1859,125359158239381),(1861,3320765255824324354092),(1862,4612172460519766794272),(1863,47834460512309),(1864,4612181467719021535264),(1865,9335137998564367016093),(1867,1153045214094688413),(1868,15101280465),(1869,15237433991081979469849),(1870,8523409190181364228249),(1872,1040432131183263807),(1874,4612235510914549817373),(1876,117108257243269),(1882,1265563176700141590),(1883,132506251755591),(1886,495441593105834006),(1888,1720443784515035223),(1890,227057540513847),(1893,10330415394599534272529),(1897,1035945576334688389),(1898,131957302001805),(1901,122060220457095),(1902,11806479192864682352657),(1906,9445818463007295275182),(1908,1085491220019945617),(1910,1139543210634780829),(1911,1013406683718885509),(1912,80273543823400),(1913,1098995421160874117),(1915,1153060607123234868),(1917,11363649242107861958661),(1919,1153060607525888052),(1920,75566940623003356736667826),(1922,1153045213960446097),(1923,131957436063921),(1924,9445872508950931677236),(1926,1085491219550183581),(1927,954848892909838389),(1928,121510330744989),(1931,1013416029299310728),(1932,122060220211335),(1933,14362091615),(1936,127008694296791),(1940,3505273228957730586668),(1941,1022438075987951764),(1942,1261043633482833928),(1943,1585320401457225760),(1944,1085494518890553540),(1947,86321931657350),(1949,123323420545420914286247968),(1950,1085494519159070935),(1951,37480131907821365780660252),(1952,98417364869254),(1953,562996687027830813),(1956,9445818456959310045329),(1957,122060220588179),(1958,1445707161794961430),(1961,11363649243207575085076),(1967,1393962648821977010319052302240559755948138518),(1970,1400655222267109405),(1973,120960574496901),(1975,11437373172956055117849),(1976,193520556703769),(1977,188022327492633),(1978,87971199082632),(1979,11437445230550093045801),(1980,1720443784716410942),(1981,563003285574426649),(1984,8892344070555909496992),(1989,11806353092075787198481),(1992,127008023117957),(1994,10134659209),(1996,968391028141875336),(1997,7933050311282242281606),(1998,5903665252851260653702),(1999,7932996254342885589137),(2002,175926222913561),(2008,11437445242095434915881),(2009,968378385771577497),(2010,135802303840308),(2012,4058720593213074628633),(2014,4612122915424361177113),(2015,983009019209883096316450643986),(2018,945823066051981443245023903788),(2020,210015110283311),(2022,123709890928846),(2023,138554371768461),(2025,1720443784716410974),(2026,562997786539687961),(2027,222105711403052),(2029,11806425149670294814737),(2031,6490611260739975555614857920610321),(2033,118207768879236),(2034,10330568516986596392967),(2035,14094852772111974023247),(2037,77380550699842285277380719),(2038,1026942225304125638),(2039,139103322218702),(2040,93091014645392451370721300),(2041,14020088513049668362285),(2042,123709353599109),(2044,1139511321576022068),(2045,15435964517),(2046,1265564827444174880),(2047,106115691372716),(2048,9076667379610442629270),(2050,9076694401206528942132),(2051,8265082702908995412124),(2054,1720443783642538031),(2056,1139543212245418148),(2057,6937193223492272282651786396491858),(2058,633901471333108000992504938695),(2062,67076719607873),(2063,6491064347700458010627545504096278),(2064,8892344059559316553780),(2066,15532775520806256164884),(2071,1878099459092267090),(2075,1261055727976554521),(2079,63473172402020505893931246749171007532),(2087,93091900251237576014536729),(2088,1035932929870848134),(2089,3579082728198776291348),(2090,85772108210197),(2093,1013422629388877957),(2096,37782510954693660795650068),(2097,222660030251014),(2098,132506654990502),(2099,563001634159239193),(2100,118208238657588),(2104,1135037413527888044),(2106,77380144848943670346776751),(2108,104465886683271),(2110,79171347030041),(2114,58488547073515932024524565088693387292),(2115,37783433354950489970221076),(2117,562997786539630617),(2118,37782363340203724858834988),(2119,68916594074382001775902852),(2121,123709890871453),(2124,562997787881906201),(2126,132506520756388),(2127,53331683106841),(2129,127004733988935),(2131,11806425167262682431505),(2133,1842040971433844782),(2136,1040437629077045423),(2139,12987016787981905371153),(2141,1085494518219399334),(2142,1040449725516931204),(2143,37782068178760806374227988),(2147,33248928320056223494045713),(2148,1135037413527748797),(2150,1724947384343765052),(2151,4612194981816908365884),(2153,9335137994716412084388),(2155,139102516387973),(2159,117111746961561),(2161,4612100385330925314080),(2162,1040449725718012039),(2163,37782068079683264107937804),(2165,71335072956955161271705745),(2169,990909026547179654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695236 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1954411850506d9 0x11cc12e843f0956 0x22d4005831f00f6 0x186c6d58d131e96) (w 0x1afc6d989070d52 0x1064332808f0c02 0x176c02288f91216 0x45604d803d0066)) (q (w 0xf4022808f11f1 0x122c722408f8136 0x2c33a89070277 0x18420d2cd131e96) (w 0x1aa4483848b0502 0x23c0d2861b0d4e 0x199420c8115120a 0x242c019803d0136))) (q (q (w 0x8bc3c38e96811f 0x1e8440f8d3b116a 0x242c047890d0792 0x42404d84330022) (w 0x22fc01e804511f2 0x176c1f4408f8066 0xce0478033007a 0x29fc45188271c11)) (q (w 0xcc047c90d0792 0xce45f809b0022 0x73c0cf8c310221 0x3154472881f0fa2) (w 0xf1c09e803301be 0x42446782a11216 0x22fc01e804511f2 0x241206fc0110136)))) (q (q (q (w 0x22fc48580df0d9a 0x37e04d88cf0066 0x2d4361860111c9 0x3cf451a890705f6) (w 0x11447c809b15ce 0x37c29588cf0066 0x2cc45f40b5807a 0x13c0e440b38136)) (q (w 0x2cc47286011fde 0x24147f887ff126a 0x11447c8109016a 0x233c01988bf007a) (w 0x3582027c0df0136 0x233c1e382a10022 0x13e027890d0136 0x378c4728601016d))) (q (q (w 0xf47d2881d126a 0x26c485831b117e 0xcc4858c610066 0x26c2ed81de8067) (w 0x13c019804511f2 0x22fc04d808f007a 0x3bcc00540338022 0x150c4258f99007b)) (q (w 0x13e04188f913c2 0x6640178f410cad 0x1ca40b6839508be 0x1bbc47288550aae) (w 0x27245c48c77080e 0x1c644c889070d52 0x264c04185fd009e 0x23e432895f10ce))))) (q (q (q (q (w 0x239422f842513e5 0x241c2458373094e 0x257c04789050cea 0x188c43388651326) (w 0xcc2fe804f0022 0x6740138fe2811f 0x8cc19d8a8301a6 0x20c282850f116a)) (q (w 0x13c087808f004f 0x240c48588cf040a 0x30c047c03311de 0x2ce30e890a8137) (w 0x23e019809b011e 0xcc4778027139d 0x241c33c80279216 0xca04dc90b119e))) (q (q (w 0x243404d80270166 0x10f448188cf011e 0x31b2013c8cf1206 0x2414506869908ee) (w 0x8642208a73103e 0x11d437f8711116a 0x6ec7f78d3509de 0x12ec485831b078e)) (q (w 0xcc0b684011d3a 0x11447c810f0e52 0x23c1018014811f 0x4402288f9021e) (w 0x1e9c59488e4802b 0x243401188a31066 0xcc4778975046e 0x2442047c04511f2)))) (q (q (q (w 0x23e45898a0d103e 0x9c04783c7008a 0x180c4bc409b919e 0x7f418f82450832) (w 0x3fbc23a8635116a 0xf1c019890b0376 0x10644a440b3897a 0x2d6396889912be)) (q (w 0x242c059890d0046 0x11447c8907021e 0x39428f8583011e 0x2ce394803302da) (w 0x239405980150eb1 0xcc013808f0136 0xb41944015919e 0x11740c982a71836))) (q (q (w 0x8cc03e87b91212 0xa40644027867a 0x11747f182a71836 0x1f401387b91212) (w 0x5a013c33d0466 0x3fbc01f40178406 0xb65bd890c8053 0x3c3c3fa82e10525)) (q (w 0x55c0d181990f32 0x2eec0e7814302ba 0x23404487d90faa 0xda43ff88050116) (w 0x414201fc34b06e2 0xbfc22a8269000a 0x43c45a803f0776 0x13c01383f30a9e)))))) (q (q (q (q (q (w 0x1094543890d0efe 0x90c156801111ca 0x81400a833d055e 0xcc04185fd119e) (w 0x56c46582ca804f 0x9e40cc88f91596 0x9c0b687290eba 0x5419e82ad055e)) (q (w 0x9e47780330106 0x5401fc0851189 0x24d42128f76809f 0xbfc1dd8db70ffe) (w 0x13c47c8677120a 0x241c4778015119e 0x13e481802711ca 0x1e9c0428db711f1))) (q (q (w 0x29dc33b88a3120a 0x2394027890d07aa 0x9c4838015119e 0xbf4005404f9206) (w 0x1ca40b681131d52 0x110c1a18fb28113 0x7cc34682ff1dca 0x544628bc70efe)) (q (w 0x240c013804f120e 0x2432046c03311de 0x23e4087808d052a 0x2a0c45a821b0112) (w 0x233c008804f02da 0x241c01980150d8a 0x21dc481802711de 0xa0c36040279206)))) (q (q (q (w 0xcf404182af055a 0x150c38d803c809f 0x164a01ece2b21ca 0xe1413581432176) (w 0x3d4c3ff89350706 0x23e409f810f120a 0x2a1c486877f007a 0x233c472834b084a)) (q (w 0x240c24585fd0e4a 0x5401388ef009e 0x744737403d8066 0x13e245872502da) (w 0x233c027843d0079 0xcc00a80271206 0x25ac73088c4804f 0x275c3c18bb70976))) (q (q (w 0x9c0198015046e 0xa400a403d920e 0x233c01981d70b06 0xa6013804511f2) (w 0x20c728845f020d 0x233c01980150022 0x2434013804511f2 0x398448240898052)) (q (w 0x1ca40448ff101ca 0x5c45188e50f4e 0x75c014890d14fe 0x4401e88ef078e) (w 0x233c08780150066 0x5e013804511f2 0x38ac41f8f910015 0x54013852b002e))))) (q (q (q (q (w 0xcc14380158066 0x242c33c801791de 0x37e413a88f8804f 0x1ecc4728251121a) (w 0x9c33c80150066 0x9e483890b1206 0x24343bf80971189 0x2a8c00b801511de)) (q (w 0x9c41a580271206 0x54477884311ca 0xa64838033002e 0x1c6401ec68d0ebd) (w 0x27b43fb8cfd17da 0x37e40418119024a 0x145424287f68113 0x5740ab8792811b))) (q (q (w 0x20742868fde811f 0x84464980dd0c46 0xf204bc5fd0826 0x27ca01ec90510be) (w 0x1ffc402895f144e 0x32e401e8efb08c6 0x161c04b815d011e 0xeec2fe84130696)) (q (w 0x243401d83bd078a 0x1c0c368408f987e 0xccc2bf86e70df2 0x136400581a90a96) (w 0x12ac3498deb08da 0x23c5f684bb0c26 0x2394008867d116a 0xeec0448df911f2)))) (q (q (q (w 0x24340468b450076 0x20c00a87b3187e 0x3f7a044c9030066 0x22bc45a850d1466) (w 0xe8458b8623103a 0x50c7f18c9301ba 0x24343f88b450112 0x7dc1dd83c5077a)) (q (w 0x104c2fe803b187e 0x23941a581b70022 0x240c00a87b30422 0x27b2044c033011a) (w 0x89c7ba84a9151e 0x3e2c45a807f0a5e 0x9c45448935103a 0x23e01980150696))) (q (q (w 0x25e28a84850951 0x266c5198d331431 0x207441286af12be 0x84418c80f91a12) (w 0x164a04dc4190bfa 0x22d403f8f9f012e 0xec1e283bd0136 0x23c472816d0e52)) (q (w 0xcc48180150022 0xa448380270112 0xf2453e87c2804f 0x384c8498437121a) (w 0x440ca80f11e6e 0xa601980150456 0xa2044c5db086d 0x22d403e80911fc6))))))) (q (q (q (q (q (q (w 0x239400890e3041a 0x2244868017017a 0xa600a80330456 0x23bc00b80410cbd) (w 0xcc00a8027120e 0x27b45048a2e8083 0x34f40cb81191e6e 0x54013822b0106)) (q (w 0x8347ed407d8066 0x58c40e8a51116a 0x3f8c68f8099126a 0x1e1c2ed807d0286) (w 0xd2c11584331d2e 0x9c40788e50822 0x242c0208033002a 0x30c014c0270052))) (q (q (w 0x160c5478fe280fb 0xa403e81e72126 0xcc013822b0082 0x17f464a4027802a) (w 0x55c8318cfc8053 0xa44b38df902ba 0x30fc01d8211121a 0x141400a80110bfa)) (q (w 0x9c24580330952 0x3c8474c40418826 0x12a447280411206 0x20c4c88759002e) (w 0x242c013848b0066 0x242c30e8026802f 0x32b200bc0170066 0x173c74981c50da6)))) (q (q (q (w 0x3bb409f8d0717da 0x122c6fc877f07ea 0x204c71785928083 0x24f413588af20ca) (w 0x109424587251546 0x307c28a8d0680fb 0x14147c84089896a 0x164c0a18fe30052)) (q (w 0x10447782110112 0x109403e890d1bf2 0x4402788e50696 0x5c2458725002a) (w 0x464818033004e 0x3c8441f8bd90015 0x38ac24580170022 0x2582008c033004e))) (q (q (w 0x31aa00ac23100ea 0x2fa415740178102 0x20bc4b740278552 0x84c0c1402987aa) (w 0x112c12b87528067 0x4447f8041921a 0x23fc2ad81ea809f 0x37dc33840758022)) (q (w 0x17d440a835d10ca 0x23fc2ad88f9001e 0x13c4472407d8022 0x242c03a807d011f) (w 0x22ac54d8f7280eb 0x24629b86091fa6 0x447c801111fe 0x374a04bc6070e7e))))) (q (q (q (q (w 0x1cb41a5863b00ba 0x214a02ec5370212 0x120c2158bc9205e 0xa0439386091302) (w 0x20ec320805d11ca 0x241c32186470e5a 0x1cfc00088f90a6e 0x239202ec01111fe)) (q (w 0x15bc0aa847d0ca2 0x26a44558a9b09d6 0x16dc02e86ab0c0a 0x432188f90a6e) (w 0x242c39f801111fe 0x50c019405d920e 0xd741cb80590ce2 0x228c14087270f8e))) (q (q (w 0x262c64b834911ca 0x1cb408083d50052 0x1942014c9050d02 0x2b7c2b186fd093a) (w 0x23941ae806f21e6 0x23fc47c860920ce 0xce467859d0022 0x3a2c7b7880d1369)) (q (w 0x1d141e183d30442 0x26e2db81090e5a 0x5d407489210551 0x3a0c1cb8fff0892) (w 0x1ec778835f00de 0xa0400a872706ba 0xca00ac2310022 0x1a0400888ff0136)))) (q (q (q (w 0x133a019c90b120a 0x24fc54d83b7123e 0x22ac211841d0f4e 0x26a414488af1152) (w 0xcc25686ab0c0a 0x233c00a88e502aa 0x23fc02e89050052 0x241c481872d0022)) (q (w 0x13c4778075012e 0x2392019c8bf1216 0x23e4007801520ce 0x16a42ff85a5119e) (w 0x240c04b89070066 0x22fc00888ff00ea 0xce485804f11de 0x176008860911fd))) (q (q (w 0x23a414b8fc92119 0x216442b87a7115a 0x42432e805d0906 0x16dc00888ff0a6e) (w 0x1cfc00088f90b4a 0x2a6c393901280eb 0x26a414c88ab11ca 0x1d427186ab0c0a)) (q (w 0x432188f90a6e 0x242c39f801111fe 0x13c01980c318c2 0x23fa019c90b117e) (w 0x13c45f80112116 0x242a019c90b0066 0x10600888ff0082 0x13e47c810912b9)))))) (q (q (q (q (q (w 0x10741268f2920cd 0x23fc24f8f6f1566 0x4482872d0022 0x1f448140758e7e) (w 0x1d44728015802a 0x226445f8029119e 0x2d9c45187a71026 0x1cb439f8001120a)) (q (w 0x1cfc00089050cf6 0x5600a88be80eb 0x233c6f188e518c2 0x228c409807507aa) (w 0x22fc000890516ce 0x1e6a03ac72d0e7e 0xa047f2829f00c2 0x1c9c1a783651302))) (q (q (w 0x190417588e51116 0x40fc6f182e11932 0x1d1c4f1883b0966 0x22843218fe70e62) (w 0x1f1c3f5893312be 0x211c51389051026 0x154c3408685109e 0x23e4084853715fa)) (q (w 0x4447f88bf00ea 0x104396890b0066 0x18248334075920e 0xa4467801511ca) (w 0x242c45f801111fe 0x19ec020873f0002 0x1cfc00089051216 0x5647789070082)))) (q (q (q (w 0x5447c8109210d 0x4447f80750d06 0x1cb44858033117e 0x2e0a00ac8ef0082) (w 0x23fc44c80299266 0x44828b670022 0x211a03ac72d0e7e 0x23e408485530052)) (q (w 0x22fc00a853d00ea 0x104019801111fe 0x43402740159216 0x4447f889f1356) (w 0x404888f88053 0x22fc01487a9120a 0xcc02080150e7e 0x6485801111fe))) (q (q (w 0x10400083c917ed 0x600888ff0066 0xab200ac6fb0ad5 0x22d414086710676) (w 0xce0d682ba8053 0x35fc1a08ecb1169 0x2854427867f0f8e 0x243400087830752)) (q (w 0x4447f8537003e 0x288c22c4041917e 0xb1c6de404f8f06 0x278473d83f50bc2) (w 0x243404788be80eb 0x229c47f407d8896 0x1d4131408f8022 0x24342c687531cf6))))) (q (q (q (q (w 0x286203ac8ef11fe 0x11fc1b8802107a6 0x17dc7978aa5049e 0x2a94082801111fe) (w 0x25545c1853f1e5e 0x24cc4af88710ede 0x1efc3de87c7141a 0x17dc45f820b029e)) (q (w 0x239403a88ff120e 0x440008619011e 0x2ac44674097920a 0x23fc2fb88bf0416) (w 0x4008861900ea 0x8b416a8b4c8137 0x17c15788b504d2 0x34082818300b2))) (q (q (w 0x1bbc04d8945154a 0x1dbc5c1853f0ae2 0x17dc45f820b029e 0x23bc47f8907067a) (w 0x186404788e500ea 0x21404b89050022 0xf4c3f6400d8002 0x1cb47608021174e)) (q (w 0x21944568d891e5e 0x214c4998857127e 0x53c0428905001a 0x241c2fb88bf0416) (w 0x23c472807511fe 0x3600880010c32 0x3447c810920c1 0x404788e500ea)))) (q (q (q (w 0x17dc45f8619029e 0x1f4006c01111fe 0x7b2010c01111fe 0xf847ff80e905aa) (w 0x3a0c1cb81211e22 0xd7c47c88cf2162 0x1ec77880fd16ca 0xa0446e90650552)) (q (w 0x112c48680210e4e 0x23bc000833d001a 0x22fc105801111fe 0x276401f88f8801b) (w 0x22fc1058001120e 0x3400888ff0bee 0x4447f807d0043 0x4cc806883880eb))) (q (q (w 0x1ee3de8ffd12be 0x3f3c37386b90065 0x138c06984bb0126 0x14bc1a0822d0932) (w 0x45c02c88b50966 0x251403d818902fe 0x23e44678085120a 0x1cb407e8b651b12)) (q (w 0x1974225890d00ea 0x82c2fb800d0042 0x53c47780010d8a 0x3645f801111fe) (w 0x13c37686911ffd 0x14dc57440218f06 0x60c647877a8067 0xb4422a8059080e)))))))) (q (q (q (q (q (q (q (w 0x3a1423486a52192 0x182401988f9010a 0x7c486814f0e5a 0x35fc33f801111fe) (w 0x1e0c29586eb0d4e 0x233c0ff8101067a 0x23c472800117f6 0x22fc006890311de)) (q (w 0x283482789048067 0x40dc47c87bf010a 0x22fc00888ff0082 0x240c00f890d0002) (w 0x10601988ef001a 0x22b414b88e91f89 0x169442c88570f4e 0x18244288f730b6e))) (q (q (w 0x42429b814f0e5a 0x1044678f0d11f2 0x4447f89070066 0x7c4868001117e) (w 0xce477800d1206 0x4040ff83d51109 0x3f3c3394041829e 0x61c6bf802100b2)) (q (w 0x216445a87c70682 0x276448f88e5040e 0x3c3447c81091d1e 0xcc3048041119e) (w 0x4447f814f0a56 0x24340008783117e 0x23bc0068903003e 0x8627f8fcc801b)))) (q (q (q (w 0xce3a985d30391 0x341e3805d1139 0x10645f88cf0202 0x3ff479f893307c5) (w 0x106431c88070f7a 0x88c2c6814f1436 0x3f5c35890c6809f 0x17c3c987990fe2)) (q (w 0x1040db804e80eb 0x22fc006801111fe 0x39cc03a8180809f 0x2de445788a90f8e) (w 0xf141de87690e56 0xd40a7889d0776 0x3c1400588b50412 0x240c3be8ff515ba))) (q (q (w 0x214482863f009e 0x1d4c4f085e1120e 0x23fc486858d0896 0x22fc00680010022) (w 0x1743fd804100ba 0x1a3c875404f801a 0x375c1b58f3a80f7 0x3ff4240893310e2)) (q (w 0x62449387bd0f8e 0x10ec6938fd680fb 0x16e02d8074812f 0xdc42c87df03f5) (w 0xef402d806502a6 0x106401d807d078a 0x112c4838677029e 0x241407a810500ba))))) (q (q (q (q (w 0x13c08488f9010a 0x88c00888ff0002 0x243201bc00d117e 0x3401b8075a116) (w 0xde45f801111fe 0x1f6439987351955 0x53c20c881d1312 0x22d41dd87c9012e)) (q (w 0x3c143b487930f32 0x2784422877d006a 0x175400a81b711fe 0x240c332807511f2) (w 0x400888ff006e 0x3c4020805d001a 0x13c08480f5020a 0x3dd40bc4001917e))) (q (q (w 0x14141198a8319ee 0x219462b8625116a 0x23fc2fa825714b6 0x1d4c04184250702) (w 0x428c2bb400d921a 0xe2c491877904d6 0xde49a893312be 0x1144191844d188d)) (q (w 0x6d408e80148083 0x9a416b82830016 0x3dac02087b5055a 0x233c45a8a810b3a) (w 0x27840bd82290466 0x20c3a9800f0b1a 0x4477890d0bea 0xdc2020c01111fe)))) (q (q (q (w 0x2c078828311c6 0x1047ba819d13d6 0x242c01b87ff10ca 0xd2c1c088ff0bea) (w 0x40088083084a 0x24343a9890b04ae 0xd7412b40378022 0x20c01b804191ca)) (q (w 0x3c000890b11de 0xde008890d0ea6 0x4448682c50ea5 0x15a01bc037009f) (w 0x2fc4247828b0e26 0x3594446811d0016 0x226a02bc7271ed6 0x1761f98269180e))) (q (q (w 0x237476982cb04d1 0x39ec04182af00ba 0x23bc00d8001067a 0x254200dc0110ea6) (w 0x1e7c3ff893512be 0x443a98085120a 0x4401f875280bb 0x145471f403f920e)) (q (w 0x28f203ac0571722 0x151c07782b70b22 0x63c005882906be 0x1d403c806d0322) (w 0x2f1c6778229007e 0x23fc2fa805d11ca 0x6c00887530002 0xde477890d006e)))))) (q (q (q (q (q (w 0x353a02ec32f0575 0x22d42da806b0a1e 0x7f41148233119e 0x32c45a407d8002) (w 0x188c54080870a0a 0x22843eb899b14c2 0x16d4102806b1146 0x4a40bc88cf0096)) (q (w 0x23340cd8f7501e2 0x1a042fb807d033a 0x23fc000800f120a 0x256445a406b8022) (w 0x200c43382431726 0x23e42d6810f1282 0x1f6000808300d6 0x233a043cb65119d))) (q (q (w 0x3c6a04bc8f9177a 0x22345de409b8022 0x23944678229151e 0x2b144538b6511f2) (w 0xdc000801111fe 0xd7414e403791de 0x58400588e5114a 0x3c7548199023a)) (q (w 0x4447f890d0ea6 0x2ce00080830286 0x233c114897d0325 0x23fc035807d11f2) (w 0x404181430022 0x8a47ce406b8166 0x2394452808700fb 0x2cc035890b02c2)))) (q (q (q (w 0x400888ff0106 0x1ae01b814311de 0xda043c7e90015 0x2de00888ff02c2) (w 0x25e2d685b5012d 0x23e44678537159d 0x2c03c8ea900fa 0x1c9c145839506be)) (q (w 0x2e2420389070722 0x227c4af89ab1236 0x239404b87471132 0x242c027872d016e) (w 0xdc0a188ef0002 0x4447f85f500d6 0xe441428086809f 0x1e651e88d31ffe))) (q (q (w 0x3ffc22186950365 0x19dc5e9890680fb 0x177404e807d005e 0x23945e380791722) (w 0x2ef4482826702c2 0x27840078ea91506 0x4486858d0ea6 0x1e600888ff0286)) (q (w 0x2a0c5de8837153d 0x23fc0008143012e 0x7c407e407d8022 0x257c48d807d11f2) (w 0x1cb404b87471132 0x23fc2fa804f00f2 0x50c47780010022 0x114a01bc06b006e))))) (q (q (q (q (w 0x13e1a080931ffe 0x24343a9800f0081 0x23bc00080830022 0x22d4107800c8083) (w 0x23bc00080b30022 0x27ba006c90b0082 0x114c0bc89d500a2 0xcec54189eb1eea)) (q (w 0x1041c0800d0466 0xdc1dd88ef0106 0x1d4c00780011216 0x242c6308011121a) (w 0x444868753001e 0x167409481ee801b 0x266c269862311f2 0x83c48d82cf115a))) (q (q (w 0x22d42038fff0a1e 0x239440b84d508ae 0xeec30c87851362 0x26c00888ff1216) (w 0xf5446782290e7e 0x44778037001a 0x6e486801b001b 0x109410281b90709)) (q (w 0x243417f890502c2 0x3447780370776 0xd2c00888ff0bea 0x5457740418036) (w 0xba035c5e10252 0x1d43258447031e 0x33bc01f8727152e 0x9cc02088e5178e)))) (q (q (q (w 0x6c4f080370776 0x23fc2c6806b119e 0x443a9800d1cf6 0x6e00088ef121a) (w 0x23fc2128dc31279 0x2332017c01b0022 0x34a01fc165057a 0x1fc2978341009e)) (q (w 0x23e407e820f116a 0x23fc01788e5007e 0x8a400683bb0022 0xdc00d83d5119e) (w 0x4b2006c00111de 0x1b743db401b823a 0x283c48984890f16 0x437c38689bd0016))) (q (q (w 0x17845b0894f21ae 0x243446783bb11f2 0x30fc21e803b01fa 0x400888ff0422) (w 0x3600684330c32 0x174448290cd1761 0x4472801111fe 0x7c48683d51216)) (q (w 0xbe006890311de 0x240c477801f0059 0x233c01788f9001a 0x4a40418f16805b) (w 0xab2017c90311de 0x27a01bc4a91e0e 0x34008802d005e 0x1e0c4b5402d8002))))))) (q (q (q (q (q (q (w 0x240c000802d005f 0x233a016c8ef001a 0xb400888ff00a6 0x22bc5ac403b91ca) (w 0x2eac408881310ae 0x23fc47c8a310286 0x4400689030002 0x204c4578c248083)) (q (w 0x20c020858d1756 0x400888ff0076 0x15a016c8e5005a 0x302448689070ba6) (w 0x22d418f81fd097e 0x23bc1e388cd046a 0x23fc2e88831120a 0x233c041890b0022))) (q (q (w 0xb40068903101e 0x187c014403b8002 0x3f4c4d484ed120e 0x1f5c499895f0aee) (w 0x25944518899084e 0x14dc48580230c12 0x16341ea85bb021e 0x4447f803b11f2)) (q (w 0x66c0a1880f119e 0x20c0068903046e 0x233a011c001005a 0x34481880f0396) (w 0x4447f8001005a 0xec47c802311de 0xe445c782688047 0x21400d827f0d96)))) (q (q (q (w 0x4447f81cb11f2 0xbc477880f119e 0x39440168e690332 0x3448180010106) (w 0x72c47c401b8046 0x23bc00d888d08e2 0x203c72888cf005e 0x23fc01680230106)) (q (w 0x3448180010022 0x2e40108d2e8037 0x1a9c1a085311dd2 0x29c3bd8905116a) (w 0x1f74457879f137e 0x2044409810b141a 0x10944ad8b6d1016 0x1cb41ea85eb02c2))) (q (q (w 0x1e0c7c0890d0b8a 0x4447f8237003e 0x400689030036 0x303c45a4021919e) (w 0x400888ff046a 0x8e00d800d1206 0x12bc40581c31219 0x8447780231a3e)) (q (w 0xd2c0068903119e 0xa61a080ce8047 0x23ba016c5d30ea5 0x20f4017c90d003e) (w 0x23fc00689031362 0x26a201dc8cf0022 0x2d6c45487d50176 0x43c2dd886d084e))))) (q (q (q (q (w 0x243447c83d512c6 0x411b801f007e 0x23fc304800d1206 0x1e3448240418022) (w 0x262447c86f10ba2 0x23bc1e381cb0832 0x239430482010082 0x3448180010076)) (q (w 0x242c18e801111fe 0xee467801b116a 0x16343a989e10049 0x400888ff121a) (w 0x26c4020c00d1206 0x13e00888ff11ca 0x39645478f370c9d 0x401d822b009e))) (q (q (w 0x243201dc00d1206 0x1cec01988ef1382 0x1b5c3c6403391fe 0x24141e383190832) (w 0x1d4c00f808511de 0xec00689030036 0x80400888ff0c12 0x2392027c8b5119e)) (q (w 0x185c2f4803f0042 0x23bc11b89d70f06 0xcc027890d1382 0x3448180010036) (w 0xec45a801111fe 0x419427b8a968043 0x1dec3318907107e 0x378442b88af0aee)))) (q (q (q (w 0x14dc40588111026 0x23e40b0842512b6 0x2fec786861711ca 0x270447789d70f06) (w 0x243439686090066 0x22d401d80211486 0x34481801b0002 0x3182010c01111fe)) (q (w 0x6c00887530ba2 0x242c000800d1206 0x155c22f84aa8067 0x43c2dd8b5b144e) (w 0x24142e888f90a6e 0xcc48683d50cf6 0x4447f801b119e 0x1fc00689030a5a))) (q (q (w 0xce48580010042 0x1044d882bf11c9 0x1fc00888ff0066 0x344818021046a) (w 0x179c47c40338002 0x23940b084250046 0x233c019801111fe 0xa40a488ee8047)) (q (w 0x23fc46783d50046 0x8d401980a9121a 0x400689030042 0x1ad479b40238022) (w 0x3214446819501e2 0x10e4161830b061a 0x22a441387a7127e 0xf246128419115e)))))) (q (q (q (q (q (w 0x23c4728bfb11de 0x2a4486872d0046 0x14b403f82350066 0x6c00888ff0042) (w 0x600689030002 0x3642e88730975 0x1882008c5170975 0x292c254401ba10a)) (q (w 0x53c30489268043 0xa629484ba8047 0x1632019c5371129 0xc8c02e403ba132) (w 0x1062e98094807f 0x4002027c4970015 0x14e394816f06be 0x15e7908e990f21))) (q (q (w 0x1884078859d13ed 0x148c008405d830a 0x1ae19e8a468023 0x2042e488b702c5) (w 0x1e62de8d5480eb 0xe3203ec6011c9d 0x1c942cd841b0a96 0x21e0418056810b)) (q (w 0xd841ca8279085d 0x1ca41af854b0b16 0x24e09d8172811f 0x13f46ea8db308f5) (w 0x439468a85931cda 0x122c392800502d6 0x24e41f8092812f 0x150424886970015)))) (q (q (q (w 0x5b41b1409b8e4a 0x41fd869c813b 0x2a600089a6814f 0x1d92059c3230575) (w 0x4d41fd8c730e2a 0x5405340b78002 0x96c86940158bc2 0x4d400a40b98002)) (q (w 0xf9c3bb40158002 0x2f7c32940bb8002 0x30e7b28b40817b 0x4394812f0139) (w 0x7045d19078813b 0x3ca064c27f0552 0x17f46c540cb8002 0x40840fe8022819f))) (q (q (w 0x175422740238002 0x9045d640d38002 0x1540e088d719fe 0x11c12d89910106) (w 0x1dc46b40df8002 0x10cc06f40e98016 0x37e47f88bf0c32 0xaea063c0c70a65)) (q (w 0x206c13d8aad132e 0x400c82af0382 0x70413e8aac81df 0x2c074807711a2) (w 0x1de00085bf01de 0x3b6c2548a09018d 0x3a415781c100aa 0x16fc4c8808320d2))))) (q (q (q (q (w 0x37c000825b0e42 0x15645f861911fe 0x38ac52a80970015 0x27b204bc0010c86) (w 0x3f8c18a85811c1e 0x4044382871108e6 0x31e000837f213a 0x257c54485fd1475)) (q (w 0x22d47c5881d126a 0x9847f184130cfa 0x407206fc001018e 0x3ce2d680ef8e5a) (w 0x3f600780f591f2 0x241c138812701bd 0x37e0008619012e 0xeec25485c313d9))) (q (q (w 0x90436c807f0a5e 0x7f421986190bfa 0x15a413880df0002 0x31c04b8261120e) (w 0x186439080fd121a 0x23fc02a88e50002 0x231c60e4097917e 0x23fc45f80551216)) (q (w 0xc4774055812e 0x402a8097917e 0x16342d682d280ab 0xb3416880bc818f) (w 0x412d82af0e42 0x23e406388e4817b 0x404b8055001e 0x1a603481da80ab)))) (q (q (q (w 0xfb44f38bd10015 0x2f405940978002 0xddc0378359055e 0x96c39083ed1342) (w 0xfec50840b38002 0x16742d6890d0d1a 0x96c00788f90e42 0x2a9c1d840bd8002)) (q (w 0x37e0008993127e 0xcf4157806f012d 0x25e000825b0e42 0x2f404b878111dd) (w 0x2fb403440bd9216 0x1ec445a832d015e 0x3c412f800b0fce 0x104c3a883771b06))) (q (q (w 0x1d7c3b5876d0562 0x243434683fb1ad2 0x23e4390859d0b5a 0x242c3c08001001e) (w 0x1a602a88e5017a 0x16742d687a51219 0x3d7a057c00f11f2 0x3f6000872d02aa)) (q (w 0x23bc1f680af1bfd 0x241a080c0011216 0x331c24d8af11f62 0x28cc4da8cbf0d4e) (w 0x23fc33f82c907b2 0x1cb407e87430e8e 0xfb405781b70c8e 0x23e4486890b11de))))))))) (q (q (q (q (q (q (q (q (w 0x24fc4388813001e 0x404432895f10ce 0x15447280bd00d2 0xfb417f40af8002) (w 0x1a447780af0002 0x16bc3c040699216 0xbca057c00f11f2 0x7d448640bd8002)) (q (w 0x2bc477890b017a 0x15403488cf11ca 0x17f475a8d9c80d3 0xfec28880f1029a) (w 0x1e2c2ce85ad121a 0x3c47c88ef0c32 0x1b1412d87810002 0x103a057c00111de))) (q (q (w 0x4c6438d9f1092 0x51c0a880651592 0x16bc11185e50316 0x21c4643840e8027) (w 0x4c3e287c7104a 0x141c51440138446 0x41542d782250026 0x104c62f80af119e)) (q (w 0x23e40bd88ef0446 0x1d244864065801e 0x2f7c33f83bb1bf6 0x367c22f85f10caa) (w 0x42dc4338993127e 0x233c4ac85af116a 0x96c00788f90166 0x239402a80650002)))) (q (q (q (w 0x24d4629406580d2 0x17f40c2802b0f7a 0x3c47c814d0416 0x1f3c0d38dec815f) (w 0x317c6268ca51476 0x109484f85fd0056 0x2bc07b814d0416 0x1a4472800f11f2)) (q (w 0xae0db805500ca 0x23e40159055015d 0x1a4032817b001e 0x1bda015c05511ca) (w 0xf34331841706aa 0x24dc74880f702fa 0x17d42188a9f0852 0x429b82230e5a))) (q (q (w 0x19600788f880ab 0xdea034c00106ed 0x448b40af8002 0x3de0008378817b) (w 0xdf207ec00107d5 0x41ba41018002 0x41e0008134820b 0x48a084c0010235)) (q (w 0x4095410b8002 0x43e0008136821b 0x2792088c00106b5 0x439141138002) (w 0x45e0008720822b 0xd6208cc00106ad 0x41f2411b8002 0x48600083e6823b))))) (q (q (q (q (w 0x37ea091c00104c1 0x41fd41258002 0x4ae00089768253 0x276a096c00112e5) (w 0x44fe41338002 0x4de0008acc826b 0x2c0209ec00107ed 0x45e8413f8002)) (q (w 0x54e0008be4828f 0x206a0abc0011569 0x4585415b8002 0x5960008aac82bb) (w 0x2ffa0b9c0011741 0x45ef41758002 0x5f60008be082f3 0x32a20c1c00118e5))) (q (q (w 0x464f41858002 0x62e0008354830f 0x25b20c7c00107b9 0x405641918002) (w 0x64e0008d1a815b 0x32ba0cac0011871 0x46cc419b8002 0x69600089f08347)) (q (w 0x360a0d4c0011c1d 0x43ce41ab8002 0x6ce0008cf0835b 0x3c220dac0011c91) (w 0x477f41b98002 0x6fe0008ef68377 0x1d820e0c0011f69 0x460041c38002)))) (q (q (q (w 0x7360008ff8838b 0x272a0e7c0010805 0x44f341d18002 0x75e0008d6883a7) (w 0x39d20afc00102bd 0x465e41d98002 0x7760008dae83b7 0x27a20efc0011c29)) (q (w 0x46b541e18002 0x7ae0008af883cf 0x2a420f7c00117e9 0x407641f18002) (w 0x7ce000849a81db 0x30820fbc0012009 0x473341f98002 0x816000868a8403))) (q (q (w 0x41a2103c0010bbd 0x421a420f8002 0x84e00083988423 0xfba10cc0010e39) (w 0x41d7421b8002 0x89600083a28443 0x47a114c0011ae9 0x4093411f8002)) (q (w 0x4be000812e824f 0xfb2119c0010929 0x460142358002 0x4c60008130846f) (w 0x3162122c00106a1 0x406a42498002 0x506000814081ab 0x17c2125c0010549)))))) (q (q (q (q (q (w 0x412d424d8002 0xe0008002849f 0xf7a128c0010b85 0x40ea42558002) (w 0x966000825883ab 0xd9a038c00100e1 0x4129425b8002 0x97600085ee84a7)) (q (w 0x11a12fc0010b7d 0x426840478002 0x98e00088d884c3 0x2342133c0010cc1) (w 0x44a342698002 0x9d6000892e84d7 0x1d92142c00107f1 0x449d42878002))) (q (q (w 0xa2e00085388513 0x1a6a149c001111d 0x402442958002 0xa5e0008a028093) (w 0x3a2000c001135d 0x93c08b825f1c0e 0x4240f882ba8533 0x222405d82fb0222)) (q (w 0x7c63be8ae7146e 0x1942c688ff1206 0x242c45f890d0056 0x233c17888ee853b) (w 0x3c4481829911fe 0xabc199811b015e 0x11c12f80e90032 0x197401581170006)))) (q (q (q (w 0x36c290411b849e 0x42340e387cd0156 0x105410690ab0fea 0x16942db83cd0782) (w 0x9c1808be68157 0x9e3c1833d0552 0xa74032811b117d 0xae015890281b7)) (q (w 0x3e42f58ec51039 0x19f484988b50c6a 0x59c2c181090456 0x46e00188ef0826) (w 0x2ce418c81fd12e1 0x233c2dd83cf166e 0x4240b388ef0236 0x46e001852b1112))) (q (q (w 0x9c42098389184d 0x36c015811b11fe 0xc4778065053a 0x243206dc90b117e) (w 0x1ae415d411b83e2 0x22f20e3c22103e6 0x23fc05d81c70236 0x24342c6868d0efa)) (q (w 0x2c7f18e5a8237 0x1b7431a41c78e4a 0x35c427c81631772 0x8ac08b81230132) (w 0xed204ccb8b2126 0x71c08881a90a96 0x233c11581270132 0x23bc32187251b2a))))) (q (q (q (q (w 0xc39f8117120e 0x233c22f8b728133 0x190c29b8047049a 0x15dc03f8eb6808f) (w 0x5844e08953116a 0x11c29b84130c12 0x46c04c88ff120e 0x23bc01580db00ca)) (q (w 0x11e48588bf0006 0x104c70489c51641 0x24a40a08fee8133 0x93c486877d0172) (w 0x2aa05cc02b0a56 0x3b7421d86590a4e 0x18aa055c5b7043e 0x36e098811f1de2))) (q (q (w 0x40419983bb186d 0x22d410f80db0492 0x14ac84e8075048a 0x1cb4127817b022e) (w 0x24fc66880de80eb 0x104c03a40df8e5a 0x1d601580470172 0x44646782a11191)) (q (w 0x5ec00788f900ea 0x12ea03ac0b9008e 0x35c415d868f0152 0x8845c587251202) (w 0x93c08b89070c86 0x56c17d82ba8153 0x1df405d8a3715ce 0x3bbc00540b9921a)))) (q (q (q (w 0xc640e988b519f2 0x26468583bb0616 0x45c209814d0412 0x3c47c81110a56) (w 0x5ec01580750172 0x182c06e4075808e 0x9b418987bd211a 0x2c8c5a88f2d0812)) (q (w 0x3cf44834099829a 0x27a03ac02b00ea 0x9a03ac075001e 0x93c47780a90cba) (w 0x82013c02b00ea 0x60445a80590472 0x233c82a81ff0296 0x1e3c40887c501d6))) (q (q (w 0x14ac4838271029a 0x3c47c817b1e7a 0x9c03a88ef0f06 0x25ea010c02b008e) (w 0x415402c85bb03fe 0xcf404b82af119e 0x23fc29b817b049e 0x1dec60888b4804f)) (q (w 0x215c3de88ad02fe 0x10943048f731d36 0x14dc01381550f06 0x243439688ff02aa) (w 0x3c47c88ef0012 0x11c01580750042 0x194a010c8e51216 0x1d1c33f83bb02f2))))))) (q (q (q (q (q (q (w 0xa6445f40278e86 0x8436280850056 0x41542ab40478056 0x17240c785b908be) (w 0x22d418b869f002e 0x264c40e8e390b62 0x4e4404880b126a 0x1ccc2f5860b1a42)) (q (w 0x33044a489c90de2 0x3af4104841302f6 0x2447786a9029a 0x19c44314017921a) (w 0x204c71c85b11682 0x23bc00b88af104e 0x22d2004c90d0012 0x3a5c413822f1c72))) (q (q (w 0x25243c38111115e 0x5ec36284330826 0x3de200bc72d0e7e 0x241c1278009084a) (w 0x84023800f11f2 0x24fc01340758056 0x233c2dd80751152 0x1cb400b88ef0166)) (q (w 0x45c47c89070012 0xac1278021001e 0x843628085008e 0x307401040098056) (w 0x8436280850012 0x1d4c48640098056 0x3c004809e802f 0x8ac0f482748013)))) (q (q (q (w 0x415485f4021824e 0x14dc00b817b119e 0x24472402791fe 0x59413c85728013) (w 0x9841278119121a 0xae00487290012 0x2a023c00f002e 0x93c08b81c304be)) (q (w 0x22c45a40758012 0x2e6c03984190cb2 0xaec1ce83ab072a 0x156422f80790496) (w 0x227c45487d71356 0x29fc06f90e715d6 0x1c413180f10776 0x233c2dd80ed120e))) (q (q (w 0x93c2b98279027a 0x2413087290232 0x1ce03280471216 0x4640d5811f0015) (w 0x233a03cc00904c6 0x14dc0648079170a 0x3c4130824f11fe 0x1cc023800904c6)) (q (w 0x9e4154404780ca 0x93c477833d027e 0x242c023800904c2 0xe4c7ca838e808f) (w 0x93c08c827902ea 0x1ce004826304c2 0x1cc0b28d2b11f5 0x3b400788f71176))))) (q (q (q (q (w 0x1ca402382610776 0x1ce004828900ea 0x233c2dd80b514fd 0x1e4039802b120e) (w 0x9841dd80ed0512 0x5a015c009008e 0x1e60158073801e 0x6413f894b0289)) (q (w 0x9841dd824f00ea 0x3b44838071008e 0x1d601588ff0012 0x1e40328091008d) (w 0x23fc00480ed120e 0xae03a88bf0056 0x984394828b11dd 0x352023c02b0012))) (q (q (w 0xc8c13c82a71f2a 0x93c00788e7027e 0xac004826304c2 0x22fc25b88ce80eb) (w 0x23bc001823511fe 0xac00482610776 0x19e4015c075008e 0x3c42d79052808f)) (q (w 0x40f788cf080e 0x45c0e1888d039a 0x24032872900e2 0x1ec203ac4331206) (w 0x266425d859d0d76 0x22d435385e3052a 0x45c18583190dce 0x1a3400480710056)))) (q (q (q (w 0xf45f685fd0832 0x15e201ec6470252 0x1abc3e0899b0f76 0x3e946848821104a) (w 0x1e620c8c5f0bfa 0x1e401e8c5d119d 0x1c401584190bfa 0x24076890700ca)) (q (w 0x219401c8626807b 0x240a01cc7bd108e 0x243403a88bf007a 0x1f4573403d9216) (w 0x243400480ed146e 0x241a01ec03d1216 0xf400480ed008e 0x49c6d688ce807b))) (q (q (w 0x223400081ef080e 0x1c421981170386 0x2401e80650e52 0x194079803c808f) (w 0x1ec0b140759206 0x16ec46780799b56 0x1e203dc52b0b3a 0x1b541e788cf2126)) (q (w 0x19401e807100f6 0x106400486010a56 0x5a203cc0751216 0x1f0425e891b0f76) (w 0x208435780e512be 0x10fc4e18143103a 0x1943948071130e 0x11c45f803d0e5a)))))) (q (q (q (q (q (w 0x1d400480ed120e 0xac03c88b50632 0x241c01586790832 0xa201ec00901da) (w 0x1ca014c0cd0a3a 0x175c0704047807a 0x46400781171176 0x2401e88ff00e2)) (q (w 0xeec09380f680cb 0x45c0e580e1119e 0x19445f80710232 0x11c004803d11fe) (w 0x426401e88fe80cb 0x194007804711f2 0x11e00188ee807b 0x2cea032c8bf007a))) (q (q (w 0xeec092890d09be 0x5c45cd81730356 0x7ac394820b017a 0x45c47788ff1206) (w 0xf40048119001e 0xbe4477407380ca 0x2ff417a865f007a 0x2f41c981710522)) (q (w 0x241c47f81eb0e52 0x3b408c807311de 0xae01e802b0012 0x23e400b8f7b1205) (w 0xac2b68065001e 0x9c5fd890a802f 0x23e44838091029e 0x5c4778b5d121a)))) (q (q (q (w 0x3b4007802b0ada 0x26032803d0012 0xa3c2cc82b50161 0x23b4036898d0482) (w 0xeb41328212801f 0x6d40d48591056e 0x13fc00740178012 0x5c005816b0926)) (q (w 0xa5c09781b30a2a 0x3e0da85cb1722 0x3c0da808d1721 0x167407788ee801f) (w 0x90200bc90d036a 0x67427a86e91a3a 0x7e46a981210ec6 0x1adc2488049040a))) (q (q (w 0x3c39285410136 0x6d400b8b611722 0x242c45f8543025e 0x5e32584ba801f) (w 0x23e4481800f11fd 0x2fc2d08a04801f 0x1fe43e58321034e 0xb940fd87970566)) (q (w 0x204c3ef89d106a6 0x37445783cd103a 0x33c56b8d970812 0x104c0a685fd127a) (w 0x9e111872d11ca 0x324c06e87bd00b9 0x2394209814d0bfa 0x2b41118027121a))))) (q (q (q (q (w 0x23bc47f88f90012 0x2a007c903001e 0x9e08a81e1032a 0xae085810f0015) (w 0x4540878259015d 0x2c08581ee807b 0xf6144803d1736 0x45404e88bf015a)) (q (w 0x3c08c872911f2 0xf2024c8ff0012 0xf639481150232 0x12447980cb11f9) (w 0x78c0e8400f801e 0x2352024c1971b9e 0x59c0d1800b03c6 0x454788804902d6))) (q (q (w 0x54c0da812f0a86 0x32c403b890c8093 0x17f40b581671bbe 0x1b143c58049112e) (w 0x4bc48288e5022a 0x22fc0da859d02a6 0x1260048c610012 0x66c3968ad7119d)) (q (w 0x372c1398e5f121a 0x45433882570f5e 0x38e445a80ad0826 0x37440e8e0b0776) (w 0x24472814d0bfa 0x3c362878b0092 0x23bc48188ff11f2 0x124630803c8093)))) (q (q (q (w 0x23fc47c8009001e 0x4344f6866c801f 0x2404181990212 0xc9450083f08093) (w 0x17600481130662 0xabc0be86db0f21 0x3f8c086825901d2 0x20c024816b02ce)) (q (w 0x20740a180dc8093 0x17f40448f8b0b26 0x1c944e9848b116a 0x153c0248677120e) (w 0x240c45f890511ca 0x3d3485340498012 0x89c0cc88b50286 0xaba032c413024e))) (q (q (w 0x12a40328259200e 0x83c24585fd19fa 0x318433a8083120e 0x23942a780491216) (w 0x2445f8903120a 0x149c6914049801e 0x10fc060818880cb 0x324c40e87bd0c4a)) (q (w 0x1b6111841301ba 0x1ce4f1830f1385 0x139c27480650ef1 0x53484f806d1936) (w 0x317c2d585fd0826 0x1e0447284130446 0x348a032c8e51206 0x443ef80cd014a)))))))) (q (q (q (q (w 0x22d433888af00ba 0x1b14209899f1372 0x1cac2fe81bb0252 0x4a43b581351daa) (w 0x1b142ce85ad121a 0x1b143c587810012 0x176472890300ca 0x278c3cc8ac919a5)) (q (w 0x16bc11183bf1232 0x88c27d826e80cb 0x310a03ac41318ba 0x1944f1815108c2) (w 0x40a032c3cb077e 0x20944c987c11336 0xc8203bc81f1042 0x1e5c03287f90026))) (q (q (w 0xf2c03b843f1906 0x257c1a98075077e 0x31742fc8039126a 0x17446790550b5e) (w 0x5ec056822318be 0x241448184130092 0x23bc004800f11ca 0x7bc0fb857c8027)) (q (w 0x2a01cc1130e52 0x662024c1d7026e 0x49c108842d057a 0x22fc12e800102da) (w 0x3c4634405d8e52 0x4b401c81ef0bd6 0x4203816d121a 0x233c2d78d870e52)))) (q (q (w 0x22fc000840700ba 0x647780710e52 0x10642fe85ad126d 0xa240388049121a) (w 0x10642fe8c5c8073 0x40568039119e 0x3c00988ef1206 0x1a82000c8ff0012)) (q (w 0x4940d2876d0efe 0x390c5c8400f8012 0x704129800f0aba 0x35cc2be8a1d03a2) (w 0x7844f68595022a 0x9c1b3024a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033958486),(1,1581209),(4,229),(6,9335011880181003591815),(7,76473782561661419125219500),(8,14631444625),(9,76472491149955874176548904),(10,139104060350621),(11,9076883578784057082060),(12,84121834545192),(13,7139715218935050282448373504278556),(14,124521868339641412000743429),(15,16980385985),(16,1013428124195692584),(17,596755108134174034409604456456),(18,1099002018432000153),(19,117110606282886),(20,72845824204910803681378440),(21,14295408774),(22,139103322218710),(23,15100510272),(25,549486988999794713),(27,8855513624554318659624),(29,47834460594201),(30,968391030759415848),(31,106115355779112),(32,9335137992517187461333),(33,7674638256168252833927),(34,15101255893),(35,1253440),(36,139100503122054),(38,945823066051981443245023961132),(39,8523413693779380682884),(41,968380035039068307),(42,2535556245424397309754256862396441),(43,127008694263944),(45,17115717153183271275597822222269554697),(51,79723788034088),(52,134153036513444),(53,8892402623948336406568),(54,29319919406304828909076497),(55,9195020328),(56,12281454625),(57,166076073767970018710147021914520869404689),(64,9731907624),(65,10268778536),(67,1040455223410368552),(71,532372252084270498999507771432),(73,1085494518890553497),(74,9335137992517187502295),(76,2535531482995837874985511493509128),(80,1139543211977138352),(83,1139548160517644445),(85,435582200935553844259134776691195128258577),(86,1026874047126118425),(87,134152365310100),(88,4422080338314117699579800034803847),(91,139102516445341),(97,2398346975799004078105),(99,436896998315532343),(105,123709354033309),(108,76472970819354333479076048),(109,968388279631257640),(110,1860038327513047062),(113,3505286739756612698156),(115,29319661151890547767713814),(117,1153045214094958749),(122,116556621946945),(123,134153036513428),(124,1441187619047546897),(125,10330568516987066195975),(126,12953559213),(127,279805582297411199889548951572),(128,1098981675118133396),(130,12617810068),(131,14295474325),(135,14295408773),(137,2072821),(138,2007253),(140,1499315),(142,12685107357),(146,16980123837),(148,16980091037),(149,120960574963865),(150,2007164),(151,14295441557),(153,10268876884),(157,127008694263941),(158,12685000861),(160,9335137990317224616125),(163,12617588869),(164,562997786539687965),(171,1153054008711504032),(172,9003002017000365596820),(174,134152365383828),(175,1153060607593136300),(177,123710025162956),(178,16980091054),(186,135252212572310),(187,8892344050210984476712),(191,1261030437330010129),(193,139102516822173),(194,16442687572),(195,139101174423700),(197,2324532975707915386898),(198,1085494518219137190),(200,14295908485),(201,117109935161501),(202,134153036513413),(205,120960709206173),(210,1153060609606779073),(214,117108324352147),(215,1153060607929049303),(217,14430150789),(218,120960709206169),(220,1153060609002799277),(221,140754468692125),(223,140754468642973),(226,1139548706716352662),(228,1139543211977195740),(229,47834460594205),(230,139100503122073),(231,73751559406502081165754516),(232,16577429652),(233,134153036341395),(234,16845865108),(235,16979828883),(236,1153060609002799291),(237,1153060609002799278),(238,123709488275613),(239,14765695123),(240,14295728275),(242,1085473624209555496),(243,990912328840544404),(250,100066028134497),(256,117110270623897),(259,139104395731104),(266,36876296074709370749034521),(268,120960574595206),(269,1139543211641413815),(274,117110941868189),(276,16980287645),(281,14765695109),(282,12953559197),(283,10537312390),(290,8302003219251584196760),(291,3579060199205053530137),(296,134153036308627),(297,11611185192),(298,15235252372),(299,15436783729),(300,11074052136),(301,120960574742681),(306,1026915284114505769),(307,117110606323865),(308,103364361756712),(309,123705595469864),(315,2069045968050753350854671383977990),(316,100617059360808),(317,96218475716648),(318,127005338427432),(319,100616522227752),(320,127005875298344),(321,127004801294376),(322,139100503253032),(323,959370086669648020),(324,118209782013992),(325,1107991623890296872),(326,819750800901324841),(329,959367336212602920),(341,1139543211977056444),(342,96768164429864),(343,96768030212136),(351,824246703276368008),(355,9445602263833748299816),(366,130302598029444),(387,8892344059559652221088),(401,106114751782952),(403,132503030849576),(409,132503634845736),(413,106114751537192),(414,132504104607784),(418,982953711112097327789247799321),(454,1108009217821393103),(455,57733181580107307199561768),(456,104465886920854),(461,119861063303365),(466,167681563672652),(497,188022595969046),(504,633901773896676373164203671724),(516,4611978784842451255318),(517,4169419077552876199991),(536,436896998315261972),(562,693271812246240726328182636550),(563,12987016787982039916561),(572,9445872508401713111253),(601,224306412503116),(607,4612194980716456976444),(614,596756620582851302725189484676),(617,12986944728738264948768),(618,1153027619761135761),(622,53332153114649),(671,1540282755445891091),(678,4501428926437111578646),(689,120960574849172),(691,61964717119177838510112915),(698,29319919527919614054105110),(709,118209782268051),(710,8322211925),(714,9799016488),(728,1441187618577842201),(740,8302034750494611742760),(742,586846449257846766231025156228),(747,73751042726502088359551037),(758,3579078225696647258134),(761,1040449723704688772),(768,123709488226487),(805,1108018014988288207),(812,115457027923128060794585132),(818,10201079841),(824,9194242064),(868,96768164569128),(869,91270472212520),(907,9076766470898214682664),(926,16040190086),(937,16980295892),(938,1085494518890553480),(939,9335183037310157906092),(943,9335151509363181977757),(947,824250550828695592),(949,1153060608667254972),(967,170427993604121),(969,218254266122244),(973,224851335888900),(987,114362498097287),(992,3449113),(995,3547417),(1001,69787005312669075269939830548326416401),(1007,3547423),(1008,1139543211977056432),(1009,1842018978516606982),(1016,217707194990636),(1017,1878068121400131634),(1019,114362498097192),(1027,3579082729298287919126),(1033,3547447),(1034,15238051037009635106856),(1053,217709342736460),(1058,1139534415078260870),(1079,130857386958888),(1081,113812608000135),(1082,3416421),(1087,549492487027613725),(1094,100615582834820),(1097,15435866153),(1099,67706930150789202828230696),(1106,1085473625350397992),(1107,712759),(1112,1013398437112283152),(1120,8892267488467496304775),(1122,15301664809),(1129,9335151512112028197038),(1133,869289846979493928),(1136,77380587593328783898837152),(1144,9445602263833681199277),(1165,210015110283326),(1170,633898146602645627224366620712),(1173,3468379716619109343251),(1177,3383639),(1179,4612122919274463871008),(1183,3416445),(1185,37783433354953239219109920),(1186,37783433323428041827393568),(1193,1544786353395785750),(1196,106113879121960),(1199,3383679),(1204,84627943612266493228793864),(1215,1153054010859307228),(1217,4501501003276764282912),(1220,4501428928088392564768),(1225,3416405),(1229,3514721),(1230,29319919527907518755242016),(1241,1099002018432434381),(1245,1720443783441031223),(1246,117112150016204),(1248,562997786539532305),(1252,1720437186975481918),(1258,12819284141),(1265,3320765255823988736044),(1270,118210855846020),(1285,1085484621943218216),(1289,9445872508949925167261),(1295,1724914394565255200),(1298,8412710707491702481032),(1301,100065759912069),(1305,210013231210558),(1314,633901471333117019188083982540),(1324,1441187618040913952),(1346,563009333357953084),(1350,74357129229057802105979026),(1357,3449175),(1359,4612122918174616682528),(1379,1720437186572705854),(1386,1139543211977121997),(1392,37783433354935644885319712),(1393,1098998719897116820),(1401,1445708812538994720),(1420,1878051627853185044),(1429,33551012250551835888664620),(1436,4612100385331260874784),(1440,1396151622304055321),(1445,2292187137221279505121098638557206),(1470,959354692097482888),(1472,7822122132367738052740),(1480,139103053717710),(1483,1108003719121903763),(1484,118210789040275),(1485,118209782145156),(1486,9445746381770133455005),(1491,4095641104608263618604),(1495,139105066983630),(1505,117111142907997),(1506,175934544551961),(1511,562997787881881622),(1516,123709689479301),(1526,16175022289),(1533,1085491218207924381),(1538,3579082729298489434137),(1545,562997787680579609),(1558,33249039122131600122552345),(1561,122060220711091),(1579,193521630584849),(1581,1724912745834553363),(1582,3579091735398031007769),(1584,15301746729),(1592,9482729959504903151766),(1600,240188478356696049248083615769),(1609,1589822349669490710),(1614,127008492937426),(1619,227059285286977),(1634,12987070831177568526368),(1638,436896997979987990),(1643,999917328870596740),(1646,36875705778900111823470621),(1648,14967029965),(1654,119861197504711),(1657,37783433323410446352719904),(1665,122609439654024),(1666,13960265861),(1667,1026937277233332422),(1671,29319919527918515347783700),(1674,1040453574142902404),(1686,37783433354953239218593817),(1695,114362363879569),(1702,29319919527919614859411478),(1704,1040435979809603719),(1710,66796730625444760787353622),(1713,309514329740872988338164072470),(1727,1153054011597529264),(1728,47834460299289),(1730,1040449725718257799),(1737,1098999269653364869),(1738,562996687028019229),(1763,62871263855893024783581320),(1765,127007485730952),(1775,4612194980716926959671),(1778,563000535318528029),(1785,37782510945686460199002141),(1786,139102651064525),(1787,12987016787982039588881),(1793,138003609215111),(1794,255041339906525182220868722709),(1801,1013428127551135879),(1804,8117288054694580748349),(1820,11806425149669824995345),(1830,176477455261751),(1832,132506252247176),(1842,9076879075184429613254),(1854,131957436039345),(1857,1040435979809603750),(1859,125359158239381),(1862,4612172460519766794272),(1864,4612181467719021535264),(1868,15101280465),(1872,1040432131183263807),(1874,4612235510914549817373),(1876,117108257243269),(1898,131957302001805),(1908,1085491220019945617),(1910,1139543210634780829),(1912,80273543823400),(1920,75566940623003356736667826),(1932,122060220211335),(1936,127008694296791),(1941,1022438075987951764),(1943,1585320401457225760),(1944,1085494518890553540),(1953,562996687027830813),(1956,9445818456959310045329),(1958,1445707161794961430),(1973,120960574496901),(1976,193520556703769),(1997,7933050311282242281606),(2012,4058720593213074628633),(2014,4612122915424361177113),(2015,983009019209883096316450643986),(2020,210015110283311),(2023,138554371768461),(2026,562997786539687961),(2037,77380550699842285277380719),(2038,1026942225304125638),(2039,139103322218702),(2041,14020088513049668362285),(2045,15435964517),(2047,106115691372716),(2048,9076667379610442629270),(2058,633901471333108000992504938695),(2063,6491064347700458010627545504096278),(2066,15532775520806256164884),(2090,85772108210197),(2093,1013422629388877957),(2098,132506654990502),(2104,1135037413527888044),(2106,77380144848943670346776751),(2108,104465886683271),(2110,79171347030041),(2119,68916594074382001775902852),(2121,123709890871453),(2142,1040449725516931204),(2151,4612194981816908365884),(2155,139102516387973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695236 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xaec27e83230611 0x1cdc39c8e030c26 0x8f42294039801e 0x157415d800d0646) (w 0x30cc70181d10772 0x27b42a18003151a 0x2c009805111b6 0x172c0d885950366)) (q (w 0x2e44681812503c2 0x12c4f681150072 0x2c009805111b6 0x4940f085950366) (w 0xcf43bf8454801b 0x9640824039824a 0x79202ec00b0097 0x9a032c06f04f6))) (q (q (w 0x46439482890516 0x2c087804a80eb 0x40040248b808097 0xa240c38285032a) (w 0x49400181190e52 0x17611b805c80ef 0x94c12c80530015 0x78402540538512)) (q (w 0x1e62a181828097 0x1ee037828303c9 0x2c6203ec27d0319 0x18844a188670c92) (w 0x96428a908e810b 0x6ec1578ced0976 0x165419e877f1dda 0x23e2044c00903ae)))) (q (q (q (w 0x24dc2ce85ad0336 0x22fc10585fd084a 0x22e48689030006 0x240c045838103e9) (w 0x1334252408b921a 0x1bc246807b00ca 0x196004833d000a 0x4142d680f10109)) (q (w 0x82c2fe828b11f2 0x2394394807500a6 0x1cb400188bf0116 0x24481890d120a) (w 0x22fc47f8903015a 0x14e00480010006 0x44c1f884490559 0x22203dc009024a))) (q (q (w 0x8b4021408580f2 0x315c28288b50676 0x10e00188bf1ee2 0x2b1c4e482ed04ed) (w 0x1f7c4af838b03f6 0x10c43888651026 0xc45f814d084a 0x16743b68ed5006a)) (q (w 0x1e403b88e511f2 0x75c02e890b0226 0x2439586f1024a 0x12cc2128ac68087) (w 0x264c4af855108c2 0x343c43388650fc6 0xc45f80430c42 0x1dc472890511f2))))) (q (q (q (q (w 0xd4485811300f2 0x1bbc09281d700ba 0x22fa021c0090e66 0x10a044c0030416) (w 0x21448180890bfa 0x10e000805311fe 0x141445a833b1b8d 0x7ec7b88c57014a)) (q (w 0x22bc45687df1336 0x22fc0a684250eea 0x3bc4044808b8006 0x44c03c807711ca) (w 0x75c02e80051216 0x17f40428903024a 0x447f89030086 0x1474058404380a6))) (q (q (w 0x1e65c885dd0b96 0xc0c39b82dd0051 0x1e446981a50ed6 0x12c4ea800500ce) (w 0xcf4092811300ea 0x23e2002c0390efe 0x8f42fe800518ba 0x240c01c8207080e)) (q (w 0x164678003117e 0x117c45a805f0039 0x128c05884b30f36 0x16cc0d081bd12be) (w 0x3c427a82430b46 0x15343ba803f09c6 0x754701806910fe 0x1cac39b8739175e)))) (q (q (q (w 0x2754028807b0e1e 0x1bc246800d0026 0x233c10b81131bea 0xd448185fd000a) (w 0x22fc0a681250096 0x1d447284250006 0x23942128c5c800b 0x17f400288f900ee)) (q (w 0x44c00188bf1206 0x402988ff119e 0x1cf42e640058086 0x1bac03286ed04b2) (w 0xcf4040852f12b2 0x22fc0568004801b 0x2400080031206 0x1600489048003))) (q (q (w 0x77c4de84890015 0x282c7b587f70256 0x167466685050027 0x201c000816111de) (w 0x8a4467821d02c2 0x22fc00088ef0826 0x4486858d11f2 0x12a480a84ba803b)) (q (w 0x240418a0b17da 0xa6097811515c6 0xa446785b51be5 0x22fc47c873f0002) (w 0x1cfc3c488ef018e 0x764858001003a 0x3cbc1f184e70749 0x324c4a986250642)))))) (q (q (q (q (q (w 0x39c03682c105d2 0x91c7dc84130446 0x740aa85f511de 0x223444b401d8002) (w 0x4cc47281cd0526 0x24342c688bf11f2 0x1b22014c01d0002 0x1b2a01ac279064e)) (q (w 0x6b43b3403984b2 0x64c0e783ad0722 0x57444680350576 0x454097829304ce) (w 0x62c3f940358232 0x35c43386b10d12 0x3a4474689371a9a 0x14dc2d6843109a6))) (q (q (w 0x17d431f803511f2 0x1c448288bf0e5a 0xd600488ef11ca 0x1c9c1cb80391119) (w 0x46401a89070502 0xa448588bf11ca 0xab2014c01d0002 0x12c3b6806f0dbe)) (q (w 0x12a01ac16503b6 0x1b9c375806f0eb6 0xd41938305055a 0x7142b687530722) (w 0x5940254039850a 0xe2021c27904fe 0x333440385050b3a 0x88c1c88407029e)))) (q (q (q (w 0x15b43a9804311de 0x1ce401a40398002 0x77c2ca40358576 0xd601a8327055a) (w 0x329c43286210b3a 0x23bc11185f50072 0x15b43a98043050a 0x242c48688e50002)) (q (w 0xa400e858d030a 0x1bc10c40398002 0x46408a80af055a 0x2a7c2ce832704f2) (w 0x41c0c980f70776 0x14608c8001022a 0x1544328815120d 0x14447c85ad198a))) (q (q (w 0x23941118ea5119e 0xe4396890b11de 0x42fa801d0052 0xa1c15a8264803b) (w 0xa63db8141051a 0x2e4483284870a2a 0x1c1c38485650322 0x1a5413240398012)) (q (w 0x2486b8015016e 0x15142348016802b 0x14609585630e22 0x14543898d050051) (w 0x2e4483284870c96 0x241c004803900a2 0x241c089050cee 0x1634099890b030a))))) (q (q (q (q (w 0x50c6ae40298002 0x6447548f6b0a6a 0x1c4100815d04ca 0x4cc01488e50232) (w 0x17d448688ef117e 0x42c68185003a 0x407c46740298012 0x3014209881d0f7a)) (q (w 0x243406e82290446 0xe62fa815511de 0x163400d8fbf1075 0x231200dc2231e5e) (w 0x32044ce40518012 0x88c2fa83130796 0x105c20687f080a7 0x79c349801680ab))) (q (q (w 0x1d5c01880a71e56 0xa1c2f0872704ca 0x5e00481190252 0x1c3432581590975) (w 0x1a543af80a70e16 0x1c9c09485e1002e 0x17e39a8cdc802f 0x1f044cd8a330035)) (q (w 0x20844128af312be 0x17c3f88a59103a 0x14c11185f51256 0x17d41a2805300aa) (w 0x14400b89068037 0x233c083858d030a 0x243447280010036 0xa401c88ef1216)))) (q (q (q (w 0x163447c801d0002 0xc45e140178002 0x5742eb8265153e 0x239408c80710402) (w 0x445f8133114e 0x23bc00481150a9e 0x193200dc017003a 0x15bc03086f308ca)) (q (w 0x189427282430f26 0xa1c3f880fb0a7e 0x21d454d899b13c6 0xeec1e087410f8e) (w 0x22a445588ad0b42 0x246c49b8989115e 0x33cc2fa89450a9e 0x46420c872d0446))) (q (q (w 0x233c0838fbd11ca 0x1cb42fa89051d4a 0x287c7e440298012 0x42fa82230052) (w 0x5c00e801b11de 0x6c07a88ee8037 0x5741324017802e 0x2e4474388728037)) (q (w 0x86c0c38027047a 0x8944868125040e 0x242c45388e50232 0x2400080170006) (w 0x9e00188be803b 0x15d41cf83d71655 0x358c4a289371306 0x17d410b85b50bda))))))) (q (q (q (q (q (q (w 0x229c00040298e5a 0x233c0a780288063 0x9c48288e5044a 0x400b801d0062) (w 0x137447c401d8012 0x5c000801d004e 0x372c1cd8d3e802f 0x19d448382410022)) (q (w 0x4bc0028083033a 0x1b143c58479117e 0x244868229002e 0x91c5a58fb88023) (w 0x42fa822302aa 0x4200ec413002e 0x23bc00e80050cf6 0x42c688f9002e))) (q (q (w 0xc0c33880d0803b 0x1674282815f05ee 0x1884312823f116a 0x205474188651bee) (w 0x10c1428675120e 0x440bd890d037e 0x5c362878b0bea 0x23bc03880050232)) (q (w 0x46000801d11ca 0x4400ec00918c1 0x42c688f9002e 0x641138b7c8023) (w 0xeec233804b116a 0x22b454288cf1336 0x23bc4dd84131d4a 0x17d445f80050d02)))) (q (q (q (w 0x3ef447740198e5a 0x4400b80010032 0x2a1475089068033 0x9e407b83bb219e) (w 0x4644678193020e 0x1a0447788e51d4a 0x42fa8019000a 0x454008872d002e)) (q (w 0x66004801718c2 0xc647c840b0009 0x23e447280711d19 0x1b1c746403991de) (w 0x23d446f80711d22 0x2401885f511d6 0x144340803880a3 0x17d400880190062))) (q (q (w 0x3a008c0170002 0x30b425a87390b3a 0x236c3538e7d007e 0xa0c037886f055a) (w 0x4543628675120e 0x8a446781250096 0x53c07f8906801f 0x61c7ff80f11d06)) (q (w 0x239408c8043050a 0x8a44678217001e 0x445f8005121a 0x3e0088003002e) (w 0x3e007801d002d 0x74c2ca820b0115 0x241401488cf046a 0x55439681150bea))))) (q (q (q (q (w 0x400b800f004e 0x5c63080090022 0x34b446740198012 0x1434088e5044a) (w 0x42fa80270032 0x3c3968011002e 0x42c688f8801f 0x135483e4019801e)) (q (w 0x23e447288cf1d1a 0xc400286811a5a 0x1cfc36285f50f0a 0x3c00c80270e5a) (w 0x240c00080170022 0x14ac06c897e8003 0x3e00480410efa 0xccc3078fef03b1))) (q (q (w 0x2a007c0a1001e 0x9a412884bb1c26 0x1df40d781130556 0x1d8c28c90748023) (w 0x5e0b2877d1fde 0x5c04a87e102c5 0x242c0088165064e 0x19dc04989068023)) (q (w 0x2434008890b002f 0x6d2008c0050002 0x80c47c8b390b3a 0x844678d95079e) (w 0x3d0c47c40198002 0x2394467803d00e2 0x6400084330042 0x5c00040118022)))) (q (q (q (w 0x22fc4858011000a 0x14ac035401191fe 0x6607e88f0802f 0x460088047117d) (w 0x162c0e282811e01 0x654005854b02de 0x4643948289050a 0x3a00ec0090226)) (q (w 0x474082400f8efa 0x5dc005833304b2 0x5bc0474021846e 0x13a010c2370042) (w 0x122c85e8b990e22 0xa2401040278276 0xc1c5ce40218002 0xcf43c18231046a))) (q (q (w 0xc601588448053 0x4a450981630391 0x1d5201cc77d0bb6 0x19dc11d8907018a) (w 0x3c050803911c2 0x243400f877d0a56 0x1447f800102f6 0x67c0f6400f8022)) (q (w 0x17ac570854d0776 0x24944bf867f1f9e 0x1cfc52284b50bb2 0x429580450e5a) (w 0x4f42b340398012 0x1f47788d070e2e 0x4ec24587551e62 0x14ac06d80450e4a)))))) (q (q (q (q (q (w 0x1a1c32c403f8012 0x24fc4af80418e86 0x10e39687bf0f7a 0x26242a6819f1c31) (w 0x42f586290c5e 0x24fc4578040808f 0x345478c8f9a8083 0x1f043e9404f993a)) (q (w 0x3ba40c085eb116a 0xbbc0714051897a 0x26242de85a90d12 0x14e57080c3042a) (w 0x8dc5cd808f0015 0xa401040558512 0xb1c36140218002 0x1ca4300828b002e))) (q (q (w 0x5e0008783004e 0x36142f5804d120d 0x15946c9802b19ae 0x23e44af81150a86) (w 0x16a42dd8689103a 0x2b8421d859d0b7a 0x1cb420c83cf1bca 0x24fc7f98658809b)) (q (w 0x2ac40e881f12be 0xe402385c9116a 0x14ac01f80db120e 0x102421281b70e5a) (w 0x23e42db88e5029a 0x17e002800103ba 0x241c3aa80590131 0x23e4002805f0cee)))) (q (q (q (w 0x3c472800103ba 0x17e008817b0cca 0x16e4dd8c5b00b5 0x28ac12c8c710201) (w 0x186004824508f6 0x18425e8ba700e5 0x18d402d860b0c06 0x12ac25484852126)) (q (w 0x10240ee817b00b2 0x10940a680470002 0x204c020405b8e5a 0x604702878f1016) (w 0x11c2e488b500b6 0x36c48380390086 0x23e4396852b007e 0x1024212800103ba))) (q (q (w 0x2ce41e683bb029a 0x14472817b0cca 0x16c414d8b408073 0x374457881d1026) (w 0x1d5402785eb1376 0xe433b89070276 0x5ec002800100be 0x44472814d001e)) (q (w 0xfe3c180ea8073 0x9e33b8027120d 0xfc47780390042 0x14a010c001000a) (w 0x1cb41e78de50812 0xe6212814d03fe 0x17ac72890250fa5 0x22d431984bd09ae))))) (q (q (q (q (w 0x41c435290550b76 0x14ac6bf88f9001a 0x7fc39f817b008a 0xcf40008783119e) (w 0x53419e80190012 0xe44778783084a 0x3600088cf11ca 0x13c82a85bb00a1)) (q (w 0x23e423d8fed00b2 0x4ec24587551e62 0x19dc48380450a56 0x109401c88ef001a) (w 0x5ec00088e5029a 0x3600488cf03fe 0x1344778027002d 0x233c00081ff001a))) (q (q (w 0x1400780110042 0x92006c90b11fe 0xf3c0a4400f822a 0xb429580128023) (w 0x4c008890c8027 0x15b4000800f119e 0x4645f800311de 0x40e5826b119d)) (q (w 0x3445f800311de 0x46006801111f2 0xd2009c8a70019 0x6e40ed803104f6) (w 0x4b401687530efa 0x5e2b68001121a 0xf3c07b8107119d 0x3f54010c1150776)))) (q (q (q (w 0x5c00988e50232 0x23e2012c00d0022 0x5c39680250066 0x25fa012c00d0022) (w 0x1bb483886a519c2 0x9e00480010a56 0x1cfc2b683810032 0x419e8783002e)) (q (w 0x9c07e804a8033 0xcf40008783114a 0x360447c801911ca 0x944778029119e) (w 0x400880170e7e 0x2392008c00d0ada 0x96c20c80f91c9a 0xb43a98f49116a))) (q (q (w 0x23bc2b680010efa 0x4c47240178006 0x840a488ce8027 0xc4778001001e) (w 0x1fc15f400f8232 0x22d446788b1117e 0x23bc00089c10396 0x22fc00788f90006)) (q (w 0x5c4868013001a 0xe008800d117e 0x8cc11d80a31181 0xc431e81db0372) (w 0x14ac3be802d15aa 0x24341e78fd4801f 0x304a007c8cf001e 0x54069890d0a6a)))))))) (q (q (q (q (q (w 0x15b4000800f0002 0x23e2007c8ef02f6 0x3e477800f0076 0x56004801b015d) (w 0x8cc0058d511125 0x1dea005c11903be 0x7c486872d1fd6 0x14d44d9852b12be)) (q (w 0x5fc3de89330ae2 0x1e0c0ab8239116a 0x23e408a814f0c12 0x3c5fd88cf1b02) (w 0xc00080130022 0x2a00bc009001a 0x5c2039079144a 0x14ac0c880150056))) (q (q (w 0x360447c8115000a 0x8c23e8bfb119e 0x24cc2b8853500c6 0x8e445a817f0f7a) (w 0x3c000878302ae 0x182400880130232 0x240068003029e 0x1433a80039216)) (q (w 0x23fc04389068017 0x318400588bf0002 0x38e2006c0090006 0x13c33885eb1e9a) (w 0x3a645ec84a9029a 0x19d4483848b1e42 0x340bd80030002 0x318400488e5120a)))) (q (q (q (w 0x72007c0090006 0x340018c61178a 0x46004890d001e 0x25a412c8059071d) (w 0x5d41c981431736 0x23e40b288cf04f2 0xa2401e801d0092 0x318439481190866)) (q (w 0x243400888210f82 0x24007800d0006 0x154003805c8023 0x2b841dd83cf119e) (w 0x1c421982890832 0xc48286810e5a 0x3c0088c610012 0x1e47f80090006))) (q (q (w 0x3e003802f0001 0x1bfc82d838d0975 0x2e642f98195028e 0x4640008f210916) (w 0x95473240118e52 0x16540278b970c1e 0x1c9424580570276 0x4e00080030d8a)) (q (w 0x377a00ac00711dd 0x13c46785eb0b76 0x4c47c813b046a 0x14001804500ae) (w 0x2c483800111ca 0x3c006817b002a 0x3600180050cf6 0x23bc14580111ff5))))) (q (q (q (w 0xc00380050e52 0x3400280030cf6 0xdc437400591fe 0xc3628283091e) (w 0x229c002400780de 0x95c001400d91ca 0x3e002858d11f2 0x3c00080070061)) (q (w 0x142c688f9121a 0x6004800318c2 0x140018021097d 0x3408c8001120a) (w 0xa2c025400f8012 0x1e0068727000e 0x23bc003800b120d 0x2f3c0024007801e))) (q (w 0x50c00388f90002 0xa041c98407072e 0x2c48387270232 0x240018c61001a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h63 h64 h79 h92 h100 h108 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3978 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2695236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u15 Z779 15),Z1548,(R u15 Z2395 15)⟩,⟨⟨(R u100 Z186 100),Z3820,(R u100 Z186 100),(R u100 Z186 100)⟩,Z971,Z1785,Z2764⟩,⟨⟨Z471,Z4137,Z471,Z471⟩,(R u85 Z1168 85),(R u101 Z2000 101),(R u121 Z2934 121)⟩,⟨(R Z586 u28 28),Z1341,(R Z2220 u108 108),Z3306⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,Z795,(R u15 Z1570 15),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z297 u69 69),Z3878,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1016,(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2802 u117 117)⟩,⟨Z492,Z1205,(R u100 Z2049 100),(R u121 Z2981 121)⟩,⟨(R u15 Z619 15),(R u21 Z1452 21),Z2332,Z3331⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3670,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z827 u79 79),(R (R Z1632 u28 28) u64 64),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z372,Z3943,Z372,Z372⟩,(R u21 Z1078 21),(R u37 Z1907 37),(R (R Z2856 u117 117) u127 127)⟩,⟨Z511,Z1228,(R Z2086 u33 33),Z3178⟩,⟨Z683,Z1504,Z2353,Z3434⟩⟩,⟨⟨⟨Z155,Z3749,Z155,Z155⟩,Z929,Z1729,(R u52 Z2600 52)⟩,⟨⟨(R u65 Z434 65),Z4058,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1129,Z1957,Z2901⟩,⟨(R u15 Z531 15),(R u121 Z1280 121),(R Z2164 u108 108),Z3202⟩,⟨Z712,Z1529,Z2374,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u15 Z783 15),Z1554,(R u63 (R u15 Z2401 15) 63)⟩,⟨⟨Z258,Z3830,Z258,Z258⟩,Z981,(R u100 Z1798 100),Z2771⟩,⟨⟨Z475,Z4152,Z475,Z475⟩,Z1180,Z2020,(R u121 Z2938 121)⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1366 u28 28) u59 59),(R u37 Z2278 37),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,Z815,Z1580,Z2464⟩,⟨⟨(R u15 Z308 15),Z3882,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1037 u92 92) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u63 Z2811 63)⟩,⟨Z498,Z1216,Z2053,(R u121 Z3041 121)⟩,⟨Z650,Z1470,Z2339,Z3341⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R u65 Z118 65),(R u65 Z118 65)⟩,Z897,Z1641,(R u52 Z2553 52)⟩,⟨⟨Z400,Z3952,Z400,Z400⟩,(R u21 Z1085 21),(R u37 Z1912 37),Z2862⟩,⟨Z516,Z1235,(R u121 Z2102 121),(R Z3182 u64 64)⟩,⟨Z689,Z1513,Z2359,Z3445⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3760,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z934 u81 81),(R u100 Z1749 100),(R Z2641 u116 116)⟩,⟨⟨(R u65 Z443 65),Z4070,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1133 21),(R u37 Z1962 37),Z2909⟩,⟨Z546,(R Z1309 u28 28),Z2168,Z3207⟩,⟨Z720,Z1536,Z2380,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3578,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u15 Z787 15),(R u15 Z1559 15),(R (R Z2431 u79 79) u127 127)⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,(R Z985 u81 81),Z1808,Z2792⟩,⟨Z479,Z1191,(R Z2034 u36 36),(R u121 Z2942 121)⟩,⟨Z602,(R Z1388 u92 92),(R u101 Z2311 101),Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,Z819,(R (R Z1605 u79 79) u127 127),Z2481⟩,⟨⟨Z333,Z3896,Z333,Z333⟩,(R u21 Z1044 21),(R u37 Z1879 37),(R u63 Z2824 63)⟩,⟨Z502,Z1220,Z2057,(R u57 Z3112 57)⟩,⟨(R (R Z666 u69 69) u79 79),(R u85 Z1487 85),Z2343,Z3385⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z906 u17 17),Z1652,(R Z2588 u116 116)⟩,⟨⟨Z404,Z3959,Z404,Z404⟩,(R u85 Z1106 85),(R u101 Z1934 101),Z2887⟩,⟨Z520,(R u57 Z1248 57),(R (R Z2138 u44 44) u58 58),Z3188⟩,⟨Z695,Z1517,Z2366,Z3452⟩⟩,⟨⟨⟨Z178,Z3764,Z178,Z178⟩,Z945,(R u100 Z1753 100),(R Z2645 u116 116)⟩,⟨⟨Z459,Z4114,Z459,Z459⟩,(R u21 Z1144 21),(R u37 Z1974 37),(R u57 Z2925 57)⟩,⟨Z558,(R Z1313 u58 58),(R (R Z2193 u44 44) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u15 Z730 15),Z1540,(R u15 Z2386 15),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3602,(R u1 Z44 1),(R u1 Z44 1)⟩,Z791,(R u63 (R u15 Z1563 15) 63),Z2435⟩,⟨⟨Z291,Z3873,Z291,Z291⟩,Z992,(R Z1817 u97 97),Z2796⟩,⟨Z486,Z1199,Z2045,(R u121 Z2977 121)⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1392 u92 92),(R u101 Z2322 101),Z3325⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3663,(R u1 Z90 1),(R u1 Z90 1)⟩,Z823,(R (R Z1628 u28 28) u64 64),Z2485⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3922,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u85 Z1066 85),(R u101 Z1895 101),Z2839⟩,⟨Z506,Z1224,(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨Z677,Z1496,Z2347,Z3412⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,Z923,Z1656,Z2592⟩,⟨⟨(R u1 Z415 1),(R (R Z4047 u60 60) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1110 85),(R u101 Z1938 101),Z2894⟩,⟨(R u15 Z525 15),(R u121 Z1268 121),(R (R Z2143 u44 44) u58 58),Z3198⟩,⟨Z701,Z1521,Z2370,Z3460⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3799,(R u100 Z182 100),(R u100 Z182 100)⟩,Z967,Z1758,(R u52 Z2654 52)⟩,⟨⟨Z465,(R (R Z4121 u60 60) u124 124),Z465,Z465⟩,(R u85 Z1158 85),(R u101 Z1995 101),(R u121 Z2930 121)⟩,⟨(R Z564 u79 79),(R Z1337 u92 92),Z2215,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u15 Z748 15),Z1544,(R u63 Z2390 63),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3566,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u15 Z780 15),Z1550,(R u63 (R u15 Z2398 15) 63)⟩,⟨⟨(R u100 Z187 100),Z3823,(R u100 Z187 100),(R u100 Z187 100)⟩,Z972,(R (R Z1788 u33 33) u36 36),Z2767⟩,⟨⟨Z472,(R (R Z4138 u60 60) u124 124),Z472,Z472⟩,(R u85 Z1169 85),Z2009,(R u121 Z2935 121)⟩,⟨(R Z587 u44 44),(R (R Z1363 u28 28) u59 59),(R Z2221 u108 108),Z3310⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,Z796,(R u63 Z1571 63),(R Z2459 u64 64)⟩,⟨⟨(R Z298 u69 69),Z3879,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1018,(R (R u100 Z1866 100) u108 108),(R Z2803 u117 117)⟩,⟨Z495,Z1213,(R u100 Z2050 100),(R u121 Z2982 121)⟩,⟨(R u15 Z621 15),(R u21 Z1455 21),Z2333,Z3333⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,(R u65 Z115 65),(R u65 Z115 65)⟩,Z883,Z1635,(R u121 Z2516 121)⟩,⟨⟨Z379,Z3944,Z379,Z379⟩,(R u21 Z1080 21),(R u37 Z1909 37),(R (R Z2858 u117 117) u127 127)⟩,⟨Z512,Z1229,(R u121 Z2093 121),(R (R Z3179 u58 58) u64 64)⟩,⟨Z684,Z1507,Z2354,Z3436⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,(R Z930 u81 81),Z1732,Z2606⟩,⟨⟨(R u65 Z437 65),Z4061,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1130 21),Z1958,(R Z2906 u116 116)⟩,⟨Z532,Z1288,(R Z2165 u108 108),Z3204⟩,⟨Z713,Z1530,Z2375,Z3506⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3574,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u15 Z784 15),(R u15 Z1556 15),(R u63 (R u15 Z2402 15) 63)⟩,⟨⟨Z261,Z3833,Z261,Z261⟩,Z982,(R u100 Z1799 100),(R Z2776 u53 53)⟩,⟨⟨Z476,(R (R Z4162 u60 60) u124 124),Z476,Z476⟩,Z1182,Z2025,(R u121 Z2939 121)⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1367 u59 59),(R u37 Z2287 37),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,Z816,Z1584,Z2465⟩,⟨⟨(R u15 Z309 15),Z3883,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1039 u92 92) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u63 Z2814 63)⟩,⟨Z499,Z1217,(R u100 Z2054 100),Z3105⟩,⟨Z651,(R u85 Z1475 85),Z2340,Z3351⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R u65 Z125 65),(R u65 Z125 65)⟩,Z898,Z1642,(R u52 Z2557 52)⟩,⟨⟨Z401,Z3954,Z401,Z401⟩,(R u85 Z1103 85),(R u37 Z1913 37),(R u52 Z2865 52)⟩,⟨(R u15 Z517 15),(R u57 Z1239 57),(R u121 Z2106 121),(R Z3183 u58 58)⟩,⟨Z690,Z1514,Z2361,Z3446⟩⟩,⟨⟨⟨Z175,Z3761,Z175,Z175⟩,Z936,(R u100 Z1750 100),(R Z2642 u116 116)⟩,⟨⟨(R u65 Z446 65),Z4071,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R Z2910 u116 116)⟩,⟨Z547,(R (R Z1310 u28 28) u58 58),(R Z2169 u108 108),Z3208⟩,⟨Z721,Z1537,Z2382,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3579,(R u1 Z39 1),(R u1 Z39 1)⟩,Z788,(R u63 Z1560 63),(R (R Z2432 u79 79) u127 127)⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,(R Z988 u81 81),Z1809,Z2793⟩,⟨Z480,Z1193,(R u100 Z2042 100),(R u121 Z2943 121)⟩,⟨(R Z612 u92 92),(R Z1389 u92 92),(R u101 Z2313 101),Z3321⟩⟩,⟨⟨⟨Z87,Z3645,Z87,Z87⟩,Z820,Z1606,(R Z2482 u108 108)⟩,⟨⟨Z336,Z3909,Z336,Z336⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u63 Z2826 63)⟩,⟨Z503,Z1221,Z2061,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R (R Z668 u69 69) u79 79),(R u85 Z1488 85),Z2344,Z3395⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R u65 Z129 65),(R u65 Z129 65)⟩,Z920,(R Z1653 u92 92),(R Z2589 u116 116)⟩,⟨⟨Z405,Z4018,Z405,Z405⟩,(R u85 Z1107 85),(R u101 Z1935 101),Z2888⟩,⟨Z521,(R u57 Z1251 57),(R (R Z2140 u44 44) u58 58),Z3192⟩,⟨Z697,Z1518,Z2367,Z3454⟩⟩,⟨⟨⟨Z179,Z3769,Z179,Z179⟩,Z954,(R u100 Z1754 100),Z2646⟩,⟨⟨Z460,Z4115,Z460,Z460⟩,(R u21 Z1145 21),(R u101 Z1985 101),(R u57 Z2926 57)⟩,⟨(R Z559 u79 79),(R (R Z1314 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u15 Z734 15),Z1541,Z2387,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,Z792,(R u15 Z1565 15),Z2437⟩,⟨⟨Z293,Z3874,Z293,Z293⟩,(R u52 Z996 52),(R u100 Z1845 100),Z2797⟩,⟨Z488,Z1200,Z2046,(R u121 Z2978 121)⟩,⟨(R (R Z616 u92 92) u108 108),Z1393,Z2325,Z3327⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3665,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z824 u79 79),(R (R Z1629 u28 28) u64 64),(R Z2486 u108 108)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3929,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2842⟩,⟨Z507,Z1225,(R u57 Z2074 57),(R u121 Z3150 121)⟩,⟨Z678,Z1500,Z2348,Z3417⟩⟩,⟨⟨⟨Z146,Z3735,Z146,Z146⟩,Z924,(R Z1657 u92 92),(R Z2593 u116 116)⟩,⟨⟨(R u1 Z417 1),Z4054,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1111 85),(R u101 Z1939 101),Z2895⟩,⟨Z528,(R u121 Z1271 121),Z2150,Z3199⟩,⟨Z708,Z1524,Z2371,Z3463⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3800,(R u100 Z183 100),(R u100 Z183 100)⟩,Z968,(R Z1763 u97 97),(R u52 Z2660 52)⟩,⟨⟨Z466,Z4122,Z466,Z466⟩,(R u85 Z1159 85),(R u101 Z1996 101),(R u121 Z2931 121)⟩,⟨Z565,(R Z1338 u92 92),(R Z2217 u108 108),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u15 Z749 15),Z1545,(R u15 Z2391 15),Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u15 Z781 15),Z1551,(R u63 Z2399 63)⟩,⟨⟨Z188,Z3825,Z188,Z188⟩,Z979,(R u100 Z1796 100),Z2768⟩,⟨⟨Z473,(R (R Z4145 u60 60) u124 124),Z473,Z473⟩,(R u85 Z1170 85),Z2011,(R u121 Z2936 121)⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1364 u28 28) u59 59),Z2222,(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,Z797,(R u63 (R u15 Z1572 15) 63),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,Z1027,(R (R u100 Z1867 100) u116 116),(R Z2804 u117 117)⟩,⟨Z496,Z1214,Z2051,(R u121 Z3039 121)⟩,⟨(R u15 Z622 15),(R u21 Z1458 21),Z2335,Z3337⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R u65 Z116 65),(R u65 Z116 65)⟩,Z894,Z1636,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z396,Z3945,Z396,Z396⟩,(R u21 Z1081 21),(R u37 Z1910 37),Z2859⟩,⟨(R u15 Z513 15),Z1230,(R u121 Z2096 121),(R (R Z3180 u58 58) u64 64)⟩,⟨Z687,Z1511,Z2356,Z3437⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3758,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z932 u81 81),(R (R Z1734 u33 33) u36 36),Z2632⟩,⟨⟨(R u65 Z440 65),(R (R Z4062 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1131 21),(R u37 Z1959 37),(R Z2907 u116 116)⟩,⟨Z541,Z1293,(R Z2166 u108 108),Z3205⟩,⟨Z718,Z1532,Z2377,Z3508⟩⟩⟩,⟨⟨⟨⟨Z35,Z3575,Z35,Z35⟩,(R u15 Z785 15),(R u63 Z1557 63),Z2409⟩,⟨⟨Z262,Z3835,Z262,Z262⟩,(R Z983 u81 81),(R u100 Z1800 100),Z2790⟩,⟨⟨Z477,(R (R Z4165 u60 60) u124 124),Z477,Z477⟩,Z1187,Z2026,(R u121 Z2940 121)⟩,⟨Z592,Z1379,Z2299,Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,Z817,(R Z1601 u127 127),Z2470⟩,⟨⟨(R Z323 u5 5),Z3885,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1873 37),(R u63 Z2815 63)⟩,⟨Z500,Z1218,(R u100 Z2055 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z654,(R u85 Z1481 85),Z2341,Z3378⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,Z901,Z1646,(R Z2566 u58 58)⟩,⟨⟨Z402,Z3957,Z402,Z402⟩,(R u85 Z1104 85),(R u101 Z1932 101),Z2869⟩,⟨(R u15 Z518 15),(R u57 Z1242 57),(R u121 Z2109 121),(R (R Z3184 u58 58) u64 64)⟩,⟨Z691,Z1515,Z2362,Z3447⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3762,(R u100 Z176 100),(R u100 Z176 100)⟩,Z941,(R u100 Z1751 100),(R Z2643 u116 116)⟩,⟨⟨(R u65 Z447 65),Z4072,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1141 21),(R u37 Z1970 37),(R Z2911 u116 116)⟩,⟨Z548,(R (R Z1311 u28 28) u58 58),Z2170,Z3209⟩,⟨Z722,Z1538,Z2383,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,Z789,(R u15 Z1561 15),(R (R Z2433 u79 79) u127 127)⟩,⟨⟨Z288,Z3866,Z288,Z288⟩,Z989,Z1810,Z2794⟩,⟨Z481,Z1196,(R u100 Z2043 100),(R u121 Z2944 121)⟩,⟨(R Z613 u108 108),(R Z1390 u92 92),(R u101 Z2316 101),Z3322⟩⟩,⟨⟨⟨Z88,Z3651,Z88,Z88⟩,Z821,Z1609,(R Z2483 u108 108)⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R (R Z3915 u60 60) u124 124),(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u85 Z1060 85),(R u101 Z1889 101),(R Z2829 u53 53)⟩,⟨Z504,Z1222,Z2064,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R (R Z670 u69 69) u79 79),(R u85 Z1490 85),Z2345,Z3399⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R u65 Z130 65),(R u65 Z130 65)⟩,Z921,(R Z1654 u92 92),(R Z2590 u116 116)⟩,⟨⟨Z406,(R (R Z4031 u60 60) u124 124),Z406,Z406⟩,(R u85 Z1108 85),(R u101 Z1936 101),Z2889⟩,⟨Z522,(R Z1256 u17 17),(R (R Z2141 u44 44) u58 58),Z3195⟩,⟨Z698,Z1519,Z2368,Z3456⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3776,(R u100 Z180 100),(R u100 Z180 100)⟩,Z956,Z1755,(R u52 Z2648 52)⟩,⟨⟨Z462,Z4116,Z462,Z462⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R u57 Z2928 57)⟩,⟨(R Z560 u79 79),(R Z1335 u92 92),(R (R Z2195 u44 44) u59 59),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u15 Z736 15),Z1542,(R u63 Z2388 63),Z3524⟩⟩⟩,⟨⟨⟨⟨Z61,Z3614,Z61,Z61⟩,Z793,(R u63 Z1566 63),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z295 u69 69),Z3875,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u52 Z1005 52),(R u100 Z1848 100),Z2798⟩,⟨Z489,Z1201,Z2047,(R u121 Z2979 121)⟩,⟨(R (R Z617 u92 92) u108 108),Z1447,Z2329,Z3328⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3666,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z825 u79 79),(R Z1630 u64 64),(R Z2487 u108 108)⟩,⟨⟨Z353,Z3933,Z353,Z353⟩,Z1076,Z1905,Z2851⟩,⟨Z508,Z1226,(R u57 Z2076 57),(R (R Z3155 u117 117) u127 127)⟩,⟨Z680,Z1501,Z2349,Z3432⟩⟩,⟨⟨⟨Z149,Z3742,Z149,Z149⟩,Z925,(R Z1658 u92 92),Z2594⟩,⟨⟨(R u1 Z421 1),Z4056,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1112 85),(R u101 Z1940 101),Z2899⟩,⟨(R u15 Z529 15),(R u121 Z1274 121),Z2161,Z3200⟩,⟨Z710,Z1525,Z2372,Z3465⟩⟩,⟨⟨⟨Z184,Z3810,Z184,Z184⟩,Z969,Z1765,(R (R u52 (R Z2672 u36 36) 52) u60 60)⟩,⟨⟨Z469,Z4124,Z469,Z469⟩,(R u85 Z1166 85),(R u101 Z1998 101),(R u121 Z2932 121)⟩,⟨Z566,Z1339,(R Z2218 u108 108),Z3304⟩,⟨Z777,Z1546,(R u63 (R u15 Z2392 15) 63),Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u15 Z782 15),Z1553,(R u15 Z2400 15)⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,Z980,(R u100 Z1797 100),Z2770⟩,⟨⟨Z474,(R (R Z4151 u60 60) u124 124),Z474,Z474⟩,(R u85 Z1171 85),Z2019,(R u121 Z2937 121)⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1365 u28 28) u59 59),Z2276,(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,Z814,(R u63 (R u15 Z1573 15) 63),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u15 Z305 15),Z3881,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1036 u92 92),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2806⟩,⟨Z497,Z1215,Z2052,(R u121 Z3040 121)⟩,⟨(R Z643 u5 5),(R u21 Z1461 21),Z2336,Z3339⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R u65 Z117 65),(R u65 Z117 65)⟩,Z896,Z1640,Z2541⟩,⟨⟨Z399,Z3950,Z399,Z399⟩,(R u21 Z1083 21),(R u37 Z1911 37),(R u52 Z2860 52)⟩,⟨Z515,Z1231,(R u121 Z2100 121),(R (R Z3181 u58 58) u64 64)⟩,⟨Z688,Z1512,Z2358,Z3439⟩⟩,⟨⟨⟨Z173,Z3759,Z173,Z173⟩,(R Z933 u81 81),(R (R Z1735 u33 33) u36 36),Z2639⟩,⟨⟨(R u65 Z441 65),Z4068,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1132 21),(R u37 Z1961 37),(R Z2908 u116 116)⟩,⟨Z542,Z1305,(R Z2167 u108 108),Z3206⟩,⟨Z719,Z1533,Z2379,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3577,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u15 Z786 15),Z1558,Z2413⟩,⟨⟨(R Z270 u5 5),Z3840,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z984 u81 81),(R u100 Z1801 100),Z2791⟩,⟨Z478,Z1190,Z2031,(R u121 Z2941 121)⟩,⟨Z596,Z1384,(R u101 Z2304 101),Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,Z818,(R (R Z1603 u79 79) u127 127),Z2471⟩,⟨⟨Z332,Z3886,Z332,Z332⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1875 37),(R u63 Z2823 63)⟩,⟨Z501,Z1219,(R u100 Z2056 100),(R u57 Z3111 57)⟩,⟨(R (R Z665 u69 69) u79 79),(R u85 Z1482 85),Z2342,Z3384⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R u65 Z127 65),(R u65 Z127 65)⟩,Z903,Z1648,Z2586⟩,⟨⟨Z403,(R (R Z3958 u60 60) u124 124),Z403,Z403⟩,(R u85 Z1105 85),(R u101 Z1933 101),(R Z2883 u64 64)⟩,⟨(R u15 Z519 15),(R u57 Z1245 57),Z2117,Z3186⟩,⟨Z694,Z1516,Z2365,Z3449⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3763,(R u100 Z177 100),(R u100 Z177 100)⟩,Z944,(R u100 Z1752 100),(R Z2644 u116 116)⟩,⟨⟨Z455,(R (R Z4076 u60 60) u124 124),Z455,Z455⟩,(R u21 Z1142 21),(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨Z554,(R (R Z1312 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3210⟩,⟨Z723,Z1539,(R u63 Z2385 63),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3598,(R u1 Z43 1),(R u1 Z43 1)⟩,Z790,(R u63 Z1562 63),(R (R Z2434 u79 79) u127 127)⟩,⟨⟨Z290,Z3868,Z290,Z290⟩,Z990,Z1811,Z2795⟩,⟨Z484,Z1197,(R u100 Z2044 100),(R u121 Z2945 121)⟩,⟨(R (R Z614 u92 92) u108 108),(R Z1391 u92 92),(R u101 Z2317 101),Z3323⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3661,(R u1 Z89 1),(R u1 Z89 1)⟩,Z822,(R Z1627 u28 28),(R Z2484 u108 108)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z3918,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u85 Z1062 85),(R u101 Z1891 101),Z2838⟩,⟨Z505,Z1223,(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨Z671,(R u85 Z1493 85),Z2346,Z3410⟩⟩,⟨⟨⟨Z139,Z3722,Z139,Z139⟩,Z922,(R Z1655 u92 92),(R Z2591 u116 116)⟩,⟨⟨(R u1 Z408 1),Z4039,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1109 85),(R u101 Z1937 101),Z2893⟩,⟨(R u15 Z524 15),(R u121 Z1265 121),(R Z2142 u58 58),Z3196⟩,⟨Z700,Z1520,Z2369,Z3458⟩⟩,⟨⟨⟨Z181,Z3794,Z181,Z181⟩,(R Z959 u17 17),Z1757,(R u52 Z2651 52)⟩,⟨⟨Z463,Z4117,Z463,Z463⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z562,(R Z1336 u92 92),(R Z2196 u59 59),(R (R u63 Z3235 63) u64 64)⟩,⟨(R u15 Z747 15),Z1543,(R u15 Z2389 15),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,Z794,(R u63 (R u15 Z1569 15) 63),(R Z2457 u44 44)⟩,⟨⟨(R Z296 u69 69),Z3876,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1010 u28 28),(R u100 Z1851 100),Z2799⟩,⟨Z491,Z1202,(R u100 Z2048 100),(R u121 Z2980 121)⟩,⟨Z618,(R u21 Z1449 21),Z2330,Z3329⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3668,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z826 u79 79),(R (R Z1631 u28 28) u64 64),(R u57 Z2490 57)⟩,⟨⟨Z363,(R (R Z3937 u60 60) u124 124),Z363,Z363⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R (R Z2853 u117 117) u127 127)⟩,⟨Z510,Z1227,(R u57 Z2080 57),Z3158⟩,⟨Z681,Z1503,Z2351,Z3433⟩⟩,⟨⟨⟨Z152,Z3746,Z152,Z152⟩,Z927,Z1712,(R u52 Z2598 52)⟩,⟨⟨Z429,Z4057,Z429,Z429⟩,Z1128,(R u101 Z1941 101),Z2900⟩,⟨(R u15 Z530 15),(R u121 Z1277 121),Z2163,Z3201⟩,⟨Z711,Z1527,Z2373,Z3467⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3816,(R u100 Z185 100),(R u100 Z185 100)⟩,Z970,Z1782,Z2753⟩,⟨⟨Z470,(R (R Z4130 u60 60) u124 124),Z470,Z470⟩,(R u85 Z1167 85),(R u101 Z1999 101),(R u121 Z2933 121)⟩,⟨Z576,(R Z1340 u92 92),(R Z2219 u108 108),Z3305⟩,⟨(R u15 Z778 15),Z1547,(R u63 Z2394 63),Z3563⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
