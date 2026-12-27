import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2742400 : Store4 := (node (node (node (node (node (lf 2113542) (lf 12953526441) (lf 69825498701911) (lf 3178801)) (node (lf 1252047979033059334) (lf 106115557105825) (lf 9076870068535266394310) (lf 1572928)) (node (lf 127005875298439) (lf 181425459019852) (lf 131407143362735) (lf 127005875298439)) (node (lf 35737416622121) (lf 1728595) (lf 139105067180253) (lf 35737416622121))) (node (node (lf 9597689991) (lf 68723839311931) (lf 1144037465621479630) (lf 3162439)) (node (lf 761869) (lf 125907571875973) (lf 1080992019110461640) (lf 131952670539816)) (node (lf 128105521160357) (lf 15906480325) (lf 9445818464107210014896) (lf 128105521160357)) (node (lf 106114751783081) (lf 52232641470535) (lf 9445881521099733975230) (lf 106114751783081))) (node (node (lf 4899282953) (lf 69823350956091) (lf 9445746397715736690848) (lf 3162463)) (node (lf 1351717) (lf 12027736550504854511622) (lf 13429788191944442740780) (lf 126456722931776)) (node (lf 3288702989) (lf 14966972615) (lf 2056403) (lf 3288702989)) (node (lf 168229171806259) (lf 15101272265) (lf 1157563658807279808) (lf 168229171806259))) (node (node (lf 113811198713999) (lf 140200551866551) (lf 128108474179749) (lf 3309935)) (node (lf 30239321546759) (lf 44535120453701) (lf 69826572574799) (lf 139652339056726)) (node (lf 7449485359) (lf 53331750363153) (lf 8523833435) (lf 7449485359)) (node (lf 34638307581975) (lf 8389369947) (lf 3326231) (lf 34638307581975)))) (node (node (node (lf 9798992004) (lf 8254890043) (lf 12913153249393756520526) (lf 3227955)) (node (lf 117657878806662) (lf 9445602264933595480224) (lf 9076870068535266164902) (lf 1867876)) (node (lf 1035927981531652230) (lf 14631420108) (lf 1144045712428351662) (lf 1035927981531652230)) (node (lf 62125695688721) (lf 1794259) (lf 1153060609606779068) (lf 62125695688721))) (node (node (lf 10134610055) (lf 8389140541) (lf 53332690051153) (lf 3162443)) (node (lf 270353) (lf 15369543813) (lf 1941613) (lf 109963377180726)) (node (lf 8560118009301034123400) (lf 5436465223) (lf 1007715) (lf 8560118009301034123400)) (node (lf 132503030849681) (lf 47834259308566) (lf 141304359002353) (lf 132503030849681))) (node (node (lf 110512261111943) (lf 69823216705591) (lf 194620404039779) (lf 3318163)) (node (lf 11611218085) (lf 127008023060679) (lf 139104396091597) (lf 117661166649416)) (node (lf 7315365933) (lf 16040714383) (lf 1728691) (lf 7315365933)) (node (lf 12550856883) (lf 6376087635) (lf 3227907) (lf 12550856883))) (node (node (lf 1771031555610981269512) (lf 1144019321196298414) (lf 1044961022799544484) (lf 3219847)) (node (lf 56628540137479) (lf 40136872591368) (lf 13503584177088541540430) (lf 139653010145376)) (node (lf 4058562945784431820814) (lf 123709085573321) (lf 16980598971) (lf 4058562945784431820814)) (node (lf 34088551759894) (lf 8389369933) (lf 3326245) (lf 34088551759894)))) (node (node (node (lf 882795696314450053) (lf 12819341499) (lf 140202833862875) (lf 3277119)) (node (lf 12483518610) (lf 55530505183301) (lf 128108608659625) (lf 2080894)) (node (lf 26940786663433) (lf 7315529805) (lf 62129722499121) (lf 26940786663433)) (node (lf 62126769446957) (lf 14698569875) (lf 69826438225983) (lf 62126769446957))) (node (node (lf 13356032135) (lf 16980091067) (lf 53332622835744) (lf 3293515)) (node (lf 6510092321) (lf 56630151028807) (lf 68727060930637) (lf 126456051843126)) (node (lf 163831125229612) (lf 7449731143) (lf 811059) (lf 163831125229612)) (node (lf 132504104607917) (lf 8191327264458147414166) (lf 141304358904001) (lf 132504104607917))) (node (node (lf 110512261177481) (lf 11732696719620923932718) (lf 59930162520101) (lf 3244397)) (node (lf 15369314469) (lf 118211393151111) (lf 139104127590573) (lf 131954818023496)) (node (lf 15906250925) (lf 62127843434569) (lf 17114783927) (lf 15906250925)) (node (lf 12685090981) (lf 14967087323) (lf 3326211) (lf 12685090981))) (node (node (lf 10403111059) (lf 35738289143840) (lf 56631493189671) (lf 109960827043856)) (node (lf 100617059377319) (lf 128106595147973) (lf 140203907735783) (lf 131956831289446)) (node (lf 12819226791) (lf 123709085556937) (lf 1144052860663316666) (lf 12819226791)) (node (lf 9076653869361651925158) (lf 16980386013) (lf 3309863) (lf 9076653869361651925158)))) (node (node (node (lf 1543626759) (lf 16845856923) (lf 140202699612375) (lf 3195205)) (node (lf 270349) (lf 125907840344261) (lf 132506789388489) (lf 117659019165736)) (node (lf 26391030841352) (lf 3984911095072614285324) (lf 62129655382064) (lf 26391030841352)) (node (lf 62126769446929) (lf 14497235140) (lf 69826371108926) (lf 62126769446929))) (node (node (lf 40134925950983) (lf 16980091053) (lf 123709622460577) (lf 3244369)) (node (lf 53330676293649) (lf 56630687948871) (lf 68726792429613) (lf 109964048269376)) (node (lf 12483674284) (lf 4058707078566841466894) (lf 2023651) (lf 12483674284)) (node (lf 132503030800529) (lf 9076798001593970114710) (lf 141304224555201) (lf 132503030800529))) (node (node (lf 112161729912964) (lf 140200686117051) (lf 59380406698020) (lf 3211631)) (node (lf 1026915284316102788) (lf 1035941177416278150) (lf 1957999) (lf 125358687682646)) (node (lf 15906218125) (lf 62127843418185) (lf 2056315) (lf 15906218125)) (node (lf 12617924772) (lf 9224371956933029675162) (lf 3162383) (lf 12617924772))) (node (node (lf 3691175943) (lf 106115691421873) (lf 56631426072614) (lf 131951059927056)) (node (lf 127005875314855) (lf 8560226109437932765320) (lf 140203907735727) (lf 139654083887216)) (node (lf 16040583343) (lf 132505178546321) (lf 68727664902204) (lf 16040583343)) (node (lf 9076653868811560468630) (lf 1826911) (lf 3244331) (lf 9076653868811560468630))))) (node (node (node (node (lf 1106053) (lf 105565532897448) (lf 69825498701903) (lf 3211569)) (node (lf 118209782145171) (lf 106115288670369) (lf 9076870068535266394278) (lf 1638472)) (node (lf 819750800968704134) (lf 1695949) (lf 140203773255855) (lf 819750800968704134)) (node (lf 26941189333009) (lf 6107619411) (lf 139105067180221) (lf 26941189333009))) (node (node (lf 10134560903) (lf 8389107771) (lf 1144037465621446862) (lf 3211591)) (node (lf 761917) (lf 15369609413) (lf 1049465172316979368) (lf 138549740404776)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 9445818464107209818288) (lf 6789194545579406164104)) (node (lf 132503030849705) (lf 52232641372183) (lf 9445881521099197104318) (lf 132503030849705))) (node (node (lf 9740205152083120300038) (lf 35738356211759) (lf 9445746396616225063072) (lf 3211615)) (node (lf 55528357437477) (lf 118211393167559) (lf 139104396091621) (lf 131954281152576)) (node (lf 7315267629) (lf 16040714439) (lf 2056371) (lf 7315267629)) (node (lf 1499315) (lf 123159866687688) (lf 3162371) (lf 1499315))) (node (node (lf 95667176464518) (lf 140200551833775) (lf 130307497435301) (lf 3342703)) (node (lf 56628540153895) (lf 40136939708425) (lf 69826572574767) (lf 125359358771296)) (node (lf 4228243495) (lf 62127843385361) (lf 8523833403) (lf 4228243495)) (node (lf 34088551858214) (lf 68725987057741) (lf 3178789) (lf 34088551858214)))) (node (node (node (lf 11074084997) (lf 4228341811) (lf 12913288357932669026382) (lf 3277107)) (node (lf 188425) (lf 9445602264933327044768) (lf 9076870067985174806694) (lf 1884262)) (node (lf 1384489) (lf 1679437) (lf 1974385) (lf 1384489)) (node (lf 35737416605737) (lf 1728659) (lf 1139548160517701820) (lf 35737416605737))) (node (node (lf 13355835527) (lf 8389107757) (lf 53332690051105) (lf 3195211)) (node (lf 532513) (lf 1026932878649892996) (lf 68727060930661) (lf 117659958689846)) (node (lf 8560118009301034107016) (lf 6376005711) (lf 1007699) (lf 8560118009301034107016)) (node (lf 106114751766697) (lf 51682885550102) (lf 141304359002337) (lf 106114751766697))) (node (node (lf 92918464454789) (lf 69823216672815) (lf 15504023779) (lf 3195235)) (node (lf 95119098552453) (lf 118210990497927) (lf 139104396091565) (lf 123158724870216)) (node (lf 3984766962290204639244) (lf 8781650092566125265038) (lf 1126035161941164210) (lf 3984766962290204639244)) (node (lf 12282388627) (lf 8255168603) (lf 3252619) (lf 12282388627))) (node (node (lf 2951623176328392572936) (lf 1581121) (lf 1062975421309026468) (lf 1179664)) (node (lf 10846928735012546469894) (lf 43985364631560) (lf 13503521126143398363182) (lf 126459138850916)) (node (lf 11879702695) (lf 132505178595529) (lf 17114816731) (lf 11879702695)) (node (lf 101717107859607) (lf 15101305051) (lf 3211559) (lf 101717107859607)))) (node (node (node (lf 1543577607) (lf 16845873339) (lf 123710025162959) (lf 3326271)) (node (lf 14631256219) (lf 178125984563269) (lf 132506789404873) (lf 100066832859176)) (node (lf 26940786647049) (lf 6241755205) (lf 62129789829200) (lf 26940786647049)) (node (lf 35737416572945) (lf 14832836819) (lf 69827176546398) (lf 35737416572945))) (node (node (lf 1122313) (lf 12953559213) (lf 53332488618016) (lf 3342667)) (node (lf 4362346513) (lf 56630687899719) (lf 68727060930605) (lf 131953610063926)) (node (lf 1433773) (lf 5302181903) (lf 679987) (lf 1433773)) (node (lf 132503030833297) (lf 9076798002144061571222) (lf 141304358772929) (lf 132503030833297))) (node (node (lf 900799099506311300) (lf 11732696719620923899950) (lf 55531981545509) (lf 3309933)) (node (lf 125905424130181) (lf 127007486173319) (lf 1080994217999302828) (lf 138551887888456)) (node (lf 12684992677) (lf 62128917192783) (lf 16577781975) (lf 12684992677)) (node (lf 103366442500260) (lf 16846135515) (lf 3350935) (lf 103366442500260))) (node (node (lf 14161207443) (lf 292768064666468384) (lf 61029808136231) (lf 117657408552976)) (node (lf 96218610196615) (lf 128106595147913) (lf 132507192058063) (lf 138553901154406)) (node (lf 11745419407) (lf 132505178579145) (lf 2072701) (lf 11745419407)) (node (lf 9076653869361651925142) (lf 139103322218701) (lf 3326247) (lf 9076653869361651925142)))) (node (node (node (lf 2617434119) (lf 9224227824150620029082) (lf 140202699579599) (lf 3227973)) (node (lf 499745) (lf 112713432342661) (lf 132506789388457) (lf 123156577386536)) (node (lf 26391030824968) (lf 14832771277) (lf 132507192107185) (lf 26391030824968)) (node (lf 91880723694654925561987088) (lf 14765670596) (lf 140204578824415) (lf 91880723694654925561987088))) (node (node (lf 2751602697) (lf 1135012671898730668) (lf 9445746397716005191888) (lf 3293521)) (node (lf 123708011454609) (lf 56630687883271) (lf 68726792233005) (lf 117660629778496)) (node (lf 1417261) (lf 14027448519) (lf 2023635) (lf 1417261)) (node (lf 132504104607889) (lf 15101272279) (lf 141303419248833) (lf 132504104607889))) (node (node (lf 1216014781417381894) (lf 106115691372719) (lf 55531914428452) (lf 3244399)) (node (lf 1368103) (lf 1035945575462789254) (lf 69826572574823) (lf 126458199326806)) (node (lf 1433647) (lf 62128917192781) (lf 8523849851) (lf 1433647)) (node (lf 12617973924) (lf 1810525) (lf 3211535) (lf 12617973924))) (node (node (lf 5838659591) (lf 106115691323553) (lf 60480052314150) (lf 139647641436176)) (node (lf 127004935774343) (lf 8560262142083443769480) (lf 132507191861423) (lf 139654889193596)) (node (lf 16040452239) (lf 132506252353681) (lf 68727664771132) (lf 16040452239)) (node (lf 12953526455) (lf 53332690034775) (lf 3260715) (lf 12953526455))))) (node (node (node (node (lf 1204357) (lf 4228358203) (lf 69825364451415) (lf 3326257)) (node (lf 118209782145159) (lf 9445602264933595545776) (lf 8781695141208057757862) (lf 1753174)) (node (lf 1035927981531660455) (lf 1794253) (lf 1080995317645164718) (lf 1035927981531660455)) (node (lf 62125695688745) (lf 185823505596499) (lf 1153060609606910172) (lf 62125695688745))) (node (node (lf 11208302727) (lf 4362575917) (lf 1144036915530088654) (lf 3227975)) (node (lf 414364153214615564) (lf 13758931077) (lf 1080992019110232232) (lf 139649252048936)) (node (lf 8560118009301034123428) (lf 15906480269) (lf 9445818464106941382832) (lf 8560118009301034123428)) (node (lf 106114751783057) (lf 51682885648454) (lf 9445881518900173848766) (lf 106114751783057))) (node (node (lf 92918464454791) (lf 69823350956087) (lf 1859683) (lf 3277151)) (node (lf 160531650773029) (lf 127007486189767) (lf 132507057823949) (lf 138551351017536)) (node (lf 4094009381) (lf 13893165199) (lf 1859795) (lf 4094009381)) (node (lf 1532083) (lf 6376104027) (lf 3187075) (lf 1532083))) (node (node (lf 1187857) (lf 864796144299327662) (lf 1062977070778040516) (lf 3252619)) (node (lf 56627600613383) (lf 44535120453641) (lf 69826438291535) (lf 126458870415456)) (node (lf 7449468967) (lf 101553310987325458780586000) (lf 17114833147) (lf 7449468967)) (node (lf 34088551858198) (lf 6510321741) (lf 3227941) (lf 34088551858198)))) (node (node (node (lf 13221568645) (lf 8254906427) (lf 12913288357382577635406) (lf 3162431)) (node (lf 2147663880) (lf 9445602263833815416992) (lf 132506789404901) (lf 1966192)) (node (lf 26940786663461) (lf 5436448837) (lf 62129856946257) (lf 26940786663461)) (node (lf 62125695672361) (lf 14698602707) (lf 1153060608667254972) (lf 62125695672361))) (node (node (lf 11208417415) (lf 12953559227) (lf 53332622934096) (lf 3244363)) (node (lf 794657) (lf 1630279) (lf 62129722662989) (lf 123157516910646)) (node (lf 483373) (lf 7449747535) (lf 1007667) (lf 483373)) (node (lf 132503030833321) (lf 122609976533143) (lf 141304359002305) (lf 132503030833321))) (node (node (lf 110510650499205) (lf 11732417495893935570990) (lf 15436906723) (lf 3178861)) (node (lf 125905692598437) (lf 127007083520135) (lf 132507057627309) (lf 125357748158536)) (node (lf 11879686309) (lf 1712209) (lf 17114783975) (lf 11879686309)) (node (lf 12550824083) (lf 6376087579) (lf 3260675) (lf 12550824083))) (node (node (lf 7674638247921714299016) (lf 35738356260913) (lf 1062977070777794724) (lf 100065222246416)) (node (lf 10847144907794660253702) (lf 43985364615176) (lf 13503584177088541343790) (lf 131956697071716)) (node (lf 12819243183) (lf 132506252353743) (lf 17114816699) (lf 12819243183)) (node (lf 105015642742935) (lf 16980353243) (lf 3227943) (lf 105015642742935)))) (node (node (node (lf 2617319431) (lf 16845889723) (lf 140202833862871) (lf 3350935)) (node (lf 270363) (lf 178127595208773) (lf 132506789404841) (lf 105564391079976)) (node (lf 26391030841380) (lf 7315497029) (lf 62129789829168) (lf 26391030841380)) (node (lf 62126769446953) (lf 120960776290500) (lf 69827176546366) (lf 62126769446953))) (node (node (lf 2751537159) (lf 16980123837) (lf 123710025212065) (lf 3178833)) (node (lf 6509830161) (lf 47833655336967) (lf 62129722466349) (lf 138550679928886)) (node (lf 1532077) (lf 7449862223) (lf 67076786634802) (lf 1532077)) (node (lf 106114751733905) (lf 9076770979996205891734) (lf 141304224686305) (lf 106114751733905))) (node (node (lf 1207006484530069517) (lf 11732696719070832541742) (lf 59930162274341) (lf 3342701)) (node (lf 15369347237) (lf 127008023044231) (lf 1135039063399170220) (lf 139651399532616)) (node (lf 15906218149) (lf 53331750412305) (lf 16577781943) (lf 15906218149)) (node (lf 12617973938) (lf 16846151899) (lf 3211529) (lf 12617973938))) (node (node (lf 945853788618670227) (lf 35738289045536) (lf 60480052543558) (lf 125353990062096)) (node (lf 127005338443943) (lf 8560262142083443769540) (lf 132507192058031) (lf 139653412798566)) (node (lf 16040452263) (lf 132506252353741) (lf 68727732019261) (lf 16040452263)) (node (lf 9076626847213796245654) (lf 16980353229) (lf 3162411) (lf 9076626847213796245654)))) (node (node (node (lf 4764917767) (lf 1548349) (lf 1008928926708973774) (lf 3293509)) (node (lf 761889) (lf 15369576645) (lf 128108474212521) (lf 125355600674856)) (node (lf 128104984289445) (lf 15906513101) (lf 132507057856721) (lf 128104984289445)) (node (lf 91882494582086001678942224) (lf 14765719748) (lf 9445881521099734106334) (lf 91882494582086001678942224))) (node (node (lf 4899086345) (lf 1564735) (lf 9445746397716005191840) (lf 3162451)) (node (lf 12886220944) (lf 12027664488512367419398) (lf 13429734148748914294828) (lf 123158187999296)) (node (lf 3288703013) (lf 14966989007) (lf 2023603) (lf 3288703013)) (node (lf 1466419) (lf 14564384969) (lf 1157564759124213952) (lf 1466419))) (node (node (lf 1216014783430647814) (lf 140200686117047) (lf 59380406452260) (lf 3260783)) (node (lf 30239724216359) (lf 1035945575865442438) (lf 62129856897103) (lf 131955757547606)) (node (lf 3288719399) (lf 53331750395921) (lf 8389615707) (lf 3288719399)) (node (lf 1499191) (lf 68725987057755) (lf 3211543) (lf 1499191))) (node (node (lf 5838921751) (lf 141300197744801) (lf 128108608413863) (lf 1376296)) (node (lf 127005875364007) (lf 8560262142083443753096) (lf 140203773452495) (lf 127005875364007)) (node (lf 8781505959783715618958) (lf 8855446076609906933904) (lf 68726725247036) (lf 8781505959783715618958)) (node (lf 12416639145) (lf 69825498701915) (lf 3309867) (lf 12416639145))))) (node (node (node (node (lf 1204359) (lf 4094124083) (lf 69825364418639) (lf 3195187)) (node (lf 100065692762246) (lf 9445602264933595545760) (lf 9076843046387410583718) (lf 1835104)) (node (lf 1035923583082487942) (lf 1794255) (lf 1144046262788145326) (lf 1035923583082487942)) (node (lf 62126769446959) (lf 1761491) (lf 1153060609606910140) (lf 62126769446959))) (node (node (lf 13355786375) (lf 68723839311917) (lf 1843297) (lf 3342663)) (node (lf 1318945) (lf 125907840311429) (lf 1080992018976014504) (lf 105565330604086)) (node (lf 8560081976655523119240) (lf 1695823) (lf 9445818463007429755056) (lf 8560081976655523119240)) (node (lf 132504104607919) (lf 51682885648406) (lf 9408965512754617893054) (lf 132504104607919))) (node (node (lf 110510650499207) (lf 69823350956079) (lf 6913040483) (lf 3293535)) (node (lf 160535408902181) (lf 113812943986823) (lf 132507057823917) (lf 139650862661696)) (node (lf 7315234853) (lf 16040845519) (lf 1859763) (lf 7315234853)) (node (lf 1466515) (lf 6241869907) (lf 3195139) (lf 1466515))) (node (node (lf 44532435656713) (lf 1144019871287689390) (lf 1062977070778040484) (lf 3187075)) (node (lf 56628540203047) (lf 43985364631620) (lf 69826438291503) (lf 131956428636256)) (node (lf 7449600047) (lf 101553901283135817486237712) (lf 16980599003) (lf 7449600047)) (node (lf 30239925518358) (lf 8389402717) (lf 3309861) (lf 30239925518358)))) (node (node (node (lf 13221798021) (lf 4501284810151336230938) (lf 123710025195735) (lf 3211583)) (node (lf 6107389979) (lf 1613893) (lf 128108608659657) (lf 2064508)) (node (lf 22542605918217) (lf 6241787981) (lf 62129856716849) (lf 22542605918217)) (node (lf 35737416605713) (lf 14430134419) (lf 2089087) (lf 35737416605713))) (node (node (lf 13355901063) (lf 139101174472891) (lf 53332622934048) (lf 3260747)) (node (lf 6509830161) (lf 47834058006599) (lf 62129722662957) (lf 125356540198966)) (node (lf 483375) (lf 6375989319) (lf 811091) (lf 483375)) (node (lf 106114751766673) (lf 9076798002144061571270) (lf 141304358904033) (lf 106114751766673))) (node (node (lf 110512261111941) (lf 11732696719620923932726) (lf 1876069) (lf 3195245)) (node (lf 11342749829) (lf 127008023109831) (lf 139104127590605) (lf 126457259802696)) (node (lf 12685025453) (lf 53331750412361) (lf 17114783959) (lf 12685025453)) (node (lf 12685090995) (lf 4501428942933745877018) (lf 3293443) (lf 12685090995))) (node (node (lf 7674638256168252850316) (lf 35738289143856) (lf 1892455) (lf 105562780467216)) (node (lf 10847144912193109417990) (lf 119310502125765) (lf 13503584176538181550126) (lf 139653278580836)) (node (lf 16040468655) (lf 132505178595473) (lf 16846119099) (lf 16040468655)) (node (lf 7010591510958326464662) (lf 15101305037) (lf 3260711) (lf 7010591510958326464662)))) (node (node (node (lf 4764803079) (lf 12550824091) (lf 140202833862863) (lf 3178821)) (node (lf 4093911067) (lf 13758963909) (lf 128108608430249) (lf 109962437656616)) (node (lf 22542538801160) (lf 7315628109) (lf 62129789599792) (lf 22542538801160)) (node (lf 62125695639569) (lf 14765719762) (lf 69827176415294) (lf 62125695639569))) (node (node (lf 4899020807) (lf 139101174472877) (lf 123709890896033) (lf 3211601)) (node (lf 6510092321) (lf 56629748359175) (lf 68726792429645) (lf 139650191573046)) (node (lf 1532079) (lf 7449731087) (lf 2056439) (lf 1532079)) (node (lf 132504104607913) (lf 9076798002144061472918) (lf 141304224686273) (lf 132504104607913))) (node (node (lf 95117487743109) (lf 106115691405495) (lf 59380406698052) (lf 3162479)) (node (lf 15369281669) (lf 963883583378350214) (lf 1135037413527748780) (lf 123159664394326)) (node (lf 15906349229) (lf 53331750395977) (lf 16577650871) (lf 15906349229)) (node (lf 12349489316) (lf 16846119067) (lf 3244301) (lf 12349489316))) (node (node (lf 1237015) (lf 35738154827808) (lf 60480052543526) (lf 126453501706256)) (node (lf 100616656707719) (lf 7969930299079227113608) (lf 140203907735759) (lf 138554572243056)) (node (lf 12819226767) (lf 132506252353737) (lf 68727664902236) (lf 12819226767)) (node (lf 9076653869361651826838) (lf 1135030266232520908) (lf 3195179) (lf 9076653869361651826838)))) (node (node (node (lf 4765048839) (lf 4362575931) (lf 1144037465621479638) (lf 3342661)) (node (lf 499725) (lf 13490495621) (lf 132506789159081) (lf 126455112319016)) (node (lf 101716168319113) (lf 14832738501) (lf 9445818464107210014928) (lf 101716168319113)) (node (lf 91882494649641645491191824) (lf 1761367) (lf 9445881521099734106302) (lf 91882494649641645491191824))) (node (node (lf 40134926016521) (lf 35738356244535) (lf 9445746397716005126304) (lf 3277139)) (node (lf 15033704592) (lf 12027736546106405347334) (lf 13429788193594314162220) (lf 125357211287616)) (node (lf 4094042157) (lf 16040730831) (lf 2056419) (lf 4094042157)) (node (lf 3959873587) (lf 123709622509769) (lf 1157564758318907584) (lf 3959873587))) (node (node (lf 113809185431687) (lf 140200686117039) (lf 130307497681061) (lf 3285391)) (node (lf 56628003282983) (lf 1646665) (lf 62129856897071) (lf 138552827412566)) (node (lf 4228259887) (lf 62128917192777) (lf 8389615675) (lf 4228259887)) (node (lf 30239992635415) (lf 6510321755) (lf 3277079) (lf 30239992635415))) (node (node (lf 47832446984199) (lf 106115557171361) (lf 131407143297191) (lf 1490998)) (node (lf 127005338427527) (lf 745549) (lf 140203773452463) (lf 127005338427527)) (node (lf 1450033) (lf 8855446076609772716176) (lf 141304224768221) (lf 1450033)) (node (lf 106115288719529) (lf 53332690001999) (lf 3326251) (lf 106115288719529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7da37ec2b30749 0xc220f7c1ef0a7a 0xa941e181f78832 0xa961cd8397053e) (w 0xa941c383890839 0x1bfe0e181f2854b 0x4e2380c55b0b2d 0x165a12cc25904be)) (q (w 0x106c1d747038a56 0x14c40f347058a9e 0xacc1d5470788f2 0x14f42a384828e13) (w 0x1c3626d85948e17 0x76406880c909a5 0x1b2387c5490642 0x166184805900be))) (q (q (w 0x17e29d85410b39 0x792388c389072d 0x14cc1d347138a5a 0x16142a083968e2b) (w 0x1c662b285848e2f 0x75238dc55b0af5 0xeda08fc1d9023e 0xb0c1d8c3b10a76)) (q (w 0xa7c1cc43b78826 0x17be32f85ee8e3b 0x162238fc44708e9 0x1c62390c5650b5a) (w 0x1a94351869d0986 0x19a431547238d42 0x1c9e2b285888e4b 0x1622394c2350e41)))) (q (q (q (w 0x16ac395c5650472 0x1cbe16483b48e5b 0x164a398c55b0b25 0x1cd61d287338a56) (w 0xe5239bc4010861 0x156c2ca4739852e 0x1cf62b285868e77 0x1c9a39fc2450b2d)) (q (w 0x32409c47418b56 0x1d1629e81d48e87 0xe723a3c1ab0271 0x6dc1464749852e) (w 0xf6c254858a8e97 0x1d3e261858c8e9b 0x18c23a8c5430b0d 0x4c418085fd0c92))) (q (q (w 0x1d5627c81388ea7 0x7523abc0f703e9 0xcdc39a4759838e 0x6dc14243338666) (w 0x1cd61658008866f 0x17fa3adc2350b11 0xe5a2ffc1310ba6 0x15440f9475d870e)) (q (w 0x1d862b481388ebf 0x9d22f0c5d30bc1 0x3c40f74763848a 0x1d9e13081388ecb) (w 0x1da60ec85490735 0x16323b5c44708b5 0x15842cb476d8952 0x1dc61f9843a8edf))))) (q (q (q (q (w 0x16622fec5fd0261 0xd0c284477389b6 0x111c26d84748eeb 0x132c0d685268eef) (w 0x1dee2ab81f48ef3 0x9da3bec3d30a95 0x1e060bf877f814e 0x78a3c1c3db0af5)) (q (w 0xa742344785848a 0x1e262b7854a8f0f 0x1e2e18087250cb1 0x14b439f478d89d6) (w 0x1e462b2859c8f1f 0x17e43c9c6650b91 0x55426a47958002 0x4e23cbc46508d2))) (q (q (w 0xf6c1cd47998472 0x1e6611887988f37 0xc0400087930c59 0x1e76114857a8f27) (w 0x11623cfc6650c59 0x10041d247a18a52 0x1e9626784648f47 0x7360e685690a95)) (q (w 0x1d22e8c5d30ba1 0x72409c4075838e 0x1e9e2ad85768ba7 0x147a3d4c35f0865) (w 0x135c3d5c52502a2 0x15b409c47ad8a3e 0x1ec603e83aa8f5f 0x2323d9c4b30af1)))) (q (q (q (w 0x172400047b580ee 0x5ac14245c98b96 0xc7426b45cb82e2 0x15ea3dbc5210a4a) (w 0xec04647b9843a 0x1e261c687888f77 0x198a3dec04105d1 0xc542bb47bf8bfe)) (q (w 0x1f0e0e181d28f83 0xbaa3e2c0f50271 0x4c23e3c04106be 0x17e409847958f2a) (w 0x1f2629484568bf3 0x4e2316c62d0601 0x54c0ea47cb845a 0x1f3e0de81d88f9b))) (q (q (w 0x165a3e8c4d108cd 0x170c00047d38a5a 0x2b421745c38b8a 0x1f5603b83aa8b8b) (w 0x167a3ebc0790119 0x9043df47d98aca 0x164c2cb816709d6 0xea429981e68fb7)) (q (w 0x1f7e15484688fbb 0x1a923f0c4ab0aed 0x152a3f1c6990802 0x1a523f2c38b0396) (w 0xeca3f3c6a701f2 0x85c2a547e9870e 0x1c9432142178432 0x1c9620682198602)))))) (q (q (q (q (q (w 0x1f2a3f5c35f0d19 0x54c11d47cb8466 0x1fbe25485148fdb 0xe623f8c4a908cd) (w 0x2ac13b47f3870e 0x14823fbc2290feb 0x4623fcc525063a 0x14bc23a47fb8082)) (q (w 0x6943e547fd8752 0x9620d2c28b050e 0x6be143828d035e 0x161c2a1814d03a5) (w 0xd8c175414d82a2 0x200626d85928fff 0x200e12b825b0271 0x201600280030111))) (q (q (w 0xeba403c413075d 0xed2404c38d081e 0x202e2ab8083071e 0x155c12e84150b41) (w 0x10401d8670901b 0x2046147846a901f 0x1862409c44708ed 0x205631b86198cd2)) (q (w 0x205e017803103e9 0x141a40cc0c103b5 0x139c3a9481b8686 0x14bc23c481d89ca) (w 0x20862258482903f 0x110a411c1a70515 0x104c220482586e2 0x12ac2bc482786da)))) (q (q (q (w 0x20ae255845c9053 0x75c0ea82110fd9 0x20b61b182ec8fdb 0x752417c16b0515) (w 0x20ce2c488318a86 0x95c12d81b10271 0x121a41ac287051a 0x7c241bc0db055a)) (q (w 0xacc23c483981fa 0x207c1d4483b888e 0x154412e81f0903f 0x1fa61dd87e8907b) (w 0x76a41fc28f08b5 0x16cc40648418016 0x210e2618586901b 0x211636e82b30da1))) (q (q (w 0x121a423c2b30751 0x136c3984849804e 0x213614782ec9097 0x1492427c54703ad) (w 0x2428c49906ee 0x154c24345d18ba2 0x215601f82ec90a7 0x146242bc1a70f95)) (q (w 0x20bc0f8485986c6 0x96c3e5482f84b6 0x2176146828b10b7 0x1d9a133c21104cd) (w 0x35c0eb426384c6 0x217e0ba81f08ecf 0x70c37f817103e9 0x20e62aa883890c3))))) (q (q (q (q (w 0x99e37f886104cd 0x7ba3e6c7cd03ad 0x1452431c0db047a 0x87440c486589b6) (w 0x219e13186fe9033 0x752434c44708f1 0x219a133c1c304ce 0x154437f48678aa2)) (q (w 0xacc174486b84ba 0x21be3d7859e90db 0xe64438c29d01b1 0x65c338487383ae) (w 0xfc41cb48758da2 0x131414c846490ef 0x8dc117813890f3 0x21f6225848090f7))) (q (q (w 0x16942d084f90f5d 0x79411e85a090ff 0x186a440c52d0ab2 0x20d230dc3010f3e) (w 0xa323cfc85d10ae 0x169242bc2330362 0xeda2d1c5a30a6e 0x7ec43543b7877e)) (q (w 0x53611c814c8b4b 0x2199c4070665 0x171c00045cf8b9e 0x62e680008b8f) (w 0x4c22e6c5f50261 0x17ec09845f58bee 0x17de30481c08263 0x7022fdc60b0381)))) (q (q (q (w 0x18a418041c18c0e 0x182631583008c0f 0xc02305c62f0601 0x18cc18046298c62) (w 0x18ae31f83848603 0x11221c2c63d0709 0x199c30644498c96 0x176633385d88c1b)) (q (w 0x1902310c6670c41 0x199c32b462f8cce 0x173633385cc8c63 0xe12303c6670c0d) (w 0x19a432743858cce 0x171e33485c68c67 0x7022fac6690be9 0x19a430441c18cd2))) (q (q (w 0x112633484488c13 0x17b22f2c6650bc9 0x199431245ed8cca 0x17de33285f68c4b) (w 0x231ec65f0cb9 0x197c09840018cbe 0x182e32f860a8263 0x18ea30ec6490c39)) (q (w 0x1924323463b8c92 0x173e32485ce8c7f 0x184a314c6490c51 0x18542f446138c2a) (w 0x17ce30a85f28bd3 0x162302c6150c09 0x13dc18440598006 0x105c184461580be))))))) (q (q (q (q (q (q (w 0xe2426486150c83 0x18561f883970e2e 0xe741c5829f0011 0xbf2323c3f1072e) (w 0x19261bb8499053a 0x147a325c555090d 0x1902327c4c506ea 0x55c2c446418822)) (q (w 0xc842a0865789a6 0xfc438b8397073a 0x1f3411d81d48cbb 0x1d7a32fc5430ada) (w 0x127c17d466584c6 0xc543a9466786ee 0xc5622c845b0286 0x1e442d0817904c9))) (q (q (w 0xad42e442658aca 0x66413a46698756 0x70c06781d68333 0x195e32b858490bb) (w 0x105c435c36d0875 0x22161c580089107 0x221e0cb803b0235 0x792444c28f0735)) (q (w 0x2dc3d4488b837a 0x223e30b8292911b 0x224622c85290aed 0x134a449c35b0865) (w 0x225e191889582aa 0x16342c481510ec1 0x37c07287948ec3 0x226e2b285a09133)))) (q (q (q (w 0x11da44ec1c503a9 0x227e22384db01c6 0xc023b7c3fd0edd 0xf3a450c35306b6) (w 0x15842c943cf8ac2 0x229625685129147 0x143c45083fd1145 0x164445283009147)) (q (w 0x228c218840307fa 0x17fa452c2490bfe 0x143c45085950ac6 0x38c40948a78ede) (w 0x42ef80809153 0x10cc3a685188003 0x17d430782548bbf 0x4623a6c20504ab))) (q (q (w 0x1672455c08d03c2 0x145421784d907f2 0x1cf42c484a907b6 0x1622456c54f0aca) (w 0x6fc3ca48af8ab2 0x10c2459c1e31163 0x9da45ac5170b22 0x6c00048b7832a)) (q (w 0x22ee0fd867e9173 0x22f631486530981 0x174245fc0790ba1 0x3842e848c1806a) (w 0x52a461c8c10232 0x3742fc414b8186 0x231e1fe842e918b 0x226a464c73d0d21))))) (q (q (q (q (w 0xf6c3b648cb8a9e 0x94a3b6c4330a32 0x14d2127c24f025e 0x974348425388a6) (w 0x7ec3e148cd8cfe 0x234629981e4919f 0x1622469c0b70d01 0xf7c46348d58ad2)) (q (w 0xd42e888a1118f 0xe5a46bc8ab0d22 0x1b542bf88d9877a 0x235c45a85df0eda) (w 0x15fe1c388ab0082 0x1dbc45ac8c31141 0x230c18048d78d22 0x10c41ef83e5066a))) (q (q (w 0x15fc46b85170866 0x23445c81188aff 0x230e14984569173 0x235e0e181fb03a9) (w 0x2b446b857f0cfd 0x15fc2d688ac8aff 0x231c45a457f815a 0x17f401a85ce915b)) (q (w 0x8fc12188ab044a 0x1b1c45ac27504ee 0x89413b48ad915a 0x228446088b891b7) (w 0x1a44056876d118e 0x1db6056876d115a 0x1db2456c00f0555 0x15fc28584270b7e)))) (q (q (q (w 0x237645a86808edb 0x10bc00483db0549 0x1c1440583f9010a 0x113416483af076a) (w 0x1a9c1de81c30a96 0x153c1c384270d72 0x3040e181d8854b 0x1d340b181150cfe)) (q (w 0xa9413b822504ea 0xd7c2c7857f11ba 0x2b43b685650bbe 0x15fe19088ac854b) (w 0x1a123a6c0e308f1 0xc8c2c442a5854a 0x237616187048edb 0x146246fc3f50e71))) (q (q (w 0xd7c176811b08aa 0x9dc34048e18082 0xa9411a80ad043a 0x238e29681e2854b) (w 0x226a472c0e103cd 0x158c12648e78b5a 0x7ec0f948e98c26 0x23b60ca868091d7)) (q (w 0x1722477c7210d21 0x10404648f180f2 0x23d646b867e91e7 0xbb4219828f0f35) (w 0x17223cdc04106be 0x6fc0f188f781c2 0xf94180862d0bfe 0xf140c68185114a)))))) (q (q (q (q (q (w 0x229621884030866 0x1e6c45288d90d99 0x229621983db070e 0x228c45382490bfd) (w 0x228e0c68185114a 0xf6c39088d90da9 0x229e1c38433114b 0x23e622681c70a95)) (q (w 0xb2c37a80870aca 0xef41d783b30592 0x22a434188fb870e 0xb2428248fd83ba) (w 0xef412f83af11ba 0x1b342d687911136 0x23f61c388fd0dde 0x23f41fc88a5085d))) (q (q (w 0x22a437a48a5870e 0x22942a785530dde 0x23d445188a70a1e 0x23b41c3879b0a16) (w 0x1e6e05682a50d0a 0xa943cd823511d9 0x1e6e45f808c854b 0x2282451c4ab08ad)) (q (w 0x10cc2ae82090bfe 0x1842452c57d0aee 0x814128c2510262 0x157430d88c2914f) (w 0xf9c2bb461b8a52 0x14641a9835b0c36 0x229230dc4ab11c2 0x61425580ad07ce)))) (q (q (q (w 0x1c92452c68f031a 0x22fe38d857b0aba 0x229615288a50d11 0x88c470c55f0af5) (w 0x23d62e785e691db 0x169a30dc61b0d11 0x23fe12c88fd8a9e 0xa94452861b0d1d)) (q (w 0x137c06f8476854b 0x57c0b085948c37 0x57c0b08598914b 0x240e2d6873c9203) (w 0x240c26582591195 0x182431b49058b6e 0x7640e18202920f 0x6c08b490983b6))) (q (q (w 0x962485c035011a 0x241c1b3490d8996 0x12fc3198602920f 0x243e0a18311033e) (w 0x2446303864d097d 0x2442489c1430622 0x238c45249158286 0x164a471c15f02ba)) (q (w 0x245e294844709d6 0x67c2e6c5cd0c01 0x246e12481e29233 0x1174298810d03c5) (w 0xb241d7491d88ae 0x111c345891f8aa6 0x244c483830d08ae 0xfe41fe8387077a))))) (q (q (q (q (w 0x12fa490c2df0656 0x153c47d49238286 0x248c46184470d22 0xd9c31b86190c66) (w 0x235c16f832b07f2 0x70c47d4925846a 0x111c06081d90a7a 0xc34188845708ba)) (q (w 0x8d41fc8921124a 0x2486161830891f7 0x237c1cb83b107da 0x246a492c387077a) (w 0x174430f491b837e 0x1e4a494c293124f 0x24b61fe892b80f2 0x249604680771249))) (q (q (w 0xfe447d892f8076 0xeca47dc433085e 0x2492498c387077a 0xc34188845d0226) (w 0xff449782df120e 0x1e42492c32b07f2 0x24ce278892f8b52 0x1acc35886b70aa6)) (q (w 0x1a34499868a926b 0x111c49a85570d22 0x186431989231186 0xcac1fc83670c6e) (w 0x1dc498493385be 0x44c49a808d0aae 0xc4422b845d088e 0x24ce1fc8933061a)))) (q (q (q (w 0x446046811103cd 0x44449ac0790b8d 0x18cc49188c30a62 0x18ce1b386370c32) (w 0x1e42e386430819 0xc4422b85310222 0x24cc31982ff061a 0x24c2088c2df0656)) (q (w 0x23436380770a9e 0x2494088803b0326 0xfe421982a511f6 0x232088c0ad085e) (w 0xcac48380411256 0xd5c34142ff87fa 0x8d446b867f05fe 0x23449686a891f7))) (q (q (w 0x23ec01d836106ba 0x23ee11a832b11ae 0x235c35b89050d65 0x1952492c23507f2) (w 0x50c25f892b8ba2 0x14d406087ce925b 0x4fc05247cf88b2 0x45c0ae819f0282)) (q (w 0x5062e3860308a6 0x1ef416085d10c4d 0xf2c3e784470282 0x24b439283c9079a) (w 0x18cc020808d00f2 0x50611a826b0656 0x1b5411e85b71195 0xc441ab891d0da2)))))))) (q (q (q (q (q (q (q (w 0xfe44928141061a 0x21d448286d48283 0x23ec0a0806506c2 0x10bc1fc8433046a) (w 0x2042f0830080cb 0x9042ff41419216 0x17860c082710602 0x4e4300815b033d)) (q (w 0x3f43cc48758c0e 0x8c42f0887491f7 0x4f4484821d0472 0xd5c04681410182) (w 0xa9408586830082 0x24720a0c3fd0656 0x241c4898245061a 0xd5c17f45e18d72))) (q (q (w 0xcac15281410bc2 0xd8435c414187fa 0x11322f0c19305ff 0x1e440e1854b09e2) (w 0xe1c2b2854f0b52 0x1b4436a86a910eb 0x1a9c43a86c6920b 0x242c00048758d86)) (q (w 0x17e2489c041011a 0x1bd2492c20b0bee 0x5d43cc48fb91f6 0x7412987bc9267) (w 0x87413889250002 0xf2c48980c11212 0x6040c587250792 0x1041ab808d10ea)))) (q (q (q (w 0xfe4152810b120a 0x94e2f081410656 0xc442d0823d1239 0x16a42b2854f061a) (w 0xf2e36886d50c66 0x136427888a90d81 0x1b1c2d4854f0f22 0x87c2fe46338d86)) (q (w 0x45c0f082710b9e 0x173c11f85fc90eb 0x62c43a810d1166 0x23403c86330302) (w 0x50412983cb0082 0xa9408880650bc2 0x10cc217832b07f2 0x13ac2ca4065815a))) (q (q (w 0x21fa0a0c5630223 0x7ec12e82850466 0x14c423c42538b62 0x18ce04180088797) (w 0x24c438e8875810a 0x1a3a459c387077a 0x5740f4406580ca 0x88c3a9490582be)) (q (w 0x22941fe84330656 0x15dc25b871b027e 0x111c29a49138ab6 0x4fc2be491d89d6) (w 0x238249cc4b9126f 0x23b448c48e18442 0x24c4354493b9272 0x18dc0e08534927b))))) (q (q (q (q (w 0x400e87bd06ce 0x23408b845508a2 0xd9c2e386368383 0x25060208035127f) (w 0x189c1b382c10f79 0x22a42e485d10c72 0x45c0e0845500f2 0xf242bb8941011a)) (q (w 0x10cc19587250aba 0xc343e485768383 0x5740e04941896e 0x250449d812f02c2) (w 0x1e72097c0ad0866 0x250419587530aba 0xd9a0e0c8e10866 0x6040e0479d902a))) (q (q (w 0x4be0568939025e 0x24c20e0c4510a69 0x114636a86f50aa6 0x11442a789310d05) (w 0x14d41e487249277 0x15ec103893b088e 0x24ee03b83f90abe 0x1e448585fb0381)) (q (w 0x15741e485770b92 0x4c42fc863f081a 0x60c046893b0bfa 0x2504097803b06c2) (w 0x2b4219832b1226 0x1960328939054a 0x1712097c0c11211 0x7423c406580ca)))) (q (q (q (w 0x5840ae88128263 0x70622384588307 0x17ee0fd87cb03b5 0x18fe197833508e9) (w 0x4c2489c23511ad 0xc3414941318036 0x24e618889228527 0x194430f829308ba)) (q (w 0x214a328c5c90ba2 0x1b5437a84930592 0x243434648538df2 0x1492465c8cb0e7a) (w 0x111c22b493b89e2 0x3bc02081169287 0x1b143cc81d8928b 0x18b22fdc1c30bf6))) (q (q (w 0x8d43e14947869e 0x16dc359494983f6 0x18224a5c6b50d4e 0x56c0cf860307ca) (w 0x2536060813d0bf6 0x116409683171221 0xc5c22e4911862a 0x9342ca494f8626)) (q (w 0x22940cf84eb025a 0x14a430886050cc2 0x116430583010c52 0x25344a789150382) (w 0x1aa096c403078a 0x400c806b8142 0x10a4096803b011a 0xf1c1c240198856)))))) (q (q (q (q (q (w 0x2494196891c8143 0x18c405085970b26 0x67c48c86010ac6 0xa4a050c901027a) (w 0x198c30c85f3128a 0x164c19684eb0cb2 0x70422c845d0a52 0x240448780a11216)) (q (w 0xe1c46c40a18862 0x21840fd85e1025b 0x23403b85570bf6 0x14a448843858076) (w 0x7e411e876f0b2e 0xe14060811701b6 0xec1aa808d00ee 0x240405684310142))) (q (q (w 0x252c2ab81c30032 0xf1e152806507b6 0x67c04689350c05 0x1e4a0cfc13d0226) (w 0x1aa2f0c90b129e 0x1e42e385db00ba 0x1784089819f011a 0x10ac21483c50806)) (q (w 0x196c19684ea80d7 0x242c29485c90b26 0x243c0cf81c108b2 0x245c461419f91c6) (w 0x24ac30f86631272 0x10a603c830f0ba2 0xec1b08355011a 0x1ac0568431033e)))) (q (q (q (w 0x19415283c711c6 0x6600c867e878f 0x6600c88e300d5 0x1ae218819f0141) (w 0x2860ec85430b11 0x1ad4353819f846a 0x242c3284385870a 0xd841ed83850182)) (q (w 0xd841aa808d0852 0x2404218806b0076 0xf1c03282a50032 0xc5c48a4019815a) (w 0x9041f2875280d7 0x304484821d04e2 0x60405b826b0216 0xd5620183c50316))) (q (q (w 0x182412086590221 0x11640e085290ea6 0x100c0358355129e 0x60403282a5078a) (w 0x1952088c0190316 0x164a1aac9230bfe 0xd3c19688c30a52 0x17fc30f83df0ea6)) (q (w 0x874138824106aa 0x9ac08580c11212 0x10c4187818b0302 0x9043b74385816e) (w 0x1f6a035c35500d6 0x1ac22c81c10a52 0x14a41aa845880d7 0xcb42cc85930482))))) (q (q (q (q (w 0x10c41c2830f00d6 0x2dc03282a50222 0x6600c818b0302 0x904035c5630b2d) (w 0x16a42d686c28223 0x1b1c2db86f8870b 0x16c437d4385870a 0xe161c286f70d8a)) (q (w 0x1b4a1e3c31708ad 0x8d44774429825a 0x6434083db0d1e 0x16a434645e180ca) (w 0x180622381308bf7 0x180e35b85a90d65 0x70c0fc85fb11f5 0x9c411e86030aae))) (q (q (w 0x17ee1358909043a 0x1f62301c3870735 0x8f40fc88fb1266 0x70c050821d04e2) (w 0x180433f85570d1e 0x1a3a302c0770002 0x1dc00086010bf6 0xf6c152810b0c0a)) (q (w 0x234060801900ca 0x662f080b70226 0x104494892d08b9 0x17ee4a7890b011a) (w 0x17ac49181c101dd 0x45c2e885c70caa 0x17ec4a7890b0116 0xa9400c80b70302)))) (q (q (q (w 0x17e200cc5e100ca 0x76c10e8271047e 0x44c04680790b92 0x44e0c581810182) (w 0x17f411f821f04e1 0x242c0c581810b9e 0x640ee82030226 0x178405b826b0216)) (q (w 0x44e25485848033 0x164a2f0c04105d5 0x17ee2018431065a 0x181625c813f0af1) (w 0x15e2305c24104e1 0x70c47546118f92 0x194600780088c33 0x18123b7c12d0d51))) (q (q (w 0x62302c4b90f42 0x1f5a00cc06507ce 0x643444065806a 0x1f6e0a189368033) (w 0x22ce2ab88b30da5 0x1cbe1c383bd0e5d 0x230e00c80a304ed 0x1862096c12d0d71)) (q (w 0x4b43b788d98aae 0x1ae414f860291d7 0x21404189130012 0x104475876f0852) (w 0x7e406d81188edf 0x23ae2ab87b50386 0x23be48480c10235 0x1e4c301834f1099))))))) (q (q (q (q (q (q (w 0x4641ed808d0036 0x4b61ed812d0082 0x96c426c7cb11ad 0x23aa3b7c76f11f7) (w 0xf6c096876f11f6 0xf7c1f2867f07ce 0x1222096c8c30032 0x17ea3b7c54f09e2)) (q (w 0x1b542db862d115e 0x8d41de87210da2 0x10a61c38429072e 0x1a0403280410b92) (w 0xba41a782c0915f 0x180c214828f05da 0x188c457811901c6 0xf9434085c90b8e))) (q (q (w 0x4b403283e707be 0x230c1ed8019054a 0x10a60d38138825b 0x165a096c0ad0259) (w 0x42c47748af847a 0xf3402a80a49187 0x17242e883010bae 0x30c1ab834f06c2)) (q (w 0x464219842f0036 0x156020808d0236 0x29602088c3043a 0x23121e6c0c108b9) (w 0xec45f81190456 0x1942e4863906ce 0x23b4219842f0656 0x17602e80688baf)))) (q (q (q (w 0x13aa034c2351195 0xc343ce46398cb6 0x22d4077479d8526 0x58c2fc84470bda) (w 0x4bc13a811508b6 0xd401d879d044a 0x9d410e82051186 0x10bc195810b04ee)) (q (w 0x6415286810866 0x6409680a5025a 0x15ec2ae840c814b 0xb243b7412f8e36) (w 0x1ac42ca88530926 0x15d422286830d66 0x58c06f816501ba 0x454448845b01b6))) (q (q (w 0x93c4638608881b 0x10bc219832b0bae 0x13a44638606849f 0x43c434824f02d2) (w 0x23b411585f5081a 0xaf4097821d11ae 0x1884317863100b6 0x18dc31a860d0bb2)) (q (w 0xd401d879d06ce 0x2504135842f0656 0x37402e405b8866 0x177431b808106ce) (w 0x22fc04f85c70bb6 0x16c04681190036 0x10cc4a0842f0656 0x176195893e80b7))))) (q (q (q (q (w 0x14c4087808b03cd 0x174188845708ba 0xcac01d879d006a 0x20646b867f00bb) (w 0x8d4459805d0d69 0x165202ec3f90102 0x1a434740818ac6 0x1a6135838508a2)) (q (w 0x172433181410bf1 0x38c06e80690f36 0x76429e893d1156 0x23400d807711ae) (w 0x46c06180c10232 0x38c2a986f280d3 0x1b4c45986b51262 0x46403b8069046a))) (q (q (w 0xcac1fc805d011a 0x16e219842f00b6 0x23b42fe80dd1171 0xf243e7405d8232) (w 0xc042fc821d0412 0xd5c217832b00aa 0x174408d80c30866 0x464046801b0b92)) (q (w 0xb043de84530082 0x188c45c80e301ba 0x173c02e84bf0b8e 0x170c326842f0656) (w 0xd5c08c808d0036 0x10408d80c30866 0x6415280a500b6 0xc7c1fb4019825a)))) (q (q (q (w 0x13dc3c840558732 0x8e4265873c80b7 0x1a6191830880bb 0x62052c1a90271) (w 0x16a43934019815a 0x6600c8688821f 0x4b631486530979 0xbea097c66309d5)) (q (w 0x13c42414141869a 0x88430541698926 0x6040c585fc8413 0xa961238274849f) (w 0xd9e27a80fd0905 0x17200cc0190d09 0x6c443f440d8b52 0x16c42a8825d04a6))) (q (q (w 0x7ec12d828484a7 0x114e29f85a688a3 0x1c740e387cd10e5 0xb2c04283b4897b) (w 0x98c2d044e98aae 0x15942d4805d0aeb 0x17661c383b88baf 0x21fa2edc78f03c9)) (q (w 0x21ba2eec5b104b2 0x16c40d881a704b2 0x183607181168c17 0x11e2317c1bf03c9) (w 0x38c22388a90662 0xef41c3891e8c6b 0x194e15683b08c9b 0xe5c1cc831f0555)))))) (q (q (q (q (q (w 0x161a3b7c0050e4f 0xbc043478f8ad2 0xba23cdc3b3075e 0xf9c217479d851e) (w 0x100c1fe86288f9f 0x100c1fe862c90a7 0x21ce1ed842e90df 0x10a2455c35d0865)) (q (w 0xd8421841b18362 0x17602e82588853 0xee2459c54303ad 0x1c7245ac077055a) (w 0xa6c17e48b9870e 0x230e1138276917f 0xbd22edc2450bb5 0xe62006c2fb001a))) (q (q (w 0x1412462c38705e2 0xf4c2b848cb82f2 0xb2c04283b08ae3 0xec627b87ac8597) (w 0x23ae26483f50e31 0xeba47dc0370119 0x23161c383bd118a 0x115a485c90504e9)) (q (w 0xaaa487c291096e 0x18fc21849118642 0xcb419484748c7f 0x13b231fc63f122b) (w 0x63c13b49178cb2 0x247607881f0831f 0x11da48fc1470189 0x156429485a709b2)))) (q (q (q (w 0xfac18449238af6 0x10a2495c3ef124b 0x9141384429816a 0x24c61a082dc925b) (w 0x161249ac5510fb1 0xfc41ce49378b6a 0x24f626185849273 0x182e2a684f10c15)) (q (w 0x21223c1c21d0f05 0x146c4814849804a 0x1f6427c887b050a 0x24fe2d687d88a37) (w 0x11d24a2c35f0861 0xa1a4a6c4dd0562 0x254642b828784b2 0x3624a9c0e71025))) (q (q (w 0x21c2230c00f08c2 0x1f3406c4871853e 0x29c21740d983ae 0x255e268858a92ab) (w 0x256626380d508cd 0xe9a4adc44b08cd 0x5e442f495d8702 0xed61c383b490bf)) (q (w 0x146a4afc8710739 0xb4083451b80ba 0x258e270859292c3 0x19a44b2c07b0ba1) (w 0xce24b3c62d0602 0x138415783338666 0x168442f87ae8673 0xe524b4c2630b46))))) (q (q (q (q (w 0x257a4b5c3c1053a 0xf4416495f8782 0x25b64af81d6905b 0x7bc083c16b020d) (w 0x25c61f8858c92df 0x1ffa4b9c3770a4d 0x1f6c13b47ff807a 0x1f41d447db844e)) (q (w 0x1d2e100874a92eb 0x10ea4bbc0ad0865 0x10fa4bcc377077e 0x16724bdc5b506f6) (w 0xc224bec54d09e2 0x105c2d1497f86da 0xe6a4c1c4f71303 0xa741cc498588c6))) (q (q (w 0x159411b8586930f 0x112c3c3498989a2 0x263614e846c9317 0xe624c7c0b7085d) (w 0xe5a4c8c397063e 0x64c13a405580aa 0x1cfe2ad873e9327 0x26561d7802f0765)) (q (w 0x10ea4cbc4c308cd 0x2324ccc34d07f2 0x232c2d0499b807a 0x100439f48cb8b3a) (w 0xe1c1de88de8e7f 0x267606d81e891bf 0x4860ea812103b1 0x267e29b85411329)))) (q (q (q (w 0x8a44d0c0ab04e1 0x269626d873a9347 0x1e3a4d3c29d0739 0xe2c4c3478f8986) (w 0x26ae22584689353 0x9ba4d6c5b90eb5 0x15ac1ec49af848a 0x89c3d943d98822)) (q (w 0x26ce12281e49363 0x145a4dac15709a9 0xa7417a49b7832a 0x26e6161836b0932) (w 0x9c24ddc4fb0a41 0xb641d749bd8162 0x27061c683b2937f 0x7e24e1c5b50e9d))) (q (q (w 0x16a42c249c58aae 0x13b24e3c5650986 0x16ac38c49c982ca 0x3e40fa49cb87e2) (w 0x273e0e181d6939b 0x75202dc41700b5 0x3444e749d183fa 0xdb41d849d383fa)) (q (w 0x79a1d8c5af0606 0x7140e947158e2a 0x6843a349d581a2 0x3d40d181288e8f) (w 0x27662aa81f093af 0xbf41a1802705b9 0x153424042dd85ea 0x1cbe2a9872e93b7))))))))) (q (q (q (q (q (q (q (q (w 0x2776278854d0911 0x277e124824b0ea5 0x11d423c816501d5 0x278e1c5807493c3) (w 0x27961b483710611 0x4e249ac2631269 0x16242c281570422 0x1ce61f7873893cf)) (q (w 0x5ee0bd83490a09 0x1fc0f3801f0751 0x1d5e04287568693 0x1f3a45cc3bd1171) (w 0x7f442e49e98162 0x3dc038808890bb 0x208607e882080e3 0x75a399c733074d))) (q (q (w 0x134c2c349eb8a92 0xef44c343f387e6 0x15343ec4587870e 0xfe42d149ed89e2) (w 0x8cc12c49ef89b2 0x156c200859293e3 0x12f61c584bc93e7 0x2756100822d13a9)) (q (w 0x215c3e582591045 0xa741cd482392a2 0x3ec166848690af 0x32e065812a92a3) (w 0x263a4fac31d08c9 0xf04221498f8802 0x14ac3d149f786ee 0x20824fcc5fb0652)))) (q (q (q (w 0xdd429348218aaa 0xeec43b49fb8992 0x16b44c449fd870e 0x27b62d489ec9313) (w 0x220a324c3c10c91 0x155c3ab48838b5e 0x275e24a89d68eaf 0x1c424dcc3bd1371)) (q (w 0xf0432349ff87da 0x197e2b2865e8c8f 0x18523cfc1fb0f3d 0x15442eb46158b5e) (w 0x208e2d888228baf 0x181202ec5b100b9 0x101c19c4605827a 0x25a62a889688673))) (q (q (w 0x25b228dc5b10a35 0xc0c1be496d8f9a 0xc1c211437d86fe 0x14e4244437f883e) (w 0xe2c3b7441f890a 0x121618789408847 0x252219cc3510671 0x15044c244898192)) (q (w 0x1dbe2c4858d0142 0x45a4a0c32509a5 0x1e424a4c0e5006a 0xc842c64a018b56) (w 0x81410381e29407 0x281e1598474940b 0x15442a54a09888e 0x1632506c5651417))))) (q (q (q (q (w 0x10ea507c4cb0472 0x3aa21dc3770782 0xae43c94a11802a 0x1824321840a9427) (w 0xa442568456942b 0xbbc1cb4a178a5e 0x4f40634a198736 0x287603e87149437)) (q (w 0x1a42155c2ab0735 0x1a3a50fc6850802 0x251434647cf8f9e 0x1e863d088289443) (w 0x12fa511c0af0cd5 0x14bc22d8457028e 0x5740b28516897f 0x258e2958962944b))) (q (q (w 0x2742315c3c90c55 0x2cc0c749d18386 0x15842028592831f 0x1c4e3898594944f) (w 0xe6a514c627057d 0xc3c2174a2b8a8a 0x17c40764a2d8862 0x262c36d4a2f8b9e)) (q (w 0x3aa4c5c6c90db2 0x145a518c5f90bda 0x8fc1274a3386be 0x11da51ac27104ee) (w 0x38c51bc1e70a62 0x155c04183b29473 0xc7c5014a3b871e 0x4a40058124863f)))) (q (q (q (w 0x280e3e2841e8017 0x13842c9832b0a25 0x28fe0fe87c2947b 0x29061ff83fb0c59) (w 0x7bc33280f10ba5 0x27362aa89cc8ba7 0x1c02521c29f0739 0x9c16b4a458802)) (q (w 0x29262468482948f 0x18963168625057d 0x462525c0e31075 0x3044084a4d81c6) (w 0x293e25987529023 0x7ca528c0e31439 0x7a24b0c1f112c2 0x15342cf4a538b22))) (q (q (w 0x295e156841e94ab 0x1f52514c5d11451 0x155424581f9055a 0x296603e87dc8fab) (w 0x295249fc54d127d 0x1f4c0f14a5b847a 0x2976468897483c7 0x20fc1cd4a5f80fa)) (q (w 0x29860e181f0907f 0x21a4531c3a303d1 0x5140a4845894cb 0x38c1e5878494cf) (w 0xaec03f881e8797 0x207e05b82748f0b 0x179606285e50bf1 0x46a534c0e303d1)))))) (q (q (q (q (q (w 0x298c0f14a6b8082 0x78e07182450796 0xb62531c3a10a69 0x156c2bc4a6d8062) (w 0x17c62e785f094df 0x12b43a94a7193c2 0xac16c4a73895e 0x1ec620087b094eb)) (q (w 0x116e22d891f08ad 0x164a48cc91b1231 0xa5248dc40309ca 0x46a48fc5d10c3e) (w 0x21a253bc0c30316 0x10ca53cc0e50576 0x29ee1ab82ed0626 0xd5c14883c70865))) (q (q (w 0x29f61208080878f 0x29fe19489630749 0x17e2540c04105d9 0xf142bb48f791ee) (w 0xf744504a838aba 0x168a542c42f0862 0x138c2fc4a87847a 0x2a2e09f87529513)) (q (w 0x2a3628b81430a25 0x1f72547c3e70b89 0x2a4603e8017002a 0x144a549c5f50bd5) (w 0x2a562588577061e 0x17f2549ca9301d9 0x148a54bc2470482 0x14a423b4a9986f6)))) (q (q (q (w 0x2a7626d88011537 0x1e12455c3e31155 0x59c23b478581d2 0x2e44c94a9f82c6) (w 0xcd419585169327 0x66605981989543 0x9dc551c225152d 0x2a9e5418a14954b)) (q (w 0x25942e882bb0751 0xc0420281109553 0x2ab619887309557 0x1a32557c407074a) (w 0xf143c94ab1832a 0x2ad625c85789567 0x20ca55bc01f022d 0x15e255cc2350b72))) (q (q (w 0x10141804abb8abe 0x45c50d8118957b 0x2afe23981e89437 0x2a9413a4ac18e26) (w 0x89c55a4aa5849e 0x2b0e3a086d4956b 0x704086c10d1025 0x124c1bb82f4958b)) (q (w 0x2b261108aba958f 0x2b2e11a85b90519 0xa3614689f10515 0x2b3615c80df0ea5) (w 0x1dca567c3310c49 0x121a431ca9d10c6 0x22bc0f94ad18202 0xf320f9c5370ab2))))) (q (q (q (q (w 0xf362c680a10952 0x22be19483310a25 0x122a2b0c5610601 0x9240354ad389ea) (w 0x13c422589da80d7 0x6142fc4ad5891a 0x12642364ad7831a 0x62c46d4ad98986)) (q (w 0x2b6e296857691b7 0x13442a882631135 0x159449e85850d66 0x16ac2d486e695bb) (w 0x1e44108875495bf 0x11940a9853910fe 0x210c261849915b2 0x159c18441538aca))) (q (q (w 0x21fe00b8ab68eab 0xea400d8013022d 0x16dc35e401390fe 0x974473487f8b6a) (w 0x16e43744ab78aa2 0x19fa570c6810b5a 0x13c452a4ae38aa2 0x112c2788a4894ab)) (q (w 0x9742d04a498a9a 0xe41744ae58aa2 0x38c23d4039856a 0x2a8e551827495cf) (w 0x1a02574c53f08c9 0x2bb633f8aeb9226 0x2bbe2a684ff1401 0x1462578c48d08c9)))) (q (q (q (w 0x112c5784af3832a 0x13bc0c2851895e3 0x20bc4b04af58a26 0x20be0e1855104ba) (w 0x17f23cfc5bb0f3d 0x20642be4af78486 0x15d240cc4ab1122 0x2a1c53245758aa2)) (q (w 0x299645480e309b2 0x2a1e2d985b10dcd 0x6840d587cb050d 0x17419b4287851a) (w 0xfca146c2350b5a 0x1d1c3b089d50ad2 0x2b2c3a581a1029a 0x1c40f8414d846a))) (q (q (w 0x174c09c81c90436 0x274433f40718aa2 0xcde09889e08437 0x26aa1f9c30d0601) (w 0x133c18445d38922 0x26ae15a83a88ec3 0x168a0a9c5a902a5 0x1fc4d549d589b2)) (q (w 0x6e424f81289357 0x2b2e110827093c3 0x24722e9c0d10ba5 0x6b409c491d84c6) (w 0x2adc3404af98346 0x2bf60688a3e95f7 0x1c257fc5a50d01 0x97414281a10356))))))) (q (q (q (q (q (q (w 0x1f641a3841c80e3 0x1eac1314b019136 0x2bfe03b8afe9607 0x9ca3ecc4ff0fb1) (w 0x127c29242738306 0x23343af4b0586ee 0x145a3afc0770d02 0x70c4e64b0789be)) (q (w 0x90c0c38274939b 0x5362dc814c9613 0x2c2e11a88310eb5 0x1c32586c4e30b29) (w 0x1d943cc4b0f8a52 0xdb421f4b11847a 0x138c28a4b138b6a 0x126c2618ae8962b))) (q (q (w 0x58c4744ae9927a 0x17d4307824c91d3 0x2c6618782e6962f 0xa6e1b8829b05ed) (w 0x27821b8c0cd0fa1 0x13d4241405180a2 0x278627d85228fa3 0x1f8258dc5b51279)) (q (w 0x8d413247c98f92 0x75c29e81db0462 0x2c564528b1484cb 0x1d0a58ec53d03ad) (w 0x1d0e0ea81db038a 0x2c7e26f80e708ed 0x1452527c4b1149d 0x107a590c519065a)))) (q (q (q (w 0xacc3bb4b2389b2 0x2c9e15a8792964b 0x229a594c17f0a2d 0x110a595c1e702c6) (w 0xab417c4b2d86ea 0xaec5094b2f8066 0x2c8e1568b229427 0x2c0257bc23f15ed)) (q (w 0xdd41844b3184c6 0x7fc2b280709667 0x2cd60c88a3080e3 0x218e1d3807710c5) (w 0x16844c4c98904b1 0x167c1a3889a966f 0x2d43dd4b398aca 0x7c42e589608f77))) (q (q (w 0x27b4486873c9677 0x27b44868520967b 0x11a2486c60b09e2 0x4a2150c2a101ae) (w 0x13fc49f47478e8e 0x226c1e88b00927f 0x226e2a689890e42 0x276259fc4ff0905)) (q (w 0x70c07c84891006 0x96449f4b418402 0x200a11bc87b046e 0x1f433f44898912) (w 0x2d0e3c781b0927f 0x153409c87c5167d 0x1e9614c87a4967f 0x16345a2c4cb0271))))) (q (q (q (q (w 0x162429f856906ce 0x14860b58520968f 0x14825a4c4f91269 0x36c591452182ea) (w 0x15a41b381389647 0x12344ad4b4b8a7e 0x2d3627f893492b7 0x195a5a7c0350119)) (q (w 0x208218ec585063a 0x7f44e64b5189fe 0x16e2d5805a939b 0xa324fdc5b513f5) (w 0x15541b3428d8402 0xd560a1835486cf 0x532143c201050d 0x16c4486414d8402))) (q (q (w 0x20be0fd882e921b 0x1d7a0f9c54303e5 0x16b4038475f83ba 0x29fe1958a7e80e3) (w 0x3123afc58f0ebd 0x15a45a248f591ea 0x14925a2c5890b1a 0x147a5a9c36b09f6)) (q (w 0x150c0fc42dd85ba 0x136c5144b558a6e 0x3843124b5789c2 0x1db63b6873c96b3) (w 0x1d043968b4d0f31 0x1e6406487c2969b 0x1efe3df84ee96b7 0x2d76046803305f1)))) (q (q (q (w 0x22725afc4d91151 0x5b4292489d8462 0x2a440464b6193ce 0x103413189ec96c7) (w 0x2d9e29b87d096cb 0x23563cc88d50271 0x13d44eb8a471405 0x14fc2c449d7826e)) (q (w 0x17ac00a80ee9407 0x24e2077c11b0bea 0xc225b4c29d0782 0x1c825b5c3ed07ea) (w 0x13d42924b6d846e 0x7ce20081f296df 0x28a25b8c9f90861 0x3f409c4b738662))) (q (q (w 0x2dde0c082a496eb 0x2de62da85a90dd1 0x1e1a5bdc7410d21 0x4e25bec44b091e) (w 0xd3c4b3416d82da 0x2e060c88a9696ff 0x2e0e22580d30fbd 0x2e1610f82250bf9)) (q (w 0x2e061388b8104ed 0x12b414883590631 0x10141c183ce8633 0xe0c50b862c879f) (w 0x27625c3c3a70cd2 0x136411e848b0a8e 0xeac3998703055a 0x297a5c4c555074e)))))) (q (q (q (q (q (w 0x1f438984d914ae 0x1cca4cec07d133a 0x1ec438a8a579646 0xc22591c40100fa) (w 0xd0c1844b8b8676 0x1f1415184870906 0x15042b485670736 0x2e36248844b0a6e)) (q (w 0xc224d3c3c1134d 0xa4459342a38546 0x18e2593c2ed05d6 0xeac39986690662) (w 0x2e3e00b8a288c73 0xa525c8c0a70119 0xd45b94b938c2e 0x2341d587330082))) (q (q (w 0x2d3e03d8b4e96e7 0x241a47dc07b11f5 0xe9c39983310706 0x2e5620083ab0f76) (w 0x1ccc1d381670e05 0x65455146398c72 0x9041274aa39702 0x285c157862c972f)) (q (w 0xe9c1d586690706 0x1fbe0b387ee942f 0xe9c1d483ff171d 0xc0c182841c971f) (w 0x2e661c183a6883b 0x12d45444b9b880a 0x2b5c1ac85190a2e 0x231c4a34a898c5a)))) (q (q (q (w 0x2bca4a3ca2d0862 0x161422184a9069a 0x1a340ca867c8b0b 0x1fe03f88e495af) (w 0x2cf2097c5ff025d 0xdbc2914237846e 0x14bc41f467b8cf6 0x294433e48e58702)) (q (w 0x294611b868b051a 0x17433e8b5f0b45 0xfe43458689051a 0x8d4421823714a2) (w 0x964580405d8aca 0xfb4265805d15c6 0xe7c11a87211206 0xa1211bc42700bb))) (q (q (w 0x2b4a146c1b70402 0x283c50188d50a6e 0x1eea265c2350eb6 0x9c02c47bb80fa) (w 0x4cc09a826880b3 0x280e1c4854a84d3 0x29461cd80051221 0x24f457485670545)) (q (w 0x2b8e1f6830895a7 0x2c4c574c3470a45 0x6c44f04b3d86da 0x25f2117c22f10f6) (w 0x128c5b049e18822 0x13dc1e0854d0b46 0xfc4441805b082e 0xf0443b405b86da))))) (q (q (q (q (w 0x67c230839a9107 0xf32230c75b0a82 0x1d6c2a082351112 0x242444c3f1079b) (w 0x10441ec843b14a2 0x272c02d83090712 0x2352528c56511d6 0x29443524b499692)) (q (w 0x15fc1324a5187e2 0xc241c484110736 0xfc402d86150782 0x80c4e588eb0aca) (w 0x25b42a4888280b7 0x2ac04680410daa 0x2274528805b0d8e 0xfc40ee807d0406))) (q (q (w 0xfc45078b4884cb 0x75a02dc69100b6 0x1524264896d115a 0xfc443b87171272) (w 0x123443686f48aff 0xa8c1b684fb0a3e 0x25ac36a839b051e 0x1b5446a80410a82)) (q (w 0x283c28585730e46 0x159c26189c7089e 0xfc449e854112d6 0x1c5e43d8b448c2b) (w 0xdc457c89bb0271 0x126c261853f0ad2 0x227612f898090db 0x1bd2456c0a91335)))) (q (q (q (w 0x148c24a84d91412 0x14155499b93f6 0xc241c483d90122 0x283c46a813711d6) (w 0x28bc0f3409187e2 0x115c298844707b3 0x234548839b051e 0x217415549bb80fa)) (q (w 0x24dc25489bb0d6e 0x42c18285670712 0xaae377815b07e2 0xc2426483751335) (w 0x1b1c36a80ab0556 0x23540d180910dde 0x1a42048c3f1141e 0x68c0488b0509f2))) (q (q (w 0x2461f88a0f11aa 0x29c054897b0cdd 0xd2c02c82da8557 0x2c4c05e817700b3) (w 0xc1c18184170b46 0x283c46a84fb06da 0x2aa41e4866882ef 0x198c32d860912ca)) (q (w 0x1c7c14884ed0cb2 0x1bd422382b308ae 0x12540bb86ef0daa 0x13ec29185250952) (w 0xe7c46a815b0346 0x283c1b683270a16 0x6e405e417787e2 0x27dc21d8347160a)))))))) (q (q (q (q (q (q (q (w 0x1620bbc3f102ee 0x166183830300c2 0x22c2030c86d15a5 0x111c0f38785163e) (w 0xe241cd41b981c6 0x6e603e81b885b7 0x2962181c3f10e51 0x2272182c0e30566)) (q (w 0x211452c43278a06 0x122a1e4c39f01c6 0xb4e28080ff05a6 0x74a280c2011615) (w 0x8043ad80d10a86 0x2bbc3784503846a 0xe9c1e0884507f2 0x26ec1c0865d12ea))) (q (q (w 0xe7c36186ed0156 0x1f44e584a907e2 0x27521c0c79902b6 0x1f452f87fd047a) (w 0x19a650788d48cb7 0x1f432d83f90755 0x17602e86808cb7 0x1a0a422c23d13dd)) (q (w 0x43a436c67d1496 0x10bc13883db043a 0x27b41fc823d0162 0x22762b2868b12fa) (w 0x24d2436c68910da 0x1a0c2068a0909b2 0x174343886d0cfe 0x227602e8687113a)))) (q (q (q (w 0x98c4ff8b390611 0x1abc2a8840d0786 0x1a1c02e886d113a 0x23202ec39f11d6) (w 0x19f4020807d015a 0x227643983cc90db 0x100443686b9015a 0x1a1c576805d0d22)) (q (w 0x22c65c28a3490db 0xd5c4bdc3e50865 0x90c0c082749337 0x18a455248b19162) (w 0x14bc3d149bb918e 0x4f422e845905c2 0x1d4c5c2827706aa 0x18a450788d502b6))) (q (q (w 0x10c4217834f07b6 0x44405888c71336 0xe7c2b986a50fc6 0xd3c4dd42e18a16) (w 0x2c42008a2d0862 0xb8434884010222 0x26ea170c05d10da 0x28b41aac43113f2)) (q (w 0x1b5420081110162 0x21b402e82e10d2e 0x2e1413b405d8d0e 0x17602e868885c3) (w 0x8de34882370d01 0x1a0405684011139 0x1e8e3438689046e 0x1964454863509d9))))) (q (q (q (q (w 0x62c4f685f50d16 0x9c413b823d047e 0x43c334821d02b6 0x1a2a31ac6910a16) (w 0x10bc1fc897d14ca 0x1594058863507b6 0x2c0231ac67d0d22 0x15942a881c31406)) (q (w 0x19fc5b28263089a 0x2cc2436c39f0e56 0xfb433f8551081a 0x18d4348839f10da) (w 0x2a7c5c2440d8f46 0x241c0c9899304ee 0x63a31ac0b10c52 0x27e44838753044a))) (q (q (w 0xf6c334815b031f 0x231c218842f145a 0x44416f850b0162 0x1e8c02e840d0802) (w 0x231c0c7405d8d12 0x10040888431145a 0x17602e8686831f 0x2dca127c24f05c1)) (q (w 0x93c2e78a7900f6 0x43418a42e18222 0x9dc13882410b22 0x173c5c2410d888e) (w 0x101c53c810d081b 0x1d3a086c2e1080a 0xdbc15147a3846a 0x19bc0d4839b0a46)))) (q (q (q (w 0xbfc337486d815e 0x148c28f81a90932 0x19a44368431069a 0x159c2c984d90f46) (w 0x130c49e85410ab2 0x2daa0d4c2370802 0x2d0c291422f845e 0x210c2ac859309b2)) (q (w 0xd3434084c3045e 0x10040d483db085a 0x148a0d4c05d046e 0x10c413b834d02fe) (w 0x5fc0c9867a845f 0xe6c15184fb04ee 0x15cc39186690162 0x271c261844f0a16))) (q (q (w 0x87449e85670a82 0x2c411741938e9e 0x64c200859309b2 0x24f43a78559043a) (w 0x13dc34841938986 0x5fc1a685230612 0x2c410e82770866 0xf6c1fa83ed0986)) (q (w 0x263c26188c90326 0x1740d4819307b6 0x136c562405d8d0e 0x8d4340419390ca) (w 0x8be1e686ee8353 0x22141cc42378e42 0x19ee1ed85c485ff 0xe841af8b8f0119)))))) (q (q (q (q (q (w 0x297c346893f0372 0x7620dcc23d119a 0x134c0aa88e70a7a 0x1a22390c3f50e7a) (w 0xf6c21987210372 0x134c09d83f9156e 0x19ec05683f50e7a 0xe7c50f867d046e)) (q (w 0x4ee34082370cf6 0x6e6269831f0735 0xe6c0aa88710785 0x16242a0819f072e) (w 0x6a41cf82378b1a 0x6a409d84010cf6 0x9da09dc68100ba 0x17409d821d15ae))) (q (q (w 0x18a218fc13b0162 0x9dc5c0850f144e 0xf7c3148b848a1f 0x1634254851502ce) (w 0x10c451683db06a6 0x65413a8277085e 0x59c314824e8cf7 0x12a4579851506b6)) (q (w 0x287a127c1950b1a 0x59c28a84a90e7a 0xd6c0ca839f0ea6 0x1452390c3ff07f6) (w 0x894390472382ce 0x93c1ed8433040a 0x81433d83ff07f6 0x1a340ca827704ea)))) (q (q (q (w 0x18a2127c0b10cfa 0x19ee5168aa3118e 0x17409d831f049d 0x93e14e82da8277) (w 0x28da16dc05d0d19 0x168c26c8ae70746 0x226c4c4868b01c6 0x15d41fc839f0cfe)) (q (w 0x1cf4268842f07f2 0x19f42b2858907b6 0x2b4340813b0352 0x834126413b8d22) (w 0x2002106c7731002 0xc7e3b98a9d11d2 0x218a089c5590225 0x8da2bac8010a56))) (q (q (w 0x10041cf842f07b6 0xc2209dc1a90276 0x2b409d423785a6 0x22dc33e413b8d02) (w 0x2c416d821d0276 0x27bc21742d38276 0x162425483db0a2a 0x8f434885650e7a)) (q (w 0x19f4058819504ea 0xb4e16d82d30276 0x100421883530cf5 0xb6c169867d0162) (w 0x219209dc6870276 0x2872089c8010226 0x136c51c42d394a6 0x9c40c88af685b7))))) (q (q (q (q (w 0x240440f467b84ee 0x259c0c7c18f048e 0x231c516843113f2 0x16a435287e30e43) (w 0x1cf6058839f0a16 0x8745c287ef0b15 0x2c413b881f0e9f 0x18a41ad85de8f47)) (q (w 0x2c413b87a3043a 0x1e8e1ad897a8bbf 0x259c18089651729 0x231c516843113f2) (w 0x1f8e1c28401015a 0xd6e1ad83e50859 0x259404680350f25 0x10c41ef83531142))) (q (q (w 0x1f8c1ad80ad085e 0x2304046435b8ae6 0x1e8c3f1c30112ca 0xfec2b98385015a) (w 0xd6e1ad840107fe 0xe1626e82b90e3d 0x109c09d835b0cf9 0x446088835486b7)) (q (w 0x187c32a8293097d 0xd3c1d283ab12ca 0xf7c1aac7e30652 0x2c4516842f0862) (w 0x15cc28585a9143e 0x19f4213813b073e 0x28b41aa44bf86b6 0x9d4314874e86ab)))) (q (q (q (w 0xd540ca8353116e 0x10bc21883db07be 0xd560588573145a 0xfec1ff80b10fc5) (w 0x1a321aac56506aa 0x12fc2df83550f46 0x9ac213813b0162 0x4421aac67d06b6)) (q (w 0x1a22088c0b10802 0x10045b8435586aa 0x1dcc0b1820c897f 0xd9c3cc420d953a) (w 0x164c0b384ea8e9f 0xd45548a288fc7 0x1fbe4b283a9011a 0x11ac236844b0949))) (q (q (w 0x46c14784a90182 0x65c01f88550a32 0x37c276403f85be 0x14bc19b83aa90ab) (w 0x10ba431c6fd0566 0x1c8a436c3fb07be 0x87c2ff8723917a 0x22841a98275044a)) (q (w 0x28b42188195116e 0x4442d486d490e3 0x15cc51688710da2 0x1c8c5c2487190da) (w 0x22dc3148275044a 0x1a0a391c67d032a 0x2dfc368489b928a 0x1cf45bf8870913b))))))) (q (q (q (q (q (q (w 0x28b4218886d113a 0x1bd431f863490e3 0x119408884450896 0x16a426184990e7a) (w 0x21c416f829d0d1a 0x109c09d8431145a 0xd6c4368355089e 0xc044b2808c8223)) (q (w 0x21c64cd80410c6b 0x21b42d4873d0daa 0x1a8244ec3ff0802 0x21b444e86d110e2) (w 0x1724520487187fe 0x11e43318854913b 0xe861d085d108ea 0x230615683a316b9))) (q (q (w 0x230423a885508f1 0xd341d087ef0cc6 0x252444e83e50866 0x304222844b0dea) (w 0x126456c873d08ca 0xffc20085a90986 0xa74346887105be 0x109c09d811110e2)) (q (w 0x1e4a088c35b06aa 0x259404683ab002e 0xd4c3d1886d1142 0xffc39143a18862) (w 0x21b408887a30742 0xd6c1aa844f0ae6 0xd5638186fc8223 0x44608880b106b5)))) (q (q (q (w 0x22821adc3890611 0xe86218842f07be 0xe0c2f6891b0c59 0xf9637e88630a56) (w 0x18a433d8b091709 0x1c0e4e986a88bdb 0x20ec3048165122d 0x2e1433d47239412)) (q (w 0x1fbe14a82e68e7b 0x17b242acafb0cfd 0xacc32d45ed8f46 0x10c417283aa90c7) (w 0x1e4a436c99b1482 0x28b41d5832907be 0x25ea1efc431085e 0x10c1ef8a4106ba))) (q (q (w 0x17242e385d510da 0x42c0468a910087 0xd7608880ad00fa 0x7f411c891d0f31) (w 0x27621efc5510386 0x289c30445d584c6 0x83610684db0c1e 0x10a307c35d0cfd)) (q (w 0x10e04683ab002e 0x21b6088810b127e 0x7f44308b5b10cd 0x10c03b886d0aa2) (w 0x162433c1110216 0x5e4264830900a2 0x283c2c685670b96 0x6dc100875b0e2e))))) (q (q (q (q (w 0xd344398235051a 0x1d2c1bf80bf0e6e 0x1a9c359894b046a 0x109c1cf85730d6e) (w 0xa32028c35d0222 0x1a0411a84890b6e 0x244c36140598222 0x146237805100b2)) (q (w 0xd7435b831f0741 0x1b1a02cc86700a2 0x219c02889130aea 0x14602c811103fa) (w 0xd7435b83e5031d 0x42c4338051145a 0x2c444de40598222 0x27440c7c1fd043a))) (q (q (w 0x9b42ac85de863f 0x143c4008773144e 0x1adc02c84bf09b6 0x10c1ed8077063e) (w 0x144218842f145a 0xd74088810b10ce 0x304147876880a3 0x162c25481c108ae)) (q (w 0x12743c34059888e 0xf961ef89d0863f 0x14450f81110c1e 0x2e243634051873e) (w 0x1f9c06485d488af 0xf7c03887c30d82 0x1c60e181fd0216 0x115a244c0510d15)))) (q (q (q (w 0x273407c8b4100ee 0xd741cf80710912 0x1c608881fd00a2 0x1bc44e680770085) (w 0xf7c087435d8216 0x273439086f4821f 0xd74087804300ee 0x43e21783db0216)) (q (w 0x63c37a81f30b11 0x16fc0218077139a 0xf6c087850b07ca 0x109c038826b085e) (w 0x183c0fe80510216 0xf9450f40438222 0x4441cf860f0086 0x1c3c2a54043815a))) (q (q (w 0x153459f8231038a 0x68c5b740518aca 0x3445be40718cd2 0x149427d8754821f) (w 0x27ec2a088770872 0x25fc2924111834e 0x27ec088828902f2 0x8d43ad81a70ace)) (q (w 0xc1435c418f87e2 0x7ce34a86a70d82 0x1741f88669031e 0x2de20c7c04310fe) (w 0x1ab436582b30796 0x10c372813b0d36 0xacc1228a5e86bb 0xf2e34f86930d2e)))))) (q (q (q (q (q (w 0x1aba1f2c2451341 0xf9435880ab021a 0x20cc10e805b0796 0x16d41f8826b0406) (w 0x16d4334815b06ba 0x63e0c7835d07e2 0x10ec1fc895d1105 0x2d4c212435d87e2)) (q (w 0x1d6c39481a70ace 0xfc421d86690d02 0x10c1cf887f00ba 0x1f41ae405d831e) (w 0x78c5bc43cb8b6a 0x1b9409d869b0d5a 0x80c2bf41e38086 0x9ac0f183c10b6a))) (q (q (w 0x21fa02ec18f00ba 0x4ee021813b03c6 0x16d435788890d4d 0x17425183cb031f) (w 0x24b413241e38276 0x16a21cc26b0b6a 0x10e434986af05c2 0x56c1018833043a)) (q (w 0xfe44fb80a70cd2 0x78c13583f10876 0x4ec2da805d0946 0x78e182868a80bb) (w 0x16d44b8823503e5 0x130c49b854112d6 0x7ce09d83f100ba 0x9c40bf80a71679)))) (q (q (q (w 0x10e62da8245135e 0x1aa422bc2b30f79 0xa8c21c86930d62 0x7cc30a839b051e) (w 0x8742a0856712d6 0xfc42da8971126e 0x17602e84c30276 0x2e5a09dc0430d0d)) (q (w 0x2ac13882770b9e 0x3042a0883e83e7 0x166223890900b2 0xacc020879d0735) (w 0x176575805c8873 0x122614784570d05 0x245444c85d11555 0x111c53c883b14ee))) (q (q (w 0x1ec49344a3861a 0x2ac0468295097f 0x178418684a30993 0x128e159804108ae) (w 0x19a4055815b0219 0x1ef2287c4a30d9a 0xe8c4b28b2707e6 0xb840468407080a)) (q (w 0x19a402080ab02b6 0x16c28786cf0dd6 0x17413583f10cfa 0x7ca1d1c13b0b6a) (w 0x19f424486cf0072 0x8742a0839b051e 0xe8c4e18b1b0c2a 0x4ec2da83f100ba))))) (q (q (q (q (w 0xa7424c82dc8073 0x43434442dd8986 0x19f402d8b770d16 0x29c16e805d04d6) (w 0xe41e0837713ee 0xe7c09d83f10b6a 0xc0c59286a48073 0x1a0202ec6a10d3a)) (q (w 0x17434b42dd8b72 0x1acc0c986ae80bb 0xb6c36a43038d6e 0xc0c1e4830500fa) (w 0x1ca441981fb00ba 0xfc411a89710952 0x8d43b780390276 0x1baa02ec13b07e2))) (q (q (w 0x1dbc09d83f1079a 0x4ec1f8823500ba 0x14ec21c405d8d02 0x36c2ca823d03f2) (w 0x281c23d80770a52 0x2b9c35381c30ffa 0x1b0c35c84db0566 0x16e457086950d82)) (q (w 0xfc401c804300ba 0x196c349405d8276 0x1a9426c872d126a 0x1a741598b251412) (w 0xb6e1f886970d42 0x198413b819509d9 0x37c44c85cf043e 0x282441d8a77122a)))) (q (q (q (w 0x1a24055844714f2 0xacc25180410bc2 0x8740868ac28607 0x2ac13a8277153e) (w 0x1b443668195088e 0xfc401c82db0606 0x1dfa086c05d0276 0x15943a08585043a)) (q (w 0xc3426442db832a 0x19f402084570bc2 0x434341844f0566 0x1ddc352410d80ba) (w 0x1721d1c6a10d3a 0x16ac15983a30606 0xc0e01c813b021a 0x11dc5138a7d1599))) (q (q (w 0x64c25784ad0eee 0x1b3436a844709b6 0xe418186970da2 0x4ec08685ab00ba) (w 0x145c18886088607 0x3ac0c885eb10ca 0x90412382451462 0x289c294801b0e1a)) (q (w 0x136c50387fd08f6 0xacc35086a50672 0xd64072891e8747 0xacc22b85e10ff6) (w 0x16ac1d1868d032a 0x19c08d40e5889e 0x5240a3836504ee 0x29fc30488bd0c6e)))))))))) (q (q (q (w 0x289c43289b70622 0x1b54033c4db032a 0x113c07286970da2 0x15cc08685ab0606) (w 0x17409d80390086 0x6641b2405d8d16 0x18a43048a970c6e 0x145428b84af095a)) (q (w 0x2041058a6281cb 0x12b4566820d0ac6 0x227c4098a27095e 0x2b8426d81930eee) (w 0x1972086c385088e 0xe402e813b0782 0x44c4cc8516828f 0x43435f411389b6))) (q (q (w 0x10c0a385b90d86 0x43609d867d0072 0x51e17e802705e9 0x65416d81130d21) (w 0x44e1e083f10d1a 0x1a320c9c0ab05c1 0x8743fa41998072 0xfc413580590417)) (w 0x4340cc81950276 0x598cfa 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47282624061446),(5,8560118009301034123397),(6,8560262142083443769477),(9,391858250309730311),(12,125350835830825),(28,1139543212312297559),(31,594280436058770428981498159121),(33,16979337303),(40,42374274409556773593550513404382642345),(42,1135030266031177938),(44,76473044619812282624155735),(45,633901773564562913994640523390),(46,1139537162985078871),(47,1153061708313116883),(48,77380587638373577205186729),(50,30239321489415),(51,21104009731681974697612733509286764585),(52,130306960736462),(53,69825297080375),(56,633901773564580931693564264617),(58,115459056910483),(63,391843407506776071),(64,69826370846779),(72,42540427911503047814773091204877762647),(80,1153060607593250980),(82,1085469776657350801),(101,70124486732196270763475077),(108,1026921882056982660),(114,21103786617748089683015001990297559088),(119,2068949396939297146772852771708964),(131,1035925232349929606),(134,76473044619812282624041024),(135,127008962584745),(136,5192923332063693587369925564293281),(137,633901773527655901848226242601),(143,103366039773321),(144,128105722560681),(150,33853944789827131569438764),(151,33854018585804027250196524),(152,56631425687559),(157,16980377687),(160,8560262138234951237713),(163,8560262142083443753095),(165,32644723642140245988024332),(166,1139534413736255648),(169,77078356138427326098120900),(180,77078097884011393944461478),(182,105015844151468),(187,42540427911503047814777594804505133143),(189,131957436235919),(193,56631627227183),(199,76473450448213245616980022),(201,38387121438453563717435433),(204,1139537160837136471),(207,1153060607593291940),(210,9445602264933326913681),(212,16980090944),(215,77380661164111953577377937),(216,132504104681649),(220,5192923328738999991459959509844140),(224,59380540940324),(230,9335160511064274591891),(241,1035875747950420009),(247,855785096552431766),(249,571992890830823430),(251,1148540514956067020),(260,572025876515348512),(261,12684107824),(267,1108009767241474203),(268,192970331111500),(269,12617850934),(279,77380624540861776449249406),(283,74357461319995124302078087),(295,125908847124681),(296,4648867771589467684908),(297,1148550411030372535),(298,4648863265240792809516),(300,140200686117036),(305,140200551833772),(306,42540427911503047814710027613069041719),(307,9372053980518251159702),(308,139650796011693),(313,31133566390147655244570656),(323,1153061705292783776),(326,9445818439365111021737),(329,178126320107589),(333,68010047270111171421732997),(336,1044961022799585413),(337,125908712800453),(338,571992890025566240),(341,626470505961068953752471863329),(357,8191327264457543311495),(361,4685972942113311342614),(366,141304224555072),(383,118760410235012),(384,224306412503116),(386,463918595274367017),(394,250093509938992619872183500836),(396,4169419074803425943564),(398,77380587633869427754893521),(399,1031448572972048548),(403,9445881507353221144751),(409,38387453479846891496267846),(411,88859848212345678522023959),(412,572019280922140745),(420,391858251249369095),(426,4685936917166730846270),(429,14161658060),(430,77380587593328782958321686),(435,8892375605650314944687),(440,9335097462319832473769),(446,1080987069898621072),(447,139653010940118),(448,2854842515467882828920812538370910755624509480),(450,508963389520404559),(464,1837530776884461600),(472,77078319244940828349309135),(474,1108004270018969750),(475,1013428127551529110),(483,3726683708984293662752),(485,9335137992515777126455),(487,572007736318550042),(492,30829637767226424826183686),(495,1148557005885464745),(498,69823350931511),(518,35738221920262),(526,123160269340877),(527,1071984270166769830),(529,125358822719635),(532,53332622778385),(541,9445818456959444811977),(548,216060880781411),(552,9445602263833748308143),(553,9408947493957323702462),(557,1315106623106613288),(560,77380587557297236624113832),(578,68726255394893),(606,972888032780026003),(607,21811093527),(613,633901773564576422045146423462),(628,7969961829224622252167),(640,1153060607593291945),(641,9445872502353862074537),(653,9408979023553701093560),(656,9445818463007429484711),(688,1837538475210555468),(696,1144052860663341242),(703,633901773564562913996251267240),(707,15369691337),(721,1153061708313116862),(722,140200686051478),(737,3186694),(738,6510329948),(739,3219462),(740,3252230),(742,167679415926828),(743,3317766),(744,3350534),(745,127008962543785),(747,1148557009375445175),(748,1108007568553853078),(749,572008834085085206),(750,9408947495606255362220),(752,43985364631593),(754,261234070108045349),(756,3350821),(758,34155733477830425617817632),(759,3285287),(760,2416646),(761,3350823),(762,216057927548972),(763,218256950870067),(764,217707194990636),(765,572024229395554336),(766,222105241501740),(767,224854020571180),(768,56631627014151),(769,14765711556),(770,68726255132717),(771,213861052039244),(772,216060075294796),(773,1148550411634352305),(774,463901000940683272),(776,563009333827764284),(777,3350847),(780,1107991623957405846),(781,508963389318750249),(782,3318085),(784,3187015),(786,30830929165428868883472390),(788,222657145061452),(789,219908701601875),(790,217709342736460),(791,34088820334614),(792,3187055),(793,968374535333134468),(794,3320805789321354543112),(796,38387527302855832113848342),(797,3318097),(798,3285359),(799,463924644199129120),(800,140202833862860),(803,139103322054790),(804,1085493419378811016),(805,8560329705973257527462),(806,127008492937417),(807,77380144857964065217847501),(808,108312969494662),(809,999917878961684551),(811,77380587633869427754893516),(814,9445872508401713160408),(815,140204578439352),(818,9408668240540568223894),(819,72846082639502610793832584),(820,1153060609002799278),(829,14905478154053365456928),(894,463922444504809545),(895,1107989974287310998),(896,69827377741886),(897,1031434277172609078),(898,9408812373322977894598),(899,463909248217432086),(900,463922444504735766),(901,1071984270166614182),(904,14765744344),(905,572017629976780822),(906,423386197419933718),(908,1153061709319864540),(909,69827377725500),(910,118761350307973),(911,60480052568134),(913,2555860939762476901350322098241609),(914,4649007398023202455628),(915,1026939476390772868),(916,140204712886465),(917,1153061709319733421),(919,127008023060630),(920,69827377872990),(921,572017632124526614),(922,968384434159108228),(924,1013428677508702409),(925,69827377872958),(926,14905478154053029838880),(927,4686035998007800373303),(928,1148557008301686972),(929,103366442467497),(930,16577429688),(931,70124818818631641123307656),(932,120960776249545),(934,463924642386993193),(935,76473450466230945615159479),(936,1153060608666992819),(937,3320765255823988736044),(938,139105066926284),(939,7932928714643804070023),(940,12617973907),(941,1153060609606779073),(942,14765719767),(943,9408668240540567339031),(944,1139541013222342862),(945,571992890495336480),(946,7010591510958125162646),(947,125906430869637),(949,56631627382820),(950,9445881522749269713084),(951,1153060608197492924),(952,77380587521269540660576461),(954,1144045712428294318),(955,572019281996062790),(956,77380587593332631719485609),(957,7932928714643804045462),(958,9076816019291618558130),(960,97317584117820),(961,121508719468666),(962,56630687752199),(963,1044961022799585444),(964,9076816018191838306482),(965,201766424133708),(966,33854018585810625662386222),(967,9445872508951535780027),(968,9445881522749001547998),(969,49483258363910),(970,31888924573702),(971,76171182117838041390874820),(972,16980091054),(973,74357129233564152391712914),(975,1085491218207924384),(976,4612194984565687156772),(977,62128917159968),(978,9335097462319832735945),(979,69827377856604),(980,508960090381426720),(981,9445818464106941382829),(982,633901471333153050184327495884),(983,140204578291884),(984,572010484829044791),(985,563017031214399533),(986,10133700616),(987,633901471333153050184327233708),(988,103912238432348),(989,436896996302069777),(990,40136872591401),(991,38085258954455229361668140),(992,563017029805252677),(993,103366442541220),(994,1040433780048076967),(995,508960089106333737),(996,4612194984565687418948),(997,12953559214),(998,12349489325),(999,138544975429664),(1000,74357830281905344559308966),(1001,69825297104947),(1002,4827785482278566801817606686490711),(1003,30238717313031),(1004,77380661434359820211175599),(1005,563000535318634528),(1006,391851654179504150),(1007,1044961022799282309),(1008,563017031214735452),(1009,906210496653181138927253831743),(1010,1126035161940942995),(1012,1108009218291196054),(1013,131947905556553),(1014,1135012672032932018),(1015,11953940563712092479558),(1016,1044961022799282285),(1017,14497276100),(1019,8389140528),(1020,9445818464106941358256),(1021,40135395975206),(1022,495452589698629654),(1023,62127306489873),(1024,572024230469492830),(1025,106115691372716),(1026,14362534021),(1027,74357239914028594649227462),(1028,9076811514592278274246),(1029,972895730301067411),(1030,9408965501208202059959),(1031,109960826789897),(1032,1062975421307985957),(1033,60480052568102),(1034,2761029),(1035,9076694401758298259591),(1036,828731058497036380),(1037,1144046262788087982),(1038,38387490413869084560539692),(1039,53330676531248),(1040,8781695141208258961583),(1041,1148550409084141728),(1042,77379554481080115515695264),(1043,77380144799408473029337248),(1044,563017031214735420),(1045,563012082606833700),(1046,62127306473489),(1047,77380661330747888502112416),(1048,16845865144),(1049,1153060607593251000),(1050,77380144655277889710121120),(1051,9076843046387409543207),(1052,8523251547150365376687),(1054,9408708773487305965734),(1056,103366442164357),(1057,9445872513900143747260),(1058,1153061699789250623),(1059,463918595878494230),(1060,9076843046387410083975),(1061,572025879736934494),(1062,12953510062),(1063,15235219620),(1064,77380144857962415681773744),(1065,1824027674583752780),(1066,1148557008099082294),(1067,125908847050953),(1068,508966136420106257),(1069,106115691421879),(1070,12282306693),(1071,9076874545743393079471),(1072,1107986675685253270),(1073,9445881440274957803575),(1074,572019282331623472),(1076,56631627399206),(1077,77380144799411771899838671),(1079,1783495277937418316),(1082,118209782145156),(1083,139103322177746),(1084,8892375604550803497161),(1085,139101174472878),(1086,9076870068535266418886),(1088,77380661402821421431185430),(1090,14161068164),(1091,62125158727697),(1093,98410451886102),(1094,508960090381426753),(1095,213310356652101),(1096,563009333827960868),(1097,508960090381459488),(1098,1080994217999302821),(1099,1080994217999442085),(1101,900782054391398432),(1104,1837530776884428881),(1105,563012082607079492),(1106,69827176046639),(1107,4648867771589669011500),(1108,495452590638030889),(1109,563003284902903825),(1110,4899127313),(1111,62129655373895),(1112,1819489987276906528),(1113,16845832356),(1114,9076798001593969074199),(1115,508942496047636512),(1116,14430052485),(1117,12953526326),(1119,70125667467949770584162437),(1120,574467049787510283661124100128),(1121,562985690770808864),(1122,1108013616337707209),(1123,69825498669088),(1125,633902378359595187678180262094),(1127,106115490046116),(1128,45633893752854),(1129,12885696545),(1130,1153060607593136300),(1131,12953551031),(1132,968380035508920470),(1133,35737148137504),(1134,9408812373322977894601),(1135,139102650998985),(1136,68725651284027),(1137,69822679752751),(1138,120953057730596),(1141,1153061709319905485),(1142,8389361723),(1143,7084396493396611768328),(1144,26642669591),(1145,40134926139414),(1146,24191940468742),(1147,2140070035821533929511),(1148,9224480048822248685715),(1149,47833655017479),(1150,9408965508355497582782),(1151,77078245444448236198174892),(1153,1148557009039663292),(1154,30239858483222),(1155,33853243727977340482420752),(1156,105565734109348),(1157,2398355982998862823446),(1158,9408979020804318355649),(1159,563005485335814217),(1160,1067478469435760772),(1161,16980123831),(1162,56631426162767),(1164,2576143337577404545406726624821264),(1165,572024229798355023),(1167,54980682227718),(1168,981902929958609095),(1169,5172623582532897679568312717508646),(1170,123709890871500),(1172,41786274258950),(1173,15101305038),(1174,571992890830938144),(1175,9408979023553701462238),(1176,1035950524204638342),(1177,139104261480615),(1178,9445881522748464226476),(1179,9335178533710866424028),(1180,139103322177732),(1181,77380661380308928101482672),(1183,12214525975),(1184,1080994217999040653),(1185,59380540940356),(1186,508960090515644448),(1187,14610393316863263711264),(1188,56627600588807),(1190,508963389319012425),(1191,55531578957860),(1192,74357498236005667703169159),(1193,495452590638030895),(1194,88517196365916),(1195,9335178527112722612397),(1196,1085495068914892973),(1197,1085497268072390820),(1199,8302025735599782428837),(1200,609136019573626447386241253544),(1201,572019281391935567),(1202,27448238103),(1204,77380661294714143680905388),(1205,1031448024491638985),(1206,8302025735600587817128),(1207,569509848836932696514374058118),(1209,77380144848956865694474416),(1210,47834259308599),(1211,6510313552),(1212,77380144799411771899830473),(1214,9445881521099398504670),(1215,1085491219885859020),(1216,9445881514501254799550),(1217,9445881516150522241214),(1218,1067479020533858469),(1219,125908578615497),(1220,1148557008569901247),(1221,70125593482758460514418760),(1222,1062977070777835684),(1223,572010485164728385),(1224,14497235149),(1226,9076798002144061571207),(1227,9335137996365948010660),(1229,53331481927712),(1230,8560329651539981877303),(1231,1130525566757953671),(1232,4362584124),(1233,8389140542),(1234,572025879736934462),(1235,125909182677193),(1236,125908578541715),(1237,391858252457369607),(1238,1139548159779504321),(1239,571992890830938160),(1240,563017031214440493),(1241,571992890495352854),(1242,1135039063399170237),(1243,508967236401635369),(1244,1085493418707771593),(1246,53330676531260),(1247,4990042282019735149658621567631494),(1248,9076798003793396162710),(1249,9335137994716412084412),(1250,7932955736241568268438),(1251,1148557009375502556),(1252,13503584177088541343783),(1253,140204713017569),(1254,127005875314838),(1255,12349530276),(1256,12617965737),(1257,15369429161),(1259,40047699464041621140919992578110488745),(1260,8523251547150365376678),(1261,9408911461862038323398),(1262,9408924972660920205478),(1263,38386715538020300621275180),(1264,77380661420846272550281435),(1265,10335994003),(1266,123709689569481),(1267,9445872513898734149806),(1268,68725987065921),(1269,14161477796),(1272,140200686117053),(1273,572025879535558743),(1274,8560320698774741164228),(1275,9445818456959310438560),(1278,16980386007),(1279,16980336856),(1280,9408979023553500029150),(1282,33539064520742),(1283,495452590436966473),(1284,495452590638293065),(1285,9408965501757622247602),(1286,9408979012556504359090),(1287,1153060609002799277),(1288,10846928735012546469897),(1289,463920245481504839),(1290,4649011904371877331020),(1291,4169419075903608659990),(1292,120960373563591),(1293,1315106069525348360),(1294,51682885427238),(1295,139652338819167),(1296,1080917243191697440),(1297,9664471073),(1298,62127776063527),(1299,69826371084375),(1301,15235514564),(1303,459392453443903494),(1304,17531416839961858464342022),(1305,508967237542551600),(1306,14905261978522136944672),(1307,495452587550883862),(1308,495452587550908438),(1309,999917878961954963),(1310,572024230469533775),(1311,103366375317668),(1312,1783478785128718412),(1313,120960776216709),(1314,572025878663061566),(1315,963883583378350217),(1316,1148550411634647206),(1317,3800484190580187258921),(1318,463901001410486280),(1319,37783101318059662709833774),(1322,9445881521099398504638),(1323,574473998380395573308752715798),(1325,9445881521099197177919),(1326,391851654649405462),(1327,47833453936695),(1328,1107989974287311014),(1331,55531914371117),(1332,463904850170945558),(1333,40135395975204),(1334,1035941177416278183),(1335,69827377856572),(1336,3800470670434181120006),(1337,34156176249234388490338350),(1338,1035941177416278159),(1341,436891499951816712),(1344,43985364615209),(1345,68726725271643),(1346,15053106176229332729888),(1347,1157565304919687264),(1348,980486898678163469707078221865),(1349,27203708975711765798461486),(1350,62129789599789),(1351,8389402718),(1352,47832446869511),(1353,30829748429675369062522886),(1354,563017031214809165),(1355,1819524072808636460),(1356,77380144857966263972266129),(1357,67627347927078),(1359,56631426015279),(1360,62128782958640),(1363,38085775490320789081276492),(1364,224857040805970),(1366,572025878461669447),(1367,572025877991931983),(1368,131945757810729),(1369,427893097126002694),(1370,563017030409134125),(1372,1139534415548391608),(1373,68726724984891),(1374,15053115173532311601228),(1375,4095641094161963606038),(1376,4685936904520669257750),(1379,72846304040972138493558980),(1380,68726725025851),(1381,562985691710447648),(1383,33551455035462749084246022),(1384,74357498236005667501957255),(1386,1148550411634647238),(1389,68726725247027),(1390,633902378470199081030495633462),(1391,1157565308946219104),(1392,1157564200911634496),(1393,139103053660364),(1394,9445881521098123124919),(1396,77380144848951916751347888),(1397,16980041792),(1400,1085497268072390852),(1401,508966136890007593),(1402,906210194089666827543739220009),(1403,1819489987813892140),(1404,132503634845865),(1406,125906699346089),(1407,140200013987863),(1409,633902378027517761154866208951),(1410,77380144857960215047700649),(1411,508963388110798895),(1414,572024230469156911),(1415,572019281996046398),(1416,76471531788648105603416127),(1418,572024230469533743),(1419,2361467000100808409132),(1420,418877101442646084),(1421,9335178533710396661980),(1422,16577396900),(1423,508963389318815791),(1424,62129655373872),(1425,8560329651540653170743),(1426,4685981958111746515017),(1428,97314363261008),(1429,311980235037594166445973274646),(1430,77380144799410672119685280),(1431,8560226109437797523465),(1433,1085491219885859022),(1434,2292073234949162710815533139550214),(1435,633902378470293669817414828225),(1436,9445881522749001294014),(1437,42540285907390561996526975170991505576),(1441,77380587593330981445533873),(1443,5192923330552536312854939442839735),(1445,626473529050466816413817823404),(1446,77380661434351573471559863),(1447,47831507533831),(1448,9408884439714383716527),(1449,77380144830928721678827695),(1450,1130507972356915350),(1451,4685981962507846737926),(1452,2069028632356399463574783756935207),(1457,391843406298660871),(1459,75868987556423631027691686),(1460,139103590686921),(1461,16980353230),(1462,1148557008704340161),(1466,1040433780786299047),(1467,571992889958408224),(1469,1139534415548350590),(1470,127008962584740),(1472,14905541230836763295776),(1473,1044962122512277637),(1474,222105711386670),(1475,34155881069802362478600214),(1477,119860794851527),(1478,76473819396607720264401065),(1480,10804707336),(1481,213311967297605),(1484,51683154124822),(1485,69825095983126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742400,get4 s2742400 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742400 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66402c80670ddd 0x15cc08681130b56 0xe402e82df0086 0x4ec5b4813b0cfa) (w 0x1c2201cc68b00ba 0x140202cca090b22 0xe409d85b907e2 0x2344423405d8d02)) (q (w 0x16d40bb809080cf 0x9bc09e88f48123 0x1d04254821d0382 0x162086c3f11396) (w 0x44e22382b3066e 0x28c4539819110c9 0xe144098a270576 0x91c12084db0eee))) (q (q (w 0x9145608a5e82ef 0x9ac048419980fa 0x24601c805d0276 0x16408986010be1) (w 0x7f43b288d480b3 0xddc3bc8077127e 0x16d41f8835d093e 0x42c11e80590d06)) (q (w 0x28fc060831480b3 0x9d4138821d043e 0x1394202867f0156 0x1a0c504835509ce) (w 0x2440cc8059088e 0x44e01c805d0276 0x9d426c817f1609 0x27dc1fc80a70b32)))) (q (q (q (w 0xfc402c81130876 0x66401c813b0b6a 0x166344805d0122 0x24605585cf0e79) (w 0xacc53841138f0a 0x2b7c1c08740841b 0x44c1f880430df2 0xe409d810b04d6)) (q (w 0x16402e8447153e 0x1d041ef867e8227 0x4ec089869107e2 0x5ec03741138072) (w 0x2cc33f866b126a 0x9bc138817f014e 0x1cac18e821d1282 0x15944e585ab0e82))) (q (q (w 0x432037c69107e2 0x24437c40b38f0a 0x1e140f480e70166 0x4ec089806f00fa) (w 0x16402e80390216 0x5dc346406f8d12 0x2cd2059c1990216 0x20415d80e50306)) (q (w 0x1ddc5928a271026 0x2cc34684db070a 0x1a240cc810b0086 0xe402e805900de) (w 0xfc40308b1a80b3 0x1ff40f0847a80bb 0x1762da805c80c3 0x64430484b510c9))))) (q (q (q (q (w 0x6c0758a310bd6 0xacc19c87fd08f6 0x91c12084db144e 0x136c5878a0680df) (w 0x16e4281406f80de 0x25ac2a2831e8167 0x1ff42c883aa81cb 0x1a02075c07d14be)) (q (w 0x4ec086c3f10166 0x39606880e48227 0x44c02c41778d72 0x133c32041138072) (w 0x1be44e585ab15ba 0x17bc508417b87e2 0x102c1ac864505d6 0x14bc1c18479142a))) (q (q (w 0x60e1598709108e 0xcd420585c70c85 0x25d43fe83ab0706 0x906159807d0f0a) (w 0x1ff426f84dd0305 0x2c4413841838566 0x24fc57e81fd043a 0x5ec0c180770156)) (q (w 0x17408580430482 0x269c381417b8276 0x5ec07286828307 0x60a072c13b07e2) (w 0x3940cc868d00de 0x4ec02e83f10216 0x1a2c089803900b2 0x28c04f83188073)))) (q (q (q (w 0x17242028b810c5a 0x23401b8b870b9e 0x2d8c04840598156 0x27e122899c80df) (w 0x151429d849712a1 0x162c44a81d881cb 0x191c11b87988227 0x243411741138226)) (q (w 0x16d41f8803904ca 0xfe4155417b8276 0x1ae40208639011a 0xa220ccc50b0d2a) (w 0x8d44d681a70222 0x8f40cc85b507e2 0xe4237817b133a 0x1f41f885b50cd2))) (q (q (w 0x66402d41118276 0x11bc03e811108c2 0xfc42da8a0f0072 0x2bac0c741118276) (w 0x44609d811102f7 0xf9409d85b504c9 0x7741018833043a 0x9ac09d85b507e2)) (q (w 0x16d402d418f8222 0x1ec046405b8276 0x2ac10e819983e6 0x1aa441981f38082) (w 0x8de13582030d26 0xd042928781087d 0x244400182d706da 0x107c49b8a2b043a)))))) (q (q (q (q (q (w 0xe7c5a58367168e 0x13d42aa85b507e2 0xfe40c9426581fa 0x104341419382b6) (w 0x8f40fc8077011a 0x662144c0a704e2 0x1b3402081998156 0x19f4144843f0326)) (q (w 0x24dc2c4851d043a 0x64e07e85550b6a 0xa3c33e87bd0d05 0x1504245839b055a) (w 0x3f413281930a7e 0x1554507866909ea 0x16c11b81c30072 0x16d4088818f04d6))) (q (q (w 0x8ba02dc13b07e2 0x10c57086810e52 0x6e2021c13b07e2 0x26b42c681550a82) (w 0xfc42dc8235033e 0x1d4c0c6814a8223 0x2541e7831914e6 0x23404d809d0132)) (q (w 0x10419c824b0492 0x1ae4361807d133a 0x10c08886950d7e 0x16c253813b0072) (w 0x1a0445d8ab88087 0x4ec1f88043012b 0x1942e78a348087 0x29aa04cc67d0156)))) (q (q (q (w 0x1a940a5c0c1032a 0x1d040ed86f90daa 0x2661f88099043a 0xe40ee8203013e) (w 0x9ac02d84a70276 0x16ac5a6418f8086 0x9da0c9c6930d4a 0x67e10e80ab1562)) (q (w 0x28437c814b0da9 0x10c02d819f0e82 0x4ec1f8818f0326 0x82c477414b8072) (w 0x1be436a81950082 0xe40c9814b0b56 0x9ac02d813b07e2 0x22da0a5c18f0086))) (q (q (w 0x82e36881b98156 0x173a0f9c21d03e6 0x6644728b850026 0x46c0ae81950dda) (w 0x452009c041022e 0x89410f8b7701de 0x1b4410580ab032a 0x7cc48480c10026)) (q (w 0x11bc0c7814b0cfa 0x16c09d83f10072 0x252009c04304d6 0xf2c0bd404387e2) (w 0x25b202dc13b0026 0x21dc08885490406 0x4ec0ee83c107e2 0xe2414b8112812b))))) (q (q (q (q (w 0x14ec2a085490a8a 0xf041f888771272 0x16c04a804281df 0x282021c13b0026) (w 0x257c2a282030e9e 0x124c1e088770afe 0xe42da83f1141e 0x10c135813b0026)) (q (w 0x4ec009803901de 0x10e09b86688027 0x2ec005802700a5 0x5340db87470996) (w 0x10c3e286810402 0xe424a85b5141e 0x2e009813b07e2 0x2c09d81110d01))) (q (q (w 0x16d41bb80708017 0xe400580ef092e 0x2e009813b07e2 0x275c52381d1024d) (w 0x2be427a836d083e 0x12542c4866900e2 0xfc450780430f8a 0x1f4446a405b8b6a)) (q (w 0x125402d85370a7e 0xfc450780430f8a 0x4ec01c839f0b6a 0x296c13840438026) (w 0x16ac3cc80ab09fe 0x16e10e86910aca 0x1be03e80ab00dd 0xfc401c805b16f5)))) (q (q (q (w 0x13aa02dc00b0276 0x26bc2fa86630322 0x3b410e85eb0be6 0x6f40df81650242) (w 0x7943898407003e 0x9142ed8a5f03d2 0x11bc03e805b013e 0x2c009810b0072)) (q (w 0x7f42aa8a6080b7 0x15342d587d880e3 0x1f143cc80710d6e 0x268204ac2390462) (w 0x87404a80a1847a 0x1d044e886b6812b 0x1ec2e74095812a 0xce405580591702))) (q (q (w 0x16635486af0d66 0x1f1402c80a100e1 0x86c10e82390462 0xfc401c805b012a) (w 0x2c02180130276 0x21dc07286468017 0xe4009800b0782 0x26142c5400b8276)) (q (w 0x762009c5430a92 0x1dba021c58b08c6 0x2c09d83f10352 0x242400981d480b3) (w 0x4ec16e80588027 0x16e154846a80b3 0x2d9a038c92d0131 0x2c6c24684c30a42))))))) (q (q (q (q (q (q (w 0x2ac038407b8896 0x16413581dd0406 0x16d403d40718276 0xe410e879900e2) (w 0x4c09d83f10016 0x9ac1f881dd0406 0x4e005813b00b2 0x2ac5c088fb0b9d)) (q (w 0x67c0c986a100e3 0xe400583f100f6 0x1643cc821d0026 0x35c02d40138276) (w 0x16d40cf867c80b7 0x4e09d80590026 0x19f40208ab10235 0x4c4e189090182))) (q (q (w 0x4ec02c826b07e2 0x49a009c6830016 0x4e4424870b02de 0x71c0e280090f8a) (w 0x43400940598a7a 0x1be203dc00b0276 0x56c248809f00de 0x1acc03886b680df)) (q (w 0x10c10e879900de 0x1ec1f889d3171a 0x4ec02e846700a2 0xdc406885d300b2) (w 0x112c00984911706 0x60a021c0390016 0xfc40598177013e 0x34423380510daa)))) (q (q (q (w 0x12441b8813b00ba 0x2c22580130ba6 0x257a009c0430072 0x43c268813b07e2) (w 0x2df414e848f08ca 0xe4005844b0026 0x4e2e6819c8017 0xe61c383bb075d)) (q (w 0x22021c4f310f9 0x37447b4051801a 0xcac29783a480b3 0x12ac28a405d922a) (w 0x23445a82ea80df 0x1ee005868480e3 0x2b9204ac03103f1 0xb0c1d740998822))) (q (q (w 0x136c54d85948143 0x3961a185228167 0x28620983bf0141 0xb0c1658a3b00a1) (w 0x14620983bf06d2 0x3b62258b750915 0x229a077c003010d 0x276a086c2290456)) (q (w 0x16fa087c4fd059e 0x4462c6858b0aca 0x44e56a80311491 0x48606b884f0fbd) (w 0x2340df80150f29 0x5648581e503d2 0x4ee29e8549075d 0x130201fc363007d))))) (q (q (q (q (w 0x6c20a5c5ff0caa 0x2584145814d8392 0xe0c20286fc82df 0x8043e5874282ef) (w 0x60e20d81f682f7 0x30c0e081430229 0x6461898b18831f 0x1c4a0c9c2190811)) (q (w 0x6540374199848a 0xe741ed857c80df 0x11ea0cec28f08aa 0xb62074c0e9056e) (w 0xfbc412419f8676 0x66e2e6819a8353 0xee2040c2490101 0x10543f441c1810e))) (q (q (w 0x103c1f5843c8393 0x7ce0e18a0c83a3 0x282a0fbc55b0fc1 0x2c543a9420b8386) (w 0xfa41f082230456 0xe0c54183a48433 0xd7c1fd842c8437 0x89629583a8843f)) (q (w 0x8be4f1838b042d 0x844099825f0475 0x8de4fa87968267 0x17fc527822b0af1) (w 0x1694016883c8477 0x20a212fc1c303f6 0x156c3d38a3d0432 0x2a7c13942198956)))) (q (q (q (w 0xfa43a94265888e 0x9ce111822b07c2 0x10ca106c0370419 0xaae1ab828987c6) (w 0xe72021c2cf0085 0x1314232400f801e 0xfac1f78b8a8577 0x1832165c43d0882)) (q (w 0x6c04642db8082 0x104038401b806e 0x201a170c3f905bb 0xe5a181c553059e) (w 0x2cb218ac38707d6 0x744184431987de 0x9da0e8c8270632 0x1f5a18ec1490286))) (q (q (w 0xe2c1cc431f806e 0x26c04e857c866f 0xb3402382f88673 0xd5619786248683) (w 0xd5e11584b30af9 0x7921aec5cf1161 0xc3414a43719656 0xc3620789c0852b)) (q (w 0x24ea1c0c38b072d 0x20dc1d5439d8b5e 0x28121d1c07d143a 0xeec0e843a5945e) (w 0xf263c58af483a3 0xa121e5c1bf00b1 0x21ec5a1414d829a 0xf542a543cd834e)))))) (q (q (q (q (q (w 0x10e2a9804287ab 0xb5a1f2c0370b91 0x25f21f9cad50226 0x17c38244098b62) (w 0x165202fc33f0676 0x111c451433f848a 0xf362db83cc8817 0x10e62a789891671)) (q (w 0x10fe2d6854f166d 0x83a21cc5ad0871 0x153c497420f837e 0x10a22ac4f70836) (w 0x1f8c2cb4043891a 0xbb400b82c088af 0x2dc49642c185ce 0x6ec2dd8a9888c3))) (q (q (w 0x118e1f783088377 0xc6222ec14508b9 0x4fc13a43198b76 0x91400a84610913) (w 0x21bc4a344a3816e 0x12b62b588ca894f 0x23aa257c2a90c05 0x5e43c844b58b52)) (q (w 0x16a42b285a113ce 0x13260bc85068983 0x132e14f88750e5d 0x5b202ec32900b9) (w 0x2b420a7c211029e 0x1df20b6c555059a 0x7ac03a42118722 0x7e203ac1c303aa)))) (q (q (q (w 0x155407e882102f2 0xc2443c82d682f3 0x7e41a1881b0106 0x15bc003864b0906) (w 0xe2c2a587af042a 0x4dc2aa844b0386 0x85c1098075026a 0x112c2aa838b0a96)) (q (w 0x55c0ec40758386 0x4e409bc0d508ce 0x1d40e1844b01fa 0x85e3d2875483d7) (w 0x152c10b85711431 0x5e4041807305ae 0xd0c09b813916a2 0x1d40f5864b0906))) (q (q (w 0x70c2258555000e 0x70c2258136800f 0xa8c15d830880e7 0x7e410a854b0712) (w 0x70c23f82d7005e 0x112c1b389590272 0x2203ac4f30aaa 0x85608081eb81ae)) (q (w 0x85410bc7df0011 0x1d424382158202 0x1d62aa844b000e 0x85e00480d7042d) (w 0x1c22582150905 0x4dc13142158aaa 0xbc0bc81f91036 0x112c10b81010c96))))) (q (q (q (q (w 0x8542aa80070386 0x5b41508008826f 0x112c10a813700ea 0xb545684075800e) (w 0x13cc26a41378aaa 0x76423383090462 0x112c0048651054e 0x5b40f5846882db)) (q (w 0x3f403981390f12 0x70c2aa84870902 0x112c03a8137000e 0x1f442c184d482db) (w 0xe3409c854b01fa 0xa9c0ec83090f12 0x2406b846908ce 0x1c0e1855500e6))) (q (q (w 0x5b4167844b026e 0x1234346400780ea 0x2240fa4073800e 0x70c2aa81fb102e) (w 0x25941c183a880eb 0xd4430b861f0c0e 0x1ef42f0829506b2 0x1a643de86c8826f)) (q (w 0x1d6442d89d882db 0x1d60e181fb00ea 0x113c33e81370d05 0x1cc1568491091e) (w 0x2ac5c04137800e 0x31c0b284ef028a 0x12a431885e90a2a 0x11ac30b861f0c3a)))) (q (q (q (w 0x17840608351052a 0x65414787fb14d6 0x4dc34c86c902da 0x123c225846f089e) (w 0x1cc00382ad0922 0x1c23e80750d02 0x16c1e9806880e7 0xf5c0494069895e)) (q (w 0x1d604189e3045e 0xe1c2a580690012 0x155403982d5059e 0x152a034c1c30896) (w 0x112c0e1838700ea 0xc8c4da40738aaa 0x35c02d81d90b02 0x166c264405b895e))) (q (q (w 0xee424589c5068e 0x1d62aa80850202 0x1d402d80730011 0x112c2aa83870a96) (w 0x1a4003848d0386 0x35411c81d880b7 0x1f2c42f80ec80e7 0x7ec46b87cd045a)) (q (w 0x1a603481c30aaa 0x2c0ca87f70d1d 0x1a1433e86810d1a 0x16c0038491091a) (w 0x354467400780d2 0x99a02dc8030f96 0x1a60e187cd0cca 0x1d614b837305f9)))))))) (q (q (q (q (q (q (q (w 0x15f40af83110ea5 0x1f6c470827704e2 0x24e5a785c8810b 0x1c7a076c5331355) (w 0x722080c8691392 0x50c2bc41378a9e 0x1cc20afc22704de 0xc9a0b6c70102ce)) (q (w 0xf0439c41798b66 0x2662b580988393 0x17a0f5c3bb0629 0x96c02d405f8836) (w 0x856121890a80b7 0xfa106c0410419 0xddc1ce403f8216 0x16bc2b589e0845b))) (q (q (w 0x1ebc0b58482845f 0xd2a0b5c54d0a7e 0x2af422b423186da 0x8ea133c5610cc6) (w 0x116211dc3010ab6 0x200c0f8426f827a 0xcb409742a783f6 0x10b440e81670a1a)) (q (w 0x79215dc7010e62 0x2652103c207040a 0xe9a167c54f082a 0xb5603e897506aa) (w 0x2ab216bc00b0db5 0x27438d4315865e 0xcac39843278136 0x59c23d4329865a)))) (q (q (q (w 0xa54174416782c6 0x10d41cb429585d6 0xe241f5896a865b 0x1004239873286ab) (w 0x32a1b3c07d01d6 0x34c09540cb809e 0x107c015817c871b 0x24ea015c48d01fe)) (q (w 0x29041d040ff8b62 0x1dea1c8c5c90ba2 0x238c20643a18386 0x118425180790ec6) (w 0xf8c2bb43d3816e 0x62e0c588c287af 0xfec18088a10511 0x135a144ca8507fe))) (q (q (w 0x29ba0acc159064a 0x1c6a192c4b914ce 0xf741e7842f012e 0x10040b640978802) (w 0x1984080812c879f 0x16bc21d44578c52 0x1166303888e8877 0xbb210dc21b0f25)) (q (w 0x2582230c291090a 0x6cc052447d90be 0x6ce02788be814b 0x169a1a7c34f0861) (w 0x29ba23fc5050f5e 0x2d542d3431d863a 0x122e1f38976890f 0x193c18444a386be))))) (q (q (q (q (w 0x12be278822f0b5e 0xf9c11480850865 0x130422a8b6a810b 0x12e61958a1488ab) (w 0x11e426c80db090d 0x15da243c55108ea 0x10b61f1842d0622 0x83a1c6c04f0719)) (q (w 0x1c52107c5630492 0xff4527436786ce 0x21605880848983 0xf62084c0250211) (w 0xbac48285331522 0xabc55083a90bc2 0xc1c25643d980fa 0x145c0a1819a860f))) (q (q (w 0x1f4169419b8a26 0xd161a28a7485a7 0x1a3a189c3130f81 0x29ec25344ad8016) (w 0x133e2e48a888993 0x1346225848d12b1 0x23ca03fc0ed00fd 0x10405684c911e2)) (q (w 0x13262da877081db 0x4b2109c2130271 0x165419a8753161a 0x106418344ef8e02) (w 0x13ce1f78748860f 0x76a27fc2c705e9 0x8d44818729112e 0xc401282f68a03)))) (q (q (q (w 0x8c01782f68063 0x135a018c03103de 0x25cc1c681b30196 0x244c0ff81b7093e) (w 0x2362065c3770b76 0x53459d41b39006 0xcc5c8879e829b 0x103c1d683090536)) (q (w 0x6cc03b83bf0826 0x7fe19184d68367 0x148c24981c308f9 0xddc2dd828112e6) (w 0x124c164800c8537 0x1442848524801b 0x104c01c405186ee 0xd2a164c5090eea))) (q (q (w 0x421c6c2c30826 0xc2440482f105e6 0x13340ac8155071a 0x18c02882c90a46) (w 0x9ec401825d04b6 0xc41a814d0176 0x3448985bb0aae 0x18e1df80cb06ee)) (q (w 0x9e40ab82c90a45 0xddc2dd880304b6 0xa040b742798aae 0x155c14d416f834e) (w 0x25e20d3c5bb0516 0x16ec0ab81ff0366 0x5bc0d341579226 0x5be2ab85bb04f2)))))) (q (q (q (q (q (w 0x20342d1854308f9 0x69e2ab825d082a 0x5bc0ab80d7139d 0x340d38557029a) (w 0x16ec1df80cb06ee 0x14424c8062829b 0x95c12d82790362 0x32c2dd81a7029a)) (q (w 0x7ec1bb83bf001a 0xf041f78a42801b 0x2644c1830880a3 0x290a031c5bb04ba) (w 0x2661e0830907d6 0x25ba0a6c2c5158d 0x420abc27b0506 0xbcc0ac84d702aa))) (q (q (w 0x55c292852310a2 0x24c41a18441100a 0x244c00183770b76 0xa7c04c814d0196) (w 0x7ec42040038782 0x1a44347871b043a 0x290c17b83db1226 0xddc1e0829f0006)) (q (w 0xf44221400380c6 0x14400140118882 0x6ea001c68d001a 0x70c06c400d8952) (w 0x127c24c805183f6 0x9401181ee80c7 0x14400488030c92 0x7ec0e184bd0f9a)))) (q (q (q (w 0x2d4c0bd40518782 0x16ec0318051036e 0xfac38840518612 0xc34680510782) (w 0x202c18689208007 0x1462ab83bf0106 0x1a0c00183c109e5 0x15ec10e88d68007)) (q (w 0x18e34783e70ab6 0x25c3d3842d0575 0x156c38d822b0446 0x18c343409787ce) (w 0x182c08340638006 0x18ca04cc285051a 0x135c036841d009a 0x1494291849902b2))) (q (q (w 0x13e40b980bf06f2 0x26411987cb0502 0x94c2d2825f107a 0x1ba412e8a871046) (w 0x1f3a026c1c303f6 0x208c12983f9014e 0x12ec2fa40cb83f6 0xcc427686590c12)) (q (w 0x14a42ae847708f2 0xf9c2be857b11da 0x20e406586fb0dea 0x36c3e5880302b6) (w 0x87402681c303f6 0x20f4348404d8466 0x1360e181fb009a 0x16c412f80991079))))) (q (q (q (q (w 0x18c026869104ba 0x7ec34180030d1a 0x2fa026c9130386 0x89c2ff406386f2) (w 0x2fe12d88388133 0x762065c4ab0f41 0xfec5cc40d9838e 0x53625587c8820f)) (q (w 0x7a20aac23f1595 0x26020abc1e50796 0x27c40d2415989fa 0x674065415b835e) (w 0x1a120b7c4ab0c22 0x3c4f5417380fa 0x106c3c8400f872e 0x2dac5b6417b89fa))) (q (q (w 0x69606d89dc833b 0xe5a0d3c6071725 0xa8c1ca41af87da 0x35411981d28363) (w 0x101c125823a8367 0x1cc439d8081152a 0x2a5a0ddc55b144e 0x124c11641ef863a)) (q (w 0x8b61ba84c883ff 0x10ba11dc3ff069d 0x229428b425387ba 0xacc075425789c6) (w 0xc4c1ac82ec81d7 0x238c5c289a084b7 0x9e605582450ec6 0x9ee194831505d5)))) (q (q (q (w 0x232140c50b007d 0x22945454283864e 0x28f428a8a83040a 0x2a54398873b14de) (w 0x7142a5428b8ab6 0x874065428d8ada 0xeec1c381b08537 0x85c2a289868363)) (q (w 0xcdc17a82fd004e 0xb162a785d88577 0x237204cc2210131 0x173a110c387077a) (w 0x26f446d8a97169e 0xc0c34542c98162 0x1a3a178c387077e 0xbce34686890816))) (q (q (w 0xbd61c383bf072d 0x874348871b0d1d 0x104c09d8667023e 0xefc1ed89210442) (w 0xfc41f783eb0612 0x1dac344411f85ea 0x110413f80d90182 0x47c25e82030b76)) (q (w 0x104c1c38399051e 0x161c1df805106d2 0xbd41f783eb0612 0xc241df83030d16) (w 0xe1c17a83ef07d6 0x1bac0fb86f080a3 0x1a3208fc6f30dea 0x1a3c344828f029a))))))) (q (q (q (q (q (q (w 0xefc2c3839900a2 0xbd41f883db070e 0x4ee1c3898680a3 0xe1c1cc828f05e6) (w 0x884181813b023e 0xf6c1c383bf0612 0xbd41f783eb07e2 0x1a24454867c823f)) (q (w 0x21c01186670cfe 0xedc08f89b900a2 0x2842ab83bf0586 0x21a09dc2f1070e) (w 0x4ec26c82310052 0xb0c20983b700a2 0xe1c0508557023e 0xbd41f583ef0612))) (q (q (w 0x1c5452b83aa80a3 0x38c1698a368143 0x26742c880a0823f 0x50c13740a180fa) (w 0x224447685e48277 0x9f42d341438956 0x10642ce41f78b3a 0x62101c54f0ad6)) (q (w 0x12642324231800e 0x1b72137c299098a 0x344236403f807e 0x6f40eb427d893a) (w 0x9fe18d83f6837b 0x261a14cc185160d 0x26a400442c38712 0xc241b584fe85e3)))) (q (q (q (w 0xbcc1b9814685e7 0xa842a2871c828f 0xa740a382f085e7 0x1aaa0a3c49905e6) (w 0x51a178c93f02e6 0x288c21941478586 0xb0c1ed824e8587 0xdcc184834d06f2)) (q (w 0x51c1e0868706d6 0x51c1e08686849f 0x9401181f88587 0xbc04a41f985f2) (w 0x131c06a846c805f 0xc54239878c812b 0xf7450e87b10e66 0x29143d3824b07c6))) (q (q (w 0x1e9a179c07d0802 0xef436f82f587ce 0x130c25482c3028e 0x12a428582f285fb) (w 0x1bca179c2c305fa 0x28743d8873308e6 0x1004179807d1646 0xb0c24c84c305fa)) (q (w 0x9f614e827d05e7 0x38c08b8b2f08f1 0xbf634c86db022f 0x2b3a08fc07d023d) (w 0x1ec4083873301c2 0x1bcc2ad8715085a 0x19f403e8401023e 0x9f417e800b05be))))) (q (q (q (q (w 0x2bc423684450182 0x126414e82f308ca 0xb0c1278147077a 0xa7408b868a84fb) (w 0x45e33e824f0932 0x11c416a83d70de5 0x1f44ba81e7020e 0x12a429785290a62)) (q (w 0x14bc222834908ca 0xa7416f81170a62 0x45e00582c30932 0x2b6c4ba842b1181) (w 0x1f450e81e70a66 0x19f4071868a85ab 0x11b434784a905aa 0x126414e81170182))) (q (q (w 0x45e00582c3049e 0x12a452480db05a9 0x45c578868f0d22 0xb0c1278499053a) (w 0x2b8a08bc00b04fa 0x16a44e3851f068e 0xa7426184b502a6 0x14e422941538932)) (q (w 0xef408b868485e7 0xef43424117828e 0x4340f242fd828e 0x28ac1ed8adb0afa) (w 0x1a3c34582d501ce 0x126423684a902e6 0x112c005827d049e 0x51c1de82c305fa)))) (q (q (q (w 0x5ce08b80d1053a 0x45c0b980d10f0d 0x15dc34741178932 0x263c36241738ab2) (w 0x10042e2427d8dbe 0xb0c1de86ab0d6e 0xb560a383db022e 0x147c26c8a1f0e61)) (q (w 0x9f41ed87a70952 0x1ec2de869107b6 0x142c16f82d5009a 0xb0c12783c1077a) (w 0x82a13ec499028e 0x51c1c983db02e6 0x12a4127827d02a6 0x8742be868e82e7))) (q (q (w 0x1340b9845f1212 0x9f4127815313a6 0x12a416f850b07b6 0x15f4114868082e7) (w 0x230422b420b87b6 0x1f6c31f831107f6 0x1a2c05b8433085e 0x1a041ed84450b1e)) (q (w 0x1194347850b0416 0xa7424c868502e6 0x142c02683bd000e 0x9f40a982c305be) (w 0x45c33f8147049e 0x45e08b867e82a7 0xb22017c02f03f1 0x1b7c35186c50146)))))) (q (q (q (q (q (w 0x1364511873b085e 0xdfc02380210696 0x98c17c8691143e 0x2401782c7047a) (w 0x14ec1c5835b0986 0x274c232826f0542 0x93c1e08a2b10ae 0x126404a81530586)) (q (w 0xb7c285804d053a 0x51c1de81170386 0xbe25482f48043 0x1cca023c87511b1) (w 0x100404b40958802 0x45e0f78270812f 0x9320a3c5af1305 0xe0c30983a700fa))) (q (q (w 0x17420a9c78d04ce 0xff41294017802e 0x21419589e882e7 0xf9c2bd855d0866) (w 0x7be24684ae810b 0x9e20fcc3510a25 0x289454d420b8b9e 0x9c2126c4db04ae)) (q (w 0x57454d424f8912 0x139c39d415d914a 0x95e0a4845c84a7 0x1ea002c00501dd) (w 0x13641a540ef93fa 0x82e18f820a84cf 0x9be0e183df03a9 0xca427284070665)))) (q (q (q (w 0xbb400b82e684f3 0x9f603c85c2802f 0x45c04c88a50549 0x22ac0b986290602) (w 0x140204cc55b0172 0x4ac33e40b98a36 0x4ae11a81d4822f 0x19f20b9c05b008d)) (q (w 0x71c0eb40d181a2 0xa9610e81d48543 0x2362161c7eb0d05 0xf9c4aa42c780b6) (w 0x16cc143882e8593 0x182c19d8524850f 0x16c456a84f107e6 0x14fc20442d5891a))) (q (q (w 0x1f72176c41b021e 0x120424182ad01b6 0xab40d242f580fa 0x8f452f81e9034b) (w 0x13c403e82f505e6 0x6bc49042f38a9a 0x4ba0d7c38711be 0x14b43e9833f066a)) (q (w 0x145c188814a825f 0x204c123826d10ca 0x1a1a136c4db0166 0xc4c4a142f9816e) (w 0x27f434742fd896e 0x217443a89cc8603 0xe7c118831b8cfa 0x36c11e80b2863b))))) (q (q (q (q (w 0x1a4443a83a10dfe 0x2ce2ab826f10ba 0x2cc33e82a5116d 0x2ac0e1831d0d16) (w 0x18841a982bc8167 0x9542f1829902ce 0x51401a826d018e 0x113c3fd81150232)) (q (w 0x65440f82050032 0x21d406b81d8806b 0x8f401a80db138a 0x1a2c45b821d103e) (w 0x19f40ca80190462 0xc0434380b303fa 0x2ac0e181dd073e 0xd6347807b0d1e))) (q (q (w 0x1a0a059c76710e9 0x111440840c78042 0xadc09889490f7a 0x8434188f30002) (w 0x6411884c30d16 0x2ac0ee89fd0d0e 0x1a3433e800b0d0a 0x4e201ac68f006a)) (q (w 0x2bf4064844d039a 0x21844e687990f86 0x21740048083071e 0x155c01a81fd0eae) (w 0x70c347800b0d0a 0x20e2b2876c806b 0x290206bc00b0d55 0x127c33e41318126)))) (q (q (q (w 0x59e2a78306828b 0x5ea0d4c3c10351 0x159421f417b8a9a 0x9b60e182a6839b) (w 0x254a015c4f50055 0x5840ae426f89ce 0x58615c827882bb 0x150c3e682131061)) (q (w 0x6ae0d5867c8427 0x19f20d6c1ad0cf9 0x68433e40c98192 0x6d60da867c8343) (w 0x19f20dbc1b70cf9 0x124433e42798936 0xa9624e867c8533 0x19f2153c4950cf9))) (q (q (w 0x80433e42b9892e 0x68e0d1867c8403 0x19f208ec11d0cf9 0x11433e404b8096) (w 0x126024867c808b 0x19f2067c0cf0cf9 0x3c433e41fd83fa 0x3ce079867c81e3)) (q (w 0x19f207ac0f50cf9 0x3e433e40fb81f6 0x336066867c81f3 0x19f2069c0d30cf9) (w 0x3dc33e404f809e 0x496092867c81ef 0x19f2091c1230cf9 0x49c33e41298252))))))))) (q (q (q (q (q (q (q (q (w 0x4160858104824f 0x1292081c10b0205 0x16c30c410b8216 0xc1e06884688603) (w 0xc1a081c1710205 0x2294009417184f2 0x6fc0b2812e8027 0x198a097c1e503d2)) (q (w 0x1c8c08083831552 0xcc40a941018566 0x27cc3d8842d00d6 0x100439f8a45079e) (w 0x2ad4097406b8ab6 0x4be2ad8245067e 0x54e1dc82ef0765 0x4e20f2c2010509))) (q (q (w 0x7e2177c1ad0346 0xd443f741f989ba 0xf942e8862d0c3e 0x22e417f4329806e) (w 0x72c1ea892085ff 0x54c00483b5089a 0xa7c14b88750996 0x54e1c384e90aae)) (q (w 0x107a0e5c0c10535 0x1f7a14dc2cd01f6 0x34e14c844b01a6 0x6e2023c25d008d) (w 0xaa43f941b98452 0xe5c3c181d4853f 0x54e0a982fe8553 0x76a0b2c1651525)))) (q (q (q (w 0x161c0a942ff819e 0x45a0a9c38709d2 0xc3c50a4333835a 0xcd606889ce861f) (w 0xd2607c82a70251 0xd2e1d4832f074d 0x64625881910aed 0x94a1a6c2a10011)) (q (w 0xcec0724247848e 0x94e57483b881cb 0x8cc3e580f104d9 0xcee064825884db) (w 0x9409c80c9022d 0x17c292402581e6 0xcec0ed405f89ee 0x76a19dc20103ca))) (q (q (w 0x94a1a9c2350402 0x3d43e840e581ca 0x1d8438c4253854e 0x10e40e68b6b0832) (w 0x1c64190839a86b7 0x6721b4c5650cae 0x104c435417b82f6 0x131c0d68526833b)) (q (w 0xb3c4df41ad84f2 0x4021b5c54f082a 0x83448782eb00ba 0x5aa02ec4470566) (w 0x406278839d0f56 0x7da0adc0bb02b5 0xd0c16581790426 0xe1c1dd803906d6))))) (q (q (q (q (w 0xdaa0b5c4150a9e 0xeec01c85a30686 0x24920bcc415070e 0x14a0fbc3971322) (w 0x94092405381e6 0x3fc3fc897e804b 0x13c411782a7036e 0xdd4266852281ff)) (q (w 0x233c06488028427 0xb2e0db826d03ca 0x33606684c712b5 0x110421e83eb13c9) (w 0x6a60d486410782 0x72429d85410b3d 0x51c2d184110612 0x1eb41a384248393))) (q (q (w 0x4618c84410022 0x75a18cc0c90f85 0x8e418c4373819e 0x1e640ea431983fa) (w 0xc6413181f101e2 0x1282078c1fd0386 0xc66091812901a2 0x52c3a9832f0e3d)) (q (w 0x13642898a8d062e 0x8f411f82430b4e 0xcd20a5c3c507f2 0x3bc347424383fa) (w 0xcee119833a866b 0x3c21bac0a90119 0x32419940f18a9e 0xdde22287f08667)))) (q (q (q (w 0x53e0f6814f0245 0x10e40b380830611 0x224a041c2350b5a 0x2b43d141ed87c6) (w 0x1494428806286f3 0x208c3e584f90f6e 0x18e11982350b62 0x14fc080810f1665)) (q (w 0x8bc2d7841512fa 0x80c1768308821f 0x268a101c4f10b62 0x13c00442ed847a) (w 0x3d4094404f8092 0x1ab20d1c2a70346 0xdfe225800705ea 0x13c415387f90405))) (q (q (w 0x26d2101c1b70b62 0xa3409c43898642 0xe360e28788851b 0xd441758331136d) (w 0x178c50d42eb8082 0x94213ec27d0116 0xcc60f481e7037e 0x2c842be830f074d)) (q (w 0x12cc295855d15e6 0x89e0ca82271362 0x1f4113823f00b1 0x46454885ce847f) (w 0x1f41138af7047e 0x1f41138157032a 0x89e242836482af 0x40a11fc2630cfd)))))) (q (q (q (q (q (w 0x15da081ca490226 0x152a0a4c57b0292 0x253418c8445039e 0xc5c08887251266) (w 0x28cc289817f0952 0xf141ed835f09b2 0x7e41e38724839f 0x44435784a9088e)) (q (w 0x23f411f823912ae 0xfe40388033039e 0x22344a283db078a 0x1a9c354835f016e) (w 0x163c35986ad0d62 0x15941c3854f073e 0x12a40fc85ec839f 0x52c138821d0222))) (q (q (w 0x251421983db078a 0x4461af85650ae6 0x136454685cf15ed 0x17f20a5c23d0b4e) (w 0x93c2e78187074a 0xdc0a589bd103e 0x153c1af811100e2 0x44605b8565070e)) (q (w 0xab417287b50589 0x73c088868c8297 0x10c20e7c6830b82 0x73c1fc82f90586) (w 0x220e7c6810d0e 0x1a3a022c0450096 0x111c3f741f987ce 0x1c9430e894d0562)))) (q (q (q (w 0x144c546831715ee 0x163c11e85a309b2 0x1cf211cc3f9078a 0x2dc40f85cf030e) (w 0x18743f74187806e 0x1c9457b84ab065e 0x136415589b10a26 0x16842d186f30ab2)) (q (w 0x4440c3823d0472 0xf141fc80710cfe 0x163c446835f128a 0x73c1c3854f073e) (w 0x1a1c341868d016e 0x6bc1d741878d02 0xe1c2a788df0306 0x12417b4183877a))) (q (q (w 0xcdc13f87350012 0xef41c388b9072a 0x59c0e7c309052e 0x59e11081830b82) (w 0x3c60788187830e 0x70c0fe87cd12d1 0x3c60c380f10b82 0x1a3405b83f91135)) (q (w 0x59c340868701e2 0x59e2a7845481e3 0x1a3a042c2290109 0x8e6078818782ce) (w 0x8fe536802d0771 0x8e4042c0b70109 0x7f41b942398d0e 0x11fa127c8750386))))) (q (q (q (q (w 0x9fe0d581a104b2 0xb6453680270631 0x8fc0118318804f 0x99a11fc0270772) (w 0x5fc0da8a3306fa 0xb401480230632 0xe1c2a782d10772 0x16cc0b541b58402)) (q (w 0x99e13681d482d7 0x39c04842978386 0x1b1435a86f30e0e 0x7642ae87b881cf) (w 0x1c9c0e380d10652 0x39c0a68005010e 0xb9c1748359006e 0xf6c3f9828f00ee))) (q (q (w 0x93c1c383bb072e 0xd0c500868d0d06 0xdac1678039055a 0x153c07881370776) (w 0x215435a40e7870e 0x20c05c40f184d6 0x39c100868f0a9e 0x34406586888107)) (q (w 0x1d640eb821d0182 0x8fc0e040b9838e 0xe1c2a7827f004e 0x8cc47f40278402) (w 0xee40ed88b30686 0x6d40048087019e 0xe1c2a780b9004e 0x20c073820102d6)))) (q (q (q (w 0x39c100816b0d0e 0x8042a78296804f 0x20c013868c8107 0x23e2013c68301ce) (w 0x73c2c387350ad6 0x8840c183af1172 0x153c0138051077a 0x16b40bd4027870e)) (q (w 0x21e15186028107 0x1a1c34181110cfd 0x1a0434680270c9a 0x1a340fc888c8173) (w 0x9c32686870d06 0x1a3a05cc0b90d02 0x9c041835f0916 0x1a1c013864d0d06))) (q (q (w 0x7da041c68d0172 0x20c1c383bb0606 0x1a02013c0270636 0x84402a40838472) (w 0x16c419d85dc80ab 0x9c2a78083036e 0x2e604286808107 0x20c0b382030d1e)) (q (w 0x173a041c687004e 0x3d414640cb863e 0x39e524844b09a2 0x1a40eb80cf10e9) (w 0x1c9a034c1fd0386 0xbbc02f8279000a 0xdac27b859d0ada 0xeec09b8051070e))))))) (q (q (q (q (q (q (w 0x43a002c5af0a9e 0x12c036405f854e 0x6b405e872700ae 0x984131825d05de) (w 0x16bc0bc81d1000a 0xe4167819f068a 0x1441c3805f0a9e 0x1601380830776)) (q (w 0xd7c35380b705b9 0x153c35986a901e2 0x234c16e4027870e 0x1941ae404b86be) (w 0xb7202bc005016e 0x15c361835f015a 0x141c3854f004e 0x121a013c683030e))) (q (q (w 0x52c03b807304c6 0x2ac22282dd011a 0x1bdc36186f103e6 0x6402082310096) (w 0x70c1c3854f073e 0x952025c187000a 0x207c30d820511b6 0x111436788b7032a)) (q (w 0x7cc18e80ab0da2 0x12c36986b90bae 0xe1c2c7802703ba 0x7343474027800a) (w 0x9c002839f0032 0xebc0d7868e804f 0xe1c2a78027077a 0x52c48f87bc804f)))) (q (q (q (w 0x153c16e8a7b00ca 0x642278041070e 0x19fc0568005073e 0x113402a404b8d06) (w 0x1cd42c38a19038e 0xef432688b9075e 0x11a02ac3870a9e 0x6405c81fb0ece)) (q (w 0x12c0e18005073e 0x1a1c013857300aa 0x11e00d8000804f 0xe62025c3bd02a5) (w 0x141c387bd051e 0x153c01c82ad0776 0x9c0288683004e 0xc241c38990800b))) (q (q (w 0x9e002841b0832 0x1a0434382f91441 0xe6002841507f2 0xc2401c84b50d1d) (w 0xe6002841b0832 0xfd42d6835b06d1 0xe43478387096a 0x1420d84190612)) (q (w 0x105404286868073 0x15601c8681000a 0xfe434680ad1289 0xb244114057800a) (w 0x1401c83f900ae 0x105434380550402 0x21c00c4039800a 0xe7c056842f07b6))))) (q (q (q (q (w 0x1420c841b07f2 0x1420a86870072 0x1a0c1de8026800b 0x9e3488005800a) (w 0xc2201cc29908cd 0x16d411689ff033a 0xf94478808c80ab 0x103c20981b080af)) (q (w 0x1962dd81d080bf 0xeec1f8805f00a9 0x1b60ba812280ab 0x1ce06f815d0231) (w 0x17e209846300bd 0x45a041c0790579 0x2c5a043c1250212 0x2e6202870102da))) (q (q (w 0x6a201cc44b0071 0x6ac26a40bd8b66 0xd9a067c11708ce 0x8437740df8802) (w 0x13dc58140f18daa 0x100c2c940f5828e 0xfe4038410989c2 0xb844a240718852)) (q (w 0x5c313410f86be 0x1434240178582 0x4de16b86f28223 0x52e15783510bc1) (w 0x1b7a0a6c3dd043d 0x12fc14a415381de 0xd84038408b8116 0x9c3424071816a)))) (q (q (q (w 0x1aac00286b6804f 0x1bd400286da816b 0x1bec00286de82bb 0x1b1c00286ba82cf) (w 0xf601e807082d7 0x1c636b80050dd1 0xa5206bc0d70d69 0x179c2e1861d006e)) (q (w 0x18ac29a40378bc6 0x214c1a7862882db 0x2c40bac99b118e 0x56407a81028163) (w 0x16bc1f9848d06da 0x40e0a986d681eb 0x54e37780050db1 0x1be20acc0510d05))) (q (q (w 0x1b420bcc6dd000a 0x2c081417b80a2 0x1b5402886e88307 0x1436a4187800a) (w 0xa944c6419d8d92 0x1ae400186a8833f 0x6be02886aa835b 0x6bc00180510d75)) (q (w 0x6c60288684835f 0x8421d83b11255 0xc34041b5828a 0x101c4b18aae8383) (w 0x105c080897c838f 0x4062d781ef06da 0x1a12057c0af02e9 0x15340b441cd895a)))))) (q (q (q (q (q (w 0x5a634886830d16 0x5c4151838d0271 0x112c268804304a6 0x221407340438aa6) (w 0x39e089854d01a6 0x2d5a089c0ab0415 0x1384103801f099e 0x26bc5cd8a5f03d2)) (q (w 0x65403e82450332 0x123c11b82ba803f 0x5c6225829d0782 0x104159808b0119) (w 0x1d6442480088117 0xc1c19089b5019e 0x112c14c803901a6 0x33e10080d10aa6))) (q (q (w 0x2ce18081fb0165 0x2a342fe80af0335 0xd7c26d824d0102 0x2be2c386828103) (w 0x1a0412282f904e1 0x76411a821d00aa 0x34413c89970a8e 0x9a02ac00b004e)) (q (w 0x2bc347800b0226 0x100c0d380168227 0xde404088c7128a 0x2c361835f015a) (w 0x5e068844f06a6 0x5c040c0ef0d0d 0x44c057868f00aa 0x5c1a9816a802f)))) (q (q (q (w 0x344347800b0226 0x5c121867e802f 0x1a4200bc68f00f6 0x2a5c4de405581da) (w 0x2ddc05888db170a 0x2c600b80af016e 0x1144291836f0cd9 0x76406a813909f6)) (q (w 0x163429b8b6b007a 0x8d43c788430ea2 0x130c1c385b7079a 0xf40588680807b) (w 0x2bc00b800500aa 0xd40b540b18d1e 0x15401e80b10d6e 0x2bc002868f0016))) (q (q (w 0x2b4087403d802e 0x179c0238a1a80ab 0x3b4056817511e6 0x11e020800b089e) (w 0x1ea400e832f1565 0x2b44cd88f3128a 0xf402381790f8e 0x5c057868f0016)) (q (w 0x5c040868e802f 0x2ec0294017839a 0x4840928087022e 0x9e40db85bb03a2) (w 0x8042c380d10086 0xf044f282ba803b 0xf614e82a506aa 0xa6401c838908d1))))) (q (q (q (q (w 0x11e06880170ae6 0x57c04c8acb0025 0x156c122881f016e 0x1b742c386d08027) (w 0x4242604053818e 0x2062ad86cb0516 0x2040cf84a90515 0x136c42582490496)) (q (w 0x2060688017134a 0x1b3c1e980cf0d71 0x5c2b985870d96 0x1b24152898a8133) (w 0x34422780810132 0x14e01380530a16 0x4e00b80130d01 0x49404380f30699))) (q (q (w 0x4c10081b70242 0x4e06881dd04f2 0x5c2ad891b0d1a 0x17ea040c68708de) (w 0x156c0218013015a 0x33c3614013802e 0x15cc00986f107a6 0x1b9a009c081002e)) (q (w 0x20400986e50086 0x1b6c01780388027 0x34404080130dae 0x5a009c027002e) (w 0x4c02986870946 0x1f406f806a8027 0x1a32017c0170d0e 0x6f40f34043818e)))) (q (q (q (w 0x9e40db812501b6 0x14e100807d01a2 0xaac11d831f0f25 0x5c0838043015a) (w 0x206009806b80fa 0x1b2c07382410dc9 0x20437486e70042 0xe42017c013005e)) (q (w 0x2b41bc808d1522 0xbc009808180fa 0x5ec36e40138d0e 0x26841228026805f) (w 0x1a04043c0170452 0x1a1400e868c8133 0x7600981dd0132 0x266063803d0da1))) (q (q (w 0x7a40df82b502c9 0xcfc4d98a5d02be 0x1f42ad80eb048a 0x1a44080868a815f) (w 0x2bc12082790163 0x2be21380170132 0xae177802b0271 0x2401581c503b1)) (q (w 0x8f4537821d01b2 0x34c066899d0952 0x5c07586c10072 0x1b02015c27901a2) (w 0x1b1c08085af10c6 0x9e402980af0056 0x4c00e868d0132 0xae01e8682803b)))))))) (q (q (q (q (q (q (q (w 0x1e52029c0cb0cf5 0x92c124828b0966 0x5c4d284db01d2 0x28f4139402b8056) (w 0x12a43d38a6f162a 0x156c015868b0072 0x9c015c0d1002e 0x8a405580528133)) (q (w 0x14e00b803d0d06 0x1b2050c0a10375 0x1f2c099859f0342 0xcc0ed88b3163a) (w 0x56c33880a9011a 0x1b5435c85b30402 0x804337406d80fa 0x3ec0938025008a))) (q (q (w 0x85c416813502a2 0xc8406c828f09aa 0xa6401c8047060e 0x34400b85730896) (w 0x137450a40258a16 0x18411281910706 0xacc3848067108e 0x8040ad403980fa)) (q (w 0x1bd436086770b66 0x1b401288ad0072 0x26403e80530056 0x4c213801d007a) (w 0x4e06880170ae6 0x5545a7818b0f29 0x7600b807d042a 0x1a3400fc01f02ad)))) (q (q (q (w 0x7405b8017018e 0x1534278837e804b 0x2c4015c48d0dd2 0x2dc0f1848d013e) (w 0x1a340128305003a 0x21c00e80b7003e 0x5b200ec013002e 0x13ac32c863d0892)) (q (w 0x156c13d873b0e02 0x38c06e815d004b 0x23413e81e103be 0x4f448c40398082) (w 0x38c16d8a4d00e6 0x194372403d8082 0x1c2022c6db0d82 0xf4342816b00ca))) (q (q (w 0x29c05680a9008a 0x10c00b844f0072 0x77c01280268073 0x23413e80dd03c2) (w 0x10c0208017089e 0x1a1a012c03908de 0x2b4342868100ca 0x963468025014e)) (q (w 0x52447689df09dd 0x7b41f388c70f4e 0x5c2ad844f0bf6 0x5643434039804a) (w 0x20a01cc039008b 0x14c42fa81e70c46 0x11ec23b84b3062a 0x136c124824b0516))))) (q (q (q (q (w 0x11e36d80e3134a 0xe601c80ad0089 0x9c00b8025008e 0x7401c8684808b) (w 0xe2c42b40398026 0xc8c3398341042e 0x119411b8887000a 0x123c06086910f2e)) (q (w 0xe40ce829d16fa 0x142c2b980450896 0x4c00b801d004a 0xa2c1bb84768073) (w 0x38c16d84db0182 0x42c00b80250d16 0x9401c82df0a16 0x2a0a022c013003a))) (q (q (w 0xfe40c982dd0a1a 0x9f40f0873b0e02 0x156c12d827b011a 0xc3402f40478082) (w 0x11a029c3bb0fd2 0xe1c2a98055064e 0x1a1400b8025089e 0x4c00e8039008a)) (q (w 0x1f41414025804e 0xc441898a808073 0x156c3d38149025a 0x11e0208038808b) (w 0x2d6202ac0170086 0x1ec420082d3085a 0x17e2ad807d012a 0x186365848f0141)))) (q (q (q (w 0x184032c1710d05 0x17c28585730d16 0x1f45cd8055038e 0x1e9a02ac017023e) (w 0x15202fc4b107d2 0x5c0128013008e 0x28e44228a1c808f 0x16c436780e314d2)) (q (w 0x8407886b905aa 0x1f41cf844f0d1a 0x186035802480ab 0xe7c01580f50d21) (w 0xc1434582df0d1a 0x74009806100aa 0x92015c047004a 0xcc202ac02b0102))) (q (q (w 0x137c296810d0f66 0x38c51c81e903ce 0x12e4289406180fa 0xc2c25484d91506) (w 0xe8c3cb846505ea 0x1ba414e848f0a9a 0x142c00b85730d96 0x18434580650896)) (q (w 0x9400e857300aa 0xac2858047002e 0x16450d401d8026 0x173c1ab88ed0bce) (w 0x10403f808d013a 0x9403e802b003a 0x4e0098017089e 0x19fa00ec5b302b5)))))) (q (q (q (q (q (w 0xff402240258026 0xae020827b0b8a 0x2b454783790261 0xf844768b16808b) (w 0x200414581930966 0x17c2ad89a509b6 0x18b41938092808f 0x1ae202ac05f0296)) (q (w 0x1a14028829f02e6 0xbe01780170372 0x6e4368804b0db9 0x14e44624059802e) (w 0x233c235846d0d76 0x2c5c0b181150182 0x12a428685110e76 0x23b438d87a7043a))) (q (q (w 0xa7400b83e706ae 0x1d6410e892280bf 0x97c41e808901b6 0x6cc37086650aa2) (w 0x5ac2c3805b03f6 0x70c003805f02ba 0xfe424583e70486 0x1a343418017151e)) (q (w 0x166063824300b2 0x12c36b83c1005d 0x1b2c1dd802e8097 0x31c02c804b0d92) (w 0xdc50d402f8486 0x1a2c000801b056e 0x602080ab011a 0x1dc0b582c70d09)))) (q (q (q (w 0xf9c05688f30056 0xa7c43a401b889e 0xae2ab83bb00a6 0x155c01580b30d79) (w 0x6c342802b8386 0x6a01bc0170a16 0x1cc023401b8946 0x7ec00e86e104f6)) (q (w 0xfc36b86bb0ce6 0x6c01586db0dba 0xbc0208001006e 0x90c0038017089e) (w 0x10a000c013004a 0x6e00b82430372 0x142c010804d0d71 0x5c02282428043))) (q (q (w 0x1a1c00d80210d1a 0x22010c0250002 0x16c0fd87670062 0x1a0414e83370386) (w 0x6c1e0835513ca 0x6e3418021004a 0x86055808b0d15 0x2b4049899b1481)) (q (w 0x400d802b951e 0xbe00b80250486 0x1e7c34580a70115 0x1a1c22780070d02) (w 0xbc34340318d1a 0x23b41ab80b8806f 0xbc018805507c2 0x6c22780070042))))) (q (q (q (q (w 0x9400982430002 0xa1c3484013802e 0x1c227808b014e 0x19dc00e86f4802f) (w 0x4c34081fb002e 0xbc0188281006e 0x113c000801b0042 0x60128243000e)) (q (w 0x762003c0850d1d 0x6142fe40138182 0xf4c33f4017831a 0x5403c840c8037) (w 0x1d8c13888e3027e 0x15c2534015848a 0x155c03440219336 0x1a0400d8686804b))) (q (q (w 0x400c80248037 0x6e342801b0d0e 0x134a017c0010d11 0x8d43ad858b0b6e) (w 0x1d141da40318002 0x80411a87590e6a 0x6840be40379172 0x267c2108139068e)) (q (w 0xc601885670ad2 0x8040d580c90245 0xe1c3a2879a807f 0x10e10082350eb2) (w 0x71408e817d0271 0xd1c17d812b03b6 0xc45b58043067a 0xb401f80290e6a)))) (q (q (q (w 0x13c45c8009006e 0xa610082350eb2 0xb63ac82ff0011 0x8040e1855704cd) (w 0x19fc445812a8063 0xdc0148077047a 0xc42c783bd11be 0x2b401040298402)) (q (w 0xa433f80218d06 0xa600d80310d1e 0x18a42fe826f0d15 0x8ac11184b70c9a) (w 0x1a241fc83fd0806 0x84217871b0f4e 0x19fc00083e7015a 0x1a1c00d80290062))) (q (q (w 0x83a00dc0010032 0x17f43168223011e 0x243c45685cf11e2 0x63c223803d09ce) (w 0x9ec10c80e31152 0x111c3a682b70082 0x6e00d86868043 0x3ec26c8b290251)) (q (w 0xa602482b90536 0x25c00dc01b0d09 0x6e256801a806f 0x6a01ec00b0d89) (w 0x2afc097401b806e 0xde122819914ba 0x6c343403f80fa 0x5605580148037))))))) (q (q (q (w 0x10e119826903c9 0x41c384230f35 0x5401a867e808f 0x12e028801a802b) (w 0x8a438d83db0eb9 0x5600a801b0776 0x392029c3350035 0xc2429e84d7086e)) (q (w 0x7ac1548991072e 0x2ec33588ad00ee 0xe1c1dd81d10086 0x1a042dd8201036e) (w 0x156c2b9801b0b1e 0x1e6a021c1dd0002 0x7443458553065a 0xe1c1dd84230042))) (q (q (w 0x1a0c0ee86810b76 0x1a0c02180010036 0x14c01780150096 0x9601286a68043) (w 0x19fa021c2df035d 0x1ef2012c0250062 0xe5c14784350ca6 0x29c04680770fe6)) (w 0x1041c383bb03a2 0x6b401286810b76 0x8400a801b0086 0x158d0a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229),(1,1013416031312281672),(2,2089175),(3,16912228417),(5,2072663),(6,8892402623947329380461),(7,120960776077445),(8,2854841154172281938007876078684444402325659808),(9,12617924645),(10,132499674890326),(11,1819516375757365289),(12,125350835830825),(13,1835135),(14,1148541612991119505),(15,37783101259511217414135849),(19,1032278),(20,69822882502599022134034472),(21,563003285574328361),(22,103366442139688),(23,100),(26,12281937985),(27,314474553042875130892509437974),(28,572025877991710728),(30,105561438478400),(31,38388006963241593126527031),(34,563012082338553897),(35,9076798002144061489334),(36,110510113611816),(38,106115153920072),(39,110510717607976),(40,15101255881),(41,1040508),(46,311998672964313385240023867446),(48,311998673001206865689317924905),(49,631422266376370301448219984048),(54,41875245904611257944042979615285108776),(55,4612194985665198825513),(56,123153758814294),(58,8892375597402568597640),(61,2072790),(64,62128917241911),(66,8389402689),(72,508942495712133126),(73,218258896920608),(79,8560329651539981901879),(82,132503634845841),(90,100064014549046),(94,1148541613528064160),(95,8523265057949247488175),(100,11611185192),(107,117659959001142),(123,100616522227752),(124,127005875298344),(127,77380661380308377942892584),(129,117656066457686),(130,1035927981531652137),(131,53332421566486),(136,2089046),(152,3579096240098109628448),(155,126458199507046),(157,55531914272813),(160,8560262138234951237713),(161,37783101282031963054899240),(162,132506789158952),(163,1148550411231813822),(165,508954591950872617),(166,4612194978517702336585),(167,472950223541218124266982146088),(169,125352782102614),(170,562985691509088288),(176,572025879065714767),(179,138546921832534),(180,8892348548311711268936),(183,972846246572892220),(187,572013783632502857),(193,139102583226464),(195,118205956489288),(197,562985690569449504),(209,8892371076208741384232),(210,9408924972660919164967),(212,1153061707440529568),(216,15101141078),(218,77078319244936979655761960),(219,132504104607784),(224,1013410528989085760),(228,77380661380312226233655486),(229,851271047671849061),(242,9445602264933595480104),(254,12416639016),(255,9408924972110761762992),(256,12953526312),(260,572025876515348512),(262,3800470679781305139209),(265,77380144857960215316136109),(266,292764215503224854),(268,69827377897573),(269,37782916751533136608280582),(275,831933489058313194882934046736),(279,1148550411634614491),(291,572025879065534511),(296,4648867771589467684908),(298,4648863265240792809516),(299,55529901105197),(300,140200686117036),(303,140200686051463),(305,140200551833772),(306,3800484178484686872608),(310,1107991623890296872),(311,572013784303329327),(324,15053106176229332672544),(329,178126320107589),(336,12349374611),(339,132506789404712),(348,128108608430120),(357,9445840983751728226344),(373,508950193501642793),(374,12818817089),(376,14362787863),(377,77077913376038259933241399),(382,563017030543646797),(402,572025878931587117),(409,8892375579808234537000),(410,1843324),(412,8389492769),(420,72846303856306410151280680),(421,47834259382294),(427,68727060791341),(430,292764215100571654),(440,38083524775852071021019158),(441,101167016222760),(442,1476534280),(448,14765719699),(450,508963389520404559),(484,2555863417153749640113457493278761),(492,279805279992169346329320431671),(556,405366852517691461),(557,1315106623106613288),(560,563005483926495240),(578,68726255394893),(581,8389402704),(598,1015895),(721,1153061708313116862),(739,3219462),(743,3317766),(756,3350821),(763,218256950870067),(764,217707194990636),(770,68726255132717),(776,563009333827764284),(791,34088820334614),(794,3320805789321354543112),(797,3318097),(814,9445872508401713160408),(815,140204578439352),(905,572017629976780822),(916,140204712886465),(937,3320765255823988736044),(943,9408668240540567339031),(962,56630687752199),(970,31888924573702),(975,1085491218207924384),(989,436896996302069777),(991,38085258954455229361668140),(993,103366442541220),(995,508960089106333737),(997,12953559214),(1002,4827785482278566801817606686490711),(1008,563017031214735452),(1010,1126035161940942995),(1014,1135012672032932018),(1019,8389140528),(1023,62127306489873),(1031,109960826789897),(1034,2761029),(1036,828731058497036380),(1045,563012082606833700),(1062,12953510062),(1068,508966136420106257),(1073,9445881440274957803575),(1088,77380661402821421431185430),(1096,563009333827960868),(1105,563012082607079492),(1108,495452590638030889),(1110,4899127313),(1111,62129655373895),(1142,8389361723),(1155,33853243727977340482420752),(1159,563005485335814217),(1162,56631426162767),(1172,41786274258950),(1183,12214525975),(1185,59380540940356),(1191,55531578957860),(1210,47834259308599),(1230,8560329651539981877303),(1260,8523251547150365376678),(1263,38386715538020300621275180),(1289,463920245481504839),(1291,4169419075903608659990),(1294,51682885427238),(1303,459392453443903494),(1317,3800484190580187258921),(1322,9445881521099398504638),(1327,47833453936695),(1347,1157565304919687264),(1351,8389402718),(1352,47832446869511),(1363,38085775490320789081276492),(1370,563017030409134125),(1373,68726724984891),(1380,68726725025851),(1389,68726725247027),(1407,140200013987863),(1423,508963389318815791),(1424,62129655373872),(1447,47831507533831),(1467,571992889958408224),(1480,10804707336),(1485,69825095983126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742400 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x9d4019817f0691 0x7d403b80ab011a 0x155407c81f1047a 0x1a32010c1c303fa) (w 0xdc33f4015802a 0x12b400a893f005e 0x27a012c0150d02 0x297c2398137054e)) (q (w 0x1f4122871303d2 0x52018c39f01ae 0x9201bc02f007e 0xc201fc1fd0402) (w 0x14d2018c015006a 0x1d4c2fc83830bee 0x111c17e824702c2 0x2ac01082090d16))) (q (q (w 0x2ad401b826b004a 0xc401780150ab6 0xc60c1868e8043 0x10e1cf8037884e) (w 0x9bc3a989df0c5d 0x584192867f005e 0x2e6c2ad844705fa 0xa12025c015005e)) (q (w 0xcc11e81a30f96 0x1a2c01c82a7133a 0x19fc0db801b0b76 0x9400a893f0096) (w 0x5dc05386348067 0x1a04001879f041a 0x111c0ee80150036 0x156c17e8161005e)))) (q (q (q (w 0xb2a001c015005e 0x1a0434585bb0aaa 0x84019801b0006 0x5400d803f0086) (w 0xce25680148043 0x82400a80930bf1 0x156c55a80ab16ee 0xfe0108033005e)) (q (w 0x2ec1e084930021 0x104335868306f6 0x163c34580390076 0x6c2dd8573073e) (w 0x24fc025867f0002 0x2132008c015004a 0x1a0434581fb017e 0xcc00881c30006))) (q (q (w 0x8643468021007e 0xb2001c053005e 0xc013401184da 0x6e347800b002b) (w 0x1e52010c0030d21 0x1fdc13281550276 0x1e1422382290156 0x54017801b0cfe)) (q (w 0x2432f87e4804b 0xce01a8024804f 0x7c2013c551004d 0x154401380f70fda) (w 0xdcc01985730042 0x70c237844d04d6 0x96000802503fa 0x98c064814f0f85))))) (q (q (q (q (w 0x3dc0fa81f10046 0x7f40e18373004e 0x6941d540278aa2 0xa9c17983f9143a) (w 0x244376803380fa 0xafc171845b0dd6 0x14c429989750696 0x28bc2f3862303ce)) (q (w 0x85454885cf0b8e 0x9403e80ab011a 0x19fc0008021002a 0xfe44087e08073) (w 0xc22680270de9 0x3240eb404b8002 0x3e44ec802104c6 0x70c012826b0096))) (q (q (w 0x53a012c03903fa 0xa840e980090046 0x1a02011c1fd0386 0xccc12c4039804a) (w 0x18c01681e50092 0x6dc2d88201028a 0x8401c802d8d06 0x17a406240498d1a)) (q (w 0xf9c14483571122 0x1a3c01784ab015a 0x12602480150016 0xcc025c8630d15) (w 0xe433f868d0b62 0xce01080050d0a 0xf6c1f387290d1d 0x8401c80ad0866)))) (q (q (q (w 0xce024803306be 0xc241c0804f00e9 0x6a420b8411086a 0x16bc1e081b5028a) (w 0xb401286bd0d72 0x1a1400580330d1a 0x1baa016c021000a 0x12600086af10c6)) (q (w 0x124025805d0d61 0x14342868701fe 0x12e0018021150e 0x1f400e88ad0cf1) (w 0x1a3c02586b30dce 0x2c01680390402 0xcc01080050d0a 0x12e1ab8142805b))) (q (q (w 0x14e40c80a302dd 0x40a02ac0330d0d 0x137428940438086 0xf841f48459122a) (w 0x111c4a18b1f0096 0x504014404b8956 0xe04004804f059a 0xfa004c2b9001e)) (q (w 0x153400483db086a 0x2f41e0804b0db6 0x54c05a86c905e2 0xc2d98201000a) (w 0xf0402940098002 0x253c5488928801f 0x30404688911056 0x3c338806d0152)))))) (q (q (q (q (q (w 0xbc255857300fa 0x94100801d0012 0x154021867f0006 0x1401680330072) (w 0x243c10d40098042 0x111c1c287850566 0x14c41b840298956 0x12ac30888a304ae)) (q (w 0xd441ec40398006 0xfc1488aa6807f 0x1f40148039142e 0x1a9c35f803d0956) (w 0x1401980250d76 0xc01680090042 0x22b433a40258002 0x1abc371807d003a))) (q (q (w 0x88c55d40298002 0x1a1c00e866a807b 0xfe100807d115a 0x62415982af0f7d) (w 0x21643ff85130c0a 0xf400e866d06c6 0xa4255803f0d5a 0x9410080310222)) (q (w 0xcc01080050012 0x8a004c003005a 0x27640fa82630192 0x70c1b9855101f2) (w 0x97c008402383fa 0x1544011844d004e 0x4010800903fa 0x2dc5a7835c8013)))) (q (q (q (w 0x4600080090032 0x15f456d822b06e1 0x2a3c19589070622 0x4434783e70916) (w 0x2c03e87bb020e 0x400480030032 0x2a3c24281308023 0x1abc06b80ad0916)) (q (w 0x8400280190022 0x4634380010012 0x1343408085006a 0x1ad2008c6870022) (w 0x5a2011c00906ba 0x2433f86891152 0x13e408280010006 0x7fc0e4844d09b2))) (q (q (w 0x1fdc138817f047a 0x2c5a780230452 0x16bc0d480a70362 0x4401080010012) (w 0x2ec33540238d1a 0xbc4046803b0d02 0x1442d781a9014e 0x84011868d0012)) (q (w 0x284c23a40238022 0x136422382fd07c2 0x724345855f11da 0x60411e81ff04aa) (w 0x8a43fb827102fe 0x1a1401a818b0d12 0x16bc05581dd00a2 0x2401080110046))))) (q (q (q (q (w 0x70434680010006 0x4634180110046 0x1a1c088800b000d 0xac34740078042) (w 0x1a1c005c00b0012 0x8400880050d0a 0x29440781188047 0x3f409c821302fe)) (q (w 0x15b41fc87d501b6 0x29542d183090a7e 0x16bc0e184f1045e 0x232012c009028e) (w 0x24020807d0156 0x11a013c0150cfe 0xa61dd84150a9e 0x1a22013c0270021))) (q (q (w 0x77401a868b00ba 0xd2015c0010006 0x54015802505da 0x9c010801105be) (w 0x292c34540258046 0x16bc02480090cfe 0x19ac006857c804f 0x27404d8681066a)) (q (w 0x104178808d115a 0x9c27882df0052 0xb7c01486850012 0x9401180110042) (w 0x1e7c57f8b90801b 0x8400480410d02 0x8c0088025001a 0x16ac32e400d8d1a)))) (q (q (q (w 0x8a40b740118002 0x4434783c1005e 0x1c006850b0782 0x1c2008c6830042) (w 0xc00480010032 0x7e00f867e8033 0x8e001800102a5 0x46407080dd0121)) (q (w 0x2402081950d6e 0x1ec0b340258006 0x12b40128003000a 0xbac3df806e800b) (w 0x30c07180dd1592 0x65405a811b0232 0x2400184ab0082 0x7a011c0050046))) (q (q (w 0x140118009084e 0x160038011001a 0x9dc08d821d0025 0x70c0ca80090082) (w 0x4400280090156 0x89c2894005801a 0x65c00b87bf0c76 0x2400184ab030a)) (q (w 0x462568018800f 0xdd2009c0050d01 0x297a00bc0090076 0x6140038251115e) (w 0x342558005031a 0xa4a003c0090006 0x14642428365102a 0x5c01c80071642))))))) (q (q (q (q (w 0x204030803d000f 0x34002802f0956 0x2400c807d0022 0x75a00fc67f0006) (w 0x32011c1d50396 0x8a012c009008a 0x9437186bd03f6 0x70c0088005001a)) (q (w 0x7e0008019003e 0x400680810d5d 0x12ac23083c88047 0xd7c3e382b30046) (w 0x340a58041029a 0x285a011c0030012 0x12ac230807d154e 0x4401186e30d5a))) (q (q (w 0x64020800d0296 0x40048003003e 0x7c00580188047 0x1af40fd80528017) (w 0xe7c1e1800b0dc6 0x1400680110032 0x4011801f05be 0x1f403080068017)) (q (w 0x2c21380050d6e 0xbc2558015007a 0xc004801b001a 0x24fc00b866a800f) (w 0x1c34180bd0176 0x1e00a800b0026 0x10403e83390119 0xbc255867f0012)))) (q (q (w 0x3400d8015000e 0x1d7c00b8674800f 0x7ec0e186ef003a 0x19c2000c0030002) (w 0x743af800f002e 0x4c0fd80010042 0x140068187006e 0x1c0e1800b084e)) (q (w 0x27440c40038006 0x4010875f011a 0xe7c01b801303f6 0x70c0018041002a) (w 0x2c002800d000e 0x12 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h52 h58 h59 h60 h64 h76 h79 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u9 := (R u14 (R u12 (R u10 Z460 10) 12) 14)
  have u2 := (R u14 (R u12 (R u10 Z470 10) 12) 14)
  have u26 := (R u14 (R u12 (R u10 Z471 10) 12) 14)
  have u42 := (R u14 (R u12 (R u10 Z472 10) 12) 14)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u90 := (R (R (R Z3964 u15 15) u26 26) u79 79)
  have u106 := (R (R (R Z3970 u15 15) u42 42) u79 79)
  have good : Claims4 f s2742400 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R u90 Z1431 90),Z2388,Z3545⟩,⟨(R (R Z538 u9 9) u15 15),Z1646,Z2641,(R (R Z3966 u15 15) u79 79)⟩,⟨Z982,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2851,Z982⟩,⟨Z1187,Z2064,Z3192,Z1187⟩⟩,⟨⟨(R u65 Z115 65),Z1504,(R Z2432 u79 79),Z3642⟩,⟨(R u14 (R u10 Z689 10) 14),Z1754,(R Z2694 u124 124),Z4030⟩,⟨Z1030,(R u101 Z1937 101),Z2907,Z1030⟩,⟨Z1213,Z2181,Z3260,Z1213⟩⟩,⟨⟨(R u12 Z161 12),Z1557,Z2486,Z3750⟩,⟨Z883,(R Z1791 u33 33),(R Z2778 u53 53),Z4072⟩,⟨(R u21 Z1079 21),(R u101 Z1995 101),(R u121 Z2940 121),(R u21 Z1079 21)⟩,⟨(R (R (R Z1256 u9 9) u17 17) u26 26),(R u106 Z2260 106),(R Z3316 u124 124),(R (R (R Z1256 u9 9) u17 17) u26 26)⟩⟩,⟨⟨Z336,Z1592,Z2583,Z3824⟩,⟨Z944,Z1819,Z2814,Z4132⟩,⟨(R u21 Z1133 21),Z2029,(R u57 Z3117 57),(R u21 Z1133 21)⟩,⟨Z1358,(R u14 Z2339 14),Z3430,Z1358⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1456 21),(R Z2404 u15 15),Z3557⟩,⟨(R (R Z560 u76 76) u79 79),Z1656,Z2645,(R (R Z3973 u15 15) u79 79)⟩,⟨(R Z988 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2858 u117 117),(R Z988 u81 81)⟩,⟨Z1192,(R u121 (R u106 Z2096 106) 121),(R Z3207 u122 122),Z1192⟩⟩,⟨⟨(R u65 Z125 65),(R u14 Z1516 14),Z2437,Z3661⟩,⟨(R u14 (R u12 Z788 12) 14),(R u106 Z1758 106),Z2753,Z4053⟩,⟨Z1040,(R u37 Z1959 37),(R u57 Z2923 57),Z1040⟩,⟨Z1218,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3292,Z1218⟩⟩,⟨⟨Z177,Z1566,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3756⟩,⟨(R u90 Z920 90),Z1799,Z2793,Z4104⟩,⟨(R u21 Z1085 21),(R u101 Z2000 101),(R u121 Z2944 121),(R u21 Z1085 21)⟩,⟨(R u121 Z1274 121),(R u37 Z2287 37),Z3321,(R u121 Z1274 121)⟩⟩,⟨⟨(R Z374 u136 136),(R Z1605 u79 79),(R Z2591 u122 122),Z3868⟩,⟨Z956,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2827 u53 53),Z4140⟩,⟨(R Z1154 u151 151),Z2042,(R u121 Z3138 121),(R Z1154 u151 151)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u14 Z2349 14),Z3496,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R u85 Z1475 85),Z2411,Z3610⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1724,Z2677,(R (R Z3980 u15 15) u79 79)⟩,⟨Z995,(R u37 Z1908 37),Z2875,Z995⟩,⟨Z1197,(R u121 Z2109 121),Z3231,Z1197⟩⟩,⟨⟨(R u65 Z130 65),(R u90 Z1533 90),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u14 Z793 14),Z1771,Z2767,Z4058⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1970 37),(R u57 Z2927 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1223,Z2218,Z3299,Z1223⟩⟩,⟨⟨Z186,(R Z1577 u15 15),Z2548,Z3813⟩,⟨(R u90 Z924 90),Z1809,Z2797,Z4110⟩,⟨(R u85 Z1106 85),Z2017,(R u121 Z3038 121),(R u85 Z1106 85)⟩,⟨(R u90 Z1325 90),(R u101 Z2304 101),Z3327,(R u90 Z1325 90)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2610,Z3906⟩,⟨Z967,Z1847,Z2837,Z4150⟩,⟨(R u85 Z1166 85),Z2048,(R Z3155 u117 117),(R u85 Z1166 85)⟩,⟨Z1389,(R u106 Z2367 106),Z3505,Z1389⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u85 Z1493 85),Z2420,Z3633⟩,⟨(R u14 (R u10 Z682 10) 14),Z1750,Z2685,Z4024⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1931 u166 166),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1202,(R (R u106 (R Z2167 u74 74) 106) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1202⟩⟩,⟨⟨Z151,(R u90 Z1544 90),Z2479,Z3691⟩,⟨Z797,Z1782,Z2771,Z4067⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1983 u167 167),(R u121 Z2936 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1227,Z2222,Z3306,Z1227⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1583,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3820⟩,⟨(R Z932 u81 81),(R Z1814 u97 97),Z2806,Z4125⟩,⟨(R u85 Z1112 85),Z2023,Z3105,(R u85 Z1112 85)⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u122 122),Z2325,Z3382,(R (R u90 (R Z1339 u74 74) 90) u122 122)⟩⟩,⟨⟨(R u12 Z520 12),Z1634,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3914⟩,⟨Z971,Z1867,Z2841,Z4164⟩,⟨(R u85 Z1170 85),Z2056,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1170 85)⟩,⟨Z1393,Z2382,Z3521,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1445 u76 76) u124 124),Z2390,Z3546⟩,⟨Z554,Z1649,Z2642,(R (R Z3969 u15 15) u79 79)⟩,⟨(R Z983 u81 81),(R u101 Z1889 101),Z2852,(R Z983 u81 81)⟩,⟨Z1188,(R u57 Z2076 57),Z3193,Z1188⟩⟩,⟨⟨(R u65 Z116 65),(R u14 Z1510 14),(R Z2433 u79 79),Z3644⟩,⟨(R u14 (R u10 Z690 10) 14),(R u106 Z1755 106),(R Z2697 u124 124),Z4032⟩,⟨Z1036,(R u101 Z1939 101),Z2909,Z1036⟩,⟨Z1215,Z2188,Z3261,Z1215⟩⟩,⟨⟨(R Z164 u2 2),Z1558,Z2487,Z3752⟩,⟨Z896,Z1796,Z2790,Z4075⟩,⟨(R u21 Z1080 21),(R u101 Z1996 101),(R u121 Z2941 121),(R u21 Z1080 21)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z2274 u76 76) u124 124),Z3317,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1597,Z2586,Z3825⟩,⟨Z945,Z1822,Z2815,Z4133⟩,⟨(R u21 Z1140 21),Z2030,(R u57 Z3118 57),(R u21 Z1140 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2343,Z3488,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1458 21),(R Z2406 u15 15),Z3559⟩,⟨(R u12 (R u10 Z567 10) 12),Z1657,Z2646,(R (R Z3974 u15 15) u79 79)⟩,⟨Z989,Z1905,Z2859,Z989⟩,⟨Z1193,(R u121 (R u106 Z2100 106) 121),(R Z3209 u122 122),Z1193⟩⟩,⟨⟨(R u65 Z127 65),(R u14 Z1520 14),Z2439,Z3663⟩,⟨(R u14 (R u12 Z789 12) 14),(R Z1761 u97 97),Z2764,Z4055⟩,⟨Z1041,(R u37 Z1960 37),(R u57 Z2924 57),Z1041⟩,⟨Z1219,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3293,Z1219⟩⟩,⟨⟨Z179,Z1571,(R u121 Z2516 121),Z3767⟩,⟨Z921,Z1800,Z2794,Z4105⟩,⟨(R Z1102 u150 150),Z2009,(R (R u121 Z2945 121) u122 122),(R Z1102 u150 150)⟩,⟨(R u121 Z1277 121),(R u37 Z2290 37),Z3322,(R u121 Z1277 121)⟩⟩,⟨⟨(R Z375 u136 136),Z1606,(R Z2592 u122 122),(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z957 u17 17),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2829 u53 53),Z4141⟩,⟨(R u85 Z1156 85),Z2043,(R u121 Z3143 121),(R u85 Z1156 85)⟩,⟨Z1375,(R u106 Z2356 106),Z3500,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u85 Z1482 85),Z2413,Z3612⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R (R (R Z1734 u2 2) u33 33) u42 42),Z2679,Z4018⟩,⟨Z1001,(R u37 Z1910 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z1001⟩,⟨Z1199,(R u106 Z2144 106),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1199⟩⟩,⟨⟨Z141,(R u90 Z1537 90),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670⟩,⟨(R u12 Z794 12),Z1773,Z2768,Z4061⟩,⟨(R u85 Z1060 85),(R u37 Z1971 37),(R u57 Z2928 57),(R u85 Z1060 85)⟩,⟨Z1224,Z2219,Z3300,Z1224⟩⟩,⟨⟨(R Z189 u76 76),(R Z1578 u15 15),Z2551,Z3816⟩,⟨Z925,Z1810,(R Z2802 u117 117),Z4112⟩,⟨(R u85 Z1107 85),Z2019,(R u121 Z3039 121),(R u85 Z1107 85)⟩,⟨(R (R u90 Z1336 90) u122 122),(R u101 Z2310 101),Z3328,(R (R u90 Z1336 90) u122 122)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1630 u64 64) u160 160),Z2613,Z3908⟩,⟨Z968,Z1854,Z2838,Z4152⟩,⟨(R u85 Z1167 85),Z2049,Z3158,(R u85 Z1167 85)⟩,⟨Z1390,Z2369,Z3506,Z1390⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1496,Z2425,Z3635⟩,⟨(R u14 (R u10 Z683 10) 14),Z1751,Z2686,Z4025⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1933 101),Z2889,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1203,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3251,Z1203⟩⟩,⟨⟨(R u12 Z158 12),(R Z1550 u78 78),Z2482,Z3694⟩,⟨Z823,Z1785,Z2773,Z4069⟩,⟨Z1076,(R u101 Z1985 101),(R u121 Z2937 121),Z1076⟩,⟨Z1228,(R u106 Z2250 106),Z3310,Z1228⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1584,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3821⟩,⟨Z936,(R Z1815 u97 97),Z2811,Z4126⟩,⟨Z1129,Z2025,(R u57 Z3106 57),Z1129⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u122 122),Z2329,Z3384,(R (R u90 (R Z1340 u74 74) 90) u122 122)⟩⟩,⟨⟨(R u12 Z521 12),Z1640,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3917⟩,⟨Z972,Z1869,Z2842,Z4167⟩,⟨(R u85 Z1171 85),Z2057,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1171 85)⟩,⟨(R u90 Z1421 90),Z2383,Z3522,(R u90 Z1421 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1449 21),Z2394,Z3551⟩,⟨Z558,Z1654,Z2643,(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z984 u81 81),(R u101 Z1891 101),(R Z2855 u117 117),(R Z984 u81 81)⟩,⟨Z1189,(R (R (R Z2086 u9 9) u33 33) u42 42),(R Z3205 u122 122),Z1189⟩⟩,⟨⟨(R u65 Z117 65),(R u14 Z1514 14),(R Z2434 u79 79),Z3645⟩,⟨(R (R u14 Z695 14) u142 142),(R u106 Z1756 106),(R Z2698 u124 124),Z4033⟩,⟨Z1037,(R u101 Z1941 101),Z2910,Z1037⟩,⟨Z1216,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3262,Z1216⟩⟩,⟨⟨Z173,Z1560,Z2488,Z3754⟩,⟨(R (R (R Z904 u2 2) u17 17) u26 26),Z1797,Z2791,Z4077⟩,⟨(R u21 Z1081 21),(R u101 Z1997 101),(R u121 Z2942 121),(R u21 Z1081 21)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u37 Z2278 37),Z3318,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨Z353,(R Z1600 u79 79),(R Z2588 u122 122),Z3854⟩,⟨Z946,Z1825,Z2823,Z4134⟩,⟨(R u21 Z1142 21),Z2033,(R u121 Z3132 121),(R u21 Z1142 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u14 Z2344 14),Z3491,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1462 21),(R Z2408 u15 15),Z3606⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1658,Z2674,(R (R Z3977 u15 15) u79 79)⟩,⟨Z990,(R u37 Z1906 37),Z2862,Z990⟩,⟨Z1195,(R u121 Z2102 121),(R Z3210 u122 122),Z1195⟩⟩,⟨⟨(R u65 Z128 65),(R u90 Z1527 90),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u14 (R u12 Z790 12) 14),Z1765,Z2765,Z4056⟩,⟨(R u21 Z1046 21),(R u37 Z1961 37),(R u57 Z2925 57),(R u21 Z1046 21)⟩,⟨Z1221,Z2214,Z3294,Z1221⟩⟩,⟨⟨Z180,(R Z1574 u15 15),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3810⟩,⟨Z922,Z1801,Z2795,Z4106⟩,⟨(R u85 Z1103 85),Z2011,(R u121 Z3036 121),(R u85 Z1103 85)⟩,⟨(R u121 Z1280 121),(R u37 Z2291 37),Z3323,(R u121 Z1280 121)⟩⟩,⟨⟨Z402,Z1608,(R Z2593 u122 122),Z3902⟩,⟨(R Z959 u17 17),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2830 u53 53),Z4144⟩,⟨(R u85 Z1157 85),Z2045,(R u121 Z3144 121),(R u85 Z1157 85)⟩,⟨Z1384,(R u106 Z2361 106),Z3501,Z1384⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u85 Z1488 85),Z2414,Z3613⟩,⟨(R u14 (R u10 Z672 10) 14),(R (R (R Z1737 u2 2) u33 33) u42 42),Z2680,Z4019⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1200,(R (R u106 Z2164 106) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1200⟩⟩,⟨⟨(R u12 Z149 12),(R u90 Z1539 90),Z2465,Z3689⟩,⟨(R u12 Z795 12),Z1774,Z2769,Z4063⟩,⟨(R u85 Z1062 85),(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u85 Z1062 85)⟩,⟨Z1225,Z2220,Z3304,Z1225⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R Z1579 u15 15),Z2560,Z3817⟩,⟨(R u90 Z927 90),Z1811,(R Z2803 u117 117),Z4113⟩,⟨(R u85 Z1109 85),Z2020,(R u121 Z3040 121),(R u85 Z1109 85)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u122 122),(R u101 Z2316 101),Z3352,(R (R u90 (R Z1337 u74 74) 90) u122 122)⟩⟩,⟨⟨(R Z455 u74 74),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3910⟩,⟨Z969,Z1865,Z2839,Z4153⟩,⟨(R u85 Z1168 85),Z2051,Z3167,(R u85 Z1168 85)⟩,⟨Z1391,(R u106 Z2372 106),Z3517,Z1391⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1500,(R Z2430 u79 79),Z3639⟩,⟨(R u14 (R u10 Z684 10) 14),(R u106 Z1752 106),Z2689,Z4026⟩,⟨Z1028,(R u101 Z1934 101),Z2897,Z1028⟩,⟨Z1205,(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3258,Z1205⟩⟩,⟨⟨(R u12 Z159 12),Z1553,Z2484,Z3697⟩,⟨(R (R (R Z824 u76 76) u78 78) u79 79),(R Z1787 u33 33),(R Z2776 u53 53),Z4070⟩,⟨(R u21 Z1077 21),(R u101 Z1986 101),(R u121 Z2938 121),(R u21 Z1077 21)⟩,⟨Z1235,(R u106 Z2251 106),(R Z3313 u124 124),Z1235⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1586,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3822⟩,⟨Z941,(R Z1817 u97 97),Z2812,Z4129⟩,⟨(R u21 Z1130 21),Z2026,(R u57 Z3111 57),(R u21 Z1130 21)⟩,⟨Z1341,Z2332,Z3424,Z1341⟩⟩,⟨⟨(R u12 Z522 12),Z1642,Z2630,(R (R Z3963 u15 15) u79 79)⟩,⟨Z980,Z1870,Z2849,Z980⟩,⟨Z1180,Z2062,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1180⟩,⟨(R u90 Z1422 90),Z2385,Z3524,(R u90 Z1422 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u21 Z1452 21),Z2399,Z3555⟩,⟨(R (R Z559 u76 76) u79 79),Z1655,Z2644,(R (R Z3972 u15 15) u79 79)⟩,⟨(R Z985 u81 81),(R u101 Z1895 101),(R Z2856 u117 117),(R Z985 u81 81)⟩,⟨Z1191,(R u121 (R u106 Z2093 106) 121),(R Z3206 u122 122),Z1191⟩⟩,⟨⟨(R u65 Z118 65),Z1515,Z2435,Z3651⟩,⟨Z777,Z1757,(R Z2699 u124 124),Z4050⟩,⟨Z1038,Z1958,Z2911,Z1038⟩,⟨Z1217,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3263,Z1217⟩⟩,⟨⟨Z174,Z1562,(R u57 Z2490 57),Z3755⟩,⟨(R (R (R Z908 u2 2) u17 17) u26 26),Z1798,Z2792,Z4078⟩,⟨(R u21 Z1083 21),(R u101 Z1998 101),(R u121 Z2943 121),(R u21 Z1083 21)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u37 Z2281 37),Z3319,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨Z371,(R Z1603 u79 79),(R Z2589 u122 122),Z3866⟩,⟨Z954,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2824,Z4137⟩,⟨(R u21 Z1144 21),Z2034,(R u121 Z3137 121),(R u21 Z1144 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u14 Z2345 14),Z3495,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1470 u157 157),Z2409,Z3608⟩,⟨(R u14 Z628 14),Z1712,Z2676,(R (R Z3979 u15 15) u79 79)⟩,⟨Z992,(R u37 Z1907 37),Z2869,Z992⟩,⟨Z1196,(R u121 Z2106 121),Z3211,Z1196⟩⟩,⟨⟨(R u65 Z129 65),Z1530,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u14 Z792 14),Z1770,Z2766,Z4057⟩,⟨(R u21 Z1050 21),(R u37 Z1969 37),(R u57 Z2926 57),(R u21 Z1050 21)⟩,⟨Z1222,Z2217,Z3298,Z1222⟩⟩,⟨⟨Z183,(R Z1576 u15 15),Z2541,Z3811⟩,⟨(R u90 Z923 90),Z1808,Z2796,Z4107⟩,⟨(R u85 Z1104 85),Z2016,(R u121 Z3037 121),(R u85 Z1104 85)⟩,⟨(R u90 Z1315 90),(R Z2299 u173 173),Z3325,(R u90 Z1315 90)⟩⟩,⟨⟨Z403,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2594,Z3903⟩,⟨(R Z962 u17 17),Z1846,(R Z2832 u53 53),Z4147⟩,⟨(R u85 Z1159 85),Z2047,(R u121 Z3150 121),(R u85 Z1159 85)⟩,⟨Z1388,(R u106 Z2366 106),Z3503,Z1388⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u85 Z1490 85),Z2416,Z3632⟩,⟨(R u14 Z674 14),(R u106 Z1749 106),Z2683,Z4022⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1201,(R (R u106 (R Z2166 u74 74) 106) u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1201⟩⟩,⟨⟨(R u12 Z150 12),Z1541,Z2476,Z3690⟩,⟨(R u12 Z796 12),Z1775,Z2770,Z4064⟩,⟨(R u85 Z1066 85),(R u37 Z1974 37),(R u121 Z2935 121),(R u85 Z1066 85)⟩,⟨Z1226,Z2221,Z3305,Z1226⟩⟩,⟨⟨Z285,Z1580,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3818⟩,⟨(R u90 Z929 90),(R Z1813 u97 97),(R Z2804 u117 117),Z4124⟩,⟨(R u85 Z1111 85),Z2022,(R u121 Z3041 121),(R u85 Z1111 85)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R u101 Z2322 101),Z3375,(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩⟩,⟨⟨Z512,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3911⟩,⟨Z970,Z1866,Z2840,Z4163⟩,⟨(R u85 Z1169 85),Z2054,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1169 85)⟩,⟨Z1392,(R Z2379 u78 78),Z3519,Z1392⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u14 Z1503 14),(R Z2431 u79 79),Z3641⟩,⟨(R u14 (R u10 Z688 10) 14),(R u106 Z1753 106),Z2692,Z4027⟩,⟨Z1029,(R u101 Z1936 101),Z2906,Z1029⟩,⟨Z1206,Z2170,Z3259,Z1206⟩⟩,⟨⟨Z160,Z1554,Z2485,Z3703⟩,⟨(R (R (R Z825 u76 76) u78 78) u79 79),(R Z1788 u33 33),(R Z2777 u53 53),Z4071⟩,⟨(R u21 Z1078 21),(R u101 Z1987 101),(R u121 Z2939 121),(R u21 Z1078 21)⟩,⟨(R u57 Z1248 57),Z2254,(R Z3315 u124 124),(R u57 Z1248 57)⟩⟩,⟨⟨Z333,Z1588,Z2574,Z3823⟩,⟨Z943,Z1818,Z2813,Z4131⟩,⟨(R u21 Z1131 21),Z2028,(R u57 Z3112 57),(R u21 Z1131 21)⟩,⟨Z1355,(R u14 Z2333 14),Z3427,Z1355⟩⟩,⟨⟨Z532,Z1644,Z2639,(R (R Z3965 u15 15) u79 79)⟩,⟨Z981,(R u37 Z1875 37),Z2850,Z981⟩,⟨Z1182,Z2063,Z3187,Z1182⟩,⟨Z1425,Z2387,Z3525,Z1425⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
