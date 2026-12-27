import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2579598 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16912908340) (lf 548871) (lf 548871)) (lf 56628003282983) (lf 8560226109437932765320) (lf 1007723)) (node (node (lf 110512261111941) (lf 15435915366) (lf 110512261111941) (lf 110512261111941)) (lf 11879702671) (lf 15101206729) (lf 17114800375)) (node (lf 117108257235077) (lf 1116998273120665752) (lf 136903762026649) (lf 3326245)) (node (lf 88521223348365) (lf 12953559217) (lf 1144037465621479630) (lf 116558433779736))) (node (node (node (lf 2483200005) (lf 14227767363) (lf 2483200005) (lf 2483200005)) (lf 26940786663433) (lf 1794243) (lf 17114718439)) (node (lf 1187857) (lf 11879702697) (lf 1744981) (lf 16980598971)) (node (lf 47830433718279) (lf 35738221912093) (lf 9224371956933029675162) (lf 3293509)) (node (lf 4362346521) (lf 11953868503918561476612) (lf 15235326117) (lf 117658213859356))) (node (node (node (lf 4764917767) (lf 17046683715) (lf 4764917767) (lf 4764917767)) (lf 876591) (lf 5436465223) (lf 1007699)) (node (lf 12013756563) (lf 12550824083) (lf 1761367) (lf 2089213)) (node (lf 17593863946260) (lf 9298023808194401632412) (lf 123709890928845) (lf 3211631)) (node (lf 106113677893785) (lf 56629748359175) (lf 495453140528185382) (lf 14228414548))) (node (node (node (lf 40133852209157) (lf 136353669906516) (lf 40133852209157) (lf 40133852209157)) (lf 12684992677) (lf 53331750412361) (lf 2056403)) (node (lf 46731190509573) (lf 4228177943) (lf 9076798002144061472918) (lf 3162371)) (node (lf 7969822186296669536392) (lf 1040447) (lf 6510338135) (lf 13087408144)) (node (lf 29140078370853) (lf 8486466154191170060422) (lf 15638257833) (lf 126455112319016)))) (node (node (node (node (lf 1335429) (lf 109964048269376) (lf 1335429) (lf 1335429)) (lf 3154436103) (lf 647245) (lf 2056427)) (node (node (lf 110512261243017) (lf 139653412798566) (lf 110512261243017) (lf 110512261243017)) (lf 16040452239) (lf 1728595) (lf 17114783959)) (node (lf 117110136348821) (lf 8254890043) (lf 1794139) (lf 3195179)) (node (lf 4228128791) (lf 565315) (lf 53332689952801) (lf 10201423896))) (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (lf 468400752277356552) (lf 5436448837) (lf 140203773452495)) (node (lf 7674638247921714299016) (lf 11879686313) (lf 46734747664404) (lf 16980484317)) (node (lf 5838659603) (lf 106115557187765) (lf 51133398294557) (lf 3195211)) (node (lf 6510092321) (lf 14295834821) (lf 1099008067021586628) (lf 15771861020))) (node (node (node (lf 13355786375) (lf 123158724870216) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 7449731143) (lf 679987)) (node (lf 29138736029715) (lf 32988906012692) (lf 47834259308566) (lf 2089185)) (node (lf 88520954929301) (lf 69823350956091) (lf 139103053717709) (lf 3342703)) (node (lf 123705863905425) (lf 118211393167559) (lf 8781695141208057757862) (lf 1335403))) (node (node (node (lf 40134926016521) (lf 126458199326806) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 53331750395921) (lf 1728691)) (node (lf 83418980732527781374738436) (lf 4161060886) (lf 136903762043093) (lf 3260675)) (node (lf 3959660571) (lf 139650863194286) (lf 69825364451415) (lf 15771762704)) (node (lf 10773096719422698307588) (lf 44535120437257) (lf 136904835915945) (lf 139649252048936)))) (node (node (node (node (lf 1597575) (lf 126456722931776) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 12175328519692063703106) (lf 16980484269)) (node (node (lf 112710479126669) (lf 2064619) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622097) (lf 6107619411) (lf 16711884985)) (node (lf 1237015) (lf 16845856923) (lf 6376087635) (lf 3326251)) (node (lf 279240770828025870) (lf 1614019) (lf 53332622934048) (lf 139648178307096))) (node (node (node (lf 13221666949) (lf 876611) (lf 13221666949) (lf 13221666949)) (lf 97318121808009) (lf 14832771277) (lf 1958097)) (node (lf 1204243) (lf 1466419) (lf 121510599237829) (lf 69826438225983)) (node (lf 5838659591) (lf 106115557138605) (lf 51132995575837) (lf 3342667)) (node (lf 35736342732817) (lf 13758931077) (lf 1099008066618687652) (lf 11275624488))) (node (node (node (lf 11208417415) (lf 136352864600136) (lf 11208417415) (lf 11208417415)) (lf 1925307) (lf 16040730831) (lf 2007267)) (node (lf 46732801122323) (lf 103916265447589) (lf 122610110881991) (lf 2072801)) (node (lf 101715094462601) (lf 4362592303) (lf 8265136760400524181660) (lf 3277179)) (node (lf 319523) (lf 118210990497927) (lf 1908841) (lf 2064547))) (node (node (node (lf 110510650499207) (lf 16913186902) (lf 110510650499207) (lf 110510650499207)) (lf 7449485359) (lf 123709085573321) (lf 16712114389)) (node (lf 117108257235091) (lf 101716973658265) (lf 136903762043081) (lf 3178761)) (node (lf 981886983818403986) (lf 35738289143856) (lf 8523604055) (lf 85772107743256)) (node (lf 99517145063557) (lf 468414498119122952) (lf 1908905) (lf 109963242962996)))) (node (node (node (node (lf 1089541) (lf 16913006656) (lf 1089541) (lf 1089541)) (lf 1035923583015338118) (lf 1925325) (lf 69826438291503)) (node (node (lf 96216999387271) (lf 139654620758136) (lf 96216999387271) (lf 96216999387271)) (lf 11215841098488869093392) (lf 14295916691) (lf 8523833403)) (node (lf 1677910023) (lf 35738222026781) (lf 14967070931) (lf 3277117)) (node (lf 2214830105) (lf 1613893) (lf 8302034753247350751392) (lf 10469531676))) (node (node (node (lf 2617319431) (lf 16643981379) (lf 2617319431) (lf 2617319431)) (lf 8560118005452542083208) (lf 13758931085) (lf 15906513073)) (node (lf 10403094675) (lf 483379) (lf 9003002018649834406036) (lf 69826371108926)) (node (lf 117657878806662) (lf 103915996946589) (lf 123709890977949) (lf 3342685)) (node (lf 53328528744465) (lf 47834058006599) (lf 61029808136231) (lf 548899))) (node (node (node (lf 22541666164743) (lf 123159530176596) (lf 22541666164743) (lf 22541666164743)) (lf 4094042157) (lf 16040845519) (lf 2023651)) (node (lf 29138736029701) (lf 9002857885867424759956) (lf 9076798002144061571270) (lf 2040001)) (node (lf 119309428007049) (lf 8523341883) (lf 69825498701915) (lf 92368640737296)) (node (lf 1368227) (lf 127007486173319) (lf 66527500509225) (lf 11274838056))) (node (node (node (lf 84122371432581) (lf 15772418144) (lf 84122371432581) (lf 84122371432581)) (lf 4228243471) (lf 123709085556937) (lf 16980549813)) (node (lf 86321931657349) (lf 136901614182553) (lf 136904298930389) (lf 3326235)) (node (lf 51131384602653) (lf 35738154827808) (lf 140202833862871) (lf 105563317338136)) (node (lf 12148056197) (lf 119310502125765) (lf 15638012073) (lf 126455917625396))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650057355316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751782919) (lf 8560262138234951729288) (lf 1941739)) (node (node (lf 92919001391241) (lf 15772467302) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 123709085524113) (lf 16712130791)) (node (lf 117110136316053) (lf 1531963) (lf 123709622395033) (lf 3211559)) (node (lf 121508719763613) (lf 12953559201) (lf 1843297) (lf 117657945423896))) (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (lf 468400752277372964) (lf 1925339) (lf 16040911055)) (node (lf 44533509398543) (lf 11879702673) (lf 51132995510293) (lf 17114816699)) (node (lf 5838675991) (lf 33538661785629) (lf 1810525) (lf 3342661)) (node (lf 6509830169) (lf 117111747322053) (lf 15906709701) (lf 123155772080156))) (node (node (node (lf 4765048839) (lf 17047249022) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 6376005711) (lf 1007667)) (node (lf 7748434236364146507923) (lf 1482805) (lf 52232641470535) (lf 17114833121)) (node (lf 13745371906056) (lf 1564735) (lf 139103322218709) (lf 3244399)) (node (lf 123705863938201) (lf 56630687948871) (lf 128108608413863) (lf 14362632278))) (node (node (node (lf 40134925950981) (lf 16913170516) (lf 40134925950981) (lf 40134925950981)) (lf 11611185293) (lf 44535523123217) (lf 2056371)) (node (lf 46732801187861) (lf 4161159206) (lf 9076798001593970114710) (lf 3187075)) (node (lf 7969822190145161576584) (lf 8523341871) (lf 69825498701903) (lf 116557896908816)) (node (lf 24741763391493) (lf 8486466157489704943750) (lf 16712016103) (lf 11275165736)))) (node (node (node (node (lf 1597573) (lf 116561118134336) (lf 1597573) (lf 1597573)) (lf 6912598055) (lf 647235) (lf 2072813)) (node (node (lf 6198790635083801870468) (lf 16643981419) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8781505959783715618958) (lf 5839167571) (lf 16577781975)) (node (lf 117110136283269) (lf 4501284810151336230938) (lf 6376104027) (lf 3244331)) (node (lf 6375612439) (lf 581699) (lf 53332555735073) (lf 15771828248))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (lf 101716705222823) (lf 6241787981) (lf 140203773452463)) (node (lf 7674638256168252850316) (lf 12953460905) (lf 414377900465750036) (lf 16980353213)) (node (lf 188423) (lf 103916399665309) (lf 53332555767885) (lf 3244363)) (node (lf 18143888220177) (lf 117111478853765) (lf 1099008067021586596) (lf 136349911810076))) (node (node (node (lf 10134610055) (lf 126457259802696) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 7449862223) (lf 67076786634802)) (node (lf 46730922074131) (lf 29140413874196) (lf 51682885550102) (lf 2089153)) (node (lf 101715094462613) (lf 4362592303) (lf 121510330736797) (lf 3252619)) (node (lf 123708011454617) (lf 127007486189767) (lf 9076843046387410583718) (lf 1925283))) (node (node (node (lf 40134926082057) (lf 14362173526) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 53331750363153) (lf 9224480056518695862450)) (node (lf 83418980840616371454885892) (lf 106115288703145) (lf 119311441764505) (lf 3293443)) (node (lf 10404369013426366930962) (lf 1581121) (lf 6376087639) (lf 136349106503696)) (node (lf 10773132750418740527108) (lf 57729796874249) (lf 128108608430249) (lf 105565196386356)))) (node (node (node (node (lf 1335443) (lf 12885778496) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 1695949) (lf 15906480301)) (node (node (lf 918828892453707908) (lf 17046683755) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 5839151123) (lf 9187586568371679461560)) (node (lf 1677910035) (lf 9224227824150620029082) (lf 14967087323) (lf 3178801)) (node (lf 423372451980984342) (lf 1630403) (lf 53332622835744) (lf 10940022812))) (node (node (node (lf 13221798021) (lf 1925187) (lf 13221798021) (lf 13221798021)) (lf 6789194545579406164104) (lf 15906513101) (lf 16040730801)) (node (lf 1543675923) (lf 434227) (lf 121510330671253) (lf 69827176546398)) (node (lf 118207768879251) (lf 106115557138589) (lf 12839366271999406604316) (lf 3178833)) (node (lf 53328528777233) (lf 14295801989) (lf 1099008067021340836) (lf 12080930868))) (node (node (node (lf 13355901063) (lf 16913072200) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430754) (lf 14966972615) (lf 2007251)) (node (lf 15944596496389) (lf 101716973625493) (lf 135804653084887) (lf 2072769)) (node (lf 119307280507017) (lf 69823350956079) (lf 9298167940976811278492) (lf 83572547584016)) (node (lf 417827) (lf 127007083520135) (lf 66527500755017) (lf 17046986878))) (node (node (node (lf 92919001325703) (lf 139652339056726) (lf 92919001325703) (lf 92919001325703)) (lf 4228243495) (lf 14027448521) (lf 16712114357)) (node (lf 99516339626131) (lf 136901614280873) (lf 119311441666201) (lf 3211535)) (node (lf 119859250946194) (lf 35738289143840) (lf 8523604047) (lf 10939990040)) (node (lf 12148088997) (lf 468418346611163144) (lf 16712016073) (lf 116560312827956)))) (node (node (node (node (lf 1409359877) (lf 139650862661696) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 1695939) (lf 69826438094895)) (node (node (lf 113809185431687) (lf 17047715966) (lf 113809185431687) (lf 113809185431687)) (lf 11215908654132681342992) (lf 14698602707) (lf 13946306040904549089338)) (node (lf 204823) (lf 33539064504349) (lf 16846151899) (lf 3326269)) (node (lf 4362346525) (lf 46734412161093) (lf 1859683) (lf 13087506460))) (node (node (node (lf 4764803079) (lf 16644595832) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034123400) (lf 15906611405) (lf 1908913)) (node (lf 12013707411) (lf 417811) (lf 9002984002601856041108) (lf 572024230268092478)) (node (lf 1253401) (lf 139100905971885) (lf 139103053766869) (lf 3318163)) (node (lf 53330676293657) (lf 56630151028807) (lf 495453140528414790) (lf 1335363))) (node (node (node (lf 40133852209159) (lf 126458065109076) (lf 40133852209159) (lf 40133852209159)) (lf 4094009381) (lf 16040714383) (lf 2023635)) (node (lf 46730922074117) (lf 9002839869819446395028) (lf 8191327264458147414166) (lf 16711950529)) (node (lf 6789122479188201341064) (lf 8523341883) (lf 6510338139) (lf 98965710602256)) (node (lf 1466531) (lf 127008023044231) (lf 1908967) (lf 13087604776))) (node (node (node (lf 110510650499205) (lf 136354475212896) (lf 110510650499205) (lf 110510650499205)) (lf 7449600047) (lf 14027432137) (lf 2007253)) (node (lf 99516339658901) (lf 864792845361676440) (lf 123709622493337) (lf 3178789)) (node (lf 88521223397525) (lf 12953575613) (lf 140202699612375) (lf 10201096216)) (node (lf 6641602578041397330052) (lf 119310502125705) (lf 1925227) (lf 12080472116))))) (node (node (node (node (node (lf 1106053) (lf 12885450816) (lf 1106053) (lf 1106053)) (lf 6912548903) (lf 8560262142083443769480) (lf 1958123)) (node (node (lf 110511187435657) (lf 136354877866086) (lf 110511187435657) (lf 110511187435657)) (lf 11745419407) (lf 14027399313) (lf 16712130775)) (node (lf 99516339626117) (lf 4228358203) (lf 136903761928345) (lf 3309863)) (node (lf 8117414157133615939732) (lf 12953526433) (lf 53332690051153) (lf 123155503644696))) (node (node (node (lf 4630814725) (lf 14362001475) (lf 4630814725) (lf 4630814725)) (lf 468396903785332744) (lf 1053962173398220994) (lf 16040911023)) (node (lf 6493974569610265067656) (lf 106114751766697) (lf 50583239802948) (lf 16846119099)) (node (lf 188435) (lf 11658630518499585654812) (lf 53332555817045) (lf 3227975)) (node (lf 4362346513) (lf 13758963909) (lf 15637979301) (lf 126454307012636))) (node (node (node (lf 10134560903) (lf 116561655005256) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 7449747535) (lf 811091)) (node (lf 1220629) (lf 33538661720085) (lf 51682885648454) (lf 17114833089)) (node (lf 17593863946248) (lf 4362592315) (lf 123709890928797) (lf 3285391)) (node (lf 106113677893777) (lf 56630687883271) (lf 9076870068535266394310) (lf 15033720928))) (node (node (node (lf 22541666230281) (lf 139652204838996) (lf 22541666230281) (lf 22541666230281)) (lf 15906218149) (lf 53331750412305) (lf 1859795)) (node (lf 46732801122309) (lf 4161159190) (lf 123709622509781) (lf 3227907)) (node (lf 7969822190145161560200) (lf 105565935583406) (lf 6510338127) (lf 123154966773776)) (node (lf 29139809902597) (lf 1646665) (lf 15638257865) (lf 15771959336)))) (node (node (node (node (lf 1204359) (lf 117660629778496) (lf 1204359) (lf 1204359)) (lf 6912532487) (lf 745551) (lf 1941709)) (node (node (lf 7379454313395251101828) (lf 16644923512) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1450033) (lf 6107603027) (lf 2039929)) (node (lf 6641530511650192507012) (lf 12685107355) (lf 6241869907) (lf 3260715)) (node (lf 6375858209) (lf 680003) (lf 53332622934096) (lf 136349643374616))) (node (node (node (lf 13221601413) (lf 15435874371) (lf 13221601413) (lf 13221601413)) (lf 128104984289447) (lf 6241755205) (lf 9372022478413690945710)) (node (lf 7674638256168252850312) (lf 11879653521) (lf 50583239688212) (lf 9335178535360133824700)) (node (lf 5838659591) (lf 139100906021045) (lf 53332555767837) (lf 3260747)) (node (lf 35736342732825) (lf 13490495621) (lf 1062977070576468132) (lf 16912711708))) (node (node (node (lf 11208351879) (lf 13422649416) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 14027448519) (lf 2023669)) (node (lf 29139004465171) (lf 32988905898004) (lf 423386199232135190) (lf 17114603713)) (node (lf 88520954929289) (lf 532543) (lf 139103053717661) (lf 3187075)) (node (lf 1008911880453062800) (lf 113812943986823) (lf 9076870068535266164902) (lf 16644333688))) (node (node (node (lf 79791760605864921497911300) (lf 15772336214) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228259887) (lf 12396576851988690042896) (lf 16980582645)) (node (lf 86321931657363) (lf 106115288703129) (lf 123709622509769) (lf 3326211)) (node (lf 120407060603027) (lf 35738356260897) (lf 8523604059) (lf 16912613392)) (node (lf 99517413531813) (lf 468418346611163204) (lf 2040041) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 15772155968) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 1679555) (lf 1957999)) (node (node (lf 1171471) (lf 17047576702) (lf 1171471) (lf 1171471)) (lf 35737416605713) (lf 14430150867) (lf 2056315)) (node (lf 1677910035) (lf 1548349) (lf 16846135515) (lf 3244337)) (node (lf 423372451980984334) (lf 1728707) (lf 53332488618016) (lf 98966515908636))) (node (node (node (lf 1105927) (lf 1597547) (lf 1105927) (lf 1105927)) (lf 8560118009301034123428) (lf 14832738501) (lf 1941713)) (node (lf 1812127763) (lf 3959857203) (lf 9003002018649834406084) (lf 69827176546366)) (node (lf 118207768879239) (lf 139101174472885) (lf 12839352759550854397980) (lf 3277149)) (node (lf 53330676293661) (lf 7822338331541218279556) (lf 1892455) (lf 12885426211))) (node (node (node (lf 13356032135) (lf 139651399532616) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 16040714439) (lf 2007219)) (node (lf 29139004497941) (lf 6936804533563976614036) (lf 119311441649815) (lf 16980385985)) (node (lf 119307817394325) (lf 8523358271) (lf 1826911) (lf 85771570872336)) (node (lf 811043) (lf 127008023109831) (lf 66527500754985) (lf 98967321215016))) (node (node (node (lf 110511187370119) (lf 126458870415456) (lf 110511187370119) (lf 110511187370119)) (lf 3154436111) (lf 123709085573265) (lf 2072821)) (node (lf 117108525670547) (lf 136901614280857) (lf 136903762043033) (lf 3178773)) (node (lf 1286173) (lf 292768064666468384) (lf 123710025195735) (lf 92369177608216)) (node (lf 11342749829) (lf 468418346611146760) (lf 16712016041) (lf 117659824472116)))) (node (node (node (node (lf 2483101701) (lf 13422362691) (lf 2483101701) (lf 2483101701)) (lf 26940786663461) (lf 1794255) (lf 13503516619794991923246)) (node (lf 113811198713999) (lf 106114751783081) (lf 14430134419) (lf 17114833147)) (node (lf 5838675991) (lf 35738221977645) (lf 14967070875) (lf 3350935)) (node (lf 6509830173) (lf 46734143692805) (lf 13060772241828601151522) (lf 109961632350236))) (node (node (node (lf 1543626759) (lf 2064451) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034107016) (lf 15906480269) (lf 1071986469257216176)) (node (lf 10403111059) (lf 12550840499) (lf 9003002017000365523092) (lf 17114587327)) (node (lf 18143619768341) (lf 139100905971869) (lf 121510733455517) (lf 3342691)) (node (lf 53330676293649) (lf 56630687899719) (lf 495453140528414758) (lf 1597603))) (node (node (node (lf 40134925950983) (lf 14227955796) (lf 40134925950983) (lf 40134925950983)) (lf 11879686309) (lf 8781650092566125265038) (lf 2023603)) (node (lf 46732801155093) (lf 9002857884217955877012) (lf 9076798002144061571222) (lf 1843393)) (node (lf 7969714099905612644488) (lf 516143) (lf 53332690001999) (lf 105562780467216)) (node (lf 1859747) (lf 7896134315035445444742) (lf 16712016103) (lf 109962437656616))) (node (node (node (lf 92919001325701) (lf 16913268832) (lf 92919001325701) (lf 92919001325701)) (lf 4058562945784431820814) (lf 15101206733) (lf 2007221)) (node (lf 117108525703317) (lf 1116998273120764072) (lf 136903762026697) (lf 3227941)) (node (lf 88521223397517) (lf 12953575601) (lf 140202699579599) (lf 13087473688)) (node (lf 1368103) (lf 8560262142083443769540) (lf 909419) (lf 15772057652))))) (node (node (node (node (node (lf 1204357) (lf 13087801408) (lf 1204357) (lf 1204357)) (lf 56627600613383) (lf 8560262142083443753096) (lf 1925347)) (node (node (lf 110512261177481) (lf 16913317990) (lf 110512261177481) (lf 110512261177481)) (lf 16040452263) (lf 15101206673) (lf 17114783975)) (node (lf 117108525670533) (lf 4094124083) (lf 8265118743802991411352) (lf 3162411)) (node (lf 8117414157133615890572) (lf 1597507) (lf 53332690051105) (lf 126454038577176))) (node (node (node (lf 10000343173) (lf 14362894422) (lf 10000343173) (lf 10000343173)) (lf 468400752277372936) (lf 1679437) (lf 17114718415)) (node (lf 7674566190327676371080) (lf 97318390276241) (lf 50583239802900) (lf 16980598973)) (node (lf 5838659603) (lf 11658617006051033448476) (lf 53332555816989) (lf 3162443)) (node (lf 6509830161) (lf 112713432342661) (lf 15906414757) (lf 10469859356))) (node (node (node (lf 11208302727) (lf 117661166649416) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 6375989319) (lf 811059)) (node (lf 15944596496403) (lf 32988906012708) (lf 51682885648406) (lf 2089209)) (node (lf 17593863929864) (lf 4362592315) (lf 123709890863261) (lf 3309935)) (node (lf 106113677861009) (lf 98531217821735768159698950) (lf 9076870068535266394278) (lf 15436374118))) (node (node (node (lf 40133852274697) (lf 123159664394326) (lf 40133852274697) (lf 40133852274697)) (lf 15906218125) (lf 53331750395977) (lf 1859763)) (node (lf 83417800140907063963435012) (lf 3355754518) (lf 119311441764553) (lf 3252619)) (node (lf 1269787) (lf 139650863194298) (lf 8523620447) (lf 126453501706256)) (node (lf 29140078338053) (lf 44535120453641) (lf 136904835915977) (lf 16912810024)))) (node (node (node (node (lf 1335431) (lf 123158187999296) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 745539) (lf 1941677)) (node (node (lf 86321394720901) (lf 2064491) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622121) (lf 5704933395) (lf 16712016089)) (node (lf 7822230220957683957892) (lf 12550824091) (lf 8255152219) (lf 3309867)) (node (lf 6375858199) (lf 811075) (lf 436900847076114464) (lf 16912678936))) (node (node (node (lf 11074183301) (lf 15436636262) (lf 11074183301) (lf 11074183301)) (lf 101716705222821) (lf 14027432133) (lf 1958125)) (node (lf 7674638256168252833928) (lf 12953460881) (lf 121510330785989) (lf 2089087)) (node (lf 712727) (lf 139100906021021) (lf 53332555702301) (lf 3293515)) (node (lf 53328528777241) (lf 14295867589) (lf 1099005867595432100) (lf 139648446742556))) (node (node (node (lf 13355835527) (lf 15772221512) (lf 13355835527) (lf 13355835527)) (lf 1532067) (lf 14966989007) (lf 2056437)) (node (lf 46731190509587) (lf 103915996995749) (lf 119311441748167) (lf 2072825)) (node (lf 101715631349911) (lf 8523358271) (lf 139103053652125) (lf 3219847)) (node (lf 303139) (lf 127008023060679) (lf 9076870067985174806694) (lf 2064419))) (node (node (node (lf 84122371432583) (lf 136353804124246) (lf 84122371432583) (lf 84122371432583)) (lf 3288719375) (lf 12396644407632502292496) (lf 2040053)) (node (lf 99516071190675) (lf 136902151184565) (lf 123709622509721) (lf 3350935)) (node (lf 119859250954395) (lf 292768064666468384) (lf 6376054863) (lf 139647641436176)) (node (lf 11611218085) (lf 360328107062231048) (lf 1908937) (lf 13087703092)))) (node (node (node (node (lf 873787397950718084) (lf 136352327729216) (lf 873787397950718084) (lf 873787397950718084)) (lf 783718705347707014) (lf 1794253) (lf 69826438291535)) (node (node (lf 9961593105863934074886) (lf 16913465464) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416572945) (lf 14698586323) (lf 8523833435)) (node (lf 47830433718291) (lf 35738222026805) (lf 14832853147) (lf 3244349)) (node (lf 1318945) (lf 1859779) (lf 15101304993) (lf 105563585773596))) (node (node (node (lf 1543577607) (lf 1925315) (lf 1543577607) (lf 1543577607)) (lf 8560081976655523119240) (lf 15906480325) (lf 1941681)) (node (lf 10134659219) (lf 3557187603) (lf 8117540287063797563540) (lf 69827176415294)) (node (lf 83573018345606) (lf 139101174472861) (lf 123709890978005) (lf 3293533)) (node (lf 35736342700049) (lf 1630279) (lf 61029942616103) (lf 12886237248))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 13893165199) (lf 2056439)) (node (lf 46731190542357) (lf 9002857885867424759972) (lf 122609976533143) (lf 2040033)) (node (lf 119309428007061) (lf 516155) (lf 53332690034775) (lf 10939924496)) (node (lf 1351843) (lf 118211393151111) (lf 57731273269289) (lf 105564391079976))) (node (node (node (lf 110512261111943) (lf 15033262176) (lf 110512261111943) (lf 110512261111943)) (lf 7449468967) (lf 14027448465) (lf 16980549845)) (node (lf 117110136283283) (lf 106115288604825) (lf 123709622493385) (lf 3277077)) (node (lf 51129505521685) (lf 35738289045536) (lf 123710025162959) (lf 98966247473176)) (node (lf 12148121765) (lf 114912455614661) (lf 15638012073) (lf 123157382692916)))) (node (node (node (node (lf 4630585349) (lf 13423370312) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 1925327) (lf 13503584176538449985582)) (node (lf 113261375774854) (lf 97318524493969) (lf 14698569875) (lf 16980599003)) (node (lf 1677910023) (lf 35738221977629) (lf 16846119067) (lf 3178821)) (node (lf 2214797329) (lf 11953832472922519257092) (lf 1892579) (lf 116558702215196))) (node (node (node (lf 2617434119) (lf 2064579) (lf 2617434119) (lf 2617434119)) (lf 385069) (lf 1695823) (lf 1007715)) (node (lf 12013723795) (lf 12148170899) (lf 9003002018649834291348) (lf 9408965512754617893054)) (node (lf 13745439023113) (lf 139100905906333) (lf 139103053766813) (lf 3162479)) (node (lf 88521223381137) (lf 47833655336967) (lf 468430992672604198) (lf 13423108168))) (node (node (node (lf 22541666164741) (lf 15772319828) (lf 22541666164741) (lf 22541666164741)) (lf 12685025453) (lf 1712209) (lf 2056419)) (node (lf 29139004465157) (lf 9002857885867424645268) (lf 9076770979996205891734) (lf 1144052860462039232)) (node (lf 7969822190145161576596) (lf 8523341871) (lf 69825498701911) (lf 9664225296)) (node (lf 1351717) (lf 8486430125394151096454) (lf 15638257865) (lf 123156577386536))) (node (node (node (lf 110511187370117) (lf 139653010145376) (lf 110511187370117) (lf 110511187370117)) (lf 11879702695) (lf 14027432081) (lf 16443416757)) (node (lf 99516071190661) (lf 1116998273120764056) (lf 119311307448473) (lf 3309861)) (node (lf 103914654638235) (lf 106115557105825) (lf 1008928926708973774) (lf 109961363914776)) (node (lf 3154452519) (lf 7969930299079227113608) (lf 876643) (lf 136351522422836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdca34dc6010d35 0x227e0cd889d869a 0x502450c3bd0989 0x195416f48a381ba) (w 0x4140f882d585aa 0x229624584c685bf 0x229e07c80fb03f5 0x132a454c6410d6d)) (q (w 0x37416448ab8ac2 0x1362457c2b3115b 0xb9a458c6890afa 0x16ca459c5bf0c8e) (w 0xb8a2d6c5ad0ca2 0x7a4121835f03fe 0x1b8c37386fb0e16 0x16ce00186e10dca))) (q (q (w 0xb9245ac1230281 0x22e635b88b78c86 0x12da45dc649098d 0xb9225bc4bf0ca6) (w 0x22f609784bf8566 0x132245fc68909b9 0x15c426348c1825e 0x1382461c48b025e)) (q (w 0xf2426dc4db0cb6 0xeac25d44e18aee 0x35416448c58216 0x47445548c7863e) (w 0x232630588009157 0x1f5a465c60b10c5 0x12e2466c2f105da 0x1d3c39448cf8206)))) (q (q (q (w 0x2124279886691a3 0x13bc281884691a7 0x182c2d448d391a6 0x235e2fb85a891ab) (w 0x137a46cc3cf0b95 0x190435948db879e 0x1dd4175877891bb 0xe8c25a4775919a)) (q (w 0x233e33f88ce919b 0x1ada46fc3d109b5 0x40c3cf48e1869e 0xa9412948e38f2a) (w 0x9e413a82e2854b 0xe8e1d184b684f3 0x2002472c2b30595 0x2192336c6730cda))) (q (q (w 0x1cba473c8030206 0x90c208870f0e76 0x23ae15f82d891d3 0xf4400b48ed81ee) (w 0x90c377871091df 0x23c624a84b88e23 0x238c07d80fd0fe5 0x153433b84b891c7)) (q (w 0x100c217840491e7 0x1f3441d801691eb 0x13cc282886e9077 0x214427a884691ef) (w 0xe4c47748f791ee 0x7cc155823c91df 0x70c0e0880e91f3 0x75c0ec823891f7))))) (q (q (q (q (w 0x237e2ba88de91fb 0x1ada47fc1c302b9 0x192425449018d2e 0x1c3e38782429207) (w 0x241624f816d0a41 0x592483c8a9098d 0xaac11d490981f6 0xd3c174490b8bf2)) (q (w 0xe8e2a583a2921b 0x572487c3a90975 0x15c2034911810a 0xecc25d491388be) (w 0x245e1d784b4922b 0x1a4a48cc34f05c5 0x3e40b2491b8cde 0x247e1d485ae923b))) (q (q (w 0x101a490c6a50cd5 0x152448b492388f6 0x24961a682e2922f 0x1d02493c1a90b21) (w 0x234630e841111a2 0x2464494c64311c1 0x1b3c3c7492b8abe 0x24be1aa8376925b)) (q (w 0x1d2c37249318352 0x24d6001870b1267 0xcee196833b04a5 0x104400189330e55) (w 0x24de15982c69267 0xb8a49cc55f0989 0xcfc129493b8566 0xa1404f432f865e)))) (q (q (q (w 0x1bb637786ec867f 0x85a377c2bf0185 0x24fe02a893d83b2 0xe7a4a0c1a906ed) (w 0x104439386e30e3e 0x23ae07988ea873f 0x129a4a1c34f1275 0xb8a4a2c52d01c6)) (q (w 0x2526159894786c2 0x85a4a5c3990b5d 0x132a115c27f0456 0x253e2af894d8246) (w 0x5124a8c11d0289 0x1b9400149538222 0x19bc2d446e58dce 0x25560ef85ac8dcf))) (q (q (w 0x5124abc5670b21 0x444174495980ca 0x257624d892092b7 0x94a4afc0c50959) (w 0x37447249618426 0x24d649a824292c7 0x1dbc4b2c46b0b29 0x25a636c881a92cf)) (q (w 0x19aa4a5c1df1295 0x90a351c6a30582 0x191c171470b8e16 0x25b603583f092d7) (w 0x94a395c72b0821 0xcac129496f8652 0x1b3c44d49718672 0xa9c12949738d8e)))))) (q (q (q (q (q (w 0x25d629684ac854f 0xb2a4bbc60b0b55 0x37416549799206 0x68c08d88a292f7) (w 0x25fe30886ac92fb 0x1d6603580670eb1 0xba24c0c6110b55 0x6bc3cb49838236)) (q (w 0x190c35b49858376 0x262629584a4930f 0x262e1a781fd1305 0x1b8637186e10005) (w 0x2062371c98b12e5 0x1b8e371898b8db2 0x1b8a4c6c3611305 0x129a371c92d0d9e))) (q (q (w 0x26463d6898f8a5a 0x16424c9c1230991 0x46c17349958a5a 0x266608f8144932f) (w 0x8aa4cdc34d05d1 0x1840a3422b83b2 0x267e15982e6933b 0x21ca4d0c35506e5)) (q (w 0x192417349a38ac2 0xecc2d749a58992 0x26a608d8144934f 0x51a4d5c34d06ed) (w 0x250c4c549ad81b2 0x48c4d2498b83fa 0x26be2aa88be934b 0x12da4cdc11b1335)))) (q (q (q (w 0xea420349b18766 0x26d61d484b49367 0xbd44dbc6cf1001 0x20624ddc6e31373) (w 0x7f44b986d91256 0x1a4c27a86cf10e2 0x1b8c2e186831376 0x1e405345c38cda)) (q (w 0x140433886928cdb 0x24ae2a684b88dc7 0x25ca4ddc34d1275 0x170e36785c31316) (w 0x16424c5c0e30591 0xbe437149bd833a 0x26fe24a84dc8dc7 0xc46188830f0cd5))) (q (q (w 0x592336c08f0cd9 0x19cc34949c18112 0xcc44b749c385ea 0x27160fc82da92df) (w 0x16aa4e3c34d06e1 0x21fa4e4c5af086e 0x5124e5c5c30dae 0x125425d49cd8342)) (q (w 0x272e36389ca939f 0x274633884e90d25 0x1aea4c1c34f1305 0x16ea4e9c5bb0c7e) (w 0x172a4eac4c90c8a 0x275e34185dd0b3e 0x13624ecc57709b1 0x25ba4edc49b0aea))))) (q (q (q (q (w 0x23a24b7c3351122 0x16fa4eec6170c32 0x167c2e349df8c8a 0x278e023816293c3) (w 0x3fc0b2802905b5 0x279e2d284ba93cb 0x27a643885711135 0x27ae0b1802702bd)) (q (w 0x246a4f6c523096d 0xb524f7c6830bba 0x13944df49f181f6 0x9c01482d4937f) (w 0x17642ea884a93e7 0xa0c028821693eb 0xa0e02485ca842f 0xb5a4fbc1030975))) (q (q (w 0xb6a4fcc6510cce 0x27da4fdc6510cce 0x24a4fec67f092a 0x1bb4001443d887a) (w 0x27fe34385c68ddb 0x167c2ed868b0b95 0x280e03483f49403 0x22fa4e2c67d1389)) (q (w 0x1a543564a058af2 0x28262a184b8940f 0x12ea505c59f0b89 0xafc09c4a0d8056) (w 0xcfe026833e8273 0x18b210bc1d9042d 0xe4c1f1462d8c0a 0xf7e1c983de87c7)))) (q (q (q (w 0xed21eec39307b9 0x13b427043b58722 0x8660ec821889c3 0x7ea1f0c39307c1) (w 0x1a144e841fb83ae 0x27f627589fc93a3 0x229a107c1d1041d 0xe241d048a783ae)) (q (w 0xf1e1c583c68743 0x187230fc5fd0c3d 0x17fc2ce461d8bfa 0x7a60e781e88b3b) (w 0x247a0f5c1cf03d5 0x19d44c0491f8cf6 0x19b60df866c9303 0x27da4d3c67b134d))) (q (q (w 0x17f44ee49f78cfe 0x73e0e785b293bb 0xa2d9c6eb0005 0x1c1c12140038dd2) (w 0x1bae38482428dd3 0x1042121c70d0485 0x1ca420847078e4e 0x1c3639684108e13)) (q (w 0x1042393c72f0821 0x1cf42ce44118e62 0x1a6e3a8869a8b3b 0x1ba2394c74d0e7d) (w 0x1d3438346e98e9a 0x1bae3a786ea8e0f 0x1bf2384c74f0e11 0x1d2c39246fd8e96))))))) (q (q (q (q (q (q (w 0xe3a280028e4b 0x1c32121c7450485 0x1cec390470d8e8a 0x1cb639d87368e43) (w 0x1c9a2d9c73b0b65 0x1c7438047278e76 0x1be638e86f88e03 0x5a38dc71d0e35)) (q (w 0x106c00b471d906e 0xe561ca80168837 0x5a1c8c391002d 0xe1c00b472f906a) (w 0xe4e1c98016870f 0x5a1cbc397002d 0x108400b4415882a 0x1cc63ed80168843))) (q (q (w 0x5a39bc81f002d 0x201c00b473b9046 0x1cfe41f80168e7b 0x5a3a2c843002d) (w 0x20bc00b474b904e 0x1d3e3be80168e9b 0x5a3a8c82b002d 0x1d8400b477d8fde)) (q (w 0x5e3cd80168ec3 0x109200ac0150849 0x2c212479b8f7a 0x4600884248017) (w 0x1c72212c7cb0f35 0x1f24397471d8f96 0xe1e3dd83868e5f 0x16721cbc1dd072d)))) (q (q (q (w 0x1ec439841d583aa 0x1cc63df87368b3b 0x1cf239bc7c10e75 0x1f4439f473b8f6e) (w 0x1cfe3e987448e7b 0x1d323a2c7c30e95 0x1dcc3a7474b8f8e 0x1d3e3e287508e9b)) (q (w 0x1d823a8c7b30ef9 0x1e4c00b47578eae 0x1d8632382ca802f 0x24d23bec31f0f59) (w 0x26ca15bc2b7056a 0x1ef6240879b8bde 0x2c00880151075 0xeb420347c1911a))) (q (q (w 0xb923e5c5ef0902 0xd023edc34d025e 0xb6c2d582bd0c1e 0x7cc33e89fb05aa) (w 0xd8445e47ef8be2 0x207e15982c8900f 0x208e0f982bf05b5 0x1012413c31f06f1)) (q (w 0x2682415c4810bf2 0xefc372482f863e 0xefe26384cb0926 0xe4241ac2b30fb5) (w 0x12dc46788378932 0x210e18f889e907f 0x24ce247848d1265 0xb224d9c0d7028d))))) (q (q (q (q (w 0x81c49a49039206 0x45437242018402 0x24062ac8900926b 0x22e2507c55b0b21) (w 0xb92508c3610236 0x1292509c1150576 0x15642c84a158a4a 0x283a50cc525142f)) (q (w 0x44c0a04a0f8a4a 0x19241724a1b8196 0x287e08d8140943b 0xc9e19382430e31) (w 0x285a001c0030ded 0x10e404946f78a4e 0x288610285be942f 0x288e1b085670d71))) (q (q (w 0x289607b810b070d 0x2332513c3c91161 0x31c2d94a298a92 0x4400a873a9457) (w 0x190c1714a2d8016 0x28c610182e6945f 0x225400580110e7d 0x1ab429184a69467)) (q (w 0xd6e1ad86b6946b 0x24d251bc0591331 0x1ac0a24935823e 0x28ee08d82e49473) (w 0x192a51ec4e70971 0x1a2435f4a3f8572 0x231633f88c49483 0x290e13682710d69)))) (q (q (q (w 0x29161c683890949 0x291e13682710d71 0x9b41358a2f1485 0x29263748712945f) (w 0x1c1c399429b8536 0x1362236c46d0e67 0x16fa525c68b079e 0x9ac1744a4d8c8e)) (q (w 0x9b41714a4f84da 0xe00180ea94a3 0x51a020c0410b7d 0x16ea075c05f01b6) (w 0x29562238a538896 0x295e19a83330f59 0x1c52020c03f0081 0x31c29a4a598dca))) (q (q (w 0x1c3437287350196 0x1b4c40240c78e56 0x125451e4a5b907a 0x18042fe86b2947b) (w 0xd2434c86b694bb 0x1b04369881a94bf 0x2064365889a94c3 0x19fc4314a6194c2)) (q (w 0x29961e785c494c7 0x12f2533c6210bca 0x1ac1f94a69892a 0x164c22286b294d7) (w 0x2cc0014a6d8ac6 0x29c6019839094df 0xfd2539c06b028d 0x841124a7588d6)))))) (q (q (q (q (q (w 0x125427388da94ef 0x87e10f82e694f3 0x1cf2531c67914c5 0x1f444b74a7b8216) (w 0x18842e6496f866a 0x75c5384a7d8d12 0x29fe2aa84da94e3 0x20545164a818222)) (q (w 0x29fe1db8a7e945b 0x1dba541c7430c39 0xd441bb4a85855e 0x2a2634c86b4950f) (w 0x2a2e25d84350aa5 0x1872546c0150725 0xa4c38747498e92 0x443a24a8f851e))) (q (q (w 0x2a4643680150016 0x188427186650b89 0x1afa549c5e5079e 0x171410b8a958cbe) (w 0x1a2c3108a7d1526 0x3dc4874217879e 0x12542714a7d8cfe 0x2a5e52f88e89527)) (q (w 0xb9254cc6a10d59 0x81411249299252 0x85e2f282169537 0x292e27384951495) (w 0x2a762f283cf0809 0x2a7e239847b0f81 0x29c2550c5671135 0x15643934aa38022)))) (q (q (q (w 0x15643954aa58ac6 0x123450a45598ac6 0x225400a8a32942b 0x125427484b89467) (w 0x2aa630a86b8954f 0xb5a555c5230b21 0xb6a556c1db03ae 0xedc2714aaf8cc6)) (q (w 0x19942e54ab18222 0xf6c26f4ab389c6 0xf241e88a8c956b 0x2ade07b8392951b) (w 0x136a55cc4951189 0xd3c4944abb879e 0x1714143893c9253 0x12142024abd8b96))) (q (q (w 0xac1fe4abf80e2 0x3dc25d4ac1880a 0x2b1610282229587 0xe524adc95b09b5) (w 0x2440c34ac7893a 0x2b260338a74830f 0x11841f684470b25 0x2a1e1488a86888f)) (q (w 0x2082529c3bb14a5 0xd341724a45948a 0x29542c94acb8236 0x2926524829894ab) (w 0x2b361a5820b05c5 0x16cc49a820d05cd 0x16ea567c70f0e16 0x2954568c4450882))))) (q (q (q (q (w 0x2b4e2b2859294ab 0x299a56ac57b09b1 0x272c2e34a678d12 0x1a0634086af0b8a) (w 0x5ca4e5c45507bd 0x11ac2c940bd817a 0x2b660da899495af 0xda256dc0950159)) (q (w 0x12ea125c3670496 0x3fc0b243678ce2 0x1241ef436980fe 0xa0e023828295bb) (w 0xe5256fc67b0975 0x15842c84ae180ea 0x137422983de95c7 0x2b9e09788a495cb))) (q (q (w 0x1f763ee85d30fc1 0x1f860af804502c9 0x2ba632686590b5d 0x16aa575c4970979) (w 0x12f2576c60f03ee 0x198c33486ad0b4e 0x170c2e34aef85b2 0x167c2d545c38b8a)) (q (w 0x17742cf86e695e3 0x2bd624a84de95e7 0x13f457bc3a9096d 0x17742cf85c295f3) (w 0x125425a4afb8d06 0x17cc278869295fb 0x2c0608289c495ff 0x2bda4dac4f71369)))) (q (q (q (w 0x13944784b0389ee 0x142c28884a6960b 0x7440e982e28a23 0xe341c5899283a3) (w 0xe3406e84a883a7 0x1b4c41e4b078712 0x2c2e2cf866a9613 0x12e2586c34f1081)) (q (w 0x26ca587c4b50062 0x6bc0a049b3835e 0xa5c1bb4b1181ae 0x2c5606b89749627) (w 0x29c258bc1d31049 0x2c6616a82d9057e 0x6bc58dc0d50281 0x2c7e0dd8140963b))) (q (q (w 0x1642590c6cf1079 0x19ec25c4b23836a 0x15c47c87d8964b 0xfb41f785d10bb2) (w 0x233a1f7c3890716 0x19d441e48cf89f6 0x20944c9877a91f3 0x1a6a593c4e709fe)) (q (w 0xd3c1a282570486 0xdcc16383790696 0x20c43dc831f036a 0xdca207c2b3081e) (w 0x1ab418a86c1161a 0xe341c58b268d37 0x2c9e305869a961b 0x145c28f88f90352)))))))) (q (q (q (q (q (q (q (w 0xe2c460451f907a 0x1b4441448c1871a 0x201441e851f11f3 0xd3425f451f9612) (w 0x2cae26e8b298222 0x1712593c677164d 0x1a745934b2d8796 0xbc40f982d4965f)) (q (w 0x5f418c87989663 0x1bcc05480ad0dd6 0x28c3af80970106 0x1ee4205859308be) (w 0x96414680011062 0x654137809506e6 0x6a41a6837702ce 0x5f61848a3e8147))) (q (q (w 0xa5c04b86f30dd6 0x96413780a30fb2 0x102c1b98377032a 0x441887b9071a) (w 0x6a41a68167071e 0x25e360883c8003 0x20a400085671082 0xe340be40a3900a)) (q (w 0xacc325417d871e 0x20f2137c38f071a 0x1a2c532440b8da2 0xa5c0d2892e8de7) (w 0xe341c584c8947f 0xfc42ec87d89667 0x28e20580a2966b 0x2cde00a800b070d)))) (q (q (q (w 0x2cd2411c67d1045 0x71c0ad80570106 0xe2c1f7846b0ebe 0xfc21f7c2ed0712) (w 0xe241c58b358bb2 0x2cee34584de9673 0x58259ec26503f5 0x14b45224b3f8112)) (q (w 0x236e34588da948b 0x28861c7838b1441 0xb52051cb090145 0x2ce25a0c1f305d6) (w 0xaf40b94b3980d6 0x2d0e1e7840282e7 0x2d1633b854d0d59 0x2b25a3c6fd03d1))) (q (q (w 0x7cc1804b49838a 0xcf45a5c2d905ba 0x19e406080b90d1a 0x5bc1868b4a969b) (w 0x19e406080b90d1a 0x2c2441e80a3169a 0x167c48f40b98a3e 0x2d2e1598aca8183)) (q (w 0x1fb25a6c6771411 0x1dec05c8b4f9696 0x2e658488050146 0x2c3c27289931049) (w 0x2c5a587c38d0716 0x19dc2a18b0f092a 0x7c41804b0f870e 0x5cc5a8c2d905ba))))) (q (q (q (q (w 0x31406b8799067a 0x2c1c3f686790952 0x20843468389071a 0x1dec28f8b0f0ef6) (w 0xe1c41e8b090146 0x96419341738172 0xdcc517817d161f 0x21041a7817d86ee)) (q (w 0x1ee45838b150d82 0x20140dd83891062 0xacc5874b538ef6 0x192c1b98a2f0572) (w 0x1534593869506ee 0x20c43dc838d0f32 0x2d42593c34f071e 0xacc4634b51944a))) (q (q (w 0xc345a887ed118f 0x147c0ba8171061e 0x19dc3bd88050d1a 0x5cc4148b531042) (w 0x28c58480b9070e 0x2cbc42040b9907a 0x2e43cc8b270a9a 0x20a40dd8b531042)) (q (w 0x2c24402883d02e6 0x192a051c0a30ef6 0x2e61c7838d0d2a 0x28e05186cf1071) (w 0x5c626e845309bd 0x16420b9c1cb02bd 0xacc51d430f8376 0x12e421a84ba8a3f)))) (q (q (q (w 0x2a2e54584b89477 0x20f2458c3d51161 0x175c51040a38146 0x2c260d185909443) (w 0x147a593c2051375 0x150425b4b2f86c2 0x136402984dc96a7 0x2d561eb84da80a7)) (q (w 0x424a0c34d1281 0x137c26d844f0936 0x1a14278840511ea 0x7ea5abc04700a2) (w 0xbdc11d46138c26 0x7cc3ec4b5980e6 0x243e33d890e96b7 0x4451385671081))) (q (q (w 0x12e429185170b22 0x139c24a88331476 0x289c33f8b4e944f 0x9d45874a278376) (w 0x64415c837706e6 0x1ee44cd8acb069a 0x20845888b071062 0x20940518167144e)) (q (w 0x2c7c06281bb1182 0xae452440a38ef6 0xdcc1728a4f04b2 0x2ce4033834d06ee) (w 0x1ee40a280a3103a 0x6ec59088391062 0x19dc51440a38ef6 0x296a0c8c49509ce)))))) (q (q (q (q (q (w 0x28e3bd811b0146 0x24aa000c5670001 0x13ac13ac67701fa 0x4420492b892a) (w 0x5741c281608003 0x25c0008a5a870b 0x11cc20340018146 0x289e1558b588147)) (q (w 0x209424a84e70969 0x74e2c8852303a6 0x5f2000c00111f1 0x5f61a788310f72) (w 0x23e632b866100a5 0x28a61ed82151401 0x2092587c5d3105a 0x2c4608881351666))) (q (q (w 0xffa000c0011079 0xdca599c479074a 0x2d761a68b598342 0x2bda5afc31506e5) (w 0x28843ec4af78206 0x17bc2f8882d103a 0x12740614a218bb6 0x2d8609980ef057e)) (q (w 0x237e27088df0021 0x2cda5b1c4990971 0x2d5259bc8330022 0x1fc3e54b55826a) (w 0xf4459988de8f97 0x243a46fc075026a 0xe2c1f84b338932 0xd3c1b84b658712)))) (q (q (q (w 0x2da61e583fc96cf 0xb925b5c3a907f9 0xd3c1724b6d86c2 0x2dc60918b6f8566) (w 0x14a4a4c2051291 0x17a43494b738936 0x275c5ab8abc96eb 0x2dde24e88da96af)) (q (w 0x179c1e7868516ad 0x8144c64b578b3e 0x24604880ae96f3 0x5f45bdc6c11081) (w 0x20f41c481bb162a 0x296c583840b1052 0x20c43dc8a48960f 0xac45af8b508f73))) (q (q (w 0xdac09d834d1596 0x20a452d81bb1642 0x2c1c410867f0816 0x8845ad82dc9063) (w 0xddc5ae8145062a 0x30c088834d1336 0x28944188387057e 0x20a452d81bb0002)) (q (w 0x208424a867f0816 0x2c344874831960e 0x7cc3ec8b39103a 0x208424a8b211072) (w 0xf44201499b960e 0x288440e83a9161a 0x2c1c41087d91672 0x7cc4188b211072))))) (q (q (q (q (w 0x266c062814700ae 0x102c4148a5b0376 0x155447c85209337 0x16542c98b370a46) (w 0x23d4202845f08e6 0x2c341e885f900ee 0x125420588290002 0x8542df882c8a43)) (q (w 0x1d7c156823703fa 0x2c3c5b28ac900ae 0xe2c290881d1442 0x2c1c410838f0712) (w 0x296c0dd8b211072 0x266c418840b1052 0x19642aa80528a43 0x2c341d4891f03a6))) (q (q (w 0x1f6459c8a21103a 0x2c8441c899b0a42 0x102c4148a5b0376 0x2c1c41084950cfe) (w 0x296c5a78b171062 0x11cc2f78b6a83a7 0x28844aa45218792 0x12ec3f680c511ca)) (q (w 0x74c3bd84eb13fa 0x103c52d475f892a 0x103e205882904de 0xfbc2aa8b231009) (w 0x2d8420d8b1109b6 0x43dd840f0fda 0x2c8441c840b1052 0x209a1f7c1d30ef6)))) (q (q (q (w 0xa3452d87ed036a 0x11341c3863d16c2 0x28841f783d708aa 0x20743af83b30966) (w 0x20a4000860b0a42 0x1e6433b85230816 0x74c3bd84eb0a9a 0xf5e2a4853b166e)) (q (w 0xe341c5893916f5 0xdca1f7c40b1052 0xfbc412440f836a 0x40448a43d787ae) (w 0xf5e1eb883c87df 0x148c1eb84a51041 0x2bda1ebc389071a 0x6a41b9475f89fe))) (q (q (w 0x209e12b87b8900b 0x29120bec17d1081 0x20b620588290942 0x20c608184eb11e1) (w 0x1b0452d819702f9 0x1e64062833d030a 0x20c4410882d0952 0x41c4838d0586)) (q (w 0x20941eb81d30ef6 0x641e86751182 0xdc4135821d104d 0x1a6c1a78943037a) (w 0x1a6418a8a5b058e 0x9bc05c88410d5a 0x43f682b3012e 0x19d41eb840b1052))))))) (q (q (q (q (q (q (w 0x2bf2000c83d0c16 0x126c26e40978752 0x5f633285a88173 0x19942d78b3d0b51) (w 0x3c459941d38ca6 0xf5e03a816284df 0x1a6e081867f05b5 0x1dee015803102c1)) (q (w 0x16623ccc4170b01 0x66c41748218aaa 0x20b629186ac904f 0x19f40f980ef05b5) (w 0x23c62aa8994905f 0xb7247ac5d30b75 0x167c5334955867a 0x288645d82e69337))) (q (q (w 0x4400580150e6d 0x3fc39b4a2590be 0xf6c5634a4581de 0x292634584db09ba) (w 0x296e0f982bd05ad 0x132214ec29d0549 0x1a1c2e242a58916 0x172434583dc958f)) (q (w 0x1a2c53c4acb8b8e 0x188434385cc94f3 0xd641af88e895ef 0x2c1e01981fa95fb) (w 0x2a62586c33d0f2d 0x1bb2587c253065e 0x1d32588c0d101ca 0x1e2c0058011002a)))) (q (q (q (w 0x11c423c8010962f 0x48c45d82e49643 0x2c6e0cc8b1a9647 0x25a15bc2b70591) (w 0x126c56a40978cf6 0x69c2c94ad58d12 0x233259cc46b166f 0x28c40f448cd8a82)) (q (w 0x1c2c2d986fd0262 0xe642d64b3d8e1e 0x2b40c080a8969f 0x2d460cd83728303) (w 0x229255cc4e71571 0x7240564b5b8ac2 0x23742634b5d890e 0x19e42a1883091bb))) (q (q (w 0x2dee33482da96cb 0x2df624a84e7121d 0x7425bfc3a913f9 0x40c5a041d1869a) (w 0x29962cf8a649703 0x74636981d10f69 0xed23dac4f513dd 0x126453e49ef886e)) (q (w 0x6ae0d5814694fb 0xf725c1c4ff121d 0x19ec25e4b8588aa 0x68c5714b878752) (w 0x1a06310868095c7 0x5724e0c5031381 0x10ac29a4b898112 0x2e3622f85929717))))) (q (q (q (q (w 0x2dda340c5e30d01 0x15c1124b778266 0x2e4601983b4971f 0x28225c9c4f311b5) (w 0x282624a867709ca 0x7520e8c1d10f9d 0x19c455341d5871e 0x1f3e0818a44871f)) (q (w 0x9ba04bc4e7012d 0x19fc418426f89fe 0x29162798b769063 0x170a3dec4f70f79) (w 0x19ec4da45c38d06 0x140e28187ca936b 0x296a290c4e70a41 0xbc441747cb8cfa))) (q (q (w 0x296e0d28a86905f 0x20fa46fc4f311bd 0x6dc589483f8206 0x172432c85cc950f) (w 0x173615f882e8b93 0x20be292852b0821 0x34e0e880d31455 0x1f72515c0151545)) (q (w 0x16411247dd93ea 0x8141734aa3840e 0x208e07b8822954f 0x13225bbc4351721) (w 0x13261de8493022e 0x8e411e827f054d 0x2962153c1f30f96 0x1ee60e882990f72)))) (q (q (q (w 0x2966182830705c5 0x9b44b5c96b0b79 0x48c0a14b9584e2 0x2e6608b84c6972f) (w 0x2e6e09a81330e7d 0x2e760068005021d 0x138a55bc10b156d 0xb9a5cfc6890936)) (q (w 0x1bd40734ba18576 0x7aa5d1c1d10dc2 0x3bc0af4ba584ae 0x72c0b24ba78266) (w 0xa1c1194ba989f6 0x27ec2f889a6850f 0x2eae176810303e2 0x10841c885530979))) (q (q (w 0x159c4d14bad882a 0x1441c082329347 0xb6c0ed8669175a 0x19fc0a985cd03e6) (w 0xcd45d582ed0206 0xe0c0ad41538666 0x76c3348bad00e6 0x19fc2e681f305b6)) (q (w 0xcd45d582ed0206 0x40c5a081530666 0x15c41b0890682a7 0x8441194b41825e) (w 0x108c039829d04a6 0x19a415f8a8b175a 0xccc0f982db03b6 0x2e0419883350652)))))) (q (q (q (q (q (w 0x2eac17681030cfe 0x69c3aa415382a6 0x15426d429d833a 0x12426d432980a2) (w 0xf3c4ed4331808a 0x15ac26349db8d16 0x22dc35a456b823a 0x22b615a88ac916f)) (q (w 0x12f632886650979 0x2e062c9842b0b21 0x8024eec1d113b9 0x744370420183a2) (w 0x24ce0e889328dc3 0x1b92376c1d10dd9 0x7442d946e583a2 0x1c3e0e8870e8b67))) (q (q (w 0x1c2a388c1d10e21 0x744374470b83a2 0x1bae0e886ea8dd3 0xefa121c1d10485) (w 0x74454b43bf83a2 0x23a60e888e8952f 0xa6a547c1d1151d 0x744193429b83a2)) (q (w 0x31e0e880c6864f 0x29ba001c1d10005 0x74449a4a6f83a2 0x2b3e0e88ace926b) (w 0xada57ec1d115f9 0x74458842b783a2 0x7460e88b3c9623 0x21ba59ec35516b1)))) (q (q (q (w 0x1e0a5acc78d09d6 0x2d665ac84e90a02 0x83a5d5c6cf10c5 0x1cd2382c5b30e0a) (w 0x2e2e5c58bad8e1a 0xf60c9803d0329 0x21a20c9c5130b01 0x2992060c8470182)) (q (w 0x16cc3874a658bbe 0x18743728742975f 0x11b414a88e89763 0x2ed61aa88049767) (w 0x2ede429846b0ed9 0x18f25dccb110821 0x1bc25ddc26504ba 0x1bfa036c06d0dc2))) (q (q (w 0x1d3a378c1e90b66 0x21e400a800b0022 0x2efe3768410977b 0xdcc1bc8345151d) (w 0x25860ec89609783 0x2f0e52483df09b5 0xb1c16480210de1 0xda617683688de3)) (q (w 0x1a2c10a83db0b95 0x24462798910978b 0x18725e3c0b31745 0xc7c4c54bc984e2) (w 0x2f2e1cd8bbe9317 0xeac08084ff096d 0xacc09182e4979b 0x2f4615587e4979f))))) (q (q (q (q (w 0x10642d48b910b55 0x171a5c8c6070c06 0x17645e84bd383fa 0x2f5e06288e497ab) (w 0x1e2a5ecc5db0b8d 0x1a4032884f09fe 0x2c6433489f697b7 0x19fc08187e105b2)) (q (w 0x171c02a85c497bb 0x12ec53885a517bf 0xb6432e8669057e 0x19fc303860505aa) (w 0x181c3028bde97c3 0x2f8e07d878a97bf 0x24ea5f2c111097d 0x17545e84be7840a))) (q (q (w 0xea433d85a897a3 0x16525f4c6070c06 0x67c0a24beb8366 0x2fbe102822697db) (w 0x18ec2d581df1589 0x1f943038603051a 0x2f4636c888d17a2 0x22425f8c0dd0285)) (q (w 0x2bfa5e8cbd10cea 0x16aa57fc6850cde 0xaac5e84bf38c9a 0x2f442ee888297a3) (w 0x170c36d887897eb 0x220c303860517ea 0xedc2e445c397a2 0x2fd60918a208db7)))) (q (q (q (w 0x220a5a7c1df169d 0x1ea25fbcbd10bb6 0xed25fcc891168a 0x46c0a14bfb8062) (w 0x77c5f985c697fb 0x1ac113822903fa 0xa345ea82ab0fca 0x223430386030c0a)) (q (w 0x107c2118b170b86 0x18ec5e888830832 0xa945f4885e8b87 0x24f2152c3b70246) (w 0x19244c9488d97be 0xa942e24bd585ce 0x181430386f310da 0x2f7e5a08894854b))) (q (q (w 0x1bcc43682a50d0e 0x181c31d85c3109e 0x2c5c5e888830c0a 0xa9620c841f0846) (w 0x170e2d58b070b51 0x2c5e30386030492 0x2c5c326888d0b8d 0x220c161824d0556)) (q (w 0x2fdc302860717a2 0x2db60888b6c911b 0x15fa5f4c129098d 0x225434386bf0d9a) (w 0x107c30286091682 0xdf443684c10846 0x107e5e8888306fb 0x128433e85db1721))))))))) (q (q (q (q (q (q (q (q (w 0x107c1e7888d0ffa 0x2f822bfcbd11106 0x217c3e784eb0702 0x22343fe82ed0afe) (w 0x2f44441841f054a 0x107c1ed837c883f 0x24f21becbd11106 0x2f6c3b4441f80a2)) (q (w 0x56c0b08227038e 0x17443f28051008e 0x17140fe822d127a 0x181c12686050b9e) (w 0xdf45e88883051a 0x22343fe810305da 0x25bc16c457f854a 0x19fc081857f0cba))) (q (q (w 0x93444687fd05da 0x1ab4448457f854a 0xb6406284a70a46 0x1a2c436848b12de) (w 0x934304864d0cba 0x1ab25c8c2ed0c06 0x224436a86790aa2 0x180c21184190c12)) (q (w 0x22343fe80fb0afe 0xb521c0c381054a 0x77c1c0815b06fe 0x11c2e887e50446) (w 0x7f4116893d00a2 0xbb45c885cf0b8a 0x934302888d0ffa 0x220c152828d0c0e)))) (q (q (q (w 0x15fc42f837d17a2 0xa9602889e2845b 0x5821bec19b125d 0x24a21c0c13301e2) (w 0x24ba211c55f0246 0x110c5df45518342 0x22364c382e28aff 0x264a4f1cbe30f51)) (q (w 0x2fe250ec123143a 0x180c3048315063e 0xc5c18e87109723 0x2f6e042840497a3) (w 0x24625f0c1bb06ed 0x22425f1c205149a 0x24c25f9c8790da2 0x2fcc1168815051a))) (q (q (w 0x2f6e2798bda97ef 0x21e45fcc28d1281 0x20545fb88950d92 0x6d44f1422d845a) (w 0x2fde10282e293c7 0x29361028a4d05c5 0x8a25ffc5551119 0x2b740ae4c0180d6)) (q (w 0x6ec4f14add89be 0x300e162837893c7 0x154a602c34f0d71 0xd9e25a836701fa) (w 0x2422603c0fd02bd 0x1bc0b14909837e 0x27b61cc89ec9813 0x302e06c80c9159d))))) (q (q (q (q (w 0x2054606c6d31121 0x304615c82e2981f 0x1c8e37687230741 0x11ba609c5b3151d) (w 0x10b42ca446f8e66 0x2cf2399c46707ea 0x164429186ad062a 0x180c30486750ace)) (q (w 0x303c0dd86c1112a 0x224436888790f16 0x21e633b8a3c8f17 0xfd251ec3491511) (w 0x80c3724c0f80d6 0x1a2c5324c158e16 0x305e33a86ac94cb 0x45e08b81210dd9))) (q (q (w 0x16c260cc52b0b29 0x306e30386030cea 0x48c01d803917a9 0x83c3758702983b) (w 0xd4c1a4870e983f 0x308e15889c49843 0x309601780311835 0x26c2613c3b51835)) (q (w 0x7f417449b1820e 0x18fe31f85bc9853 0x2c5a615c44511d1 0x22ec3ed4b178cea) (w 0x2d6a45dc561025e 0x22ec5f94b5b825e 0x30b43658814985b 0x2d1c3854bdf97be)))) (q (q (q (w 0x30be4028bf2985b 0x30ba618c10102c1 0xb1a617c815069a 0x8761b8893b043a) (w 0x173a619c19d1329 0x1a2435f888309ae 0x2db41738895040a 0x18143048111083e)) (q (w 0x107e3f28607049a 0x217a5b6cc0d185d 0x30be2c887a90a5a 0x2f6259fc4f3167d) (w 0x7f410288830d16 0x2f7c43686070c0a 0x3ec4f18c2e8c0f 0x278e5f9878b0206))) (q (q (w 0x265412c828f064d 0x1f945f985fb06ee 0x6f44888768985f 0x30d65f9878b032e) (w 0x30ba303c6070fc9 0x2fcc3038a590352 0x249a303c34d16da 0x181c42f88310a46)) (q (w 0x2fcc5ef886d0f16 0x278c59846078ffa 0x1ff43038b6d062a 0x122451a46078f16) (w 0x1ff630186090ca6 0x1e2c5c98b271105 0x309445387fd184e 0x1e2c20c8249018a)))))) (q (q (q (q (q (w 0x305a124c7e510be 0x182461a85910a46 0xc545ef886d0c06 0x1f965f98b6d1122) (w 0x220c35c890113b9 0x119c36085db112a 0x148c2c8858d06da 0x182458b86750d5a)) (q (w 0x2fcc18a88330c06 0x224418b831d0586 0x1f92301c60716da 0xc545ef886d0492) (w 0x2e4418f87a91122 0x180c427860716da 0xd94159841e8493 0x21b4128824d0492))) (q (q (w 0x92640a860717be 0x7f40ef85f9046d 0x8b41a6893b11ca 0x8b63c58073102a) (w 0xed447281df1835 0x3e4076871d045a 0x22443c58419018a 0x20545c8831f0f52)) (q (w 0x296c23288e8845b 0x2e040df85250ed2 0x30d40ae85910b26 0x20cc2fd84f30112) (w 0x23a220ccbf30f16 0xddc292846104d6 0x17ec2c885931702 0x24ec0d48bf31066)))) (q (q (q (w 0x8b420c884f069a 0xc5c18e8bdf10da 0x2e4442f831f0f52 0x20543038bf316da) (w 0x20543038b290492 0x92622f83fe845b 0x247a116cc0d0459 0x70460344198bde)) (q (w 0x11960de8b12883f 0x17ee4c586491289 0x21b430286091481 0xd94116855517be) (w 0x9441268567112a 0x2e22116cbf3045a 0x19d42d5424d89e6 0x8b6606822c84a3))) (q (q (w 0x23921b2c0e50dc9 0x1584263460383be 0x181e0d088b48c0b 0x14ca287c50f0c95) (w 0x30a304c70d0e6a 0x1034299470d81e6 0x1c7619a8b0c8a67 0x172a39ac6d110fd)) (q (w 0xd3c35a47698cae 0x2fbc5d282248f17 0x1cd444d47a9840a 0x8945d282268fcb) (w 0xc9412187188ffb 0xff238cc2590487 0x1cf240ac5e50902 0x2aa42e4483380ea))))) (q (q (q (q (w 0x1e3c3628790909f 0x21b600d8a7690bf 0x220e00d80210451 0x224630085ff0c95) (w 0x10421adc69906b5 0x1ae435b84490d2e 0x229e0f288e4912b 0x73a4f1c5ef07f9)) (q (w 0x1ada0e7c2b303c2 0x88a51ac699060a 0x167c5634a4184b2 0x16b252dc5db0c42) (w 0x1c2a53bc60b0bde 0x14ca554c34706a2 0x39445345338812 0x2b1e369880e914f))) (q (q (w 0x1b5443f4b0d8da2 0x167c3108bd8962f 0x1b443fb4b298d0e 0x2e262ed85a896db) (w 0x2e464018b290ff1 0x221a3f2c6c10fc9 0x2e4e0fe82051652 0x7ea5d2c6cd1031)) (q (w 0x167c5c44bd98c22 0x1fe446486751713 0x94e116825297bf 0x25c2197c22d065d) (w 0x8b419d4971845a 0x2e116800a8677 0x52008c22d0021 0x8b45464015845a)))) (q (q (q (w 0x237e11688de951b 0x2c825abc22d16ad 0x8b45874b21845a 0xa9e11682a6961f) (w 0x2582515c22d1455 0x2c3a8422d845a 0x2fce1a5870e92c3 0x2c603c0150e79)) (q (w 0x2c8623c84711642 0x303623c84711465 0x2c00a80110e95 0x5400889608e97) (w 0x7bc30785aa92c3 0x2c0088c06982f 0xc5c18e870e980f 0x27060e189c09837))) (q (q (w 0x264a612c315113d 0x1b2443e448b8916 0x309e2b086c11327 0x1eb2617c6c110f9) (w 0xd1c4744c358d82 0x226c2b08734868f 0x15c1244735984e 0x2b9a124c1470b26)) (q (w 0x14fc51647358e6a 0x540088016984f 0x20c0ae4c378016 0x3cc082874c9873) (w 0x7243aa40f38ee2 0x14b43d741058386 0x2f2e1ce8bca8e9b 0x30ee06580db0dd9))))))) (q (q (q (q (q (q (w 0x1cd21cfc389073d 0x1b4440c47359682 0x1ae261fc6dd187b 0x3ec4e04c4193ba) (w 0xe9e1d383fe9383 0x2602216c42d0c11 0x157c452460983de 0x310e31285c6914b)) (q (w 0x16aa0dec1bd12c9 0x27c24b2c60b0be2 0x1b0444c49f1867a 0x27e44c08252988b) (w 0x8f413f833b0f96 0x7cc04485f70472 0x1f4039873c8f97 0x3ec4b882d49303))) (q (q (w 0x2dd63418b74988f 0x16bc2d5803113dd 0x196432e82db13df 0x312e363889a9893) (w 0x52452c1231149 0x1faa626c5390a8e 0x21ea19bc795066e 0x1b0444b4c4f8da2)) (q (w 0x1c12629c89918a3 0x7d41da4c558072 0x18341d285ac98af 0x1a062cf868098b3) (w 0x240a62dc6150b91 0xe42df4903804a 0x9fc10c4c5d87e2 0x317e11e82390433)))) (q (q (q (w 0x2aa248dc5f51235 0x1b945544b47968e 0x75c0ec82349553 0xf141e18bbe98c3) (w 0xf161db8c5a8787 0x7a2304c65f0c11 0x2efe16482cb063a 0x316e254842d094d)) (q (w 0xb325f9c34517e5 0x96c1214c63803a 0x274e4ee89d298cb 0x309a633c647177d) (w 0x75c4b2454f8a9e 0x73e0f281ce984f 0x2af2501c46b1405 0x6e44ac4b85970a))) (q (q (w 0x2f2e1c48bca92b3 0x1722634c51312c1 0x2f642d74c6b8c46 0x16ba5ecc6750b52) (w 0x172a636c3ad03f2 0x19d44bb405180a2 0x18ae31585c692ef 0x2b9e26089a315cd)) (q (w 0x31aa637c3cb0b91 0x8b43154c6b8796 0x1f2a315c68704a6 0x1f5c3db87790eea) (w 0x18843118a328f97 0x2cb63118b2c98e3 0x16aa639c1ad0f45 0x1ab212ec5c304ba))))) (q (q (q (q (w 0xf1229fc69f0a7e 0x176c57843c583fa 0x31d62d98c1a95e3 0x23a202cc0590289) (w 0xe742d94c77856a 0x31ee1da8bd898f3 0x56a63ec2b31315 0xb450b4c7f837e)) (q (w 0x276e27689da942f 0x31625cfc57b173d 0x17946354c598bde 0xe06275838098d7) (w 0x25924e0c2f11381 0x77461349658cea 0x31b633e8c6c984f 0x24ca596c5e51659))) (q (q (w 0x12442b5438d871a 0x24ce0008ba28ad7 0x2aca5d1c5d517dd 0x45e34ab38d16) (w 0xa9e47e82a6978f 0x31221c4c3890859 0xe2c1e1442d8c9a 0x23f61058b948787)) (q (w 0x23aa1c5c38b1129 0x2bba44ac679067a 0x42416a86790a9a 0x19d46134aef867a) (w 0xe2e52e838a972b 0x2fbe0db8067028d 0x1ab237dc6fb177d 0x17bc46a4bbf8cbe)))) (q (q (q (w 0x11e4238800a91ab 0x11e60f282ca88e3 0x309e0da81bb0ee1 0xa3c1498a35064d) (w 0x31260dd8be106e6 0x1e4e3b980d70f25 0x1ae2640c07902b9 0x157c49c888d078a)) (q (w 0xfdc21783b49273 0x2bc413085c287ef 0x1b045734c838b3e 0x1b4446186c110fe) (w 0x32160728c7495cf 0x7743e9862113fd 0x2c1cb49ff83b2 0x2be2643c011002a))) (q (q (w 0x1b9c5ec86a9005e 0x23ca373c3a9123e 0x12da479c0f50932 0x2be61d989a7005e) (w 0x247a644c317151d 0x77c645c59f0bbe 0x14ec2a48c36991b 0x148c5714c378a9a)) (q (w 0x167c0fa89a6991f 0x324e243875a9923 0x325618c83210e1d 0x325e18d83230e1d) (w 0x287264cc2b50591 0x48c45b86150db6 0x200a36dc1231852 0x124c3824c9b8d82)))))) (q (q (q (q (q (w 0x124c44886ea993b 0xc1410787050e06 0x9cc00e8c1d04b6 0x2f3c1738b97103e) (w 0x48c00082b311ca 0xf161e288dc841f 0x1d42375c94f1442 0x1b14401470381ea)) (q (w 0x239410f820e9123 0x224210fc1230566 0x87c30387eb1682 0x327210fc5b5172e) (w 0x2c8c51084c706be 0xde2448c1230002 0x2c8e18e82cd04ae 0x1bae2af81230dd5))) (q (q (w 0x87c3bb88350ef1 0x157c4548938843f 0x327602184ca9273 0xe4210fc6d3043d) (w 0xebc2128011002a 0x6ec1b94c9f8766 0xefc2248a829943 0x12da541c4cb11ba)) (q (w 0x10a41f84ca3993e 0x1660908058994b 0x2374263827b1151 0x1b4440741219506) (w 0x7460f081d09507 0x48c5108c9d1121 0x300e60182289123 0x74600082b303a1)))) (q (q (q (w 0x31a64ecb410fc9 0x164c5c0803b0882 0x22ac2b58ae3028a 0x21044d1811d0346) (w 0x2d0436084c11126 0x31e64e821f01b2 0x326a10fc54912c1 0x87a063cb41018e)) (q (w 0x1244263421f8a76 0x1b8437a80e8898f 0x4b41df40e98002 0x124c5f4412d8dca) (w 0x1ddc403879095c7 0x7fc49d4be9818e 0x1f6c3bc4c9d86be 0x31c3bb82b30d8a))) (q (q (w 0x4043a740c797d2 0x11440084be981e2 0x4c45184451885e 0x28c6403887e8263) (w 0x16ca3a4c7110e91 0x28c2066c0cd01be 0x33464b40df8da2 0x28c633a8af0819b)) (q (w 0xea42f7817d121d 0x12d20bec6770c16 0x325e33b853b092e 0x329e2b0812f0995) (w 0x32a61598205132d 0x320a553c2b3154d 0x1312641c60b0bb6 0x48c4ac44c58c8a))))) (q (q (q (q (w 0x32ae23984048c8b 0x32b629d85491779 0x2692657c2051349 0xe524d2c205077a) (w 0x1c644414cb1884a 0x32545e0471981d2 0x119c29785949107 0x32ce14783769783)) (q (w 0x1c9c441c8830696 0xd840978906996b 0xd4e1a98cb2920f 0x1e5a659c19d0f5d) (w 0xa8c1294cb7833a 0x1dc40d987529973 0xcde38e83368ea7 0x1c7627f8085080d))) (q (q (w 0x32ee1d484ff0969 0x4b2556caad0f65 0x14d2093c3bf024e 0x17c08b412d975a) (w 0xefe52e8892822f 0x2976190829306f1 0x18725d6c6d30fad 0x1c7230ec6b304f6)) (q (w 0x241c530471d8752 0x68c3c849078ac2 0x5e40bb881e997b 0x5e61b186b882ef) (w 0x101a093c1270e55 0xea427f80890bee 0x330632f85ce997f 0x1bb23e5c7cb0fd5)))) (q (q (q (w 0x1002661c0d90192 0x247a662c5f70752 0x22ec4834cc78bee 0x33263698808920f) (w 0x1de2665c6d31021 0x174c4044ccd8da6 0x174c42a4ccf9022 0x174c3f84cd19112)) (q (w 0x174c3bf4cd38ff2 0x318c0a34cd58f0e 0x181e062860698c7 0x74a66bc3bd12d9) (w 0x181c5814cd98202 0x101c02483fc8c0f 0x3376473879099b7 0x2a5a8c31f16a1))) (q (q (w 0xfc266fc47308f6 0x124c5cc4ce18046 0x241e48387e48927 0x2e664ea82e10b81) (w 0x132a483cb41120d 0x48c50e89d50d62 0x338e36888748d63 0xdca672c1990289)) (q (w 0x1b6a673c3490632 0x26742d94ce9869e 0x10dc356499d81a6 0x3a605980e8886f) (w 0x205a675c19914e5 0x1c4a676c6cf0da6 0x23a2374c2990dd2 0x68c53943498692)))))))) (q (q (q (q (q (q (q (w 0x17f42ea85bc8e27 0x188c5054cef8bfe 0x33c632984d89417 0x12d2679c5dd0b89) (w 0x17f447a4cf5993e 0x36437248f58bfe 0x33e60d4889c99ef 0xc2a60ac1ff1829)) (q (w 0x1b5c43e416982d2 0x12dc66c84b48617 0x218c3de885299b3 0x110c2624cfb90fa) (w 0x24fc2e244c595a2 0x241c406493f8b8e 0x51455883f295a3 0x33f603281aa9563))) (q (q (w 0x33fe0ed81dd0cd5 0x1d7244ec89d1035 0x1f0a680c1a1033e 0x11541454d03920e) (w 0x16ac13185c28517 0x2f605e81849a0b 0x2052032c06517d9 0x2c3a58391151a)) (q (w 0x1d2e2768011002a 0x28965488ae71449 0x13642e7c6650b9d 0x441ef4a918d16) (w 0x19346784bed889a 0x341e09b84da99e3 0x136c26f85190b01 0x51400d81408a33)))) (q (q (q (w 0x1a0c2cf8cf29a13 0x296c02a8b2899e7 0x327c2a084b49a17 0x7e44fd89a69a1b) (w 0x3446148846c9a1f 0x2c1633f81091609 0x2eba527ca4f06ed 0x34240a282b90072)) (q (w 0x284c52782e505d2 0x197433484d88073 0x345644f873a9a27 0x1cec68bc31519f1) (w 0x346e18f8bb49a33 0x8a268ec5dd0b5d 0x228268fc29700d2 0x172a2b4c4910ad2))) (q (q (w 0x1a2c1e781d903ba 0x15ec4b041d98f86 0x241c3fa45cb8afa 0x348e29c84249a43) (w 0x1f42630c2ab18c1 0x81448c4d258d9e 0x34943e64d278566 0x28c63058a308f9b)) (q (w 0x349624a867719fd 0x34a63e881d71461 0x1f1a691c5471a45 0x1a746924d2b9a52) (w 0x34b61a788b69a4b 0x1f420ecc5df03b1 0x1a246924d2f920e 0x24ac42180169a4b))))) (q (q (q (q (w 0x4c00487370fa2 0x4c39d8745001e 0xd02698c00f0012 0x34643e285430a8a) (w 0x1f3c33f883105ba 0x91c39b8d310f66 0x1d1412781d703b6 0x91e00780090026)) (q (w 0x5a127c5d517c5 0x3c004873b113e 0x1f423e7c3150026 0x76c16e87cf067a) (w 0x1f1268cc7b303ae 0x91c3e886c3131e 0x1a2434e8cff0912 0x4c00b87d10e8a))) (q (q (w 0x223234ec00f0012 0x8141a7824f14fe 0x93c34e873e849f 0x1f3c55681570296) (w 0x2439d87451a56 0x3ec0628013001e 0x2468a414b8f66 0x2ab418a8013001e)) (q (w 0x5c0a587b105e2 0x4c00787b301f6 0x5e3d9867d0012 0x34bc00b867d1a31) (w 0x5e3b987cd0f66 0x52e2bd857d0849 0x1cec6958b270b39 0x93e009800f0012)))) (q (q (q (w 0x75c2e98c590f7d 0xe2c48089d28b3b 0x1f4c3e2834f154a 0x1f243dd86c10da2) (w 0x1f4460d8711084e 0x1f2440f8317063a 0xe2e159859d159a 0x306c2d9820d1375)) (q (w 0x30b22cec7c90f76 0x1c5414c469d8f92 0xdcc10686e5034a 0x95c34e83451276) (w 0x24dc127821b0f76 0xe2c06880e50b3a 0x1cec69582b3159a 0x1f346978017048e))) (q (q (w 0x4c00780090ee6 0x344072859d138e 0x1cec6958acd0716 0x1f3469782b3048e) (w 0x4c00780090ee6 0x13cc1ef424f802e 0x3c21280b9173e 0xbf214cc14b0d12)) (q (w 0x30e2126c15f049a 0x2f9c17287b10222 0x1d5c277881f018a 0x65c0d481a50f8a) (w 0x1d14695834d06e6 0x1dcc69782b30e76 0x5c009800f0012 0x2f9c5ca87b08717)))))) (q (q (q (q (q (w 0x1cec69587d1069e 0x5c00780090026 0xd9606883648b3b 0x83445f8489094e) (w 0xd3425f893b0222 0x20bc2ce873f0296 0x1c4438587bb087e 0x1f4436887c5159a)) (q (w 0xc741598d2b048e 0x93c1c583170f92 0x5c3b98d2f0e8a 0x3c00480130e76) (w 0xa642ce87d28297 0x16d41a684bf0222 0x1d141278d2b002e 0x24009873b1a5e))) (q (q (w 0x23a2127c773001e 0x6a4507859508ce 0x1f2438887bb105e 0x10fc0a584f30e62) (w 0x1b443e28acd049e 0xe2c18b831d0fa2 0x1d1412380170566 0x4c39d8d2b1a5e)) (q (w 0x5e3b9800f0012 0x3440a5c48f094d 0x7740eb8418848f 0xa66365873e849f) (w 0xe2e2c6818d0b29 0x2400b83610531 0x318214cc00f0026 0x2f9c3d882f70be2)))) (q (q (q (w 0xa6600b87730532 0x1ecc19a86791559 0xa643d982ed0fa2 0x272214cc0170ee6) (w 0x28e220cc1dd03ae 0xd64544459d8346 0x1e4c4aa87b28d3b 0x75c0ed80c501ba)) (q (w 0x19e43d941db8276 0x12da0edc0dd03b6 0x151458246c38a8a 0x32c06d85b28e23) (w 0x1c560358bf08197 0x12d22c0c58109c5 0x179c55e47578cfe 0x1e4e6478b868ee7))) (q (q (w 0xd9a3b9c6830ee5 0x1b0a1b3c6710a02 0x2d0444c46c389f6 0x1eee33f8aea8f63) (w 0x194432f8435086d 0x1efe08084ba886f 0x14c09983ef072d 0x194432c84eb09ba)) (q (w 0x3940f443ef8cca 0xc5c15a82c70592 0x198c35382d88ca3 0x1ac4a847c98cf2) (w 0x1f3e1ea8a0a8f9b 0x16a24a8c3a903a5 0x243a4aac5ed0c1a 0x25cc44c495192a2))))) (q (q (q (q (w 0x15762ae84ca938f 0x23924e4c1f50e7d 0x11409b49d381aa 0x303427083ff016e) (w 0x233429b8a8d1466 0x11627384950fa6 0x17642cf8bc50fd1 0x4de42a85d119a2)) (q (w 0x176409b89c90fd1 0x2a040a0413790aa 0x3372124c1af0492 0x2df406281df11ca) (w 0xf4412444e190ca 0x42407b87af0e7e 0x11443f8bd71006 0x19ec0ef84e10276))) (q (q (w 0x31404b83a909ce 0x1164328b7d005e 0x1ebc0228ceb10a9 0x21940f981090fd2) (w 0x23944014249818a 0x3140ef87910492 0x92447288e68493 0x226a124c1df018a)) (q (w 0x92427584e1969a 0x2222473c865092a 0x7f410283b71402 0x1fa42ec822507e2) (w 0x57c0ae82f700ae 0x71c4b388549393 0xe640ef89c9032e 0xcc5cd84b90a46)))) (q (q (q (w 0x19ec24a84eb0976 0x23f4474496790aa 0xc64190855b06ee 0x222466887af069a) (w 0x1dbc52481bf113a 0x110c23584670aaa 0x5740cb85950b22 0x148c42088930fa6)) (q (w 0x12ec0198b9b0972 0x215433d849509d6 0x11412489671036 0x239c43f89c710ca) (w 0x11642898a2a8887 0x117c1db863d09b6 0x8a41fa83f1051a 0x28ec25c81df0fd2))) (q (q (w 0x2e6c2d3839913ce 0x125427584bb0066 0x11412488550cf6 0x2276221805710ca) (w 0x22740418a750edd 0x125427584bb0732 0x11412488550cf6 0x15c473887f10ca)) (q (w 0x114c64f44438886 0x227652484df0a26 0x2e6c2218cd10d16 0x13ac25d84b90066) (w 0x19ec24a89c70fa6 0x110e124804510ca 0x227634584951139 0x19ac28a87cf193d))))))) (q (q (q (q (q (q (w 0x4dc345889d017e 0x19ec24a87d319a2 0x1362473c5a10066 0x259e34585c508b2) (w 0x7cc37280c91005 0x119c2ad87e90e56 0x16542c8806b00b6 0x224c0a081451a12)) (q (w 0x12e429188551082 0x12540d18111008a 0x1e44432867b0492 0x1ac3f449c98886) (w 0x664401814503e6 0x77c2a287af13a6 0x16524e9c67b0972 0x68c29189c908c2))) (q (q (w 0x12e408889d310fe 0x92424a804510aa 0x110c3c888650cf6 0x1ac15687e89393) (w 0xedc22a83f10c7a 0x164422f855509b6 0x327c3d781af0b2a 0x1dbc291853b0a9a)) (q (w 0x1b7a4e9c3991592 0x136a53ac63d150a 0x1632540c45508b2 0x2a253fc3ed14fe) (w 0xa245e180930662 0x14f428982450546 0x29d45408a2b0c5a 0x1dbc4e98a7f08be)))) (q (q (q (w 0x215434685831592 0xe6451d84430f22 0x279c47385230b4e 0x272444e89c7008a) (w 0x125425d84b90066 0x1f4c432867b0492 0x914270887e848b 0x9161248865092a)) (q (w 0x200a270c06b1535 0x8943f481f3126e 0x6ec650814505c2 0x195c3568a61062a) (w 0x77c1f883b709c6 0x12c42d383990cf6 0x1e4412284e510fe 0x125402288550886))) (q (q (w 0x138a170c89b10ca 0x327c04e829f0516 0x7f429f8b0f0cae 0xb9c3d78b450686) (w 0x4fc06a8315097e 0x1f4c15988e5126e 0x7bc401867b092a 0xb8403587e903e6)) (q (w 0x12c42d381df1136 0x21fc1cc8ac90ede 0x110c3c8824509ca 0xa2e432804510aa) (w 0xac416782c71005 0x77c18a86a70cd6 0x18f45dd8cb8853f 0x1a7c64f8459089e))))) (q (q (q (q (w 0x1f4c14f86ad0d42 0x169c2d0867b092a 0x91426988650962 0x2b243b7828b1136) (w 0x110c3c8804510aa 0x21941cc84e510fe 0xb044ae428b848a 0x28042e2822d18e2)) (q (w 0x198c061422d8d16 0xf54515890502da 0x3543d7822d09a2 0x7cc0f7880311ca) (w 0x334409b85d90fd2 0x16841d784b10516 0x215433d849503be 0x110c3c88249008a))) (q (q (w 0xa2e4328245138e 0x28cc06a853d0f5d 0x8b440183d511ca 0x1fa4132860d03e6) (w 0x4dc2ec859f1712 0x215433d81df19a2 0x8b602d8998826f 0x51214fc60b1135)) (q (w 0x33da167c05b007e 0x1d0c16788e50192 0x16fc2dd82770c3e 0x155452984e3076e) (w 0x7cc40181a30b22 0x148c24a81df1082 0x1ac0ef8a9a859f 0x2e2444482cf0fd2)))) (q (q (q (w 0xa7c2d486590b36 0x19ec1458a69026e 0x92412284e510fe 0x11442a8865138e) (w 0x32f209bc4430f22 0x914272887f0886 0x17c43f4428b90ca 0x1a2c44485d109c2)) (q (w 0x1e44022885503be 0x1c8a14fc1370886 0xfc40a280230166 0xedc0358a731546) (w 0x15542f884e30fd2 0x21042ca859108ce 0x11442a849503be 0x139443f84430f22))) (q (q (w 0x29a429185d1048a 0x219433d81370b4a 0x222414f828b0492 0x28e209bc1370bb6) (w 0x215409b81a30222 0x914272887f008a 0x116221879110ca 0x200c28f834d14c1)) (q (w 0x1e4402287e903e6 0x14455e40458886 0x4de0d1814480a3 0x91634583d513b1) (w 0x2b0a124c2f1167d 0x132a145c4990cfe 0x1c4200418d831a 0x220a14fc48507a6)))))) (q (q (q (q (q (w 0x98c50b40d381a6 0xb3e4d1859084c7 0x21cc170c9071135 0x10a41d04045808a) (w 0x110e44f87ae8743 0x19d45188c571711 0x13462ba80b88963 0x134e337859f1a39)) (q (w 0x20522d0c4f51385 0xeac3df45bb879e 0x18b629e84b88b7f 0xc7c3d782751135) (w 0x1a9e07e86c284eb 0x19fc24c80f70971 0x175c4ef84cc8d87 0x4bc2b887e7040a))) (q (q (w 0xac41b44cd877a 0x1a9c3f081650972 0x2c4a2b8c1c30a8a 0x4cc26f4723834a) (w 0x104c20e85528f7f 0x17ce2f98b6a8fa7 0x205654683c90015 0x144c227843112c1)) (q (w 0x239e1d78b52906f 0x572482c53712c1 0xa2404f499981f2 0x4d409987508513) (w 0x272655584b8938f 0x4324e9c3551005 0x31453949d9800a 0x171c02a822a93bf)))) (q (q (q (w 0x1834634422b8b8a 0x2ba42d6805302e2 0x3c44e381fb0ea2 0x13ac25d8cd90202) (w 0x1a9a50bc4950cf6 0x23344824a2b8752 0x125433d80970a42 0x34344b048cd89ca)) (q (w 0x2dc25c49058cf6 0x1d44482853709a2 0x19ec3ea8bc51922 0x1764345859f048a) (w 0x139446687f119a6 0x19aa466c5d1092a 0x2dc05d84dd0a36 0x227405f866a816f))) (q (q (w 0x2dc25c84bb0a2a 0x167c345867b092a 0x2fe34587ce8177 0x327c335c60d1711) (w 0x2ec05f89610f9f 0x1f545e28c910ea2 0x1fc466985d90b3e 0x227633d85d10f66)) (q (w 0x292c1e7883707f9 0x25c2918594906f 0x258429e87950366 0x117c242847b0eb6) (w 0x51a0d9c0970a42 0x21c3bb875b0372 0x6cc2038cbf00ae 0x1f541d48b7d018a))))) (q (q (q (q (w 0x25c41b87f90baa 0x6ce2e8889d0752 0x20de27589a90eed 0x1fc441b83eb0b25) (w 0x20021f5c1b309ce 0x68c1f5483797be 0x6cc27587770ace 0x18ae351862a87d7)) (q (w 0x305c31583eb1005 0x1f545e28c910ea2 0x1764345859f0cf6 0x6cc27387f119a6) (w 0x6ce2e884950f66 0x6ce0d988cd0fed 0x29ca003c0070175 0x159c45c43eb835e))) (q (q (w 0x1fdc351c11b06c2 0x1a2c315880309ca 0x2f146488751092a 0x167c33d85db182e) (w 0x327c41b462b8f66 0x2fc2da862b0176 0x176c5e28c910ea2 0x12ea315c7b30b3e)) (q (w 0x13ac07880bb193e 0x1dda44ec67b092a 0x32443a8889d0c56 0x2fc2cf87b3178a) (w 0x23242e1462b8bb6 0x18ac2ed859f0cf6 0xd6c52388e8919b 0x159c22387330452)))) (q (q (q (w 0x1ac27287f70346 0x77c3f88509000e 0x2bc41cc83a9193e 0x233412a860f0b52) (w 0x6cc3d987fb0fda 0x176c05f859f0cf6 0xfc2003c62b0faa 0xedc03582251296)) (q (w 0x299c52d81fd0fe2 0x167c2da88031722 0x16d441b47338bb6 0x95c517870a906f) (w 0x89c112869d0e4a 0x11040fe8615078e 0xfc46078a010b8a 0x1fc401a83db00d6))) (q (q (w 0xe641d983a90ea2 0x16d426087fb106e 0x1c2ed859f0d16 0x19ec31587d50e66) (w 0x2ad421040078366 0xecc64f89c7113a 0x1cce34584950f66 0x19ec5c4860f142d)) (q (w 0x13ac39948378bb6 0x18ac0038777106e 0x22fa003c5db017e 0x2f8c3f545cb8b96) (w 0x1a43ad80a5038e 0x97410281df044a 0xedc0278d050b56 0x2f0c26d83ef0662)))))))))) (q (q (q (q (q (w 0x1fe433d81b30f66 0x200c46487d5000e 0x13ac1d989c70b96 0xea43f88495075e) (w 0xc544d087ea809f 0x67440086ad0da6 0x1fdc25084b911c6 0x13c2ba851b0a26)) (q (w 0x271c2e588031192 0xecc33d849509d6 0x277a027cc9f075e 0x144c3fb84b90346) (w 0x1ff2052c4950aea 0x4440a1820510da 0xedc39584db0dfa 0x303c1f8844108ce))) (q (q (w 0x1fe40d987fb0fda 0x1fc40358399000e 0x324c2cc425d8752 0x3145398197036e) (w 0x14dc36e84b90fd6 0x1254052825d0fee 0x327c28487d50cf6 0xea43f8804f0eee)) (q (w 0x1b94102886c814b 0x6cc3f687130166 0xf0439581a3028a 0x303c1f8844108ce) (w 0x1fb405284e50fee 0x1c3fc81b30ff6 0x1ac64f85090732 0x1fc43ea804f0eee)))) (q (q (q (w 0x2dcc1ef404f8752 0x25b43bb40a595aa 0x172c26c89c7076e 0x1a241cc81b3092a) (w 0x138c088813684bb 0x1fdc03583f1076e 0x97427584e50eee 0x125440186890afa)) (q (w 0xebc1d983990366 0x4de3ea83a90fe2 0xb9c43682bb0005 0x50c0a281af040a) (w 0x1fe2001c7ed0222 0x13ac3bb800716f2 0x97602781370faa 0x68c53980c51391))) (q (q (w 0x12542aa85770fee 0xf0400184da8a37 0x6cc25083f1076e 0x2432001c06b0732) (w 0xedc26d8111040a 0x1fdc36e87eb07e2 0x6cc035851b0006 0xe6400387f90cf6)) (q (w 0x4dc3ea83a90fe2 0x136a09bc25d009e 0x170c5dd844f17da 0x5c454086590b56) (w 0x4dc3bb89c71192 0x1254027841d04ba 0xebc1d980070cf6 0x8bc1c0404f8752))))) (q (q (q (q (w 0x19ec2d5863d0462 0x2d5422687511192 0x136c1f7804f1502 0x13e1d989c709d6) (w 0x1ab409bc1b516bd 0x87c34f87950fee 0x200433d892b0da2 0x13ac2e58803069e)) (q (w 0x271c64f8495075e 0x1b4c400422f8766 0x232411787eb0463 0xa340da8376845f) (w 0x1b4c31e87950fd6 0xd8440088c91256 0x13c2bb844f0fee 0x172c401822f1502))) (q (q (w 0xecc24a84eb138e 0x159c602404f875e 0x11dc31e8615045f 0x200c564875b055a) (w 0xe6436887f70d82 0x13c1d487f10eee 0xa2212ec1b30be2 0x16c372428988b6)) (q (w 0x13ac26c43ef80c2 0x7d4663445b892a 0x182c25887d489b3 0x12c63f88cd30bb2) (w 0x146e52d8d0b07b9 0x22322e1c60f1711 0x1cce3ea862b840a 0x19843a8c62f0d59)))) (q (q (w 0x1d6e32986650de6 0x348404b8521043d 0x1b044e983768ffb 0x1b440d487f6906f) (w 0x23362b38994913b 0x291c5d98445045d 0x1fb452f8b810b26 0x286441b83e50ff6)) (w 0x1fdc44e86c11006 0x159c3fe87f30da2 0x1b443fb86c11006 0xffb)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,20280743991125949540850651782458419102657745854489),(3,8523364153083766448180),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,12886237208),(28,262463238002880236610539167766),(30,423372451980984327),(32,468430992672219143),(34,139649050722388),(39,574469165850421017364510220340),(40,74357498236005667501834391),(41,9076798002144061571207),(44,391835709717291015),(50,22541666271249),(54,178283314408939000453610389508),(72,62871706577752443885592712),(75,120960709206217),(81,8560262141533687939208),(82,5172623584951930333818784113606856),(91,4990076945549871644891738849583251),(92,9076798003793396162710),(93,571994494808431418821982707844),(94,544759510679549847462586015892),(95,127558852731087),(96,70125593703468927250251848),(99,1139537711398584407),(101,14942245541958624911366),(102,262463237855265752723526688774),(105,2150098845718820081017596265275398),(111,1144053400016183349),(116,25388475337674377253666820),(117,382828510462550021),(121,6678405983748827086872),(130,1013398437112283152),(139,123615875086324775648419849),(144,314467601055266502029913276420),(147,2150168177918503742550628840783876),(150,262471399174598936929398964252),(152,47832111587335),(155,851233660249554973),(156,963869838073323654),(165,50583239294995),(169,8265100717857529208985),(180,4501284810151336230941),(184,9076770979996205965462),(185,68010047216058627024666772),(187,51130847731741),(188,69826371108911),(190,1139529467276370068),(192,62870636581021727692275848),(195,66498484090639526938181777),(198,391851654716334102),(200,1139528917520589001),(201,1144037465621504206),(213,130618134431408136),(217,7933059317379904643124),(222,436899746289295377),(231,2576128482901506729126833940480006),(232,2150150837085292667578302660231172),(233,8560239617486827618436),(234,27381252195),(236,127007083225174),(237,1139500321626857493),(244,1315075283132653572),(245,1315079681447600132),(253,810742502202318980),(256,2150190453584585897409895756611588),(263,3763527633344072458260),(267,9408879931166014644392),(268,126455716831366),(270,2398355985748044693545),(271,9335047913926496256052),(277,74357719601440902302081201),(278,40134322102279),(279,69826371133505),(280,12953485364),(289,32038895677780574146494492),(290,8523409190731657134287),(291,50583239565331),(292,64987179210648400935698580),(293,17047224511),(294,41210449402181753320339205006214480020),(295,14295834787),(296,1139540463667921060),(297,102266259734690),(302,344404971911110869854210471137944887894068),(305,108312969576589),(311,117111478493331),(314,5152266893807543788071336395907125),(316,3355828239),(321,9076843046387410083975),(323,72240106916522971331068040),(324,16040190086),(325,972894630655205523),(332,10939588632),(333,32038895664264827462058000),(334,85771571437601),(335,8560329692229227651207),(338,7969822193993922060423),(339,70124634342182055505436808),(347,2150098844208105591415719610859524),(359,1144031959606591520),(362,846777897163456660),(367,6936804533563372576901),(368,17046683735),(389,16913473632),(391,436900847075991577),(392,9076897086833086128283),(403,32038784983802034472189980),(404,999917878961823879),(407,1139514621251829917),(408,999917878961578119),(411,1139514613868953628),(413,1139514621721690274),(415,13825794191),(419,2150158270771006118245676999884844),(420,21103644591356310488466182758950354988),(425,571992889958408224),(429,8523595835),(434,14647097636781151133702),(435,5111783781967674704429161278636185),(436,65289410719601851297374341),(446,69823350833181),(448,7933059319581075726472),(450,7969862718693315870856),(451,80273342496835),(452,32040076413534073967386652),(453,53332488618047),(454,32039670540121858879045636),(455,1121517267924459668),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,124804368744580),(463,32039854985043498058162180),(464,1459212464192790532),(465,7969952819276588228756),(467,65289669028073076425818245),(474,954875284611965060),(479,17046528094),(481,262474421489161483201370275844),(482,574473998380395573308752715798),(483,12027736550504854511622),(491,65289410679057909309161607),(494,963883583378350214),(495,1035941177416278150),(496,1035945575462789254),(497,1035945575865442438),(501,3578997135614385790996),(503,14647043593583743614985),(507,954878033323925636),(517,1843267),(519,436884902144081949),(520,15053020595190753755202),(522,923326993851793540),(524,134155989524643),(525,932334193106534532),(527,65289853441461269392728214),(528,986377388634980484),(529,572010484829003801),(530,119860593524899),(534,74659729605326637284892836),(539,1139535514053419196),(542,1067447680156934276),(545,1144000075715321916),(547,3837359659931050475552),(552,1076480171736342663),(557,9076798001594171441305),(562,436884902143926289),(566,262470492148165809933201719312),(567,262472305868950137102397882384),(568,1013429776953188485),(572,238718270792957957),(581,47834460635161),(585,51682885181459),(600,626461740474014395408354975796),(603,990910679573102740),(606,1022438075987951764),(607,4161183766),(610,3837386685927398170694),(611,51683154124822),(612,463918595274121235),(614,9297915687712913547337),(616,9076811514592278274198),(617,136904701411492),(620,1017930627264356485),(621,999917878962077846),(624,3837386678228132069401),(641,123708548259973),(647,441403896880578610),(648,52232909922324),(652,628947897159993720095716720790),(653,1148544912935469256),(655,4161183769),(656,118211795869897),(665,1567305453124837404),(671,9335151509363181977757),(679,9335047910077265846336),(680,69823350833177),(684,119688342092277903713206338),(686,436896997912920086),(692,572013783632502857),(693,6107619353),(696,4949465081598539405483612038176916),(703,2150170653798360943369593620054020),(704,5152341173534742342002605775437974),(718,436889298781020182),(720,9187586561773468557465),(726,129757942939812),(729,1823994134176776196),(733,8523409190731657060548),(735,73752444949314405024342149),(737,134155922342061),(740,1071984270166769830),(741,631414709962848949953109344308),(742,99517144965267),(743,9076870067984168173734),(761,9187451443338817380550),(765,436895897461628957),(769,11073396756),(770,53332153090070),(771,68010194880092550667444249),(772,1139548710004695209),(777,8744680027829260558468),(782,110621398517228527652814911),(783,1648386740299874350),(789,572013783833624617),(790,73752555643291296035217556),(799,554003234286264358),(802,436896995362414609),(808,88254721071126875306557480),(821,134155922415812),(822,7674552683927042113669),(832,17114800359),(845,7859141737249454194841),(846,8523726907),(849,8523620377),(851,1013427027301343385),(856,4685941425714160517145),(865,990910679572979859),(877,8560329651539981877273),(880,1751936540138848260),(881,9187586561773334241433),(882,1787965337157812228),(883,626472924070980610593578713256),(884,32038674262801896899411984),(885,8560329651540653170713),(886,1842008532686258180),(887,7748447747163028619411),(888,163426221028544491710826299398),(889,8781695141208057897161),(891,572010485097168925),(892,3350811),(893,117268202818066882914058244),(894,3252517),(896,3350821),(897,64381941429492603098791988),(898,252559716987521837668862312452),(899,14352044320389790793794),(900,14499618272979467206722),(901,1783483730447679532),(902,63475284052849770200481939),(903,1819512527466643500),(904,1013428127954018461),(905,436889298781020180),(906,3136275284443231625238),(908,9683608100413065772274975696241335942510660435974),(909,3350845),(910,8560248631284561289361),(912,3318085),(913,35738288988177),(914,3252551),(915,14942340130748496445506),(916,3187055),(917,14610298737421724516418),(918,3318109),(919,80273342496875),(920,900800198816596040),(921,54407860560680863104745524),(922,712789),(923,954843394345042004),(925,864771401797632064),(926,138548264091780),(927,1143994578694602878),(930,963850593599782998),(932,33551602663459632861003820),(933,557138912068617926376649146470),(934,9371648620262064889941),(935,1008886589873487968),(936,9335178535360335151292),(937,5756068777312087449624),(939,8117540287063797563573),(940,756683907134595081),(941,626467786099326739774585774268),(943,990909029500231833),(944,54429382639636),(948,9261310487124506099878),(953,75264155684696749931561094),(954,833265441161150488),(957,7969880750134456926341),(958,1134992872366907445),(965,69827176546369),(969,64383048432294857036980249),(972,1144037465621381325),(973,972894631460675720),(980,88255422218534613013299204),(984,139654620708951),(986,1121523315238174873),(988,1176501089039917271056484411686916),(989,8117553797861740028052),(990,123709353959560),(991,74356907868128918665109651),(992,1117012568181407864),(996,1139548706783535252),(997,76471974546469242857127960),(998,391853302507372569),(999,9003051559345247076557),(1001,1135030266232430748),(1005,5839003698),(1006,1035937876733272169),(1008,7969822190145161560199),(1010,16979574880),(1015,76169411014207791055470740),(1022,1139521218723455028),(1026,53330676531260),(1027,8523538485),(1034,8043748802220925706402),(1039,4026966036),(1040,8302025743848535490655),(1041,959367887847760019),(1043,69823350874141),(1045,8302007721203017785480),(1046,9335178535360133562461),(1047,123314344747336099095494722),(1048,990910129817165977),(1049,9298064320797154025604),(1050,5839003701),(1053,1116972980930379896),(1055,544758907138954726934582444164),(1057,4362510365),(1063,70126220825214540153864254),(1071,106113073659928),(1078,468396903785209861),(1084,9335043411426850447508),(1089,14905446628854698606621),(1094,69825297104934),(1096,38387158331941709458644996),(1098,1139511872942481555),(1103,4362567709),(1104,463922444504809545),(1105,382835107532316694),(1106,572010484829167641),(1107,46732801286149),(1108,69825297276990),(1109,53332152991769),(1110,382838957635182617),(1111,46733271146521),(1112,9408879927867479834831),(1113,468430990793293846),(1114,47830903496724),(1115,69826370846742),(1116,69825297104918),(1117,6510272577),(1118,5838979125),(1119,9408839395470833500310),(1120,712771),(1121,8523538517),(1122,7969952822025367494789),(1123,35737684910105),(1124,15906275380),(1125,15906537556),(1126,572010484694515741),(1127,8302025742199402438809),(1128,274854729019115366590001463342),(1129,977365238222078024),(1130,1139544861311574212),(1131,9003074081740625051817),(1132,74357498236005668642955430),(1133,8523368657784919367830),(1134,572017632124526614),(1135,1013428127148482695),(1136,69827176415297),(1137,689132662241525788),(1138,3557064724),(1139,1013428677710028948),(1140,262470492037476332793191841836),(1141,9002857885867424587923),(1142,9002970478057333629075),(1143,7933005284632488460420),(1144,1004356048922083357),(1145,1139529467276009619),(1146,544994385696727110),(1147,977365239832690760),(1148,1130525566757953671),(1149,725165861937872960),(1150,57181517258799),(1151,68010047053911997807755400),(1152,69825498669118),(1153,3136216737647807332357),(1154,557138912105542943020330418228),(1155,2072663),(1156,65288783476246955034812552),(1157,7416460413525734768776),(1159,972894631594893460),(1160,64987179116064012466552977),(1161,8560262138234816569353),(1162,9002984002601855647877),(1163,9335151498367663227085),(1164,69823350849574),(1165,1121531561642492073),(1166,65288783381671362859958405),(1167,1044959372659728548),(1168,74357940935341590908985522),(1169,8560262140434176311432),(1170,4362485798),(1171,53332622934081),(1172,69825297129494),(1173,1139528917520195737),(1174,16711352344),(1175,69823350833184),(1176,69825498456112),(1177,15717068780756244143063044),(1178,1787965337627713540),(1179,4026966052),(1180,8560329651540653170750),(1181,4161183782),(1182,95668787273862),(1183,74357719601440902301991080),(1184,6510092336),(1185,69823350874150),(1186,436895898602479645),(1187,8523235366),(1188,69825901010985),(1190,51682885550105),(1191,572010484829044761),(1192,574469468081893935421320233092),(1193,83015275585544),(1194,1121530462802124996),(1195,69825498677280),(1196,436871705521209361),(1197,8191327264457340993574),(1198,74357940935341591244529842),(1199,81919790981188),(1200,981897982156111924),(1201,46732801245209),(1202,139103388901540),(1203,574474002033400409435856822470),(1204,139654687866944),(1205,495453140528119846),(1207,106115557138606),(1208,851279847053607069),(1209,2039934),(1210,436895897662758932),(1211,139103792021668),(1212,382843355278901268),(1213,382835108740366361),(1214,53332018634777),(1215,9335178535359059820717),(1216,1135000025098764425),(1217,69823350751257),(1218,864776896871931929),(1219,69825297104947),(1220,436895898602676292),(1221,382841706011574301),(1222,8523137049),(1223,436895898602283028),(1224,9297861628023502684180),(1225,17114824800),(1226,436900846605959197),(1227,3355754521),(1228,65287897924442826694787205),(1229,140203236450505),(1230,1002753497152480338513062150150),(1231,3557081110),(1232,69823350931488),(1233,139652338819167),(1234,463918595274252313),(1235,1044959372659425413),(1236,2147688456),(1237,4362469408),(1238,238708374114467845),(1239,9408812373322977427551),(1240,990910679572783237),(1241,436895895045480456),(1242,1013430876733325513),(1243,16711581748),(1244,136901614051380),(1245,4362510374),(1246,53332622934045),(1247,9076811516241478590614),(1248,8301940156211544694937),(1249,9187586561773535666329),(1250,828761849185075333),(1251,7932910683750807928884),(1253,1076486768202145926),(1254,35735805804552),(1255,9002984003701568995476),(1256,1121523864994226360),(1258,4058752127208035762198),(1259,136904701427878),(1260,6641530511650192507015),(1261,1040455223679312073),(1262,314470321470415540720478142508),(1264,1108016365787996326),(1265,972891882211819716),(1266,604180027954741832651149353093),(1267,73753072152125359902728340),(1268,139654889914463),(1269,7969822190145161576581),(1270,972894627433259077),(1271,73753035303672658330419349),(1272,9334881263145278742681),(1273,846777897163235461),(1274,1035937873579024425),(1275,7969952822025031950489),(1276,1022420481855627428),(1277,1022418282630906004),(1278,968391031027835033),(1279,127558852305022),(1280,127008023036070),(1281,3837359656632179826705),(1282,9408852906269715611798),(1283,9335151509363249086587),(1284,1139534415213011092),(1285,1108013067185807558),(1286,73752444949314401467441285),(1287,53332421550112),(1288,8523595801),(1289,4160954387),(1290,53332421550148),(1292,572010485097603104),(1293,46731391868947),(1294,47833453936665),(1295,2147688468),(1296,51682885287958),(1297,8523726945),(1298,9335034403677772824780),(1299,8560158537849188327559),(1300,127008022798471),(1301,1013427027636887705),(1302,981897982156210240),(1303,8523227183),(1304,16980435108),(1306,69825297096763),(1307,22542136057863),(1308,328785314934104086),(1309,9002984002601856114836),(1310,69826370871355),(1311,69823350775825),(1312,3837197511650619736100),(1313,69827176046639),(1314,1040449724912705683),(1315,69825296998447),(1316,69823657410009289765077124),(1317,1040453574143418569),(1318,468430990793490473),(1319,292768063793922070),(1320,27491079413798),(1322,3837386691975785865248),(1323,106115557138460),(1324,4094124070),(1325,17114652870),(1326,292758717542432797),(1327,69825297129531),(1328,1032256),(1329,16443154516),(1330,130857387614409),(1331,1148544913740849353),(1332,9003002018100078477460),(1333,3837283095438648746009),(1334,572024229395554336),(1335,207993875794555024665588318212),(1336,108312969494662),(1337,328785314934104084),(1339,139101711401124),(1340,1040449725718405270),(1341,9298118379386046660742),(1342,972894630990749843),(1344,1076479072627450006),(1345,139101106602048),(1347,292768063391211537),(1349,5111771402567281864138860839272596),(1351,14905446628855839596585),(1352,71939609662750368669941926),(1353,9076798001594171441302),(1354,9408947493957323702462),(1355,21103644601263457654040081686669410348),(1356,9335151509363249086651),(1358,8523368657784785150088),(1359,1117012568382709880),(1360,139654888955999),(1362,122408425186410819356295234),(1363,56628405936150),(1364,262463238002884740209226858500),(1365,121502545199136),(1367,9261364504478491115668),(1368,40878264097695863098152565067800059912),(1369,70126220933327874010955926),(1371,7859209291242790887558),(1372,968391031363379333),(1373,8523395679932774949014),(1374,74357498236005667501834374),(1375,8560262138234951311495),(1376,8560262142083443769477),(1378,468430989316923428),(1379,139103254085696),(1381,589329584920792348176835461254),(1382,56629211316271),(1383,17614360195764927892965315670062546948),(1384,139102583783488),(1385,53331683303456),(1386,1148538315999994054),(1387,436900845800652817),(1388,436900846606229533),(1389,7674638256168252801039),(1390,334876068736615116461166612390952561721492),(1391,972894631594852500),(1392,63778253305456582278062212),(1393,6308945939),(1394,4990042280206309504225034221305990),(1395,16979255381),(1396,135805256892580),(1398,1099005867595309229),(1399,1139527816062607517),(1400,134156258173092),(1401,136905037242564),(1402,9076770979996407218326),(1403,1148545463832068262),(1404,8560307184677793996933),(1405,136905171460193),(1406,314468809833471633322033012780),(1407,136903627710648),(1408,828761849185149061),(1409,1013430876733251732),(1411,887308094182588581),(1412,53332622934041),(1413,9224480056519031406770),(1414,16979329088),(1415,626471413061253001856599474333),(1416,15089819494550180372486),(1417,292768063391268881),(1418,436895897662758937),(1419,1144053406526062688),(1420,73751743860435318383739014),(1421,29139004497942),(1422,436878302859436054),(1423,436884899660742676),(1424,1135030815786934473),(1425,292763115857379348),(1426,990910679573217428),(1427,56629211340841),(1428,17114652838),(1429,74357129233564152390754357),(1430,1108012517094449353),(1431,8523259929),(1432,846776247090618516),(1433,972894630990479507),(1434,4464440867097980248072),(1435,53332622835729),(1436,53332622778385),(1437,8523368657784919343254),(1438,69823350931481),(1440,1040471),(1441,70126220906306276448305288),(1442,9335178530960543547549),(1443,32038932580268223836233732),(1444,62871263855893024783581320),(1445,4362510361),(1446,9335065929974743187604),(1447,129757941899301),(1448,35738289086493),(1450,8191327264457945718919),(1451,1121523315238314152),(1452,977398225181523992),(1453,6510272597),(1454,8301827550826086908040),(1455,103908211408928),(1456,968373436022988947),(1457,9003002018649833898131),(1458,9335065929424987136153),(1459,69823350931504),(1460,70126220906302428560302276),(1462,139100301295668),(1463,69823350874134),(1464,572004985794371609),(1466,9187577554024525136041),(1467,995412079304810661),(1468,69825900912665),(1469,9002961468658854166676),(1470,118211795820692),(1471,968391031363379353),(1472,53332622811168),(1473,959382182840967316),(1474,4990064567963310287404148496597126),(1475,990909030104375444),(1476,134156258173124),(1477,2150165702038314504837535380291612),(1478,114905475432480),(1479,617050326306177060),(1481,140204644311079),(1483,47830433693704),(1484,4058752127208035762239),(1485,9371914347487110922366),(1486,954862087519248519),(1488,2550317075),(1489,544992182982221832),(1490,140204645818432),(1491,65289927187903518518485139),(1492,68009936535594184767340680),(1493,16711843924),(1494,139099495727144),(1495,262463237744553761983627837444),(1496,274853519207743932435632537604),(1497,144294679032498808326202026140991415001134),(1498,69825498456124),(1499,1135017066924613713),(1500,2150158272886700134584118252052486),(1502,1008926177124515936),(1503,9335151509363719110844),(1504,436891499951816733),(1507,15717068780757343856017412),(1508,1648378493358686257),(1509,262470492295739760873408970758),(1510,990909029500002437),(1511,47832916992025),(1512,15089914069593136472110),(1513,9076870068535266394151),(1514,391851653038546966),(1515,9999654948),(1516,76473118397796776538341508),(1517,70125630574459423940616337),(1518,65289853418943272866545817),(1519,1139518469944688692),(1520,436884902143983641),(1521,4685941425713019625513),(1522,10133946421),(1523,56629010014249),(1524,8265100695865148883040),(1525,436899746758762513),(1527,328798508603834385),(1528,382835107062530056),(1529,1819512527936544812),(1530,51682885287961),(1531,56629009989673),(1532,11879063617),(1533,954875284611965077),(1534,1677885448),(1535,122604069830694),(1536,3837251556495415607321),(1537,257511175171498902040569094152),(1538,69826371108929),(1539,138553096519884),(1540,65288783381669163635449991),(1541,17614360195764928003663795611616092181),(1543,3837283095438514528281),(1544,4161232934),(1545,2150098845719447346883892655210500),(1546,262463237744544753136515039236),(1548,436895898468458528),(1549,14905446628856040955950),(1550,47830433603591),(1551,262474118076930293647676858374),(1552,14905541226988472623148),(1553,828761847171686451),(1554,12684107805),(1555,702645111263600673),(1556,11207688214),(1557,2251609936497483573855380341899308),(1559,17114595424),(1560,65289853400911829846261893),(1561,53332622876701),(1562,17114038300),(1563,1139532216055480348),(1565,15089819494548301324294),(1566,15101067328),(1567,1843264),(1568,2576121063724932449364843182899244),(1569,9076843046387410395302),(1570,139104864944248),(1571,55617266207344130883035289),(1572,21103644608692306335893573955815178265),(1573,16913473662),(1574,1013431426018943123),(1575,139104864895072),(1576,17114792056),(1577,16644030584),(1578,252559716987521837668862337028),(1580,13758963876),(1581,2150173129678587115110931150110740),(1582,31435871780652443064893447),(1583,70126183868677649702387846),(1585,2213847997219260760069),(1586,32038895677780574146437148),(1587,88255237579957639766507524),(1589,127007486189734),(1590,1044959371854258309),(1591,8781695141206782714022),(1593,8264843959344669401113),(1594,2150098845719558045365482201071620),(1595,2150158270771006118239079124811820),(1596,122406875511274444941312006),(1597,5132024102214232180264296217116804),(1598,46733606690845),(1599,55616380669045303128760456),(1600,65287897906426778783719557),(1601,9335151506612389576872),(1602,17613995112394178188941906138840055814),(1603,124809201172684),(1604,122105418783588687511167017),(1605,127007888842916),(1606,127007888842789),(1609,1013424827203485712),(1610,14905446628856040898589),(1611,1139531116745236676),(1612,32989308690452),(1613,139100301541428),(1614,69822545518633),(1615,119861063303365),(1616,436884902144081945),(1617,8117549295912521154708),(1618,3837287601237500936200),(1619,6510272582),(1620,56628405936153),(1621,8560262141533687955592),(1622,9335061429123894853728),(1623,463918595072925721),(1624,65894242622850078675615876),(1625,1144000075715584033),(1626,2150158270771006118245675523375133),(1627,864776896872185889),(1629,9003002017000365564057),(1632,9261373541367915528358),(1633,15089733919008555704326),(1634,7859249834636969582728),(1636,139101643276352),(1637,139103656788032),(1638,139098421985304),(1639,8486403099393105141824),(1640,9371981927318366920809),(1642,8486403077402872586264),(1643,31435871731112847029379097),(1644,4949482413968126031509614492975257),(1645,8560262142083443753095),(1647,119860794826885),(1648,3837251568588701106181),(1649,139103656788064),(1650,15944596504584),(1651,571992890763640861),(1652,8560329651539981901849),(1654,16979525696),(1655,544994385696464934),(1656,1103503968993730758),(1657,136905171460294),(1658,73752592545788292178264270),(1660,6510092348),(1661,1134981879331192904),(1662,184663529318678545),(1664,105562780213273),(1665,16980295843),(1667,67103352950434543460040838),(1668,17593863946245),(1669,17114652807),(1671,8560248618089079537797),(1672,17614096561584327188257083269163917359),(1673,999917878962077875),(1675,12684369985),(1677,572010483352510493),(1679,3837251565841264443409),(1680,139102583685172),(1681,1013431426018992285),(1682,1148557007630540963),(1683,572013781887393833),(1684,1892515),(1686,69826370871318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2579598,get4 s2579598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2579598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ff441bc6d30fd5 0x22762b389bc8ffb 0x1fc570490d9006 0x1e6620987989297) (w 0x7ac1ce80210951 0x25b652f8c4083d7 0x2fa4c4c39b1311 0x187435b40bf8bb6)) (q (w 0x1ade22483ec8c3b 0x27262b184610b19 0x20da4e9c3db1675 0x2e1a12ec8c904ba) (w 0x331241bc49901ea 0x1dda4efc077079a 0x1ff44004a178d46 0x2002529c7f11467))) (q (q (w 0x4045064a75969a 0x1e542e5890c941b 0x1254400892b0a92 0xfc22e5c52309d6) (w 0xabc057490d876e 0x19dc48a4a7f838e 0x40427584951002 0x148c4de4915938e)) (q (w 0x327c25d84b511c6 0x1a240b884a10cf6 0x15ec2aa8a050fee 0x245424a84eb117e) (w 0x1fe42f8873291c7 0x172c25a8007009e 0x19dc48a84eb092a 0x238c40183611002)))) (q (q (q (w 0x245a027c80116da 0x3f447f45cb8cee 0x159c5b688008e67 0x13e4718803009e) (w 0x1ffa471c68b09b9 0x1c0a027c04f136e 0x159c4934703820e 0x13c584877691ff)) (q (w 0x258248ac5230aaa 0x24543fb85770a82 0x245624a8b250a26 0x1f54400825d043d) (w 0xea43fc87f10006 0x1ffc0278777000e 0x2c9448a87f7136e 0x159c5844003892a))) (q (q (w 0x12540018ade800f 0x285a001c49514ea 0x9763fb821f809e 0x105c2098495120a) (w 0x245600689d8920b 0x245e2ba857712c1 0x504027811b0eed 0x3143bb8199124f)) (q (w 0x249a4b0c003009e 0x13c3bb8599032e 0x19c64949278a8a 0xe64493845f07ea) (w 0x294c029864d096a 0x25843ca85450e06 0x241410f87f7122e 0x1ffc0d98003018a))))) (q (q (q (q (w 0x13c3bb8495136e 0x13e12c83768007 0xe00184e504b9 0x19e1f983a107e1) (w 0x29a20d9c67b14d1 0xe210fc67b0766 0x32845f0825d84b2 0x1c0e0018c9a8743)) (q (w 0x11923bbc46115a5 0x6fc0494905869e 0xed2049c0a9015a 0x1e3a016c02d0872) (w 0x1312054c7e705f2 0xa541ba44398882 0x23921bac96d0642 0x13164d680d9003a))) (q (q (w 0x245e3c180d50f41 0x218c493c6d110b1 0x1eb4515878e92c3 0x2584483885310fa) (w 0x46455449618e6a 0x514149896d8226 0x26b60d0837306f2 0x2bb224fc49f1241)) (q (w 0x1ac59a49218cfa 0x7e41d885b0937b 0x6943b245b18cfa 0x276664f85a8938f) (w 0x1fd63f987350fe9 0x24524ecc67b13b1 0x125c25d84b50a7a 0x276430984d2940b)))) (q (q (q (w 0x184e2ee859f193e 0x285e07881010835 0x170e33d83a90b85 0xe4c1c885e50805) (w 0x6ae06a81aa9457 0x182c5c48b771461 0x339c5e088e894a7 0x29d6321891894d3)) (q (w 0x94630585ef04a1 0x2c2a0eec1dd03ae 0x4f41b94a858cf6 0x134142893c9513) (w 0x32b2142c5c908ba 0x1a142d0445d8a86 0x23b633f88ec8b43 0x343a49ec67b1975))) (q (q (w 0x176c5054a8d8216 0x255633789549417 0x17ca14fc5e5053d 0x12743df45f389fa) (w 0x13b627685ba8f7f 0x320a2ddc4fb0e65 0xf544b347338cea 0x2a6e2eb8cd692cf)) (q (w 0x1d2a3a4c5fd0e91 0xee42ae474b884a 0x13862eb84e08773 0x3362215c42b1715) (w 0xd2c527455d8cf6 0x293e1208d108baf 0x932551c17115b9 0x293c5d9424d89e6)))))) (q (q (q (q (q (w 0x26b603589ac949f 0x2bc0538281013d 0x214c2e98886813f 0x2aa6674889a8503) (w 0x19aa556c6c91135 0x9fc49f4ab5874a 0x206a13fc63d0b8e 0x230c556493f8dba)) (q (w 0x1e742e987a49187 0x214c2ec87e69587 0x276c1d2874a9593 0x13b62da84ed017e) (w 0x51c0a2811f1875 0x1564208874b87de 0x119c60c45598ac6 0x88e528822295a7))) (q (q (w 0xc16183830505c9 0x1a2c2cf85df11b1 0x441ec8a0a860f 0xf66341859f12aa) (w 0x2366344857900a5 0x9fa4aac0f516c5 0x17140fc81f307ee 0x2e24578859f0d16)) (q (w 0x2c4a13fc67d0bb6 0xbcc5ba41b18362 0x17c06d814287ef 0x5b409980c281b7) (w 0x5b640a83d10726 0x282e139827b0b81 0x2946431873510e1 0xc2a56ec4fb09de)))) (q (q (q (w 0x13344434adf8b06 0x2b865e583f0899b 0x322a4ccc07f1331 0x46c3c74aeb85a6) (w 0x221c4d2885295db 0x175410288b2960b 0x3459983e09613 0x20042f78c6c87c3)) (q (w 0x1eb41e680d50e7a 0x14dc2a28665180e 0x2c0c47383e1121e 0x1cd443184f7018a) (w 0x14dc4da43e190e2 0x1ef443149b5892e 0x15c5cb4b038e6a 0x21c42da83e11606))) (q (q (w 0x26d459089e287c3 0x218c27b83e10752 0x23721f0c8710e6a 0x6ec1d049e38b72) (w 0x20f44478819069a 0x2e9c52843a18246 0x2b740a689811046 0xd0415e89c49607)) (q (w 0x7c416a823304be 0xd34614836b01fe 0x308c172425f9032 0xb5418a836e8683) (w 0x1f9c14b81f9069a 0x1db40cb811104be 0x70c0e588190392 0x97e56e80ff02ca))))) (q (q (q (q (w 0x226a1b7c4f31575 0x3bc39e4abb9682 0x10a41cf4b0b81fe 0x230c5ad887c873f) (w 0xf761ee8abc9187 0x264606280fb1321 0x1fba419c07f1065 0x2c0c5d44b1385e2)) (q (w 0x218c58982f102a6 0x2b740b94b219186 0x2c84589815302e7 0x54e461886305e2) (w 0x279256ec6cb1575 0x2f724f2ca0d0cd2 0x1eb44618863184a 0x24dc06688e4941b))) (q (q (w 0x1e4037873c9627 0x296c375889a9643 0x13dc1fd887110fa 0x7ec07b8b3316fa) (w 0x322c2e8807b0e7a 0x2b241d4829f0b86 0x1ee3f385d5110e 0x2a14343894f1135)) (q (w 0x1eec39e8515057e 0x167c3e88c6d156e 0xfee24b83b70752 0x1eb40d780d51169) (w 0x7ec0178b870a7a 0x301c24b83fb1002 0x100427383cb10e2 0xa7c03d840719f6)))) (q (q (q (w 0x322c1d485c3156a 0x17642e884a10cf6 0x2b2424285d5110e 0xabc5a4407b8fce) (w 0x1eb419f822f1032 0x12142008399162a 0x226c05f8307079e 0x299430a859f14ce)) (q (w 0x2af214fc4ed10fa 0xf3c345829f00e2 0x1ec43188c310e2 0x167c56485d10f1e) (w 0x1ee3f385d5110e 0x218a14fc3cf17b5 0xa7c43888c30e3a 0x2b242e8848500f6))) (q (q (w 0x1ee3f385d5110e 0x1cf424b802f121d 0x100c23983d3180e 0x13fc1378833080e) (w 0x19ec55a83a91916 0x19ec31a8b88853f 0x221c46188630752 0xcfe56487e70baa)) (q (w 0x1e3c03d86450ed9 0x221c4618863053e 0x174456487e70baa 0x13dc5b48c0680f7) (w 0xcfc03d887d136a 0x218c33d83a9156a 0x221c56485d11186 0x288a03dc7e70baa))))))) (q (q (q (q (q (q (w 0x226c19fca650c2a 0x13b443e859f14ce 0x1754443807b10e2 0x21f203dcac90fce) (w 0x299427686151446 0x2882200ca5b1136 0x188c14281fd0aaa 0x21f2142cc6b08e6)) (q (w 0xa1460389b50dd6 0xa7c55a878f0246 0x21c446188630cf6 0xa1652d889b0802) (w 0xbc3d6853d170d 0xfec40081fb163a 0x48c4da849710fa 0xa7c55a878f180e))) (q (q (w 0x218c33d8c8b0b86 0xf2c1e988711186 0x1cf2017c285079e 0x2832142c1350266) (w 0x21f40d8876d0392 0x54c3f3834d1176 0xa7e0ba828510e2 0x4e4145826305b9)) (q (w 0x2d74057804b0e7a 0xc543b6828d090e 0x21f444f81b106ee 0xa7c0a781511176) (w 0x54c4318a630fce 0x66c14288711186 0x18f2025c175069a 0x301c2d2889b0c4e)))) (q (q (q (w 0x14dc16e85a71682 0x20fc15f828b11ce 0x121c0ae806f1642 0xc543b6828d0392) (w 0x66c44f81b106ee 0x1f9c43187d1069a 0xbb440c88c314c6 0x125c29b88ce8273)) (q (w 0x13ec08188e682a3 0x72468f876c8363 0x1f9c03d8a0d10a6 0x54c40c81df0752) (w 0x1f442b88add0d36 0x12dc56f88970cfe 0x233c33484fb0206 0x4e20a9c83110e2))) (q (q (w 0x21c427d81030096 0xbc417688191062 0x133444d404b82a6 0x116431d822b12c2) (w 0x26c2cc8b5d0d92 0x1c8c3b68b2108ea 0x20fc02587ad0386 0x5440d88c070fa2)) (q (w 0x199432d84fb0d86 0x1f9c4188871119e 0x206409d834d05e2 0xecc43e815305da) (w 0x21f427d8103096e 0x21f43648aba8097 0x2f8c1db895a8137 0x1b24102889b0273))))) (q (q (q (q (w 0x12541228577110e 0x1ec1a6809b10e2 0xbb417888190fce 0x301c56f889709f6) (w 0x26e43e81510362 0x21c456e8a0d1031 0x57c0b289e5050a 0x151427d867f0206)) (q (w 0x54604d887d0096 0x72440c8a3f0ed9 0x264c44d81510396 0x1fba0a8c87d0fce) (w 0x2c0c0b241538396 0x26c0a8815302be 0x21f427d804b0a8a 0x208c4c0404b8206))) (q (q (w 0x26e08182f102ca 0x33e40a8cadd1031 0x279418a828510e2 0x40c0af816517ba) (w 0xc120a9c04b0cfe 0x2a8447488bf0222 0x111c23385550ab6 0x148c1cc85950b22)) (q (w 0xa3c41889fd092a 0x22ec1bb88710526 0x223c1a681a919f2 0x26c3f3807b107a) (w 0x225c02582ed1032 0x6c6429815305ea 0xa1423289110ed9 0xd3445d88711572)))) (q (q (q (w 0x54c17688190362 0x12c081809b0fce 0x58453e88328137 0x2dfc43841538206) (w 0xbb440c804b1176 0x22fc550415382a6 0x125429185910aaa 0x206445d88711062)) (q (w 0x26c0cb804b05da 0xc544768b208363 0x12c23283730eda 0x1f9c04d8197069a) (w 0x8ae08181b102c2 0x2a2c04685130661 0x20c44fe84950056 0x71c0e08add10e2))) (q (q (w 0x26c02585830cfe 0x2062046c10302c2 0x54c0d8808d0456 0x208c4c08160811b) (w 0x236046810305e2 0x27f409a83151631 0x40c45d887106e6 0x20641a6804b0cfe)) (q (w 0x26c046814f032e 0x27f41d982848137 0x23404d8add10e2 0x21c445d804a811b) (w 0x21c2025c08d09d6 0x12c40c84eb15ba 0x19245fb404b811a 0x10a410b84a5110e)))))) (q (q (q (q (q (w 0x16442aa856508da 0x223c0d48a0f0b2a 0x214c4618871107a 0x1eb2046c7e708ca) (w 0x1db429680851212 0x1f9c1a68723011a 0x230c438885309e6 0x92204dc04b10c6)) (q (w 0x21c407d82df050a 0x53e02588631186 0x11a42fc82a70ed9 0x2b642ca8565149e) (w 0x53c3d6852d0632 0x33e45078377062a 0x20f444781a9069a 0x214c044804b10c6))) (q (q (w 0x15945e5409b8136 0x14b456c8035095a 0x26443d6873d091e 0x2cc406280fb01fe) (w 0x283c1b983150b9a 0x218c44781a9069a 0x342c443414f8096 0xafc171873d040a)) (q (w 0x19f40fc82d90562 0xd3467c831505aa 0x206404d814f0fce 0x2f042b2872682a7) (w 0x12340d4888315b2 0x54c07d89910f5a 0x223c04d814f0fce 0x20640258863107a)))) (q (q (q (w 0x297c56c83268137 0x1f9c149828f19f2 0xb0c447814f125e 0x20640d4804b10c6) (w 0x53e04d889b0ace 0x2edc07d81bf0309 0x16442c987ad0a46 0x54e025886315b2)) (q (w 0xc140c2c259064d 0x6a41bb85d706e6 0xa2454841b1869a 0x19b444385770792) (w 0x23c0fe8205013e 0x1c8c3b682e90906 0x21f44e081c30fce 0xb0c44781750362))) (q (q (w 0x1fc09a811109e6 0x230c438834d050a 0x305204fc04b10c6 0xc6417482e50576) (w 0x223c3f3889f14ba 0x85e0cd834d107a 0x26c115caa115b1 0x85c178825f10fa)) (q (w 0x6403f809f0f5a 0x230c4388111050a 0x27e1b5804b10c6 0x2b0411e86330de5) (w 0x317a122c5f918be 0x27ec2fc8245079e 0x92409a828503e2 0x230c43884f305e2))))) (q (q (q (q (w 0x7c6044804b10c6 0x1014296845f0b19 0x22441585f910fa 0x136c2aa80fb0f5a) (w 0x13cc077873d07a2 0x230c43880ff050a 0x7c60f8804b10c6 0x7c442982f1029d)) (q (w 0x9263278aae848b 0x98e122836b14c1 0x1abc35f857910fa 0x218c46188710d12) (w 0x1f412f429f8096 0x22fc04d828510fa 0x230c43886bd06f6 0xa7c178804b10c6))) (q (q (w 0xa9e3298b7a853f 0x9144b7837f050d 0x5840b2825f10fa 0x92414f89810e7a) (w 0x92617882a705aa 0x5fc0b7c51d02dd 0x1bbc5d388bf061a 0x230c43882490266)) (q (w 0xa9c16a804b10c6 0x5bc26e424985e2 0xb6c186817f0c9a 0x5844c082bf0dde) (w 0x12c43188c310e2 0x5be17882a705aa 0x914550899514ad 0xa140a6825f10fa)))) (q (q (q (w 0x230c438819702de 0xbc416a804b10c6 0x5945d3898082df 0x230c438824902de) (w 0x5be178804b10c6 0x2a841228c3314ad 0x12c43182630d5e 0x91617882d502ff)) (q (w 0x5bc277817f10f9 0xbc4461887105aa 0x5be0f9804b10c6 0x13bc43e81f30489) (w 0x5bc09a807302c2 0x218c461887105e2 0x71c0a7416f8096 0x214c1788595176e))) (q (q (w 0x218c29681f1032e 0x5bc07d87ad0096 0x236424484a6829f 0x1cf406288c310e2) (w 0x5bc0aa80ff01de 0x53c43e804b10c6 0x22a42b9838c82ff 0x12b4253839b073a)) (q (w 0x223c0bf889b06aa 0x7c44298035018a 0x3bc39e804b10c6 0x72c40c816f01fe) (w 0x227a0bfc14f10fa 0x221c3938619192a 0x22a435a89d30ae6 0x20f444786410912)))))))) (q (q (q (q (q (q (q (w 0x17c411c424586aa 0x221c1ba85550652 0x20f41aa81f31452 0x65c4c088c310e2) (w 0x55407f80ef0e7a 0x1db40e5881905e2 0x14c40a7887d0392 0x3ec3d6817f0a52)) (q (w 0x2ab4025886302de 0x26a0a7c14f10fa 0x13bc43e81558d96 0x3fc142814f02c6) (w 0x5bc077898105e2 0x12c43188c310e2 0x12342478bca82ff 0x264425689c90493))) (q (q (w 0x21f4296817f1136 0xd40a7816309de 0x1eb414289810e7a 0x31407d80ff01de) (w 0xbc40f8885302de 0x218c4618871111e 0x92425340ff8096 0x2a842c6414f895a)) (q (w 0x3140ad8b21176e 0x226c44789c9029e 0x21c409a8035001a 0x12c43188531186) (w 0x1aec22483f282df 0x53c1b0864108c6 0x3142aa876d094e 0x57c02b83311642)))) (q (q (q (w 0x5bc43e84ef02c6 0x3fc03d888f10a6 0x4d401a800d1136 0x12c43188c310e2) (w 0x4d427983d682df 0x1eb4296887c82ff 0x56c0b180fb09de 0x12c43188c310e2)) (q (w 0xeec500888683e3 0x1c943d483c68493 0x924417872b0e02 0x2edc50183f3073a) (w 0x20f444785250a56 0x1db442988c310e2 0xd843918c3e8493 0x11c3b6824910fa))) (q (q (w 0x7c402b8b210092 0x1f9c161817f02de 0x3444d80ff00f6 0x230c4388135006a) (w 0x221a0b7c04b10c6 0x49463c41f197c6 0x66c49484a91106 0x3ec3d68573048a)) (q (w 0x223c277815d018a 0x2c8409a8035107a 0x1f9c1a787230eda 0x218c461887101fe) (w 0x1034204800d0096 0x221c1ed8a00848b 0x158c44681fd040a 0x230c438824510fa))))) (q (q (q (q (w 0x214c07f834f0fce 0x24c2122c04b10c6 0x7fc4c488e90526 0x223c52f888d1152) (w 0x159c1a78901107a 0x3fc3f3885310fa 0x2064122804b10c6 0x92644d816f05da)) (q (w 0x14c4294819b1969 0x31407d814f0f5a 0x91412484ef02ba 0x214c391876d1642) (w 0x343f3883d111e 0x230c4388135006a 0x3fc1768819069e 0x12c431816f1136))) (q (q (w 0x236c34585ce801b 0x7f41028615110e 0x136c2aa888d0d72 0xd3c00684f307a2) (w 0x4d40b782ed1032 0x218c3f388c310e2 0x3644d80ff0096 0x236c34583cf0b9d)) (q (w 0x7f41028615110e 0x7c20b7c88d0d72 0x155426d83b7079e 0x21c4279809f02de) (w 0x3fc3f3807b1186 0x5be1a7804b10c6 0x1994603860d0b61 0x29241ea84dd0172)))) (q (q (q (w 0xedc5f188870d16 0x230c43887d109b6 0x218c07f807b0fce 0x176c4f0419b8096) (w 0x21c4345861503e3 0x7f410288871186 0x155444686b9048b 0x218c07f87e70336)) (q (w 0x66e44d834f0096 0x158c1a98a5d14d1 0x24c2124cad9036a 0x7fc0c2ccf9030a) (w 0x9245508a5f111a 0x66c277887d1202 0x21c4161883d111e 0x218c07f87e71186))) (q (q (w 0x5bc429834f0096 0x24cc62d416f9136 0xaec101856d042e 0x642258aa10c92) (w 0x34b449482e505d2 0xd3c0b78111050a 0x4ec161883d111e 0x1f9c44d88c310e2)) (q (w 0x5be025886301fe 0x2faa0cdc0290e79 0xd0210bc76d176e 0x5cc088828506c2) (w 0x230c4388aa110fa 0x218c44d800d1616 0x5bc40c82ed0096 0x98e1b088b884bf)))))) (q (q (q (q (q (w 0x91444642878222 0x5cc43e83611446 0x2064176825f050e 0x226c025886302de) (w 0x3fc3f3800d1616 0x2b620aac155001b 0x26443d68489135e 0x230c43880fb02ae)) (q (w 0xbb440c804b10c6 0xfa460a822482af 0x28540f580cf01c2 0x1c9c37e848d0a22) (w 0xc64230828f0e16 0x2b4c1bb8a5d1106 0x14b40da840f0b2a 0x33e41e888f15b2))) (q (q (w 0xc1452c803f178d 0xa3c149839d064e 0xdcc1bb84a5094e 0xfd20b7c5890b0a) (w 0x1cac5e586e500c6 0x156c2b281250256 0x20f4447816f0362 0xbb440c80cf0276)) (q (w 0x262416187e702aa 0x12c43180ff00f6 0x117c56d819482df 0x54c2c9828d02ce) (w 0x33e40d4831506ee 0x3fc3f384650eda 0x18c48684e282a7 0x15941c684891796)))) (q (q (q (w 0x494095855502de 0x6c4507815315a6 0x21c4344888f0352 0x206406783e51186) (w 0x1ec006815505da 0x12c43180ff0fce 0xf45e5416f8586 0xfc40d48a0f08c2)) (q (w 0x59c1db855507e6 0x127437787bf117e 0x15c0ac8b210162 0x11943b6815702de) (w 0x223c0aa82ed1032 0x1f9c46188710d12 0x218c07f807b001a 0xbb44e2403d8096))) (q (q (w 0x1db403c81531032 0x2c2c14283e51672 0xac44618871026a 0x218c01e811105ca) (w 0x159439540798096 0x1b944c480790ab6 0x6410186490576 0x44414282e905ca)) (q (w 0x21c441e888f007a 0x218c07f87e71186 0x1b2c40c403d8096 0x21f401e800d069a) (w 0x5fc5d3873c807b 0x21c427982ed06d2 0x1e602588631186 0xa5c5228ba3110d))))) (q (q (q (q (w 0x5743b680571066 0x26c04f81571222 0x214c27980791032 0x230c438887d007a) (w 0x3fc02588630fce 0x3600686c9001a 0x225c01ec5ed0b41 0x218c4618871001a)) (q (w 0x66c153400d8096 0x1e626e8331093a 0x218c461803d10e1 0x1c8a01ec8970096) (w 0x1eb204dc76d069a 0x7240df887d0456 0x226c49782970eda 0x34364809f832e))) (q (q (w 0x12c43180ff0fce 0x33c04640b19032 0x1db40df87ad0a5a 0xd34058887d08ca) (w 0x343f382c3013e 0x206403d804b10c6 0x1e2046c03d01fe 0xbb40cb816111e2)) (q (w 0x21c434481c10f5a 0x2340e5887d1186 0x1e60258863001a 0x15541e88bb70b1d) (w 0x264424488bf09be 0x14b40e381971616 0x21c434481c10f5a 0x2340e5887d1186)))) (q (q (q (w 0x1e40258863001a 0x117c1d38bb680f3 0x15ec2be858f180e 0x85a04fc55509ae) (w 0xedc5848887079e 0x344c4e240b199e2 0x2edc03483f3076e 0x1f9c461887110a6)) (q (w 0x1db417680ff00f6 0x2340e5887d038e 0xf40258863001a 0x344c1c182d8819f) (w 0xf3c584888682a7 0x2c40678153076e 0xa140a4814d013e 0x230c43880790222))) (q (q (w 0xbb407f81970fce 0x1eb4296803d038e 0x21f402588630382 0xf6006808d0396) (w 0xf42798bb70b29 0x71c0cb88c310e2 0x218c0e087ad0a5a 0x2340e5887d0096)) (q (w 0x2a842c8403d801a 0x21f43d6852d007a 0x65c04681cb0382 0x360258863001a) (w 0xf60a08117028d 0xfca025c0c516f9 0x1d0c38483ef194a 0x247a03cc61f0e82))))))) (q (q (q (q (q (q (w 0x23633281d30052 0x103a04fc62315f5 0x19ec57840b1869e 0x3fe2ec8a6a819f) (w 0x1bda08bca3d11d1 0x45a0a4c249036a 0x2c1c223825511a2 0x28645ef8a310732)) (q (w 0x1fb43fd835315a6 0x1fc43f9821b0b6a 0x19d44bf41178ffa 0x10443a5872a829b) (w 0x11842c941539436 0x2b4c3bb815282ab 0x3e46404153941e 0x59e32a86ac82af))) (q (q (w 0x23fa0b7cd211001 0x9c42e041738a46 0x66e505837704d6 0x4742498d090785) (w 0x6c62b081a31156 0x303a0a9c1a302a5 0x159c31541c98736 0x72623381c883d7)) (q (w 0x18543fc868b03e1 0x24643c581fd040a 0x24620f8c6490c82 0x2f7c07382050576) (w 0x1c1c1cc839d0dea 0x7c44c484a7094a 0x1fec3f687f30292 0x1fc44e4834f1202)))) (q (q (q (w 0x284c2ac40e78ffa 0x1fec0dd8c490392 0x1ff43f885d90fda 0x1ffc1a789011002) (w 0x81452c41c9936e 0x45c14987f9064e 0xd3c1a9837706e6 0x1ff43f885d90292)) (q (w 0x26dc3ff87f31002 0x1ab208bc7fb0fda 0x18ac34a87f90e66 0x148c08b858711c2) (w 0x72407386750c16 0x1fb43fd834f0292 0x1ff43f887f50fe6 0x200464d87d51002))) (q (q (w 0x39e3fb82310fd6 0x39c40087031a41 0x2cc0208bca81cf 0x83415d8bca8083) (w 0x166c02082e905ca 0x19d45ef85a90ba6 0x129446483990be2 0x1fcc07387fb094e)) (q (w 0x10640089b70ffe 0xfc4233801b0719 0x28043fc411787da 0x5260fe83b70b72) (w 0x12c42e9842711a1 0x26dc3ff87ed0ff6 0x52408b41c98fe2 0xfc5e5814f0392))))) (q (q (q (q (w 0xb8c17286b504ee 0x1043248641091e 0x1fc44e487f30ff6 0x1fdc00189011466) (w 0x612020c3611002 0x9a43fd856706b6 0x200429686d30fd6 0x10400187f30fee)) (q (w 0x2c3c30486ac822f 0x1ecc33a8117065e 0x1e54400852301ce 0xc3f980410a5a) (w 0x39c46485f10fee 0x1b04400400382de 0xc1a001c0031006 0x99c21e404183fa))) (q (q (w 0x2004368800281cf 0x8142ea81388007 0xe342544117869e 0xc8c2228afc8273) (w 0x10a440f88a90d66 0x25142568641091a 0x526296858d01c6 0x30aa0b7c6a50625)) (q (w 0xd6c5c0859304b2 0x26841178a471202 0x6161aa81a906ee 0xa0e4c1ff0445) (w 0x29d435a41f1866a 0x29ea106c34f040a 0x45456740f781ee 0x88e0918604842f)))) (q (q (q (w 0x88a115c5df005d 0x8146578bf50986 0x8c60068aec8447 0x192111c22310f9) (w 0x1960e2876d0236 0x343c7823112b1 0x1722118c76d10fa 0x81430a88870bb6)) (q (w 0x2fd446e83b703fa 0x2b2122c123129e 0x171402680470c62 0x167c3458a01157a) (w 0x8c38942498bb6 0x1ec12483b707e2 0x343c787e700be 0x99e523829a84bf))) (q (q (w 0x221c2708ba303c6 0x284447805f04be 0x2984122887106b6 0x17e3f3800d0f1e) (w 0x13845d1825704cd 0x78e035835b111e 0x1ca438386970c39 0x3fc38f846708c2)) (q (w 0x221c12483b700ce 0x214c02f806b03c6 0x1284122887116fa 0x284084883d111e) (w 0x1e3c3f3807b14c2 0xabc3658aa1001a 0x21f4032836b0462 0x1f9c006878f0f5a)))))) (q (q (q (q (q (w 0x167c2ed892080bf 0x1ee5a0887080cb 0x78e3d6805f0e22 0x17c0f186cd1135) (w 0x1f34115885280bf 0xf8411141e38fce 0x88e43889a510a6 0x28e40a0804b10a5)) (q (w 0x1e3c08d800d0f1e 0x78c443404b801a 0x66402588710446 0x17c006878f0fce) (w 0x17e36c88968097 0x6ec1bc404b8096 0x88e1ae8c5483c7 0x215a115c13513a5))) (q (q (w 0x4fc11242319682 0x45408f81cf11ca 0x81449d8aa706b2 0x82c47e827c827f) (w 0x9161af82790c32 0x9f2124c4c51269 0x9e430c820b145e 0x9cc632420b86be)) (q (w 0x97e17382e5060a 0x2392133ccc10d7d 0xd8425f427986ca 0x2e2143c11104fb) (w 0xff205cc6890af6 0x47c2bf429b879a 0x123c246801f0852 0x26540a08595028e)))) (q (q (q (w 0x14b406b898f162a 0x2c644e7401f835e 0x1cd443240d78cfe 0x343c7429f90e6) (w 0xb7e4838868854f 0x274a176c90710cd 0x5217ac3db00a2 0xec4005430d893e)) (q (w 0xcbe2ce88528647 0xcc62a385390015 0xcd642980c7108d 0x1dcc02386310809) (w 0x16aa1a0c59f13ae 0xbe43da43698c5e 0xdee33983f686eb 0x2f3425b810b05f5))) (q (q (w 0xbee0228c8a8217 0x5740ab806f0729 0xdfe2ab84c682af 0x19c424a84e90969) (w 0x2bec0f98368871b 0x1e142f483698b3e 0x1e043388b7509f2 0xe6c063878e8737)) (q (w 0x1e042f489d10f06 0x86c36780a88737 0x1a0c371839a874f 0xe6e5d583a70bd2) (w 0xe9e25086cf14a1 0x4ac642439b8736 0x45b782c70596 0x7f455943c38566))))) (q (q (q (q (w 0xf365b789430222 0xdd61cd83751259 0x8721cdc1251829 0x1b3c185421d8566) (w 0x35e06b800287af 0x1b641f0c6cf1031 0xfde0058c7a87e7 0x259c64f80b70721)) (q (w 0xe341c78af905ea 0x1a0c3468b59092a 0x17742cf866f06ea 0xe3624b862c816f) (w 0xd9a04fc09f07ad 0x276424a86a90876 0xf5c2c180b7193e 0x167c1f9836b002e))) (q (q (w 0x24b45d584c10bba 0x8c44b940b7813e 0x14044e186128463 0xf7400280110462) (w 0x24b41ba8683016e 0x2de2ee859f013e 0x1e645244231874e 0x1b3c33583b1050a)) (q (w 0x1a041b580170b06 0x13d41eb866f07e6 0xfdc6034367925a 0x128411885a106ce) (w 0x27c2cf85dd016e 0x289204fc92d06ea 0x115455a8c070dce 0x167c57d8b570682)))) (q (q (q (w 0x179c1eb83750cde 0x27c2f385051386 0x1ea04fc92d0d06 0xed203dc9730d9e) (w 0x2bcc0198a710176 0x126c17a862f0b56 0x2bec03d84f516ae 0x105c337859f0bba)) (q (w 0xdd4341892d013e 0xfcc1b5801707ae 0x1ee1bd8b56802f 0x5c04fc6eb12e5) (w 0xc3412940b78bce 0x11540328ab50c4a 0x1a0c3a28773057e 0x167c63687c30ce6))) (q (q (w 0xf4c1a040bb8bce 0xdec05b8afb0176 0x33ca05bc0030bce 0x219a05dc5e70682) (w 0x31341c942318dae 0x11c456042f58662 0x122c1db80ba8663 0x8c41bd86d710b2)) (q (w 0x1ec00b8003016e 0xa0c201407b8006 0x2c65840b787a6 0x5c4c282ce8463) (w 0x1b1c118854b0616 0x2dc3b983cb0d9e 0x125c24a8499095e 0x1a4c177837b0cca))))))))) (q (q (q (q (q (q (q (q (w 0x148c34186730bce 0x1d144a789fe816f 0xa2c55b82cf8e9e 0xe4a1a0c3b70976) (w 0xd02167c3b7059e 0x5c1e783d30752 0x2dc46286730bce 0x2dc1bd80ba816f)) (q (w 0x2de001807b0dae 0x171205dc3ab0215 0x12dc332849708a2 0x19cc3498aeb0972) (w 0x42e2f985e70d06 0x1b0c08583970ee5 0x179c34982ef0176 0x42e1bd86830ce6))) (q (q (w 0x42c1e783d3059d 0x1b5c05b86c30176 0x179c34982ef00f6 0xdec33980170d06) (w 0x327c1ec407b8006 0xc8c26940b78c46 0x159c4b940bb83f2 0x1ac08d89cc8217)) (q (w 0x42c42487df101e 0xdec00b86d90dae 0x185460288188217 0x1b3c08583d715f6) (w 0xc03d89730db2 0x202c573880c80f7 0x5c347809e8217 0x5ba167c3d700f6)))) (q (q (q (w 0x94c24b82bd0622 0x2e1431280b712e2 0x1f0c2cf806515f6 0xc339868309d2) (w 0x2de2f183d700f6 0x257405f86af0b01 0x1941298673057a 0x14457d86250006)) (q (w 0x5c09d850707b6 0xf941eb858300f6 0x1462cf85e30d06 0x29c3ac8d011351) (w 0x29e36c801702f6 0xc4c053869105b1 0x10bc02680510cc2 0xa0c00889d7005a))) (q (q (w 0x2fc2f183db07b2 0x19cc15e895d12e2 0x4ec16780b70a0e 0xf942c1807b002e) (w 0x1894001806504a6 0x1a0c2cf83d715f6 0xe4c188870c805b 0xb455e84cf09aa)) (q (w 0x94c15e895d0176 0x167c2f186730d06 0x141c05f800300ca 0x5c09d82cf016e) (w 0x18941f2858300f6 0x134a016c3d715f6 0x240eb8419076a 0x178c0018673005a))))) (q (q (q (q (w 0x25cc1f282cf016e 0xf5c3398368805b 0xb4028c5e90006 0x29e08d832e805b) (w 0x92a05bc0110461 0xb601686d90d02 0x1b6401689851471 0x2ee00b812307ae)) (q (w 0x5c1eb842312e5 0x2ee05d86d90fae 0x2ec0b7c6cf10e1 0x1eb44d988628177) (w 0xf5c00b802d00d6 0x2ec03d84e90d9e 0xb436787e6805b 0x47c4ce402d80a2))) (q (q (w 0x27c4234051992a 0xf5c5d584fd09d2 0x1ec01685e3002e 0x29442788852813f) (w 0x1ec01684a10d9e 0xc5c60f402d813e 0x27e160830c80f7 0x5c0168b2f12e5)) (q (w 0xb60fe8af6802f 0xa05dc0c90281 0xccc001417b85e6 0x8c61d989ce83af) (w 0x92e27580fd1945 0x2460e282af0121 0x12fa083c107043d 0x2e0a0e2c38b0316)))) (q (q (q (w 0x198425d421f81fa 0x3640a142838c9e 0x1dd400142af80c2 0xb3e4ed83308583) (w 0x15720c2c5670309 0xa177c4ff0752 0x42400142f38e22 0x182c64f8b888213)) (q (w 0x3ec001430d8cf6 0x10742bd80a481f7 0xafe15f8002814b 0x9b45918c770591) (w 0x1f3a188c37306f2 0x241c44743138cf6 0xcc60ce879e8647 0xcce1de85d30d61))) (q (q (w 0xd060d680d51645 0x8ee11b82d30475 0xa19cc3390005 0xb5c00141ed83da) (w 0xb6e16d800285af 0xa16cc2d90005 0xb7400141038206 0xb5616a800285bb)) (q (w 0xa086c2c30219 0xb0c08743678cfa 0x3be0778002821f 0xa169c2d30005) (w 0x19fc00143698cf2 0xbae175800286eb 0xa178c2f10005 0xcac00142bd857a)))))) (q (q (q (q (q (w 0xcb619680028657 0xa0f9c1f30005 0x7e400141f783ee 0xbfe16182fe83f3) (w 0x7ea17ec2c305f9 0xb4400141fb8586 0xcf619e800285a3 0xa1bdc9f30005)) (q (w 0x27f4001438b93ee 0xcee19d8002874f 0xa1d5c9f90005 0x231400143b193f6) (w 0xf4e3af80028797 0xa1eccb610005 0x2d9400143dd9602 0xfee377800287ef))) (q (q (w 0xa0e9c2c303a5 0x2e9c00144019062 0x105e1618b9c881b 0xa079c0f30005) (w 0x10b40014419988e 0x10b64f88002883b 0xa217c8eb0005 0xb0c5ec443b95de)) (q (w 0x111644a8002887b 0xa224cc6d0005 0xb0c063444b951a 0x936161824c818f) (w 0xa228c7570005 0xa2c00144558f92 0x118e1618a048517 0xa232c2c31229)))) (q (q (q (w 0x34001427f84fe 0x236161808c801b 0xa153c2a70005 0xb0c4a840f781ee) (w 0xcd6161833488d3 0xa025c04b0005 0xb0c177406580ca 0xe11d80028587)) (q (w 0x8ee254864912f5 0x1c3a177c5ef0809 0x11b62d9835706ba 0xb3607289030599) (w 0x11e21acc359039d 0xcac16e447181b2 0x19ec67a432b857a 0x15c223ac4e5092a))) (q (q (w 0x1a24549447989f6 0x121e53988508907 0x14dc2a08521180d 0x132a04bc0970a86) (w 0x206a1e2ca21078a 0x16e44ad448b965e 0x197416d4493876e 0x32ac516449b8c9a)) (q (w 0xb9a24fc7b7102a 0x16a2252c2030256 0x129e1d2860d0bde 0x1d4279813502b9) (w 0x17dc0f985ac895f 0x203436988708963 0x119c2ad87268977 0x101a261c5950b22))))) (q (q (q (q (w 0x24da263c5ef19be 0x132e0728805168e 0x133643886cf10dd 0x103c1a98a5d0691) (w 0x3ec16c4349836a 0x1b4c40644cf867a 0x9dc13d893a89a7 0x1356360887284f7)) (q (w 0x1b44439818510cd 0x21c4412886b0d82 0x138615f82d889af 0x12ea278c6d110e1) (w 0x1b0443844bb89ae 0x1b2c40644d790e6 0x1df42a2887c89f3 0x252c27f879a89fb))) (q (q (w 0x2da280c26f049e 0x1404282c43108e6 0xb0a283c26f092e 0x2da161c5070bde) (w 0x235c2018433089a 0x13fc1d4867b0bee 0x93c4a584970cca 0xb0e161850104de)) (q (w 0x1404161850507a5 0xe4a161c26f092e 0xf4e20383fd00ea 0x33ec203c29d0b29) (w 0xf9403a80110a76 0x117c291821f0942 0x11cc242893d0862 0x19ec2df85ef07a6)))) (q (q (q (w 0x13fc161824f04de 0x22421e44338752 0x10841cb84030aa6 0x10c424084330726) (w 0x24f42df85ef07a6 0x13fc161838b043e 0xea433d824f04de 0x321c30589d8843f)) (q (w 0x6e42ca426f8aa6 0x1e3a0dcc7710eaa 0x1e12161c76d0356 0x6ae3d187650356) (w 0xb0a1c5c7530b29 0x6ac0dc8057043e 0x1214239826f0a76 0x15c22f84310902))) (q (q (w 0x87c1d4840307fa 0x243a0d5c5230bde 0x77c2a9849717ae 0x1f4c1f18c8b156a) (w 0x6ac33d84c1120e 0x244c0a341b98b06 0x30dc3d642c38b2a 0x325c13743d38a42)) (q (w 0x14842f783a90322 0xb0e0d782c28323 0x3141e981910f1e 0x17bc10f83a916fa) (w 0x1e0a1e9c5830a46 0xf4c48b87a10586 0x17bc10f83a90372 0x150c17641b98a46))))))) (q (q (q (q (q (q (w 0xf4e0dc887d0587 0x1b74218cd01028d 0x99406281fb010e 0x2ba42d4890f0052) (w 0xea433d86590cb6 0x10ce3de80570bde 0x2cb401480150725 0xa6127859f1916)) (q (w 0x21e02b80870861 0x22c31b85970155 0x180c2d680e7010e 0x93c1c98b33018a) (w 0xea42f78481043e 0xa41f184570dba 0x1ef44da85410866 0x243a014c1ab07a6))) (q (q (w 0xea40408027011a 0x204014878e8103 0x87c16183d30f7a 0x21f2014c1b90bde) (w 0x6e401480970322 0x129c3de85528053 0x5f4234866500ee 0x142328463121e)) (q (w 0x87c1d4867b0052 0x2be408640298bde 0x12d425b86650932 0x87c1d4867b0052) (w 0x28c00840298bde 0x74c1ca84a700ee 0x26c44aa8665092e 0xea433d824f096a)))) (q (q (q (w 0x277a043c0290bde 0x2dc0e9839508e6 0x17bc1d4824f0932 0x44239829a8117) (w 0xff431a85a8811b 0x243c07a8393072e 0x23433d824f0116 0xa4043854b0a7a)) (q (w 0x131a051c3a90bde 0x21c29e80a30102 0xa62f783a90052 0x2dc04684490835) (w 0xe8c487838d0cca 0x17bc33d824f0212 0x2061d480290516 0xff4228848104dd))) (q (q (w 0xe4c20a841b072a 0xa414585ef049e 0x336a043c0810752 0xf2a046c08d08f6) (w 0x21a051c4490cca 0xa405183a9011a 0xe2c3c240878bde 0x1d9467e87de811b)) (q (w 0x117c04684070f46 0x3144da8081043e 0x336c2428523121e 0x93c2f780a30842) (w 0xea401484510516 0xa055c087092e 0x15405584b10c72 0x28c2108cdb0092))))) (q (q (q (q (w 0x125c487828b049e 0xea42f78029010e 0x67c14e87648007 0x15c22f808d028e) (w 0x20410f80030806 0x148c48780c5136a 0x336c242849708a2 0x93c05180870842)) (q (w 0xea42f780290516 0xa6176887c8007 0xa2040cb0910e9 0x21e00184f709ce) (w 0x87c046c6a30f05 0x2d04043800309ce 0x253c4f188908147 0x3642af812317ea))) (q (q (w 0x221c553804a8157 0x1e3c09187e70742 0xbc4838087043e 0x2a52017c9070bde) (w 0xbc26b404b8cb2 0xbe051800309ce 0x28c00184e709ad 0x31429184bc8007)) (q (w 0x39e10f878e816f 0x50207ac003120e 0x3d40d18591016e 0xc2b083a9025e) (w 0x125c04540b7810e 0x239406287928117 0x7cc04581df010e 0xbc26c85ef123e)))) (q (q (q (w 0xc33d80b7094e 0x87c00189070f1e 0x21bc36587b08007 0xf402c8cc2805f) (w 0x1662b581b0807b 0x1f9a043c0030fb9 0xec376408b8da2 0x2de0fb82dc8077)) (q (w 0x1f9a07ac56706b5 0x1f8c0c241098d82 0x1f7c08487e90fb2 0x22e3f38bad0116) (w 0x24da084c3171931 0x77c11d410d84ae 0x3742d485ab0732 0x1bc09a815a825f))) (q (q (w 0x13e027837282fb 0x646521826b0c7d 0x67e1af82091275 0xfe49d803f097d) (w 0xb720d5c365029d 0xa445f041b192be 0x74e17b808a8373 0x22f2104cb2f10c9)) (q (w 0x68c50f423b86ae 0x9e01389ce849f 0xea137c7770985 0x6e1fa83ed0036) (w 0xee08a811f0dc1 0xa2e4328ae710e5 0x22a148c3ad1685 0x8f404541f383e6)))))) (q (q (q (q (q (w 0xf6c05f8518847b 0x1b4c006429b8d16 0xbde2e98a4c8587 0xb621abca0113e9) (w 0x1f1a1c5c6530cd2 0xafc16d42998532 0x28aa1c9c0ef071b 0x1b2c42a41d983b2)) (q (w 0x2114296879c872b 0xe8e1b58cec8743 0x13cc0bf840d1075 0xea607784e082ff) (w 0xf2e09981351075 0x30221e9c9cb0d7d 0xe2c26f43e3838e 0xe2e09a81610092))) (q (q (w 0xb66327866305b1 0x21221f6c91b0115 0x28e43f88590146 0x11e2039c0730115) (w 0x17d404543f581fa 0x101e5db859287fb 0x103636c83a3112d 0x182c1c1c3830d59)) (q (w 0x108611c808a882b 0x65c218c6d3080d 0x174451380868867 0x29340c788b2810f) (w 0x169c11c808b040a 0x10cc55083830b46 0x105443e4087810e 0x2ce2043c1cb010e)))) (q (q (q (w 0x21d442588890ace 0x136c1db80870ece 0x8ac45f88f90652 0x4d40b181cb07c6) (w 0x21e33d84b5081a 0x65c1f185550861 0x63e043813502c6 0x4d40b181cb10f9)) (q (w 0x2aac0c742398da6 0x58c0cb85550472 0x2a84203418f826a 0x152429d80108473) (w 0xca411c887c8653 0x63c45f8b55010e 0x58c0e5819707c6 0x242c0454087826a))) (q (q (w 0x21e10f8086831f 0x13cc2608a4503b1 0xedc0fe8bd48397 0x76609185c50b8e) (w 0x287417483b70059 0x48c0ec804b0686 0xada016c6870c42 0xdc1b9834104da)) (q (w 0xc7c0a3814106f2 0x84074423981aa 0x6a40d0878481d3 0x309c639878484db) (w 0xd060d489c68653 0x20bc47487010ca1 0x23521c1c5250a56 0x15dc21243e38cea))))) (q (q (q (q (w 0x13941d78d070aea 0x77439e43af8276 0x1b7439d44078722 0xe5c4bb873c881b) (w 0xedc1d7441594e2 0x17c40458399137a 0xe4420a85db0532 0x101c39886d71076)) (q (w 0x12a4246846e875f 0x10343e881db17de 0x109c60783f10882 0x1ac1d78737076a) (w 0x17c42ed808b0532 0xe1c39784150ba2 0x1cc42c183910732 0x241c39e43af880e))) (q (q (w 0x1cea1d7c3af0e8a 0x29cc0dd84078da6 0xa64398808b03b6 0x1f4469481dd12ca) (w 0xebc3a78a71072e 0x1eda0edc7370722 0x349439f86d3030a 0xe1c39787d11a06)) (q (w 0xebc3a7839103b6 0x7762fc808a83b7 0xe1c3978185080d 0x1cf4360873f0e7a) (w 0xe1c368874e870f 0xb0c42f43878e7a 0xc4e20983128723 0xbd2052c6890149)))) (q (q (q (w 0x11fc04842f59a46 0xda61b484ce8123 0x23421cbc67514a5 0x9c40c843af8bfa) (w 0x55e0df81568323 0x11b20e8c1e503a1 0xbe404544078002 0xaa6154808a85f3)) (q (w 0x22a0f6c1ed0115 0x17c404542ab8556 0x104e2f0808a881b 0x22a20ac5eb0115) (w 0xab404542eb85d6 0xa86150808a855b 0x22a041c0830115 0x1f404540898112))) (q (q (w 0x1de03b808a80fb 0x22a108c2110115 0x85404542138426 0x7be0f7808a842b) (w 0x22a0fac1f50115 0x5ec04542f185e2 0x8d611a808a82f7 0x22a119c2330115)) (q (w 0x86c0fd408b846e 0x8de10d830083f7 0x2ea10dc21b05f9 0x17f403c40bb822a) (w 0x154412e8b3c80f3 0xbf61a7811b0342 0x9761bb825d06e5 0xb8c09282b91825)))))))) (q (q (q (q (q (q (q (w 0x16ba180c34d05d2 0x7ea212c36703e6 0x9962d785a904ca 0x1a1427a82f90d25) (w 0x22420142f98cde 0x1034212443189e6 0x50c00e82ca884b 0xdd416e414381b2)) (q (w 0xc7c63182388867 0x20f444781ad01aa 0x138c1fc84dc8473 0xc3e2b3830e87f3) (w 0x16542c98563105d 0xaa41508252887b 0x57410d80888553 0x774202444982be))) (q (q (w 0x11c4093444d8112 0x241c3c741278922 0x130406382de88a3 0x21e039808688af) (w 0x86c08880730b75 0x1c12231c68d097e 0xeb4201446581ca 0x10602088748807)) (q (w 0xedc1e781110101 0xbe2040cad50172 0x2fa425c40b987fa 0x1254458822b08ba) (w 0x29217cc87d0cee 0x1b0424a8a8b0102 0x21ec1ba810305f2 0x1f461840818d8e)))) (q (q (q (w 0x11761d983a685f3 0x269a234cae515e9 0x7d6209859f03ea 0x2c92236c0031091) (w 0x74c04341938326 0x17bc4914087892a 0x205465543a5874a 0x31d223cc7c5177a)) (q (w 0x2ffc08b447b824a 0x11fe0f982da822f 0x9a234c49508d1 0xafc23f40278056) (w 0x1082015c37505e2 0x21fa10cc23d0432 0x20c0ad42bf8d8e 0x9401188e488ff))) (q (q (w 0x9626080288047 0xdca1a0c3411355 0x2fcc608448d8316 0xf8a248c293151e) (w 0x7b411e43e38b3e 0x7b6108804704a6 0x26a2108c3bd194d 0x12660d1849780d6)) (q (w 0x12c62758285117d 0x28c2119c6030465 0xc42a44b5808a 0x104c1098c42896f) (w 0x12f6102896a8427 0x202a261c2971745 0x124c25e44c78daa 0x9fa249c361149a))))) (q (q (q (q (w 0x7cc2d644bd8c16 0x237c1c344cf881a 0x183426744d98a06 0x269444344e1993e) (w 0x54008838689cb 0x7b411a400b8016 0x564a488868023 0x192409341ed9136)) (q (w 0x183c06741279142 0x7bc2d540cf83de 0xe1a0f7c6750c22 0x13d603984e780fa) (w 0x6a23fc0c508fd 0x165200dc0d10946 0x49437841c5838a 0xd3408d825c89ef))) (q (q (w 0x95c265425d8002 0x132e49b881f06f2 0xe7425181e90ec1 0x9bc1c1844714aa) (w 0xc5c60d870b0dfa 0x221c56684cb063a 0x4159888f10a6 0x7a60d486c1001a)) (q (w 0x7a60f486c10501 0x214c00081530f1d 0xe0e591821684df 0x1b040f4888f04dd) (w 0x9be286850e83d3 0xa8400884e70479 0x103407d84190656 0x7cc17883670726)))) (q (q (q (w 0x106636088628657 0x7142c641e983d2 0x111e3608818838b 0x1eb20f4cc2f03d2) (w 0x221a11cc78f0472 0x68412e44cb8da2 0x7a636481e889cf 0x13fe44784e7054d)) (q (w 0x27540cd856f00f1 0x4740d0894d0ad6 0x66e26483bd0ba6 0x7a2280c1fd0469) (w 0x70448e41e98d96 0x77c5eb84488a07 0x12fc0fe808b0222 0x25041a689bb051a))) (q (q (w 0x112627980890d1a 0xc5c0ef82790e15 0xfc1b981fd0116 0xd344dd828d052a) (w 0x65c0df876d1282 0x2244438acd0892 0x206444782b30002 0x30d213cc1dd0d82)) (q (w 0x1abc13c8a6118fa 0x1bea0f4cc2f03d2 0x1b043c7403b8076 0x131401d88a284f3) (w 0xacc13c81bb01ba 0x50201dc4470002 0x1e12124c0010492 0x7a401d880f1696)))))) (q (q (q (q (q (w 0x95c5a3403b8d92 0xee01d841883d3 0xec14ac6c114a1 0x21dc27387848077) (w 0xec36084fe8893 0x199c0d8403b888e 0xd9c2d685ab0732 0x13fe44784e68363)) (q (w 0xe1a282c6c1054d 0x260098009001e 0x862007c2a10479 0x1e3a009c42100aa) (w 0x2e0402c40558346 0xee365803a80b3 0x9ac01f804f00f5 0x6a41a6894119f2))) (q (q (w 0xeb40e5407b9376 0xf3c20a80890862 0x1c2a10ac307042a 0x7f44dd42498492) (w 0x10c6223803b1652 0x1c5c0fe8a590649 0x10c63658430888f 0x27bc12982bd05b5)) (q (w 0x1940f983670426 0xb6e20980090b3e 0x1b0415384ff1031 0x762218c4310a0f) (w 0x1b2c21841d98b3e 0x51406482228863 0x147c08d89971a12 0x88e15981a3049e)))) (q (q (q (w 0x14361bb8c8906e5 0x143e1658b4f0959 0x2064288c4e70f1d 0x61e0df81868a27) (w 0x7fc25f847b0439 0xacc25289bb069a 0x24cc5e38ba088f7 0xd9c19c80b68a2b)) (q (w 0xce61d589ee816f 0x2b8215ec2bd12b9 0x12941108125078e 0x1c9415c8a59060a) (w 0xa4c569872b11d2 0x283c67c8777051e 0x192a110c9410352 0x2c4a182c2bb091e))) (q (q (w 0x23920e4c2b30392 0x49420381e510da 0x12945f38aa7040a 0x1ddc39343c78566) (w 0xde2203ca0f15a6 0x147e18f8c2f036a 0xb9a290c6af14c1 0x30ba059c2bb0166)) (q (w 0xaee36485211282 0x266c173c6c110a5 0x175436988868a53 0x14e659384308a6f) (w 0x229c29c888108f5 0x2c7a29cc4310002 0x42d980cb022a 0x2e4c44784908197))))) (q (q (q (q (w 0x6ec51b80eb0196 0xaec29c86c1054e 0xaee2908c2f0862 0x14a4360888f0441) (w 0x1cd415d85b50862 0x1abc53082950002 0x14a414a4221985e 0x10c411085d90576)) (q (w 0x35a110c4190d92 0x100408186ab0716 0x14c1e9429589d6 0x13ac24a868908b6) (w 0x2b341c18b1e8577 0x120a1c1c1bb0566 0xe2e1db83e712a6 0xada1e9c8fd1929))) (q (q (w 0x44c03085b31836 0x2c8c0a081470232 0xade29d800a8233 0x125434484eb1655) (w 0xf9e360878f0442 0xe1c0c1802702c9 0xac21a855301ae 0x40c17880a500a6)) (q (w 0x1a2427583a70802 0x1412013c375092a 0xecc14140a587ce 0x12fc50b83430576) (w 0x44409983df070e 0x116c01384dd00a6 0x1254344877909d6 0x29411082990d82)))) (q (q (q (w 0x207c18b8382804f 0x2fca029c1bb098a 0x1b0427f40a584ae 0xe2c6704027804e) (w 0x5140a38ab114de 0x88424a86890942 0xd0c0fe826681af 0x138c08884bf133e)) (q (w 0x1254344862907aa 0x9c40c41838442 0x1b2c11080030d82 0x7f40258aca804f) (w 0x444172899f0686 0x1a24275822b09ba 0xacc1108a4b092a 0x1ec3bc404b8306))) (q (q (w 0x1b04447804b0446 0x104c31085b50002 0x9c360887d0d96 0x9e36486cb0a0e) (w 0x12e080867b0461 0x60e0358c0314e5 0x12c400c847b14c1 0x223c01384950d5e)) (q (w 0x1432111c2210d82 0xa4c08a85b317e6 0x6ec0c18a39146e 0x60e15984710bb2) (w 0x214c11184990f1d 0x88e00086c1004e 0x12e099804b070d 0x21f411080030445))))))) (q (w 0x34c06b42238d82 0x17640dd8a73146e 0x223c40c802700d6 0x411186c1054e) (w 0xd385ce 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,1745097),(3,69825498677273),(4,163),(5,14631420108),(6,16912687156),(7,8560118008750942519336),(8,4705979597358883394684320961953832),(9,70126183936239890450153512),(10,1135033558457819177),(11,2040039),(13,8295763047532366175352370523185173),(15,3911146639523953483801),(17,4630945797),(18,15033172055),(19,1148539965199556648),(20,15034138720),(21,7859002107516982558760),(22,9408884439713913167897),(23,136353804722296),(28,262463238002880236610539167766),(29,1148544363044741160),(30,123615875086331373792002073),(31,4161183751),(32,8265109729449528262695),(34,139649050722388),(37,7969961830870668206214),(39,35738289020960),(40,144291854118739430349744421915759116214290),(41,262474421747321318592607363092),(42,138548666441761),(44,32040334685967704037523481),(47,16913014904),(50,15503564852),(51,97926828689894800309157892),(54,178283314408939000453610389508),(57,84121834545192),(59,110510113611816),(60,171520758076187952856869457416859932631058),(61,3911169164119093190696),(62,84121834528808),(64,42373686160250496016088000366507360297),(65,84122371432488),(67,65289927318514504312086568),(68,110511187370024),(69,8560081975006121230376),(70,963853891664617558),(72,923344037020311688),(73,4219246330294658315468693994274948),(75,123709488275657),(77,138548129308713),(79,74357940935334443680751763),(81,1144037457097556040),(82,14905446628856175140901),(83,1135017063770038297),(84,1135044007710490648),(85,38386973832957083273863189),(88,572010483352567837),(89,2550308883),(91,801735851965055028),(92,136903627317288),(93,29139205824531),(94,544759510679549847462586015892),(95,15503909071),(96,70125593703468927250251848),(99,1139537709519003701),(101,122407318287173207724179460),(102,262463237855265752723526688774),(103,127007888613416),(105,631417128072765112043311145057),(109,382828509992763397),(111,1144053400016183349),(115,138552760934424),(116,25388807397082652425232390),(117,382828510462550021),(119,84122639949876),(121,5608481308422950846488),(122,8523620411),(123,1135024214086041652),(125,86321931657268),(127,4464472393944773500953),(129,117108257234996),(130,1013398437112283152),(131,990910129816969349),(132,35738087759892),(133,1139528367697559616),(134,32988906004525),(135,7822122130718134927413),(139,4381532826993512873827626817757222),(140,2150116177182487069545578698579988),(144,314467601055266502029913276420),(147,144296839291685567187284862469377897078809),(150,262471399174598936929398964252),(151,73753182904654534634020889),(152,47832111587335),(155,851233660249554973),(156,262468980880201815603684622340),(159,314468810350093051878153986073),(161,238718269719232517),(164,314468810091798112895806906397),(165,50583239294995),(166,1139548159443697837),(167,32039928803546089866297350),(168,16912146496),(169,3911146639524423548953),(170,436900846203641888),(171,4381522934052627903213456376086673),(179,9335178530961013309619),(180,4501284810151336230941),(182,292677731925005703811526673069905338859652),(183,16711860310),(184,9076770979996205965462),(185,121504558489665),(187,51130847731741),(188,69826371108911),(189,136901613223976),(190,64986551926765506207555719),(191,5030569956677818536771427964485684),(192,62870636581021727692275848),(193,2454434034649325269478728192565273),(194,572015433302425665),(195,66498484090637877402304657),(198,391851654716334102),(199,7416460413525533196328),(200,572014334193311791),(201,628941248031092350388593606804),(205,311997463706380304295467163673),(207,69822545518599),(213,8052379083746471807875246555832326),(216,71335183493280218613456948),(217,990910129817288852),(220,3578961118363446878225),(222,436899746289295377),(226,53332488618037),(228,262474722835019529689472671750),(229,69823399088004176815374468),(231,2576128482901506729126833940480006),(232,262469584605138265085242023954),(233,106115288473640),(234,27381252195),(235,106115556941876),(236,9076870068535265255449),(237,108311694327940),(238,15638011944),(241,436884902009765913),(244,32038932580270972615303172),(245,572013784034951209),(246,1144052859252678697),(247,1139538264241578024),(248,139101174472756),(249,11073388584),(250,127007888285736),(251,11611185204),(252,11074052148),(253,774709854475821097),(256,2150190453584585897409895756611588),(260,1144030859222229017),(261,69825900986415),(262,572017632728326185),(263,3763527633344072458260),(264,56631359103049),(265,1108012517094187048),(266,1040449724912705576),(267,17614360195764927892965315670062587908),(268,70126183868674899044253736),(269,1116998273119723561),(270,292768064666509353),(271,14295834777),(272,17114497145),(273,9408848405968622395445),(277,8523368657784918974599),(278,40134322102279),(279,69826371133505),(281,55617081703859196289941524),(282,8560118009300832780328),(283,1116998273120534569),(284,1134992878205411381),(285,5838954549),(286,8560118009300698333224),(289,32038895677780574146494492),(290,572014334193319983),(291,50583239565331),(292,262460819708447091989122588692),(293,66498963827611773672071321),(294,5030569956678113684676608525500469),(295,6509764628),(296,139103389163684),(297,102266259734690),(302,58278478610457),(303,32038895677776175495872534),(305,8523595798),(306,73753035303663857673084969),(310,123155503390753),(311,53882311630898),(314,5152266893807543788071336395907125),(316,17114005528),(317,7449518127),(318,8523259926),(319,8781713155605829156916),(320,1135033563357323369),(322,1135025313866244228),(323,10134478901),(324,16040190086),(325,1144053407936053374),(328,70126220906306276447813765),(330,76473634857100590621859892),(333,76775312950216084623114375),(334,85771571437601),(335,139652339761278),(336,11879702568),(338,7969822193993922060423),(339,16911859736),(340,102266460979240),(341,12953460776),(342,11879456808),(343,328791911534084101),(347,1139532216055480524),(350,74357940935341591244529716),(351,136904231075936),(352,833201118925619224),(353,12953264180),(358,46733271146501),(359,574474001996506921287833665669),(360,103916265316404),(361,101715899752500),(362,846777896022474804),(363,9002857885867223318580),(364,1130506872912248884),(365,74357461256934832571056168),(366,9002857882567748780084),(367,139103657705574),(368,17046683735),(373,106115287646248),(374,139103255052384),(375,972891882211819656),(376,101715093651496),(377,1013428127953821748),(378,8302030241950000717958),(379,4464575976736203194409),(380,65289853400911829846237224),(381,9371986438069853077588),(382,572015431222042649),(383,1116998273120534581),(384,262463238002821688166518407172),(386,67076786659347),(387,127008023060646),(389,16913473632),(390,1139537713949221070),(391,572010485164548121),(392,17614096554156082120668584334258864148),(393,127008224485581),(401,876631),(403,32038784983802034472189980),(404,1008892088639037473),(405,729669461564882984),(406,139100906020916),(407,9298059786404153729046),(408,954848889419759649),(409,4686017986907825840153),(410,8523359642335434047541),(411,1139514613868953628),(412,4949482411549683983873408609984564),(413,1139514621251829812),(414,139100905775156),(415,1040449724912492641),(416,123154966519856),(419,2150158270771006118245676999884844),(420,172881056634397473912851360449038502928413),(425,571992889958408224),(427,64987142393719795766599721),(428,2576128482901691196567571035996166),(429,8523595835),(434,14647097636781151133702),(435,2007092),(436,9334881261495541506100),(439,8523395679382079217814),(442,16443416628),(445,846777894210412596),(446,69823350833181),(447,53332421566486),(448,7933059319581075726472),(450,7969862718693315870856),(451,9798992004),(452,32040076413534073967386652),(454,9002839860471584153652),(455,1121517267924459668),(456,106111328223256),(457,9002839860471919697972),(458,109964115820616),(459,1139537714150539464),(461,262463237744544753136515080196),(463,32039854998555396451901444),(464,7822320292946741272648),(465,16980123768),(466,118761014763656),(468,9002857885865545457716),(469,1022420481855488052),(471,33551455035463848864268334),(472,1022418281489924148),(474,954875284611965060),(476,436896997912944662),(479,17046528094),(481,314468809648945633144055562258),(482,8560329651540451844118),(483,3911178174616077434921),(485,9150553418602596302968),(486,574474001885821943895133003829),(489,1000287592114193723623049928733),(491,2039904),(492,968358592548855860),(494,828760198508224564),(496,16711680064),(497,139103724708036),(501,3578997135614385790996),(502,1121531561642491944),(503,14647043593583743614985),(505,2039872),(506,73752776990693435527897241),(507,9335065929424986906676),(508,74357129229057803381416086),(509,7748326147773932134452),(510,16712015912),(512,990910129816936500),(513,8560262138234951237765),(515,122407650382620728362549280),(517,1843267),(518,1908776),(519,436884902144081949),(520,15053020595190753755202),(521,15638257704),(522,128108608430120),(523,954848892909838389),(525,932334193106534532),(526,74659729605326637284753460),(527,65289853441461269392728214),(528,8560118003803140194344),(529,572010484829003801),(530,124257967702056),(533,262471399174598938578800623644),(534,9334881253798960111668),(535,9002857885865813893172),(537,7859159749997756579892),(539,1139535514053419196),(540,468430991934496847),(541,1139527816062410804),(542,1010197459362789708318875598880),(545,1144000075715321916),(546,1139511871331786804),(547,14610573442704201842716),(548,123155503644737),(549,1044952223887433780),(550,7969930299079226761256),(552,10201260056),(554,1139548706783264820),(555,1139494275454263349),(557,9076798001594171441305),(558,968391028141760564),(561,37388858010121230428929840608444923957),(562,16949381114498092921570285866442702854),(564,609136020532996767301737037958),(566,123159597285448),(567,262472305868950137102397882384),(568,238718270792998917),(570,8302025744948517314766),(572,4706073691079214519542133214478432),(573,3911007016939516403716),(575,55616491349509745183883285),(579,74960780054190990072946708),(581,1144019862763773977),(582,427877702889340951),(584,14905446628855235551270),(585,67103352950395507575676969),(587,40134926139417),(588,53331213230105),(589,1112490274037334068),(591,4706058835194243242142126646034496),(594,3355779079),(595,134155586871497),(599,7933005263191407755399),(602,1144053409076199508),(603,139652271947848),(605,1753174),(606,9335124485016370446388),(607,4161183766),(609,4464575972336210157576),(610,29139205824517),(611,1139534415010627648),(612,463918595274121235),(613,15436882022),(614,14362280022),(615,129755525840936),(616,9076811514592278274198),(617,139102582915136),(618,139102583242838),(619,14362329174),(620,1013428127148482706),(621,999917878962077846),(624,8043739796121449824296),(626,9298194888897564319769),(627,7114072089),(630,127008694264009),(632,15101247574),(634,84122438541352),(635,163426221028544491710826340358),(636,140202094542912),(638,76170481055921719178928181),(640,8560118009300697546791),(641,65289115531151080688779397),(642,17113186328),(647,71335183060891221059059732),(648,138548666515521),(649,138551351246954),(650,15717437733653766312345604),(652,628947897159993720095716720790),(653,1148544912935469256),(655,9408848319646087381021),(656,2089024),(665,1567305453124837404),(667,1035934025288327209),(671,9335151509363181977757),(679,9335047910077265846336),(680,69823350833177),(692,572013783632502857),(729,1823994134176776196),(741,1139529467276443853),(765,436895897461628957),(771,68010194880092550667444249),(782,13503588686185123004494),(846,8523726907),(849,8523620377),(851,1013427027301343385),(859,4095645602710534299716),(877,8560329651539981877273),(882,1787965337157812228),(884,32038674262801896899411984),(891,572010485097168925),(892,3350811),(898,252559716987521837668862312452),(901,1783483730447679532),(903,1819512527466643500),(906,3136275284443231625238),(908,9683608100413065772274975696241335942510660435974),(909,3350845),(912,3318085),(913,35738288988177),(915,14942340130748496445506),(917,14610298737421724516418),(918,3318109),(922,712789),(927,1143994578694602878),(932,4095636594410358423596),(934,9371648620262064889941),(936,9335178535360335151292),(941,626467786099326739774585774268),(948,9261310487124506099878),(955,53331616145440),(957,7969880750134456926341),(958,1134992872366907445),(965,69827176546369),(988,1176501089039917271056484411686916),(992,1117012568181407864),(997,76471974546469242857127960),(1005,5839003698),(1008,7969822190145161560199),(1010,16979574880),(1027,8523538485),(1034,8043748802220925706402),(1039,4026966036),(1040,8302025743848535490655),(1043,69823350874141),(1046,9335178535360133562461),(1047,123314344747336099095494722),(1050,5839003701),(1051,990909029500035219),(1057,4362510365),(1063,70126220825214540153864254),(1084,9335043411426850447508),(1089,14905446628854698606621),(1094,69825297104934),(1102,69825498677277),(1103,4362567709),(1106,572010484829167641),(1107,46732801286149),(1110,382838957635182617),(1111,46733271146521),(1112,9408879927867479834831),(1115,69826370846742),(1117,6510272577),(1118,5838979125),(1120,712771),(1123,35737684910105),(1125,15906537556),(1126,572010484694515741),(1129,977365238222078024),(1136,69827176415297),(1137,8523395679932775022742),(1138,3557064724),(1139,1013428677710028948),(1140,262470492037476332793191841836),(1143,7933005284632488460420),(1145,1139529467276009619),(1146,544994385696727110),(1147,977365239832690760),(1149,725165861937872960),(1151,69825498677313),(1152,69825498669118),(1154,572010483352412177),(1155,2072663),(1160,64987179116064012466552977),(1164,69823350849574),(1170,4362485798),(1171,139102448779348),(1172,69825297129494),(1173,1139528917520195737),(1174,16711352344),(1175,69823350833184),(1176,69825498456112),(1178,1787965337627713540),(1179,4026966052),(1180,8560329651540653170750),(1181,4161183782),(1183,139653077254208),(1184,6510092336),(1185,69823350874150),(1187,8523235366),(1188,69825901010985),(1193,83015275585544),(1195,69825498677280),(1201,46732801245209),(1204,139654687866944),(1206,262463238002884740209696759812),(1209,2039934),(1210,436895897662758932),(1211,139103792021668),(1212,382843355278901268),(1214,53332018634777),(1217,69823350751257),(1219,69825297104947),(1221,382841706011574301),(1222,8523137049),(1225,17114824800),(1226,436900846605959197),(1228,65289410570969868984828037),(1231,3557081110),(1232,69823350931488),(1233,139652338819167),(1238,262465353659971569954593120260),(1244,136901614051380),(1245,4362510374),(1246,4464440867097980248089),(1247,9076811516241478590614),(1252,572010485164662857),(1256,1121523864994226360),(1257,8523368657784918950023),(1262,314470321470415540720478142508),(1267,73753072152125359902728340),(1268,139654889914463),(1269,7969822190145161576581),(1270,972894627433259077),(1271,73753035303672658330419349),(1274,1035937873579024425),(1280,127008023036070),(1283,9335151509363249086587),(1284,1139534415213011092),(1288,8523595801),(1289,4160954387),(1292,572010485097603104),(1294,47833453936665),(1297,8523726945),(1303,8523227183),(1304,16980435108),(1306,69825297096763),(1307,22542136057863),(1309,9002984002601856114836),(1311,69823350775825),(1312,3837197511650619736100),(1314,1040449724912705683),(1315,69825296998447),(1316,69823657410009289765077124),(1317,1040453574143418569),(1320,16913187028),(1324,4094124070),(1325,17114652870),(1326,292758717542432797),(1328,1032256),(1330,130857387614409),(1334,572024229395554336),(1337,328785314934104084),(1339,139101711401124),(1340,1040449725718405270),(1343,7674714813513627435144),(1344,1076479072627450006),(1345,139101106602048),(1347,292768063391211537),(1348,2398355985746165424149),(1349,5111771402567281864138860839272596),(1351,14905446628855839596585),(1355,21103644601263457654040081686669410348),(1356,9335151509363249086651),(1357,3800421132488487018521),(1358,8523368657784785150088),(1359,1117012568382709880),(1360,139654888955999),(1361,40878426359450087458611458900663386260),(1362,122408425186410819356295234),(1364,76776087749504215189823513),(1375,8560262138234951311495),(1376,8560262142083443769477),(1377,8486403079601895841820),(1378,468430989316923428),(1379,139103254085696),(1382,56629211316271),(1384,139102583783488),(1385,436895898267099168),(1387,436900845800652817),(1393,6308945939),(1395,16979255381),(1400,134156258173092),(1402,9076770979996407218326),(1407,136903627710648),(1410,9298194951020910813209),(1412,544992184458616854),(1414,16979329088),(1415,626471413061253001856599474333),(1416,15089819494550180372486),(1417,32038969428721474224758790),(1419,1144053406526062688),(1421,29139004497942),(1422,436878302859436054),(1425,292763115857379348),(1426,990910679573217428),(1427,56629211340841),(1431,8523259929),(1435,53332622835729),(1436,53332622778385),(1438,69823350931481),(1440,1040471),(1442,9335178530960543547549),(1445,4362510361),(1448,35738289086493),(1455,103908211408928),(1459,69823350931504),(1463,69823350874134),(1464,572004985794371609),(1468,69825900912665),(1470,118211795820692),(1472,53332622811168),(1476,134156258173124),(1478,114905475432480),(1479,617050326306177060),(1484,4058752127208035762239),(1485,9371914347487110922366),(1490,140204645818432),(1495,262463237744553761983627837444),(1496,274853519207743932435632537604),(1498,69825498456124),(1500,2150158272886700134584118252052486),(1503,9335151509363719110844),(1504,436891499951816733),(1508,1648378493358686257),(1511,47832916992025),(1512,15089914069593136472110),(1513,9076870068535266394151),(1515,9999654948),(1517,70125630574459423940616337),(1522,10133946421),(1523,56629010014249),(1528,382835107062530056),(1532,11879063617),(1533,954875284611965077),(1534,1677885448),(1535,122604069830694),(1536,3837251556495415607321),(1541,17614360195764928003663795611616092181),(1543,3837283095438514528281),(1549,14905446628856040955950),(1550,47830433603591),(1551,262474118076930293647676858374),(1552,14905541226988472623148),(1555,702645111263600673),(1559,17114595424),(1566,15101067328),(1567,1843264),(1569,9076843046387410395302),(1570,139104864944248),(1573,16913473662),(1575,139104864895072),(1576,17114792056),(1577,16644030584),(1578,252559716987521837668862337028),(1580,13758963876),(1582,31435871780652443064893447),(1586,32038895677780574146437148),(1587,88255237579957639766507524),(1591,8781695141206782714022),(1594,2150098845719558045365482201071620),(1599,55616380669045303128760456),(1606,127007888842789),(1610,14905446628856040898589),(1614,69822545518633),(1615,119861063303365),(1616,436884902144081945),(1620,56628405936153),(1625,1144000075715584033),(1627,864776896872185889),(1636,139101643276352),(1637,139103656788032),(1638,139098421985304),(1639,8486403099393105141824),(1640,9371981927318366920809),(1642,8486403077402872586264),(1649,139103656788064),(1650,15944596504584),(1654,16979525696),(1655,544994385696464934),(1660,6510092348),(1675,12684369985),(1677,572010483352510493),(1683,572013781887393833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2579598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1abc1c886c5014d 0xc11180d3004e 0x22c443a40a78442 0x14f40888b090016) (w 0x137451d8081076e 0x13ac22d84010206 0xdd401384950d12 0x112405382210446)) (q (w 0x9e36580a7101e 0x9a040c11b19c9 0x13ac13c40278d92 0x172c11040a78442) (w 0x1e3c07e818681a7 0xc543be876d0a46 0x6a41b98b390b22 0x34c43e8819069a))) (q (q (w 0x15e42aa8221092a 0x9c2be857b0016 0x35e080838681a7 0x71c080c38102ca) (w 0x74c59c876d0106 0x1b0443e878f010e 0x155411080a701a6 0x144a053c0270af2)) (q (w 0x29c09d86c1111e 0x1eb402b809081a7 0x46c3b68b1b028a 0x1b0443e80551672) (w 0x1554053813b01a6 0x15f42bd800b0af2 0x327c0d94091804e 0x46c0a080c5014f)))) (q (q (q (w 0x15f42bd800b0a92 0x882069c221004e 0x15f42bd800b09c2 0x402048c091004e) (w 0x13ac0cb829d0106 0x31429180a68203 0xd1a053ca730b22 0x147c5a88a5d051e)) (q (w 0x148c12587ad0a4e 0x14840d485910eee 0x15e42aa878f111e 0x15ec00586c1084e) (w 0x411080270afa 0x59636082a70122 0x8840b281a3014d 0x9c2bd857d0aaa))) (q (q (w 0x24ac3d140a78122 0x30ba0b2c31f10fa 0x29e0138579014e 0x214a0d9c0030efd) (w 0x2c24a821f0b96 0x29c013857d0af6 0x6ca0e3c22109d6 0x71e0e38221014e)) (q (w 0x214a111c1a9196d 0xc0e380a701a6 0x34e0e381a30442 0x34c11080a708d9) (w 0x5aa013c0270af2 0x1eba053c195016a 0x2d640d88650bf6 0x1cfa069c74d10c9))))) (q (q (q (q (w 0x22720b5c0ed01f2 0x4e20cac79d0742 0x4e62c9846107d2 0x211442a88cd0f39) (w 0xddc135893a838f 0x1c9c1888c1b06a2 0x2984118c0271126 0x1654295882f0036)) (q (w 0x142c2b280271126 0xd3401f42678b2a 0x56c0e9881b04f3 0x1cac0d5803502d6) (w 0x23c5cd88930ab6 0x20c0df82ad015e 0x11ac23085850ede 0x2b4c013826708be))) (q (q (w 0x8c413c8b10815f 0x1184292882f14c2 0x2b4c05785930b22 0x9c44988650f22) (w 0x1b4c40940af8002 0x6ae2b380ae82d7 0x2a5c6108a4706ed 0xf0462e42318e4e)) (q (w 0xb1c32186470c3a 0xde458884a304ae 0x1644118831d1646 0x118439387470822) (w 0x8c65698a190b26 0x99e4728c65103d 0x2541b080a704c5 0x20c0df82ad015a)))) (q (q (q (w 0x25607a81750eba 0x3b41c3804d0465 0x23c142815b018a 0x1db40418a7f015a) (w 0x74c15581c10da6 0x164c22f8a19012a 0x20e369878e809b 0x1be4118804d0ef2)) (q (w 0x164c23584610822 0x286456981ab077e 0x1360578001004e 0x218a047c85d0309) (w 0x134047880b0da6 0x54a026c001015e 0x25600080271126 0x2542b383bf0271))) (q (q (w 0x2b4c0a3806100b6 0x134104802701ba 0x614404404d804e 0x213440e88530da6) (w 0x136026802710aa 0x9c44d86d30169 0x29e0268567012b 0x1e5c057c6d30f59)) (q (w 0x29c1df89950462 0x1340138001012a 0x219468d879e814f 0x1b4c40540b5804e) (w 0x1340538863016a 0x136013804d038e 0x1e2a053c1a914c1 0x13205ac6010bfa)))))) (q (q (q (q (q (w 0x96c19241398352 0x1c6c00d881f11ca 0xd7c13d86b88037 0x494232826682a7) (w 0x9ec30b888d007e 0xd6c511836104c6 0x6e1ad801b105e 0x9c2c58587077e)) (q (w 0x134053800102ea 0xfc5dc415b8272 0x6ae1b082671202 0xd6c0a981c788ce) (w 0x40ba85670b1a 0x223a053c0a71392 0x56c053820982d6 0x214a053c139009a))) (q (q (w 0x6a4404815b8da6 0x22b2053c04d014e 0x44423f4231946a 0x69c13182670ec6) (w 0x54c1ad885d032e 0x6a42b3880b03a6 0x21940ba804d0f02 0x1340d18027014e)) (q (w 0x68e0138cb2814f 0x69e02680a70ace 0x162c2c387a70035 0x4e400083a102ee) (w 0x6e02680a70346 0x16343ce8461038d 0xefc0a4835b02a6 0x6c0008027034e)))) (q (q (q (w 0x13405381390346 0x6e02680a70662 0x182c0f78213161d 0x2c3a026c3970cea) (w 0x19d430580a783de 0x167c026889a8273 0x17440138cd10d16 0x25da026c0090036)) (q (w 0x2d40c24153977e 0x136000804d02ef 0x2064004854f0271 0x167c3458213017e) (w 0x6c02685d1199e 0x18545e9888c8273 0x167c2b38a2306c2 0x69e36982808347))) (q (q (w 0x1a2c0f7c5d10345 0x6c5308139034e 0x25604a804d809a 0x38c287860b0501) (w 0x38e2e88ac30a5a 0x1a2c04a82b303de 0x6c159804d01c6 0x216c34581a2809b)) (q (w 0x13443288450ba6 0x6e013801b0ba2 0x2152026c0010309 0x7841924095832a) (w 0x27740bc88e881c7 0x17410382248273 0xb2407182ca80bb 0x1ebc2fd8a6081c7))))) (q (q (q (q (w 0x656449847a82f3 0x229c00081a3804e 0x69e00081770036 0x6ac25184610d6d) (w 0x14ac51180f504ce 0x298410481ab993a 0x5d400d8001034e 0x5dc45381a2834f)) (q (w 0x71c0e241a38002 0x32740e2c9c901ea 0x288a0e3c17514c2 0x68c53081c70bfa) (w 0x68e00d8001034e 0x214c66488a708f5 0x31d20d3c84d0002 0x32741a7821d007e))) (q (q (w 0x6c0d181a6838f 0x229c000847a8347 0x1e9c0d5852d0f4e 0x401380d30a5a) (w 0x71a0d3c1a30036 0x22740e241ab816a 0x229c12381ab193a 0x91c0bc81ab0412)) (q (w 0x229c0008027034e 0x68c04a81a30036 0x158c35c4095804e 0x186c35c4179869e) (w 0x10f20d1c34f0ac6 0x4245e888e908c2 0x2b320d3c81f063a 0x167c05341c58566)))) (q (q (q (w 0x29e00484130c16 0x9a40e288850cea 0x1b3c41c888b034e 0x69e29185250a56) (w 0x68c417819f1621 0x3445da82c50786 0x1b3c41c888b034e 0x5e64ee817881a3)) (q (w 0x5e44428b8d1539 0x222c60d88e9154a 0x5e618e80891072 0x8540bc81c51109) (w 0x23dc4288bb5062e 0x25f43c681a901a2 0x149429586cf0982 0x4e2068c6cf188a))) (q (q (w 0x1ae209cc567047e 0x59a0bcc5630c2e 0x158c0aa41678cc6 0x67e41c888b025a) (w 0x68e4288ad70ed5 0x1b0444c83551201 0x28430c86e8834f 0x68c35c831d062e)) (q (w 0x222c2b38bb51262 0x24ac3c683550376 0x28643086c11132 0xc5c0d1c2710e91) (w 0x2ed449886b9063a 0x1024050856706aa 0x5d442881a7033e 0x2264495878d0376))))))) (q (q (q (q (q (q (w 0x28606888610d82 0x2820cfc3130f81 0x1b3c06888610006 0x1b0468d88988143) (w 0x1b3c05080d18f56 0x93a0d3c8970143 0x716291838f018a 0xc5c0bc813911d1)) (q (w 0x14945da8355063a 0x71409cc8630a56 0x5c443888f107a 0x274409c41c592e6) (w 0xff44b981c50152 0x5c443888f107a 0x67a050c0a1034e 0x2a3c49840a9817e))) (q (q (w 0x24c209cc5350e5a 0xd5420486b90346 0x4e428480a8833f 0x2ed418e8317033e) (w 0x222c62888990ace 0x2a605088850942 0x5e4480842b0b25 0x22642b381bb06aa)) (q (w 0x128441c888b18a2 0x6ec24340a98152 0x28405480d50006 0x176c305812e8153) (w 0x25f4430412f8b3e 0x24ac06840a98152 0x2a43c68861112e 0x4e6482876a81a3)))) (q (q (q (w 0x2ed41da8315030e 0x182c5c488990066 0x225c33a8a310d82 0x2b020bcc0c50942) (w 0x29141158387171a 0xc543ad84f3079e 0x17940d48bb50ace 0x148c0bc86c11132)) (q (w 0x2a43c688970142 0x2a6068852d0f56 0x2e240ef839912f1 0x225c33a8a310c16) (w 0x2a644280a901a2 0x8ba0bcc1bf1221 0x2ed418e831713ba 0x225c36088991072))) (q (q (w 0x2a4068852b0a4a 0x5c36788868153 0x349c44d40d18152 0x2a406886cf0d8e) (w 0x2a61eb80a18142 0x21ec068c6d1112d 0x11d2050c0a90142 0x205a054c5750aee)) (q (w 0x14743e0419f8dba 0x225a0d1c17109ba 0x71605081a799da 0x1b640508ced1031) (w 0x14f400540a1838a 0x255c44c41c58a96 0x81e004825283df 0x106a104c0090675))))) (q (q (q (q (w 0x2440a422f8012 0x91e0048a488467 0x5b2127c009161d 0x240ab416d8012) (w 0x94e00483f482af 0xcaa134c00911dd 0x2415442798012 0x26004801084f7)) (q (w 0x1ab2008c3cf059d 0x205a140c69f0a2e 0x3b427a42838d96 0x55a142c16302be) (w 0x23fa0abcaa3093a 0x31440d388990142 0x182c29f429990f6 0xf24226429d8cea))) (q (q (w 0x1b92154c4f308e6 0xa62095c12b024a 0x6a40f740d181a2 0x8bc09a817083df) (w 0x1de436c848a845f 0x34436380d10db2 0xc2c187889a8533 0x344050892d0d9e)) (q (w 0x28606886c70532 0x1b3c00a8b271111 0x1b1c05c83f3002e 0x21ba00ac0d10142) (w 0x5401740a19682 0x744163402f902e 0x2e6159812906b6 0x31ba068c0f101ad)))) (q (q (q (w 0x20d443740d78c52 0xb2a017c02f002a 0x1e1a066c2c7019a 0x39c42940f1843e) (w 0x1334403896881cf 0x133441a802f002a 0x5601786c7002a 0x83a017c1b30f01)) (q (w 0xfc60f40ab8156 0xa6654482c88253 0xaee00a809510c9 0x221a165c0d507d5) (w 0x241c3d042cf85be 0x1b5440942df8f5a 0x17f4449888f0f16 0x1b5440642e78c02))) (q (q (w 0x2dbc08a81c68623 0xc4e2638862838f 0x16cc033c3c100cd 0xc461888870863f) (w 0x2a64df85450151 0xc961ce81e512f1 0x21ca195c1910231 0x254439433189f2)) (q (w 0x54110886510fe 0x1b54273881a8677 0x5427880271136 0xd1e0c288108687) (w 0xd46444802710d1 0x12d2097c675025d 0x244438435f8d82 0x6c43f40919136)))))) (q (q (q (q (q (w 0xd7c25082210516 0x24600a83e50122 0xd7e44d802710e1 0x541a880910da2) (w 0x2dc461f4091965e 0x24422b80ab10fa 0x1a1c31081d88157 0xb3c20980ab1136)) (q (w 0x24604884c108ae 0x220400086d3068d 0x76626588748157 0xedc50040ab8156) (w 0xe6411289bd03fa 0x182c5188b8903be 0xd1e03585d90cea 0xdd605580150122))) (q (q (w 0x9840a683b70ed1 0x7ec2a689bd03fa 0xcc42b8399044a 0x4bc2ed8b8903be) (w 0x167c33a860b1462 0x1e8400a806b0bb2 0x2441ba82ed0596 0x218a019c6d10156)) (q (w 0x1a055c015012a 0x14242208467025a 0xe6464f89bd181e 0x19ec0e2810704ca) (w 0x405f859f0bb6 0xb2c3d68887111e 0x21c443e80ab0942 0x5404885d90066)))) (q (q (q (w 0x254c054400787ca 0x1ac61f82390342 0x261c07140a990e2 0x6240c587170462) (w 0xc940008199126a 0x1c5403580dd028e 0x3740a381a110c6 0x1a2c03580a910c6)) (q (w 0xcc443800710e2 0xd1c1a840078122 0x54048800706be 0x21cc0c184f88067) (w 0x401982ed10d6 0x54003835f0122 0x54003835f0da2 0x27a41578120800f))) (q (q (w 0x13043578001023a 0xcba019c00708ae 0x115c04883e50246 0xcc44d8993000e) (w 0x2032003c00708ae 0x21fa019c81b004e 0x1402048c867004e 0xc0c52c81df04f6)) (q (w 0xacc13382c911ca 0x2ae5978a608153 0x5da071c2b31815 0xcac2a841078002) (w 0x2d400a85d30342 0x47600080070156 0x1c842d983ef00cd 0x1c8418f40678e16))))) (q (q (q (q (w 0x174c033870e8243 0x6441b1837680cf 0xc5c00a85d300ce 0x37405a81a1167a) (w 0x2cf2033c0c901b2 0x2ac08e8067063a 0x102c4144067800e 0x19e055810700ce)) (q (w 0x9c437f8c670b79 0x85a08ec5b304d6 0xdda096c2b3159a 0x4644b68113023a) (w 0x5040a3805b00c2 0x21fa02dc0150ba6 0x68402d4061985e 0x16c0d08b2280b7))) (q (q (w 0x224a02dc0ab000e 0x16c089c86b004e 0x210202dc01500ce 0x328208cc825004e) (w 0x306c49b81e3014a 0x1840dd822d0b66 0x44c1598343159a 0x32406c80150232)) (q (w 0x2ac033811900b6 0x5202dc015000e 0x2b4440c40618666 0x540cd8a6080cf) (w 0x16c4608061014b 0x33bc09f405b800e 0x174c0008015040a 0x1ac5fe4061802a)))) (q (q (q (w 0x48438740ab80b6 0x1ac00a80010ba6 0x46606480d901ba 0x89a08ec06114c1) (w 0x174c08c8201051e 0x36403580150002 0xc5c4d641198192 0x364000811d0232)) (q (w 0x46600a80610226 0x784600829314c1 0x174c05580610232 0x18602d8015000e) (w 0xf401281b7187d 0x15a42af841108de 0x454d8429024e 0x23d42e980ff0872))) (q (q (w 0x40528015077a 0x1e003805b00c2 0x1bdc55281550e4d 0x96c472403d9782) (w 0x6d401e405b903e 0x1e443c4804c807b 0x1c0414061804e 0x2382041c0070ef2)) (q (w 0x2961a78b6f091a 0x2ae18e810d16cd 0x1e0a07fc6d10f1d 0x1c041801500c2) (w 0x20e00386d10f0a 0x1e3a086c6d10f09 0x1c22880070106 0x20e05f830c800f)))))))) (q (q (q (q (q (q (q (w 0xb2208cc549056d 0x51a08ec2b50636 0x219a01bc141006e 0xc4c42c41218622) (w 0x4be2a68878824f 0x21cc3d7885510ca 0x4840138b16827f 0x2df442d414d86be)) (q (w 0x250a0aac84b059e 0x9220c1c34f0252 0x4a449d41898212 0x42440f818906da) (w 0x7d441b83868213 0xd7c36980328253 0x21e20c4c015165e 0x5042c880c50a46))) (q (q (w 0x29e452581110aaa 0x1db436887648323 0x23940ef8235055a 0x28bc1bb81b7027a) (w 0xa640fe83170306 0xd3c4a18b6f05fe 0xdac00a868d0566 0x6240c281d90826)) (q (w 0xd2c0dc806c827b 0x51c08480370176 0x13140c8886501ba 0x5401388550376) (w 0x1f9426a801506a2 0x540c4813d06be 0x50c62a4037800e 0x444182899f17e2)))) (q (q (q (w 0x155452584e310ba 0x1a2c32584890d66 0x21ac08982b3079e 0x17f42ff8881109a) (w 0x1c01b86010482 0x15544274037802a 0xd3c4a183cd03fa 0x2ee4be886480db)) (q (w 0x219a01bc001006d 0x6340a241098da2 0x9cc3828c1d0086 0x2f3c06c80c9133e) (w 0xdc460820f0246 0x216c09787a4806f 0x10e06280dd01aa 0x37406a8b2f027d))) (q (q (w 0x1304003805b018a 0x4be01b8015004e 0x542608b2f06bd 0x302097c12f027b) (w 0x13e418e893703be 0x37442b8b2f10e6 0xcd420a803700b6 0x4bc16780c7000e)) (q (w 0xd40e281288183 0xb7c0fe870501ae 0x36406a80c9133e 0x105411f820f0246) (w 0x2d0444d8a51107a 0xcd40608871059e 0x1c01b812f059e 0x7940e38cca806b))))) (q (q (q (q (w 0x212c1a8804311ca 0x400a84c11102 0x1b543518848806f 0x5401388551012) (w 0x11c40e34043800e 0x215402180010566 0xd400a8027109a 0x128417d4043800e)) (q (w 0xc1a060c015004e 0x7c12f8935088e 0x30443288af12c6 0x44c000881b029a) (w 0x54260802708e2 0x2cbc08984e70566 0xd400380370086 0x4fa00fc0150982))) (q (q (w 0x239406280dd01aa 0x1c00f81e1165e 0x5401384c1006a 0x3234472401f827a) (w 0xdc06c847a806f 0x13e4110886b104a 0x2cbc00a80c710e6 0x7c1678335006a)) (q (w 0xc19a4035800e 0xd45288007059e 0x2cbc42a401f803e 0xd600a8847004e) (w 0x47c08a84c5175d 0x2c740d7811d00b6 0xd201bc00101aa 0x2a2021c0070006)))) (q (q (q (w 0x1a3417f880b01ba 0x10c0ee86d3002a 0x82c01b8007006a 0x24ea01ac01f0566) (w 0x5ac01a40378b6e 0x5402180270176 0x7c654890709a6 0xdcc18b812c806b)) (q (w 0x2d41a78b6f0156 0x37409f40438002 0x10c0898053018a 0x6ec46384c50002) (w 0x1c00a80270982 0x2112021c035003e 0x38a054c8470e6a 0x2b34000831d062e))) (q (q (w 0xd1407140bb8566 0xde41b9893704ae 0x40dd80530176 0x21aa029c2b3159a) (w 0x14e02980bb8646 0x14a060c2210515 0xd601a801f0086 0x482021c2e710ed)) (q (w 0x5340194053920e 0x14c2608b2f018f 0xd601a8b4b002a 0x162029c907108d) (w 0xd7c2b0888f00aa 0x5400f8035165e 0x1565d2887c803f 0x15411c85450c0d)))))) (q (q (q (q (q (w 0x226c110801f10fa 0xd44298b2f06be 0x215200fc015000e 0x1e8201ac847004e) (w 0x204202ac7af004e 0x3fa02cc5d509da 0x18400a40c9803e 0x333400f80c90f0a)) (q (w 0x18600f87830f1e 0x7c0038735005d 0x13c4014400780c2 0xe1c473809e803f) (w 0x1254103822b01a2 0x13bc33d81f5019e 0x1a2c2cf8213017e 0x1ae423e8820805f))) (q (q (w 0x70c17a86150016 0x4443d685c709a2 0x250c5b7898b03fa 0xd3c159806d07b6) (w 0x1b4440c835f10c6 0x167c05f802f0dba 0x1c277868b002a 0x13d42818386805f)) (q (w 0x74c1428133026a 0x764209802e80c3 0x184003402f803e 0x310c1cb80a680c3) (w 0x1e8c0fe86751256 0x104c413894310fa 0x1a2c04882150b3e 0xbc003802910ea)))) (q (q (q (w 0x1b4c43e409f802a 0xbe017809f101e 0x31407e877d103d 0x2d04017409f800e) (w 0x32641a802e814f 0x29c06486c9127d 0x22ec053c02f004a 0x1ec05340c98b6a)) (q (w 0x542da80c90226 0xb1c07482c880f7 0x238a064c0070276 0x268c067c4eb092a) (w 0x60c13b86b90aaa 0xfc05a80c9062e 0x44468d80ab1232 0x16d40538007097e))) (q (q (w 0xd3c35782b30942 0x87c003407b80f6 0x186275806081ab 0x2d0406bc07b14c1) (w 0x12e4291889c81b3 0x12543cb822b01a2 0x203433b892b09d6 0x16d405380071032)) (q (w 0x1ee06c80d700f6 0x1b4c0e0806110e1 0x1ec06c80af000e 0x2be13b83ae80c3) (w 0x24ec480852f0eee 0xd84511889d033a 0x3760538001108e 0x24ea071c6d300f5))))) (q (q (q (q (w 0x2f041b08a23015e 0x1bdc07188530eee 0x29c04381010002 0x5d400381d309d6) (w 0x36403d806101ba 0x1c10f85b501ae 0x42c0c2828a80c3 0x8840008a510176)) (q (w 0x5403085b5014e 0x2be10a801a80f7 0x16d4053800700f6 0x294203dc01500c2) (w 0x2bc030807b0da6 0x1842da80a7000e 0x20d440c4061802a 0x1b2c444407b920e))) (q (q (w 0x1ec1ca821100c2 0x29c36e8028814f 0x1c10f84d700f6 0x132053cb4100f7) (w 0x118c0ed40af90d6 0x13ec12986a711e6 0x4ac00c804d10ce 0xb7c06483170e16)) (q (w 0x209c0558b6f007e 0x1c000880d069e 0x21c433b886b0942 0x21a403d82b30416) (w 0x1b4c00a8061014e 0xa7a03dc0a710e2 0x54030807b0076 0x2bc43940a79682)))) (q (q (q (w 0x18403d803b014e 0xee053801f002a 0x2944053c6d30215 0xde201dc07b0076) (w 0x1540da840f03d2 0x84449835f1256 0xcc13a8937103e 0x9c24a800709d6)) (q (w 0x8600a803b0982 0x840488a0906bd 0xcc13a881f018a 0x130424a800709d6) (w 0x8600a803b004e 0x2c4c39581e70dc9 0xfc30b89dd024a 0x3d413186f71702))) (q (q (w 0x88c1b085671446 0x82c40c892b0f2e 0x440888130566 0x84030803b000e) (w 0x1ee010800102ee 0x2c92057cc3d101d 0x594368809f09fa 0x209c5b7803f0192)) (q (w 0x13ac25082b3069e 0x2bc01d8495000e 0x25e2010c02100f6 0x22c01180e503be) (w 0x49460d81dd0b66 0xfc1b9828d03fa 0x25040d489bb05ca 0x1c0448001069a))))))) (q (q (q (q (q (q (w 0x22241598acd1126 0x54030803b004e 0x6c013810710ca 0x1ee00a80210076) (w 0x93420881971701 0x99c08880c51622 0xfc48081490c2e 0x159c51180f505ca)) (q (w 0x1c000868d06c2 0x8440588130036 0x204440d82b3048a 0x18401d802700f6) (w 0x3b4134407b802a 0x12041268999089a 0x1a3400387ad0386 0x21f404fc03b002a))) (q (q (w 0x35e01d800709e6 0x22c14682ad0681 0xf0c0ef86d103ba 0x1c04480d7124e) (w 0x91441380b50042 0x130403d802f0566 0x4944a181fd0222 0x1e2a045c03b16de)) (q (w 0x12a41f886410b72 0xb142d98023003a 0x1ee200ec0011836 0x26841b88699034a) (w 0x74052c0a5059a 0x2d443188530786 0xacc12289430156 0xd3c01f84c1005e)))) (q (q (q (w 0x35e01d8b6f024a 0xd3c01f80ab0149 0x2122052cb6f024a 0x29400e80d98da2) (w 0xf0c1a7803f1286 0x91405a8b6f024a 0xec260802f0566 0x8404580d7124e)) (q (w 0x7603d80af00f6 0x1ec010c7e506bd 0x5401d84c1003a 0x27c09984d8803b) (w 0xbc2e988d310fa 0xec2608015003a 0xc5427b407b800e 0x14fc0558b6f007e))) (q (q (w 0x19d430583a508f2 0xacc2e880010f46 0xbc2e988d3069e 0x22401d84c1002a) (w 0x7403d86d1000e 0x364429407b820e 0x41c01785d300f6 0x5400e803b0982)) (q (w 0xdc511402f904e 0x2a0c030881106c2 0xbe00e802f1032 0x262c02a8d170a7d) (w 0x13041af86750c16 0x8415980150076 0x21941d282a90016 0x334410f84f30112))))) (q (q (q (q (w 0x1c00e802f0066 0xec01384c100c2 0x7f40c7401d802a 0x2240e983611276) (w 0x1b4c5454021800e 0x197425c80c30a2e 0x107c23483870c9a 0xd84172811105f2)) (q (w 0x12542c182b300c2 0x13ac04380d103a6 0x1c00a803b0036 0xd7a00dc01d0042) (w 0x7401d84c10da6 0x1eb200dc01b002a 0x21f2010c7a30daa 0x1b4c017c36b187e))) (q (q (w 0x1e9200dc01d0036 0x7600d87971a4e 0x15542c9845f05dd 0x3b407c826909b6) (w 0x1c0b1819702c2 0x6c00a868d0436 0xee68d880a806f 0x158c4098023073d)) (q (w 0x17ec50c8595095a 0x7401d852d132a 0x65c1f280d5006e 0x86c0b080c502c6) (w 0x1c00d80150d1a 0x224c02d83c6803b 0x314013801d1112 0x54346821b02c2)))) (q (q (q (w 0xffa00ec0070036 0xdc087877b171a 0x86c0b1819702c2 0x29e400d80150d1a) (w 0xdbc2aa83cf148a 0xca00ec01d000e 0x6413e889308f6 0x4440998135070e)) (q (w 0x13040038001003a 0x7600a801b004e 0x6c08389491021 0xe1c0038a450047) (w 0x1c00e807f00ea 0xcc261876e806f 0xe1c52280371112 0x15c042807f00ea))) (q (q (w 0x9c2608007003a 0x10200ec0150036 0x24440789431a4e 0x5400d84c1003a) (w 0x16444f683f0803b 0x15541db8057032e 0x33c57a816102be 0x125411580d10d16)) (q (w 0x41c4048287000e 0x5400d868d0436 0x202a011c01d0046 0x8c04a8037811e) (w 0x8e00e80150002 0xcec24a827519f1 0x130400380230066 0x7600e8015004e)))))) (q (q (q (q (q (w 0x12a4299826f0711 0x6ac247814b03aa 0x216439c88a706ca 0xc5c0b28bd10e16) (w 0xd3c4138203043a 0x2ac4a18c9d1a4e 0x24440788770566 0x6c26080070002)) (q (w 0xdc15d4023802a 0x7427584f3012a 0x9c00380010046 0x2dbc0ca401d802a) (w 0x44409983870032 0x1a3410d815f0fc2 0x54013801b0002 0x1c00e81c309de))) (q (q (w 0x1b4404d801a8033 0x1a3410d816300de 0xe1c09a81c309de 0x3b407c80150036) (w 0x6600e8019000e 0x4140f28bd702bd 0x209c1aa872308f6 0x2f9400d80070002)) (q (w 0x2d4346821b06aa 0x1c27780150036 0x210c02a4023803a 0x6400a84c10046) (w 0x155451a81ce8033 0x314123881f11ca 0x494408815f13d6 0x12941728be70222)))) (q (q (q (w 0x1a3410d82b306c2 0x1c00e84ef0002 0x9c00c881b1026 0x160c47d80150036) (w 0x7600c8007003a 0x73c34c831b02d1 0x129417281c9024a 0x6c00082b306c2)) (q (w 0x9c40d88130047 0x6400e8797002a 0x1d402383568033 0x6c00380150092) (w 0xd41ed806c803b 0x130400384f313ea 0x5400d85d90ba2 0x22244408184806f))) (q (q (w 0x1464345803b90ea 0xf4426d8405089e 0x17542e880270002 0x1c09a801b002a) (w 0xa6c4fa4041803a 0x54013801b0082 0x27d2020c007026a 0x4ec24a89d301e2)) (q (w 0x4d400d80150baa 0x70c0204049800e 0x58c0b08049082e 0x1c09a801d006e) (w 0x542ea8886803b 0x401d40378036 0x174401382910077 0x6400d80150baa))))) (q (q (q (q (w 0xd442681848083 0x10402ac8490093 0x642ec84c10002 0xea020c0150036) (w 0x1c03f8387148a 0x6c00a85d5004e 0x1764260800100aa 0x214a02dc01b002a)) (q (w 0x29141c340618da2 0x72c02a406d80fe 0x402d803b0082 0x17542ec80270982) (w 0x54346821b003a 0xee00380190036 0xda008c0110395 0x6c00a85d519c6))) (q (q (w 0x1840368010806f 0x1c01d8583006e 0x86c00e85d90ba2 0x6400d80150d1a) (w 0x13cc02488d28023 0x130400380010022 0x5400d80190bb2 0x9c19f881a8023)) (q (w 0x16440785d51022 0x6c00c85d91012 0xe12008c011002a 0x1dba00cc007082e) (w 0x239200ec027166e 0x3d440f8c9d18ca 0x70425780c5003a 0x441b5801902ea)))) (q (q (q (w 0x87c00d8555077e 0x17bc202845f157e 0x136c00a802700ea 0x1c27983d1026a) (w 0x2444a488748033 0x6400ec01b002a 0x252400d40198982 0x7845208936806f)) (q (w 0xdc44983c7040a 0xde00a801b004e 0x57412c80570451 0xe1c49b80ed0486) (w 0x4940e08999039e 0x98c3d2803f0222 0x3d40118361193a 0xdc44488810ace))) (q (q (w 0x1304000801d0032 0x1c279801106d6 0x6600a801b004e 0x91c28c845914c9) (w 0x1a2c2798005026a 0x17942014005879e 0x1b45228387079e 0x9c00ec4f3000a)) (q (w 0x1b7400c8007002a 0x6c29b80198022 0x100a01bc011002a 0xf3c002838700da) (w 0x13cc0138037148a 0x5400c85d1000e 0x42002c0110dba 0x9c0f680198da6))))))))) (q (q (q (q (q (q (q (q (w 0x33a01bc0150036 0x34434581710326 0xee27584950456 0xfe00384eb0095) (w 0xdc00a80270075 0x8ac01f803b800e 0x1c2758037092a 0x92c010403f8b06)) (q (w 0xb9c00585410046 0x5c4067803b0aea 0xdc24a868b004e 0x54063800709d6) (w 0xfc260801106d6 0xdac26080c7050e 0x8601f80150022 0x12fc09287190191))) (q (q (w 0xd8425280f504ce 0xacc003813b0046 0x2174011c01b193a 0x441b582bb012a) (w 0x8400a8027000a 0x6401780108043 0x56c00840198042 0x6c00c85d9000a)) (q (w 0x6140114005802a 0x1403340118002 0x1b0402688728033 0x94c1764021800a) (w 0x21c416f86770042 0x1c1a687db16a2 0x6415980050176 0x5400d868d0436)))) (q (q (q (w 0x2ec25080108033 0x33438c4011800a 0x2b8c0e8893711ca 0x22f411d856106ba) (w 0x6c003813b0002 0xcc415980050176 0x6c00284a50022 0x641b582b30942)) (q (w 0xdac40381208023 0x1b341704021800a 0x4401481210042 0x46002801906d6) (w 0xa40008185014d 0x14528828b0176 0x6600a80110442 0x294406f8005003d))) (q (q (w 0x4411080190b06 0x14a008c005002a 0x17640028007043e 0x39c00d80150022) (w 0x6c00a80110bb2 0xe6a003c0070276 0x7ec49d84bf04aa 0x229c1b080f5075a)) (q (w 0x442b83e31462 0x442ea82cf0176 0x140038a510182 0x90a00cc0150036) (w 0x7ec05c80cd04aa 0xf141a78359075a 0xf8c5188ae306b6 0x642af89390262))))) (q (q (q (q (w 0x2ec2e88001193a 0x6c00885d5059e 0x140038a510182 0xa200cc2b3002a) (w 0x1452880190da2 0x17640544019800e 0x54003801b0022 0x25da002c019000a)) (q (w 0x7cc20682f10762 0x81408b4007800a 0x563d28011869e 0x55400cc34f03d5) (w 0x6e00281030942 0x1bdc01e8c950691 0x16542338353016a 0x400a81b50036))) (q (q (w 0x10fc291892b09d6 0x1400684010232 0x19743558432802b 0x540228b9b02e2) (w 0x125427581030942 0x9c00684010232 0x22743cb4015800a 0x20c00380151036)) (q (w 0x24ac22e82c30206 0x34200853b0a46 0x8ba003c005004e 0x7cc178802b0936) (w 0x117424a84eb0206 0x4443a4015800a 0x20c003880f10fe 0x9c29d83f709d6)))) (q (q (q (w 0x342008119002a 0x18f2003c0050586 0x279c3b5847717f2 0x268418a8433147e) (w 0x205c24a8005036a 0xf2c0b88a810cba 0x1b0436787ab1132 0xb0c08183670c16)) (q (w 0x100408c80151256 0x14275849508ba 0x26e43428294802b 0x5443d401b800a) (w 0x1c002801b07ee 0x132003c005001a 0xb0c568801f0176 0x14003800d120e))) (q (q (w 0x1c006890709aa 0xcf45a24007800a 0x1415e400d800a 0x84c2128c9f040e) (w 0x1a2c2cf8065017e 0x1e3a00ac00506ce 0x6e1af80070d46 0x6c00384230f1d)) (q (w 0x13241bf80788043 0xef450e834b1732 0x8e09183b90ba6 0x296c22985db0059) (w 0x20f401182cf0a36 0x6c26080070f1e 0xc42980211136 0xe450980508037)))))) (q (q (q (q (q (w 0xdcc190892f145e 0x214c010c34f035a 0xd7c17980970f5a 0x223c41e878f10e2) (w 0x1400d887d000e 0xccc36d82ce8047 0x1304001840d10a6 0x1c3c78023069e)) (q (w 0x226c00d89928057 0x1b24554402b8056 0xc42984e50bb6 0x1e3c011801b10fa) (w 0xe1a00dc02b000e 0x8f402380f7071a 0x1034155844b046a 0x1417581f306ce))) (q (q (w 0xae00d80239032 0x21f417980810f59 0xc429806b0d46 0x1c1af88710f1e) (w 0x542015c0050056 0xdda00dc02b0036 0xca401e80b107a6 0x343b88ccd069e)) (q (w 0x1e1466a87870cbe 0x182c206801512ee 0x1e2400081f30da2 0xc3bf80270f22) (w 0x6c00289070f06 0x12cc2194015800e 0xdca015c0050d5a 0x203a016c34f0652)))) (q (q (q (w 0x34368802d0d46 0x199c01581f1062a 0x133c20689770cbe 0x141b381f30c16) (w 0xcc67c8090805b 0xac18a81f1005a 0x25dc267865f0cce 0xd9c368860b081a)) (q (w 0x1c00281f3120e 0x6ca00ac0150036 0x1a8c051402d800e 0x9c25086d1096e) (w 0x3332016c01b005a 0x9c3c88789009a 0x1c08680070036 0xb424c802f8036))) (q (q (w 0x10ec3d14037802a 0x1a341b58021046e 0x21fc58680050002 0xdc02180070da2) (w 0x9c00a802d005e 0x241c04640218036 0x9e00380210036 0xcc4016c1bb092d)) (q (w 0x540018053004e 0x6c48380210f06 0x6c4838109000e 0x5ec1f640158042) (w 0x8144c1401b800a 0x13a4342801b0043 0x1c3c78017110e 0x312c40c8015112e))))) (q (q (q (q (w 0x17a013c015112e 0x6a013c027002a 0x4dc3d5401b8d0a 0x197c333800d0056) (w 0x182c20684cf12ee 0x7cc1b38817069e 0x13a400d400d800a 0x1b0400688988037)) (q (w 0x1b4c00a80270036 0x5400d8c4f004e 0x1b3c3c6400d804e 0x6e0138015000e) (w 0x214400d802d102d 0x313c00680150006 0x9c3678027002a 0x9c00a83a2801b))) (q (q (w 0x54050800d801a 0x312a00ac01518a6 0x5bc011830b0846 0x54003878f001a) (w 0x5c0018b048037 0x1e3c006801502de 0x52001c01b000e 0x202001c0030d9e)) (q (w 0xa84004400780ae 0xd9c41681b0801b 0x309c1b94015800a 0x197c00a8315067a) (w 0x56002860b12ee 0x8843c8834f054e 0xc178878d0f02 0x6e002840d03e6)))) (q (q (q (w 0x3bc3c0897501e5 0xc41508009070e 0xe64104832d018a 0x25dc26783ab0762) (w 0x10340f980030c16 0x7341524009800a 0x4c2108219157e 0x10340f982150112)) (q (w 0x4e279800504f2 0x8e1c3807d0431 0x1400d8009054d 0x8840c287908013) (w 0x2b1200dc78d0f12 0x217402640278baa 0x14153402b90ca 0x219400c885a805b))) (q (q (w 0x5b45cd84de8033 0x197c33081f9094e 0x59c35682dd0cae 0x148c06980fb067a) (w 0x13cc305800306ce 0xcf4221402f800a 0x17bc30581b1062a 0xf441444031800a)) (q (w 0x12145ed80930c7a 0xa5c02b876f074a 0x7e40138225051a 0xbc01881df03ee) (w 0x5dc1a885d5040a 0x13cc30580030032 0x142c1801d0bde 0xc01540198002))))))) (q (q (q (q (q (q (w 0x6d401e8882805f 0xb7415889248063 0x141b380fb067a 0x6d42038882806f) (w 0x81444980370f5e 0x18c1804037806a 0x77c013805d044a 0x17644498205006e)) (q (w 0x2a641034039806a 0x19431282d10077 0xd9c1cb84bd1462 0xf6002860b0006) (w 0xbc0bb803906a1 0x660008019007a 0x68c26f83d904d1 0x196433283ad0796))) (q (q (w 0x13cc1288c5914ee 0x5e409c402f800a 0x1401781f90796 0x127414083fa8073) (w 0xe9420282690466 0x182c1b38085090a 0x4e400285ef09e6 0x7e416982d10796)) (q (w 0xfe0028899005e 0xcf416e82b11231 0x106002836701f6 0x1043d5852d11fd) (w 0x106102800310c2 0x11dc0ab81590159 0x2c151809d0cae 0x6fc0c3824f0d5a)))) (q (q (q (w 0x24143b581730017 0x7dc3058367053a 0x7e41e582d105a6 0x226401e88850082) (w 0xc43d54041800a 0x226401f88510082 0x401680191116 0x6600285050012)) (q (w 0xe1c134813509bd 0x29dc32c8665075a 0x13cc1b3839304a2 0x9a4202403f800a) (w 0x1dbc0b0848501de 0x8945cd829700ae 0x17541028011004e 0xd42020c00509e6))) (q (q (w 0x104021c881030a 0xb401f81df03f2 0xc110801d0bde 0xfe00080050b06) (w 0xdc020ccef0309 0xc110802b040a 0x212c01887a4806f 0x10b401b888106a2)) (q (w 0x14305836715e2 0x4d463f876e8063 0x111415883871232 0xde00280fb06d2) (w 0x52a020c2050081 0x17403185b30166 0xdc02080d3006a 0x89414b849100ae))))) (q (q (q (q (w 0xac102802719de 0x9e02189f50442 0x12f431282090075 0x7dc0fc8027072e) (w 0xb4305803103be 0xfc001800106ce 0x3ec01c4027800a 0xae00286c11132)) (q (w 0xc5420283a904d1 0x7344d08085090a 0x65c279836b0b06 0x7e40bf802b000a) (w 0xa9c360802f1132 0xae00285ef06ce 0x6f43b581bf02f9 0x7e40b383870a46))) (q (q (w 0x10b419e8369088a 0x14305885101f6 0x14b436081ee805f 0xbc3d5800310c2) (w 0x64013802b005a 0x61443940098012 0x24437886b0442 0xc00d80010006)) (q (w 0xb0c00940098002 0x1b4c3e54013800a 0x4c3c74019800a 0x1416085830032) (w 0xcb400680228027 0x1de41d583930412 0xb6c01686d312ee 0xc1b38013083a)))) (q (q (q (w 0x1420682c103e6 0xcc1618790801b 0x3425d4013800a 0x77c5c7849e801b) (w 0x14fc32f82dd094e 0x1e5c356816701f6 0xd9c291852d066e 0x202c279860b0bde)) (q (w 0x6600280030586 0x89402b83a5093d 0x1e5c0d8853f03be 0x182c2f78367066e) (w 0x227400280031016 0x20442ea82050032 0x160c161801d09e6 0x333400280030442))) (q (q (w 0xc1108013005a 0x2c0df80bc8033 0x81411280690eba 0xb7401e81df1022) (w 0x14fc3508455016e 0x1e5c356816701f6 0xd9c291852d066e 0x2024001880b0c16)) (q (w 0x251a005c0050586 0xb7440882b1040a 0xcdc305836715e2 0x14161879701f6) (w 0x53c03185148037 0x14102805d044a 0xe5c16c8750804f 0x9c408803d04fe)))))) (q (q (q (q (q (w 0x1e5c07d801b03be 0x202c3058367066e 0xb0c40988090006 0x272444e80050016) (w 0xb0c40485d90016 0x4c0068019005a 0x333400280030442 0x2e00484bb005a)) (q (w 0x2c3c682c3102d 0x822004c0050012 0x8c1d58073001e 0xe4c2068a3112ee) (w 0x2e00281f306ce 0xc260890714a1 0x6ec5af40098012 0x361108865069e))) (q (q (w 0x10dc08883f917f5 0x148c2c885550282 0x3416e86ad018a 0x196432f86670cca) (w 0x218c4658977099e 0x6ec001836710ae 0x36002840d03e6 0x160c1a780150dbd)) (q (w 0x7cc1b582210276 0x14001800d081a 0x34449825c801b 0x240dd80030442) (w 0x8842118864801b 0x2b9c452889a801f 0x602007c221001e 0x1a8c432401380e2)))) (q (q (q (w 0x5600480030442 0x1a741028a6d1791 0xdcc54784910612 0x6ec1a780b5125e) (w 0x224c27340198e8e 0x28dc07580cb0032 0x340dd8221002a 0x360048003001e)) (q (w 0x226a007c6a30011 0x206c36980030442 0x340018221001e 0x10bc1bd8386801b) (w 0x54a00ac00503ae 0x148c44b860b067a 0x1420681f306ce 0x5403b89ee8033))) (q (q (w 0xbac16a83ab047a 0xc1b381d70556 0x56002840d03e6 0x225c360830f1131) (w 0x6400a88170037 0x121c54f80128033 0x93c3b582a30132 0x3140fb8387150e)) (q (w 0xd3c22a82d707ba 0x226429f86ad02ce 0x1b04305833d088a 0x6ec1b38523112e) (w 0xdac11b801b000a 0x34004813b0032 0xc3a009c00d034e 0x314c00188610a5a))))) (q (q (q (q (w 0x2400987ab0506 0x26006800f1132 0x2400286cf054d 0x2a8408d8928801b) (w 0x4e19c82d4801f 0x1b1c367800f12e5 0x2400686d907c2 0xc1b380128013)) (q (w 0x7cc0bd83fd000a 0x1b44153400d800a 0x2162009c005001f 0x140018009001e) (w 0x14178800a801f 0xd9a005c009021a 0x141044019800a 0x8e00283268037))) (q (q (w 0x7ca013c00502f5 0x14161402b800a 0xc600282ea805f 0xb2002c0050979) (w 0x13c011400b8016 0xb8c15c818b1342 0xd3c446861905d2 0x1e14017880f041a)) (q (w 0x240ba86d110ee 0x8e0058205005a 0x13cc368801110f5 0x14c425540118d9e) (w 0x23a41ce80e10c92 0xa4c180831905c6 0xdf444f856d0c32 0xf04106888d0776)))) (q (q (q (w 0x1e8c43d884905ee 0x1b441a7820510ee 0x1b3c01180010022 0x240078735003e) (w 0x124a008c00b005a 0x1754277836117fe 0x1b3c0088817101e 0xb4004802f003e)) (q (w 0x2c102800f0e6a 0x2e0168009021a 0x2c01680090fc9 0x1ad400d8a068017) (w 0x141cb86150c4a 0xb400180190c16 0x884048801d069e 0x5c017887b101e))) (q (q (w 0x21d43c28029004a 0x4c00580090006 0x21dc00082fc800b 0xc004822110fe) (w 0x1443e8009158e 0x9b44d0400b8012 0x21fc00683150276 0x203c01386c715fe)) (q (w 0x21d401080090db2 0x2436c880f002e 0x14004800b10f6 0x24005887b057e) (w 0x1442005c0090052 0xd7c05a86d10276 0x1b4444b80050982 0x2942006c00b0dae)))))))) (q (q (w 0x3e00580030da2 0x1c3d6400d801a 0xc41558015047a 0x14206802b1032) (w 0x1e00586d1001a 0x2ec2008cb790009 0x284c10181ff0ae6 0x263450880db116e)) (q (w 0x31c008811b06c2 0x340048001024e 0xc00280070982 0x3400586d7033e) (w 0x1e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h27 h28 h44 h58 h59 h62 h64 h91 h114 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2579598 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4048 u62 62),(R u1 Z11 1),(R u1 Z11 1)⟩,Z943,Z1867,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z183,Z4148,Z183,Z183⟩,(R u85 Z1158 85),(R u120 Z2054 120),(R u121 Z3026 121)⟩,⟨Z500,(R Z1445 u91 91),Z2265,Z3496⟩,⟨Z708,(R u128 Z1647 128),(R Z2432 u79 79),Z3929⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4081,(R u1 Z43 1),(R u1 Z43 1)⟩,Z995,(R u101 Z1898 101),(R u120 Z2837 120)⟩,⟨Z353,(R u120 Z1215 120),Z2117,(R u121 Z3138 121)⟩,⟨Z521,Z1514,Z2325,Z3639⟩,⟨(R u15 Z783 15),(R Z1737 u50 50),(R u114 Z2577 114),Z3951⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4101,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1052 21),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨(R u65 Z449 65),(R u121 Z1280 121),Z2170,(R u128 (R u120 Z3292 120) 128)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1550,Z2366,Z3820⟩,⟨Z815,Z1775,(R (R Z2619 u59 59) u179 179),Z3996⟩⟩,⟨⟨⟨Z156,Z4121,Z156,Z156⟩,(R u85 Z1107 85),Z2016,(R u121 Z2940 121)⟩,⟨Z477,(R u27 Z1358 27),Z2221,Z3317⟩,⟨Z615,(R u27 (R u15 Z1572 15) 27),(R u15 Z2389 15),Z3905⟩,⟨Z894,Z1815,(R u114 Z2677 114),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4067,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z953 27),(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z187,Z4153,Z187,Z187⟩,(R u85 Z1171 85),Z2064,(R u121 Z3037 121)⟩,⟨Z504,(R u21 Z1456 21),Z2276,Z3519⟩,⟨(R u15 Z730 15),(R u37 (R u1 Z1666 1) 37),Z2444,Z3934⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4085,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1906 37),Z2849⟩,⟨Z402,(R u120 Z1221 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 Z3198 128)⟩,⟨(R u27 Z528 27),Z1527,Z2336,Z3663⟩,⟨(R u15 Z787 15),(R u114 Z1752 114),(R u114 Z2588 114),Z3956⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4105,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨Z462,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 (R u120 Z3298 120) 128)⟩,⟨Z592,Z1557,Z2372,Z3825⟩,⟨Z821,Z1796,Z2643,Z4007⟩⟩,⟨⟨⟨Z160,Z4126,Z160,Z160⟩,Z1129,Z2026,(R u121 Z2944 121)⟩,⟨Z481,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2252,Z3323⟩,⟨(R u15 Z621 15),(R (R Z1604 u79 79) u91 91),Z2394,Z3913⟩,⟨(R Z906 u50 50),Z1831,Z2682,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4072,(R u65 Z27 65),(R u65 Z27 65)⟩,Z968,(R u37 (R Z1888 u5 5) 37),(R u114 Z2797 114)⟩,⟨⟨Z288,(R Z4159 u62 62),Z288,Z288⟩,Z1190,(R u57 Z2076 57),(R u128 Z3097 128)⟩,⟨Z512,(R u85 Z1493 85),(R u37 Z2287 37),Z3525⟩,⟨(R (R u15 Z745 15) u143 143),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3939⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4091,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1027,(R u101 Z1933 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨Z406,Z1235,Z2154,Z3231⟩,⟨(R u27 Z532 27),Z1537,Z2347,Z3670⟩,⟨Z791,(R u114 Z1757 114),(R u114 Z2592 114),Z3982⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4111,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1073 85),(R u101 Z1987 101),(R u121 Z2932 121)⟩,⟨Z469,Z1325,Z2201,(R u128 (R u120 Z3304 120) 128)⟩,⟨Z599,(R u15 Z1561 15),Z2377,Z3870⟩,⟨(R u21 (R u1 Z842 1) 21),Z1800,Z2647,(R Z4014 u62 62)⟩⟩,⟨⟨⟨Z174,(R Z4131 u62 62),Z174,Z174⟩,(R u21 Z1133 21),Z2042,(R u121 Z2975 121)⟩,⟨Z489,Z1434,Z2257,Z3351⟩,⟨(R Z669 u69 69),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u15 Z2401 15),Z3918⟩,⟨Z923,(R (R Z1842 u44 44) u164 164),(R u120 (R u114 Z2686 114) 120),Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4077 u62 62),Z35,Z35⟩,(R Z988 u91 91),(R u101 Z1892 101),Z2824⟩,⟨⟨Z332,Z4166,Z332,Z332⟩,(R Z1205 u56 56),(R u121 Z2100 121),(R u57 Z3118 57)⟩,⟨(R u15 Z517 15),Z1503,(R u101 Z2313 101),Z3602⟩,⟨(R u15 Z778 15),Z1712,Z2483,Z3947⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4097,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1039,(R u101 Z1938 101),(R u120 Z2901 120)⟩,⟨(R u65 Z437 65),(R u57 (R u27 Z1248 27) 57),Z2166,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z564 u79 79) u91 91),Z1543,Z2359,Z3749⟩,⟨Z795,Z1770,Z2613,Z3989⟩⟩,⟨⟨⟨Z149,Z4115,Z149,Z149⟩,(R u21 Z1078 21),(R u101 Z1998 101),(R u121 Z2936 121)⟩,⟨Z473,Z1337,Z2217,(R u128 (R u120 Z3308 120) 128)⟩,⟨Z611,(R u27 Z1566 27),Z2385,Z3900⟩,⟨(R u85 (R u65 Z868 65) 85),Z1810,Z2667,Z4020⟩⟩,⟨⟨⟨Z178,Z4136,Z178,Z178⟩,(R u21 Z1143 21),Z2048,(R u121 Z2979 121)⟩,⟨Z496,Z1440,Z2261,Z3449⟩,⟨Z687,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2414,Z3925⟩,⟨(R u114 Z929 114),Z1846,(R u120 Z2692 120),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4049,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z944 27),Z1868,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z184,Z4149,Z184,Z184⟩,(R u85 Z1166 85),Z2055,(R u121 Z3027 121)⟩,⟨Z501,Z1447,Z2267,Z3500⟩,⟨Z713,(R u128 Z1648 128),Z2435,Z3930⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1901 101),(R u120 Z2838 120)⟩,⟨Z363,(R u120 Z1218 120),Z2135,(R u121 Z3144 121)⟩,⟨(R u27 Z522 27),Z1517,Z2329,Z3641⟩,⟨(R u15 Z784 15),Z1749,(R u114 Z2579 114),Z3952⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨Z455,Z1288,Z2181,(R u128 Z3293 128)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1553,Z2367,Z3821⟩,⟨Z816,Z1782,Z2630,Z3998⟩⟩,⟨⟨⟨Z157,(R Z4122 u62 62),Z157,Z157⟩,(R u85 Z1108 85),Z2018,(R u121 Z2941 121)⟩,⟨Z478,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2222,Z3318⟩,⟨Z616,(R u15 Z1573 15),Z2390,Z3907⟩,⟨Z895,Z1817,(R u120 Z2678 120),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4068,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z954 27),(R u37 Z1878 37),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z188,Z4156,Z188,Z188⟩,Z1180,(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨Z505,(R Z1470 u157 157),(R u37 Z2278 37),Z3521⟩,⟨(R u15 Z731 15),(R u37 (R u1 Z1672 1) 37),Z2450,Z3935⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1020,(R u37 Z1907 37),Z2850⟩,⟨Z403,(R u120 Z1226 120),(R (R Z2142 u58 58) u170 170),(R u128 Z3200 128)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1532,Z2340,Z3665⟩,⟨Z788,Z1753,(R u114 Z2589 114),Z3958⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4107,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z463,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 (R u120 Z3299 120) 128)⟩,⟨Z594,(R u27 Z1558 27),Z2373,Z3854⟩,⟨Z822,Z1797,Z2644,Z4008⟩⟩,⟨⟨⟨Z161,Z4127,Z161,Z161⟩,(R u21 Z1130 21),Z2029,(R u121 Z2945 121)⟩,⟨Z484,Z1431,Z2253,Z3325⟩,⟨(R Z643 u5 5),Z1606,(R u15 Z2395 15),Z3915⟩,⟨(R Z908 u50 50),Z1837,Z2683,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u101 Z1889 101),(R u114 Z2798 114)⟩,⟨⟨(R Z298 u69 69),Z4160,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,(R u57 Z2080 57),Z3102⟩,⟨(R u15 Z513 15),Z1496,(R u101 Z2304 101),Z3545⟩,⟨(R (R u15 Z747 15) u143 143),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3942⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1036,(R u101 Z1934 101),(R u120 Z2895 120)⟩,⟨(R u1 Z408 1),(R u57 (R u27 Z1239 27) 57),Z2161,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z542,Z1538,(R Z2353 u62 62),Z3689⟩,⟨Z792,(R u114 Z1758 114),(R u114 Z2593 114),Z3984⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4112 u62 62),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),(R u121 Z2933 121)⟩,⟨Z470,Z1328,Z2202,(R u128 (R u120 Z3305 120) 128)⟩,⟨Z600,Z1562,Z2379,Z3895⟩,⟨(R u21 (R u1 Z847 1) 21),Z1801,Z2655,Z4016⟩⟩,⟨⟨⟨Z175,Z4132,Z175,Z175⟩,(R u21 Z1140 21),(R u120 Z2043 120),(R u121 Z2976 121)⟩,⟨Z491,Z1435,Z2258,Z3384⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u15 Z2402 15),Z3921⟩,⟨(R u114 Z924 114),(R (R Z1843 u44 44) u164 164),(R u114 Z2687 114),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4078,(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,(R u101 Z1894 101),Z2826⟩,⟨⟨Z333,(R Z4167 u62 62),Z333,Z333⟩,(R Z1206 u56 56),(R u121 Z2102 121),(R Z3129 u62 62)⟩,⟨(R u27 (R u15 Z518 15) 27),Z1506,(R u101 Z2316 101),Z3604⟩,⟨(R u15 Z780 15),Z1723,Z2488,Z3948⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4098,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1040,(R u101 Z1939 101),(R u128 (R u120 Z2903 120) 128)⟩,⟨(R u65 Z440 65),(R u57 (R u27 Z1251 27) 57),Z2167,(R (R Z3237 u59 59) u191 191)⟩,⟨Z565,Z1544,Z2361,Z3756⟩,⟨Z796,Z1771,(R (R Z2615 u59 59) u179 179),Z3991⟩⟩,⟨⟨⟨Z150,Z4117,Z150,Z150⟩,(R u21 Z1081 21),(R u101 Z2000 101),(R u121 Z2937 121)⟩,⟨Z474,Z1338,Z2218,(R u128 Z3309 128)⟩,⟨Z612,(R u15 Z1569 15),(R u15 Z2386 15),Z3901⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,(R u120 (R u114 Z2674 114) 120),Z4021⟩⟩,⟨⟨⟨Z180,Z4138,Z180,Z180⟩,(R u21 Z1144 21),(R u120 Z2049 120),(R u121 (R u114 Z2980 114) 121)⟩,⟨Z497,(R Z1441 u91 91),Z2262,Z3488⟩,⟨Z698,(R u128 Z1636 128),Z2420,Z3926⟩,⟨Z930,Z1853,Z2700,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4065,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z945 27),Z1869,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z185,Z4151,Z185,Z185⟩,(R u85 Z1167 85),(R u120 Z2056 120),(R u121 Z3028 121)⟩,⟨Z502,(R u21 Z1449 21),Z2269,Z3505⟩,⟨Z720,(R u128 Z1651 128),Z2437,Z3931⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4083,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1013 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u120 Z2839 120)⟩,⟨Z400,Z1219,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z1524 u62 62),Z2330,Z3645⟩,⟨(R u15 Z785 15),(R u114 Z1750 114),(R u114 Z2583 114),Z3954⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4103,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨Z459,Z1305,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3294 128)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u27 Z1554 27),Z2368,Z3823⟩,⟨Z817,Z1785,Z2641,Z4000⟩⟩,⟨⟨⟨Z158,Z4123,Z158,Z158⟩,(R u85 Z1109 85),Z2020,(R u121 Z2942 121)⟩,⟨Z479,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2250,Z3321⟩,⟨Z617,(R (R Z1600 u79 79) u91 91),(R u15 Z2391 15),Z3909⟩,⟨Z897,Z1818,(R u120 Z2679 120),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z956 27),(R u37 Z1879 37),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z190,Z4157,Z190,Z190⟩,Z1182,(R u57 Z2070 57),Z3052⟩,⟨Z506,(R u85 Z1481 85),(R u37 Z2281 37),Z3522⟩,⟨(R u15 Z734 15),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3937⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4089,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1022,(R u37 Z1910 37),Z2858⟩,⟨Z404,(R u120 Z1227 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3209⟩,⟨(R u15 Z530 15),Z1533,Z2342,Z3666⟩,⟨Z789,(R u114 Z1754 114),(R u114 Z2590 114),(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4108,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),(R u101 Z1985 101),(R u121 Z2930 121)⟩,⟨Z465,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2196 u59 59) u171 171),(R u128 Z3300 128)⟩,⟨Z596,(R u27 (R u15 Z1559 15) 27),Z2374,Z3866⟩,⟨(R Z827 u79 79),Z1798,Z2645,Z4012⟩⟩,⟨⟨⟨Z164,Z4128,Z164,Z164⟩,(R u21 Z1131 21),(R Z2034 u56 56),(R u121 Z2973 121)⟩,⟨Z486,Z1432,Z2254,Z3327⟩,⟨Z651,Z1609,(R u15 Z2398 15),(R Z3916 u62 62)⟩,⟨Z920,(R (R Z1839 u44 44) u164 164),(R u120 (R u114 Z2684 114) 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4074,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,(R u101 Z1890 101),Z2806⟩,⟨⟨Z300,Z4161,Z300,Z300⟩,Z1196,(R u121 Z2093 121),Z3105⟩,⟨(R u27 Z515 27),Z1500,(R u101 Z2310 101),Z3547⟩,⟨(R (R u15 Z748 15) u143 143),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3944⟩⟩,⟨⟨⟨Z88,Z4093,Z88,Z88⟩,Z1037,(R u101 Z1936 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨(R u1 Z417 1),(R u57 Z1242 57),Z2164,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z547,Z1539,(R Z2354 u62 62),Z3746⟩,⟨Z793,Z1760,Z2594,Z3987⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4113,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R u101 Z1996 101),(R u121 Z2934 121)⟩,⟨Z471,Z1335,Z2205,(R u128 Z3306 128)⟩,⟨Z604,(R u15 Z1563 15),Z2382,Z3896⟩,⟨(R u21 (R u1 Z849 1) 21),Z1808,Z2656,Z4017⟩⟩,⟨⟨⟨Z176,Z4134,Z176,Z176⟩,(R u21 Z1141 21),Z2046,(R u121 (R u114 Z2977 114) 121)⟩,⟨Z492,Z1436,Z2259,Z3412⟩,⟨Z671,(R (R Z1630 u64 64) u160 160),Z2409,Z3922⟩,⟨(R u114 Z925 114),(R (R Z1844 u44 44) u164 164),(R u114 Z2688 114),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4079,(R u1 Z38 1),(R u1 Z38 1)⟩,Z990,(R u101 Z1895 101),(R Z2829 u56 56)⟩,⟨Z336,Z1213,(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨(R u15 Z519 15),Z1511,(R u101 Z2317 101),Z3613⟩,⟨(R u15 Z781 15),Z1727,(R Z2511 u50 50),Z3949⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4099 u62 62),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1041,(R u101 Z1941 101),(R u120 Z2908 120)⟩,⟨(R u65 Z443 65),(R u121 Z1268 121),Z2168,(R u128 Z3247 128)⟩,⟨Z566,Z1545,Z2362,Z3774⟩,⟨Z797,Z1773,(R (R Z2616 u59 59) u179 179),Z3992⟩⟩,⟨⟨⟨Z151,Z4118,Z151,Z151⟩,(R u85 Z1103 85),Z2009,(R u121 Z2938 121)⟩,⟨Z475,Z1339,Z2219,(R u128 (R u120 Z3310 120) 128)⟩,⟨Z613,(R u27 (R u15 Z1570 15) 27),Z2387,Z3903⟩,⟨(R u85 (R u65 Z875 65) 85),Z1813,(R u114 Z2675 114),Z4022⟩⟩,⟨⟨⟨Z181,(R Z4139 u62 62),Z181,Z181⟩,(R Z1154 u151 151),(R u120 Z2051 120),(R u121 (R u114 Z2981 114) 121)⟩,⟨Z498,(R Z1442 u91 91),Z2263,Z3491⟩,⟨Z699,(R u128 Z1641 128),Z2425,Z3927⟩,⟨Z936,Z1865,(R u37 (R u21 Z2716 21) 37),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4066,(R u65 Z21 65),(R u65 Z21 65)⟩,Z946,Z1870,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z186,(R Z4152 u62 62),Z186,Z186⟩,(R u85 Z1168 85),(R u120 Z2057 120),(R u121 Z3036 121)⟩,⟨Z503,(R u21 Z1452 21),Z2271,Z3517⟩,⟨Z723,Z1659,Z2439,Z3933⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4084,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1014 u28 28) u148 148),Z1905,(R u120 Z2840 120)⟩,⟨Z401,Z1220,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u128 Z3188 128)⟩,⟨(R u15 Z525 15),(R Z1525 u62 62),Z2333,Z3661⟩,⟨(R u15 Z786 15),Z1751,(R u114 Z2586 114),Z3955⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1061 85),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨Z460,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u15 Z1556 15),Z2370,Z3824⟩,⟨Z820,Z1791,Z2642,Z4004⟩⟩,⟨⟨⟨Z159,Z4124,Z159,Z159⟩,(R u85 Z1112 85),Z2022,(R u121 Z2943 121)⟩,⟨Z480,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2251,Z3322⟩,⟨Z618,(R (R Z1602 u79 79) u91 91),(R u15 Z2392 15),Z3911⟩,⟨Z900,Z1825,Z2681,(R Z4032 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,Z959,(R u37 Z1882 37),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z284,(R Z4158 u62 62),Z284,Z284⟩,Z1187,(R u57 Z2074 57),(R u128 Z3095 128)⟩,⟨Z510,(R u85 Z1490 85),(R u37 Z2284 37),Z3524⟩,⟨(R u15 Z743 15),(R u37 (R u1 Z1678 1) 37),(R (R Z2457 u44 44) u176 176),(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4090,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1026,(R u101 Z1932 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨Z405,(R u120 Z1228 120),Z2148,Z3211⟩,⟨(R u27 (R u15 Z531 15) 27),Z1536,Z2344,Z3668⟩,⟨Z790,(R u114 Z1755 114),(R u114 Z2591 114),Z3960⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4109,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1069 85),(R u101 Z1986 101),(R u121 Z2931 121)⟩,⟨Z466,Z1319,Z2198,(R u128 (R u120 Z3301 120) 128)⟩,⟨Z597,(R u27 Z1560 27),Z2375,Z3868⟩,⟨(R u21 (R u1 Z836 1) 21),Z1799,Z2646,(R Z4013 u62 62)⟩⟩,⟨⟨⟨Z172,Z4130,Z172,Z172⟩,(R u21 Z1132 21),(R Z2035 u56 56),(R u121 (R u114 Z2974 114) 121)⟩,⟨Z488,Z1433,Z2256,Z3328⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z1627 u28 28) u160 160),(R u15 Z2400 15),Z3917⟩,⟨(R u114 Z922 114),(R (R Z1840 u44 44) u164 164),(R u120 (R u114 Z2685 114) 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4076,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z983 u91 91),(R u101 Z1891 101),Z2823⟩,⟨⟨(R Z323 u5 5),(R Z4165 u62 62),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1199,(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨Z516,Z1501,(R u101 Z2311 101),Z3601⟩,⟨Z777,(R u101 (R u65 Z1704 65) 101),(R u128 Z2477 128),Z3946⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4094,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1038,(R u101 Z1937 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨(R u65 Z434 65),(R u57 Z1245 57),Z2165,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z559 u79 79) u91 91),Z1542,Z2356,Z3747⟩,⟨Z794,Z1765,Z2601,Z3988⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,(R u21 Z1077 21),(R u101 Z1997 101),(R u121 Z2935 121)⟩,⟨Z472,Z1336,Z2214,(R u128 (R u120 Z3307 120) 128)⟩,⟨Z607,(R u27 (R u15 Z1565 15) 27),Z2383,Z3899⟩,⟨(R u85 (R u65 Z862 65) 85),Z1809,Z2657,Z4019⟩⟩,⟨⟨⟨Z177,Z4135,Z177,Z177⟩,(R u21 Z1142 21),(R u120 Z2047 120),(R u121 Z2978 121)⟩,⟨Z495,Z1437,Z2260,Z3417⟩,⟨Z684,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2413,Z3923⟩,⟨(R u114 Z927 114),Z1845,(R u114 Z2689 114),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4080,(R u1 Z39 1),(R u1 Z39 1)⟩,Z992,(R u101 Z1896 101),(R Z2830 u56 56)⟩,⟨(R (R Z352 u69 69) u79 79),Z1214,(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨(R u27 Z520 27),Z1512,(R u101 Z2322 101),Z3632⟩,⟨(R u15 Z782 15),(R Z1735 u50 50),(R u121 (R u114 Z2516 114) 121),Z3950⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4100 u62 62),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1044 21),Z1958,(R u57 Z2923 57)⟩,⟨(R u65 Z446 65),(R u121 Z1271 121),Z2169,Z3263⟩,⟨Z567,Z1546,Z2365,Z3818⟩,⟨Z814,Z1774,(R (R Z2618 u59 59) u179 179),Z3994⟩⟩,⟨⟨⟨Z155,Z4119,Z155,Z155⟩,(R u85 Z1104 85),Z2011,(R u121 Z2939 121)⟩,⟨Z476,Z1340,Z2220,(R u128 Z3313 128)⟩,⟨Z614,(R u27 Z1571 27),Z2388,Z3904⟩,⟨Z883,Z1814,(R u114 Z2676 114),Z4025⟩⟩,⟨⟨⟨Z182,Z4140,Z182,Z182⟩,(R u85 Z1156 85),(R u120 Z2053 120),(R u121 Z2982 121)⟩,⟨Z499,(R Z1443 u91 91),Z2264,Z3495⟩,⟨Z700,Z1646,(R Z2430 u79 79),Z3928⟩,⟨(R u27 Z941 27),Z1866,(R u37 (R u21 Z2719 21) 37),Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
