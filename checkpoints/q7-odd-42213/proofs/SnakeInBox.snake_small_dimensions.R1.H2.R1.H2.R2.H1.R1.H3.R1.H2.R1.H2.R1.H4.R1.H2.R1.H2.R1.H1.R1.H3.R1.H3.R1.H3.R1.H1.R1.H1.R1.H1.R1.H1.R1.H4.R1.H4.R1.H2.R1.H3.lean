import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2720664 : Store4 := (node (node (node (node (node (lf 57349) (lf 136901614297269) (lf 61029808365607) (lf 3277139)) (node (lf 14161191059) (lf 1614019) (lf 140203907735759) (lf 16912449560)) (node (lf 811043) (lf 8781650092566125265038) (lf 8523833403) (lf 139650057355316)) (node (lf 4228243495) (lf 8255168603) (lf 3277077) (lf 15772336214))) (node (node (lf 2483101701) (lf 9224227824150620029082) (lf 1892521) (lf 3342701)) (node (lf 14295408787) (lf 56630687948871) (lf 9445818464107209818288) (lf 14362632278)) (node (lf 8412490009117514285188) (lf 5839151123) (lf 9445872513900345131228) (lf 1597504)) (node (lf 62125695672337) (lf 139103053766869) (lf 3227943) (lf 136354743648356))) (node (node (lf 4764917767) (lf 139100905971885) (lf 2056427) (lf 12080021520)) (node (lf 10256777044238822162438) (lf 745551) (lf 2056419) (lf 17046683683)) (node (lf 6789194545579406164104) (lf 9003002018649834406084) (lf 9445881521099734106334) (lf 786499)) (node (lf 1482805) (lf 12913288357932669026382) (lf 3277107) (lf 17047576702))) (node (node (lf 25839664226311) (lf 17114325179) (lf 139104127590605) (lf 1335320)) (node (lf 1532059) (lf 7315628109) (lf 17114800375) (lf 16912810108)) (node (lf 3288703013) (lf 9076798002144061571270) (lf 3227907) (lf 17046683715)) (node (lf 34638307680295) (lf 8634112179769926238370) (lf 3342661) (lf 34638307680295)))) (node (node (node (lf 548883) (lf 136351858475188) (lf 60480052543526) (lf 3342685)) (node (lf 1220629) (lf 1613893) (lf 8855513644349823500462) (lf 12080021539)) (node (lf 1859747) (lf 62128917192781) (lf 16980598971) (lf 116560447045686)) (node (lf 7449600047) (lf 9224371956933029675162) (lf 3277079) (lf 139652339056726))) (node (node (lf 4630814725) (lf 68723570860085) (lf 1876137) (lf 3309935)) (node (lf 14295670933) (lf 14430101703) (lf 811091) (lf 15302156388)) (node (lf 10846928735012479320070) (lf 14295916691) (lf 9335178535360133824700) (lf 15301640256)) (node (lf 1466419) (lf 14832804045) (lf 3162411) (lf 15772467302))) (node (node (lf 13355901063) (lf 35738356244535) (lf 62129722662957) (lf 14227767312)) (node (lf 12282159239) (lf 1695949) (lf 1859763) (lf 1376320)) (node (lf 483375) (lf 9003002017000365523092) (lf 9445881518900173848766) (lf 15435874371)) (node (lf 32988906012708) (lf 17114587355) (lf 3277117) (lf 138555109113976))) (node (node (lf 44533509398537) (lf 17114325167) (lf 1957999) (lf 524312)) (node (lf 1269901) (lf 8707854109071898083468) (lf 17114783959) (lf 12080144436)) (node (lf 7315234853) (lf 9076798002144061472918) (lf 3318163) (lf 125358553464916)) (node (lf 34088551858198) (lf 55531981545509) (lf 3293511) (lf 34088551858198)))) (node (node (node (lf 1597573) (lf 4094124083) (lf 131407143297191) (lf 3277151)) (node (lf 29138736029701) (lf 11953868503918561476612) (lf 62129856716849) (lf 524323)) (node (lf 10773132750418740527108) (lf 12396644407632502292496) (lf 68727732019293) (lf 126456051843126)) (node (lf 16040452263) (lf 68725718605909) (lf 3326235) (lf 1925216))) (node (node (lf 13221798021) (lf 68723570810925) (lf 1925227) (lf 3219847)) (node (lf 47830433718291) (lf 118211393151111) (lf 2023669) (lf 1925155)) (node (lf 127005875314855) (lf 1744981) (lf 69827243532351) (lf 16107044928)) (node (lf 3959873587) (lf 53332690034775) (lf 3309867) (lf 139653412798566))) (node (node (lf 13745036271623) (lf 69823350956079) (lf 68726792429645) (lf 15435874320)) (node (lf 13745439023113) (lf 1794243) (lf 16712114389) (lf 14362673238)) (node (lf 1433773) (lf 47834326425623) (lf 141304358969585) (lf 1597547)) (node (lf 103915996881045) (lf 17114587343) (lf 3244351) (lf 103915996881045))) (node (node (lf 1543675923) (lf 35738289143856) (lf 69826572574799) (lf 14362001432)) (node (lf 1826971) (lf 7449747535) (lf 16577650871) (lf 12080382004)) (node (lf 12684992677) (lf 16711885015) (lf 3211529) (lf 131955623329876)) (node (lf 105015642742935) (lf 55531914428452) (lf 3244363) (lf 105015642742935)))) (node (node (node (lf 1597587) (lf 8254906427) (lf 15504023721) (lf 3342691)) (node (lf 10182836929063844724740) (lf 15369674949) (lf 62129789599792) (lf 1597603)) (node (lf 125906229469349) (lf 5839167571) (lf 68727664902204) (lf 136351656640566)) (node (lf 62126769446959) (lf 68725718556749) (lf 3309861) (lf 17046683744))) (node (node (lf 2617319431) (lf 12685107381) (lf 1007723) (lf 196624)) (node (lf 47832446984211) (lf 972891882010476680) (lf 2007219) (lf 16107462768)) (node (lf 8486285992611741450374) (lf 50583239802948) (lf 69827176415294) (lf 14227767363)) (node (lf 12550840499) (lf 69825498701903) (lf 3309873) (lf 16644923512))) (node (node (lf 1207006484530044932) (lf 11732696719620923932718) (lf 110016824868412175078228012) (lf 16643981328)) (node (lf 1677885448) (lf 6241787981) (lf 16980549813) (lf 1376363)) (node (lf 1532079) (lf 47834259308566) (lf 141304157634800) (lf 16643981379)) (node (lf 9002839869819446395028) (lf 6510329936) (lf 3350935) (lf 9002839869819446395028))) (node (node (lf 5570224147) (lf 565315) (lf 110620845065368920025317422) (lf 876568)) (node (lf 1335331) (lf 14966972615) (lf 8523849851) (lf 15772057652)) (node (lf 1433647) (lf 6376104027) (lf 3326217) (lf 14362083414)) (node (lf 9076626847213796245654) (lf 130307497435301) (lf 3178833) (lf 9076626847213796245654))))) (node (node (node (node (lf 155653) (lf 136901614297257) (lf 56631493189671) (lf 3342675)) (node (lf 10403111059) (lf 1630403) (lf 140203907735727) (lf 17046683672)) (node (lf 1351843) (lf 1712209) (lf 114248139091603012690067514) (lf 12214337590)) (node (lf 3154436111) (lf 14967087323) (lf 3293461) (lf 131955757547606))) (node (node (lf 4630585349) (lf 1548349) (lf 1974501) (lf 3211631)) (node (lf 117110136283283) (lf 56630687883271) (lf 1007715) (lf 786467)) (node (lf 1368103) (lf 102157552558725185994768402) (lf 9445872513900345131196) (lf 14227767360)) (node (lf 62126769446929) (lf 14832853205) (lf 3260711) (lf 138553766936676))) (node (node (lf 4765048839) (lf 16980091061) (lf 1941613) (lf 12214255632)) (node (lf 12282159251) (lf 876623) (lf 2056403) (lf 17046986878)) (node (lf 385069) (lf 8117540287063797563540) (lf 9445881521099734106302) (lf 1597536)) (node (lf 33538661834789) (lf 12913288357382577635406) (lf 3309875) (lf 136355548954736))) (node (node (lf 1216014783430647814) (lf 12819292335) (lf 139104127590573) (lf 1376280)) (node (lf 1794203) (lf 14832738501) (lf 16712130775) (lf 17047027838)) (node (lf 4094042157) (lf 8191327264458147414166) (lf 3252619) (lf 17047249022)) (node (lf 30239992635415) (lf 1876069) (lf 3162439) (lf 30239992635415)))) (node (node (node (lf 9518817198302440767492) (lf 136351858475176) (lf 56631426072614) (lf 3162463)) (node (lf 29138736029715) (lf 55531042086981) (lf 1974385) (lf 12080930868)) (node (lf 1351717) (lf 53331750395921) (lf 17114816731) (lf 117659958689846)) (node (lf 4058562945784431820814) (lf 1810525) (lf 3293463) (lf 15301640288))) (node (node (lf 11074117765) (lf 35738221977645) (lf 2040049) (lf 3342703)) (node (lf 117110136283269) (lf 15503843527) (lf 811059) (lf 15435874339)) (node (lf 10847144907794593103878) (lf 14698602707) (lf 9445872510601273245884) (lf 15435874368)) (node (lf 3691421747) (lf 16980353237) (lf 3195179) (lf 131956831289446))) (node (node (lf 13356032135) (lf 69823350956091) (lf 68727060930637) (lf 14362001424)) (node (lf 14429642887) (lf 1679555) (lf 1728691) (lf 1376323)) (node (lf 876591) (lf 9003002018649834291348) (lf 9408965512754617893054) (lf 15436636262)) (node (lf 32988906012692) (lf 140202699579599) (lf 3309885) (lf 139654620758136))) (node (node (lf 216182128902242312) (lf 35738356260913) (lf 69826572574823) (lf 548888)) (node (lf 1810587) (lf 1695823) (lf 17114783927) (lf 13087703092)) (node (lf 4094009357) (lf 9076798001593970114710) (lf 3326211) (lf 126458065109076)) (node (lf 30239925518358) (lf 59930162274341) (lf 3342663) (lf 30239925518358)))) (node (node (node (lf 1335431) (lf 8254890043) (lf 9076870067985174806694) (lf 3293535)) (node (lf 46730922074117) (lf 11953940561512599404548) (lf 62129722499121) (lf 1335360)) (node (lf 10773348923200854310916) (lf 12396716465226540220432) (lf 68727732019261) (lf 12214689846)) (node (lf 16040583343) (lf 53332555767885) (lf 3178789) (lf 16107044960))) (node (node (lf 7231862348606289805445) (lf 11658630518499585720364) (lf 893035) (lf 3277179)) (node (lf 30238247673863) (lf 127008023044231) (lf 2056437) (lf 1335403)) (node (lf 100617059360903) (lf 51132995625029) (lf 69826438225983) (lf 16643981376)) (node (lf 3691405331) (lf 69825498701915) (lf 3326251) (lf 16107044971))) (node (node (lf 13745036271621) (lf 69823216705591) (lf 68726792429613) (lf 876560)) (node (lf 1677901844) (lf 1053962173398220994) (lf 16712114357) (lf 1376352)) (node (lf 1417379) (lf 52232641372183) (lf 141304224751857) (lf 1925315)) (node (lf 6936804533563976614036) (lf 53332690051153) (lf 3277119) (lf 6936804533563976614036))) (node (node (lf 3422724115) (lf 4362584112) (lf 69826572574767) (lf 786456)) (node (lf 1564823) (lf 6375989319) (lf 2039929) (lf 125356405981236)) (node (lf 11611185293) (lf 16711885013) (lf 3227913) (lf 136353669906516)) (node (lf 7010591510958326464662) (lf 486444291670442020) (lf 3260747) (lf 7010591510958326464662)))) (node (node (node (lf 873787397950718084) (lf 4501284810151336230938) (lf 1974503) (lf 3178861)) (node (lf 10182981044251920580612) (lf 14295801989) (lf 62129655382064) (lf 14227767331)) (node (lf 99517413499013) (lf 6107603027) (lf 68727664771132) (lf 138550679928886)) (node (lf 62125695688721) (lf 12839366271999406669900) (lf 3326245) (lf 126459138850916))) (node (node (lf 4764803079) (lf 139100906021045) (lf 1941739) (lf 286736)) (node (lf 47832446984199) (lf 647245) (lf 2056439) (lf 16644333688)) (node (lf 11342766245) (lf 50583239802900) (lf 69826371108926) (lf 14228676692)) (node (lf 12148170899) (lf 69825364451415) (lf 3326257) (lf 16912449643))) (node (node (lf 11610988677) (lf 11732696719070832541742) (lf 139104396091621) (lf 16912449552)) (node (lf 155037179535378) (lf 7315529805) (lf 16443547861) (lf 1925288)) (node (lf 1925307) (lf 51682885550102) (lf 3162371) (lf 16644595832)) (node (lf 9002857884217955877012) (lf 6510313552) (lf 3178821) (lf 9002857884217955877012))) (node (node (lf 3025491222364862709779) (lf 581699) (lf 110621361578709332567638062) (lf 1925144)) (node (lf 303139) (lf 16040714439) (lf 8389615707) (lf 131953475846196)) (node (lf 3288719399) (lf 6241869907) (lf 3178765) (lf 125358687682646)) (node (lf 9076653869361651826838) (lf 9003074083391570215076) (lf 3244369) (lf 9076653869361651826838))))) (node (node (node (node (lf 155655) (lf 136901614280873) (lf 61029808136231) (lf 3178845)) (node (lf 12013723795) (lf 1728707) (lf 140203773452463) (lf 1376291)) (node (lf 1368227) (lf 62128917192783) (lf 17114833147) (lf 12214362166)) (node (lf 7449468967) (lf 16846135515) (lf 3211543) (lf 136353804124246))) (node (node (lf 2483200005) (lf 35738222026805) (lf 16175112361) (lf 3260783)) (node (lf 12147925125) (lf 12027664488512300269574) (lf 1007699) (lf 1335392)) (node (lf 56628540203047) (lf 14430150867) (lf 9445872513900345000124) (lf 14362001472)) (node (lf 11215908654132681342992) (lf 16980353243) (lf 3309863) (lf 139653278580836))) (node (node (lf 10134560903) (lf 16980091053) (lf 68727060930661) (lf 524304)) (node (lf 14429642899) (lf 876635) (lf 2056371) (lf 12080971828)) (node (lf 483373) (lf 9003002018649834406036) (lf 9445881521099733975230) (lf 15301640259)) (node (lf 29140480991253) (lf 140202699612375) (lf 3178813) (lf 138554572243056))) (node (node (lf 13892706439) (lf 140200551833775) (lf 8855504637150434525356) (lf 12080021528)) (node (lf 14698111123) (lf 15906480325) (lf 16712130743) (lf 100067638165556)) (node (lf 7315267629) (lf 9076798002144061571222) (lf 3260675) (lf 117661971955796)) (node (lf 34638307581975) (lf 59930162520133) (lf 3211591) (lf 34638307581975)))) (node (node (node (lf 1106053) (lf 136351858458792) (lf 60480052314150) (lf 3211615)) (node (lf 46730922074131) (lf 55530505150469) (lf 62129856946257) (lf 12214255651)) (node (lf 55528894341157) (lf 62127843418129) (lf 17114816699) (lf 12214599734)) (node (lf 12819243183) (lf 53332555817045) (lf 3326231) (lf 15435874400))) (node (node (lf 11074183301) (lf 68723839311925) (lf 1974441) (lf 3252619)) (node (lf 1237015) (lf 15503909063) (lf 679987) (lf 15436374118)) (node (lf 100617059377319) (lf 14430134419) (lf 2089087) (lf 876608)) (node (lf 3959857203) (lf 16980353229) (lf 3244331) (lf 136354877866086))) (node (node (lf 7305658333200028598407) (lf 35738356211759) (lf 68727060930605) (lf 786448)) (node (lf 14429905047) (lf 1695939) (lf 9224480056518695862450) (lf 1597608)) (node (lf 876603) (lf 1761367) (lf 141304359002361) (lf 876611)) (node (lf 29140413874196) (lf 14967038159) (lf 3326269) (lf 139654889193596))) (node (node (lf 360314359609671692) (lf 35738289143856) (lf 62129856897103) (lf 1597464)) (node (lf 990895282450497676) (lf 5436465223) (lf 16577781975) (lf 116560312827956)) (node (lf 7315365933) (lf 14564384981) (lf 3350935) (lf 14227955796)) (node (lf 34088551759894) (lf 59380406698052) (lf 3162443) (lf 34088551759894)))) (node (node (node (lf 1597575) (lf 4228341811) (lf 16175128805) (lf 3318163)) (node (lf 46732801155093) (lf 14295867589) (lf 62129789829200) (lf 548899)) (node (lf 99517413531813) (lf 16174948557) (lf 68726792364093) (lf 15772074038)) (node (lf 16040452239) (lf 68725987057749) (lf 3195173) (lf 16643981408))) (node (node (lf 1105927) (lf 11658900736126696767532) (lf 909419) (lf 3309947)) (node (lf 47830433718279) (lf 1630405) (lf 2007267) (lf 1925283)) (node (lf 127005875364007) (lf 46734814781461) (lf 69827176546398) (lf 16912449600)) (node (lf 92484965266054652776169490) (lf 53332690001999) (lf 3178801) (lf 16108052592))) (node (node (lf 1188959098322862084) (lf 69823216672815) (lf 110016382146554406048989228) (lf 1925136)) (node (lf 13745371906056) (lf 1679437) (lf 16980549861) (lf 15302197348)) (node (lf 1925293) (lf 51682885648454) (lf 141304291885304) (lf 16107044931)) (node (lf 9002857885867424759972) (lf 53332622934096) (lf 3309887) (lf 9002857885867424759972))) (node (node (lf 5570207763) (lf 4362567728) (lf 69826438291535) (lf 15301640216)) (node (lf 14966841495) (lf 7449731143) (lf 9445854497302812229816) (lf 126455917625396)) (node (lf 15906218149) (lf 136354006221012) (lf 3260681) (lf 138552693194836)) (node (lf 9076653869361651925158) (lf 59380406452260) (lf 3293515) (lf 9076653869361651925158)))) (node (node (node (lf 1089541) (lf 12819341499) (lf 16175128745) (lf 3244397)) (node (lf 10182981059645083369476) (lf 117111747289221) (lf 17248952559) (lf 14228414548)) (node (lf 125906229502117) (lf 5704933395) (lf 563017030879117372) (lf 139650191573046)) (node (lf 35737416605713) (lf 12839492374438441861196) (lf 3162407) (lf 15301697636))) (node (node (lf 1543626759) (lf 16980091067) (lf 1958123) (lf 1335312)) (node (lf 10256632912558071889926) (lf 745549) (lf 2023635) (lf 16912449571)) (node (lf 12416524455) (lf 46734747664404) (lf 141304358887647) (lf 14362001475)) (node (lf 12550856883) (lf 69825364418639) (lf 3162419) (lf 16913358972))) (node (node (lf 13758472325) (lf 12819325111) (lf 139104396091597) (lf 17046683664)) (node (lf 155037179789339) (lf 6241755205) (lf 16443547829) (lf 16107503728)) (node (lf 1053944579064430754) (lf 122610110881991) (lf 3187075) (lf 16912449603)) (node (lf 9002857885867424645268) (lf 6913040483) (lf 3227973) (lf 9002857885867424645268))) (node (node (lf 10134659219) (lf 680003) (lf 110621361574202983892762670) (lf 16107044888)) (node (lf 319523) (lf 16040845519) (lf 8389615675) (lf 136351522422836)) (node (lf 4228259887) (lf 8255152219) (lf 3326223) (lf 126458199326806)) (node (lf 9076653868811560468630) (lf 1892455) (lf 3260753) (lf 9076653868811560468630))))) (node (node (node (node (lf 548871) (lf 101717040857256) (lf 60480052543558) (lf 3277149)) (node (lf 7748434236364146507923) (lf 1859779) (lf 140203773255855) (lf 1376419)) (node (lf 1466531) (lf 53331750412305) (lf 16980599003) (lf 13087719478)) (node (lf 4228243471) (lf 14832853147) (lf 3227927) (lf 138552827412566))) (node (node (lf 4630683653) (lf 68723839311931) (lf 2040037) (lf 3285391)) (node (lf 14295408773) (lf 12027736546106338197510) (lf 1007667) (lf 15301640227)) (node (lf 56628540137479) (lf 14698586323) (lf 9445872513899808129212) (lf 786496)) (node (lf 11216124826914795126800) (lf 139103053717709) (lf 3326247) (lf 15435915366))) (node (node (lf 11208417415) (lf 1564735) (lf 62129722662989) (lf 1597456)) (node (lf 118209782145171) (lf 12175328519692063703106) (lf 1859795) (lf 12215189558)) (node (lf 876589) (lf 9002984002601856041108) (lf 9445881521099197104318) (lf 15302418532)) (node (lf 33538661720085) (lf 14967070935) (lf 3195197) (lf 139654083887216))) (node (node (lf 13892968591) (lf 17114325175) (lf 9298240007368015970476) (lf 12214255640)) (node (lf 1269909) (lf 15906611405) (lf 17114783975) (lf 12080119860)) (node (lf 4094009381) (lf 9076770979996205891734) (lf 3293443) (lf 14227865684)) (node (lf 34088551858214) (lf 59930162520101) (lf 3227975) (lf 34088551858214)))) (node (node (node (lf 1335429) (lf 4228358203) (lf 495452590436827174) (lf 3244383)) (node (lf 46732801122323) (lf 55531042021381) (lf 62129856946225) (lf 12215148598)) (node (lf 55528894275589) (lf 62128917192721) (lf 2072701) (lf 125356540198966)) (node (lf 12819226791) (lf 68725987057755) (lf 3244315) (lf 876640))) (node (node (lf 13221666949) (lf 68723839311917) (lf 2039977) (lf 3187075)) (node (lf 30238247673875) (lf 14430036103) (lf 67076786634802) (lf 876579)) (node (lf 100616656707719) (lf 14698569875) (lf 69827243663455) (lf 1925184)) (node (lf 3557187603) (lf 1826911) (lf 3260715) (lf 138553901154406))) (node (node (lf 1122313) (lf 69823350956087) (lf 62129722466349) (lf 15301640208)) (node (lf 118209782145159) (lf 1794255) (lf 16980582645) (lf 14228455508)) (node (lf 10994736881380318609442) (lf 52232641470535) (lf 141304359002353) (lf 1925187)) (node (lf 32988905898004) (lf 17114587351) (lf 3211583) (lf 32988905898004))) (node (node (lf 1204243) (lf 4362584124) (lf 62129856897071) (lf 14227767320)) (node (lf 1269911) (lf 6376005711) (lf 16577781943) (lf 117659824472116)) (node (lf 12685025453) (lf 136903762043093) (lf 3178761) (lf 15772319828)) (node (lf 105015777091735) (lf 59380406698020) (lf 3195211) (lf 105015777091735)))) (node (node (node (lf 1335443) (lf 4228341787) (lf 1892581) (lf 3342687)) (node (lf 46732801122309) (lf 15369609413) (lf 62129789829168) (lf 1335363)) (node (lf 99517145063557) (lf 1728595) (lf 68727664902236) (lf 131953610063926)) (node (lf 35737416622097) (lf 68725987057741) (lf 3227941) (lf 16912449632))) (node (node (lf 1543577607) (lf 11658900734477227950124) (lf 876643) (lf 3342715)) (node (lf 47832447000599) (lf 1777861) (lf 2007251) (lf 16107044899)) (node (lf 127005875298439) (lf 51132995510293) (lf 69827176546366) (lf 17046683712)) (node (lf 12282405043) (lf 69825498701911) (lf 3211569) (lf 16643981419))) (node (node (lf 11342520453) (lf 11732417495893935570990) (lf 110016824881924623630434348) (lf 16107044880)) (node (lf 1677901832) (lf 5436448837) (lf 16980549845) (lf 15436415078)) (node (lf 1433763) (lf 51682885648406) (lf 141304291852528) (lf 16107724912)) (node (lf 9002857885867424759956) (lf 6510329948) (lf 3326271) (lf 9002857885867424759956))) (node (node (lf 3422740499) (lf 1597507) (lf 69826438291503) (lf 15435874328)) (node (lf 999903581216882830) (lf 7449862223) (lf 2056315) (lf 12080472116)) (node (lf 15906349229) (lf 1794139) (lf 3293449) (lf 139652204838996)) (node (lf 9076653869361651925142) (lf 15369543845) (lf 3342667) (lf 9076653869361651925142)))) (node (node (node (lf 1409359877) (lf 12685107379) (lf 2040039) (lf 3309933)) (node (lf 12147925139) (lf 1630279) (lf 17248952557) (lf 14362001443)) (node (lf 125906229436549) (lf 6107619411) (lf 68726725247036) (lf 548928)) (node (lf 62126769446957) (lf 12839492372788973043788) (lf 3211559) (lf 131956697071716))) (node (node (lf 2617434119) (lf 12685058221) (lf 1925347) (lf 1376272)) (node (lf 10256777027746147745798) (lf 876621) (lf 2023603) (lf 16912769148)) (node (lf 12416524453) (lf 50583239688212) (lf 141304358756543) (lf 14362894422)) (node (lf 12282388627) (lf 12913153249393756520526) (lf 3227955) (lf 17046683755))) (node (node (lf 13758734477) (lf 140200551866551) (lf 139104396091565) (lf 286744)) (node (lf 1269907) (lf 7315497029) (lf 16443416757) (lf 16644374648)) (node (lf 1417261) (lf 135804250415303) (lf 3195139) (lf 16913031292)) (node (lf 1499191) (lf 106993846205060452603936802) (lf 3293509) (lf 1499191))) (node (node (lf 10403094675) (lf 811075) (lf 140203907735783) (lf 16643981336)) (node (lf 417827) (lf 16040714383) (lf 8523833435) (lf 138550545711156)) (node (lf 7449485359) (lf 6376087635) (lf 3178773) (lf 14362173526)) (node (lf 101717107974313) (lf 61029808365639) (lf 3293521) (lf 101717107974313))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd52281c4390a05 0x7ea3e7c2a1076a 0x7720f9c1f3097e 0x8fc0e9c1d30972) (w 0x7da0eec0a50236 0x45c0e941fb836e 0x13e429c47d1814a 0x1f5618c83568fa7)) (q (w 0x1f5e28b84a50671 0x149a3ecc4a50a71 0x72a293c52b0966 0x1f6e0d5852b812a) (w 0x1f7627483cb06c1 0x44a3efc09501a5 0x2c2ad855d0b26 0x1f8e05b80d28fc3))) (q (q (w 0x7a23f2c46b0a6d 0x12b41ab47e7894e 0xd2c25b83428fd3 0x148426183448687) (w 0x6ac0f4434b89ae 0x1fb628285208fd7 0xc6419d47ef89ae 0xd8c25e83688fe3)) (q (w 0xda614d834686c7 0x189c2d147f38156 0x1fd625484068b47 0x15343f647f786aa) (w 0x13643e447ed899e 0xf7420347f989a6 0x1ff618c83548ff7 0x198c3ffc4290ce9)))) (q (q (q (w 0x200e31885ee9003 0x1bf2402c5050a49 0xabc0264807885e 0x20262548354809b) (w 0x1c62405c26703e5 0x7da406c6c7085e 0x1ca2407c4eb04ce 0x1caa408c6c90852)) (q (w 0x1c0a409c6c90842 0xd9a40ac737101e 0x13e429a4817855a 0x206e0d581cc9033) (w 0x19da40ec4a50a69 0xa541a0481f8842 0x208e27c85369043 0x203a412c5050a45))) (q (q (w 0xabc1b14827836e 0x20ae12785389053 0x10bc3ca482d89f2 0x161405e482f8da6) (w 0x61c0c181e69063 0x61e14a83428307 0x14a2419c24704e5 0x149a41ac38b0886)) (q (w 0x15a42c5483788b6 0x133c26b87728ad3 0x136426b86ec8b17 0x16c430a85f49073) (w 0x57241dc14f058e 0x7e241ec43d0906 0x6ec0eb483f825e 0x6a421c0a31083))))) (q (q (q (q (w 0x4540e94845855e 0x53c2b685b2908f 0x212627581f68b67 0x212e12184d90a49) (w 0x14ea2c3c62d0b0d 0x135c1a2484d88d6 0x15b42c6484f8756 0x1aec3ad801a8b1b)) (q (w 0x2146010881a8eb7 0x214e1d6845d0a4d 0x9ca42ac2af06cd 0x37c0434857849e) (w 0x216e05081bf10b3 0x7ca42ec24303ad 0x97c0ae485f825a 0x76c265834884bf))) (q (q (w 0x137c08c829910c3 0x2116141884490c7 0x7e2432c4ff0a71 0x12b419e486789d6) (w 0x16c62d8814e90d3 0xe22435c42d0cf9 0x101a072c32f01ca 0x21be1ee886d88d6)) (q (w 0x2172438c4b30a89 0x147a42ec1b709b2 0xe142664873888a 0x21d61d48186870b) (w 0x79a43bc4f90a35 0x200c3114879849e 0x150243dc479058e 0x18b42b0487d8a0a)))) (q (q (q (w 0x220600585ad10ff 0x8ee11d824102b9 0xb1c005887f0be1 0x220e0d581c890ff) (w 0xfba442c62d0be1 0xedc1aa48878946 0x38c1d283889113 0x223625581e69117)) (q (w 0x572447c1ab03cd 0x15aa11ec23d048a 0x12a41f6456b8ada 0x5c40ae456d8672) (w 0x7ec0ec81d704ba 0x27c4204891836e 0x224e04f885c9083 0x217244ac1bd02b9))) (q (q (w 0x13e428b4897814a 0x226e28384cc9133 0x227638784450e2d 0x9d244fc50d02b9) (w 0x113428c48a1845a 0x229618783d89147 0x15862b185610015 0x158e0e684ad0675)) (q (w 0x34a453c22d0a35 0xb7c28b48a9815a 0x4d444a81f69157 0x6dc0ea4895820a) (w 0x22be04a881a915b 0x72a440c881029d 0x8b404a88b1894e 0x1b2436288b3914e)))))) (q (q (q (q (q (w 0x16b62d6814e916b 0x22de19d84a50a2d 0xfb245cc4a70a2d 0x17c416348bb8946) (w 0x8fc11c815c8be3 0xce4252851a8473 0x22fe1d7854a917b 0xe22460c4c503b5)) (q (w 0x142c1e480e381c6 0x5c60b881d69187 0x20aa462c0950399 0x38411048c7894e) (w 0x232e10081fa9193 0x2a466c4a70a71 0xd6a2adc55d0ab6 0x110444f455d815a))) (q (q (w 0x22fe27b88be913f 0x233e07d80ff1189 0x7aa468c5050a85 0x12441ec48d38356) (w 0xd6425681ea91ab 0x2366222851691af 0x36246dc2670a95 0x129c28d48dd8122)) (q (w 0xedc37148df8396 0x6fc26648e18da2 0x28442c48e38652 0x216e194885a90b3) (w 0x1462472c2610a95 0x1832473c44d0462 0xf0c401c2c71006 0x143628688e491d3)))) (q (q (q (w 0xfea3fac7f506b1 0x11ac29a48e58992 0x23b6242815c91d7 0x2052477c3dd0811) (w 0x42c0e94815815a 0x11d423b883a91e3 0x23d6254840a91e7 0x101a47bc46b11dd)) (q (w 0x111428c48f98946 0x23f614f841291f7 0x4d40fa48ff88d2 0x23d647a83589203) (w 0x1daa481c29f0815 0x104a482c77108d6 0x15ac005490789da 0x97e132825e8ad7))) (q (q (w 0x242626e811f03b1 0x150c485c19103e9 0x2436275850504ca 0x6dc0fd818f03f1) (w 0x12ec284815d031f 0x5c60b881d8921f 0x2446091824703e5 0x11ac24b49138a76)) (q (w 0x23c611188f0922b 0x7ea48bc4690a95 0xf74205491984be 0x22460c788909237) (w 0x7d248cc4eb1231 0x120c44f491d808e 0x151248fc5490a8a 0x129c27b81e9048e))))) (q (q (q (q (w 0xb1c44285dc9243 0x13041fd48858526 0x9842a249238a42 0x1522492c89f02ba) (w 0x4822a3c5470976 0xae081802b02e6 0xf820b9c43d0911 0x41409c43e1850e)) (q (w 0x119621d84648273 0x482233c43b08cd 0x139446541218206 0x116621984588913) (w 0x115222bc43308ad 0x3f409444558866 0x4ae07e812a8253 0xc8a0dac0ff0369))) (q (q (w 0x9e4149432384fa 0xa9613d82a48527 0x442153c27b054d 0x10d423d411181f6) (w 0xa4613c829088f7 0x11e223ec43508f9 0x10dc1ef4479886a 0x44e07d811287bf)) (q (w 0x22522a4c4d51245 0x2dc40a489589de 0x232e21a88f2902b 0x2a3f0c0fb0fc1) (w 0x157c00545678ace 0x2e2b2800a8abf 0x53a2b2c5a9029d 0x16bc0a745a98b56)))) (q (q (q (w 0x16ae2df81b4829f 0x6d22d7c5c10369 0x16f40da45bf8b86 0x16f62f682c6836b) (w 0xb1a2e0c5ef058d 0x17d416345c38be6 0xb1e2fb82c68bdb 0xc8a2f7c6010645)) (q (w 0x18641ef43238c06 0x17ce319850287bf 0x140a2fac6370a05 0x18bc2ce45038c6a) (w 0x178e31785e28b3b 0x15922fbc62f0c15 0x18bc0da45658c5e 0x16f631785bc836b))) (q (q (w 0x171a2cac6310b29 0x18c42af45c78c62 0x16a631885a88abf 0x15ca2e0c6310b81) (w 0x18b42cb45738c5a 0x168631685a08b2f 0x179a2eec62d0bb9 0x18b42d545e78c5a)) (q (w 0x180631386248b57 0x17f22bac6270ae9 0x189c00545fd8c4e 0x53e313814e8017) (w 0x15da2e1c6270b85 0x18542c145778c2a 0x177e30a85de8b07 0x17fa2f4c6150bd1))))))) (q (q (q (q (q (q (w 0x185430945ff8c2a 0x159e30a85668c07 0x175a2f6c6150bd9 0x17642be45d78bb2) (w 0x166e2ec859a8afb 0x169a2c8c5d90b21 0x17642bc45a78bb2 0x17362ec85cc8af3)) (q (w 0x6a2ddc5d90b75 0xb3400d45d98ea6 0xa16142801a859b 0x6a140c2810035) (w 0x9dc00d460b8ea2 0xa0e141801a84ef 0x6a143c2870035 0xb4400d42cb8596))) (q (q (w 0x184e366801a85a3 0x6a30ac7470035 0x1c8400d46198e76 0x189e3af801a8c4b) (w 0x6a316c7630035 0x1cfc00d462f8eae 0x18ce383801a8c63 0x6a31ac74b0035)) (q (w 0x1d0c00d46378cda 0x1b36375801a8cdb 0xb4a00dc6470035 0x1a6416940198032) (w 0x4600882d28c8f 0x191a00ac01505a5 0x1ad42ec42d38d6a 0xf8608483e08bb3)))) (q (q (q (w 0x9da305c6b30c15 0x42414342778d2e 0xf7e08083de850f 0x1852309c6870c25) (w 0x1a7430c46158d52 0x189634986248c33 0x18b2313c6bf0c4d 0x1ae4317462d8d86)) (q (w 0x18c635086308c5f 0x18d2319c68f0c65 0x198431b46358d5a 0x191e352866c8c6f) (w 0x6a336c68b0d99 0x22540f9401b8c7a 0x1a6625581cc8c7b 0x1b3628f844307f5))) (q (q (w 0x1bae0d781ad1101 0x4400a80190eb5 0x244c47747078f72 0x5dc292472188d6) (w 0x130c39fc4650e77 0x135c1a2834305ca 0x6ac0e5434b8696 0x1d1e12f88488e87)) (q (w 0x1d2e37d846b0de9 0x7623a8c1a304e5 0x13640db8753822e 0x1cfe39f85208eaf) (w 0x13dc20984690a6d 0x6a40f4475f8982 0x1ee601681d48ec7 0x145a44ac5db0521))))) (q (q (q (q (w 0x21fa479c3ef0946 0x72a489c31d0636 0x14142a2492390d2 0x24a60578560924f) (w 0xb1a432c3b310c9 0x14d2495c3050612 0x1252496c92b09fe 0x130c1b3492f888e)) (q (w 0xf6c41a849a9263 0x6e60dc88c8906b 0x125a499c1b11101 0x222a49ac433086a) (w 0x222e28383c70656 0xcb619680c5010d 0x24de04f80df0376 0x24e6060800b0b11))) (q (q (w 0x11623b1c76303b5 0xcfa49dc5ed0c3e 0x2304294493d85be 0x24fe0d981e89183) (w 0xe3419c4941815e 0xe341d983d69287 0x13a41e78926928b 0x25262748926928f)) (q (w 0x14924a5c4ad03d1 0x53c2e4494d8a12 0x2c2c0494f846e 0x25461b683448b03) (w 0x2a41a249538152 0x255e173852492ab 0x20823eec2a90fb9 0x2ac4224821874e)))) (q (q (q (w 0xe241a2836100fe 0x208438383a1078a 0x1aec26c836d0fba 0x25662748505064a) (w 0x18924adc0ab0689 0x257600880150032 0xd924afc4a703cd 0x543164961815a)) (q (w 0x12524b1c7c10022 0xc241ed49658886 0x25a61f787a492cf 0x3ec08083ef0d4d) (w 0x25b617b849492d7 0x2582494c0b31251 0x3f407f81eb06da 0x11ac24a4961864a))) (q (q (w 0x25c6067862c92df 0xfb2414c0cb1051 0x1d143ae8973888a 0xf6a4bac27904fe) (w 0x14643dd4977872a 0x23ea4bcc4330872 0x1714119497b89f2 0x11141ca88f28b8b)) (q (w 0x9640a785d292fb 0x10e428b497f841e 0x215606588549303 0xd8a4c1c1b1095d) (w 0x13f428d4985879a 0x2626274854a930f 0x1d6a3f9c4df0fe5 0x14da4c5c0c50196)))))) (q (q (q (q (q (w 0xce24c6c17d02fe 0x82a4c7c27d04f2 0x26460e981db036e 0x10cc2de861b08ad) (w 0x257c4c6499382ca 0x17e24afc17d02f6 0xd824cac3130b7a 0x115a4cbc4ed055a)) (q (w 0x15ac2f0499982ca 0x266e13c80270522 0x2676192836d06c9 0x249a4cfc54f10f9) (w 0x10dc1f749a184ce 0x26962a789489347 0x8544d3c5ab0b59 0x5f40bd81ec9353))) (q (q (w 0x260621989809357 0x15b24d6c1630a3d 0x261a4d7c4510516 0x22ec28b49b1844e) (w 0x2724d9c45105ae 0x10420545818b02 0x5fc0bd88ee936b 0x26e61ee83ee936f)) (q (w 0xcec19f828b1225 0xbdc20349bb931e 0xfc4da49bd85e6 0x26fe16b8290936b) (w 0xc4a4e0c3dd07d9 0xe7a4e1c2c1057a 0x170c2b08607011a 0xc944a849c58be2)))) (q (q (q (w 0x76c262852492a3 0x264e1708992938f 0x10cc4cc85b30c41 0x10e421a85349333) (w 0x92c28085389393 0x27362a787309397 0xcdc4cd49cf8e6e 0x273e4e7873493a3)) (q (w 0x271a4e9c2e107d9 0x137c4a849c789b2 0x275e1ee89b493ab 0x14d24ecc4430a41) (w 0x276e1dc83d905e2 0x14624d1c4331345 0x9ba4eec45302c6 0xc944a949df8496))) (q (q (w 0xf9c257495389be 0x22ec28c43e78a22 0x22ee01882808a23 0x1c224f0c32512a9) (w 0x221c4ee49d593aa 0x5944d649dd88a6 0x278e16b8338935b 0x15142a5847f0ab1)) (q (w 0xc941b6881693cb 0x1c2405489d493cf 0x27a6054834893ab 0x91c29c49eb864a) (w 0x22ee08188ba93db 0x25724f7c0cd03f9 0xb6c2b6495d8e5e 0xee429c49f185ae))))) (q (q (q (q (w 0x10cc21b83ec93e7 0x27de280853693eb 0x1364120845f1049 0x20162a7880493f3) (w 0x6414149fb89b2 0xb5c16d87d693fb 0x17b430f84548faf 0x2206117888093ff)) (q (w 0x9ca4efc22713bd 0x153c4fc4a0184a2 0x4400a86309407 0x96a502c7810032) (w 0x33c1b34a078ba6 0xae2504c4f1055e 0x1143838315052a 0x1f741b08367078a))) (q (q (w 0x282e157832509d2 0x1c1a506c31b0671 0x1aa507c3ad074a 0x7a201ec16b007a) (w 0x128c28e48c7918e 0x5940b0816307de 0xdb419289969423 0x284e2348534932f)) (q (w 0x249250ac2ef07ad 0x27e44a4887d0326 0x8ec22f85229293 0xecc2f649f982ba) (w 0xecc2f84a178772 0xde41e14a198772 0x250e18d89429437 0x258e3e0801912c5)))) (q (q (q (w 0xd1250ec3cf0eed 0x214a50fc32506de 0x203a2a9c5530486 0x15344124a21819a) (w 0x28961ca83d69447 0xe4c513c30b07b5 0x41c08181d49453 0x28b614f836a9457)) (q (w 0x15b2517c3950e35 0x27f22b6c395088a 0x18ba4fec2a9055e 0x28c63da8019002a) (w 0x1fca519c2d707d9 0x13ec28b47f3864a 0x28de1178274946b 0x28e615483cd06c1))) (q (q (w 0xa0c083889b05a5 0x93c4634a3b850e 0xf8621f83e0918f 0x75a51ec0a3068d) (w 0x28f414147b98f72 0x1fcc19282af056a 0x255e4ab8a22856b 0xa9251ec4f90fc9)) (q (w 0x28fe1dc8a190bce 0x1fba520c1b71441 0x150a521c45d074e 0x2402522c48304d2) (w 0x8e40eb490184c6 0x7fc3874a478152 0x27843674a498daa 0xdb415a836093c3)))))))) (q (q (q (q (q (q (q (w 0xbbc47442b5864a 0x144030806a9497 0x2c02c8313032e 0x16bc2bd85f9029e) (w 0x12bc147808d036a 0xc6c27d83390676 0x16617789b11496 0x164030ca11146d)) (q (w 0x26cc1d782b50d9e 0x1b5c1ee83db07ae 0x1b6434286cb0d92 0x704216841b0d0e) (w 0x13a429685590916 0x1b3a02cca490aaa 0x7fc035c9e106da 0x1641c5839513aa))) (q (q (w 0x6d64db827280b3 0x263c39c42b5849a 0x15ee1e7854a8627 0x101a4dec9bd07b1) (w 0x16cc14f862b08f6 0xc941b6896106c2 0x275602182a492c3 0x18ac23d840711de)) (q (w 0x12bc07f85b30bd6 0xc4c47484fb06fe 0x26041ee82b512c2 0x26cc03083af1362) (w 0xa4c2ef861e80c3 0x10b42ac42b588aa 0x1640ef820b0c3f 0x82e50a83da80b3)))) (q (q (q (w 0x2586126812503cd 0x24a44d9c12703d5 0x27862d885ad0ace 0x284617882ed080d) (w 0xe5403549bd937a 0x2904363406b8716 0x106c03086d6942b 0x122c10583db07ae)) (q (w 0x1ac36a84e90a5a 0x1642aa8559142a 0x1860d484ae80b3 0x7d2035c19d04e9) (w 0xf141b04555825a 0x16630f8058942b 0x1b22525c1690221 0x156402c8a4d885a))) (q (q (w 0xa3c049833e80b3 0x29462348408949f 0x2f2529c22d0a31 0x206252ac00b0b12) (w 0x13441a34a5788d6 0x296e222849694b3 0x148252ec4eb11a1 0x11142884a5f88b6)) (q (w 0x1476228851c94c3 0x4e2531c22d10e5 0x12e02581910822 0xa4a532c30f07b5) (w 0x482533c55b0bb6 0x242a534c1d902e2 0x324309490b8326 0x27c3094a6b8186))))) (q (q (q (q (w 0x2ac051861294db 0x139448e848894df 0x11c09c491d836e 0x29c609181f2808f) (w 0xd02539c0950675 0x242c44f4a75864a 0x29de12f85470a8a 0x1262484c0a51211)) (q (w 0x2945364a798346 0x29ee1d883d694db 0x26b413a4a7d871e 0x49449949ad845e) (w 0x24ce0f681e91282 0x29fe1bc837f0675 0x2a0607e80ff03cd 0x9ec541c0b706b1))) (q (q (w 0x25419e4a8584fa 0xd12543c27904fa 0x1344544c341005e 0x2a361ca898e9517) (w 0x151a547c24f0ea1 0x23940ed4a918906 0x29c14d834291cb 0x1cf4541866a9527)) (q (w 0xd1413e827b06da 0x9fc13c83ec952b 0x2a6608c81da952f 0x2a6e273847f0a81) (w 0x2a7613e827b1111 0x260a54fc22d04dd 0x9ec1ac4aa18426 0xa641a34aa384fa)))) (q (q (q (w 0x205e2768816954b 0x1b2a1fcc3f90691 0xf442a34aa7885a 0xeac2944aa98902) (w 0x13dc2574aab89ae 0x44a556c27f04fa 0x11742904aaf8b2e 0x14145224ab18716)) (q (w 0xd9417c83669567 0x138c1b7836485f3 0xd141718346956b 0xd84024836485c7) (w 0xb9617284648093 0x138c192836f0091 0x2ae61db882c956f 0x2a9255dca850cd5))) (q (q (w 0x135c4104aa589b6 0x2af6192836d1043 0x20a255fca8d0eb9 0x2a1c3744ac1879a) (w 0x2b0e26b84d90e72 0x297a562c13f03b5 0xca41a24a5f89aa 0x12860c684a0958f)) (q (w 0x9b2564c4290d95 0x2ab42944acb849e 0x2ab60d587430446 0x7a2451c22f1145) (w 0x2b3e0d58acd849e 0x7a2568c22d0391 0x153c5594ad3815a 0x252256ac4e91567)))))) (q (q (q (q (q (w 0x254c37449498a9e 0x22419e8aad0e72 0x1cf454b844304fa 0x1c144ba8ac3150a) (w 0x1d14553875504f2 0xc9454a4aad9592 0x25d45618a850e7a 0x1c1455387551592)) (q (w 0x90c4604705955a 0x1c1439c8a870dd2 0x2b0c54b8443155a 0x9fc1f8810b12ea) (w 0x1d14553875504f2 0xeac18947059592 0x2b244ba87050716 0xc4e3358aa70eaa))) (q (q (w 0xd92382c29914e9 0x1b2a460c32b078e 0x13c40fe4a758262 0x116c2a78520950b) (w 0x11ea54ac4d50a0a 0x13ac46d4a97830a 0x133c2a684f4954f 0x2ab613381f489eb)) (q (w 0x762561c13103f1 0x21b2564c1b709ba 0x29c2436c27f04f6 0x1d24214840b041a) (w 0x22243b08267082e 0x2b40e0831304fe 0x1cf413d827d06b2 0x1b2a538c4f30e82)))) (q (q (q (w 0x8641374ad78842 0x16a411281ad095e 0x61408681290b3e 0x1d2448d840707e2) (w 0x9ec538874515ae 0x1c3a6869504fa 0xc4c0ef827f04f2 0x14bc55387608e8b)) (q (w 0x11a41d7831309ee 0x9bc10889a68a5f 0x243a686951352 0x4a24d3c31303be) (w 0x269c0a285af0b46 0xc4c0ef8009000e 0x102c29784af030a 0x9fc13e827b080e))) (q (q (w 0x1cf413e827b06aa 0x99c0fe40078e8a 0x7fc365400989d6 0x1d1437481b703f2) (w 0xc4c003874909de 0x1d241898a75015a 0x9f413d8359000e 0x7fc0eb40078e7a)) (q (w 0x1e1b680068a5f 0x168e0ff81191591 0x2afa3a2c24303b5 0x1b2c0ff874110ba) (w 0x22454386e90626 0x19ac13e8279067a 0x1e38f80070e72 0x6e24d3c7e903d5))))) (q (q (q (q (w 0x13bc0fa41b984c2 0x29d618c835894e3 0x2afe1708379058d 0x20ea4f3c4ed13cd) (w 0x4a2564c25304aa 0x2b5e203840b030a 0x2b6604780970ad5 0x18da56dc3951179)) (q (w 0x19ec00880150032 0x297612f8a5c95bb 0x2b7e05b87e903d1 0x14840bb821d02b9) (w 0x445184ae18a4a 0x1bac0e54a318f6a 0x1c1626d87048dd7 0x2856274832b1429))) (q (q (w 0x6ac0d7802914a9 0x295619b81cb039e 0x17d2557caaf0b59 0x5a428f4ae38702) (w 0x65417f817295cb 0x8c457281c8832b 0x7ac021835885ff 0xbb41534ae58176)) (q (w 0x2ba62f6850295cf 0x1022575c42f0d09 0x1d4a576c6ab08d6 0x20fa3a9c4df0156) (w 0x97c0fa483f819e 0x3e40ec81710276 0x7fc27581b70d62 0x4ee1b687f281f3)))) (q (q (q (w 0x1a9c35b844512d5 0x1a9e3428429085a 0x40407e842115d9 0x20cc42446b18d6e) (w 0x34c20480ad091e 0x3e421080890d56 0x10a4358896b0d82 0x13640db810101fa)) (q (w 0x1a440ff86a70d7a 0x1a1432f842d0d6e 0x1ac6277890081f3 0x4b43f9c26303e5) (w 0x24061d783569067 0x20741ab4aed8a96 0x2bbe26581d8903b 0x2bc607f80fd03d5))) (q (q (w 0x2bce192836d1549 0x251e5408247128d 0x2bd623f84e711a1 0x2bde07f80fd10f1) (w 0x1b0405b89470d3d 0x3fc07e887903d6 0x3e4346865f0d22 0x110c111852890f3)) (q (w 0xf6c24d82750716 0x18ec4a3c1a3061e 0x153c28286910d6e 0x18ee43c86a309b2) (w 0x1a4235bc0b715e1 0x170c2f7487995ee 0x18ec43c86c08bdf 0x23aa31dc0f90d1a))))))) (q (q (q (q (q (q (w 0x14d243cc4f9076e 0x1fc2578c4f9076e 0x1adc32f4af9872a 0x103a35bc0f90d1a) (w 0x103e23484c3145a 0x151c259841500b1 0x18ec35e847f0a96 0x1adc34f83cf09d2)) (q (w 0x1b0454082470d46 0x3e43468aeb15ee 0x130c156836a80b3 0x18ec02c85590a8a) (w 0x1adc34f83cf09d2 0x2b432f8a81048e 0x1b0407f80fd03d6 0x3e43468aeb15ee))) (q (q (w 0x1564528854680b3 0x2bac31d810101fa 0x151c2078544882b 0x103e274810101fa) (w 0x152c261890306d5 0x40420a840f093a 0x1adc34f83cf09d2 0x7ac0568a81048e)) (q (w 0x2bdc36080ff01fa 0x1aaa07cc0f90d1a 0x16634880f900b2 0x3e626d82990691) (w 0x3f602c88cf0d11 0x732207c39312cd 0x16434480fb01fe 0x11fe07e865e882b)))) (q (q (q (w 0xf5a24ec3ab0a49 0x13fc257463b876e 0x40407f831f0d1b 0x1a4616c839e8203) (w 0x2222355c63b0d45 0x1ade4ed82ed094a 0x1a4416c86050b7a 0x1a541db810107b2)) (q (w 0x1aac23f86a70d5e 0xb8416c849a8203 0x40608086a28d2b 0x25aa0dec1bd1191) (w 0x2aac22186850852 0x1b0428281c90446 0x1a6c07d80ff0202 0x1a2435386bd08fe))) (q (q (w 0x23fc40e40fb80b2 0x7d405684c906b6 0x3fe1db84ef03e6 0x1a6a080c39511bd) (w 0x117c2934685919e 0x1aae27b85448d47 0x1a7c1b686850cbd 0x16602c868901f6)) (q (w 0x1a6a2edc5e30bb5 0x3ec34f832508fe 0x213c35386bc81f7 0x3ec02c84150112) (w 0x16632f80fd0d36 0x288a07dc27f07bd 0x134450f40fd899e 0x1056100891c87bf))))) (q (q (q (q (w 0x19aa23fc3251569 0x153c57a45e3950e 0x13d627084f48cbf 0x1d5a342c36d0e09) (w 0x137c4f5468983fe 0x1a7e26f895a8d37 0x2afa353c4f1107d 0xe644d746af8866)) (q (w 0x1b0628289568d7b 0x282a382c4331275 0x137c523475786da 0x1d7e25d875e907f) (w 0x2772467c4d913f1 0x67c51b48ff82c2 0x24762758a769207 0x1b0249dc4e713c9))) (q (q (w 0xb644f846c18a9a 0x1f5e1cc87d692af 0xb1a4a4c4e91291 0xfe24adc38d0726) (w 0x149429389c70986 0xfe605482430756 0x75c018813f0241 0x130c26281750692)) (q (w 0x90c42589c70a4e 0x4fe26b83ab0152 0x299a4b5c10f0399 0xe9442549af80b2) (w 0x2c41ac49c78a0e 0x13ac4d049dd8642 0x83c10881e69343 0x5f4446840893cb)))) (q (q (q (w 0x2dc06a488d82fe 0x27c627584cc93d7 0x1c44cd49f98a0a 0x282e02c80d901ae) (w 0x21fa50fc0b106ad 0x1f541aa80b10542 0x18341e0487f80b2 0xe4419c4a238b82)) (q (w 0x6cc0f54a2d858e 0x22ac19c4a378172 0x9c4404a478732 0x16419d83390a36) (w 0x156c2bf80989103 0x11144dc4a5180b2 0x29de242854a94cf 0x221e222888711f5))) (q (q (w 0x139c209843d11d9 0xfb40b4845691db 0x2ec528445787e2 0x1262540c0b70172) (w 0x1c12543c17b030a 0x2ad624a849902ca 0x146a297c1b70a5d 0xfc05f4abf845e)) (q (w 0x14d205fc1e903ce 0x14da575c4ff0776 0x17ac1534af58fce 0x2bee0d6852a95ef) (w 0x2bf625a84c70691 0x2bfe1ec82d907ad 0x156a465c0591195 0x164005455b80b2)))))) (q (q (q (q (q (w 0x157e02c855e8017 0x15aa489c0591225 0x1642b0456b80b2 0x159e02c85668ac3) (w 0x16ca2d8c0590b61 0x1642d645b380b2 0x159602c85648b5b 0x53a2d4c0590b51)) (q (w 0x1644dd414f80b2 0x24e602c89389377 0x26a241dc0591075 0x1644a749a980b2) (w 0x274602c89d0929f 0x16024e2c0591389 0x1644cd458180b2 0x266602c89989337))) (q (q (w 0x24a24bfc05912fd 0x1644f0492980b2 0x24ce02c893293c3 0x2952564c0591591) (w 0x1643754a5580b2 0x2b6602c8ad88dd7 0x184a02cc059155d 0x16940954aaf8142)) (q (w 0x170c3034b018ace 0x16c2582c6911607 0x16940944b078ace 0x164c0894b098ace) (w 0x26540ce883a9617 0x1542ad856e961b 0x1f82588c96b161f 0x2544628b110042)))) (q (q (q (w 0x16b42d081289623 0x26ec1be8ae89627 0x543234ae9895e 0x2c563c880190022) (w 0x102258bc56b058d 0x1a0258cc1eb0956 0x2c6e1c583950a52 0xe6a078c0f101d9)) (q (w 0x1f8258ec5bd0c0a 0x1f860e481cb004a 0x11c429a82ef0929 0x20c62af8830963f) (w 0x2942590c1ff1159 0xec42f84b2380e2 0x5fc23c4b25876a 0x2ca612f854a964f))) (q (q (w 0x1d4a561c4ef1585 0x2ac1a4475383fe 0x2dc0f44b2b89be 0x4c42094b2d8356) (w 0x2cc621086da965f 0x1ef2599c3950675 0x10ec1c583950a4e 0x2cde1db87d2966b)) (q (w 0x10ec22084d70a45 0x133404085d89673 0x10fc22087b903ae 0x17c42f382a68103) (w 0x2cee0c2812a8bb3 0x35252dc46b14b5 0x113441d4b3d812a 0x7d402381f6889b))))) (q (q (q (q (w 0x2cfe1878498808f 0x110419284f10999 0x2d0626f81b7087e 0x2bda5a1c0b706b5) (w 0xa7c2ae4af78ad6 0x1576277841303fa 0x2d160f584ad1505 0xd5a5a3c321095d)) (q (w 0xebc46d4b498172 0xa0a5a5c43d0882 0x231a017c02f00fe 0x79a03fc3b7016e) (w 0x252c54148c7919a 0x15ec3e0494b816e 0x94088457b849e 0x1104123857a969b))) (q (q (w 0x5b41f7457b887a 0x13a43e04b4f82ce 0x20ea2bdc57b049e 0x8ac2d94b518312) (w 0xe544594b53844a 0xa8c05d88f49167 0x4442cb85ac91eb 0x13ec1c8851696ab)) (q (w 0x2d6621786da96af 0x2d6e25884bf03a9 0x18aa5aec42d0db5 0x11bc41d4b5f8b66) (w 0x2d8e27c851896c3 0x232a5b2c24f1479 0x42c0e74b67871e 0x2dae1238a3c96d3)))) (q (q (q (w 0x2db622484471075 0x2445b7c08b13c1 0x1ed65ae87b496e3 0x26725a1c3b71685) (w 0xc8a5aec4f1019a 0x292c1f643238ad6 0x22c58b4a4b87e2 0x2dd60d681c896e7)) (q (w 0x2dde1dc84750a69 0x28325bcc9d70acd 0x159430d4b7b8722 0x6fc06188588c37) (w 0xa8c48d48598652 0x254626b895096fb 0x27da5bfc0951245 0x6142d94b818496))) (q (q (w 0x2e1605b87d49707 0x2e1e27d83790a2d 0xf5c1ec838f1255 0x2c405a856a9713) (w 0x13f411485189717 0x2e3e1f581c8971b 0x7ea5c8c4210f51 0x58c41d41fb83fe)) (q (w 0x8bc0cf826c9727 0x2e5e0b28494972b 0x1ed41ec830f0ca9 0x136437c4b998f22) (w 0x9d4111822b0a52 0x2e6e21d8441033e 0x2e763c0857b0e5d 0x1cba5cfc5590a85))))))))) (q (q (q (q (q (q (q (q (w 0x181c1ce4ba1953e 0x181e16e85c38b86 0x7fc0db86a70101 0x9ba040c4f109b2) (w 0x13ac5a54ba3849e 0x2025a5c3b70f82 0x2d2c3c086db0486 0x2bec2d840819732)) (q (w 0x126450b82230332 0xf4c1c98b351736 0x2e643a784310716 0x2d6429685570cf6) (w 0x244a59ac7b50916 0xcfc2b183090052 0x11ac59a83db0676 0x1ea43a784310772))) (q (q (w 0x36401b8b991662 0x20437c809501a6 0x236a040c67b0f6a 0x2043c087c109e2) (w 0xebc21e84411696 0xec2b040819732 0x2a0c06b808d0126 0xc6459280b70fc6)) (q (w 0x19ec5cc874f0862 0x13644a386548ac7 0x2c4232ac7b50882 0x223c3ef80d9007e) (w 0x1d4437c80950356 0x9cc4a0819f0caa 0x1c542b187810af6 0x19ec3a7840f0102)))) (q (q (q (w 0x1e443de872f0f6a 0xec01c8b448103 0x15cc02a4563816e 0x1d3c2188655964a) (w 0x14a246dc01f1732 0xc241ed838b0486 0x236a21dc43b0882 0x34c06b89470ac6)) (q (w 0x2d2c38a80b70e5e 0x135c21d8b990882 0x1e4433d80810ede 0x267221dc7b50f7a) (w 0x13a426681a915a6 0x9bc1118b390aae 0x122c21f84410af6 0x135c3da8b99075e))) (q (q (w 0x1c543978b59064a 0x10ec3c08b410af7 0x10ee3de80810ede 0x236e1a482b7109d) (w 0x2242a584bd0756 0x2dc59680d3048e 0xedc5a587c10e2a 0xebc21e84410f02)) (q (w 0x1be433d84d71732 0x2e641d78b5c95a7 0x1dbc21d8ad30af6 0x2063de87910102) (w 0x1ec06ec21701b9 0x16442b589410366 0x16a42cf4217858e 0x145c16c84948877))))) (q (q (q (q (w 0x2dac3d4457b8896 0x1ef622284948edf 0x2e4221dc43b0255 0x15ec41d4ad3947a) (w 0x2b0c3b781fa9623 0x7fc0db84f1019a 0x1dbe3da80810db6 0x2b4c5cc83b71739)) (q (w 0xedc3c0876f0e2a 0x2043c88b990db6 0x15642a346db8f6a 0x1dba569c7c10edf) (w 0xebc245843d048e 0x1f043da80810a1e 0x1dbe5cc8b590db6 0x101409288a31621))) (q (q (w 0x48c47687a90e5e 0x7a40f6829f0362 0x2dc3b7894b0fce 0xed41d88b4b0e2a) (w 0x10c40ad86b502aa 0x1e445cc874f087e 0x1f043da80810cf6 0x15642a041558db6)) (q (w 0x1f040aa878109d2 0x122c21e84410db6 0x2042878b99075e 0x16c20aacb590f6a) (w 0x1cbc0adc2510496 0x14cc473857b142e 0x2e643a7843109f2 0x91c56987b50102)))) (q (q (q (w 0x2e641d7848b087a 0x1ed404087910a1e 0x2e840aa86f916b2 0x20604081550df2) (w 0x291a0aac9d714e9 0x14043f244318632 0x10fe17a82c6887b 0x722220c5a70251)) (q (w 0x128c204454182c2 0x1ad623588eb0cf7 0x20ea36dc38f1075 0xe5c51346f98762) (w 0x1cbe05d85608e2b 0x10223a7c12711e9 0x16223b7c1810312 0xae205fc0bf0016))) (q (q (w 0xbbc24c42b98606 0x104591478185ee 0x1ea609b8a6c8f23 0x2e2c2b582a306b1) (w 0x854108826c8f6b 0x144c4dc47c18b7e 0x1f0411b8111095e 0x83c5a785990b96)) (q (w 0x275c13982750ace 0x274c19c451387ba 0x16bc25747c18516 0x11ea2d7c439029a) (w 0x28b23f3c91b05ea 0x12ba476c5e10526 0xbd440c48f586fa 0x556151815493a7)))))) (q (q (q (q (q (w 0x2e2c53f86090739 0xb7413c835906aa 0x289e18c833b067a 0x28b61ec8ae706a9) (w 0x1b5a523c57900a9 0x1f3c5164a758836 0x15842f582c7164a 0x34c05880b51716)) (q (w 0xa3c36c86d3071a 0xcec19e827905ba 0x99c32f4a2d8632 0x16be21b85ae95a7) (w 0x2c461c884fb0a35 0xf5c176838d0be1 0xc641ec835515fe 0x255e4ab83da9647))) (q (q (w 0x2c8c1da8b2512b6 0x2e2c2b0800b0b5e 0x14622d7c319016a 0xa2c19c4b3188a6) (w 0x15ac4ad82c7166b 0xd6401d83b50762 0x1b4c2d780d70faa 0x24c04686cb0db2)) (q (w 0x28b60e08319145a 0x1b4a499c24d1265 0xa8c3e08561164a 0xc645418abb07ba) (w 0x23404980b70faa 0x2ce651686d90fc6 0x2a0c1798abb15ed 0x24c05b87d50632)))) (q (q (q (w 0x2ce451687e3011a 0x2ce42b180d69673 0x16fa516ca2d016e 0xbcc2de4b39842a) (w 0x29fc1ce8a270c0a 0xc6419d833d05ba 0x2d065c5895a944f 0xc6419d83b501a6)) (q (w 0x2d662e782589697 0xb741478563042d 0xcec19e89eb14fe 0x1f5418c8a8305e6) (w 0x13dc29a4217816e 0x13f428c4b5d8a52 0x2e6624a87b29723 0x14da5cdc403095d))) (q (q (w 0x1cb44ad4b9d849e 0x2e9616e89ae9743 0x3645d3c023135d 0x1f5405880b51753) (w 0xcf416e86cb145a 0x2212516c3190676 0xd6406a82f30046 0x2eb601180d89757)) (q (w 0x2d2e18c833d1696 0x1b643658a2d0da6 0x1f5453f8baa945b 0xc6419d833d05ba) (w 0x256c4f183da975f 0x2c8c1da8b2513c7 0x2d45c585610da6 0x24c36c86cb0632))))) (q (q (q (q (w 0x1b5a5d8ca2d011a 0x10140f64bb3882e 0xf041278bb595ea 0xbcc2af8af70c1a) (w 0x2ee60d1849a976f 0xec2b589e3058d 0x1b2c36983b101ae 0x28b404680930db2)) (q (w 0x1f5418c835905e6 0x13ac3d849e39762 0x1722516c1f909de 0x16fa2e4c235029e) (w 0x10c416345bf8ace 0x2ec61dd83bd09f2 0x2eee115810d039d 0x14e429d837d087d))) (q (q (w 0x2eec5c5856702b6 0x2c416e8095051e 0x2e2c069443f816a 0xa3c2b08b22977b) (w 0x2d40588319067a 0x2543698b4b0faa 0x278c36586d90d8a 0x1f5405880b51752)) (q (w 0xcf416e86d31696 0x1b2c36c80950676 0x278e18c89e30d8a 0x12ba598c22f1661) (w 0xdf457582a707fe 0x89c5c84bbf8582 0x127e24f85569783 0x13641c58b1b1096)))) (q (q (q (w 0x2c6e1ca86810486 0x22142c680030179 0x14d441582f512b6 0xb743358b1b09ee) (w 0x14b4334838d0082 0x1ad4488884c8b1b 0x243e040890e9223 0x12ec27b89ed03ed)) (q (w 0x10e421b84ae9787 0x19f42a7884a978b 0x2f263418bc78a0a 0x2f2e17682f50929) (w 0xbd45e6c4ff058d 0x14ea5e7c53b0a72 0xbd42f64bd188e6 0x129c46685351672))) (q (q (w 0x83c29c48cd9392 0xbb41ec4b398a02 0x2f5627581fc97a7 0x2f5e1cc83910be1) (w 0xcf25bac22916e9 0x17d25d2c33b174a 0x12ba2fac37d0426 0x9c3c84bd98432)) (q (w 0xc643ea833906aa 0x153c3c947918cd6 0x2f762a789a097b7 0x20dc1118b690a91) (w 0x1a542e14b6988b6 0x7d234ac78106f2 0x1c0a5efc107020a 0x2e403d4be19342))))))) (q (q (q (q (q (q (w 0xa4c2ef859880f7 0x24fe05c893e97c7 0x18f20aec08102b9 0x204448463d8102) (w 0x8f6040823c9123 0x97a11cc0810471 0x20411d425f8102 0x249604089248477)) (q (w 0x1d1a48cc0811231 0x20400847478102 0x5604080148023 0x252200cc0810031) (w 0x20446749498102 0x20fe040883e919f 0x24724fec08113f9 0x204570491d8102))) (q (q (w 0x29760408a5c95c3 0x1eea040c0811651 0x1c44184b299302 0x13f44c14be58cd6) (w 0x2f9e008866c9307 0x16c25f4c0c903e5 0x23c428f4beb849a 0x15942e248f191e6)) (q (w 0x278e4f186628b8b 0x23414587b5058d 0x293c19d8339131e 0x59c0884bed8632) (w 0x2fbe222897d0a3e 0xd645f8c03b01ad 0xb1c2b08b8b17e7 0xce4046828b0be2)))) (q (q (q (w 0xc6438f8a4f0676 0x2fd633483b1076a 0x288c17982f70ff5 0xc6419c898f0516) (w 0x2fe61338a7097ef 0x16fc2d281490251 0x1fec20482a30ace 0x2df42df4bfb87ba)) (q (w 0x2fec23d8149030a 0xcec03987b50c56 0xf7418c84af149e 0x2fd65fa872696fb) (w 0x2fee3738a730cd1 0x2ff63808a730d05 0x2b92478c44511e1 0xbbc4b64ae58356))) (q (q (w 0x25b62228b871446 0x2b62526ca4d0e61 0x10b43e34bff95ca 0x9e420788849803) (w 0x6400a8be6910b 0x1b3614486cc97cf 0xf025facbf51021 0x184a601c2bb057a)) (q (w 0x1e92602c0110032 0x29144924c078852 0x2a461348a90948b 0x10045504c098476) (w 0x303620e87109817 0x303e37280950ccd 0x199437a808d0f69 0xc645ff4c118632))))) (q (q (q (q (w 0x35c2b1856097ff 0x2ffc332808d1252 0x2ec4d54c13981e 0x93449f82730ac2) (w 0x305e4d685b0982b 0x187e279861f13c5 0xb5c5928c13058d 0xf6c01383b1076a)) (q (w 0x263c18c83390fe2 0x30544d88c169827 0x305e4da8ad6982b 0x165c60cc3eb0225) (w 0x129c59281c905fe 0x8b428f851b05be 0x147a60dc6e10d8a 0x1b9438d8c1d845a))) (q (q (w 0x15ac01d8358983f 0xc640468b8b01ae 0x1a0460a86669843 0x2c9416385ed1842) (w 0x9c4c783b1076a 0xf6a611c3190672 0x21c40b84c2585ae 0x13ac330891d04ce)) (q (w 0xb1c6118c21036e 0xec41da83af184a 0xce4013898f0112 0x187c5fa87f10632) (w 0x309e21487a290e3 0x304a614c4a70391 0x229c3404c2b90e2 0xb1a616cc211822)))) (q (q (q (w 0x7d40988c2d184a 0x99c2a284c509ee 0xc6419c8027131e 0x306c61584eb0fe2) (w 0xec41da83af10e2 0xc6419c8027131e 0x21c630f8bf50fe2 0xc6419c8c251845)) (q (w 0x278a60dcbf50fe2 0x229c3324c2383fe 0xb5c16348a78d02 0x9c4c783db1842) (w 0x30963f883190672 0x309461188710d05 0x21c660d83b50762 0x99c30f84eb0d55))) (q (q (w 0x30941d78683114e 0x306c5fa83b50762 0xc4c511461f90e2 0x1c4420e87168d57) (w 0x306e20d867c90e3 0x21ae33a88f110d5 0x158c440893315ed 0xc641ac8abf1362)) (q (w 0x2d3c2d848f181ae 0x1d440d1824d04ea 0x12bc21681b10f8a 0x2bdc2b783dd00aa) (w 0x158c2ad8567174e 0x23454180b701ae 0xc6419c87f1004e 0x2e9e21687169267)))))) (q (q (q (q (q (w 0x30ae1798a8106b1 0x10c2b2824d03d9 0x26604c8a510afe 0xf9420185b301f5) (w 0x24fc51b84af049a 0x180c60a40fb80e6 0xaec01383c10c1e 0x294618c8339057a)) (q (w 0x3056511838111e1 0xa4c4b68bf710e1 0xbcc1ac8b8b0bc2 0xce401383130d56) (w 0x199c30f89e30632 0x2df460648718fe2 0xc4c1f1896d113a 0x1374472489d8c3e))) (q (q (w 0x88c44e870f0232 0xe045c38b110886 0x70433388710582 0xce414487f10112) (w 0x30aa438c9e30632 0x1fc418c8339004e 0x3ec4788098913b 0x2e1c55f8a8106b2)) (q (w 0x21c444e8a230702 0x9c0e083130c3e 0x26c43f883190672 0x10a4363409997ea) (w 0xa2c52880fb8e1e 0xc4c30f8bf50132 0x26618c83390fe2 0x2fd435583811265)))) (q (q (q (w 0x2a0c179861f0626 0x26438d86e10d02 0xa2c61346ab8632 0xce404c86e10d56) (w 0x106438840998632 0x1c3c17982f7080e 0x128c0e483eb1446 0x8b428d8b11094e)) (q (w 0x187c36386e5183e 0x2fd404c83390626 0xfac3f046ab8632 0x307411682ff0392) (w 0xcec0478ae50356 0x3052438c3190672 0x199444e808d016e 0xc6419d8339004e))) (q (q (w 0x187c355887117ea 0x1aae5fa80990626 0x1aac16f8a51183d 0xce419d83130c3e) (w 0x26618c8bf50132 0x1aae112822b0b61 0x26630f80990f2d 0x1ec2435c5a310d5)) (q (w 0x17841498bf7101e 0xd640568b8b1586 0x263c30f8a2305e6 0x1fc418c8339004e) (w 0x21c604c8c23036e 0x21ac438828b0f15 0x22430f89e30b46 0x308c18c83390fe2))))) (q (q (q (q (w 0x10b43c948718132 0x16fc05a8bf2913b 0x26c44c783e5095e 0x70418c8339004e) (w 0x18521f2c7f1011a 0x1e9440780c90186 0x278c435811707ca 0x75c26e81d303be)) (q (w 0x224611851b0446 0xe045c381b70fe2 0xf965fa809910e2 0x21ae33980950de1) (w 0x129c60e822d171d 0x1bd2438c8a70cca 0x1fec37d88e5883a 0xbcc17782f70f7a))) (q (q (w 0xa2c43880951446 0x1fc419c898f0c3e 0xc641f289e317ea 0x101c20c86768f7b) (w 0x128c51182f305ee 0x263c30f88a70cea 0x1ef44f183e517ea 0xd6405a89ae90e3)) (q (w 0x21c40468a2305e6 0xce4013898f0c3e 0x21c63de87f10632 0x106460886171805) (w 0x21c416f8c1d0de6 0x9c4c7861f0f7a 0x2fd43f883190672 0x23923dec9e307ca)))) (q (q (q (w 0x77c4b686fb16fa 0x187c4f1898f0132 0x229c04a82bd0582 0x2fd43f887bd0702) (w 0x3044476409987ca 0x26437983190832 0xaf41c088a7012a 0x263c4f187bd0582)) (q (w 0x1fc418c8339004e 0x146a04cc3e517ea 0x1f42160c3eb1852 0x30c09686270472) (w 0x203c5ef81f50192 0xf960db84eb04ce 0x26630f80990f2d 0x19f430fc9470c71))) (q (q (w 0x141426c87bd885a 0x11242d648718d06 0x8ec085817907de 0x6a40d881d703b2) (w 0xf740aa84af0ac2 0x19ca0aac4d90632 0x2fd44f1809910e2 0xed41d88c2490e3)) (q (w 0x12bc0d48ac4914f 0x136418c83dd02aa 0x2396210878c82ab 0x90c47281551139) (w 0x288c1c089e30d4a 0x2643868a8305e6 0x2340448a4f0626 0xc6419c828b0676)))))))) (q (q (q (q (q (q (q (w 0x22140aac871114e 0xc6419c833b004e 0x19f433983b1076a 0x5544f18675084a) (w 0x229c214878a90e3 0x5564f1815510e2 0xcec438c08910b9 0x26418c81551846)) (q (w 0x41c08181d882ab 0x22761ee83f0910b 0x1bea472c4230cf9 0x21aa476c67d012a) (w 0xc640aa833b1826 0x139c1348a7691e3 0x25b621086f49267 0x18e24c7c4290d89))) (q (q (w 0x153c47683db061e 0x229c3f883af1342 0xc64435833a914f 0x23c40aa8099114e) (w 0x26618c815517fa 0x24c06b85631389 0x1a04453c0b702ab 0x19a2478c3130e36)) (q (w 0x229e1898703114e 0x2f1a4d7c0931841 0x136445389af0c3e 0xde41c588f10a0a) (w 0xc4c4ad8393072a 0x1a02453c099076a 0x19a2478c3131696 0x79a528c3131696)))) (q (q (q (w 0x92423e826f1816 0x110c2d984950362 0x20d42948199033e 0x2d2c3338bc70486) (w 0x23c428284d914a2 0xf4c1ca838b0632 0xc4c2f6862912b6 0x2641c98379076a)) (q (w 0x153c60489fa906b 0x20d6453883491e3 0x97c165812f03e9 0x28ac08a811908ca) (w 0x225c4fd8b210a52 0x13ac0db82431126 0xf94449c4d90a0a 0x2641ca838b13c6))) (q (q (w 0x2a0a1f2c8351846 0x2a0c33948358632 0x27ee214870e914f 0x288c17988a70e19) (w 0xe6418983790632 0x145424b48a78132 0x229e45387968a2b 0x24c04687b508f9)) (q (w 0x1a5419e860102fe 0xb743088617092a 0xbcc2e183c105b2 0x14a45ed88350886) (w 0xc64121884b0ce6 0xf9404c83790716 0x1c3426c85050a1e 0xb661f288a70626))))) (q (q (q (q (w 0xfd223ec22704dd 0x10343c64601888a 0xbdc0fa81230262 0x13ac511826705e6) (w 0x2641bc83990e82 0x1b4c16c8c23036e 0x224c3cb461187ca 0x308c04c838b0c22)) (q (w 0xb661f286d305b2 0x211a1f2c25f0aa9 0x1846132825f0472 0xde41ca83991445) (w 0x185e41a82f30132 0xde41c981551695 0x1bc441a82f3016e 0x1ba404c86650c2e))) (q (q (w 0x26bc5a5415585b2 0x1a560d186408c2f 0x152c37d84690932 0x268413385050a9e) (w 0xe541e986ff0dce 0x1b942758099075e 0x35a0aac2d902aa 0x554378484780a2)) (q (w 0x65c375415585b2 0x1934116827500d6 0x36405a80230e4e 0x21ac19e874101a6) (w 0x5540e083190ce6 0x199a16cc099072a 0x229e0e08c0f1696 0x158449f80dd00f5)))) (q (q (q (w 0x2ffc0e6833d0052 0x164418c8ae50356 0x19f42348a7880f7 0x153c31c86690a96) (w 0x1a044d082670a0a 0x1646275809501bb 0xebc2c88b4b01b9 0x1ec45384eb07a6)) (q (w 0xe4c59283b512b6 0x55404c85e306f2 0x85c05b8bae80f7 0xcf45d68a2681bb) (w 0x19cc43587410632 0xb640aa81c100f6 0x72c1128ae880f7 0xa3c1ee8561035e))) (q (q (w 0x4f40044155867a 0xfac0b48b0a842f 0x129c01485190ab6 0x2c45bf81cb039e) (w 0x1c3a16cc095016a 0x203a2c8c711082e 0x46459048a78352 0x9740ae4a2389ba)) (q (w 0xf7456b425d84c6 0xed430b895a944f 0x1ec04c87610f32 0x199a03dc07b0d06) (w 0x2eb419e40999126 0x185e18c89af1716 0x199c3408c230131 0x256a04cc9e30cca)))))) (q (q (q (q (q (w 0x185c449c3d905da 0xd5413d8099135f 0xf5c1c583950faa 0x2fea04cc07b0632) (w 0xf62528c1c10632 0x2e2c43f85eb15ce 0xd5405a80d90046 0x1f542f1833d0632)) (q (w 0xe3418c8669012a 0x1ec04c8a510726 0xf6402782b894a3 0x21fc39542b981b2) (w 0xc644088421051e 0x29de04b8be490ff 0xd540208af91166 0x1fc253cc7d50632))) (q (q (w 0xc641aa804114ee 0x5543ff4a818faa 0xbb44ad8ad90bb2 0xd542f183d91646) (w 0x5561c9838d0632 0xd5402089e31502 0x294453c87d50632 0x29ca528c07b0132)) (q (w 0x178c1aa8a51135e 0x1ec18c80990faa 0x26be5c286688133 0x1e4618c87910675) (w 0x141426c861f1791 0x1e441c583950d02 0x2644d78b850cca 0xe540aa461f80f6)))) (q (q (q (w 0x1f5405d861f07ae 0x278c04c8b85135e 0x17d4257409980f6 0x257205dc56b07d2) (w 0x2ea0aac3c907a2 0xcf40e681cb12d6 0x17d608a8b208177 0x1bea30fc4290de5)) (q (w 0x10453b4791885a 0x168c3c549af86aa 0x6dc40a4a518de2 0x209c38648158cd2) (w 0x219c3474827815a 0x9c2347c107020a 0x2644134271936e 0x18da413c07b0faa))) (q (q (w 0x1bc2433c09f014a 0x1c32413c099104e 0x209c3788a779846 0x2e1433948278132) (w 0x209e03d88270132 0x2e9216cc22d05b1 0x6a40e680bb0052 0xc6419e8741101e)) (q (w 0x1e2c0d480ba94f3 0x1d0409e842917aa 0x99c39382d914f2 0x1c3405680b50162) (w 0x21ac5398b850faa 0x70403d83190ce6 0x2643698741104e 0x8ac08681c88133))))) (q (q (q (q (w 0x4f600a8c048177 0xb661eb861712b5 0x2b0c3d882a10f32 0x2b43808c23036e) (w 0xd545c2871d0dc6 0x1ec3b087d50632 0xdd415c46178132 0x13cc1a683310f32)) (q (w 0xcf41448355053e 0x185c18c8683012a 0x1ee03d80990d06 0x9ca04cc1b71585) (w 0xdd612682b98332 0x24fc30bc1810255 0xbb41634827946e 0xf644a28aff1716))) (q (q (w 0x29e613d83b70126 0x22241db87d50cd2 0x19a2540c31900f6 0x21fe020827b10fe) (w 0xb741db87d51112 0x2a0419d838d067a 0x1c9c4f1807b0632 0x32406186249503)) (q (w 0x8ec096826303e6 0x136434986890a5e 0x2b0e0978be8957f 0x2b1611d825d10bd) (w 0x2bd40f684051675 0x17a41534ad9849e 0x10140c2812b0b4a 0x93c29d88c705ea)))) (q (q (q (w 0x1f5418c83550082 0x12c42aa42a780f6 0x7740ec823904ba 0x15560db81170fa2) (w 0x191e06180c90c8d 0x2ba619b828f1779 0xfc404984530221 0xf74574833d07da)) (q (w 0x191c04c878d17da 0xc645d8859b0aaa 0x1a943a083bd0776 0xedc4f18a511846) (w 0x191c562455580f6 0x1364344852f02e2 0x1e5a528c1b70d4a 0x278c6118a510aaa))) (q (q (w 0x2b622aac07b076e 0x24c021855f0b3e 0x37441a894103da 0x1554386824f016e) (w 0xedc54087410ce6 0x24c2b540dd80f6 0x2ba45d54555811a 0x9ec5d883bb0fe2)) (q (w 0x13e4218831906b2 0x30c31b4a5180f6 0x8ec12e8ac310be 0x1364344852f02e2) (w 0x1a260db86610d02 0x264562c85d0f5d 0x2ba642e87a295b3 0xcf257ac2790c0d))))))) (q (q (q (q (q (q (w 0x2e2a528c31914a2 0xedc3398a51175a 0xeec3f882dd058e 0x22419e8279077a) (w 0xedc2e1807b0632 0xef41dd87f105ba 0xc64044833d04f2 0x14da06ec0dd00f6)) (q (w 0x2f5c44045c388e6 0x1f4c05e82510b0e 0x10413d89cb09f2 0x1ec3ea831906aa) (w 0x2c8e09488ee94a3 0xe4416380931715 0x9ec27c843114a2 0xcf4038833906aa))) (q (q (w 0xbd403d87d50632 0x1ec18c83551032 0x2efc4c983ec94a3 0xa84289872107ba) (w 0x2b142df8ae90bd6 0x1a2404c80930aaa 0x9ec05689cb0b46 0x22419c83550082)) (q (w 0x1f5418c833d00e2 0x1c861ee87c08a27 0x278c3868c230a25 0x2a0406e8a5100f6) (w 0x1a04611885c8a27 0x29442898a790cce 0xd543ea833d0112 0x1ec540831901ba)))) (q (q (q (w 0x1c419b88808a27 0x12bc03b88cc8f83 0x1fc41c885d907fe 0x10c412882f50f82) (w 0x272c27c87d31032 0xc641aa804104f6 0x1de03d8a810faa 0xa841ee868d17d9)) (q (w 0xc642d18ad915d2 0x1040568be50e1a 0x9c19b8a770112 0x1ec3ea831906aa) (w 0x9c19b85bf0c76 0x9ec4e589e300e2 0x1f5418c83550082 0x144c03b807b1502))) (q (q (w 0x90c511443181ba 0x36414786810cea 0x2efc1ce45a38046 0x15ac2df85eb0c12) (w 0xd54020827b1396 0x168c4fd439d8632 0xb741ce828f13c6 0x1f5403b84310fe2)) (q (w 0x144c03d8a8101ba 0xe76472867480ef 0x1f5403b80b10ce5 0x16bc418407781ba) (w 0x16322d1c319174a 0x13cc011828f01b2 0x2c6c6118bc28b1b 0x2b42968667036e))))) (q (q (q (q (w 0x168a2d7c4f30faa 0x1dc2d780b10b1a 0x9ec28984310fe2 0x1f5418c83550082) (w 0x374153807b01ba 0xedc37840779502 0xb6206ec07700f6 0xa9e18c835517a6)) (q (w 0x1bc216cc2a112d9 0x3743ea8665054e 0x72203bc0770dd2 0x21ac19e40dd82d2) (w 0xedc03b83190382 0x263413641c980f6 0xef41dd86068863 0xef603d83b704f2))) (q (q (w 0x73c0b480291831 0x125a289c22d0a32 0x144c393458d88e6 0x1dc27c83b7066e) (w 0x9e403d8bb10b36 0x29cc33945138392 0x1dc03d83b70a26 0xef40e445138632)) (q (w 0xedc33941c98a26 0x1dc0e48a7300f6 0x10441841c98632 0xd5404a808f012e) (w 0xc642f187d5067a 0x2ea21dec1c900ee 0xcdc13c843f0162 0x95a21fc04105ba)))) (q (q (q (w 0x19da289c5a90b9e 0x168e091813111de 0x16be0ad88cb0a75 0x17b42d7822b14a9) (w 0x10415082dd04f2 0x10fe21f86728b5f 0xa9c2d78bd30bb1 0x9e44e5843f071a)) (q (w 0xc641aa804105ba 0x21fc1aa42a78faa 0xe3416e87d50632 0x1dc1de82a70e4e) (w 0x1f52153c07b0392 0xcec53981c9135e 0xa9e03b82a70632 0xef60e581670225))) (q (q (w 0x2f3a153c2a713c5 0x15ac2b085ad04aa 0xb7459c802902ce 0x6ac19e81cd0396) (w 0x224a21fc1df0626 0x21ac3fe81df0626 0x1f5405c843f17fe 0x2b940e081c90ffa)) (q (w 0x1ec0ef83130632 0x1a3221fc2a700ee 0x2b9c14982c707ba 0x19cc1ea82ed05ae) (w 0x17842f581c90ffa 0xce419d809717fe 0x2b940d5843f14e6 0x1ec0ef83130632)))))) (q (q (q (q (q (w 0x1e3a03bc2a700ee 0x10d421c8535076e 0x10243d3407b80ee 0x10dc21a81230262) (w 0x13ac36c8aad0393 0x308c0db807b0f7e 0xa9e03b86f70e26 0xc441e085f70bf1)) (q (w 0x24d424a81a307a6 0x1acc21988f10f66 0x10d416282bf0586 0x1fc41c583af0f7e) (w 0x1e7426e8a988623 0xf06044833713ea 0x3542b18023176d 0x88c1ca83c1067a))) (q (q (w 0xb1421985190a2e 0x20d405b872d0e9a 0x6a436c86f70cf2 0xc6421c84af0366) (w 0xb161538077086e 0x42c08c89a30f39 0x136404487448783 0x1ec16287bb0622)) (q (w 0x10e425781a90e5a 0x1bdc1e084370632 0x1e9a03dc0770db2 0x12bc0f184090842) (w 0x10d421c83190faa 0x1b64153807b086e 0x8b4396407b80ee 0x78e21c84330a32)))) (q (q (q (w 0x22153c78f00ed 0xedc3df80d3015a 0x1c4c0e481a9054e 0x6ac33c80950db2) (w 0x10dc18c8439095e 0x1efa153c07700f6 0x1f5429a80ad0012 0x6ac38981c9054e)) (q (w 0x10e418c84af0352 0x1dc36c8437086a 0x30c3ad407780f6 0x20c110407b8192) (w 0x12cc08a875b02ba 0x8e429781d30fa2 0x7ec0fa812d025e 0x6dc3e584eb0c22))) (q (q (w 0x8861328ae08393 0x159a153c077100d 0x29e41aa42c5816a 0x1712188c3190faa) (w 0x10fe0c483c182da 0x1f243ca83950c75 0x17d22d7c07710ba 0x12c4131825d0472)) (q (w 0x4bc03d81f903e6 0x16bc04f80a50eb6 0x16be03b86bb036e 0x1d6c097807b03f1) (w 0x6dc0e4809f014a 0x16bc3e584eb0d76 0x9720e4c42f00ee 0x72415345af82e2))))) (q (q (q (q (w 0x17d621487a08393 0x72410181ff0df9 0x28f43d641c980ee 0x1dc21684210f86) (w 0x80e03b8719049e 0x80a2fbc3b70fa9 0x80e03b87330392 0x6e60ae889f0371)) (q (w 0x88c21688730f85 0x145a2fcc39500ee 0x25f2303cb5b1242 0x156422286070216) (w 0xebc2fc842d0f86 0x1c6433f80b707ae 0x1dc3ca83950a1e 0x1dc10187cb0392))) (q (q (w 0x17e621687c28407 0x212a303c0770f29 0xebc54846098716 0x18241eb82430372) (w 0x141435d854f1406 0x18461878bb88c13 0x14a4346c4430cb2 0x1f0c282838b0486)) (q (w 0x2dc2fb87cb0c12 0xf6a3a6c0770cfe 0xd42aa87c19256 0x2240eb81bb0eb6) (w 0x90c1d887d10676 0x18243e1874d07ae 0x19fc05b85f70f96 0x1c6418983190c0e)))) (q (q (q (w 0x1ccc03b87c90ff2 0x17d40e480770406 0x11ac47c420380ee 0x1d3611c81b88c13) (w 0x3f2101c42f0405 0x163207ec6c108ca 0xa841ad4465931a 0x49420447d1876a)) (q (w 0x112c22647f188de 0x80e10182a6889b 0x23623fec41d0f59 0x814303480789f2) (w 0x1ed43fe48318406 0x23453e8313058e 0xf5c1da8b330126 0x1dc33f8319072a))) (q (q (w 0x20c40e48203040a 0x81403b87a10d7a 0x2fbc3e147fd8406 0x2cd459285970ffa) (w 0xe5459983d70126 0x1e840e483130632 0x80c102867f1062 0x57c08847fd80ee)) (q (w 0x1eb449983f50372 0x23404983370f6a 0x14a422186bb0632 0x141412187f90716) (w 0x165c06980770f92 0xebc1da8b2512b6 0x1dc05b85f70f96 0xc4c05b87d50726)))))))))) (q (q (w 0x72438c88310ffa 0x80c10287a10cfe 0x16c019433780ee 0x76c0dd875b00ae) (w 0x1eb449981b9022a 0xb1c2b080350f6a 0xce4144828b164a 0xec4044808d0126)) (q (w 0xf5c19d83af076a 0x1f242828243066e 0x17dc3e587fd0ff2 0xc4c18c87a11062) (w 0x1c6433f80b70d76 0x72403b8203040a 0xaf 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14563614787),(4,1148518522240155798),(5,1805979735667294212),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496784),(21,125355601207437),(23,7342691439533838475398),(30,18437889839228799787532295),(35,609136019573626447386241253544),(36,9076798002144061571207),(37,131404995559591),(38,7932847631706153353351),(43,68915450200555162796990516),(44,32040223829836485148057604),(48,98414478770258),(53,35738154803217),(59,8120885333),(61,1116993323036344440),(63,4685909891719199383577),(64,631424986976139917556459077794),(76,8523224525002711048342),(93,454899300049502253),(95,1744450652739608897723787269685252),(110,490925348289396781),(113,1126021967399051474),(114,1126021967399051411),(120,1004423675800354956),(124,1031445275242807444),(125,12214632502),(126,631425893781212124466986320044),(127,571985728915503451014106456151),(128,4612122914324513988628),(136,1315079681447600132),(137,1315106069726666756),(144,1026915284316102788),(148,1324087980348203014),(149,1324114368627269638),(156,1035923583082487942),(157,118211795656837),(158,119860593524904),(159,1153060608130326709),(167,1806001728584532012),(170,140202699489344),(173,14905541226988472623148),(174,102266259734690),(184,9002839869819446468756),(185,1080995317645164718),(193,30239925592079),(195,990910679573176468),(199,9076626847213997645974),(202,131957436235919),(218,463926291318947887),(222,1126004373065261239),(233,846777897163456660),(238,101167217877125),(241,8389484597),(249,855785096552431766),(253,9076653868811761819798),(261,6510313551),(267,9408672744140195569814),(272,5192928284428645734132113135296674),(284,103915996954786),(285,1139514621721690274),(286,139100905914530),(302,105015642783906),(303,1148522920622260386),(312,3800484178484821196847),(315,80273342496835),(320,887298196832829572),(321,896305396087570564),(322,950348591616016516),(323,124804368744580),(328,1459212463857246212),(329,1459221259950268420),(338,1468220762757849094),(339,810740847498403892),(346,33853944789819434383802372),(348,62126769553455),(352,37782953708079374922121269),(354,122406949266701350246432772),(355,15053020595190753755202),(357,923326993851793540),(358,932334193106534532),(360,986377388634980484),(361,119860593524899),(364,6641589022706522185780),(369,9002984002601856114836),(370,1080994217999245484),(380,9076770979996205965462),(383,563000534513369133),(392,314468810091798113996593373205),(393,1491011),(401,222855202075917003446466691076),(406,968371786755506323),(417,990910679573102740),(421,633901773527669423100053332116),(433,999917878962077846),(436,9002984002601855647877),(442,62126769496111),(450,74357940935342691024781490),(462,7517011992),(478,88255274419400942188396548),(480,32947139582506186584784942),(495,1121517267924459668),(496,15436906723),(498,5172623571047844377542671662915746),(499,37782953708079925550268453),(508,9445872510600803426485),(519,62128917225549),(522,1121500773102297223),(536,4686022469615054454831),(541,32040297616812779986280454),(542,572019281995743291),(543,274855635860936928313903366196),(544,1842001937495810054),(550,2535581007852476998544656895000622),(554,13429734148748914294828),(555,110016824881920225047052356),(556,13429788191944442740780),(562,572024230469533743),(563,1135039063399170220),(572,13503521126143398363182),(573,13503584177088541343790),(574,68723839320123),(575,1121518367436087446),(580,1121500773102297238),(590,9445872513900344942780),(591,141304291852525),(592,77380144857966262831538351),(634,1148557009912266936),(641,14905536733288342437946),(646,1148553160883421371),(648,563009333827764284),(649,32038895686787773938122796),(650,4612194985664661921840),(654,4612235513113438953532),(659,1153060608667254972),(661,382838957232504857),(663,9002857885317668872340),(672,270245118056210477),(675,1153061708313116862),(676,77380587570812985120686244),(681,1139547611097309365),(682,15089819494548301324294),(685,1751936540138848260),(686,4827785482278566801817606686490711),(687,1769950938648330244),(688,1787965337157812228),(689,391843405828792327),(690,1751958533056086060),(691,1823994134176776196),(692,3318039),(693,1842008532686258180),(694,4612194980717128228932),(697,3252489),(698,3285257),(699,3318025),(700,3350793),(701,563017031214809165),(702,3350799),(704,25389877416323669033009156),(705,3318037),(707,3252503),(709,139104663568468),(710,572019282331172911),(712,100062404050998),(714,3219749),(715,3252517),(717,3350821),(718,3186983),(720,3252519),(721,6752269531131325227032),(723,3350823),(724,1769972931565568044),(725,14646976032994075500562),(726,1783483730447679532),(727,604172472168378250068537655444),(728,1819512527466643500),(729,1842030525603495980),(733,3350833),(734,14352044320389790793794),(735,163425616602537183589726994436),(736,14499618272979467206722),(737,572024230469156911),(738,32038895677780574549164076),(739,3219773),(740,37480611406061045989883948),(742,3350845),(747,3350847),(748,262474119257666047147430658054),(749,2679109),(750,3252549),(751,3318085),(753,5704802357),(755,3252551),(756,3318087),(758,14942340130748496445506),(759,2150158273189152981948456065581074),(760,14610298737421724516418),(761,14757962780698666025018),(762,136350784225380),(763,572010484829167638),(764,136350784225392),(766,3285329),(767,3318097),(768,563012082606833700),(769,3318111),(771,136345885007957),(772,572024780225306694),(773,80273342496875),(776,508966138030858257),(777,92368775725188),(778,1026900988382969956),(779,1324114369768120326),(780,954843394345042004),(781,1643872141999194156),(783,98967388717108),(786,80273342496832),(787,1134987379439861884),(790,1143994578694602878),(791,1080944183911415920),(792,963850593599782998),(793,819735405523927094),(794,1035908187637710950),(795,80273342496792),(797,69825498677335),(798,8523251547150365327510),(803,100615448461408),(810,17614238573116593933007782423428120580),(815,1148557009375518910),(822,810728206269186100),(829,67627347927078),(834,125908847091925),(836,55617340025848370952110104),(838,9150652479649906171969),(839,1148519070989205558),(840,12839492372788973043793),(842,810710059696160817),(844,54429382639636),(845,990910129817288885),(847,8117540287063797440645),(849,9445872508950931800237),(851,7932928714643804070023),(853,14905446628856040955950),(855,15053034108739421585474),(856,1040432681274720431),(858,572019281996005414),(859,572010484829134927),(862,68726255427661),(864,9408979025203169960124),(870,604183958513105492052281958460),(877,20771337609745775615891122542405337132),(885,2150098844208105591415719610859524),(892,17614238573116594006839822205619388460),(898,307042076661112988414421516332),(899,1117012568181407864),(906,68725986926609),(912,463926292661289037),(919,119989097627488584571437060),(925,77380587633871627382128813),(927,633901773896676373164203933900),(929,32989040254996),(930,9335151479123860553876),(931,77075810226508334890238102),(933,8855473082259450224692),(934,1148517422460141730),(935,56630687752199),(936,62126769553425),(937,7859137233649826865285),(939,77078171670978891816689784),(941,1116972980930379896),(943,9261305965378909757502),(945,604171565363247488111751913494),(951,56631426015279),(960,62128782958640),(968,98967388815412),(980,8523220020302699618453),(986,1012666085185398941849200246788),(988,9002857885867424759941),(990,76473782561633374397014040),(992,123314603042287727168667714),(999,463924093772251215),(1000,463924093772226582),(1001,69827377741886),(1002,51682885672982),(1003,68725181653069),(1004,69825297276990),(1005,382838957366747161),(1006,1148536666665402575),(1007,46732801155094),(1008,247607957346947703477347958790),(1009,47832447000596),(1010,572024230469492798),(1011,906210194052786850746367066150),(1012,51682885394454),(1013,34088551882774),(1014,1148557009912430812),(1015,9445881522748330311893),(1016,508963389318815791),(1017,828762948495523990),(1018,495452589698629654),(1019,495452590168531014),(1020,134702322122872),(1021,60480052568134),(1023,11342217240),(1024,819224),(1025,12950091770787864870978),(1026,9408979022454189686972),(1027,572025879736918108),(1028,54432134520902),(1029,1148519072331514006),(1030,12214796342),(1031,1148519072331612310),(1032,819264),(1033,835648),(1034,55617340025824727357980695),(1035,1040450275608510614),(1036,69827377872990),(1037,30240126828564),(1038,572017632124526614),(1039,11342233624),(1040,1139529467276443853),(1041,69827377872958),(1042,9445881522748867313852),(1043,10847144930335655092230),(1044,122060287959175),(1045,572024229194113079),(1046,572025878461554743),(1047,983136),(1049,828762948495548566),(1051,9445872508951536042172),(1052,139104663273524),(1053,262470492037476332793191841836),(1054,9408924976506190790818),(1055,7859141737249454276770),(1056,1098981675520925843),(1057,9002970478057333629075),(1058,968383332164452484),(1059,13745371881479),(1060,9408695262688423854230),(1061,1153060609606779061),(1062,572019281996005438),(1063,1139529467276443796),(1064,247727117905764357),(1065,1153060609002676412),(1066,1108004270019068039),(1067,69823350890544),(1068,14295687315),(1069,117110270509203),(1071,7010591510958125162646),(1072,604181237950540163048856125588),(1073,69219120699700039325655188),(1074,69825498669118),(1075,99515802632216),(1076,46733808001044),(1077,98962489647125),(1078,69826572509251),(1079,572019281996062790),(1080,1139511873076895765),(1082,118761551667348),(1083,69827377725500),(1084,4686036006804967399511),(1085,2271904730338006202848682145497134),(1086,9445881522749001547998),(1089,32989040255012),(1090,1098979476296196244),(1091,563012082606768164),(1092,572010484829143110),(1093,16980336855),(1094,463901001477644326),(1095,34088551882790),(1096,609140250592629665003625169044),(1098,1747442840008957956),(1099,1139511873076895877),(1100,69827377856604),(1101,76473634987712128990462130),(1102,56631627382820),(1103,1148555905367113890),(1104,68723839246384),(1105,563017031214440493),(1106,62128917299217),(1107,1148519072331382835),(1108,10133643284),(1109,563017029805252677),(1110,9002857885867559002276),(1111,382836208453320729),(1112,67623992074260),(1113,4612122914324849532953),(1114,6641584539998488272921),(1115,563009333223923732),(1116,68726725247027),(1117,108312969494662),(1118,563000536661000252),(1119,9408947493954839863391),(1120,1108005919353659542),(1121,140202498285778),(1122,382835108740366361),(1123,572008833883758630),(1124,1126004373065261234),(1125,314470321470415540720478142508),(1127,633901773896662832675353378978),(1128,9445881522749001547966),(1129,30240126844950),(1130,508967787298537521),(1131,391851654179504150),(1132,563017031214735452),(1133,9335151500566686482580),(1134,29138735923205),(1135,563000534983155732),(1136,1144031964371361887),(1137,75566940623001156706558099),(1139,563017031214342189),(1140,311992929939422362203222278210),(1141,572024230469492830),(1142,1080962874132307989),(1143,60480052568102),(1144,77078356138423477673042082),(1145,563009333827960868),(1146,441403896880578610),(1147,572019281996062758),(1149,563017031214735420),(1150,9076870067985174544455),(1151,68726255132717),(1152,122601385639958),(1153,68727060570157),(1154,8855473099851636269140),(1155,8781690634858913120422),(1156,1031425481885761669),(1157,9076874545743393079471),(1158,77380661434325732129390767),(1159,626473526762809314453939830934),(1160,55617339886213690410459230),(1161,262468981064678267941168398340),(1162,572019282331623472),(1163,9408965512753543889007),(1164,77075810226509984157679766),(1165,56631627399206),(1166,633902377326298265033976938658),(1167,633902378211998707192077582498),(1169,382843355748802580),(1170,77380661402821424854696098),(1171,9445881522749001416894),(1172,14647012062339038109700),(1173,123314603042287727034376258),(1174,8275537589216073184804686313168962),(1175,508967237811044429),(1176,9261373529272213880982),(1178,7584178224),(1179,14429888659),(1180,25994340335139282386731012),(1181,77078319285482021289967806),(1182,490942942623146004),(1183,47832917008403),(1184,34088551653395),(1185,53332421550148),(1186,69825498669141),(1187,76473782561602588071436305),(1188,77078356138423477337497762),(1189,391851654649405465),(1190,9445872510600199241915),(1191,37480611392548597437677612),(1192,1139531666433941652),(1193,120960709206197),(1194,9003002018649834406069),(1195,454916894853079117),(1196,77078356169944826304176248),(1197,123314344747336099095494722),(1198,119860593524800),(1199,69822679752751),(1200,463906499438460975),(1201,1144034165945630846),(1202,130299712094288),(1203,62128917282893),(1204,9371972879435973804068),(1205,454892702778163205),(1207,572019282331623504),(1208,76774722469722402436710526),(1209,563012082607079492),(1210,138553766846531),(1211,68725986992208),(1212,16912310332),(1213,572025879736918076),(1214,4612194980717128228900),(1215,38085074315869460290191404),(1216,8389484636),(1217,563003834994483255),(1218,972895730905170070),(1219,68725651243067),(1220,9408965508355497582782),(1221,1117010915222388856),(1222,69827176046639),(1223,15369404468),(1224,74962403673991226116571284),(1225,307042983687532610109160570929),(1226,277330608654923736974124138512),(1227,127008492937429),(1228,307042983687456031321362907180),(1229,3099395315889445421062),(1230,1108007568553975958),(1231,9408979023553701462238),(1232,1153061709319749815),(1234,9408979020803647135934),(1235,423386197419933718),(1236,262462330902642123870004674578),(1237,30239858483222),(1238,68725651284013),(1240,68725651284027),(1241,463901001544548359),(1242,56631425687559),(1243,56631627227183),(1244,59380540940324),(1245,262473817100029646078455365636),(1246,56631426293839),(1247,1459212464192790532),(1248,59380540940356),(1249,1513271053555212304),(1250,168797668150216573936684183442075429158916),(1251,140754468692149),(1252,8523702366),(1253,69825297129531),(1254,1157565308946219072),(1255,1157494381789184064),(1256,3431436709216217350150),(1257,572025878461669447),(1258,1468220762757849127),(1259,56631627014151),(1260,9445872513900345000045),(1261,69827176439887),(1262,47833453633555),(1263,69827377504315),(1264,144296838723706290810476723457673614475268),(1266,33539064520742),(1267,127008023158934),(1268,9003002017000365523125),(1269,391843405828882440),(1270,105011884277854),(1271,9076766462650871070886),(1272,77078245471472032650027186),(1273,572024229395554366),(1275,69826370846779),(1276,77078356151936474907336882),(1277,100066900344886),(1278,8043748802220791185540),(1279,2271899778577775274351287710793772),(1280,69823350833199),(1281,1148557009375109293),(1282,981902380337037398),(1283,14757962747159199006766),(1284,972895731106373767),(1285,3099395315889713774598),(1286,50583642480708),(1287,1139547059999326328),(1288,56631426162767),(1289,131400163344478),(1290,1148538315999994054),(1291,122408425186410819356295234),(1292,119688342092277903713206338),(1293,12913288357382778961998),(1294,1004420928631717972),(1295,423386199231766547),(1296,1148536114828992690),(1297,1031427681043259561),(1298,68725987065941),(1299,10847149441632870776838),(1300,53332018831377),(1301,1098981675520925859),(1302,55617340012335922936791142),(1303,9297978721614351212598),(1304,1080983771162443888),(1305,486444291670548557),(1306,68726725247067),(1307,47832447107091),(1308,1108004270019068111),(1309,42041825443638678169279933591151755396),(1310,572025879736934462),(1311,2576128492272047038839695990079494),(1312,1148536114828992693),(1313,9445881522748665798861),(1314,633902378359595188227398795426),(1315,1841981044291584004),(1316,1026922432013566006),(1317,10773353456489376153604),(1318,917568),(1319,454914145603756037),(1321,563017030878896181),(1323,572025879736934494),(1324,9187451443338951557268),(1325,4686036006804967432240),(1326,77380661434355418943291554),(1327,9445872513900143747292),(1328,563012082606833724),(1329,4612194980716792520757),(1330,62128917282833),(1331,563012082741321764),(1332,604183654732200676539210301572),(1333,100616589467780),(1334,99517077823622),(1335,959366237707739270),(1336,8523251547150365376678),(1338,16174612582),(1341,53332488708183),(1342,68725987041367),(1343,52232909922324),(1345,391858252256043033),(1346,7932955736241568268438),(1347,62127776063527),(1348,9003002018649834406021),(1349,9187469459386929922181),(1350,68725986992195),(1351,572019279445549073),(1352,1153061708514443439),(1353,120960776315013),(1354,1148557009375502556),(1355,13503584177088541343783),(1357,9445881521099398504670),(1358,69825498636355),(1359,68723839320117),(1360,441397847553171511),(1361,5839020054),(1362,1031443076219551892),(1363,1148555359906676919),(1364,1153061708514320574),(1365,1139548160517644476),(1367,959359089606967428),(1368,77380587633871627650441309),(1369,1148557009711145135),(1370,2515298598550835422096582739853378),(1371,1121518367436087431),(1372,4686035998007800373303),(1373,5839020087),(1374,139102651064525),(1375,76471347316702669368885312),(1376,118761685901447),(1377,855785096552456327),(1379,9003002018649833898131),(1380,2576128490155799620174094440783916),(1381,571992890830938160),(1382,571992890495352854),(1383,571992890495377430),(1384,562985691106394148),(1385,1148557009375518903),(1386,1148557009375387823),(1387,10847149439983603335174),(1389,563003285440069692),(1390,119860593524760),(1391,423386197889835033),(1392,633901773896676362166604251298),(1393,15053110685878018891834),(1394,391858251249393671),(1395,1468229559052197894),(1397,69826371084375),(1398,631424986976139899957829845014),(1399,9002961468658854166676),(1400,572025879535558743),(1401,125908511531156),(1402,37480611550193828399530053),(1403,30830486412040401280090116),(1404,563003285574426644),(1405,382838957635182617),(1406,1022438075987951764),(1407,6510329933),(1408,30830043577577798159613956),(1409,12876304794493026664514),(1410,2515281262251981731508037960171586),(1411,262463237744553761983627837444),(1412,19949268479188366558019588),(1413,1747451633954234372),(1414,152464114477142015958780054190553332850734),(1415,2435051291319650533380),(1416,68725584339004),(1417,32038674285319895036256262),(1418,119860593524832),(1419,262470492037476332790507159556),(1420,495452587550883862),(1422,262472305979671137239970709570),(1423,572024230469533775),(1424,9002857885317668872356),(1425,88860106489297751022878726),(1426,119687567288493311217205314),(1427,13503521126143398363185),(1428,16912310364),(1429,8117526774614708363397),(1430,391847256133115929),(1431,74357719596934552016576681),(1432,563017030409134125),(1435,572025878663061566),(1436,69825297096763),(1438,382835107062530056),(1439,508967237542346769),(1440,17614238568164834107961725334996574212),(1441,4685909891719534927897),(1442,3210048751038498021398),(1443,549493036447842323),(1444,423386199232012307),(1446,1315079681447600149),(1447,55531914371117),(1448,2251609936497372893390938420232236),(1449,15089914069593136472110),(1450,32038674276312695781498884),(1451,68726725238869),(1452,14462814842529937571886),(1454,626471413061253009550160543838),(1455,1652879341253935148),(1456,18777597050402363529304283675741339692),(1457,69827377856572),(1458,4686036006804967137335),(1459,21104030009139818081447655068085469228),(1460,633901773564567414845756317716),(1461,860257356205662311),(1462,2292182188181463838263381710028846),(1463,1182079702824601934320332160512943456423944196),(1464,144296838723706290810587421937615168020501),(1465,17614096554156082120614521895129235460),(1466,68723436593188),(1467,572024229798355023),(1468,122407539720160235898421252),(1469,68725584339012),(1472,69826370871355),(1473,15089936610131060293671),(1475,68726725271643),(1476,123315045795675641727402050),(1477,15089828501747556081668),(1478,68726724976693),(1480,68726724984891),(1481,2150158270771006118243477641109550),(1482,563012080190865453),(1483,508967236401504301),(1484,1080924390957080656),(1485,4501469469831491633191),(1486,572024230267854903),(1487,631425591586668726654961828030),(1488,123314012687923975297712192),(1489,69823350931511),(1490,247613700556306142509884555268),(1491,100066900443190),(1497,15369306214),(1498,4685936904520669257750),(1501,454899300049461268),(1504,68726725025851),(1505,75866884406893704238850142),(1506,7181320242),(1509,62129655373895),(1510,123315119627687931564097602),(1512,572019281391763503),(1514,9408695262138332397718),(1516,441397847687389234),(1518,1148557009375445175),(1519,1107989974287311011),(1520,9445881522747389509686),(1521,1319609671501783044),(1523,981897982156111924),(1525,122105418783589787358388268),(1528,39034340687879),(1532,9408879910273146044582),(1536,139649319157872),(1539,139649319157860),(1547,10847149439983603335191),(1549,15503065112),(1550,563009333223759925),(1556,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a02dc4870a95 0x2c0202bc2a70852 0x94421841b98072 0x8b44588a528377) (w 0x80e0cc858c8393 0x248a102c22d0e85 0x94458942a78052 0x10c601c840a866f)) (q (w 0x163606180c90c4d 0xcf235dc4711075 0x6044bf43e987d2 0x186c22a47fd83d6) (w 0x20c603b867e8c37 0x9d241ac26303f9 0xa8458b485d8346 0x49c58348738546))) (q (q (w 0x22061db884c90ff 0x72c0e6822b0225 0x17e603b85f89127 0xcf419d828f1681) (w 0x1d643ef88b18632 0x20c41da8057012a 0x1dc2fa80770c0e 0x23961358498919b)) (q (w 0x23e62d8815b17a1 0xf62458c0951161 0x34c4588921860a 0x1dc3ac85f91163) (w 0x181c4668057012a 0x17e603b85f51062 0x2faa303c24f1101 0x9a446848318492)))) (q (q (q (w 0x2092242c4e7090a 0x14c46e488188c6 0x2541db88b0919b 0x25b62ee82929267) (w 0x83c4bfc1670b91 0x26be21785f89347 0x1fd2043c4bf010d 0x14924f1c0b50546)) (q (w 0x91c59649f5847a 0x13843ea83af0a8a 0xe4c19d47d58a0a 0xd5c056891094a3) (w 0x150c17e89269223 0x2dc3ea4a558a0a 0x8ec44089248fab 0x1b8a440c92704d2))) (q (q (w 0x1b7a3eac6c70faa 0x6bc5d245f98bf2 0x117c0ae4a738bc6 0x29e6130815c94ef) (w 0x29720dec1bd02b9 0x297611e82450906 0x22c2540c42b0dbd 0x1b643ea89a1075e)) (q (w 0x198c37186dd0d96 0x24cc33147d58daa 0x1b5436586d90faa 0xebc4d047d58dba) (w 0x1f563ea86d29163 0x198a54cc24f1099 0x1f5654087d5012a 0xf6231ec25d0c79))))) (q (q (q (q (w 0x159c3554aad860e 0x1aee23986ba958b 0x1b7436586d91265 0x198c37186d30daa) (w 0x1f5654087d50a9a 0x14a4231825d0379 0x118e1e4813c837b 0x1f5636284270fa9)) (q (w 0x20d2499c1ad1075 0x14cc24c4835826a 0x2a060cc86aa8a67 0x1b7a56cc46d16c1) (w 0x13bc41a4ae98faa 0x1b0626786c0906b 0x2623a9c1b70ea5 0xb744e8409983fe))) (q (q (w 0xfe626e83f893a3 0x2522489c27d1225 0x5944cc4949879e 0x20627580809333) (w 0x3f257bc27b15ed 0x153c52e40fd899e 0x2216442889094bb 0x20522ecc27b0bb1)) (q (w 0x7fc34448158a5a 0x1136219844c8d13 0x21ca58bc43316d9 0x10d456c487384f6) (w 0x2236092888c95b3 0x209a58dc4c51785 0x94c4fb4827800a 0x6f626a81bc9667)))) (q (q (q (w 0x210626c82431081 0x132c1a482b70689 0x2a426c83ab03ae 0xfe409f42b78486) (w 0xfe60ff8abe827f 0x11a0dec23d0379 0x8042a6890d04ce 0x1b8c023c1b709ca)) (q (w 0x198a486c41f0faa 0x243648686c70fc6 0x2202130c261119d 0x1ea436b4881875e) (w 0x22b408e86d511ee 0x122411d812304ba 0x2b40c7888503f2 0x80427281b701a6))) (q (q (w 0x10ac36e8687099e 0x2dc2fb86d28913 0x1f5433184890d8e 0x41411d4489921a) (w 0x149c2848a76899f 0x12223d4c23d0a4a 0x13140fe4489885e 0x1edc2fc48cf8976)) (q (w 0x125a244c4890bf3 0x17d436f490d82da 0x29de21486de8beb 0x2afe11d81151159) (w 0x1b1c05b85f70dc5 0x8044384b358cc6 0x12243ea86d3166a 0xb4c49247d58dbe)))))) (q (q (q (q (q (w 0x138443e84810906 0xf4416948718a9a 0x138455988710e9a 0x154c2a689c71406) (w 0x11e20f80468aa7 0x154c07e81750ec5 0x91c26c88250d8e 0x1b044e3813d14aa)) (q (w 0x3f62a684e10486 0xe2c07e888107ad 0x198c36380b71096 0x14142448089008e) (w 0x15342708ae909b2 0x16a023c6870faa 0x1b7a02dc3d104d2 0x17e421786d3008e))) (q (q (w 0xedc4e48310808f 0x5d612786c681fb 0x18b2023c077008d 0x25340ae42698192) (w 0x1492188c4d90476 0x1f82244c4c1096a 0x2b3a25ac145044a 0x8ac47c4553815a)) (q (w 0x43c37545f9844a 0xd52360cbbb039e 0x17a42f68ae706f6 0xdec05a83568dd7) (w 0xc143b1c5ed0dd6 0x209620f86de8fab 0x212e1d083a70279 0x21c60508329109d)))) (q (q (q (w 0x1dda440c02d0685 0x2c6a47cc77115a6 0x22c43714925876e 0x1fba4a6c63b07ae) (w 0x1cee26b85050e76 0x249429281770a41 0x25341c5873b0dc6 0x135c06980ad0c7a)) (q (w 0x83434386cf0d8e 0x148641284f3008e 0x14a24a6c41b0f8d 0x271e31e823d08be) (w 0x2ace083810503f1 0x2b9e02383ab0d9d 0x66424b818904e5 0x1b7422185670b62))) (q (q (w 0x271c2948021044a 0x6a426281cd0396 0x57c0a886d90d96 0x2ba6343863d048a) (w 0x1b8c2ab8925138d 0x135c2798ae9101e 0x54436480470d9e 0x2c457386870c7a)) (q (w 0x3640698037015a 0x13cc290820d0d8a 0x1adc1ec4521904a 0x148629086c6904b) (w 0xc7c3ec82f516a1 0x2bfc1ab835b103a 0x2d72492c3b71396 0x198a4e3c443091a))))) (q (q (q (q (w 0x2a0413945218a42 0x2b9e0ad8a8184de 0x18f2290c5210da5 0x126a31ec4ef1566) (w 0x2bda559c16902c2 0x53c5034ae98076 0x6360c6815c940f 0x56a290c4210a41)) (q (w 0x1aac3604b35833e 0x34c05882c49677 0x2cd413a42c592d6 0x8c1f84b3584de) (w 0x2cd40a186aa9683 0x6b40e54ae795ce 0x104c2648a709697 0x1f6414f8469048e))) (q (q (w 0x13bc1ab835b103a 0x11a447e835496a3 0x16a247ec53b0fb2 0x2c042cf8321178a) (w 0x158c0b3820f0256 0x27ac3a181810042 0x6ac40d8b2d03d6 0x2d6e05b81df0626)) (q (w 0x1b125b0c0a10cd9 0x14841fe842116b6 0x2db6050875a8a43 0x8ac0e7816104e9) (w 0x2dfe210866296fb 0xeac4fa45218a42 0xeac1a549f589ae 0x13dc509855c8697)))) (q (q (q (w 0x13dc4f684c1098a 0x27b609a87a88983 0x2b9a509c4210da5 0xedc57f89c90faa) (w 0x3fc13189f48fab 0x1b7207fc3b70982 0xff41a580070faa 0xedc1ec863b0112)) (q (w 0xa6c1404007882e 0x2c6c1a480c30697 0x4dc09a89f50986 0xeac26b83b701fe) (w 0x1e04480070d26 0x3fe31d87d507b1 0x1c18987030e2e 0x3fa003c3b707fa))) (q (q (w 0x91431e40ff876e 0x13045a88525015a 0x1e00386de848b 0xedc122810513d9) (w 0x135c1d586c7048b 0x1484210820d000e 0x97446440079426 0x8f4293845f02ba)) (q (w 0x91425984b90d62 0xf5c1c5841d041a 0x1c8c34e80ff0ee2 0xedc00387090e72) (w 0x1e1fe80471426 0x91613d827d06a9 0x1c296841b0aad 0x117e21086c4800f))))))) (q (q (q (q (q (q (w 0x2d0c3934007800e 0x7ac12a8b010086 0xc4c05b8b2d159e 0x38a25cc1ab03be) (w 0x38e1d58507064e 0xff404580910971 0x107c003852108be 0x12e621786c4800f)) (q (w 0x130600384210dc5 0x1216282848513e9 0x236a3eaca5d10a5 0x23261d584d70112) (w 0xd5c1ac83b515d1 0xff406b88c9062e 0xd22464c0910116 0x7cc26581370696))) (q (q (w 0xeac26b885b1092 0xd2e13384e717be 0x8341a580ad1191 0x148450980890842) (w 0x158c587434b8982 0x251c18986c710b7 0x232626b80d70dba 0x24446480b70d8d)) (q (w 0xa541a448c98116 0x108446486c891b7 0x13042908a130a0a 0x1084367434b8696) (w 0x1b8a1a5c34b008e 0x1c1a58ad3083a 0x148617689c48983 0xd2c24580071299)))) (q (q (q (w 0x82434784849193 0x2a6c12380f5165a 0x2324282854f0cbe 0x1c2207ac4c10696) (w 0x91c1d78adf11f2 0x14142a7865f1536 0xd2c24580f50eee 0x3d620f8007008e)) (q (w 0x117a104c469154d 0xc7c1ab434b81ea 0x26a260c3bb090b 0x26e335855b0afe) (w 0x2d221a5c34b16fd 0x68c31f457f8642 0x55454889f48cbf 0x55634985051486))) (q (q (w 0x42416983270999 0x2245b448c9820e 0x2a4247cc4d70692 0x158c2b3494d87a2) (w 0x18924f6c08b0122 0x27b42d84a139586 0x34c06b824d0492 0x6ac05b8b2d0176)) (q (w 0x27b605b8b448177 0x249a569c5e10521 0xd2425e83171202 0x2cb43a182470112) (w 0xa42480c0b709ae 0x253453c4ae985be 0xf442314a799552 0x141436b8a9b1637))))) (q (q (q (q (w 0xf244784a9b9486 0x6160c2883a968b 0xfb433182891201 0x1fbc29284430446) (w 0x141454d83dd0756 0x118a3f7c4d70dc6 0x290c13389a11552 0x118e3f786e30d8e)) (q (w 0x1414554894d04c1 0x4f44258b4484c3 0x1b8c3628a4304c2 0x26e2130c4630d0e) (w 0x9d43608999038a 0x149c22189b8838b 0x1040e282230386 0x13fc4448357095e))) (q (q (w 0xf744de8b05063e 0x272454e80470a1e 0x2bfc1eb83d91396 0x5e420d86d7076e) (w 0x122c34384d70f52 0x4fc36241c58756 0x1b2413081c508c7 0xa6c59541c58daa)) (q (w 0x7160e286d284c3 0x297c261829911f1 0x15240e883488f53 0x116c362829909ae) (w 0x1ea441b8a5f0986 0x1b720e2c1c50756 0x1b2411182750cbe 0x2bac2f641d1838a)))) (q (q (q (w 0x9d459a849108b7 0x135c282849c8a93 0xc7c0208888893b 0x24940ad883b0dd6) (w 0x157409a815d02be 0x91c23486d70d8e 0x14e429a88eb1056 0x80c26284f70a12)) (q (w 0x271c35b85250912 0xf5c1ec8aff0716 0x272c36c86870d96 0x1b7424e86e311c2) (w 0x1b240e884d7069a 0x90c37341c5838a 0x80e273872a83a3 0x2134475821904ad))) (q (q (w 0x127627b89d88913 0x139e47584a51221 0x1276475849d1229 0x20c20e2c1c50da5) (w 0x142613a826f033e 0x159c2aec8cd1385 0x219412886ab0bfe 0x17fe18f83570162)) (q (w 0x4844dc801d15ed 0x26440af816702da 0x17fc362894f0152 0x1b6436584f30446) (w 0x9441ec86b71396 0x2c4444804110ca 0x198c36a831f06ae 0x1b5c50589c08243)))))) (q (q (q (q (q (w 0x704360800701a2 0x198c36c86cb008e 0x282c0118af6800f 0x264408583f51372) (w 0x1c36282430152 0x135c09082751332 0x9444e5848b09e6 0x2c4444804110ca)) (q (w 0x1adc582831f06ae 0x18ec36c8aff07b2 0x11c36586e30d92 0x7142a788e10a1e) (w 0x1e33186d5069a 0x1414068c9470c7d 0x1c2ab81218dba 0x71427984d70d92))) (q (q (w 0xe7e581839e800f 0x17fe23682a10ff5 0x209235bc9c90f7d 0x60424446eb876e) (w 0x11e2244c6b5109a 0x2f23d4c5350312 0x108c36e40bd835e 0x18fa003c0070fdf)) (q (w 0xf64003882b861e 0x153c06886dc800f 0x135c1a688e10a0a 0x1e00386c9038a) (w 0x1a0e2c0150509 0x11ac5754837885a 0x233603589c29097 0x15a42d485fd0d56)))) (q (q (q (w 0x1cba2c2c5850b12 0x10d45cc40b98172 0x153c5f045898866 0x169c413472f875e) (w 0x273c0aa873091f3 0x19a20aac52d0a1e 0xe7c18f8357016e 0xf641eb8aff060a)) (q (w 0x77c18980470a1e 0x10041f688109203 0x19a439580b703d6 0xe7c17082dd092a) (w 0xc4c023850f07b6 0x216a488c34b03be 0x34c06b80910116 0x24441878669016e))) (q (q (w 0x1cb448083b50762 0x6ac0e081df0626 0xb841cf485b82aa 0x22c2b54901892a) (w 0x80c2a549118122 0x1cc424a8469080a 0xe2c4e2880505c2 0x80e282850f07b6)) (q (w 0x2734492ca650c89 0x80c1e986e7027e 0xebc1da83b1048e 0x15fc51b894106b2) (w 0x1cb40e885810642 0x34c06b801f0ac6 0x77c18984d7008e 0x80e42d8669016e))))) (q (q (q (q (w 0x1c26b85050f79 0xc7c34847bd8406 0x1a461ec83d706ae 0x11ec3fa834f1735) (w 0xec42818b0f128e 0x188c3028691076a 0x2c042af855b0ace 0x22c12682490ac6)) (q (w 0x2cb406b81eb0122 0x143c3de80b701a6 0x14b418984d7008e 0x80c0d581df0a0a) (w 0xc4c2bf85808a07 0x27d2348c01f03be 0x153c548813f0d16 0x10843d547f58a0a))) (q (q (w 0xe7c16e83ed0806 0x2aac22187b30a1e 0xeac431879f0a0a 0x100c5a7485b8486) (w 0x2c342ec883b04ea 0x195c42d83db0616 0xeac12188630f3e 0x9243fa87b30df6)) (q (w 0x28dc4a083590302 0x22418985810642 0xec41da83af003e 0x34c06b85630d22) (w 0x77c28187bd016e 0x1fd602380070406 0x126242dc90107b5 0x16a44958405033e)))) (q (q (q (w 0x15e42ce8653104e 0x92402a85710ade 0x28dc4a083590302 0x1fd44a385810642) (w 0x158c00f86910762 0x1ef405b80d301ae 0x141418984d7008e 0x80e28181df0406)) (q (w 0xf5c57f831f0a41 0x1adc1ad835707b2 0x140c1db87368a07 0x34c06b8563003e) (w 0xc4c2878669016e 0x207a290c20303be 0x1f6429d8355080a 0x1a0c1db824f118e))) (q (q (w 0x15be2908203000e 0x2784355854104e9 0x12d412685671602 0x2ec596808b03d6) (w 0x2dc0ef83130356 0x15065a7806a896b 0x17cc2ba814f00aa 0x100c43187a5095e)) (q (w 0x1ec20a7c3210f7e 0x604124814f083a 0x6cc4a085571506 0x90c09f8321146e) (w 0xec425a87010b02 0x158c00f85030756 0x1fc06b80890f7e 0x14842b780b701a6)))))))) (q (q (q (q (q (q (q (w 0x143c0ef83130406 0x53e00384f3008e 0x198426b8a5d1009 0x100c0308bd48407) (w 0x70c4dc40618246 0x70e248848d04ea 0x6a40e185a30011 0x10a433a83dd095e)) (q (w 0xc7c1be8357015a 0x80c33e8305160a 0x19ac00380470a1e 0x19dc0a786670cf2) (w 0xf6457f81c10696 0x80e33483d70716 0x1042c280bd095d 0xd5c1aa825107fe))) (q (q (w 0xc7c1be886515d6 0xf5c1ec866b160a 0x2f64e5882515fe 0x2f4573846b08b5) (w 0x2bfc1018683104a 0x143c0e0834b0cee 0x19e4335814f008e 0xf9411d40bd8cd2)) (q (w 0x13ac0db81ff0482 0xf9605186368407 0x1c22dc1ff056d 0x2f4332814f0cce) (w 0x12a41a78406817b 0x2a1c22086ae896b 0x9ca281c3db092a 0x169c09481990302)))) (q (q (q (w 0x1ffa281c5031256 0x19ac151850311de 0x14861d883b50cf2 0xd64206803f0a05) (w 0xd2c33b84b50a42 0x19a433c866b000e 0x2a9c23483b1076a 0x26842a7867d0a0a)) (q (w 0x1a0c0a78667075e 0xf92281c0bd076e 0x7fc3a986891586 0xedc34182670a06) (w 0x199c003850f017a 0x24458740bd829e 0x34c06b832107cb 0xd6c151824506ae))) (q (q (w 0x55418786448a07 0x2444e2415587b2 0x9141ab80d3063e 0x1572290caff07ae) (w 0x173c2e9855f0bfa 0x2c425781ad04ae 0xd540c483ff016a 0xdf44328aeb06ae)) (q (w 0x1cdc4128b05063e 0x1adc1ec83d715fe 0x5542878047048a 0x17022aec14f017a) (w 0x122423585cf15d6 0x2bfc2ae83050e6e 0x53c12286b707b2 0xd2c39586e702aa))))) (q (q (q (q (w 0x53c5d3800682ab 0x133400881c48913 0x23240ae821f0792 0x249c2a18a550906) (w 0xf8413788e3048e 0x201454a873b0446 0xd2c26b854f1486 0x14820e2c4eb0a0a)) (q (w 0x35c1ad83070076 0x85a10fc3d90a06 0x85e1ee84af0352 0xf7410b88a7095d) (w 0x2c141be84290f3e 0x2b43d982a106a2 0xc7c4de8b04842f 0x85c1aa85218952))) (q (q (w 0x12240e287b3043e 0xf5c1c58aff048a 0x1c05e815507b2 0x2c1210bc50f008e) (w 0x190a244c355063e 0x157626b8947029e 0xf7447781c3095d 0x70c214864e8387)) (q (w 0x99c582837d00c2 0x1c023850f06a2 0xc1426b8505128e 0x2bfc1228489015a) (w 0x251c281855d060a 0x2f41ec83d709ae 0x70e282850f008e 0x1024133835100c1)))) (q (q (q (w 0x10e421a8437080e 0x140c056855d0386 0x55426b8217128e 0x1602030c505017a) (w 0xd6c00f803b0642 0x91406b80d306ae 0x85e4a386408387 0x1b940e286fb0a0a)) (q (w 0xe2c0a784d700c2 0x2d02030c15507ae 0x115a244c8dd021e 0x15ac2f08621137e) (w 0x1e7a22bc3dd0912 0x2c422b88370852 0x1c35b821f016a 0x2f412283d915fe))) (q (q (w 0x197210fc50f008e 0xc3c582837d11d6 0x143c29087cf043e 0xf6457f8245008e) (w 0x233210fc6b707ae 0x16ac4d485fb169e 0x9ac24e4457895e 0x122c2a4884d0aae)) (q (w 0x87c38086eb0f22 0x13cc26b80610d6e 0x2bfc1ec8245000e 0x1860aa83d70716) (w 0x7143d5830f0ca1 0x5541eb838b07b2 0xd2c030814f0e22 0x2bac1288478838b)))))) (q (q (q (q (q (w 0x1d8c3148b0510ca 0x7143d886eb01fe 0x2bfc03087a70dea 0x55412283d907ae) (w 0xd2c05e80470a1e 0x2734458871680c3 0x8434c8c1681ff 0x34c06c83531716)) (q (w 0xec41da839e82ab 0x14145538702838b 0xec41da885a843f 0x5562d3815484d7) (w 0x554048808b0f69 0xec4495826a82ab 0x101a135c4b502aa 0x1cb4135827b04fe))) (q (q (w 0x1cbc07f821f08d2 0xebc0a780470a1e 0xedc3738737017a 0x27043cf40ff80c2) (w 0x38c5188487037a 0x20dc38b86b9154e 0x71416a82dd05c2 0x53c023850f0716)) (q (w 0x38e2828061075e 0xd3c25a8a970815 0xb1c31181550952 0x20dc32b41558b82) (w 0x38c1ed81550616 0xec41da83b7029e 0x1eca071c0bd00c2 0x1d520aac71317ba)))) (q (q (q (w 0x554071831317ba 0x38e03083af029e 0x1841db88370f8d 0x2a9c4fd40e381c6) (w 0x71416e82e11382 0x11a428283af07b6 0x2f403080e304d6 0x143c0238007029e)) (q (w 0x17b4355827482ab 0x55410fc3090922 0x11c287826b08de 0x1841d883b5029e) (w 0x55607180bd01fe 0x6bc06b83e501a5 0x101c5e283530546 0x55421a8437096a))) (q (q (w 0x18426b8505128e 0x55607180bd01fe 0xb7417089c1180d 0x1efc28783db038a) (w 0x11bc10f83b7008e 0x143c0aa87bf04d6 0xedc0a78007008e 0x3fc03083b1076a)) (q (w 0x245a071c0e3017a 0x13ac13384070a0a 0x9ec189827f0ec2 0x153c10b86fa82ab) (w 0x1b9438089a10a0a 0x135c07f815501c6 0x1841db83af029e 0x3fe49981ca81c7))))) (q (q (q (q (w 0x1eac0e2c9470ca1 0x2684282872b0a9e 0xedc07187110f62 0x135c1a58061075e) (w 0x153c09f4061829e 0x13ac0fd40e380c2 0x2b4071871704ce 0x1840e080470386)) (q (w 0x38e05e8007029e 0xf844fc831706ad 0x6dc10188151446 0x4fe381869303fe) (w 0x14140fdc9470c85 0x53c1fe813f01c6 0x38e003806109ae 0x63c3478abf1231))) (q (q (w 0x2b407184eb03fe 0x1840e080470386 0x2f426b8007029e 0x4fe0a7870281c7) (w 0x1cda0c7c8370e61 0x7fc071818f09ce 0x4fe030813f000e 0x9441ff84570e1d)) (q (w 0x2194575886306aa 0x2a4121831f06fa 0x1c7437589cb160a 0xe2c57f83d9029e) (w 0x1adc0e180b107ae 0x1840e080e3027e 0x2f42878047000e 0x217c26781f2831f)))) (q (q (q (w 0x7fc111826f048e 0x149424f8528842f 0x22b45158115121e 0x13cc26b81ff042e) (w 0x11ac5758b04843f 0x87c38e818f0dd6 0x2bfc0e1838b015a 0x4fc35b83d907ae)) (q (w 0x1c023850f01c6 0x1840e080bd029e 0x99c0518a1281c7 0x1c0c0ff875307f2) (w 0x90c030413f8e6e 0x42c1448860831f 0x14a422189b907da 0xeac0e1c3dd09ae))) (q (q (w 0x2f40c780d30112 0x111c4e0418f80c2 0x167c2af85c1051a 0xd4c05a80b1182e) (w 0xec41da83dd031e 0x53c38980bd01c6 0x53c41b871713f6 0x2f7a0c7c505000e)) (q (w 0x88c101826f048e 0x1d1a101c1ff09d6 0x28ac04481151152 0x6dc101852f115a) (w 0x4fc26b818f03fe 0x53c03080e3076e 0x9a205ec0bd000e 0x974561418f8186))))))) (q (q (q (q (q (q (w 0x28c08a82cd0407 0xe9c29788ad12c6 0x63c10f82170742 0x1b0c38e81ff0ea6) (w 0x38c1db813f017a 0x1840a7800709ae 0x2a741d78154817b 0xfd205ec0bd048a)) (q (w 0x1a071c0210046 0x2f40a787110842 0x1e003806108b6 0x11dc29b40618da6) (w 0xc9c46140bd84a2 0x53e06481fc827f 0x1820aac0070ce5 0x1c3934217885a))) (q (q (w 0x159c05c89b2843f 0x9a612488310b5a 0x2452135c1611229 0xa8c5898b17033e) (w 0x21bc2ff88ef15d6 0xa36128824b08d6 0x2dc1278bb51295 0xc840588aec869f)) (q (w 0x1fec1518b0886fb 0x85425743e591de 0x17c412d831f0432 0x2e00585610ba6) (w 0x85605a82a306b5 0xdf458a82d50015 0x1d0429e83d10792 0x1c3427582470f1e)))) (q (q (q (w 0xc8450f400b8f32 0x2c10483e486fb 0xf743b787990e82 0x8541be84890e1a) (w 0x1e3c05d83dd0bfe 0x22c162400b8e82 0x12241f24209835e 0xa8c09485a50412)) (q (w 0xf743b788ef0ff6 0x152c1d7800a8413 0x13ac104846911a2 0x1e3c3a080bb0e1a) (w 0x2e12387990a0a 0xeac12180a90385 0x1e64282800b0de2 0x1d44326400b800e))) (q (q (w 0x2c00387930177 0x18b2005c0070f26 0x2c0aa41c38406 0x1c3c58217043e) (w 0x1e4c14680ba8017 0xd3c00387410f1e 0x2ec003878a8177 0x55410b821f0016)) (q (w 0x2452005c0610852 0x2ee0cf822b01ba 0x1e003800b0f19 0x1e003842100c1) (w 0x53a005cb4f129d 0x1c404d4061826e 0x26e2b285b480e3 0x14e206ec1750dc5))))) (q (q (q (q (w 0x5ca0a7c50104a6 0xdac0c8841105f6 0x15142a384c3119e 0x108436c415589d6) (w 0x11042f541758f4e 0x101c2048043054a 0x10dc21a814b0586 0x12dc1b0417582ea)) (q (w 0x284417788088323 0x1c8c00387248407 0x41c08484cc8413 0x1bb402386ee842f) (w 0xa3600386ce843f 0xb1600380470c31 0xdaa17dc0470da1 0xbec367434f819a))) (q (q (w 0xf96263841285f7 0x24c20c8c4b10321 0x11c429d43f98976 0xe8c09f43ff8772) (w 0x35c00f80d2827f 0x49c15189ec803f 0xed438a82c68823 0x89c0cb85b315be)) (q (w 0x29f41378273045e 0x26b44d885ac8827 0x115e49a87b28883 0x34c06c80371375) (w 0x14142ab445b949e 0xb1a23cc5270a52 0x18ec57f8487871e 0x96c27c89db076e)))) (q (q (q (w 0x96e2d985a90b9e 0xcec01b80231225 0x127606980d9067e 0x35c01c803b0815) (w 0x6644ca449f93ae 0x26ac13944b5832e 0x6c401c8b06898f 0x7a40f6801f01ae)) (q (w 0xd82267c941098e 0x1862281c283050a 0x14861c583950d36 0x14a638580470e11) (w 0x116229ec0770e49 0x24ba22cc5b30c42 0x13ec22645498612 0x1c3b3455d89fa))) (q (q (w 0x1c10f456f808e 0x179c2d6421f8dde 0x24545e58161054a 0x41448345759372) (w 0x5c30945858212 0x85a2cec013001e 0x76a2d1c32509ae 0x14142d145cf89be)) (q (w 0x174e40183be8b47 0x5c2f9c4210c25 0x16122fdc013001e 0xe2c28f4585855a) (w 0x17cc35645fd8686 0xa241f585fc8be7 0x18861e682d28bfb 0x184a2d1c4e90b45)))))) (q (q (q (q (q (w 0x11841fd46538852 0x13540848103052e 0x23c04b80be852f 0x222c16940bf8356) (w 0x1a2618e833a88c3 0x173411a408f811e 0x18861e386208d23 0x173a34cc42f0c25)) (q (w 0x2a7c111868b0152 0x186435f869304de 0x41c00b8077058a 0x91c0818013001e) (w 0x1a6e50b815a8b9f 0x1ade34580a903b5 0xbf62c282fd132d 0x18541d984471389))) (q (q (w 0x7c1ec83db092a 0x1a1c187842901a6 0x18cc58c801b024e 0xd841b184f1015a) (w 0x18d4330846b0c42 0x1a5c17582a905fa 0xdb455e850f0d66 0x18c42d186c3064a)) (q (w 0x4c00b800f058a 0x1a142ab873e85fb 0xbf416983a10a0e 0x122c55e84d70b46) (w 0x3c3ad82c50c62 0x18c217ec013002e 0x5c00782c51116 0x1a5c51f45858026)))) (q (q (q (w 0x26f458b46218d66 0x13fc35986970aea 0x10c426876f0a02 0x11ac29a84a3080e) (w 0x155452845758d6a 0xa942f385eb0be2 0x1aa414b82d305d6 0x13fc20380430aea)) (q (w 0x14d435a84a3094a 0x4c16286b30d2e 0x11ac330800f002e 0x103c55a45758b0a) (w 0x3c00b801b061e 0x161628786970026 0x152447780430c41 0xecc1dc858510de))) (q (q (w 0xb14361846b0aea 0x15d60098017001e 0x17ac2e0855514fd 0x10c17982a50bca) (w 0x1a5c3fd854911de 0x1a2a2c2c6610d66 0x41c04480950e8a 0xe4c55a46218206)) (q (w 0x188419d8a7f07a6 0xc5c19582d305d6 0x1aa414b84d5042e 0x18c428786970b0a) (w 0x19840098017001e 0x5c0078652852f 0x275420345858026 0x161435446538812))))) (q (q (q (q (w 0x179c32983dd0b0b 0x103c35986970be2 0x141414b83d9060a 0xb14318857509d2) (w 0xe3400780170026 0x1414274829707ae 0x3c16286310aea 0x1a2a14bc013002e)) (q (w 0x188604a862109b2 0x251c19e802300a9 0x136410b8625062e 0x34c01b850509d2) (w 0x12744ad857901b2 0x19842ba840f0c42 0x5c00782c50c62 0x11b434b86b30026))) (q (q (w 0x2bec56c4575852e 0x11bc3308b7d0d56 0x1acc34b846d0bda 0xe342ba866d0d26) (w 0xa5c2368621093a 0x3c3598661081e 0x1a742f98013002e 0x5c007875b05fa)) (q (w 0x16cc56942978026 0x147c5c88395072e 0x14440be819f004e 0x1acc312826f04ea) (w 0x11140098017001e 0x159217ec2970d7e 0x164c312863306ea 0x1a1c08884fd03fe)))) (q (q (q (w 0x24c4be81670a2e 0x76c26f869d072a 0x1a2c17e822303a6 0x2243598103020e) (w 0x4c00b800f0cc2 0xbf614b86bf088a 0x2e2c2bacb2506ad 0xdb42f085dd0d42)) (q (w 0xa2425483430522 0xfd41f7838b072e 0x1864359869711e6 0x17860098017001e) (w 0x1a842ee80b50ae9 0xe5c4e8836d0522 0x23ec28f85fd094a 0x18642f081c70a22))) (q (q (w 0xbf404a80910116 0x1afc3598697088a 0x4c00b800f052e 0x28d217ec6610112) (w 0x1ed41638575871e 0xb9c07c83170f9e 0xfec221846705aa 0x136c14c86a10c6a)) (q (w 0x22c30c8af3082e 0x5c0a980950122 0x4240818013001e 0x22435f86b30d2e) (w 0x12f42e78b9e8bc3 0x13e40b980f90d86 0x146416482e709ee 0x1a841fd844308ce))))))))) (q (q (q (q (q (q (q (q (w 0x4240a98af30532 0x3c3ad86bf02ae 0x88c20b8013002e 0x40c08384dd03b6) (w 0xe5436688bc82a7 0x76c11181530d3a 0x1aa42f0868b09ba 0x122c044866105fa)) (q (w 0x1afc0848103020e 0x2dac3614153852e 0x7fc31a868f03e6 0x3c00b86330132) (w 0x2a7a0abc1050026 0x55c542866d048e 0x2c405786310c66 0xdc0718611161e))) (q (q (w 0x41c06980d9015a 0x11143308697020a 0xa5c35f81530b0a 0x16740098017001e) (w 0x5c309842f0d26 0x1ada0a9c013001e 0x40c0838223045a 0x41c066800882af)) (q (w 0x5c3a18633020a 0x352004c013001e 0x54c35241058072 0xa5e1e7836a82a7) (w 0xb9e284822f1061 0xd9a00dc7510035 0x54c142828306da 0xebc512861885fb)))) (q (q (q (w 0xa14141836b05fa 0xb3458a862709d2 0x3340a982d10596 0xf3c1b8850287f7) (w 0x24aa233c4e902a6 0xf6c2078293141a 0x177c30c801f11b2 0xb9c27b85b306da)) (q (w 0x119c2ac85451206 0x9dc305850f0a42 0xb2c1668b150502 0x934123848b05a2) (w 0x18dc28180ad0492 0xa1414183cf06d6 0xb9e00d84e902a6 0x16c4284819f1219))) (q (q (w 0x35c01c808d0ace 0x182c0f5801f01a6 0xdb430c446784ee 0x152c0d4846908ce) (w 0x189c28284d9099a 0x140c056863705ce 0x93412483cf06d6 0x13a41428283050e)) (q (w 0x6e00d824702a6 0x6c319850f07f5 0x6dc26c89f885cf 0xfec173862687f7) (w 0xa1c142801b0c66 0xdb4281401b82a6 0x1862173c15309d2 0x6c33682e70fbe))))) (q (q (q (q (w 0xa0c14b80ad079e 0x18dc0a984e9050a 0x14ec46a8b148037 0xbcc1524297875e) (w 0x128c2d884070bd2 0x11ac42687e513ee 0xa5c1b584ed0c6a 0x66426780ad0166)) (q (w 0x182c1278273033e 0xb3414182d104ee 0xd340a982850596 0x2cba14bc01b0c5a) (w 0x213429d863508d2 0x184c0a98283050e 0xa0c1d7834e850f 0x18cc2788153050a))) (q (q (w 0x20d431a42e7852e 0x5b40db8311122a 0x67c5738b350cda 0xe2c41d85ed02be) (w 0xf5c4a28627060a 0x1864512840f07b2 0x33458a855705fa 0xb9c14382510496)) (q (w 0xb4413b860b0916 0x18b40a982cb059a 0x18cc27886990036 0xb341688add052e) (w 0xce200dc1530596 0xa1e16f86530952 0xa5e04680930acd 0xb44166801b12b9)))) (q (q (q (w 0x296200dc1530596 0xe5440342e786de 0x17c42f3865285fb 0x127c0588b0e8623) (w 0xd3e1ee80d901a6 0x6841fdc3b51075 0x126c1ec838f0336 0x6861878a650e2a)) (q (w 0x5fc1cb838f07f5 0x125424d83db07b2 0x2c3c045834e87f7 0x270424f84891416) (w 0xc24210863507ba 0x189c2228b8d0342 0x9dc00d8a05058a 0xb2c16682d10c16))) (q (q (w 0xfea0d0c61302a6 0x182c0d0849b11fe 0x189c2228b8d04ee 0xb3400d8a05058a) (w 0x2c540a982d10596 0x54c16882cb059a 0x1d6c31b84290c2a 0x6861988613085e)) (q (w 0x6c502860b135d 0x54c16582cd05a2 0x6860d086190c26 0x9de26f838b13d1) (w 0x18cc2c987f10ac9 0x2d3c1118b210222 0x147c08584fd0052 0x23cc46c89c107ba)))))) (q (q (q (q (q (w 0x108430a8635088a 0x189c14282770852 0xb1402b861909be 0x2814140842f0eb6) (w 0xb4416582cd0036 0x684336860b02a6 0x15e0db89f08037 0x157a00dc01b0c25)) (q (w 0x1dbc13841a18116 0x2cb42c0427187ba 0xa060ef8313127e 0x6d61ee876f0369) (w 0xa1651880110035 0x1f2a165c1b51075 0xe5c1ed434f885e 0xd3e1a786e287f7))) (q (q (w 0xb9a233c0311101 0x32c31642e7864a 0x28431644cd818a 0xc9440d871d1412) (w 0x1c02281c08906da 0xb408585030152 0x25c2016c77715e6 0xe8c0084503818e)) (q (w 0x22743d845218752 0x1e94192810b102e 0xdb401884cd0512 0x1b8a018c777005a) (w 0x299c3e644cd885a 0xeac1a045858f8e 0x10843d8858509ae 0x1e94192810b099a)))) (q (q (q (w 0x1ddc01686e30062 0x9d2016c77706da 0x266a018c16d02ca 0x92404d44cd85be) (w 0x4644b4409b834e 0x220c28c87010946 0x6ac56845858216 0x27ac413809c8b3b)) (q (w 0x167c30b80010ac6 0x7ac41885a90b06 0x2dc0f4824d0492 0x20ec41884c6813b) (w 0x2e1c16e822f0bda 0x1efc45c851907e6 0x1c0408c87a50ec2 0x129c371810b0b3a))) (q (q (w 0xd6417981b10956 0x1f3405b87e9095a 0xb43c48777000e 0x30022c1c34f0e6e) (w 0x4643d285cf888a 0x1f3439b859d0e02 0xd3c0168789000e 0x17863bb86e30216)) (q (w 0x16144dc822f0139 0x4643d287bf0bc2 0x1f3439b859d0e02 0xb43c48777000e) (w 0x276371810b069e 0x1e9404e85cf0b05 0x1b8c2ce87010232 0x1ddc00387cd0216))))) (q (q (q (q (w 0xd3c39b802d0f12 0x1b0c05181c2813b 0x63c44841c383fe 0xfc41448349097a) (w 0xe2c0ff84ab0d86 0x70c29782230a36 0x129c3e6870109be 0x45408b8789000e)) (q (w 0x69a0e1c10b0e02 0x159c2db80b5108e 0x9bc0be85b10b52 0x73c04883f184ea) (w 0x70c11681af035a 0x42c3b087bf0dc6 0x1cdc3c480070f9a 0x1c3e6844508a6))) (q (q (w 0xd3c01687890eee 0x281a0e1c09d0e3a 0x9d413784bd82fa 0x1c0411681ad0062) (w 0x70c3d286e30232 0x1ddc00387cd0f7e 0xd3c39b802d0f12 0x14bc3714119813a)) (q (w 0x88c38084df0152 0x129c08c851914a6 0x1e243bb80070f9a 0x1c741a78737005a) (w 0x63c4194119813a 0x1b0c0ff8117107e 0x27438e86e3036e 0x42c08c8ad10e02)))) (q (q (q (w 0x1e2439b80070f9a 0x1a0c3bb834f005a 0x2763fe81e8805b 0x73a08cc3a30689) (w 0xf6a0c7c16302c2 0x420e1c3950fae 0x2c721a7c9fd0552 0x13fc475452f85ba)) (q (w 0x17942f385c11432 0x103c4de83108b07 0x16160b1826e8623 0x23a22e7c4451381) (w 0x9542e245e1860a 0x160c32945f384a6 0x334278836a8c17 0x17ce12785f28c2b))) (q (q (w 0x138c1b7832506c1 0x1866222861e8c2f 0x26ca30fc42d0d89 0xf345f3462d936a) (w 0x3143364633878e 0x1a3e20b874a8c6b 0x2a34cc0431625 0x9cc13a81b5041e)) (q (w 0x117c37a83dd0d2a 0x143c4c786f30dee 0x251418846958dce 0x1ade274899e8623) (w 0x1a54361c61f0df5 0xd8c41486348d2b 0x12041e586b68d9b 0x1cbe3d485388d6f))))))) (q (q (q (q (q (q (w 0x83c28b843f1031 0x10fe27c87d310ee 0xa543a2c3a90681 0xd9c1b184b10c66) (w 0x32c192836d055e 0x1d565a78b5486cf 0x2d823b1c6950dfd 0x1f4141476f814e)) (q (w 0x1f630b8ab708fe 0x18d2141c3a90c65 0x59c1fa46358196 0xa0c0c3863287eb) (w 0xd941c38086830f 0x19b43668635069e 0xc9434583670536 0xa6c31a4087830e))) (q (q (w 0x21c1a284b106ca 0x10fa043c187064a 0x6c40c24283905a 0x2b2441181e903da) (w 0xa0c1dc82830766 0x5b422880cd0dca 0x1bcc43b8899015a 0x136c1c583650dfe)) (q (w 0xd1c1a184b109ae 0x1bdc37486f1010e 0xb42043c187064a 0xd3c14d83890106) (w 0xa7431a4083864a 0x61c25883650686 0xea4192808705c6 0xd9c3b74087810e)))) (q (q (q (w 0x20ec1178256830b 0x14e440c81891672 0x61e2f685d509f2 0xbe1a0802f0711) (w 0x9ca043c185010d 0x93c2678ba302c6 0x21e1b68086830b 0xd0c25982950105)) (q (w 0xd9c1b0876f068a 0xc94345836d133a 0xf3c043870109d2 0x20e1c580870e02) (w 0xb2a141c163099d 0x153c52142d191fe 0x2b840c9887c868f 0xf7a0c9c5050a8a))) (q (q (w 0xc941b78a8b00fa 0x20641e8080870f 0xd761ae835f0a95 0xf744db849f160d) (w 0x68604881a086bf 0x632101c2ed0405 0x21420b7c21d02de 0xa420c6c8dd0122)) (q (w 0xcbc1c2421d8046 0xe1600d862e865f 0x226a1c4c1530d71 0x13bc030432b8656) (w 0x1b4403b86ce80c3 0x1bf403b86ee887f 0x11c3c244db8dda 0x132c3a2462f8ee6))))) (q (q (q (q (w 0x7cc0db820c8c67 0xde443d463583fa 0x14dc0bf848f05ee 0x143c4bc826d0a72) (w 0x21dc27c8a5305c2 0xb6c41d4539845a 0x9d4137851f02fa 0xf02336c9ad1362)) (q (w 0xe446b43c1841e 0x137c34546cd8076 0x1afc1378a9f02ae 0x55a2d1c5a302af) (w 0x91c2d186a1058a 0x1a4c009800f002e 0x13741af86a882af 0x224046809303b6))) (q (q (w 0x25dc0e182ef093a 0x1a941398395144a 0x89c116822f0d16 0x1a5c08181070446) (w 0x9bc2fd86ad0d66 0x1a743308693048e 0x2ac419d410382ae 0x85c195831705a6)) (q (w 0x54c35c8109020e 0x3c00980470c62 0x214c2304107802e 0x136434580090446) (w 0x18c427486b7020e 0x11c28286210a9e 0x55c34e81030d7e 0x1ae4009800f002e)))) (q (q (q (w 0x1fea004c66102a6 0xa02081c91b152e 0x1f8c0f6801f0086 0x2d7a083c0b71296) (w 0x1462084cb2712be 0x54e117826d02ca 0x55e3e981891031 0x210a0f6c0b703d9)) (q (w 0x2a43b7421789be 0xa0627889ee84db 0xf02162c43308b1 0x93426342d38866) (w 0x2c340a584b48657 0x11064c084408783 0x61a05fc66b017d 0x260433641879392))) (q (q (w 0x1a0404a86fe88b3 0x12d612f891e88c3 0x12d2263c22f00d5 0x2412f44b589d6) (w 0xb1c1dd872e8013 0x220a12fcbcd0c56 0xeee1188b6302d2 0x1814226839b1131)) (q (w 0xde428d439b8b7a 0x11c3b4437989f6 0x35c05985548b47 0x5841f745fb81b2) (w 0x14f629e87228c0b 0x846108820f03d1 0x1daa310c0a1158d 0x274a336c047000e)))))) (q (q (q (q (q (w 0xa34370468b85e6 0x6040c4840c851b 0x1b843dd89ae881b 0x221234ec7750d2f) (w 0x2f644a046a58402 0x15942ad81b100ea 0x940b48a4b0b26 0x1d61ee889d1382)) (q (w 0x133a0d8c21915c5 0x133e0a681450492 0x1512134c96104d1 0x1b32354c50b0792) (w 0x12dc57746ad806e 0xc4c0c68ac4896f 0xc4c58046b383be 0xdaa35cc0b303be))) (q (q (w 0x7431382b307ca 0x48c1d784690d72 0x24dc4f2814f1702 0x58c1278941129e) (w 0x2b43d784ed0f76 0x61405986b30dfe 0x77c18987bb0f0e 0x257c12789411746)) (q (w 0x28ea159c07f10ae 0x1d7c1558019002a 0x149425d84c30a0e 0x155c41c83db0716) (w 0x2c9c245840f1256 0x169c2e0862b05aa 0x2c04095801d0b3e 0x27945c089f30246)))) (q (q (q (w 0x13cc159894f0426 0x58c43282230a5a 0xc4c0c280b30d66 0x250442b895f03be) (w 0xaae1fe8ba3049e 0x20ec22683970a2d 0x208c11389f30212 0xff4155810989f2)) (q (w 0x21944af81df0626 0x2e8c42b8163049e 0x77c18981088557 0x58c127886512be) (w 0x2c9c0d186508213 0x27cc09585a70c56 0x253c10989e51702 0x2cc35981630212))) (q (q (w 0x257c0ef8313030a 0x2e8c127894110ae 0x42c4dc41098556 0xd720c2c44503b2) (w 0x24ac1fd404b8096 0x2e241da83b1058e 0x23bc21286f28557 0x6040c4841b0dea)) (q (w 0x1bdc1e0883b04e6 0x1bd2159c6fb0dd2 0x35c20e80b51646 0x9bc03489ff0492) (w 0x89c23d82751722 0x265426382b30292 0x14b436285a70df6 0x1ba41c785ed0c52))))) (q (q (q (q (w 0x1bdc16386f7072e 0x1bfc1cb838f0dd2 0x80c04186ef0d2a 0x199420d83d90dea) (w 0x1bb404186ef0916 0x55e1db81568567 0x9b61b3826d15e5 0x27fa1aecb830c55)) (q (w 0xd9e2f686290206 0x24aa1f2c5bd1129 0x16c21fdc4450aea 0xc45b14525852e) (w 0x96c1c781870b7b 0x276c3e983d715fe 0xedc27c89df02ae 0x2264169851a84b7))) (q (q (w 0x233c2a542d389f2 0xf5c1ca87628c4f 0x26b44ff88988d67 0xe544a28b770386) (w 0x16fc25746b989f2 0x77c37483dd093e 0x1b122dfc45f0dea 0xc6c2df86f3084a)) (q (w 0x23a4049808d09f6 0x70c17789b1093a 0x1bdc5128977072a 0x1bf403b86650dd2) (w 0xf3c13389a50dfe 0x12e419884db0e02 0x2ddc16845bf8de2 0x13e435c86bd13be)))) (q (q (q (w 0x9cc168c763128a 0x1bc424586e90dee 0x1ae62df845f0dea 0x1bd437486f705a1) (w 0x16fc378848b08be 0x2894117869a85a3 0x1bdc16882750ec6 0x1ae437885bf0dd2)) (q (w 0xb440e1876285a3 0x15640aa42d18de2 0x16fe0668267079e 0x15ec0ad8a170de1) (w 0x295c27c8a3d1146 0x143c2df87010e96 0xb4437d84db0ec6 0x1bd437486f70662))) (q (q (w 0x2bc2168c4b908be 0x77c12d445f8e96 0x1bfc37786f70dd2 0xb443768087043e) (w 0x96e37884b90dfa 0x1bc426dc30f0c81 0x1bc41ed86c30c83 0x11a430c84948d37)) (q (w 0x1b0c24585590a8e 0x1bfc34d83d30d8a 0x1c0413384b90d2a 0x1bea30cc6f104b6) (w 0xf6432082b38566 0x1c04378861907ae 0x1c0230cc2d104b6 0x136c16883d70566)))))))) (q (q (q (q (q (q (w 0x1bc430c83af07b2 0x11641ed425b84b6 0x11a409186268567 0xb4627584070816) (w 0xe5c1ea82db0a2d 0x12e262804a88b3 0x159212dc25b0dcd 0x9c14944db849a)) (q (w 0x117a30cca7f0a2f 0x1a5437f861f0842 0x1b1404386ef0de2 0x93c12a82d2810f) (w 0xb4e12d86e5072a 0x122c403868f0de5 0x208c3c886950dfe 0x21c376839505a6))) (q (q (w 0x1bc436286950dfe 0xb4e1a884ae810f 0x199405b82d906b5 0x1b1412d86e5076a) (w 0x7c2b542d98de2 0x129418f8459058e 0x15fc1ad83570086 0xb6437486f7134e)) (q (w 0x1b943788665016e 0xd3410f86ff04b6 0x12ba1a8c4b90dfa 0x100c0c084950aba) (w 0x28dc0d989dd080a 0x1ab42c08321104e 0x35c069801f0b4a 0xe5c1e985ed020e)))) (q (q (q (w 0xb6437486f7072a 0x96c3728665016e 0x1bf41a6821f0dfe 0x1bc41a883b10972) (w 0x87c1ed86f0843f 0x15e4356805485b3 0xb6449580d7003e 0xd441d8821f14ca)) (q (w 0x199405b86e90dee 0x1b0c12d86e50de2 0x1bb404183d6843f 0x87c37786f10d66) (w 0x1bcc2d983fa85b3 0x26b4361826d06ea 0xf6c34a86ff1362 0x1ba437b86ed0106))) (q (q (w 0x96c10f86ef0dca 0x1102041c6f10dce 0x1b0c1ba844512da 0x23a40498b57141a) (w 0x70c4bb82ef093a 0x21c37486f7072a 0x20c33282d9043e 0x96c37886e70dca)) (q (w 0xbcc20340838ec6 0x87e16e88aa810f 0xf9212dc0af13c1 0x17644ee426d804e) (w 0x16cc0d84005800a 0x168a0d8c2190a62 0x182447542d9800e 0x10ac21786dc86a3))))) (q (q (q (q (w 0x117e2f482a487f7 0x2d0a25cc69d0f0d 0x2841c24531880a 0x29c1b4455d814e) (w 0x40604a810086d3 0x37c4ce84bf0659 0x1482196c0c50142 0xda454984b11472)) (q (w 0xc94414832d070a 0xc74257432d86da 0x494446818a8963 0x60e12a818308ee) (w 0x1dc20c5c18d1251 0x211212ac007008e 0x39628583c501ca 0x24412c82290e85))) (q (q (w 0x11642f688730baa 0xd6c252831f0542 0x494596835706fa 0x12fe0d580b703d6) (w 0x1b722bfc229130d 0xfac15a45a38842 0x206c45b833f0052 0x168e2d187aa856b)) (q (w 0x1fac0f5818110fd 0x10a436e41eb8356 0x82c22d45d58f3e 0x116e12a87c48417) (w 0x17661638b251559 0xe12304c1af168d 0x20ea067c0cf018e 0x5a40e7461f971a)))) (q (q (q (w 0x19061188b630c4f 0xdaa07ec0fd15f1 0x2bfc1cf4665869e 0x19b6336877c8d1f) (w 0x1dea34ac56f0ef1 0xb7c10e42d985b2 0x2d9a10ec9b9113a 0x2445b942df872e)) (q (w 0x1a761128afa8d37 0x1ace0e5808b0fc1 0x6a35cca1715cd 0x16ca00dca930c42) (w 0x8e40eb46bf845e 0x1b162b582aa8d87 0x1a5a361c0890d85 0x1212366c04715f2))) (q (q (w 0xdbc1a044858762 0x16ca1a0c4d1064a 0x77c18982ab06ea 0x11f6124847c8dcb) (w 0x239c30f46e58dca 0x2fe01f80be8c3f 0x79a35dc22b0d75 0x2fe0d581e9017e)) (q (w 0x221a08cc3270231 0x79e22285110bfa 0x2bba0c9c54d0325 0x7a634f80ab08ce) (w 0xa1600c80150509 0x1132233c3710da1 0xeb4142444d88e2 0xf1c58a4511874a)))))) (q (q (q (q (q (w 0x14761cb851c8bfb 0x1cfa34fc9290fd5 0x93c54f46e79042 0x112408689b88dd3) (w 0x136e12484da8ddb 0x7dc0fc82630271 0x4e65358613037e 0xd12377c3ab1525)) (q (w 0x141c1d084d7005e 0x141e4a48082805f 0x23821fdc48b07f5 0xf5c36783af070e) (w 0x20a080c6870202 0x1ee4041427784ee 0x49409385248de3 0xd8c06286128a4b))) (q (q (w 0x1bce1b6813b1052 0x1b5237ac4230da9 0xfa446246f7882e 0xfa604a84ab0952) (w 0x12722dec5bd02b5 0x29c55746fb812a 0x1bfe03b828c8dfb 0x1c06495830f148d)) (q (w 0x36450580250c01 0x17c4002856101c6 0x1dc37b84450aea 0x1b643658309060a) (w 0x1620f86df07fa 0xbc417b83d90da5 0x1b6436583670ff6 0x13f430443678a5a)))) (q (q (q (w 0xd9c15088731076 0x1144138889d021e 0xf744e0844508a6 0x1b5436c86cb0dae) (w 0x2a40414271845a 0xd9e364822d0153 0xff624184a10a85 0x20ac37089770d9d)) (q (w 0x237a241c42b0dba 0x22414a83410716 0x134419282e306ce 0xf3c06e434186de) (w 0x1b241378247082a 0x20c0558a6f00fa 0xc9417183670682 0x1a1c24184d106de))) (q (q (w 0xdcc43a407d8dc2 0x1a921a0c0a905c7 0x2b405b86c709ca 0x1584029863e8907) (w 0x1a431f44a18d96 0x1b2c2508b2507b2 0x2c401a82d50db2 0x1b2411682750a87)) (q (w 0x28430980d301b2 0x198c1718089014e 0x1f437083410da2 0x10ac53286dc85c7) (w 0x21cc1ac43418c7e 0xcec53e8093011a 0x198c45a84d30906 0x107c36b82d50db2))))) (q (q (q (w 0x1b3c37083950632 0xc6603e86d105c6 0x224300c6cd0da1 0x1b3611688de8d4b) (w 0xb8c36786a50631 0x10ac36e407d80fa 0xbe41e3813c85c7 0xc660658a6c85f3)) (q (w 0xf341b182b114d9 0x20c18c88c1027a 0x198c03e86e11166 0x11fa158c4e30d92) (w 0xbe619284e305f2 0x29bc36386e90105 0x1b2417c80cb019a 0x29bc46f808285f3))) (w 0xf3c1c38ab70716 0x1b8c1b380890d0e 0xac4367807d05f2 0x2b18dc2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,4685652604079837019718999267811334),(3,139102516093015),(4,1148522920622260345),(5,307041170003677785039921643566),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,9003002018649833783409),(15,1677901829),(21,125355601207437),(22,139649050722388),(23,5131999341297973902823682334802054),(24,7315398701),(30,18437889839228799787532295),(35,16979255381),(36,9076798002144061571207),(37,631415012194254306317853589671),(38,7932847631706153353351),(43,77078245471472032650027189),(44,32040223829836485148057604),(45,1148555360443424943),(48,1040435979809603719),(53,35738154803217),(56,3099161103420054618116),(58,144296839433615389063801394304989993803782),(59,8120885333),(61,1116993323036344440),(62,1135044009053716577),(63,4685909891719199383577),(64,631424986791600399434116333730),(65,1474612),(67,495452590437032015),(71,50583239565331),(76,1040432131384615062),(77,2271892338544684694316302878474256),(78,311992928795593608199726792726),(84,14295408692),(92,14647106643980540108804),(93,38387564200831633959829549),(94,572024229798092847),(95,25995041347460474903658517),(103,1080982120351064196),(104,76473782561632825715204161),(110,1144014372185055295),(113,59380405968901),(114,77077138554231571340345476),(120,1004423675800354956),(122,9335092931772841107481),(124,1031445275242807444),(125,12214632502),(126,4686035998007800537113),(127,17614096554156082120646062487361650708),(128,42208039730906785012745490583228162073),(129,110621361578704934185582662),(130,175654130839355399),(131,391859351230799897),(132,314473343895699096476005621785),(136,1315079681447600132),(137,1315106069726666756),(140,1098998720098902164),(144,77078356151944168669454401),(148,1324087980348203014),(149,1324114368627269638),(156,74357424237336548663672964),(157,118211795656837),(158,119860593524904),(159,17114554581),(167,69825297080375),(169,563017027993190445),(170,633902377990552206066352316566),(171,572025878663061551),(173,14905541226988472623148),(174,102266259734690),(183,105016045478050),(184,9002839869819446468756),(185,1080995317645164718),(186,7181353014),(193,572013781216280623),(194,4949363559935925648437974859047013),(195,2576175533086661015109635825705014),(197,14647012062340917174295),(198,30240126738437),(199,29140346839060),(200,1103503968993730758),(201,631425893781221133864861925538),(202,131957436235919),(208,14499438108649850052614),(216,37481238784529428497416236),(218,56631627358255),(220,30830043577577798159638532),(221,572024227247915055),(222,76473782494107423305220258),(225,68725986992205),(226,626473226745175331436185264193),(228,563009331411722260),(232,139100905013300),(233,846777897163456660),(238,101167217877125),(241,8389484597),(243,65289853238766847614820412),(244,73752592536779441709686917),(245,17614360195764928077464281604348329988),(246,391847256132993049),(249,855785096552431766),(253,626473226744959158653735673910),(257,56630687965263),(258,562985691240636436),(260,1139528361589768256),(261,32040260898990309553414164),(264,33539064520726),(266,463922444504342535),(267,959370087072440467),(270,11953954086056383250441),(271,68727664648261),(272,5192928284428645734132113135296674),(284,103915996954786),(285,1139514621721690274),(286,139100905914530),(290,6308945987),(298,1139542655241158743),(301,144296838723706290810476723457673614516228),(302,105015642783906),(303,8275537588913694137928542201675842),(304,990909030104211589),(308,144296839149656702550584573363150118862852),(309,4685981960860659458085),(310,262470492258846274375257702421),(312,42373807884404470743654967920741064757),(315,959382182504931380),(320,968378385771675814),(321,2150098845719594974887376521994262),(322,131956026753228),(323,6612337910546116370023561327919181),(326,756672915240050772),(328,1459212463857246212),(329,1459221259950268420),(331,14942245541958624911366),(338,1468220762757849094),(339,3136216737647807332357),(341,123315045795675641727344706),(344,76171514087166073650716769),(345,309514329667076999896671723580),(346,2535578526833688868107797263646740),(347,139102516609205),(348,62126769553455),(352,37782953708079374922121269),(354,37480722248663321169739820),(355,15053020595190753755202),(357,17614360282430403082651640160267485228),(358,932334193106534532),(360,631416522429119541329473060934),(361,4501446954582133850135),(364,1139536064412590180),(367,2576175538225075449395465035399212),(369,16711483504),(370,1080994217999245484),(371,1121514519011033236),(381,139102583947432),(382,4686036006804833181781),(383,563000534513369133),(392,21103786617749601098579976552018780226),(393,1491011),(401,222855202075917003446466691076),(405,35737819275286),(406,131956295262421),(407,74357940935342691024519315),(411,2576128482599459764189059174686726),(416,136900472741980),(417,990910679573102740),(419,1148557009375371469),(421,139103724535895),(423,981902929958592674),(424,572019281996005446),(430,13540410107939457957927),(431,17614360282423148789742580149585592324),(433,999917878962077846),(436,1098997070630109317),(442,62126769496111),(444,68725852823612),(446,51682885181459),(450,131951194325124),(452,1966243),(461,1416267480067650652310865052586768851905495086),(462,7517011992),(463,307041169708493863709275947074),(477,572025875844210733),(478,88255274419400942188396548),(480,18611342099260499994968268333807779889),(495,1121517267924459668),(496,15436906723),(498,262470492258846274375257702404),(499,37782953708079925550268453),(500,454917993894682649),(504,152464114416257645017047235912216975917060),(506,486444289657118765),(508,1130522268155822230),(509,2040049),(510,633902378359595188228338614447),(511,572019281593229374),(518,56629546967087),(519,62128917225549),(520,463918594066161671),(521,20771337609743961784390301034488209425),(522,1121500773102297223),(536,463924642386616327),(541,32040297616812779986280454),(542,572019281995743291),(543,117661972627577),(544,1783494178090000430),(550,2576175538829833561149505236582446),(554,13429734148748914294828),(555,16107003952),(556,563017030140936269),(557,1080932088410931287),(559,1824005133320118278),(560,1135006070466060309),(561,1153060607123324980),(562,572024230469533743),(563,136903761657942),(572,76473708774696121550995644),(573,13503584177088541343790),(574,68723839295543),(575,1121518367436087446),(577,616567890717593910069376000023),(578,53332421566486),(579,1010196854899879905402200621122),(580,454917441991155717),(590,32039928803546090067664916),(591,463926293533237255),(592,14647471413007885606918),(600,549493036313624595),(602,77380661380303427321823394),(603,950360688592978068),(604,138552828133500),(606,38085074311363111414013996),(607,1405117106305249999676573964665131479547158553),(608,69825095983126),(611,68723839180817),(614,4021768548371941965830),(615,2435262984144724107286),(621,14352044306644888641580),(627,55617339782623201728381015),(634,1148557009912266936),(641,9371914363979785339006),(643,9408979020803176939572),(644,14905478176593689411639),(646,1148553160883421371),(648,139104328851662),(649,32038895686787773938122796),(650,4612194985664661921840),(651,1459221259950268437),(654,4612235513113774497852),(656,121510330744965),(658,17614360242809067532637432951517421589),(659,1153060608667254972),(660,1139528367697477686),(661,382838957232504857),(663,262472305979671137239970652226),(664,314470321470447071964445335577),(665,4685981953712290521136),(668,38388006918186353922916405),(670,117661972242496),(672,454917442796625937),(673,4158309957406617796865694212743177),(675,1153061708313116862),(676,508967237811183693),(681,680113367083835445),(682,15089819494548301324294),(685,1751936540138848260),(686,131955690741894),(687,1769950938648330244),(688,1787965337157812228),(689,391843405828792327),(690,1751958533056086060),(691,1823994134176776196),(692,3318039),(693,1842008532686258180),(694,4612194980717128228932),(695,139096341872727),(697,3252489),(698,68726725288027),(699,3318025),(700,3350793),(701,563017031214809165),(702,3350799),(703,68725651234869),(704,25389877416323669033009156),(705,6632662411320140293001569326694466),(706,35738289053741),(707,3252503),(708,16107003984),(709,139104663568468),(710,1135007721545826428),(712,100062404050998),(714,3219749),(715,3252517),(717,3350821),(718,562985691240636452),(720,3252519),(721,16107044966),(723,3350823),(724,1769972931565568044),(725,14646976032994075500562),(726,1783483730447679532),(727,604172472168378250068537655444),(728,1819512527466643500),(729,1842030525603495980),(733,3350833),(734,122106193817080500771610684),(735,9408974521053518422199),(736,14499618272979467206722),(737,572024230469156911),(738,32038895677780574549164076),(739,3219773),(740,37480611406061045989883948),(742,3350845),(743,563012082741321796),(745,262472306053458114634320543810),(746,16107044964),(747,3350847),(748,8276203598841108847657971733774353),(749,2679109),(750,3252549),(751,3318085),(752,20937633108370245921905885530626293826),(753,5704802357),(755,3252551),(756,3318087),(758,14942340130748496445506),(759,2150158273189152981948456065581074),(760,14610298737421724516418),(761,38387305766268418042265644),(762,16643981412),(763,572010484829167638),(764,1000293939306801620495058313269),(765,15089819494550314622984),(766,1004420928229703776),(767,508963389520404559),(768,963862685744275476),(769,3318111),(770,486444291670286381),(771,38387564200849228427698231),(772,549493036447866899),(773,172882219972604732199567167914137377931330),(776,508966138030858257),(777,92368775725188),(778,999917328870719671),(779,1121518367436087494),(780,97926681165491703145660485),(781,277331515939669825596911108140),(783,170161456479584663999728471862468642512942),(784,1098999269854716051),(786,80273342496832),(787,490925348289355796),(790,463924641380319239),(791,1139547059529613432),(792,963850593599782998),(793,9002984002601520496819),(794,74962477469975819721162902),(795,80273342496792),(797,69825498677335),(798,1040432681274671254),(800,572025875709927444),(803,100615448461408),(809,12027772588649064611918),(810,17614238573116593933007782423428120580),(815,92366560567345),(818,609133602755144512689226924182),(822,1139537163924217958),(829,67627347927078),(834,125908847091925),(836,50583239294995),(837,69827377619015),(838,9150652479649906171969),(839,2515281263461055165612601662619714),(840,15089995133836673368108),(842,139102583201888),(843,138546787311701),(844,32039153918684608174850087),(845,2150158270771006118239077379776518),(846,382841706414252057),(847,119988322846223092274110468),(849,9445872508950931800237),(851,7932928714643804070023),(852,1153061708849963198),(853,14905446628856040955950),(854,47832446869511),(855,15053034108739421585474),(856,1040432681274720431),(857,247607957346947703477348016134),(858,572019281996005414),(859,1148557009375387855),(860,2576145826152753955805151369895989),(861,172882219992887137873398128228162129575989),(862,68726255427661),(863,123617277219031559224901678),(864,2150185501824687082370019671310342),(865,73751264213560905539272725),(866,2535581006945450578922959068512260),(870,563000535318700052),(877,20771337609745775615891122542405337132),(882,309519165886895822622364721196),(883,42540427933790804778689811469167141074),(884,572025876515315765),(885,69825498636367),(886,508963389520125997),(887,139102718173317),(888,9002857885867223064628),(889,8191322759758202970280),(890,16174612580),(892,17614238573116594006839822205619388460),(893,32039928803546090067894297),(894,117109263868038),(895,92367299223639),(896,2292174757820739162940197520326660),(898,307042076661112988414421516332),(899,1117012568181407864),(906,68725986926609),(912,463926292661289037),(925,9445881522747256512685),(927,633901773896676373164203933900),(929,32989040254996),(931,77075810226508334890238102),(934,1148517422460141730),(935,56630687752199),(936,62126769553425),(937,959367338091946117),(938,2150185511495946056326714382131204),(939,77078171670978891816689784),(941,1116972980930379896),(960,62128782958640),(986,1012666085185398941849200246788),(992,123314603042287727168667714),(1000,463924093772226582),(1001,69827377741886),(1002,77380661434357069687218338),(1004,69825297276990),(1005,382838957366747161),(1006,1148536666665402575),(1007,46732801155094),(1009,47832447000596),(1010,572024230469492798),(1011,906210194052786850746367066150),(1013,34088551882774),(1014,1148557009912430812),(1015,15369306224),(1016,508963389318815791),(1017,828762948495523990),(1019,495452590168531014),(1020,134702322122872),(1021,60480052568134),(1024,819224),(1026,9408979022454189686972),(1027,572025879736918108),(1029,1148519072331514006),(1030,12214796342),(1031,1148519072331612310),(1032,819264),(1033,835648),(1036,69827377872990),(1037,30240126828564),(1038,572017632124526614),(1040,1139529467276443853),(1041,69827377872958),(1043,1324114371378864147),(1044,122060287959175),(1045,92366560829521),(1046,572025878461554743),(1047,983136),(1048,14905446628856175190060),(1050,1040432131183337622),(1053,262470492037476332793191841836),(1055,7859141737249454276770),(1056,139100570427539),(1058,968383332164452484),(1059,13745371881479),(1060,9408695262688423854230),(1061,572019281995980887),(1063,1139529467276443796),(1065,1153060609002676412),(1066,1108004270019068039),(1067,69823350890544),(1068,14295687315),(1070,62126769537041),(1074,69825498669118),(1075,99515802632216),(1076,46733808001044),(1077,98962489647125),(1078,69826572509251),(1079,572019281996062790),(1080,139102718173331),(1081,262474421489161483201370275844),(1082,118761551667348),(1083,69827377725500),(1084,4686036006804967399511),(1085,2271904730338006202848682145497134),(1089,32989040255012),(1091,563012082606768164),(1092,572010484829143110),(1093,16980336855),(1095,34088551882790),(1097,88255274473445787856699396),(1099,1139511873076895877),(1100,69827377856604),(1102,56631627382820),(1103,1148555905367113890),(1104,68723839246384),(1105,563017031214440493),(1106,62128917299217),(1110,9002857885867559002276),(1111,382836208453320729),(1113,4612122914324849532953),(1114,6641584539998488272921),(1115,563009333223923732),(1117,108312969494662),(1119,9408947493954839863391),(1120,1108005919353659542),(1122,382835108740366361),(1125,314470321470415540720478142508),(1129,30240126844950),(1132,563017031214735452),(1133,9003002017000365596820),(1136,1144031964371361887),(1138,4169459600602197123133),(1139,563017031214342189),(1140,311992929939422362203222278210),(1141,572024230469492830),(1142,1080962874132307989),(1143,60480052568102),(1144,77078356138423477673042082),(1146,441403896880578610),(1147,572019281996062758),(1148,1842028328526471187),(1149,563017031214735420),(1150,609136323133165828765366542398),(1153,68727060570157),(1154,8855473099851636269140),(1156,1031425481885761669),(1157,9076874545743393079471),(1158,508967235126427693),(1160,15089733919008555704326),(1161,32039670540121858879045636),(1162,572019282331623472),(1165,56631627399206),(1166,633902377326298265033976938658),(1168,62128917299279),(1169,382843355748802580),(1170,62128917282880),(1172,14647012062339038109700),(1173,123314603042287727034376258),(1174,8275537589216073184804686313168962),(1179,14429888659),(1180,25994340335139282386731012),(1181,77078319285482021289967806),(1182,490942942623146004),(1184,34088551653395),(1185,53332421550148),(1186,69825498669141),(1187,76473782561602588071436305),(1191,37480611392548597437677612),(1192,1139531666433941652),(1193,120960709206197),(1194,9003002018649834406069),(1195,454916894853079117),(1196,77078356169944826304176248),(1197,123314344747336099095494722),(1199,69822679752751),(1200,463906499438460975),(1202,130299712094288),(1203,62128917282893),(1205,454892702778163205),(1207,572019282331623504),(1209,563012082607079492),(1210,138553766846531),(1211,68725986992208),(1213,572025879736918076),(1214,4612194980717128228900),(1215,37480611406061045989883941),(1217,563003834994483255),(1218,972895730905170070),(1220,9408965508355497582782),(1221,1117010915222388856),(1222,69827176046639),(1224,74962403673991226116571284),(1225,307042983687532610109160570929),(1226,277330608654923736974124138512),(1227,127008492937429),(1230,1108007568553975958),(1233,37480611406062145702838309),(1235,423386197419933718),(1238,68725651284013),(1240,68725651284027),(1242,56631425687559),(1244,59380540940324),(1245,262473817100029646078455365636),(1246,56631426293839),(1248,59380540940356),(1250,168797668150216573936684183442075429158916),(1253,69825297129531),(1259,56631627014151),(1261,69827176439887),(1262,47833453633555),(1263,69827377504315),(1264,144296838723706290810476723457673614475268),(1265,495452589698260999),(1266,33539064520742),(1267,127008023158934),(1274,9445872513898264248482),(1275,69826370846779),(1279,2271899778577775274351287710793772),(1280,69823350833199),(1281,1148557009375109293),(1283,38085074311363111413989420),(1284,972895731106373767),(1285,3099395315889713774598),(1287,1139547059999326328),(1290,1148538315999994054),(1291,122408425186410819356295234),(1292,119688342092277903713206338),(1293,12913288357382778961998),(1294,1004420928631717972),(1296,1148536114828992690),(1298,68725987065941),(1299,10847149441632870776838),(1300,53332018831377),(1302,55617340012335922936791142),(1303,9297978721614351212598),(1305,486444291670548557),(1308,1108004270019068111),(1310,572025879736934462),(1312,1148536114828992693),(1314,633902378359595188227398795426),(1316,1026922432013566006),(1318,917568),(1319,454914145603756037),(1321,563017030878896181),(1323,572025879736934494),(1325,4686036006804967432240),(1326,9408979020801432281250),(1328,563012082606833724),(1329,4612194980716792520757),(1330,62128917282833),(1331,563012082741321764),(1332,604183654732200676539210301572),(1333,100616589467780),(1334,99517077823622),(1336,8523251547150365376678),(1337,247613700556247612757293187076),(1338,16174612582),(1339,16644874360),(1340,9445881516149313994914),(1341,53332488708183),(1342,68725987041367),(1344,14905478176593689428021),(1345,391858252256043033),(1347,62127776063527),(1348,9003002018649834406021),(1350,68725986992195),(1351,572019279445549073),(1353,120960776315013),(1354,1148557009375502556),(1356,4685981958111276572727),(1358,69825498636355),(1359,68723839320117),(1360,441397847553171511),(1361,5839020054),(1362,1031443076219551892),(1363,1148555359906676919),(1364,1153061708514320574),(1365,1139548160517644476),(1366,53332622827537),(1367,959359089606967428),(1369,62127776047141),(1371,1121518367436087431),(1372,4686035998007800373303),(1373,5839020087),(1374,139102651064525),(1376,118761685901447),(1377,855785096552456327),(1378,2150098845719558045365482201071620),(1381,571992890830938160),(1382,571992890495352854),(1383,571992890495377430),(1386,1148557009375387823),(1387,10847149439983603335174),(1388,279808000370424893023302664236),(1389,563003285440069692),(1394,391858251249393671),(1395,14905541230839514800181),(1396,1459226208289464324),(1400,572025879535558743),(1401,125908511531156),(1402,37480611550193828399530053),(1405,382838957635182617),(1406,1022438075987951764),(1407,6510329933),(1413,1747451633954234372),(1415,2435051291319650533380),(1416,68725584339004),(1417,32038674285319895036256262),(1419,279807395833728110513388732462),(1421,140202699489448),(1423,572024230469533775),(1427,13503521126143398363185),(1428,16912310364),(1430,391847256133115929),(1432,563017030409134125),(1433,69826370822199),(1435,572025878663061566),(1437,8194355953691415560143200380420102),(1438,382835107062530056),(1439,508967237542346769),(1441,4685909891719534927897),(1445,32989308690452),(1446,1315079681447600149),(1447,55531914371117),(1448,571983915489803958286568579094),(1449,15089914069593136472110),(1452,14462814842529937571886),(1453,3763527634444456501268),(1454,626471413061253009550160543838),(1457,69827377856572),(1458,4686036006804967137335),(1462,9150544409203177455736),(1463,1182079702824601934320332160512943456423944196),(1464,144296838723706290810587421937615168020501),(1466,68723436593188),(1467,572024229798355023),(1468,122407539720160235898421252),(1469,68725584339012),(1470,35737685041172),(1472,69826370871355),(1475,68726725271643),(1477,15089828501747556081668),(1478,68726724976693),(1480,68726724984891),(1481,2150158270771006118243477641109550),(1482,563012080190865453),(1483,508967236401504301),(1486,572024230267854903),(1488,123314012687923975297712192),(1489,69823350931511),(1497,15369306214),(1501,454899300049461268),(1504,68726725025851),(1506,7181320242),(1521,1319609671501783044),(1528,39034340687879),(1532,9408879910273146044582),(1547,10847149439983603335191),(1549,15503065112),(1550,563009333223759925),(1556,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224300813f0d9d 0x39e07380f6827f 0x91c1338b2d0d8d 0x284309806501ce) (w 0x4f405483d1014e 0x180436786d1027e 0xb7c57840658112 0x18ec1258b7d0143)) (q (w 0x19437180a9153e 0x180436780d3015a 0x107c36b86cb0da2 0xac2032c6c90112) (w 0x198c032834d08ce 0xb8a032c07d0dc2 0xd3c4c2413f881e 0xac634388c1027a))) (q (q (w 0x8040db81710969 0x16a0b8c55109a6 0x25da02dc7dd0986 0x16c09e83771256) (w 0x1b2c3a681790b66 0x16e36e86870db2 0x1f740b980f30a95 0x8fc0ed84c50996)) (q (w 0x240c02d81510236 0x184c21583cf0dba 0x22d426980c50196 0x1b1c23e8663072a) (w 0xac4364841f019a 0x2e7202dc4e306e2 0x219443b822f1196 0x16c37180dd09f2)))) (q (q (q (w 0xac406686c708fa 0x1b2420f86d70d96 0x4fc1b8839509c6 0x1f403286e10d9e) (w 0x32e1e6813c80b7 0x21419740f38706 0x2adc30b8613069e 0x1344271868708fe)) (q (w 0x2bcc14d83e101e6 0x107c02d82e707be 0x1b8a02dc06500fa 0xe2c1a0408587a2) (w 0x12dc1fb8a68827f 0xd14265834303d2 0x1fc042415189a2 0x4f40a882010d8e))) (q (q (w 0x198c3648345064e 0x2161b984d10106 0xb1c5c5809116f9 0x9441c783971076) (w 0x1b8c0808a9f0496 0x8b436c86cb07a2 0x184a080c6c905d6 0xb1c2b580351526)) (q (w 0xf5c0458091072e 0x1b2c0808a7d01a6 0x40617583af0db2 0x9d40be8b7d01fd) (w 0xe3c1eb40ff84de 0xca4080866282e7 0x4f436884d1068a 0x2141b98345064e))))) (q (q (q (q (w 0x1f437084d1027e 0x21602d86d100ca 0x1b3c1ca83af07ad 0xb8a042c6e1010a) (w 0xd0c14c86d503ce 0x1b3c1c5806506e6 0xb8a080c6e1072a 0x17b441d88310572)) (q (w 0x4f410082eb0d8e 0x1b2c1b9811902a2 0x13441cb838f0db2 0x8b40418227045e) (w 0xe54367838b0d92 0x1b84032807d0202 0x4fe228851e8203 0xb8c0a8c9030dc9))) (q (q (w 0x79e36886c90db2 0x242c470850b0a95 0x6dc36183d704c6 0x180445a84d30402) (w 0x7a627286630d0e 0x7a436784d10231 0x7b208cc1e70d8e 0x2914123815f0a4a)) (q (w 0x54436e85510a8a 0x11f437184e10a16 0x134c24186c70bee 0x1b3c30088b503d2) (w 0x4f4331811906e6 0x1b2434386d90d96 0x466368841f0dae 0x99c0f3c6e50d8d)))) (q (q (q (w 0x242436a41e98db2 0x6dc20a81850272 0x134c20f86d70402 0x4e40a886c68273) (w 0x1b2436c890303d2 0x238417184e1116a 0x404368866307ae 0x546370806500b6)) (q (w 0x1b740c2c5511551 0x24404582691206 0x6ac59680d3048e 0x1b5c36c86cb016e) (w 0x1b2431d86e3083e 0x21403e81190cc6 0x40402d86d100ca 0x298c36a41e98dc2))) (q (q (w 0x99c0c286dd084e 0x18ec37181e90d8e 0x21403e81190d92 0x40402d86d100ca) (w 0x16bc09c41e98dc2 0x1a1c2728201036e 0x1b2436c890303ce 0x7a436784d10106)) (q (w 0x1b440a880650dc2 0x104c31f413980b6 0x6140b882470d8e 0x1b2434386d90d96) (w 0x54447083d682a3 0x7a404181390dba 0x21403e81190cc6 0x1b84032805b0da2)))))) (q (q (q (q (q (w 0x263424c40658202 0x14cc139407d88e6 0x1eec003876c810b 0x4660b489148203) (w 0x9d452981611851 0x20a018c22b0062 0x46c0414139847e 0x45608a80828237)) (q (w 0x20a0a8c1d50105 0x774041417183b2 0x7560eb8082830b 0x20a0ebc2010105) (w 0x74c04141d983b6 0x296052808283a7 0x20a04fc09f0105 0x2ac04140a38146))) (q (q (w 0x76e26c80828157 0x20a0eec4df0105 0x45c04141e789ba 0x7a60ff8082822f) (w 0x20a0dbc1b70105 0x47c041411d823a 0x7b60e0820c823f 0x20a0ffc1c1040d)) (q (w 0x90404142018486 0x8363fc8082840f 0x20a11fc8ad0105 0x8e40414241912e) (w 0x8ee11d80828473 0x20a121c9370105 0x280c041426992b2 0xa6e4c880828533)))) (q (q (q (w 0x20a158c83f0105 0x290404142b99492 0xbe64a9808285cf 0x20a18cca6d0105) (w 0x1d4c041413b8276 0xca60e0886a864f 0x20a197c8f10105 0x264041434190ce)) (q (w 0xd0e3a680828133 0x20a1a2c1c111d9 0x210404142b7856e 0x3d60e080f486cf) (w 0x20a1a5c1c10695 0x85c041405780ae 0x7060e08460842f 0x20a130c2610105))) (q (q (w 0x1bcc041437192aa 0xa3c434896a8107 0xcf425688c486ef 0x174a1c1c0230042) (w 0x13e429b87d305ee 0x25c15381ce870f 0x3240618630854f 0x83c4c68b9287bf)) (q (w 0x2d8c58f8497170e 0x13e42bd88191046 0x19d4530867c87c3 0x10561db86b487ef) (w 0x299a230c2270d7d 0xaa40c84467821a 0xdb454983690a42 0x2a4c5b64191864a))))) (q (q (q (q (w 0xc941b687dc8553 0x1dc421686ce88ff 0x12de0b286048907 0x1c9a269c0470d2d) (w 0x24f415a44d984a2 0x10b43c142b5916e 0xb8422a44dd8da2 0x1156116851b14a6)) (q (w 0x2c2a26fc9db1075 0x2fc44184db89b6 0x22c266450b812e 0x23141f7881b113a) (w 0x1462266c1ab07ba 0x109c36f4519894e 0x1434033815c884f 0x19e24083d10602))) (q (q (w 0x1fda0c3c459030d 0xc061da846d0542 0x8541e8c01f0d89 0x14361db881c8903) (w 0x132c0fb842903d9 0x3e613384eb01f2 0x886282853f0441 0x7b411c811b0535)) (q (w 0x12cc26280a7101e 0x4dc49d889f0c26 0x1c42c8687026a 0x99c31a86df0da2) (w 0xe3c2e044cb89d6 0x16a423089b10a3a 0x122c23d86230c56 0x151c27b85591662)))) (q (q (q (w 0x6d44de84690a96 0x132c36b83dd11de 0xcc414686cb0db2 0x1b4c36f86d1000e) (w 0x99c31a81230d92 0x2a2265c52d09d6 0x131446d880f03da 0x12ce1d484b30986)) (q (w 0x34c45085430c25 0x22405480a701b2 0x1b02053c331051a 0x1b54138830704da) (w 0x228407c817d0c7e 0x1b2c36c822d153e 0xf5c1c783a905aa 0x29c1ec8331051a))) (q (q (w 0x8543648b1b10b2 0xf3c36883af0dae 0x3c207cc6d30dbe 0x4cc11c834300be) (w 0xd54439801d0c26 0x3e40ee8057062e 0x1a1c36c829515fa 0xb5427582670c6a)) (q (w 0xf5c1c7837d0752 0x12cc198828d075e 0xf3c3688859014e 0x1b7c36986631636) (w 0x18f202bc6d70d92 0xba411c817703da 0x184c02e829d01e2 0x29c02b8135026e))))))) (q (q (q (q (q (q (w 0x21641d483d90606 0xebc1e78b1b0da2 0x99c31a86df0d0e 0x1b24369866309d6) (w 0x1acc0d4884880af 0x1b2c0f6822d0062 0x1fba02ec6630d92 0x1b645038b910926)) (q (w 0x18fa02fc17d0daa 0x28431d40a7898e 0x197c4ff40a193be 0xe3c02f83d9076a) (w 0x281c4d88b91072e 0x9d4137817d0142 0xcc414686cb0db2 0x105c36b81df0d92))) (q (q (w 0xedc369405f8daa 0x18ea050c6ff0fa6 0x1b5459886d305be 0x1b2c23586dd0846) (w 0x28412586ff09f2 0x1bfc57886d28143 0x16f413740a18142 0xd5c05b825681e3)) (q (w 0x21ec12f831f0bae 0x20ec451887a81f3 0x18ec05089cb071e 0x1b2c36c868b0d92) (w 0xedc22c815715e2 0x4d637f84f90da6 0xf6436b800510f5 0x1b2c36c80a10dd6)))) (q (q (q (w 0xedc22c815715e2 0x2d436486ff09f2 0x4d4444835b063e 0x132a002c6d3076e) (w 0x108c36386d500ae 0xd6c36e80ad016e 0xed41ec82ed060a 0x14371834d09e6)) (q (w 0x4741a140a18da6 0x2a411c811d83b2 0x1b5409981dd036e 0x132c309863500ba) (w 0x13ac133885900ae 0x2dc5c586c7003a 0x1b2c34380ad016a 0xec2b5401d869a))) (q (q (w 0x741ad801f01ae 0xf5c57f838f058e 0x13cc36586d906fa 0x1b4c00286e30dfe) (w 0x14431f40578142 0xaac230888680bb 0x1bfc36586d90dba 0xc0c03341358daa)) (q (w 0xd2413b852107b6 0x22ec09a80810986 0xebc364810b023e 0x340ee885909d6) (w 0x1a1c1a1817902b2 0x1b4c02b80050dc6 0x146c1c5826080cf 0x156208fc4c309ee))))) (q (q (q (q (w 0x88c08f85450102 0xd0c0ac806703b2 0x1c37f84f30d0e 0x15c13384eb075e) (w 0x6dc0ee80050dc6 0x4e408d81d880cf 0x19e0db81dd00ce 0x17c09982230239)) (q (w 0x29c26586350daa 0xa7c0338a6b0c26 0x7740db858113ba 0x13cc19886cb0d0e) (w 0x22400f83af0dfe 0x1b2406b805d01a6 0x2164371826709d6 0x1b4c1a6800500ae))) (q (q (w 0x11043578b9080bf 0x5f42b0856b140e 0x8b401888a10116 0x1b64363805f153e) (w 0x15c05086ff0d96 0x35c02e801f01a6 0x10ea02fc0050d92 0x234c018808b13c2)) (q (w 0x19e19584cf0356 0x20ec2bb871500a9 0xe5c32a40819062 0x41c04084c7135a) (w 0x17402f84cf0656 0x1b2c36c801f01ae 0x28436486ff0662 0x17636980570762)))) (q (q (q (w 0xaac26586f50db9 0x2b405b801d0d8e 0x1b8c02b83af00ba 0x13cc36586d9000a) (w 0x1636986ff069a 0x198a00ec46100d5 0x12c31a4005800a 0x334510861506ca)) (q (w 0x13a412486c7079e 0x1b52025c2470d92 0x7c552806f06be 0x1b5c05686fd0c26) (w 0x265c0c8899d0092 0xdb419286cb0db2 0x69a024c0050da2 0x2bfc49583c1060e))) (q (q (w 0x1241d7817307b2 0x12c2b285b30b6a 0x2a7c13a817d0062 0x1b24116866303da) (w 0x1b2c36c86e309d2 0x1b4419286d309e6 0x277c26f4049800a 0x9d41cb838f02ca)) (q (w 0x8b443b8a530376 0xecc0b9404b89f2 0x12402586c880af 0x12636c86cb0da6) (w 0xbe202ec3c70195 0x17e00286d10752 0x17c02e834f0105 0x12400286d10d0e)))))) (q (q (q (q (q (w 0x17c1d182f880bf 0x12602480050da2 0x17e02483ab0dc1 0x2a2402e8829155d) (w 0xdb4410805f12a2 0xc9402486e109ae 0xd82002c0050da2 0x215402e8285005e)) (q (w 0x1a1c21588211472 0x1b7c271836f064a 0x16c3694049800a 0x12600286df0092) (w 0x64a02dc5ed15cd 0x229431f405d89c2 0xeac02e88e100bf 0x1b7c34384d100ca))) (q (q (w 0xb8c3698049000a 0x109a02ec0050dbe 0x2a6436b4081800a 0x1741d786c9083e) (w 0x20e36380050dbe 0x20c371854d08c5 0x13d40ff80050dbe 0x1b7c1b980830dc6)) (q (w 0x2e0419b4083800a 0x11ac37684150a76 0x18cc53581fc8143 0x27d439f82e50266) (w 0x153411087ed0e76 0xd405086e30a0a 0x1b641d586ef0036 0x1b4436484d10d0e)))) (q (q (q (w 0xebc20f86d70092 0x1b541b9848b00ba 0x20c27281df0102 0xada024c0050dbe) (w 0x1b7c041804903ae 0x1b7c17186d3000a 0x1943694049800a 0x1602480050dbe)) (q (w 0xa0458980bb036d 0x91c06e824f0086 0xd440918181094e 0x1ad44e588eb0a76) (w 0x1b44235852d0db2 0x1436784d30d92 0x8945a5404394ae 0x10e02187ee8093))) (q (q (w 0x129c111852b0401 0x9ca02ec53516ba 0x289437040818b0a 0x1b3c02186e3152a) (w 0x25407f4043800a 0x1b72041c2230402 0x10e369804300be 0x2eca02fc1611105)) (q (w 0x2240ea40438086 0x29e04a80be8143 0x11ac03e8a870cf5 0x1b3c1ca86d28177) (w 0x94436440bf800a 0x16c450b86d28197 0x15ec51e820f0196 0x5b436586d908d6))))) (q (q (q (q (w 0x32e44c84f90a36 0xaf430681c3077d 0x1b6430d85a90576 0x1b3c36489b1069a) (w 0x32c36480bd000a 0x2fc28d889902da 0x1b5c02183e309f2 0x179432940bd882e)) (q (w 0x27dc29b85a90946 0x26340bd867a817f 0x179435782868197 0x4762d485b3058a) (w 0x12543698309142d 0x1b245c0815b023a 0xd3436586d9017e 0x47623580050d9e))) (q (q (w 0x47608e83b90da5 0x47e1778b970f01 0x12a419c85170675 0xf4c50c860b0bba) (w 0x1264369813388d6 0x1b2c36c844f02ca 0x1b3c235811f069a 0xc240994135800a)) (q (w 0x47c09a84950da6 0x1b3c1a686cb0db2 0x14da08fc46b000a 0x1c14099838109b2) (w 0x32c177891505b6 0x11ac08f811d0176 0x1b3c1a686cb0db2 0x67431f411d800a)))) (q (q (q (w 0xf8c08e87ee823f 0x2f420b86d70086 0x1b8454a81208087 0x1436786e312ee) (w 0x10e36980430d92 0x2f6211882b0db9 0x1b82021c6d30086 0x10c0f384d51166)) (q (w 0x1436786d30cc6 0x109c002843f0d92 0x223c01f87ea8087 0x6ac17f850a807f) (w 0x127208ec22d0d9a 0xf6a090c33f05ae 0x1b4c021838b017a 0x2f617e86e08087))) (q (q (w 0x8b460e82c115b5 0xff411e4133872a 0x4d618a845d10a6 0x1794311847b0ca5) (w 0x141c22086e0826f 0x127c04a808d0ac2 0xf740da8a4f0416 0x1a1c36c841b0dae)) (q (w 0x1b2402186d50d96 0x9ca09cc0050d9e 0x285c0acc15b0782 0xf6c35e89ad1362) (w 0x5961eb83b9128a 0x14406b89d714e9 0x1b6450c89950ac2 0x122c02186d50d96)))))))) (q (q (q (q (q (q (q (w 0xee400286cf128a 0xce425483f282ef 0x42c0bb828b05b6 0x1b8410081db0536) (w 0x22404a808d02ca 0x293c10583d707b6 0x1b641c581390dc6 0x122c02186d50d96)) (q (w 0x198c00286cf0d92 0xc2c0bb41658856 0xf5c1ed808d0c7e 0x1b5436c8a4f0416) (w 0x1436786630086 0x35c01e823682ef 0xf0402885cd04ea 0x18fc18389c512b6))) (q (q (w 0x1b2436586d90126 0x1b3c1ca83930cc6 0x20d436b403d800a 0x6dc48d815d0303) (w 0x37409482a502be 0x17342f2823704a2 0x9d413988570b4e 0xc1c034895b0b82)) (q (w 0xac07680e10c7e 0x1b2c34386d90536 0x251429680430daa 0x1b241e989cb0726) (w 0xe5437081db0402 0x1b5a06ec0050d9e 0x59c0b680611372 0x1b1c11b8247036e)))) (q (q (q (w 0x1734494827504e6 0x1b644ad85f10782 0xe5402186d50d96 0x18600286cf0726) (w 0xbc409e845d00b9 0x17600286cf05d6 0x1744ca805300c1 0x2b401b80dd0632)) (q (w 0x76c01e80d301b2 0x251424586cb0db2 0x272c1ca86e10726 0x14367866307a6) (w 0x17b40ac403d8d92 0x1542bb815a80bb 0x17417883070a76 0x3645dd8377006e))) (q (q (w 0x272c01e80950fbe 0x1b5436586d907a6 0x1b244a2848b0086 0x1436783930cc6) (w 0x1760cb8272807b 0xdc02a815b16a6 0x3645dd837701fe 0x1864a280950fbe)) (q (w 0x2504094891b164d 0x8dc25081491702 0x1b640ad827304de 0x172c2d280430daa) (w 0x5ac03640dd8c52 0x18c08f863f04ea 0xdc15280dd0286 0x179c24580d301b2))))) (q (q (q (q (w 0x28642b980610afa 0xf641dc8a1712b6 0xe54370888b007a 0x5dc1c9834d02ca) (w 0x1b5433186c90856 0x1b2c00286cf0086 0x6dc0c040638db2 0x17ec06b86c713ae)) (q (w 0x38431f815d00a2 0x184c076811b01de 0x271414d80350056 0x76c03180890126) (w 0x20c2b980610486 0xee450b8a1912b6 0x1b84445803d07b2 0x25140bb83950726))) (q (q (w 0x1b5436586870db2 0x1b3c364834d0086 0x5942158663000a 0x8f4429813c8057) (w 0x222c56a86b70a9e 0x1b8c09c83950dc2 0x1436786870056 0x2c5a015c6d30cc6)) (q (w 0x12643c08189041e 0xf6413982750936 0x12344dc40358cbe 0xa6c2f5810b0ca6) (w 0x1bec044855503b6 0x1b2c36c83db093a 0x1b3c1ee849f081e 0x198c02186d5000a)))) (q (q (q (w 0x204550894e807b 0x19940f28509062e 0xa940568c171236 0x15542f280d31676) (w 0x256c2e085ed0b4e 0x6d424f803d071a 0x1b2c34386d907ba 0x103c1a680430daa)) (q (w 0x198c36480050d9e 0xbac16782c90a1e 0xe343808034807b 0x122406c820b006e) (w 0x1b6404a83e90fbe 0x1b3c02186d50d96 0x76c0684035800a 0x1b2436980350a0a))) (q (q (w 0x186331802b0dba 0x25dc51285750bc1 0x1b82031c40f088a 0x14b4369806300c2) (w 0x10c36a86cb0db2 0x1b741a680050d9e 0x184431f40618056 0x1b1a031c02b0dba)) (q (w 0xd3c01e86150212 0x144425d84c301e6 0x76c2938523075a 0x1b7433186870402) (w 0x222c01584f30aae 0x110c36c80610dc6 0xac36e803500c6 0x1436780bd0cc6)))))) (q (q (q (q (q (w 0xac36e80430daa 0xc4201ac0610dc6 0x1436786cb0db2 0x11ac02186d507ba) (w 0xd436f841f0dae 0x1b8c01586dd069a 0xae36986c900c2 0xfd201ac09706ed)) (q (w 0x10fc36f403d82da 0xac17d86d300ca 0x9240f54005800a 0x2dc596808b0cda) (w 0x4040ef831301ea 0x18da015c0470a1e 0x2b0a021c6a7018e 0x2164158863704c6))) (q (q (w 0x198400281e9064e 0x1dc3374061836e 0xc9c021406180c2 0x10e0db81e90132) (w 0x18e235867b0fc9 0xcea032c4250009 0xdfc25785ab00e6 0x8b411385ad1196)) (q (w 0x21dc23b845108a6 0xf743e988231132 0x19e43358c1b0cee 0x13e433481df048e) (w 0xe4403b838680db 0x19ac03683950732 0x1b61ce82470cf2 0x13c41d781ef1339)))) (q (q (q (w 0x2a433887d303aa 0x8b40db806103ba 0x19a4123851b0446 0x1ce036866f09f2) (w 0x19ac11382df0ce5 0x54c039826f0cd2 0x13e433482471046 0x19c4021800480e7)) (q (w 0x19a4335853900c2 0x1b433780730cee 0xe5c3394043848e 0x201c5e08b871076) (w 0x105c5ca8675088a 0xbdc23584730cee 0x19ac02187d31046 0x10e33482470cf2))) (q (q (w 0x18e2030c4fb0a5d 0x19ac56c84970346 0x1ce0f4800480db 0x10e02182670d05) (w 0x12041c1310009 0x2cc2ad4097883a 0x28bc3844099815e 0x1ddc02387888153)) (q (w 0x1c2403b870a808f 0x31e2178004817b 0x346060800300a9 0x1206ec4190009) (w 0x263450040e1885a 0x17b416380f108c2 0x15e27c871500ae 0x12076c1170009))))) (q (q (q (q (w 0x50400240ef822a 0x3ce214800481e3 0xe1207ac4210009 0x83c4fb40ff885a) (w 0x45e1e685fc822b 0xc9455e802f069d 0x2cc587402f855e 0x46e06980d9015e)) (q (w 0x1c208fc44b12dd 0x1a9c0024071804a 0x4bc0024131836e 0x4e65618004825f) (w 0x14a209ec0ef047d 0xa120a0c70b000e 0x120a1c3c50796 0xb841ed40ff81fe))) (q (q (w 0x5661bc817282a7 0x3fa080c4d30201 0x3341ef4017802e 0x57e21c81b082bb) (w 0x134a0b2c1dd06e1 0x10cc30d416b85fa 0x5de21989fe82e7 0x32a0c0c27907c9)) (q (w 0x11cc22640cb82fe 0x62627c81ba82ff 0x134a0c8c4d70dcd 0x24c1c140fd81fa) (w 0x65e1ee849e8327 0xcfa002c12d0009 0x1d603a89c11326 0x4b6139828304dd)))) (q (q (q (w 0x676381812f0c49 0x6a61c283fb0eb5 0x17620d8c6410a25 0x16dc22081a7072e) (w 0x22c0d085610ad6 0x8b40ac86c10122 0xaca0ddca9f02fa 0x70e1ed82ef06f2)) (q (w 0x7562ba889911d1 0x6d40ebc5610881 0x70c1eb41e7832e 0x53c17a80f883d3) (w 0x55c5788b4308b2 0x13e41db8ab9166e 0x7b647787a281f3 0x24406a80210399))) (q (q (w 0x7f62568a7283df 0x7fe19e82dd0525 0xe64eb80391679 0x224a107c9bd0595) (w 0x8862ca855f035e 0x159a0ecc1dd03b1 0x1eb2113c2970d12 0x1f441d423f81ea)) (q (w 0x13e41cb83b907a6 0x92e23a87fa80fb 0xdb44278a090551 0x1f5212bc3250756) (w 0x100c469425f8a9e 0x98625480b71506 0x98e34080070cdd 0x7e412384c911f9))))))) (q (q (q (q (q (q (w 0x20c5a880ad03e6 0x94089426d89de 0x6b45ba81cb04e3 0x9de2ca85a90452) (w 0x9e604581af0399 0xee01d804101a9 0x39206ac5211525 0x11fc06a8a150746)) (q (w 0x1e2c530879281cb 0xa0e07087928503 0xb42142c0ef03a5 0x6a2143c401080a) (w 0x203c40581bf025e 0xa4013881a837f 0xa362d48b588517 0xd5a149c2291695))) (q (q (w 0x85214ac35905e6 0x4c00b4215876e 0x6407f400f801e 0x12d2008c011002a) (w 0xd7408140138d46 0x4c200bc91b0ff6 0x81c09e401980e6 0x552081c1db00e6)) (q (w 0x4c61e78267019a 0x47209ec07305cd 0x1fea08ec133072a 0xe540f4413385e6) (w 0x165c30e4155845a 0x2df412d41e98226 0x1f7c0c68961040f 0x1a043d781c10d3a)))) (q (q (q (w 0x5560d585e302aa 0x23d20e0c13d0e35 0x2de40f5429b86f6 0x9bc124883109b6) (w 0x7ae2ce822d0062 0x115214ec13d0e2d 0x1aa400841e983d2 0x222c09a8010853f)) (q (w 0x13a4282854f0d6e 0x6ac17f82b4826b 0xace0d18b3e855f 0x281c2b881b50441) (w 0x2df40c9803700aa 0x25434e87df01b2 0x262423482b30c72 0xd340ba852d048e))) (q (q (w 0x152110c3cf0bc6 0x3642bb8193006e 0x18e404a87df1502 0xad61a681750ea2) (w 0x262423482b30ca1 0xf3c15a82470442 0x3fc097804c8443 0x42c19e82890066)) (q (w 0x37c0748279063a 0xdc07380f71272 0x3640ca804f0326 0x1f7c13380cd154e) (w 0x88433e8717068a 0xf3c2f1834d0a0a 0x199c459871a81bf 0x13cc06f85590262))))) (q (q (q (q (w 0x67402680fe81bf 0xa2407380e90066 0x9e418e810b067a 0x64c01b893900de) (w 0x1f7c06c80f7009e 0x15642828aa7032a 0xf3c0988267019a 0x37c3818669012a)) (q (w 0xce2f1834d09e6 0x5e40da81bd0f15 0x3ac3268751140e 0x2a9c0ca8b7d01ee) (w 0x99c06685590a0a 0x1e4c34e83cf0262 0x1c9c33983290e1a 0x14b427980330f1a))) (q (q (w 0xce1a68175001e 0xca026cbe31125 0xa4026403381c2 0x13619d833d0726) (w 0x441e283a50025 0x153c35b825f14ba 0x26f44ad89ba8027 0x6ac44983dd0c5a)) (q (w 0x1b2027c1df0626 0xa2c01a8943058a 0x2d4c2d68597009e 0x4743a18b7d044a) (w 0x6ac4b0834d0cf2 0xacc31c4035881e 0x91c4c4846900db 0xf3c33e834d014e)))) (q (q (q (w 0x19dc0aa8505006a 0x1eaa01ac67d0cf2 0x2df42d6804f06ea 0x10cc30887b2809f) (w 0x24a42c9856b009e 0x46c04c8037015e 0x63434e80d901a6 0x77c1898035012a)) (q (w 0x4cc089403581c2 0x22942c9895b05ee 0x46c04c856b14ca 0x34c0c68037015e) (w 0x2540ef831301b2 0x13e3ed88af02ce 0x1be396872b0e62 0x4d439a8395055d))) (q (q (w 0x254037800f0916 0x34a01ac0350cd2 0x1be0ef83130316 0x1f6c34e822b0b5a) (w 0x1c9c339832912c2 0x6ac01a878f0f1a 0x11a415940338066 0x28745538649006b)) (q (w 0x1c243b885050a5a 0x1d9c27987090b7e 0x2dba04cc0330e46 0x9d43a18249033e) (w 0x6341ba81ab04de 0x16b4045806e814f 0x29c115822513c2 0x2640d58375031a)))))) (q (q (q (q (q (w 0x1ce43b687710cde 0x1be019876b0e46 0x3c11681350ee9 0xa4c50340998e46) (w 0xf9c0cb8322814f 0x2f044d88b7503d2 0x24450384fd035a 0x5640be80a70116)) (q (w 0x8b454f88a10062 0x14b438480130eea 0x1ce4245834d001e 0x22c0f540138eda) (w 0x26409a81cb0eea 0x19bc00981ab031a 0x1c8c39c876d001e 0xa4c0b981c88027))) (q (q (w 0x13f40f48b748133 0x1c5404c8091140e 0x5f413b85b7034e 0x8b4018827504de) (w 0x1d9c009806e8133 0x12f2009c0330ed6 0x9bc13a87db16fa 0x14b433880950d3a)) (q (w 0x83a019c0770efe 0x1a24026838d07ba 0x24e40d78279063a 0x103c0278193006e) (w 0x19c404a87df01b2 0x1dfc019822b044a 0x1dc3bc87830efa 0x14f400980e10bc6)))) (q (q (q (w 0x1abc1ed40338026 0x13e187861107b2 0x1dc4037c9470c91 0x14143b484d500ca) (w 0x35c1698a26814f 0x167c057c1ad0432 0x22c0d08a07161e 0x9d442e86c1033e)) (q (w 0x12240cb81b504de 0x22c06c40df87ba 0x15dc2b3804f00aa 0x6d406f86ab16a6) (w 0xf744de8489032e 0x97c554829e809f 0x29c02787710a9e 0x14b438484eb04ce))) (q (q (w 0x1db43b58739001e 0x8ac0358b0e809f 0x63406b802b0116 0x13c05b874f0fc6) (w 0xae3b2876b0e72 0x264359848f13c5 0x281c5e081ad045a 0x2a7c450817d0062)) (q (w 0x11140cb81ba809f 0xc45038bc1009e 0x13e54f88a102fa 0x8143a7818d00cd) (w 0xac3ba804f016e 0x1db429687670cde 0x1c8c3b2876b0e72 0x2b5a009c0130066))))) (q (q (q (q (w 0xae1ee8197054a 0x7d437880050475 0x40c3a38009019e 0x76c27481b700e6) (w 0xcc0fd870c8067 0x3c009850503b6 0x13e00981c10916 0x23404981e701f5)) (q (w 0x25dc51282ef0242 0xc4c333870d0152 0x19e287807702ea 0x74c044849d0681) (w 0xbbc48e822301de 0xf5c1ed83af0386 0xe245468395081e 0x24e03981b70916))) (q (q (w 0x4c027813d00cd 0x1ebc2ac8092809f 0x1e3438880190066 0x5d400984f3009e) (w 0xce245838900ee 0x13e4c983331381 0x65c527808d03ad 0x38414e4067836a)) (q (w 0x1c0a019c0330026 0xce0098033027a 0xa5c2848aa10b61 0xa3c224811b1226) (w 0x77c189889d1372 0x24e0cb837507ba 0xc4c06c80210235 0x3cc32740a783be)))) (q (q (q (w 0x2a60ed8505128e 0x16642848b4f1699 0x65c04980a7052e 0x18e42078093937a) (w 0x2a41ee81df0626 0x4c0ed8505128e 0x8dc13740a78066 0x171c2aa80d303ca)) (q (w 0x194c09385e50bd6 0x10d421b86790812 0x1dc161814d028e 0x1e8a054c1df0626) (w 0x92400540cf81e6 0x196c06fc85d0ea2 0x29c1ba80cf07ba 0x29e01980130152))) (q (q (w 0x125c186816d0589 0x9244c484690932 0x1d440d18375048e 0x1e5c282864d10ba) (w 0x1fc406f40a9879e 0x1e3c054864d07ba 0x29e0198013014e 0x1ebc28281db0389)) (q (w 0x29e00980a70f1a 0x177441d861916f5 0x240c1ed844105de 0xc4c1ba840f07ae) (w 0x26c42878b2903be 0x1fc43aa40a9872a 0x37e1ee89730052 0x4442cb83750881))))))))) (q (q (q (q (q (q (q (q (w 0x147c2b68029045e 0xe54054897d088a 0x37c42e864c81cf 0x1e2c2228bc11372) (w 0x39c3c7878d01e6 0x29e0198013014e 0x1f12073c5070ba9 0x3c07380e981c2)) (q (w 0x20c422f801681cf 0x5e137806b0492 0x13c03a83350415 0x92455082730636) (w 0x195c00b800b8016 0x19f40da8197137a 0x141c3d587b307ba 0x77c18980770a5a))) (q (q (w 0x2a027c0e7001e 0x65c0da81df0626 0x26a005c3dd137a 0x9d41378017096e) (w 0x6d40cb89bd0016 0x1ebc3dd868107ba 0x1dc29680e7009e 0x5e07085d48017)) (q (w 0x1eaa027c0e10cf9 0x82c04681e701c2 0x2ca400b804f149e 0xc4c005850f072a) (w 0x4c053828303be 0x38c02a400b8066 0x15e42fd8443114a 0xe345d0847911d2)))) (q (q (q (w 0x122c03b84f30716 0x77c18981d103b6 0x24943968727081e 0x1c9c2968197137a) (w 0x19a4079872907ba 0x37a00bc72b0e6a 0x111446c851f09fa 0x5c1ca881112fa)) (q (w 0x5e393872b0e5a 0x114c2e589830465 0x75411389131622 0x28940cb89bd11d2) (w 0x1af40ef831300ee 0x1ca41ca8a4f07ba 0x141c39a866900ca 0x1cac39380170e62))) (q (q (w 0xcc005872d0d26 0x282005c0130a5a 0x2b400280d30476 0x40c004874703ea) (w 0x1cc0db84eb03b6 0x88c0448284802f 0xebc0e1849d123a 0xe544bb8a25060a)) (q (w 0x19c400b84b90ab2 0x13cc0db8073081e 0x1cf43bf86a10026 0x2c03b853d0ef2) (w 0xf7404940178916 0x76c4a380f30ef6 0x1cf43bf840f0a0a 0x11140ea403380ee))))) (q (q (q (q (w 0x25dc51280a9060a 0x103c01984b9072a 0x4c00b80bd0ce2 0x1cf43bf877d0a7a) (w 0x137400580770ef2 0x1ba005c0770016 0x1c8c009850503b6 0x1922009c00b0ee2)) (q (w 0x4c3ba84450c22 0x1dc439180f30ed2 0x2e070800b0ece 0x4e0f8816f01e1) (w 0x9ca005c0f50015 0x17b42fd883100d2 0x77c1898307058e 0x20c5fc40178616))) (q (q (w 0xa4c22282708067 0x166c2d98bc116ea 0x9d415580310332 0x209c2b04065845a) (w 0x6cc25840698b42 0x1d61cb896680df 0x6ac4b0820701a5 0x50c01783608127)) (q (w 0xe2419284e9157a 0xe84008409b86da 0x1d0c11280928143 0xcb40054093831a) (w 0x5dc5c640a781c2 0xf3c05340a9828a 0x206c4bf8742814f 0x10d45ce8174817b)))) (q (q (q (w 0x4542e440df8872 0x72c4d181cc81c7 0x3ae3a8865881cf 0xd432c40f1818e) (w 0x1f2c28283cf1312 0xd60788247018e 0x12413786bb0a75 0x5d4182805a81e3)) (q (w 0x16e3ac834d03be 0x1d6402d86b907b1 0x5d41c9838d018e 0xd601a834d03be) (w 0x1f0a02dc0c70cfd 0xd601a80f7818e 0xe4c1c685ed1501 0x42e47287da81f7))) (q (q (w 0x24ac2f68b530a11 0x2624234810b060a 0x3ac123824d079e 0x31c3e587b70a0a) (w 0x20341898393071a 0x3c2075c03500b6 0xe4c1c680fb0772 0x1edc38c824f012a)) (q (w 0x3ac02d8313018e 0xd607080f7006a 0xd43b9809b0f95 0x154c1fc405b81c2) (w 0x18840c888450e32 0x29dc1b686ef04ae 0x14b42ab800f064a 0xe2c3b980e100b6)))))) (q (q (q (q (q (w 0xd606380350b16 0x39415488750e0d 0xc941b687570fba 0x1dcc1c587cb001e) (w 0x16e01a87c9072a 0x1c6450488590351 0x16c1b68a930dd2 0xe543b983250716)) (q (w 0x1eb202dc0350f92 0xf3c4f387cb14ae 0x2a4c196898b075e 0x1dcc02d87c306da) (w 0xd41c587c9072a 0x67c0128b6e806b 0x258444182050492 0x6ac1168a9f04ea))) (q (q (w 0xd6063803480b7 0x20ba04dc3c70021 0x66c24c4035806a 0x31c01a873281cb) (w 0xea41d18010806b 0x8a411885ac81d7 0x3de532865881e3 0x3843ca87c3006a)) (q (w 0x28e406a80fe806b 0xc9427888591412 0x3c11e40d586da 0x42e007823881f7) (w 0x141a08ac00f0599 0x3c158411b801e 0x4c6007832e823b 0x2972099c00f04b9)))) (q (q (q (w 0x3c53c4135801e 0xbe007802e827b 0x2782007c00f0025 0x4e0d589410d3a) (w 0xd208acac10229 0x24ac08f4035818e 0x5208fc3b3142e 0xb741f640159582)) (q (w 0x5161cf82e10287 0xd43c2884b0f95 0x1edc3ac814482ab 0xf7401a878509a6) (w 0x566150886e828b 0x1f2c0ac81550289 0x29dc3d080350f0a 0x1e143e4834b0f5a))) (q (q (w 0x5ec52d4145806a 0x111427c861f11ee 0xf740a187b70eb2 0x56442587cb088a) (w 0xd43c280f30f42 0x1f0c0a2823f0f96 0x51642e86588287 0x5142fc83b70f29)) (q (w 0x5643db87590bda 0x1e143e58a770f42 0x15243ca4155806a 0x11ac0aa8a770f42) (w 0x1e141a587ad0f96 0x1ccc3e187c9006a 0x1f241a587ad1096 0xd43c287cb0f86))))) (q (q (q (q (w 0x566014818082ab 0x50c0aa88070be9 0x12020a1c7c30f96 0xb420aac0d30116) (w 0xebc1ee80ad06a6 0x8b40a287c282db 0x1e14399834b0f92 0xb744e04145806a)) (q (w 0x12141cf416f85c2 0x2dc269816f02e7 0x34c48887c082df 0x29dc3d0816f14f6) (w 0x1f443db87590822 0x1c6405b81450f5a 0xd43c2867f0f86 0x1c640a287ad00b6))) (q (q (w 0x1ccc3e187b70eb2 0x21cc3fd405b8cfe 0x1edc06980910116 0x29dc3d080350f0a) (w 0xec455384690a92 0x1f2428287a1075e 0xd43c287c314ee 0xf5c3e88172828b)) (q (w 0x1edc3ac814515fe 0x51619880350f0a 0x19620b6c26702d9 0x5b40b7c7c3114a) (w 0x1e8401a8785028a 0x13dc529414594ee 0x13ac1d782670a8a 0x1edc3ac8155088a)))) (q (q (q (w 0xaaa0aac0350f0a 0x156408781551716 0x1e840a2850f14ce 0x1f0c3db875914ee) (w 0x134a0a2c0350f0a 0x8fc0a287731166 0x19fc01a878500b6 0x3843ca87330286)) (q (w 0x16e09a8804806b 0x159a09ac397027d 0x1ac0ad413f80a6 0x3843e1406b84de) (w 0x51609781f28287 0xf5a01ac0c70069 0x121443941558d1e 0x6ac05b8b4303de))) (q (q (w 0x3fa0adc3b706fa 0xe5c36d416d8192 0x6fc06180fe82e7 0x269a061c1bf0192) (w 0x3261db850d0a62 0x5de05683af050d 0x1fac06d89290b1d 0x53c129821b0766)) (q (w 0x940ef83130a02 0x6ac0e5808b1106 0x27840b4826a81b7 0x220c0e580250116) (w 0x960ef83130356 0x295a0b4c1631219 0xee429a411f823e 0x16ec2f5417988e2))))))) (q (q (q (q (q (q (w 0x19b43d7418b834a 0x16b4146869e8323 0x6560d5857f05fe 0x73a0cdc5e30e71) (w 0x73a08cc18f0232 0x102202ccafb00b2 0x6b40cec4070d32 0x69607181cb0956)) (q (w 0x4620d4c00503e9 0x72a08cc46b02d2 0x29c3be41bd8a32 0x29c38e41bf8f62) (w 0x21c407f41c18e16 0x1f3405387868387 0x7462f783e6838b 0x75621a8af10f1d))) (q (q (w 0x78c189804b0e19 0x76e54e874083af 0x79639b80a70e49 0x1de40f3c0a70f31) (w 0x21941918aa083d3 0x8a406d41eb9282 0x7ee0d58b7083e3 0x15fc1c781d10151)) (q (w 0x2a60d68b75171a 0x9ba065c0cb1401 0x60c127803f158a 0xfe04580910356) (w 0x7460d5896104b5 0x81e3bf80a70f7d 0x83e39e80a70ec1 0x1c6a10cc56f0f2d)))) (q (q (q (w 0x82439a41418282 0x8c431381bc8437 0x1d0c0b3881a837b 0x8ac02f8aca82cf) (w 0x2861d380a080bf 0x886069803701b1 0x392114c0f50f19 0xc06040e5861e)) (q (w 0x172c11a81ca8467 0x170c43285ed094e 0x122211ac14907fe 0x15211bc96b0956) (w 0x28642b980d90442 0x72c348892a8473 0x8e429a84a709fe 0x8d40be8499046e))) (q (q (w 0x11cc07285490292 0x111c51984948293 0x8ee1d58950846f 0x6fa11ec7890eee) (w 0x634587425381ea 0xc3c042425781b2 0x342042c1a3114a 0x34606980d90442)) (q (w 0x6443cd8af31209 0x1dec06a87688347 0x3762c881a301ba 0x12520d1c4ff1255) (w 0x16cc16286b9125a 0x54c24a425b9702 0xd406e825b0612 0x35448240dd8916))))) (q (q (q (q (w 0x54e07a81910e22 0x1ae429a81a307b1 0x54c5c085490b66 0x344044809501ba) (w 0x2b9c2bb8569010a 0x8a401a848b0212 0x1e94053877a81bb 0xd406e825282a7)) (q (w 0x94c0cc8a0081bb 0x37601a881301ba 0x285c5564199949a 0x1720d1c6ab1076) (w 0x72c1c981a304a2 0x24e432881af011e 0x34c4a282210326 0x1dac04a869d01b2))) (q (q (w 0x4240c8871101aa 0x8a42d18097006a 0x1f1a02ec19901ba 0x25c0ccc783014e) (w 0x37401a805d037e 0x2cf40f781b880bb 0x1db4056806f11a6 0x14d41d7899706d6)) (q (w 0xab427684af062e 0x5d43bf82070356 0x52c21a84370f4e 0x17601a805d0872) (w 0x248204bc0f50e91 0x251420785ed0d72 0x17604b805c81bb 0xd340d1c0f50321)))) (q (q (q (w 0x1daa02ec03500ba 0x6e604480950476 0x63c395822b04e9 0x17407a87af0372) (w 0x38a02ec0350346 0x11ac599802502d2 0x52012c1ab0306 0x9411e855d1116)) (q (w 0x2af41b68331014e 0x62a00ac0350916 0x162422b8653061e 0x51c0a58435086e) (w 0x5624580150586 0x1d0c05e80e703d5 0x2f60ef83130356 0x2f40fd81c701b5))) (q (q (w 0x18b4266810d021e 0x60c0ef831307ba 0xcc439480bd8356 0x194a06dc03503ca) (w 0x270408782910bb6 0x10d421b879d1372 0x36c21982c3057e 0xcc400a87310846)) (q (w 0x1c3c0a481a4802b 0x6c0448a090232 0x11ac1d5884f0d0a 0x5d426b836d064a) (w 0x1c7c526805d002a 0x95a00ac03503ca 0x1bc3168095061e 0x10e421b876d0b12)))))) (q (q (q (q (q (w 0x6ac0cd848b004a 0x17400a8a4d0037 0x692037c03503ca 0xa9206dc46b0232) (w 0x8d42c1840d0076 0x36c05d8309060a 0x1c8a05dc1750232 0x1740cd80bb012a)) (q (w 0x1bc00a8a4d01b7 0x56392803503ca 0x541a684d30411 0x4040ba4015806a) (w 0x9bc11281d080df 0x37c1278acf00be 0x8f2073c1df0626 0x81c0498089012a))) (q (q (w 0x77c0c6831301ce 0x46601a80a7069a 0x224c1ee89bd0055 0x3440608053035e) (w 0x15a42f485970b42 0x8842d885ad0aee 0x1245be80d301b2 0xac044823a8057)) (q (w 0x1bc08c834d0196 0xd402e80150232 0x374042864881a3 0x1aa06ec19b15ce) (w 0x254241406b8d56 0x3741a680cb0056 0xd408c806f01a2 0x70a068c05d002a)))) (q (q (q (w 0xc941b683691412 0x6d402640dd89ae 0xac0d7807904f2 0x3640c980371272) (w 0x3743bb80950fbe 0x1bc068820f0382 0x1741a680a70232 0x39a01bc015006a)) (q (w 0x192a026c07f031a 0x34601a8007010a 0x15c406b806b00a9 0x65c0d089390ace) (w 0x3443c184230ef6 0x32c01580910116 0xd4003873d009a 0x1d9404a802a80d7))) (q (q (w 0x212c070825481a3 0x134c1db86eb02aa 0x1ac0cd80cb01a2 0x17400a8035009a) (w 0xd4026806f006e 0x7ea026c01500ba 0x77c189822b044a 0x7ea035c1ab12c2)) (q (w 0x9bc44181610492 0xc4c049806b04ea 0x1ae0d5896103be 0x192a037c1010efd) (w 0x141426b8093928e 0x1e0c01a80070f12 0x135c3c483ab00b6 0x1bc0358141000e))))) (q (q (q (q (w 0x2c023405b806a 0xdc026805b008f 0x5600a805d006a 0xd8c06286ef01fd) (w 0xdb408b802f1052 0x11ac526402f957a 0x1f6c0b3818301c6 0xbc3b380950356)) (q (w 0x7f41de88c4806f 0x1e40ff404d812a 0x16642ad85df044e 0x13604a804d0b26) (w 0xbcc4bf84d90a75 0x2bd428088cb0496 0x1c84257810d0536 0x9e404781cb067a))) (q (q (w 0xf7404a81af00f2 0x8840c9804d1272 0x13604a80d301b2 0x25401d80391235) (w 0xd3401b804c8073 0xde3c7802f0ece 0xbc01b85e30ecd 0xd340f280350d2a)) (q (w 0x21a01bc0350d2a 0x2e7405f853b0946 0xa92026c24f01be 0x16e0ce8ad708ea) (w 0x406081ef0956 0x16c42f485690006 0x37c02485a90b3e 0x26d4082840a8003)))) (q (q (q (w 0x12ac0d785670076 0x15942c980011126 0x2df402480df0b62 0x16c42f4805a8003) (w 0xfba001c5a90b3e 0x71c2ef889d15d2 0x1d9a01dc3dd0d56 0x183a017c015005e)) (q (w 0xbcc32983bf0bce 0x14ec25184ff080e 0x16e23b82510a6e 0xcf418d83bf0fb1) (w 0x16c401484750c06 0x17c4578013009a 0x25402d80df049e 0x2eec00140138d3a))) (q (q (w 0x4c00083dd0072 0x16c01780950d3a 0x5401b834d01be 0x2c409f400180ba) (w 0xe06980d90442 0x5400086950069 0x1a52000c0150e82 0x54000803503ce)) (q (w 0x22401280ba8003 0x1d742118af30e62 0x1c6a009c34d0f76 0x1e8c05e801581aa) (w 0xd3402e87bb0026 0x52009c0010eea 0x17400987bb00d6 0x3a2009c0010eea)))))))) (q (q (q (q (q (w 0x1d7437581551096 0x4c3c383b70f76 0x36a009c05d0002 0xcc402e80fd0036) (w 0x5600080e90026 0x5403580cb0055 0x3f404a80010f76 0x43cb805d0026)) (q (w 0x5600087348027 0x1eec50387510cb5 0x33a00dcb7d0092 0x1ac00d8025836a) (w 0xc2d8401b8f76 0x108c3d1865b036a 0x1245be801b0f8a 0xd43dd875d038a))) (q (q (w 0x16c458780ae8007 0x159c137885d0b3e 0xf740cb803b0342 0x1ac269875d019e) (w 0x6e04580910f76 0xae115819f04e9 0x6e01580250035 0x188c094847b03d9)) (q (w 0x6d44de81a10b3e 0x108c3d183dd032e 0x1ac001801b0f8a 0x7143dd875d002a) (w 0xd402e80010026 0x2262000c0010f2e 0x1f4c432817f00fa 0x161c11940039046)))) (q (q (q (w 0x286411c822101a6 0x11cc2bd881901ca 0xa4c27c80030a26 0x26a009c1750c82) (w 0xa4c0d84015879a 0x78c04b804a8037 0x94c012c0011026 0x2c3bb402b806a)) (q (w 0x22c03283f0805f 0x2d6c55d818d0492 0xc40f18a9f045a 0x2d44238650806f) (w 0x1d2403280990376 0xc4116827503c6 0xac40980f5006e 0x34a012c001004a))) (q (q (w 0x47c526402b9252 0x77c18985b30b62 0x7c41dd81ab0306 0xde01a81e503c6) (w 0x293401b886d0025 0x2fc2009c001004a 0x2dd4289840d0082 0x11142cc85610226)) (q (w 0x15ec1f08a171432 0x28f447588e710da 0x22c52684f908d6 0xdc0ba80130122) (w 0xd40f28001004a 0x66c06a873c8027 0xde0f181d70096 0xf7422289bd0151))))) (q (q (q (q (w 0x22c1cb80f302a6 0x83c149857f171a 0x5f401b8a07006a 0x78c13a803100d6) (w 0x4c11688b3153e 0x21da009c0250002 0x158416380f1071e 0x56c00d80911222)) (q (w 0x12c1be87d308b2 0x2ddc0ea8157076e 0x6e27c8215153a 0x182412c85610ba1) (w 0x1f8a01bc439029a 0x6541da83970d36 0x2cb455d8037097e 0x6ac0f7848504c2))) (q (q (w 0x2dc4698125024e 0x5ec28a40378036 0x11bc1a9840907ae 0x8c425585b315ae) (w 0x2e2c01081cf039a 0x34c06c82210b4e 0x121a010c2930556 0xdc0104039872e)) (q (w 0x8600080250026 0x35c15184a90861 0xaac5c589110f6a 0x4010808b0122) (w 0x5da010c0250026 0x2a8c203840b04ce 0xc4c13f8761048a 0x4c00d802104f6)))) (q (q (q (w 0xf62010c001004a 0x35a01bc3b50406 0x1ed45c584a90862 0xe3c01c88731222) (w 0xdc0458091072e 0x78c0108a4c806f 0x78c01b40218002 0x9f413f84ae806f)) (q (w 0xa4c2bf84fd006e 0x1ac0be8a07035a 0x2a7c0f182750062 0x4c00d8021045a) (w 0x1c9c009c001004a 0x87c22889c08037 0x23ec0308c1c8043 0x1e2c14085ff088a))) (q (q (w 0x8a403b874101e6 0x8b401a848b03c6 0x4009801b0506 0x35401f870c804b) (w 0x1de40f487670452 0xd404a878f0e82 0xc6012801b0026 0x73c1f5818900b1)) (q (w 0x6f40ba81c91246 0xde11687db054e 0x1d9c10280d50e19 0x6c00980370ef2) (w 0x7a401880250002 0x601a8013004a 0x13809e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,434201),(1,2576175538829649039652378204651564),(2,12282355879),(3,139102516093015),(4,1148522920622260345),(5,17114497145),(7,57733181584621353059934344),(8,14631420108),(9,917557),(10,14967038156),(11,17614238560736589261707130940143378449),(12,118209782014004),(14,123617277219031558218162193),(15,1677901829),(16,563017030543646797),(21,14647012062339038085124),(22,139649050722388),(23,116556689252436),(25,1148544910922014898),(26,983093),(28,123315045764145496264917058),(30,55529901105197),(33,860288142531305496),(35,1139528367697019001),(39,917528),(43,314474552821496182661750202385),(49,572019281995743270),(51,2535556246633323120351241421660181),(52,119989651124392437494104068),(54,508967237542486040),(56,3099219650765100589062),(57,12416639028),(58,68727060832333),(59,8120885333),(61,1116993323036344440),(63,4685909891719199383577),(64,4362584109),(65,15503646887),(66,572019281593114641),(73,626473226745103273841811701825),(78,311992928795593608199726792726),(79,10000425012),(80,139103053717710),(81,117107988783156),(82,10000310324),(83,17114521721),(85,117107988668468),(92,14647106643980540108804),(97,1148519072331235448),(99,249),(100,38387195238940656766492694),(106,14430150839),(111,69826169716801),(112,241),(117,14832804046),(118,11074052148),(119,11611185204),(120,14610384314609596538926),(121,229),(122,231),(123,1116958685869645916),(124,21104030011616605038868587772683673625),(125,16980091054),(127,9798992004),(128,68177841971287),(129,139100503253044),(131,391859351230799897),(132,314473343895699096476005621785),(133,12685000756),(136,1315079681447600132),(138,972895730904744068),(141,1148557009375387700),(142,959367887646474292),(144,32039928803547739469324308),(148,1324087980348203014),(149,1324114368627269638),(150,32038969482773467121262614),(151,12282290311),(152,9408979020803647176756),(153,12819292332),(154,563005485268705340),(155,970583076095590593494317121582),(156,104465954168967),(157,118211795263540),(158,1153061708514320556),(160,963870384137904182),(161,16643981424),(162,855785096552300679),(167,69825297080375),(168,9002857885867223318580),(169,1026889992394014806),(170,307041169856085833996399394882),(172,32039855012066195602448421),(174,100615448461398),(175,4575346525265165926444),(178,990910679573217332),(181,4685981957011966451797),(182,100615448576132),(183,1117024657037074526),(184,9002839868169239298100),(185,2535563673064669874981211199619116),(186,7181353014),(188,572024230469443663),(192,32039855012066195602448388),(194,101166680678452),(195,21104030036372685446302625030476374070),(200,1035945570361876582),(203,56631627030535),(204,1080933187922559062),(212,9076653869361651925167),(218,56631627358255),(219,12282388532),(224,819724409534857270),(226,1134976383652405334),(233,846777896022474804),(234,69827377848407),(236,7859159749997756579892),(237,8523538499),(238,16443416628),(244,69277353508950),(249,855785096552431766),(256,16980090932),(259,69277353599062),(261,32040260898990309553414164),(262,134698496884788),(264,33539064520726),(267,959370087072161844),(268,68177841881175),(269,963838498099068992),(270,11953954086056383250441),(271,68727664648261),(283,508967237811191885),(285,139102651064468),(287,16643981414),(288,1139511873076502580),(289,14429610036),(297,69277353558102),(298,1139542655241158743),(305,558512880086581272),(308,77078356169944826303676468),(310,8523224524999086555223),(321,917600),(325,37936842579973),(330,47834259382294),(331,14942245541958624911366),(332,1148557009375043636),(338,1468220762757849094),(341,123315045795675641727344706),(348,1026922426577371188),(355,15053020595190753755202),(364,1139536064412590180),(380,120960709206068),(384,508963389251969103),(393,1491011),(405,35737819275286),(419,1148557009375371469),(435,139100570148916),(442,62126769496111),(461,1416267480067650652310865052586768851905495086),(488,20771479608897131142536884538616987654),(507,8855464044819665879064),(519,62128917225549),(520,463918594066161671),(521,20771337609743961784390301034488209425),(542,572019281995743291),(544,1783494178090000430),(556,563017030140936269),(557,1080932088410931287),(560,15089999660526313381934),(562,572024230469533743),(563,4612194981816908029997),(572,76473708774696121550995644),(574,68723839295543),(575,140202162692303),(577,14227996756),(578,53332421566486),(604,138552828133500),(608,69825095983126),(611,68723839180817),(617,8322211925),(622,14362214486),(627,55617339782623201728381015),(641,9371914363979785339006),(644,14905478176593689411639),(672,454917442796625937),(682,15089819494548301324294),(687,1769950938648330244),(688,1787965337157812228),(689,391843405828792327),(690,1751958533056086060),(697,3252489),(698,68726725288027),(700,3350793),(704,25389877416323669033009156),(710,1135007721545826428),(720,3252519),(723,3350823),(724,1769972931565568044),(726,1783483730447679532),(736,14499618272979467206722),(738,32038895677780574549164076),(743,563012082741321796),(751,3318085),(758,14942340130748496445506),(760,14610298737421724516418),(761,38387305766268418042265644),(765,15089819494550314622984),(767,508963389520404559),(771,38387564200849228427698231),(791,1139547059529613432),(797,69825498677335),(803,100615448461408),(809,12027772588649064611918),(838,9150652479649906171969),(842,139102583201888),(854,47832446869511),(856,1040432681274720431),(862,68726255427661),(888,9002857885867223064628),(892,17614238573116594006839822205619388460),(906,68725986926609),(929,32989040254996),(936,62126769553425),(1000,463924093772226582),(1001,69827377741886),(1011,906210194052786850746367066150),(1016,508963389318815791),(1017,828762948495523990),(1024,819224),(1027,572025879736918108),(1044,122060287959175),(1046,572025878461554743),(1047,983136),(1048,14905446628856175190060),(1053,262470492037476332793191841836),(1059,13745371881479),(1067,69823350890544),(1068,14295687315),(1084,4686036006804967399511),(1089,32989040255012),(1105,563017031214440493),(1106,62128917299217),(1119,9408947493954839863391),(1140,311992929939422362203222278210),(1143,60480052568102),(1148,1842028328526471187),(1149,563017031214735420),(1165,56631627399206),(1172,14647012062339038109700),(1173,123314603042287727034376258),(1184,34088551653395),(1186,69825498669141),(1191,37480611392548597437677612),(1195,454916894853079117),(1197,123314344747336099095494722),(1199,69822679752751),(1202,130299712094288),(1209,563012082607079492),(1210,138553766846531),(1211,68725986992208),(1213,572025879736918076),(1226,277330608654923736974124138512),(1238,68725651284013),(1244,59380540940324),(1246,56631426293839),(1248,59380540940356),(1250,168797668150216573936684183442075429158916),(1261,69827176439887),(1263,69827377504315),(1266,33539064520742),(1285,3099395315889713774598),(1287,1139547059999326328),(1291,122408425186410819356295234),(1292,119688342092277903713206338),(1293,12913288357382778961998),(1300,53332018831377),(1302,55617340012335922936791142),(1318,917568),(1319,454914145603756037),(1336,8523251547150365376678),(1342,68725987041367),(1351,572019279445549073),(1365,1139548160517644476),(1366,53332622827537),(1369,62127776047141),(1372,4686035998007800373303),(1374,139102651064525),(1382,571992890495352854),(1394,391858251249393671),(1423,572024230469533775),(1433,69826370822199),(1447,55531914371117),(1457,69827377856572),(1458,4686036006804967137335),(1482,563012080190865453),(1489,69823350931511),(1504,68726725025851),(1506,7181320242)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3d433b846b00d9 0x19c405386830cd2 0x43398013006a 0x6e00086728027) (w 0x60457280710529 0xfdc01384a5072e 0x1d0c44188fb0a3e 0x19f422285750cf2)) (q (w 0x22fa012c0010cea 0x8dc10f83d508d2 0x43c0c083970612 0x11142e783ef0aea) (w 0xd4021867907ba 0xc0440084eb0002 0x19dc43c868300ee 0x19f400d803501ea))) (q (q (w 0x9e000801301c2 0x8b407880b90139 0x173c01287f10516 0x19ac1f183dd08ce) (w 0xd443c80770cf2 0x20040d580010cfa 0x19dc00d80270cce 0x4070801301ea)) (q (w 0x9626982628037 0xd400080130036 0x4e07087168003 0x6e00082011555) (w 0x2e8c084843d129d 0x19a2013c001049e 0x32407c40319572 0xd605b81df0626)))) (q (q (q (w 0xaac2f684610a11 0x6cc1908bc5052a 0x35c00f85630b02 0xc4c069837500ea) (w 0x405b848503be 0xd60ea8034806f 0x594121811501d5 0x69a01dc001064a)) (q (w 0x17ec095805308d6 0x256c2d085610b72 0x27944ed8a19142e 0x253c109814f1666) (w 0x40b183950726 0x24ac2dc81a6807f 0x48400b8555052e 0xfc1eb83db0772))) (q (q (w 0x25044af81630166 0x215c4a2812d04de 0x54200bc24f01be 0x40b8403f8002) (w 0x12600081848083 0x28a025c00103a5 0x4055404d8002 0x16e000811080b3)) (q (w 0x6da02ec00103b9 0x4100405f8002 0x196000820c80c3 0x42a035c0010481) (w 0x4121406d8002 0x1c6000826880df 0x46a03cc0010531 0x42c0407d8002))))) (q (q (q (q (w 0x22e000811c810f 0x1bc2047c0010571 0x417c40918002 0x25e000813a812b) (w 0x171204cc0010261 0x41b3409b8002 0x28e00085f2813b 0x27a054c001042d)) (q (w 0x4052409f8002 0x2ae00080ec814b 0x3ba039c00100e5 0x408140af8002) (w 0x2ce00081d88163 0x3fa000c0010031 0xbc3b94019814a 0x2960f48794805f))) (q (q (w 0x25c1b6882901fd 0x25c1b6803a816b 0x25e26e84830077 0x2af402680150169) (w 0xec3b340158476 0x24407f40b58ef2 0x3fa048c05d0152 0x102026c04d00b2)) (q (w 0x2e602e80590156 0x1409780fb0121 0x17c058813303e6 0x2f04001409180e6) (w 0x422001c445172a 0x2041ba802716ca 0x1dcc384824f0cde 0x9e04b803b0eda)))) (q (q (q (w 0x1c2c12787510c95 0x9e05a8097004e 0x9c391803b0e49 0x1daa040c0d5004f) (w 0x91c091808300c6 0x1cc06681f703f2 0x17c04b84f10102 0x9440b94063804e)) (q (w 0x201c45189df02f2 0x2443c384f90006 0x1de403980b902ba 0x1c943b2873d0ef6) (w 0x77c02f817500c6 0xe0798097004e 0x13c12787510c71 0xe4c4ab40278cce))) (q (q (w 0xc4c00b801280c7 0x2061dc8aac8027 0xc01380130505 0x5c04286428027) (w 0x2a3c32640858626 0x9c00980850e1a 0x9e33480138006 0x14402989c50055)) (q (w 0x2044ad85f10bf6 0xe541c9838d0c8a 0x1c9a015c72d0e4e 0x211c2b0405187ae) (w 0x19145148a191252 0x1ca4527820b011a 0x1cb4393802b00a2 0x4c381802701e6)))))) (q (q (q (q (q (w 0x4ca009c0030626 0x1bc0fb80ff0092 0x1cc278805f019a 0x4e00980018002) (w 0x9e04e806b01fd 0x1cf400b80130ce1 0x4c39280030ef2 0x4cc0ae8144802f)) (q (w 0x1cc058806b004e 0x276c02b89948057 0xe5435e880712ee 0x251401584b909f2) (w 0x1dfc3bc80170e16 0x4c392873d0ef6 0xe07980030662 0x3fc02c80ab0095))) (q (q (w 0x27c00c40138152 0x6607a8710802f 0x3cc394882d0f45 0xe06380028057) (w 0x1cc412a8ab90d01 0x12600180e10f86 0x134c1a6807f0435 0x14e03f873280a3)) (q (w 0x124029803500a1 0x143f940358006 0x146045804980e6 0x17c00380b90b1a) (w 0x1cc09c405380e6 0x12e40588133004e 0x9e039834d00a6 0x502029c26d0321)))) (q (q (q (w 0x4a013c34d004e 0x1cc002812f01f6 0xd34048862e8027 0x17c05c807b0006) (w 0xc1a6862f00e6 0x4cc53840598e32 0x1643e4406b8f5a 0x9e0018035004e)) (q (w 0xf6402b838f1329 0x76c0ea89db0c76 0x13e400183b708b2 0x9e0638027149a) (w 0xd639980070e69 0x1c6202bc0250cfd 0x116c3e140598282 0xd4303823e80df))) (q (q (w 0xc3408007004e 0x1fe03f800280f7 0x1ee001803500f6 0x1c8c3b9807f0049) (w 0x9600184d300f6 0x3cc3d082d90f45 0x14e273805280f7 0x1fe039834d0f92)) (q (w 0x1ac03983b709cd 0x1fc00380130162 0x17c01383b700e6 0xc1a6802500b2) (w 0xd3403980528027 0x9402c80130ee6 0xc1db834d09a6 0x2d3c0514013804e))))) (q (q (q (q (w 0x1f4c1ab8b630952 0x2dc394872d088a 0xc1db80311572 0x960798013004e) (w 0x2c7c4bd8575030d 0x22c358879a8063 0x1c3c047805f09ce 0xc2029c0f3076e)) (q (w 0x13e428783b712ea 0x14c018c0f3088a 0x4c0138003004a 0x14e55c8722804b) (w 0xedc029816b0055 0x1dc3b4402b8a1e 0xac01880f30f42 0x9c0018013004a))) (q (q (w 0x8644174013818e 0x142012c0130006 0x17c03980b90c8e 0x4c14140278026) (w 0x12ac566809a8057 0xe6c10f8973007a 0x19cc05b84c10422 0x2c7c3c787410662)) (q (w 0xc222846512f6 0x13e4009878b0056 0x1c32012c0f3004a 0x960098025004e) (w 0x943b38077105d 0x122001c0130006 0x2e4045885902da 0x19da009c07300be)))) (q (q (q (w 0x164c02d402581ea 0xdc3c540278aca 0x1ec40080e10f3e 0x54c00580a70662) (w 0x3cc3d0870f0f4a 0x29c341402b8006 0x1f9c47740318ce2 0xc01840378006)) (q (w 0x15c01ec67f0063 0x441e480988093 0x153c03c813d0142 0x24c0cc4011868e) (w 0x1e24282805d0022 0x71400180150d2a 0x15040af40158006 0x6cc190865b095e))) (q (q (w 0x34c1988155010e 0x26f409680b7003e 0x1c1ee8485036a 0x1e5c05b84110202) (w 0x541a68059000e 0x56024802b0626 0x157a028c003026d 0xe341058a4f011a)) (q (w 0x229432e40538b82 0x124413940578006 0x286c25783db03c2 0x15c1e1838106fe) (w 0x14432982a51236 0x26f402985e50c1a 0x29403181b5032e 0x1c7401583dd0626))))))) (q (q (q (q (q (q (w 0x134c02480030f7e 0xc00a800b005e 0x1e1403887c8802b 0x12600180150f96) (w 0xc3e5807d02dd 0x23a41c680f680a7 0x1f0c3db840f00a6 0xc3c287cb00fa)) (q (w 0x124052802f0626 0x12600180150f92 0xc14507896508f1 0x19402482eb08da) (w 0x1f2c03e87c3014a 0x543e480610f0a 0x443e540498006 0x46001834d0c5e))) (q (q (w 0x1f2c282868d0035 0x44037834d0c5e 0xc00a80490f92 0x192a008c0150f2a) (w 0x81c02885a9098e 0x60200ac0030076 0x1d42ba8a0b0046 0xcc400a844512e6)) (q (w 0x26f40cb81b5040e 0x82a00ac00307ba 0xba00dc39500ce 0xc4c23e801b002a) (w 0xf410381c10022 0xc0f480030056 0x11fc0758094802b 0x6e00187cb0f0a)))) (q (q (q (w 0xe5407b80150285 0x4400a801b005e 0x5600180a50006 0xe3c01c801d1075) (w 0xf5c4d686f88037 0x6d44de87150036 0x2aca00dc3dd08fa 0xa40c080270612)) (q (w 0x15d45e08679003b 0x17fc4b989b90fe2 0x1dc1ee804f088a 0x5401580110ce6) (w 0xe422040238cce 0x6c02a85790ae6 0x21c0d98321178a 0x34c0da80d7003e))) (q (q (w 0x2dc03b83dd137a 0x177c10e401b8822 0x35c00f8831004e 0x131c23e8107036a) (w 0x1dc05b878f0c9a 0xda00dc3130036 0x17b42d386290252 0x190c38a8a7d058e)) (q (w 0x562013c7130626 0x25cc4dc80750aea 0x26f403b8027088a 0x1c4c0da819707ba) (w 0x8c00d870d0036 0x6e00a802b0022 0x1c5441d40238cfe 0x20ea013c24d045e))))) (q (q (q (q (w 0x9340138135098e 0x196405b84130fa2 0xc4c3ca8a7d08fa 0x8c3db80110056) (w 0x4600a801b0e32 0xc41a68007008d 0x22a003c0030d02 0x1a0c27581f5000a)) (q (w 0xc02f80730086 0x17c13281a8800b 0x4200ac4eb00e6 0x43c440138026) (w 0x4c017800b00ee 0x22a000c0030022 0x4e00a807300be 0x5e00b806d0095))) (q (q (w 0x43e580730185 0x5a00dc0030022 0x5400d800d0156 0x4400087cb00e6) (w 0x3d43d840018006 0x16b2006c0030002 0x40124011898e 0xc0008252802b)) (q (w 0x1a40088650802f 0x11f4195801f0d5a 0x29c0c887a701ae 0x6418980f5016e) (w 0x5400680170002 0x34000823e801b 0x1ec4002800a801b 0x10c53840058006)))) (q (q (q (w 0x17c00380050106 0x4c005400580e6 0x12a003c0030f62 0x9bc05580890446) (w 0x1cc3c4850301a6 0x2ca008c003015a 0xbc01680890446 0x4403b80d304de)) (q (w 0x28b45388247015a 0x1c039805f0106 0xc0068001000a 0x3c022804c800b) (w 0x174057803f0082 0x29c4002800b0012 0x40038083145a 0xc006807300be))) (q (q (w 0x1f2c01987ac800b 0x3402f8073000a 0x606380030002 0x26e2002c0030e6e) (w 0x11142e785ff02b2 0x260008a4c800f 0x26e401084fd0039 0x1fc42ff80071382)) (q (w 0x1e222857507ba 0x211c15588f907a1 0x19a405b80070c8a 0x1c0c394872d006a) (w 0xc4c01780010e4a 0x3cc00280a70012 0x439940078006 0x1c9a003c0070013)))))) (w 0xbc00980070002 0x22000c003000a 0x400283310016 0x18e)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h20 h28 h44 h58 h59 h64 h78 h79 h80 h100 h116 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u76 := (R u80 (R u79 (R u78 Z804 78) 79) 80)
  have u72 := (R u80 (R u79 (R u78 Z805 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1424,Z2607,Z3703⟩,⟨(R u65 Z441 65),(R u101 (R u65 Z1692 65) 101),Z2840,(R Z3938 u76 76)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2009,(R u57 Z3118 57),Z4049⟩,⟨(R u21 Z1140 21),(R u37 Z2290 37),Z3417,Z4128⟩⟩,⟨⟨(R u1 Z38 1),Z1496,(R u116 (R u100 Z2683 100) 116),Z3817⟩,⟨(R u78 Z492 78),Z1782,Z2909,Z3998⟩,⟨Z932,(R u57 Z2080 57),Z3205,(R Z4066 u96 96)⟩,⟨Z1198,Z2361,Z3501,Z4145⟩⟩,⟨⟨(R u1 Z103 1),Z1544,(R u101 (R u85 Z2746 85) 101),(R Z3901 u72 72)⟩,⟨(R Z538 u15 15),(R u37 Z1879 37),(R u121 Z2939 121),Z4015⟩,⟨Z1036,Z2164,Z3258,(R Z4085 u112 112)⟩,⟨Z1288,(R Z2406 u15 15),Z3559,Z4161⟩⟩,⟨⟨Z306,(R u79 Z1595 79),Z2796,(R Z3921 u76 76)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1913 37),(R u121 Z3026 121),(R Z4032 u20 20)⟩,⟨(R u21 Z1077 21),Z2217,Z3321,Z4101⟩,⟨Z1352,Z2537,Z3641,Z1352⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z1443 u76 76) u96 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3749⟩,⟨Z459,Z1712,Z2855,Z3983⟩,⟨(R u85 (R u65 Z875 65) 85),Z2025,(R u121 Z3138 121),Z4054⟩,⟨(R u21 Z1144 21),Z2325,Z3427,Z4132⟩⟩,⟨⟨(R u1 Z45 1),Z1507,(R u116 (R u100 Z2689 100) 116),Z3824⟩,⟨(R u78 Z504 78),(R u100 Z1796 100),(R u57 Z2926 57),Z4002⟩,⟨(R Z957 u20 20),(R u121 Z2100 121),Z3209,(R Z4071 u96 96)⟩,⟨Z1235,(R u78 Z2373 78),Z3517,Z4149⟩⟩,⟨⟨(R u65 Z129 65),Z1554,Z2766,(R Z3907 u72 72)⟩,⟨(R u79 Z555 79),(R u101 Z1889 101),(R u121 Z2943 121),(R (R Z4019 u20 20) u96 96)⟩,⟨(R u21 Z1050 21),Z2168,Z3262,Z4089⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2424 79),Z3602,Z4165⟩⟩,⟨⟨Z372,(R u79 Z1599 79),Z2806,(R (R Z3925 u76 76) u96 96)⟩,⟨(R u80 (R u78 Z699 78) 80),Z1957,(R u121 Z3037 121),Z4036⟩,⟨(R u21 Z1083 21),Z2221,Z3326,Z4116⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2551,Z3649,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1452 21),Z2639,Z3754⟩,⟨Z473,(R Z1734 u36 36),Z2869,(R Z3987 u96 96)⟩,⟨(R Z904 u20 20),(R Z2033 u36 36),Z3166,Z4058⟩,⟨(R u85 Z1168 85),Z2335,Z3449,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z71 65),Z1518,Z2700,Z3868⟩,⟨Z516,Z1809,(R u121 Z2930 121),Z4006⟩,⟨Z971,Z2117,Z3227,(R Z4075 u96 96)⟩,⟨(R u57 Z1248 57),Z2383,Z3524,Z4153⟩⟩,⟨⟨Z146,Z1562,Z2770,(R Z3911 u72 72)⟩,⟨Z567,(R u101 Z1898 101),(R u121 Z2975 121),(R Z4024 u20 20)⟩,⟨(R u85 Z1060 85),Z2185,Z3295,Z4093⟩,⟨Z1331,(R u79 Z2428 79),Z3609,Z1331⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z1630 u16 16) u64 64) u160 160),Z2814,(R Z3930 u76 76)⟩,⟨(R u80 (R u79 Z754 79) 80),(R u37 Z1961 37),(R u121 Z3041 121),(R Z4041 u112 112)⟩,⟨(R u85 Z1107 85),(R u100 Z2257 100),Z3352,Z4120⟩,⟨Z1384,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3665,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1462 21),(R u116 Z2677 116),Z3774⟩,⟨(R Z480 u14 14),(R u100 Z1752 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z3992⟩,⟨Z924,(R u57 Z2067 57),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4062⟩,⟨Z1191,Z2346,Z3495,(R Z4140 u112 112)⟩⟩,⟨⟨(R u1 Z91 1),(R u78 Z1532 78),(R u37 (R u21 Z2720 21) 37),(R (R Z3895 u72 72) u76 76)⟩,⟨Z528,(R u100 Z1866 100),(R u121 Z2934 121),Z4010⟩,⟨Z985,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4081⟩,⟨(R u121 Z1268 121),Z2390,Z3550,Z4157⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z1577 u15 15),Z2778,(R Z3915 u72 72)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u37 Z1907 37),(R u121 Z2979 121),(R Z4028 u20 20)⟩,⟨(R u85 Z1066 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3316 u96 96) u112 112),Z4097⟩,⟨Z1338,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3613,Z1338⟩⟩,⟨⟨(R u1 Z421 1),(R u37 (R u1 Z1666 1) 37),Z2829,(R Z3934 u76 76)⟩,⟨Z830,(R u101 Z1995 101),(R u57 Z3106 57),Z4045⟩,⟨Z1129,(R u37 Z2278 37),Z3359,(R Z4124 u112 112)⟩,⟨Z1391,Z2586,Z3689,Z1391⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1429,Z2610,Z3706⟩,⟨(R u65 Z443 65),(R u101 (R u65 Z1698 65) 101),Z2841,(R Z3939 u76 76)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2011,Z3129,(R Z4050 u96 96)⟩,⟨(R u21 Z1141 21),(R u101 Z2304 101),Z3418,Z4129⟩⟩,⟨⟨(R u1 Z39 1),Z1500,(R u116 (R u100 Z2685 100) 116),Z3820⟩,⟨Z495,Z1785,(R u57 Z2923 57),(R Z3999 u112 112)⟩,⟨Z936,Z2086,Z3206,(R Z4068 u96 96)⟩,⟨Z1202,(R u78 Z2362 78),Z3503,Z4146⟩⟩,⟨⟨(R u1 Z104 1),(R u78 Z1545 78),Z2753,(R Z3902 u72 72)⟩,⟨(R u79 Z550 79),(R u37 Z1880 37),(R u121 Z2940 121),Z4016⟩,⟨(R u21 Z1044 21),Z2165,Z3259,(R Z4086 u112 112)⟩,⟨Z1293,(R Z2408 u15 15),Z3560,Z4162⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u79 Z1596 79),Z2797,(R (R Z3922 u20 20) u76 76)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1936 101),(R u121 Z3028 121),(R Z4033 u20 20)⟩,⟨(R u21 Z1078 21),Z2218,Z3322,Z4102⟩,⟨Z1355,Z2541,Z3642,Z1355⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1445 u76 76) u96 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3750⟩,⟨Z462,Z1729,Z2859,Z3984⟩,⟨Z883,Z2026,(R u121 Z3143 121),Z4055⟩,⟨(R Z1154 u151 151),Z2329,Z3428,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z67 65),Z1511,(R u116 (R u100 Z2690 100) 116),Z3825⟩,⟨Z505,(R u100 Z1797 100),(R u57 Z2927 57),Z4003⟩,⟨(R Z959 u20 20),(R u121 Z2102 121),Z3210,(R Z4072 u96 96)⟩,⟨(R u57 Z1239 57),(R u78 Z2374 78),Z3519,Z4150⟩⟩,⟨⟨(R u65 Z130 65),Z1557,Z2767,(R Z3908 u72 72)⟩,⟨(R u79 Z556 79),(R u101 Z1890 101),(R u121 Z2944 121),(R Z4020 u20 20)⟩,⟨(R u21 Z1052 21),Z2169,Z3263,Z4090⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2425,Z3603,Z4166⟩⟩,⟨⟨(R (R Z374 u16 16) u136 136),Z1608,Z2811,(R Z3926 u76 76)⟩,⟨(R u80 (R u78 Z701 78) 80),Z1958,(R u121 Z3038 121),Z4037⟩,⟨(R u21 Z1084 21),Z2222,Z3327,Z4117⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2560,Z3651,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1456 21),Z2646,Z3755⟩,⟨Z474,(R Z1735 u36 36),Z2875,(R Z3988 u96 96)⟩,⟨(R Z906 u20 20),(R Z2034 u36 36),Z3167,Z4059⟩,⟨(R u85 Z1170 85),Z2340,Z3488,(R Z4137 u112 112)⟩⟩,⟨⟨Z87,(R Z1521 u14 14),(R u37 (R u21 Z2710 21) 37),Z3870⟩,⟨Z520,Z1811,(R u121 Z2931 121),Z4007⟩,⟨Z979,Z2122,Z3231,(R Z4076 u96 96)⟩,⟨(R u57 Z1251 57),Z2385,Z3525,Z4154⟩⟩,⟨⟨Z152,Z1566,Z2771,(R Z3912 u72 72)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u101 (R Z1904 u69 69) 101),(R u121 Z2976 121),(R (R Z4025 u20 20) u112 112)⟩,⟨(R u85 Z1061 85),Z2188,Z3301,Z4094⟩,⟨Z1335,Z2437,Z3610,Z1335⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2815,(R (R Z3931 u76 76) u112 112)⟩,⟨(R u80 (R u79 Z756 79) 80),(R u37 Z1969 37),Z3052,Z4042⟩,⟨(R u85 Z1108 85),(R u100 Z2263 100),Z3353,Z4121⟩,⟨Z1388,(R (R Z2566 u58 58) u178 178),Z3666,Z1388⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1470 u157 157),(R u116 (R u100 Z2679 100) 116),Z3810⟩,⟨(R Z481 u14 14),(R u100 Z1753 100),(R (R (R Z2885 u52 52) u64 64) u184 184),Z3995⟩,⟨Z926,(R u57 Z2070 57),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4063⟩,⟨Z1192,(R Z2351 u14 14),Z3496,Z4141⟩⟩,⟨⟨(R u1 Z92 1),Z1533,(R u101 (R u85 Z2736 85) 101),(R Z3898 u72 72)⟩,⟨Z532,(R u37 Z1873 37),(R u121 Z2935 121),Z4012⟩,⟨(R u116 Z1019 116),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4082⟩,⟨(R u121 Z1271 121),Z2394,Z3551,Z4158⟩⟩,⟨⟨(R u78 Z290 78),(R Z1579 u15 15),Z2790,(R Z3916 u72 72)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1908 37),(R u121 Z2980 121),(R Z4029 u20 20)⟩,⟨(R u85 Z1073 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3317,Z4098⟩,⟨Z1339,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3632,Z1339⟩⟩,⟨⟨(R Z429 u137 137),(R u37 (R u1 Z1672 1) 37),Z2830,(R Z3935 u76 76)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1996 101),(R u57 Z3111 57),Z4046⟩,⟨(R u21 Z1130 21),(R u37 Z2281 37),Z3372,Z4125⟩,⟨Z1392,Z2592,Z3691,Z1392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1435,Z2613,Z3742⟩,⟨(R u65 Z446 65),(R u101 (R u65 Z1703 65) 101),Z2850,(R Z3981 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2019,(R u121 Z3132 121),Z4051⟩,⟨(R u21 Z1142 21),(R u101 Z2310 101),Z3424,Z4130⟩⟩,⟨⟨(R u1 Z43 1),Z1501,(R u116 Z2686 116),Z3822⟩,⟨(R u78 Z502 78),(R Z1787 u36 36),(R u57 Z2924 57),(R Z4000 u112 112)⟩,⟨Z954,(R u121 Z2093 121),Z3207,(R Z4069 u96 96)⟩,⟨(R Z1203 u20 20),(R u78 Z2365 78),Z3505,Z4147⟩⟩,⟨⟨(R u65 Z116 65),(R u78 Z1546 78),Z2764,(R (R Z3903 u72 72) u96 96)⟩,⟨(R u79 Z551 79),(R u37 Z1885 37),(R u121 Z2941 121),(R Z4017 u20 20)⟩,⟨(R u21 Z1046 21),Z2166,Z3260,Z4087⟩,⟨Z1296,Z2420,Z3598,Z4163⟩⟩,⟨⟨(R u79 Z344 79),Z1597,Z2802,(R Z3923 u76 76)⟩,⟨(R u78 Z651 78),(R u101 Z1937 101),(R u121 Z3029 121),Z4034⟩,⟨(R u21 Z1080 21),Z2219,Z3323,Z4114⟩,⟨Z1358,Z2547,Z3644,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1446 u76 76) u96 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3752⟩,⟨Z463,Z1731,Z2862,Z3985⟩,⟨Z901,Z2027,(R u121 Z3144 121),(R Z4056 u112 112)⟩,⟨(R u85 Z1157 85),Z2330,Z3430,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z69 65),Z1513,(R u116 (R u100 Z2692 100) 116),Z3854⟩,⟨Z512,(R u100 Z1799 100),(R u57 Z2928 57),Z4004⟩,⟨Z967,(R u121 Z2106 121),Z3211,(R Z4073 u96 96)⟩,⟨(R u57 Z1242 57),(R u78 Z2375 78),Z3521,Z4151⟩⟩,⟨⟨Z139,Z1558,Z2768,(R (R Z3909 u72 72) u112 112)⟩,⟨(R u79 Z557 79),(R u101 Z1894 101),(R u121 Z2945 121),(R Z4021 u20 20)⟩,⟨(R u21 Z1057 21),Z2170,Z3291,Z4091⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2426 79),Z3604,Z4167⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2812,(R Z3927 u76 76)⟩,⟨(R u78 Z722 78),(R u37 Z1959 37),(R u121 Z3039 121),Z4039⟩,⟨(R u21 Z1085 21),(R u100 Z2251 100),Z3328,Z4118⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3661,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1458 21),(R u116 Z2674 116),Z3756⟩,⟨Z475,(R u100 Z1749 100),(R (R (R Z2880 u52 52) u64 64) u184 184),Z3989⟩,⟨Z920,(R u100 Z2049 100),Z3178,Z4060⟩,⟨(R u85 Z1171 85),Z2341,Z3489,(R Z4138 u112 112)⟩⟩,⟨⟨Z88,(R Z1524 u14 14),(R u37 (R u21 Z2716 21) 37),Z3871⟩,⟨Z521,(R u116 (R u100 Z1847 100) 116),(R u121 Z2932 121),Z4008⟩,⟨Z980,Z2126,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4077 u96 96)⟩,⟨Z1256,Z2387,Z3545,Z4155⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1571,Z2776,(R Z3913 u72 72)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1905,(R u121 Z2977 121),(R Z4026 u20 20)⟩,⟨(R u85 Z1064 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3313 u96 96) u112 112),Z4095⟩,⟨Z1336,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3611,Z1336⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2823,(R Z3932 u76 76)⟩,⟨(R u79 Z769 79),(R u37 Z1970 37),Z3101,Z4043⟩,⟨(R u85 Z1109 85),(R (R Z2272 u76 76) u112 112),Z3355,Z4122⟩,⟨Z1389,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3668,Z1389⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1475 85),(R u116 Z2680 116),Z3813⟩,⟨(R Z484 u14 14),Z1756,(R u116 Z2890 116),Z3996⟩,⟨Z927,(R u57 Z2074 57),(R (R Z3183 u58 58) u190 190),Z4064⟩,⟨Z1196,(R Z2353 u14 14),Z3498,Z4142⟩⟩,⟨⟨(R u1 Z99 1),(R u78 Z1536 78),(R u101 (R u85 Z2742 85) 101),(R Z3899 u72 72)⟩,⟨(R Z533 u15 15),(R u37 Z1875 37),(R u121 Z2937 121),Z4013⟩,⟨(R u116 Z1024 116),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3245,Z4083⟩,⟨(R u121 Z1274 121),Z2399,Z3553,Z4159⟩⟩,⟨⟨(R u78 Z291 78),(R u79 Z1591 79),Z2793,(R Z3917 u72 72)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1910 37),(R u121 Z2981 121),(R Z4030 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2201,Z3318,Z4099⟩,⟨Z1340,(R u57 Z2490 57),Z3635,Z1340⟩⟩,⟨⟨(R u65 Z434 65),(R u37 (R u1 Z1677 1) 37),Z2832,(R Z3936 u76 76)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1998 101),(R u57 Z3112 57),Z4047⟩,⟨(R u21 Z1131 21),(R u37 Z2284 37),Z3390,Z4126⟩,⟨Z1393,Z2594,Z3692,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1441 u76 76) u96 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3746⟩,⟨Z455,(R u101 (R u65 Z1704 65) 101),Z2852,(R Z3982 u20 20)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2020,(R u121 Z3137 121),Z4052⟩,⟨(R u21 Z1143 21),(R u101 Z2311 101),Z3425,Z4131⟩⟩,⟨⟨(R u1 Z44 1),Z1504,(R u116 (R u100 Z2687 100) 116),Z3823⟩,⟨(R u78 Z503 78),(R Z1788 u36 36),(R u57 Z2925 57),Z4001⟩,⟨Z956,(R u121 Z2096 121),Z3208,(R (R Z4070 u96 96) u112 112)⟩,⟨(R Z1205 u20 20),Z2372,Z3506,Z4148⟩⟩,⟨⟨(R u65 Z128 65),Z1553,Z2765,(R Z3905 u72 72)⟩,⟨Z554,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),(R Z4018 u20 20)⟩,⟨(R u21 Z1048 21),Z2167,Z3261,Z4088⟩,⟨Z1305,(R u79 Z2421 79),Z3599,Z4164⟩⟩,⟨⟨(R u79 Z346 79),(R u79 Z1598 79),Z2803,(R Z3924 u76 76)⟩,⟨(R u80 (R u78 Z698 78) 80),(R u101 Z1939 101),(R u121 Z3036 121),(R Z4035 u96 96)⟩,⟨(R u21 Z1081 21),Z2220,Z3325,(R Z4115 u112 112)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2548,Z3645,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1449 21),(R (R Z2620 u59 59) u179 179),Z3753⟩,⟨Z469,Z1732,Z2863,Z3986⟩,⟨Z903,Z2031,Z3158,Z4057⟩,⟨(R u85 Z1166 85),Z2332,Z3445,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z70 65),Z1515,(R u116 (R u100 Z2693 100) 116),Z3866⟩,⟨Z515,(R u100 Z1800 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4005⟩,⟨Z970,(R u121 Z2109 121),Z3225,(R Z4074 u96 96)⟩,⟨(R u57 Z1245 57),Z2382,Z3522,Z4152⟩⟩,⟨⟨Z141,Z1560,Z2769,(R Z3910 u72 72)⟩,⟨Z558,(R u101 Z1895 101),(R u121 Z2973 121),(R Z4023 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2181,Z3292,Z4092⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2427 79),Z3608,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z406,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2813,(R Z3929 u76 76)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u37 Z1960 37),(R u121 Z3040 121),Z4040⟩,⟨(R u85 Z1104 85),Z2252,Z3351,Z4119⟩,⟨Z1373,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3663,Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1461 21),(R u116 (R u100 Z2676 100) 116),Z3757⟩,⟨Z479,(R u100 Z1750 100),(R (R (R Z2881 u52 52) u64 64) u184 184),Z3991⟩,⟨Z923,Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4061⟩,⟨Z1190,Z2343,Z3491,(R Z4139 u112 112)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1525 u14 14),(R u37 (R u21 Z2719 21) 37),Z3872⟩,⟨Z522,(R u116 (R u100 Z1858 100) 116),(R u121 Z2933 121),Z4009⟩,⟨Z982,Z2135,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4078 u96 96)⟩,⟨(R u121 Z1265 121),Z2388,Z3546,Z4156⟩⟩,⟨⟨(R u100 Z183 100),(R Z1574 u15 15),Z2777,(R Z3914 u72 72)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u37 Z1906 37),(R u121 Z2978 121),(R Z4027 u20 20)⟩,⟨(R u85 Z1065 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3315 u96 96) u112 112),Z4096⟩,⟨Z1337,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3612,Z1337⟩⟩,⟨⟨(R u1 Z420 1),Z1659,Z2824,(R Z3933 u76 76)⟩,⟨(R u79 Z776 79),(R u37 Z1972 37),Z3105,Z4044⟩,⟨(R u85 Z1111 85),Z2276,Z3357,Z4123⟩,⟨Z1390,(R u116 Z2583 116),Z3670,Z1390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1478 85),(R u116 (R u100 Z2681 100) 116),Z3816⟩,⟨(R u78 Z491 78),Z1765,(R u116 Z2896 116),Z3997⟩,⟨Z929,(R u57 Z2076 57),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4065 u96 96)⟩,⟨Z1197,(R Z2354 u14 14),Z3500,Z4144⟩⟩,⟨⟨(R u1 Z102 1),(R u78 Z1543 78),(R u101 (R u85 Z2745 85) 101),(R (R Z3900 u20 20) u72 72)⟩,⟨(R Z534 u15 15),(R u37 Z1876 37),(R u121 Z2938 121),Z4014⟩,⟨(R u116 Z1030 116),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3247,Z4084⟩,⟨(R u121 Z1277 121),(R Z2404 u15 15),Z3557,Z4160⟩⟩,⟨⟨(R u78 Z293 78),Z1592,Z2794,(R Z3920 u76 76)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1911 37),(R u121 Z2982 121),(R Z4031 u20 20)⟩,⟨Z1076,Z2204,Z3319,Z4100⟩,⟨Z1341,Z2511,Z3639,Z1341⟩⟩,⟨⟨(R u65 Z437 65),(R u37 (R u1 Z1678 1) 37),Z2837,(R Z3937 u76 76)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z2000 101),(R u57 Z3117 57),Z4048⟩,⟨(R u21 Z1133 21),(R u37 Z2287 37),Z3412,Z4127⟩,⟨Z1422,Z2606,Z3694,Z1422⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
