import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2695797 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 136354743648356) (lf 141841429446662) (lf 141841429446662)) (lf 97318390276241) (lf 16644833494) (lf 3424553)) (node (lf 6493974569610265067656) (lf 8254890043) (lf 131407143297191) (lf 3211631)) (node (lf 106113677910161) (lf 106115691389105) (lf 132507192107185) (lf 105563719991326)) (node (lf 385069) (lf 14027432133) (lf 141304224653501) (lf 1925300))) (node (node (lf 1105927) (lf 12550840499) (lf 68725987057741) (lf 3522871)) (node (lf 3691175943) (lf 139101174472891) (lf 8121098281) (lf 3219847)) (node (lf 1315106069726666786) (lf 1630403) (lf 2007267) (lf 12214255651)) (node (lf 4094009381) (lf 16040730831) (lf 141304224751809) (lf 12885450816))) (node (node (lf 1122313) (lf 1396149973036711958) (lf 1008928926708973774) (lf 3227975)) (node (lf 1269787) (lf 35738356244535) (lf 139104396091621) (lf 100065222246416)) (node (lf 56628540153895) (lf 15503909063) (lf 16980549861) (lf 1925155)) (node (lf 3154436111) (lf 14027448465) (lf 3252619) (lf 15302418532))) (node (node (lf 1171471) (lf 106115288719541) (lf 7315693637) (lf 3539287)) (node (lf 990895282853224588) (lf 106115691405471) (lf 7449927759) (lf 12886179904)) (node (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 1024123) (lf 125355600674856)) (node (lf 62126769446959) (lf 14430134419) (lf 3522833) (lf 14362173526)))) (node (node (node (node (lf 1597573) (lf 131956831289446) (lf 1597573) (lf 1597573)) (lf 132503030833297) (lf 14832853147) (lf 3162411)) (node (lf 7674638256168252850312) (lf 16845873339) (lf 1108012517094375590) (lf 3482023)) (node (lf 123708011454621) (lf 7121298999747529801888) (lf 1153054011731837104) (lf 123155906297886)) (node (lf 1433773) (lf 15906480325) (lf 9445872513900345000124) (lf 105565330604086))) (node (node (lf 2617434119) (lf 12550824083) (lf 139103053766813) (lf 3326271)) (node (lf 100615985488019) (lf 106115557138605) (lf 1007723) (lf 3441021)) (node (lf 99517145063557) (lf 6778626117) (lf 2023635) (lf 548899)) (node (lf 12685025453) (lf 16040845519) (lf 141303956250849) (lf 125357211287616))) (node (node (lf 9731907719) (lf 101717107957927) (lf 193520556802128) (lf 3244363)) (node (lf 102815008792731) (lf 35738356211743) (lf 139104396091565) (lf 123154966773776)) (node (lf 96218610196615) (lf 8486466157489704943750) (lf 16712130775) (lf 16107462768)) (node (lf 12819243183) (lf 16174948557) (lf 3416479) (lf 1925187))) (node (node (lf 113809185431687) (lf 136902151184567) (lf 1099008066820260004) (lf 3408225)) (node (lf 1288063580368977934) (lf 105015911309471) (lf 132507192058031) (lf 15033663584)) (node (lf 2751782921) (lf 1925325) (lf 1007675) (lf 131952670539816)) (node (lf 35737416572945) (lf 1761367) (lf 3490073) (lf 138552827412566)))) (node (node (node (node (lf 1335443) (lf 16108052592) (lf 1335443) (lf 1335443)) (lf 132504104607889) (lf 16846119067) (lf 3309867)) (node (lf 14161207443) (lf 9224227824150620029082) (lf 8121016421) (lf 3252619)) (node (lf 417827) (lf 9445602264933327044768) (lf 1153054011597390000) (lf 15771877406)) (node (lf 1433763) (lf 15906480269) (lf 25636585582) (lf 123157516910646))) (node (node (lf 11208302727) (lf 9002857885867424759972) (lf 139103053652125) (lf 3440961)) (node (lf 118208171532423) (lf 139101174472877) (lf 2056427) (lf 3408255)) (node (lf 125906229502117) (lf 125907840311429) (lf 2056371) (lf 14362001443)) (node (lf 15906218149) (lf 62128917192783) (lf 1157563659344281824) (lf 131954281152576))) (node (node (lf 11342585993) (lf 101717107859607) (lf 15101305041) (lf 3293521)) (node (lf 102815008776339) (lf 4362592287) (lf 139104127393965) (lf 136349106503696)) (node (lf 127004935774343) (lf 1630345) (lf 16577650871) (lf 16912769148)) (node (lf 11745419407) (lf 16175079633) (lf 3383707) (lf 16107724912))) (node (node (lf 113810124955783) (lf 136901614280873) (lf 1099008066820014244) (lf 3514795)) (node (lf 7010483411371519295630) (lf 860289795624386718) (lf 1080995317913600174) (lf 16107405424)) (node (lf 101716168335525) (lf 1794243) (lf 1135045110511911098) (lf 12886376512)) (node (lf 91882494582086001678942224) (lf 188022327394326) (lf 3359007) (lf 15772418144)))) (node (node (node (node (lf 11074117765) (lf 16913358972) (lf 11074117765) (lf 11074117765)) (lf 1466419) (lf 68725987057755) (lf 3309875)) (node (lf 1237015) (lf 1423172670715281452) (lf 8121016361) (lf 3449251)) (node (lf 1466531) (lf 581699) (lf 679987) (lf 11274616867)) (node (lf 1053944579064430754) (lf 7449747535) (lf 25636487230) (lf 15772074038))) (node (node (lf 11208417415) (lf 1098981675520925860) (lf 123710025162911) (lf 3547567)) (node (lf 963857191810515078) (lf 139100905971869) (lf 68727060930605) (lf 10470162448)) (node (lf 8412526040113556504708) (lf 56630687883271) (lf 9224480056518695862450) (lf 15301640227)) (node (lf 1433647) (lf 62128917192721) (lf 3162371) (lf 14362894422))) (node (node (lf 112710479126669) (lf 9076653869361651925142) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 121506840682651) (lf 4228309023) (lf 1957999) (lf 1335452)) (node (lf 127005875298439) (lf 1712265) (lf 17249018101) (lf 11274838056)) (node (lf 8781505959783715618958) (lf 712787) (lf 3326223) (lf 16913031292))) (node (node (lf 10035244958226898321416) (lf 1116998273120764072) (lf 6912794663) (lf 3342691)) (node (lf 8191210140077751713934) (lf 175926223028284) (lf 7584211025) (lf 10940039198)) (node (lf 792726454291169416) (lf 5436448837) (lf 1711436586065559612) (lf 15033860192)) (node (lf 106114751783057) (lf 1843415) (lf 3309861) (lf 126459138850916))))) (node (node (node (node (node (lf 1106053) (lf 138553766936676) (lf 1106053) (lf 1106053)) (lf 132503030833321) (lf 1794139) (lf 3457321)) (node (lf 7674566190327676371080) (lf 4228341811) (lf 1108016365720846534) (lf 3285391)) (node (lf 123708011454623) (lf 141300197744817) (lf 141303419363505) (lf 10603749406)) (node (lf 876591) (lf 14832771277) (lf 139104127525053) (lf 16107602032))) (node (node (lf 2617319431) (lf 12148170899) (lf 8389369933) (lf 3178813)) (node (lf 5838659591) (lf 103916399665309) (lf 893035) (lf 3375485)) (node (lf 99517413531813) (lf 1728707) (lf 2007219) (lf 12215148598)) (node (lf 4094009357) (lf 14966972615) (lf 141304224686305) (lf 13087801408))) (node (node (lf 1140924423) (lf 1396146124410372118) (lf 1004422578034032798) (lf 3342663)) (node (lf 155035032076315) (lf 35738356244511) (lf 132507057823949) (lf 105562780467216)) (node (lf 88859811084653856798556166) (lf 14430036103) (lf 16980549813) (lf 1335403)) (node (lf 4228243471) (lf 132506252353743) (lf 3293443) (lf 15435874371))) (node (node (lf 9961593105863934074886) (lf 101717107974313) (lf 7315693605) (lf 3391835)) (node (lf 1302559) (lf 106115691372719) (lf 7449927727) (lf 1278019)) (node (lf 1384489) (lf 1695949) (lf 8389615707) (lf 126455112319016)) (node (lf 35737416605737) (lf 14698569875) (lf 3375385) (lf 15772336214)))) (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 106114751733905) (lf 14967070931) (lf 3195179)) (node (lf 7674638256168252833928) (lf 12819325083) (lf 1108016365720617126) (lf 3359091)) (node (lf 1335331) (lf 9445602264933595545776) (lf 1085498367919390896) (lf 125354929586206)) (node (lf 1417379) (lf 13758931085) (lf 9445872513899808129212) (lf 12214362166))) (node (node (lf 4764917767) (lf 6863008549520194945170) (lf 139103322218701) (lf 3350935)) (node (lf 118208171532435) (lf 106115557138589) (lf 1941739) (lf 3506557)) (node (lf 125906229469349) (lf 1459221259950268482) (lf 2023603) (lf 1597475)) (node (lf 15906250925) (lf 16040714383) (lf 141303956250817) (lf 126456722931776))) (node (node (lf 11342520455) (lf 105015777091751) (lf 23623114844) (lf 3293515)) (node (lf 120407194837147) (lf 4362592311) (lf 132507057627309) (lf 125353990062096)) (node (lf 127005338443943) (lf 14027382981) (lf 16712130743) (lf 16643981347)) (node (lf 11879702671) (lf 14027432081) (lf 3449251) (lf 1597547))) (node (node (lf 96217938927759) (lf 136901614297257) (lf 1062975421309026468) (lf 3440993)) (node (lf 88521357615247) (lf 105015642808479) (lf 132507191861423) (lf 15302099044)) (node (lf 3288670217) (lf 1695939) (lf 16980599003) (lf 136350717116456)) (node (lf 62126769446953) (lf 188022327492678) (lf 3522841) (lf 125359358771296)))) (node (node (node (node (lf 1597587) (lf 16643981419) (lf 1597587) (lf 1597587)) (lf 7084346957107568115856) (lf 9224371956933029675162) (lf 3326251)) (node (lf 12013756563) (lf 1548349) (lf 6913040425) (lf 3375481)) (node (lf 811043) (lf 9445602263833815416992) (lf 1007715) (lf 131951999451166)) (node (lf 1532079) (lf 8707854109071898083468) (lf 210014909087806) (lf 125356540198966))) (node (node (lf 13355786375) (lf 1098981675520925874) (lf 1135030266232520908) (lf 3473729)) (node (lf 118209782210711) (lf 139101174472861) (lf 1941613) (lf 3441023)) (node (lf 125906229436549) (lf 1026932878448541828) (lf 1859795) (lf 14362632278)) (node (lf 15906349229) (lf 53331750412305) (lf 1157563659344150720) (lf 136352327729216))) (node (node (lf 1155085) (lf 135802102669463) (lf 15101304993) (lf 3375445)) (node (lf 981886983952629915) (lf 4228341815) (lf 8855504637150434525356) (lf 138548129792016)) (node (lf 100617059360903) (lf 1712325) (lf 2039929) (lf 12080971816)) (node (lf 16040452263) (lf 16174948497) (lf 3211535) (lf 16643981379))) (node (node (lf 113811198828687) (lf 136902151184553) (lf 1892455) (lf 3539297)) (node (lf 8191210140627843104918) (lf 1581121) (lf 1076488969238724782) (lf 16644276344)) (node (lf 101716705222823) (lf 1925339) (lf 2072701) (lf 1474627)) (node (lf 106114751783081) (lf 1540278906820018198) (lf 3490079) (lf 131956428636256)))) (node (node (node (node (lf 13221601413) (lf 136355548954736) (lf 13221601413) (lf 13221601413)) (lf 3959873587) (lf 8389369947) (lf 3359031)) (node (lf 2080563207) (lf 1423205656064114732) (lf 8121098341) (lf 3506553)) (node (lf 1859747) (lf 680003) (lf 1666398938913718322) (lf 11275624488)) (node (lf 1417261) (lf 5436465167) (lf 210014909087806) (lf 131953610063926))) (node (node (lf 13355901063) (lf 1499191) (lf 123710025097375) (lf 3178821)) (node (lf 963870385950048390) (lf 139100905906333) (lf 68726792429645) (lf 86871082516496)) (node (lf 1368103) (lf 12027736546106338197510) (lf 16980582645) (lf 15302156388)) (node (lf 3288719399) (lf 12396716465226540220432) (lf 3187075) (lf 15033172035))) (node (node (lf 112710479093893) (lf 9076626847213796245654) (lf 15504023779) (lf 3408215)) (node (lf 846764701413228684) (lf 4228243487) (lf 7584211047) (lf 11275567144)) (node (lf 6715398561535624495238) (lf 114362498449544) (lf 17249018041) (lf 13087604776)) (node (lf 1450033) (lf 745555) (lf 3440913) (lf 123159664394326))) (node (node (lf 10035389090457605750796) (lf 4228358203) (lf 61029808365639) (lf 3391845)) (node (lf 88521357631633) (lf 1441187619047702576) (lf 62129856716849) (lf 92369580261406)) (node (lf 828755251310133384) (lf 6241787981) (lf 1711436585126035516) (lf 15302295652)) (node (lf 132504104607919) (lf 16711950551) (lf 3211559) (lf 15301697636))))) (node (node (node (node (node (lf 1204357) (lf 15435915366) (lf 1204357) (lf 1204357)) (lf 106114751766673) (lf 12765696388745191374874) (lf 3506473)) (node (lf 7674638247921714299016) (lf 12819341499) (lf 1108016365720846502) (lf 3309935)) (node (lf 106113677893777) (lf 141300197728433) (lf 141303419347121) (lf 13087522846)) (node (lf 876603) (lf 15906513101) (lf 9445872513900345131228) (lf 16644472952))) (node (node (lf 1543626759) (lf 12550856883) (lf 139103322218715) (lf 3277117)) (node (lf 5838921751) (lf 139100906021045) (lf 909419) (lf 3391869)) (node (lf 95119098552453) (lf 1859779) (lf 2056439) (lf 12885426211)) (node (lf 7315365933) (lf 16040714439) (lf 141304224686273) (lf 117660629778496))) (node (node (lf 2751537159) (lf 1396149973036613654) (lf 1843297) (lf 3162443)) (node (lf 155037179789339) (lf 4362592315) (lf 132507057823917) (lf 9664225296)) (node (lf 88859811120685952352403462) (lf 15503777927) (lf 16443547829) (lf 1925283)) (node (lf 7449600047) (lf 132505178595473) (lf 3326211) (lf 15436636262))) (node (node (lf 9961593105864873598982) (lf 136901614297269) (lf 13134568224772871192612) (lf 3318163)) (node (lf 1288063580369010710) (lf 106115691372703) (lf 110620845065368920025317422) (lf 1597596)) (node (lf 26940786663433) (lf 1679555) (lf 8389615675) (lf 11275165736)) (node (lf 35737416605713) (lf 981902380672499858) (lf 3408153) (lf 131955757547606)))) (node (node (node (node (lf 1335431) (lf 138553901154406) (lf 1335431) (lf 1335431)) (lf 132504104607913) (lf 14967070875) (lf 3244331)) (node (lf 10403111059) (lf 12550824091) (lf 9076870067985174806694) (lf 3391859)) (node (lf 303139) (lf 9445602264933595545760) (lf 9445818464107209818288) (lf 126454441230366)) (node (lf 1532077) (lf 15906611405) (lf 9335178535360133824700) (lf 13087719478))) (node (node (lf 9597689991) (lf 103916265447589) (lf 123709890863261) (lf 3375425)) (node (lf 118209782145171) (lf 139101174472885) (lf 1958123) (lf 3359103)) (node (lf 125905424130181) (lf 15369609413) (lf 2056419) (lf 1335363)) (node (lf 12684992677) (lf 8781650092566125265038) (lf 141303956119745) (lf 12885778496))) (node (node (lf 9731907717) (lf 105015777091735) (lf 23623114832) (lf 3342667)) (node (lf 102814874558611) (lf 35738356146207) (lf 139104127590605) (lf 126453501706256)) (node (lf 100616656707719) (lf 1630405) (lf 16577781975) (lf 16644333688)) (node (lf 16040468655) (lf 132506252353741) (lf 3514795) (lf 1925315))) (node (node (lf 113810124972175) (lf 106115288703145) (lf 1099004218327990436) (lf 3473761)) (node (lf 122606352326811) (lf 864796144299327662) (lf 131407143362735) (lf 15436316774)) (node (lf 10920688686960707141640) (lf 1794255) (lf 16980598971) (lf 138549740404776)) (node (lf 62125695639569) (lf 188022327492630) (lf 3293467) (lf 126458870415456)))) (node (node (node (node (lf 873787397950718084) (lf 16644923512) (lf 873787397950718084) (lf 873787397950718084)) (lf 8855301943827497320616) (lf 1810525) (lf 3326257)) (node (lf 14161240211) (lf 68723839311931) (lf 8121098343) (lf 3408249)) (node (lf 1351843) (lf 1597507) (lf 1007699) (lf 136350046027806)) (node (lf 1925295) (lf 1695823) (lf 25636585534) (lf 126456051843126))) (node (node (lf 10134610055) (lf 1098979476296319140) (lf 1008927827197264028) (lf 3506497)) (node (lf 118209782145159) (lf 103915996946589) (lf 68727060930661) (lf 3506559)) (node (lf 6641602578041397330052) (lf 1630279) (lf 1859763) (lf 15033172003)) (node (lf 15906218125) (lf 62128917192781) (lf 1157563658807279808) (lf 138551351017536))) (node (node (lf 86321394720901) (lf 7010591510958326464662) (lf 9445746397716005126304) (lf 3391829)) (node (lf 981886983818403986) (lf 4228341791) (lf 9298240007368015970476) (lf 10604478494)) (node (lf 127005875364007) (lf 14027366537) (lf 3080313) (lf 100066832859176)) (node (lf 16040583343) (lf 132506252353681) (lf 3244303) (lf 16644595832))) (node (node (lf 1187857) (lf 864792845495992488) (lf 7449927751) (lf 3228003)) (node (lf 8191210140627843104910) (lf 35738356260913) (lf 1974385) (lf 16912711804)) (node (lf 101716168319113) (lf 1053962173398220994) (lf 1711436586065690716) (lf 1597620)) (node (lf 97318524493969) (lf 14430036119) (lf 3522847) (lf 136354475212896)))) (node (node (node (node (lf 13221798021) (lf 138554572243056) (lf 13221798021) (lf 13221798021)) (lf 1378133375436873762) (lf 6510321741) (lf 3424567)) (node (lf 3691241495) (lf 106115557187765) (lf 7584129065) (lf 3539321)) (node (lf 1351717) (lf 811075) (lf 2023669) (lf 1474595)) (node (lf 4094042157) (lf 7449731143) (lf 141304224751857) (lf 136351656640566))) (node (node (lf 13356032135) (lf 34638307680295) (lf 122610245099679) (lf 3227973)) (node (lf 188425) (lf 9298023808194401632412) (lf 68726792429613) (lf 92368640737296)) (node (lf 30239724216359) (lf 14430101703) (lf 16712114405) (lf 15435874339)) (node (lf 4228259887) (lf 15101206735) (lf 3195139) (lf 15033983072))) (node (node (lf 112711552966797) (lf 9076653869361651826838) (lf 8634112179769926238370) (lf 3424599)) (node (lf 990895282853224602) (lf 96111964126363120197550110) (lf 7584211023) (lf 1474716)) (node (lf 8486322024707362447522) (lf 745549) (lf 1153058410315284664) (lf 117659019165736)) (node (lf 35737416622121) (lf 6107619411) (lf 3457297) (lf 125358687682646))) (node (node (lf 10035389090457605750792) (lf 4094124083) (lf 61029808136231) (lf 3178861)) (node (lf 106113677910173) (lf 175926223028272) (lf 7583965233) (lf 12080889886)) (node (lf 828759099802173576) (lf 7315529805) (lf 141304224768189) (lf 15436513382)) (node (lf 132503030849681) (lf 2040023) (lf 3309863) (lf 15772450916))))) (node (node (node (node (node (lf 1335429) (lf 15772467302) (lf 1335429) (lf 1335429)) (lf 132504104607917) (lf 14967087323) (lf 3522857)) (node (lf 7674638256168252850316) (lf 12685107355) (lf 1071983720075411622) (lf 3342703)) (node (lf 123705863938193) (lf 141300197695665) (lf 1153054011731837136) (lf 117658348077086)) (node (lf 10994736881380318609442) (lf 14832738501) (lf 9445872513900345131196) (lf 16912908412))) (node (node (lf 2617368583) (lf 12282388627) (lf 123709890977949) (lf 3326269)) (node (lf 47832447049751) (lf 139100906021021) (lf 876643) (lf 3416479)) (node (lf 125905692598437) (lf 1613893) (lf 2023651) (lf 12886237248)) (node (lf 11879686309) (lf 13893165199) (lf 141304224555201) (lf 123158187999296))) (node (node (lf 2751602697) (lf 11437260579116744491030) (lf 193520556802128) (lf 3195211)) (node (lf 87421711769747) (lf 35738356211759) (lf 139104396091597) (lf 117657408552976)) (node (lf 100617059377319) (lf 127008023044231) (lf 16712130791) (lf 16107044899)) (node (lf 11879702695) (lf 15101206733) (lf 3350935) (lf 876611))) (node (node (lf 87420906365063) (lf 106115288719529) (lf 1099008066820260036) (lf 3375457)) (node (lf 1288063580369010702) (lf 106115691307167) (lf 132507192058063) (lf 14362574934)) (node (lf 3288670247) (lf 1794253) (lf 1007707) (lf 15771959336)) (node (lf 62126769446957) (lf 186923151409220) (lf 3424537) (lf 136353804124246)))) (node (node (node (node (lf 1597575) (lf 16107044971) (lf 1597575) (lf 1597575)) (lf 132503030800529) (lf 14698569883) (lf 3260715)) (node (lf 12013723795) (lf 16845856923) (lf 7584145509) (lf 3506547)) (node (lf 319523) (lf 9445602264933595480224) (lf 1153054011731607728) (lf 10604077086)) (node (lf 1925293) (lf 14832738445) (lf 9445872510601273245884) (lf 117659958689846))) (node (node (lf 10134560903) (lf 846777897163571364) (lf 139103322218653) (lf 3408193)) (node (lf 100615985488007) (lf 106115557073053) (lf 1925347) (lf 3383707)) (node (lf 99517413499013) (lf 15369543813) (lf 2056403) (lf 1597603)) (node (lf 11611185293) (lf 1712209) (lf 141303419248833) (lf 15772155968))) (node (node (lf 11342520453) (lf 135802505339063) (lf 193520556802128) (lf 3178833)) (node (lf 120407060603027) (lf 4362592303) (lf 139104127590573) (lf 131951059927056)) (node (lf 127005875314855) (lf 1712327) (lf 16577781943) (lf 16912449571)) (node (lf 12819226791) (lf 132505178579089) (lf 3547567) (lf 16107044931))) (node (node (lf 96217938911367) (lf 136902151184565) (lf 9003074083391570215076) (lf 3490145)) (node (lf 88521357582479) (lf 864796144299262110) (lf 1080995317913796814) (lf 1278059)) (node (lf 97318121824421) (lf 1925327) (lf 16846119099) (lf 12215287862)) (node (lf 62126769446929) (lf 1540278906820018198) (lf 3326235) (lf 15033262176)))) (node (node (node (node (lf 11074084997) (lf 16912449643) (lf 11074084997) (lf 11074084997)) (lf 8855301943827497320592) (lf 6510321755) (lf 3227955)) (node (lf 945853788618670227) (lf 68723839311917) (lf 7584145449) (lf 3424633)) (node (lf 1368227) (lf 565315) (lf 1007667) (lf 138549069316126)) (node (lf 1925307) (lf 5436465223) (lf 210014909087806) (lf 12214689846))) (node (node (lf 11208351879) (lf 1098981675319574692) (lf 123710025195679) (lf 3522881)) (node (lf 819742003734659206) (lf 139100905971885) (lf 68727060930637) (lf 3539327)) (node (lf 8412490009117514285188) (lf 56630687948871) (lf 1728691) (lf 15033720928)) (node (lf 8707709976289488437388) (lf 53331750395921) (lf 1157561459784024256) (lf 14362001475))) (node (node (lf 95118293082253) (lf 9076653869361651925158) (lf 6913040483) (lf 3490133)) (node (lf 981886983952621714) (lf 4228309039) (lf 9298226494919463764140) (lf 1277987)) (node (lf 127005338427527) (lf 1613961) (lf 16712130745) (lf 105564391079976)) (node (lf 16040452239) (lf 1728595) (lf 3293455) (lf 16912449603))) (node (node (lf 44533509398537) (lf 1116998273120780456) (lf 7449927719) (lf 3309923)) (node (lf 8191210140627843072142) (lf 1441187619047702576) (lf 7584211053) (lf 10603487262)) (node (lf 828759099802173604) (lf 1679437) (lf 1711436586065690684) (lf 14362771542)) (node (lf 132503030849705) (lf 9076798001593970114710) (lf 3227941) (lf 138553498501216)))) (node (node (node (node (lf 882795696314450053) (lf 138555109113976) (lf 882795696314450053) (lf 882795696314450053)) (lf 12282405043) (lf 8389402717) (lf 3506487)) (node (lf 5838725143) (lf 106115557187741) (lf 8120999977) (lf 3187075)) (node (lf 55528357437477) (lf 1614019) (lf 2056437) (lf 1474723)) (node (lf 7315267629) (lf 7449731087) (lf 141304224751841) (lf 138550679928886))) (node (node (lf 7305658333200028598407) (lf 1396149973036711974) (lf 122609976598687) (lf 3293509)) (node (lf 18790662152) (lf 1564735) (lf 110016382146554406048989228) (lf 12080775184)) (node (lf 30239321546759) (lf 15503843527) (lf 16712114357) (lf 15436374118)) (node (lf 7449485359) (lf 16174948559) (lf 3227907) (lf 15301640259))) (node (node (lf 918828891648401540) (lf 9076653868811560468630) (lf 1876069) (lf 3490135)) (node (lf 990895282651873420) (lf 106115691405495) (lf 7584210991) (lf 12215091254)) (node (lf 8486285992611741450374) (lf 876635) (lf 2056315) (lf 123156577386536)) (node (lf 35737416622097) (lf 14698602707) (lf 3490065) (lf 126458199326806))) (node (node (lf 10035389090457605734408) (lf 4094124059) (lf 127008828350631) (lf 3309933)) (node (lf 123705863954589) (lf 175926223011888) (lf 141303419363565) (lf 100066161770526)) (node (lf 828759099802157192) (lf 7315497029) (lf 139105067180253) (lf 1474667)) (node (lf 106114751766697) (lf 2040033) (lf 3326247) (lf 131956697071716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6a19bc33707d5 0x972410c795092a 0x19aa12ac2550a56 0x112c12ec5e70d32) (w 0x8bc29182389047 0x4be09782b5045f 0x8ba412c21f04b1 0x15842ca48278252)) (q (w 0xfb2415c2d91053 0x14541f3482d87b2 0x14542ca482f8aea 0x3dc01d83ac9063) (w 0x7240e680d70876 0x1a9c33d48338326 0x20d62a283328cf7 0x162e2c7851f0b15))) (q (q (w 0x186a2c7c6af0cb1 0x20e62f188378d5e 0x19a441dc6a70d49 0x20fe2258575107b) (w 0x11c2420c0450001 0x1212235c46b0a42 0x164a238c52b0a6a 0x163c2f1484389b6)) (q (w 0x165428b8240908b 0x1734359861f108f 0x212632e865f0b96 0x1ab2425c51907d9) (w 0x31c06d484d8d5e 0x29c42483ec909f 0x27c1f8485187b2 0x1744356859890a7)))) (q (q (q (w 0x1e1c260877a90ab 0x150c40f48578f06 0x167c3d348598a7e 0x14942c2485b8b42) (w 0xb84173819890bb 0x1ab4357869290bf 0x1abc32948618aaa 0x40c3d948638cb2)) (q (w 0x18ba432c7f50e2a 0x1a8432348678d4e 0x21a635786668c8f 0x21b6226886b8d5a) (w 0x1a2e2e8868b0a35 0x21be2e886ad0b29 0xd0c01f48718c5a 0x17443568590807f))) (q (q (w 0x21d6353865490e7 0x155243bc4c108cd 0x196243cc5cb0d2e 0x2154333486990d2) (w 0x21f61a0848890f7 0x18d443fc6710cdd 0x1642441c44d1103 0x1aac2bc48858ac2)) (q (w 0x222628a8590910f 0x1652445c8790cd5 0x1ff40cc488d90da 0x223e08a81230256) (w 0x1584448c2cb0b29 0x2256357862c9127 0x19542e486950aa9 0x21e643c86308cab))))) (q (q (q (q (w 0x12443f5489785fa 0x174431682fc9133 0x20dc316489b8d5a 0x8ca44ec2fd047e) (w 0x7fc0cc489f8a56 0x228e16582fc9143 0x1e1a452c20d0625 0x164a453c53f0a76)) (q (w 0x13042c548a98a2e 0x148c29885869157 0x22be0958230915b 0x192a458c88b0899) (w 0x61c1b086110cca 0x150c29d87849167 0x22de0a6825a916b 0x5245cc2230465))) (q (q (w 0x48c11748bb8686 0x22fe1568588917b 0x171c30948c18a86 0x20c41f54613830e) (w 0xae42a185889187 0x231e2b68198918b 0x662464c4db0b31 0x1f5400a48cb834e)) (q (w 0x131c2c547d58e9a 0x52467c431119b 0x153c24548d1844e 0xae411948d3829e) (w 0x235e44a86ac91ab 0x195a46cc89b0b31 0x9c42ae46578ce2 0x22ee19088ba91b7)))) (q (q (q (w 0x237608a811702f5 0x18c446fc6990d2d 0x238e0d5819891c3 0x96a472c5670b29) (w 0x1652294c5290a6e 0x10a41ba48e78a2e 0x1846308818691d3 0x2312475c15102f9)) (q (w 0x33c20948ed885e 0x80c28840cf87c6 0x20c41f648ef8992 0x1be4382801491e3) (w 0x23ce2a8825a8e0b 0x235610f854311a9 0x91247ac20d02f9 0x1a6435448f78596))) (q (q (w 0x23e616582f88d53 0x227247dc50b0b69 0x16743f282cb03d6 0x23fe2b0857891fb) (w 0x8fa480c5610aed 0x174430d89038596 0x73c0e38308920b 0x219e43386a4920f)) (q (w 0xe2426a490985f2 0xe8c20684409217 0x18b21d1c0f701e2 0x14e2482c8a3120a) (w 0x19641f5490d8ade 0x191c340490f8ba2 0x230a323c4e506c2 0x172c2e686b30cbe)))))) (q (q (q (q (q (w 0xb2c11f861d0c3e 0x230e34c865c8d03 0x244e1f589118d66 0x1a0428b85191122) (w 0x245616882fc8d03 0x187635986990c39 0x16fa48bc595047e 0x430689198d22)) (q (w 0x11b40d884d49237 0xadc0cc491d88ce 0x248634c8600923f 0x192248fc2a5123d) (w 0x24661b080011232 0x15e2491c60102d9 0x1a44324483d907a 0x249e10f8234924b))) (q (q (w 0x104e06584290825 0x11a2494c4cd08cd 0x15b429c492b899a 0xaec0cc492d8452) (w 0x10c4474492f854e 0x23a449780e091d3 0x542b580ce9263 0x24c402c805506ea)) (q (w 0x1652067c0fb11d2 0xb44446493390d6 0x17162e385c4911b 0x242a2e3c223012d) (w 0x5fc23681ab0a0a 0x242e138812b08d2 0x8cc17481ad0331 0x24d610f8825046a)))) (q (q (q (w 0x111a49bc2250a71 0x119a49cc6b510fe 0x1a8a49dc3e7064e 0x19c432f493d8b1e) (w 0x524a0c61f127f 0x16524a1c8271172 0x8940cc49458abe 0x1744333844a928f)) (q (w 0xf644a4c3eb0cb2 0x15842ba494b883e 0x253e2b58538929b 0x662205c4410816) (w 0x15ac2b6837509a2 0x23a4497858b0b12 0x158416c891692a3 0x255616f830c92a7))) (q (q (w 0x255e225888105f1 0x112a4acc3d907d5 0x6ac283483d907a 0x7ac17e495b8a1e) (w 0x71c0b9815a92bb 0x2586433857692bf 0x90a4b1c2710eed 0x173c2f549659282)) (q (w 0xc44157885e8bd7 0x2fa4b3c0fd0626 0xee422649698132 0x236e29f88da92d7) (w 0x25b62e085bf0001 0xc2a4b7c53d08cd 0xc3a4b8c1cf038e 0x135a4b9c1cf038e))))) (q (q (q (q (w 0xe16284850f070a 0x25d61f384610ae9 0x19642e886530d46 0x15843bb83d907d6) (w 0x14fc29e877b0682 0x25724bbc41f066a 0x25743ae49798596 0x2fa4bdc6810596)) (q (w 0xf7c486497d808e 0x25fe3098686921b 0x9621bfc37f0ae9 0x260608b8155128e) (w 0x181a4c1c21f0461 0x173c31046078b9e 0x18860a581988b9f 0x61a4c2c0c90331))) (q (q (w 0x4c44c1491b9236 0x249e1328926930f 0xd824c4c60d030d 0xa740cc498b8c92) (w 0xad41518198931b 0x26461388943131f 0x264e3d7898f0dc1 0x8da4cac8670af5)) (q (w 0xf8449649978a62 0x266e0d682329333 0x14ec2d082730ab9 0x8ae049822a933b) (w 0x22724cfc057036d 0x224244ec2cb03b6 0x1ab448189a18a2e 0xbf2356c5d10c36)))) (q (q (q (w 0x133c23449a38c62 0x269e04e8244934b 0x26a61228839017d 0x16e62dd85b90001) (w 0x269a2ddc2711285 0xb2c3da494385b2 0x1e7c11986f50556 0x247424e88029357)) (q (w 0xf4c1a583cb103a 0x1b4c37a80fb0112 0x11c0e881c70e2e 0x1ed43b6815b0592) (w 0x8644d5826f04e2 0x173430f82450486 0x1e7c05283ef0cbe 0xf409d8117066a))) (q (q (w 0x1041ec881908fe 0x8cc4c786f49357 0x263c11949ad9032 0x26b24d7c21f04ca) (w 0x45c0aa8265043e 0x17442f180be935b 0x26ac05283ef0cb2 0xf6419a89ad0f3e)) (q (w 0x180a4d5c3410fd2 0x26ac3c346038d12 0x96415f85949357 0x26ae45389aa935b) (w 0x252a4d8c09907e1 0x5544d749b3866a 0x26440ad49af822e 0x7a44824991822e))))))) (q (q (q (q (q (q (w 0x3f44a98706936b 0x1b1c4da87a5120e 0x88c00a8019010a 0x45c119822f0432) (w 0x254e0e381d10276 0x17244dac6a511fd 0x26e647c862f136f 0x254c14982ab0f4a)) (q (w 0xf4190834f06a2 0x26ee19383e692a7 0x40508823017d 0x18342e085bf1082) (w 0x26d414b8295030e 0x1f8439887b7083e 0x26f605080be936b 0x17042df88410002))) (q (q (w 0xa5c14a81870c1a 0x17242f2862f11f2 0x254c13787a5136a 0x26440dc814b0eba) (w 0x1ddc37389af0f1e 0x1edc39887e10fc6 0xf419089771366 0x6e64d5841f0682)) (q (w 0x174433384f9088d 0x90c28b85910cb2 0x173430f813b014a 0x172c35987890cbe) (w 0xcd41ec83eb0cba 0x16fc42080be8bcb 0x19242dd85c10eae 0x105c37083610572)))) (q (q (q (w 0x164426e85e5083a 0x1dc405282430a2e 0x4ec08b83210f12 0x1e84392853b007a) (w 0x178c2ce87b10f5a 0x172c35986590ba2 0x197c2e6861f0cba 0xd043d283d907d6)) (q (w 0x16fe19a81b90b42 0x1ebc37089af0ee1 0x6e42d0853b0b7e 0x170607d89308b7f) (w 0x102a2f3c6990bcd 0x1704067805511a2 0xcfc37e86dd0d7e 0xbf422682d10772))) (q (q (w 0x1d4c316866703d6 0x19640a781550ba2 0xf6434083eb0ede 0xc843bb87810f06) (w 0x4ec08b8445066a 0x8ca067c47f007a 0x174431682ff0526 0x1bc40f583eb0cb2)) (q (w 0x87c13288d50db6 0x170629d8335029e 0x25a2306c6810dbd 0x3ec04483a30082) (w 0x11341d783b90d82 0x19642e885e30cce 0x1a041f5879b0dfe 0x912324c445066a))))) (q (q (q (q (w 0xb444ae465d8592 0x187c32e879b0eaa 0x197c2e885cd0c5a 0x1924429809f0cb2) (w 0x7440e781c70c93 0x183415c85bb02b6 0x45c19a83210b82 0x16fc067803d0276)) (q (w 0xd040dc853b0b3a 0x5b22e0c3d90a8e 0x8dc023865d823a 0x1c1c07b80fb0d8e) (w 0x180412289a70132 0x17442e5840b0c36 0x18b4318833f0432 0x7ac47e81d1039e))) (q (q (w 0xb2c3ae815b12f6 0x26bc15c878f0b76 0x17043f187e50dce 0xc842ce85bf019e) (w 0x45c2228547066a 0x14ec23f803d0276 0x248a067c3410372 0x8dc2e58047023a)) (q (w 0x25ec07d86310d8e 0x23a42c485310746 0x111419a83210572 0x1b9c3ae81eb0fc6) (w 0x236c0ad81d1039e 0x14ec01e813b022e 0x29404e87070eee 0x151c0dc80cf067e)))) (q (q (q (w 0x1e3a1d1c0990682 0xd0419a83a312b2 0x45c4af43a38cb2 0x1f94052879a8817) (w 0xf41d1840b0a1e 0x33c1a7855d0902 0xd042a381b90a76 0x9944ac87768747)) (q (w 0x33c2ae83350746 0xd042a381b90a76 0x9943bb43a38cb2 0x11fe29d85470aba) (w 0x256423f88f70f1d 0x19641d1813b066a 0xd040dc80cf0c36 0x73c0a586488747))) (q (q (w 0xf64306895103a2 0x102c3c787990a1e 0x4ec08b83350642 0x252223fc481007a) (w 0x1f8c2c283d9082a 0x1b722ddc4ab0962 0x55413285bb12a2 0x45c19a832108fe)) (q (w 0x33c19f834f0aba 0xd042a381b90a76 0x1f944b1897a88ff 0x8ec205850f0d02) (w 0xe8c2e8862d08fe 0x120401e813b066a 0x14ec067834f0aba 0xe8e1a085470372)))))) (q (q (q (q (q (w 0x11fe3c482650ee1 0x1dba2ddc09f0dfd 0x11fc2dfc26f04d2 0x11fe2a3853b0aba) (w 0x1b7415980fd12e5 0x256442482d90dfa 0x9bc0ad8777014a 0x14ec2ae8117133a)) (q (w 0x12743d445c18476 0x15ac2c58375099a 0x1d5c37088c50572 0x1dc42f288db082a) (w 0x17043d287af0f62 0x11fc11d840b0a1e 0x15741a7833f0746 0xd040dc853b019e))) (q (q (w 0xf42a383350642 0xb144bf40cf8902 0x16442ca81c509ca 0xe8e44a86588373) (w 0x113223fc041017d 0x19bc225448189f6 0x170631a84fb8b9a 0x1a942ba45cb85fe)) (q (w 0x21a422645c98b92 0x82404345cd87e2 0x1796440844e8ba3 0x2142300c59d0a1d) (w 0x19441dd460d85b2 0x15d230dc6850cca 0xa3429c4649896a 0x7a417f428f851e)))) (q (q (q (w 0x1966154898c8ca3 0xf9232fc1ad0579 0x9942ae466f8122 0xe2423446998a7e) (w 0xb442ca46a588da 0x1f3433785389083 0x19be2588373095e 0x1f36008800d0171)) (q (w 0xc4418681f90cb1 0x14c40d3823090a3 0x222429c1ab0b0e 0x136c2c8488180d6) (w 0x6240c682ee912b 0x151c22d848891a3 0x1400180b891d3 0x23f610f823291ef))) (q (q (w 0x662491c0ad0fa9 0xc4a498c29f055e 0xf412d49518212 0xe9427849538076) (w 0x138427188b292bb 0x257e22d848489c7 0xc4418982e31261 0x664498895492c7)) (q (w 0x25564b1820703f6 0xc34189820710bd 0x25de19a848c92d3 0x8d411982850cbd) (w 0x217c0e383108cbf 0x217a4bdc2a90cb2 0x25fe1868313040a 0x217c0fc806b03b1))))) (q (q (q (q (w 0x25fc154865912f6 0x25ee298823283b3 0xf9c20a898d8b12 0xb8c10381989323) (w 0x2676186831305be 0x1a5a4d5c15504ad 0x1a4a34bc5790d52 0x32414846a98b1e)) (q (w 0x26ce488882c935f 0x120a4dac017045d 0x13042c349bf89b2 0x270e2d388ec9383) (w 0x20aa465c1c91195 0x12224e2c0a71366 0x88446540338066 0x8e618982330472))) (q (q (w 0x22024e3c06f01ed 0x14d41184881860a 0x272e23489c98a42 0x273629085350469) (w 0x24e7c3d10a1d 0x153424445c58b8a 0x19624e9c45b13a3 0x127c3ff49d583f6)) (q (w 0xb8c32c49d78942 0x1c524ecc3130622 0x19c04449db938a 0x277e14282ee93bb) (w 0x27862a281330469 0x96a4f1c1d304ad 0x279610f8825039e 0x20924f3c54f1355)))) (q (q (q (w 0x27944ef49e98a9e 0x266c11a49df904a 0x18de31c86369337 0x3824f5c2bf04ad) (w 0x24441f649ed8032 0x15844f8c84113df 0x279449a89de93e7 0xeb24efc21f0466)) (q (w 0x217c18849f580da 0xcb423349f78206 0xa840cc49f98986 0xcd44df49fb8562) (w 0x27f624b880a937f 0x17d24ffc45b0905 0x158442045f58c72 0x280616888969083))) (q (q (w 0xcac1b089250c79 0x2104168889a8c7b 0x27644ea899c9137 0xaa41038312924b) (w 0x14c42558586933b 0xab418682330472 0x640d781368473 0x45c0ae49d5822a)) (q (w 0x15c6258857082bb 0x13ba279c4ad09e5 0xc841a444ef895a 0x1176192845c8693) (w 0xcca1f2c32307c9 0xc7c41a4333863e 0x56e08b815a906b 0x57a0b0c11702c1)))))))) (q (q (q (q (q (q (q (w 0x12b4278415f822e 0x134e25584d289e3 0x135a26ac4ab09a9 0x45409b44d78956) (w 0x4d608a8134826f 0x249a09cc1150271 0xa3411549278a7e 0x1a662a586988457)) (q (w 0x2572465c1151195 0x128c25f495d895a 0x5160878144897f 0x8720a1c10f0285) (w 0xc5c195421d8222 0xcee18c833a8657 0x1162272c4a509c9 0x4340904459894e))) (q (q (w 0x48602588ea821b 0x264a475c5411255 0x15044d2492b8e4e 0x269613288fc9327) (w 0x2602429c2b710a5 0x4044bf49818a9e 0x138e25284e292ff 0x20ca0ecc10103b1)) (q (w 0x279449a41cb8396 0x242e29f890a9067 0x249ac5431321 0x16f400045c38b86) (w 0x16f630481868003 0x61a304c60b030d 0x185c10e41878c1e 0x87630c821c8c17)))) (q (q (q (w 0xd82307c64506c1 0x19341b046178c96 0x1016331840486c3 0x116230cc67508b1) (w 0x19dc22c46458cf2 0x192e346851a88b3 0x17c228dc68f0a35 0x1a9c20245f18d5e)) (q (w 0x192e353864a880b 0x177a2eec6890bb9 0x19c42f445df8ce2 0x17ce33885f28bd3) (w 0x16f22f0c6390bc1 0x1a7c30745bd8d3e 0x635080008c1f 0x17da304c6a10c11))) (q (q (w 0x1a4432045f78d22 0x182e348860a8c73 0x61a30cc6910c31 0x19942eb41878d06) (w 0x17b633285ec8baf 0x170a31fc6650c7d 0x199430b45c38cca 0x18a631586288c2f)) (q (w 0x17ba2ecc62b0bb1 0x18ac2ff45ef8c56 0x189e31586268bff 0x5230ac62b0c29) (w 0xc8c00a436b86d6 0xc7e18f80148647 0x52315c72b0029 0xc5400a46418f96))))) (q (q (q (q (w 0xc861908014862b 0x52192c3250029 0xdc400a436586ca 0x19363ad801486e3) (w 0x52331c7c10029 0x1f6400a46658f46 0x19d63e880148ce3 0x5233bc7b90029)) (q (w 0x1f1400a46798f1a 0x1a263de80148d07 0x52346c7750029 0x4c1ba40158dca) (w 0x1a3e39783748027 0xdd2004c00906e9 0x1d14347400f801e 0x117608d845c86eb))) (q (q (w 0x18aa115c1190455 0x1d0c320462b8216 0xc5639683148c83 0x2692192c11b0649) (w 0x44c322468f8a7e 0x116608984588c8b 0x193230cc1130c31 0x1cec331464d8e36)) (q (w 0x199639386648cc7 0x19d2338c7510ce1 0x1ccc33b46758e92 0x19e639186788cef) (w 0x1a22341c73f0d05 0x1c7c34646898e6e 0x5636c80148d1b 0x952348c54310a5)))) (q (q (q (w 0x2c0e5469f9302 0x1a8600b81368397 0x2400780130fa9 0x153c24446a7902a) (w 0x902372c14f0d5f 0x1cbe35b872b8b9e 0x1d0e26183cd0a0d 0x1d1609582230469)) (q (w 0xb442aa88e105f1 0x1e0c26d877c8eb7 0x1e3609482348eeb 0x1dea3d1c543043e) (w 0x1e6a3dcc7830936 0x20723dec7930936 0x20223e0c8030936 0xc8a3e2c4910936))) (q (q (w 0x20b2294c529029a 0x53c24247cb9092 0x1f664ea80e08fa3 0x134a429c3db1231) (w 0x1624118838d0362 0x2386292852b0b0e 0x162c2c481ab118d 0x8e62a182389303)) (q (w 0x6624c8c2210465 0xc220fcc20503f2 0xed41b04205857e 0xe3421a49a58762) (w 0x88c2b5829093b3 0x1f543538199018e 0x15c033806d00d6 0x22c044805500b2)))))) (q (q (q (q (q (w 0x104a501c8150e9a 0x104e2b5843d07be 0x280c1e083cb0d4d 0x2ac04b4a038082) (w 0x25e063822307c2 0x281605f80a10b89 0x281650280450b89 0x112a503c9970b19)) (q (w 0x105c4728a0990d6 0x2cc17282589417 0x28362a8821f04c2 0x2002507c79d0e2a) (w 0xf9a508c4a1093a 0x105c2254a13882e 0x285e1308982942b 0x90250cc38d09a5))) (q (q (w 0x15b42c44a1b8a32 0xa6c0c38624943b 0x1b0c07d86e0830f 0x287e16c85988c4b) (w 0x288621f843d0d4d 0x2400780130cc9 0x289628b823e9447 0x289e02a804d0115)) (q (w 0x9624eec04913b9 0xed42274a2984c2 0x28ae16a8594876b 0x26e022809b017d) (w 0x1aea516c0a112d9 0x90235dc10501fa 0x17d40724a2f813a 0x173c42688469463)))) (q (q (q (w 0x113a423c6730cce 0x188c14c4a33883e 0x188e25485748533 0x15e251ac21b0c95) (w 0x27743ea45658aca 0x20ec4a64a37944e 0x28ee25a894c9473 0x2ae05580b10fa9)) (q (w 0x164a491c0b51245 0xf9a51ec1bd037e 0x166251fc31b062e 0x9da520c1bd037e) (w 0x290e1178237043e 0x6f40dd8a251479 0xeec307864e944b 0x87c13082328777))) (q (q (w 0xa0c30589888c9f 0x12b40e9891e8c17 0x2b43384a45822e 0x18541b04a47816a) (w 0x6f40dd82448c2b 0x6f625186228377 0x15922bdc19d0af5 0xaac37a4565852a)) (q (w 0xab43274623855a 0xd044e84a498a86 0x292e04d800093a3 0x9842a182ad1305) (w 0x293e1cd8062949b 0x1e7c3c485a50f35 0x294e264885e94a3 0x295611b85310b11))))) (q (q (q (q (w 0x164252bc543055a 0x165252cc4a9094a 0x29761628a5b8ad2 0x120a52ac54314a9) (w 0x9fc0734a5f8682 0x25b44c482c305f2 0xa4c17c427f8136 0x11341cc859094c3)) (q (w 0x299616282f894c7 0x1132514c21f1451 0x7418f4a678736 0xa5416182f894d3) (w 0x26f602289bc8587 0x24009800f0cc5 0x15ee0cf857a94d7 0x28a2536c2cf05f9))) (q (q (w 0xe2c1994a6f8aa2 0x3f406b438b86b6 0x37c070800514e3 0x15b42b589d5026e) (w 0x162c4628a570992 0x1f645214a578b4a 0x29a608a8a6894e7 0x288a53ac0b304bd)) (q (w 0x15a42c94a238f5e 0x29e6513833294ef 0xc8253dc9910331 0xdf44174a7d8026) (w 0x26c48d437986f2 0x77431b85eb0586 0x19cc2254a7f83c6 0x29fe20f8a7f1503)))) (q (q (q (w 0x16cc2ba84b30a21 0x11142b98561083e 0x11342e98a4e9507 0xb4404d8a4b01ce) (w 0x3ec06f870b0182 0xae45218a7313aa 0x1bac54188030a86 0x17ac2fa883b10fe)) (q (w 0x155434e86950d36 0x7a40ee86cb07a6 0x1ce44eb816303b6 0x39e24f87a90f7e) (w 0x26c16682971235 0x17ac17e82ff0586 0x107c22586730c6e 0x113c1be88b2859b))) (q (q (w 0x107c14b8a630aea 0x26ba365ca150ac2 0x66c0cc891b8ada 0x1ff439d86eb030e) (w 0x200c14987390ff6 0x2cc12f81550d96 0x21fc3c982ff043e 0xb3c31b883b109a)) (q (w 0x1a6c15f82cb058a 0x1c2c34e86950d26 0x39c5008555112e 0x15343df87390ff6) (w 0x127c3d484990ff2 0x155427d869a81cf 0x39c527c4150d97 0x188c52b86ea81cf))))))) (q (q (q (q (q (q (w 0x58c365841f1006 0xc3c529851094af 0x39c5278a5694a7 0x2992073c49f13ae) (w 0x78c3084a57852a 0x5542424a6583ba 0x3c33b4a7389d2 0x2a0e3f180130012)) (q (w 0x39e073849f0fb9 0x25c542c0fb146d 0xb0a544c715150f 0x2612545c56510ce) (w 0x3ec51b80f30412 0x295a4c2c8150e9a 0x2242546c56510ce 0xf4c3684a8f9412))) (q (q (w 0x2a460ed81e90a22 0xd6c510838701c1 0xf4c02a898501f6 0x1f5402080470da2) (w 0x4ec0aa815902da 0x1c54059809704be 0x2a4417e82bf05a2 0xa4c25984630de6)) (q (w 0x158447f85b30aea 0x19a431b86071076 0x1e7410f844b0ce6 0x15343d98573088a) (w 0x107c249880b0682 0x158454744639002 0x1f9c20f8463151f 0x39c3d98a111036)))) (q (q (q (w 0x2a4643882f888c7 0xf9a549ca5d1165 0x247c53d4a9587b6 0x1adc2f58a0494f7) (w 0x78c0ee8a9306c2 0x1f4c409874b082e 0x26141748198952f 0x3ec51b820903fa)) (q (w 0x261640a874d07a6 0x246411b80290cb9 0xa62f38921017e 0x197605980971309) (w 0xbe41cf8a77030d 0x17ac31b82d104fe 0x199c42686730bea 0x76c54481e303ba))) (q (q (w 0x1bcc3e988130e96 0x231e463858c873f 0x280c263892183fa 0x104c07d819b1442) (w 0xb3c38a81870cba 0xbfc15f82d1058a 0x19cc31b839f05fa 0x2054409874b0e9a)) (q (w 0x11c36883d310b2 0x261640f86f30572 0x18dc51bc5f504fd 0x26242b485970d6e) (w 0x78c0ee804512da 0x21542f1459785a2 0x76c54482d10b2e 0x1b443e988130e96))))) (q (q (q (q (w 0x8244904597808e 0x3ec5108a03098e 0xb4438a865d0826 0x1b4440a874d057e) (w 0x236242ac2b9008e 0x11341cc839b0b2e 0x11c36883d3130a 0x216420a86f310aa)) (q (w 0x78c5494597903e 0x18dc42682fd03ba 0xeec22686730cce 0x107437988550b2e) (w 0x204c3a58415082e 0x216440f881b0fa6 0x10a43534597808e 0xe544c289218862))) (q (q (w 0x1c524c2c6f3103e 0x22c03180fb04fe 0x204c0ed81dd03c6 0x1f4c4b685d50da2) (w 0x288432e45d58e96 0xb4442a87150862 0x26144ea85d505fa 0x17d437982b9046e)) (q (w 0x112c33986370bd6 0x11c36883d30b2e 0x216440f8041008a 0x118c0b1881b043e) (w 0x1f9c3ce8a110f66 0xe7c368459781ce 0x17ac51b439f83d2 0xb442cc86b70c6e)))) (q (q (q (w 0xe641cd8a870e2a 0x1b441e9839f089a 0x76c0f481dd03c6 0x1bcc3e988130e96) (w 0x4ec08f816c873f 0xb3c04c825f030e 0xbfc05f82bf058a 0x18dc2f5860705fa)) (q (w 0x19762b6858c8bab 0x7f44c08505118d 0xb4438a8a870412 0xe641d988d90da2) (w 0x1754339844d075e 0x105437982b9073e 0x2054409874b0e9a 0x87c2a88859103e))) (q (q (w 0x19cc1cf85d483fb 0x204c3a581fd0896 0x2a4a0fec21f0aa2 0x7740f183bb10da) (w 0x9403c420983d2 0xbfc48c80258346 0x177c2f48633017e 0x47c0b686050c06)) (q (w 0xb3c12f86130276 0x1e61b082bf058a 0xb4403c80b30e29 0xeec014863105fa) (w 0x8242ea8673089a 0x105c20e86f30572 0x207c3e988130e96 0xa610f855110b2)))))) (q (q (q (q (q (w 0x292c13f85d300c5 0xf4c54387150136 0x7a40ee81e30da2 0x17d437985d503b6) (w 0x112c33986370bd6 0x87c2cb81fd0052 0x204c3a5879d0aa2 0x206c23188010fa6)) (q (w 0x39c3d987e71422 0x206c1cf8a968053 0xe641b04079883a 0x179c43f8a05089a) (w 0xbf446c86310c6a 0x204c3a5841d00f2 0x1e61658a0b0fa6 0x7740f18569030d))) (q (q (w 0x213417e82f91122 0x112c33986670c6e 0x1d2c01482cb00f2 0x1f9c50884631026) (w 0x902014c0e70f66 0x1e641b884d1342 0x139208fc2fd0c5a 0x18c2cd85d70d0a)) (q (w 0x9c0a0813d0a2e 0x213407489430482 0x2fc2f185f1106e 0xc3a031c2d9013a) (w 0x294a0fec2110202 0x169410883d30202 0x196400e822e8413 0x143c1c484e90666)))) (q (q (q (w 0xb6c308427f8a22 0x16542e184bd05aa 0x199c41d884d0aea 0x158420f844b0cd2) (w 0x204c3a585a5103e 0x9fc16aca0f0fa6 0x124c405834106b6 0x11c368821107a6)) (q (w 0x20543a68041008a 0x1e74130881b1002 0xfdc1eb83e684ff 0x2fc2ba809908c2) (w 0x19a42f588751076 0x158420f844b0ce6 0x118e524881e873f 0x124c4058341073e))) (q (q (w 0x20043ce855104fe 0xb4c16b861084ff 0x15d42ca85c3097a 0x199c41d884d073f) (w 0x158420f844b0cd2 0x204c3a585a5103e 0x13642c845058fa6 0x88400e82368b2f)) (q (w 0x132426381990666 0x143c288835b09d2 0x3bc04245d58682 0x6c1fb80b70116) (w 0xccc1ef80050006 0x144427383890d4e 0xd041ad85050a1e 0xf4c249880b0a9a))))) (q (q (q (q (w 0x11402386d10422 0x8ec40d88010082 0x39c3f3802904fe 0x107c40f401b9422) (w 0x112a05bc5a50896 0x20e44a140ef883e 0x26f428245d7817e 0x2de05b86730bd6)) (q (w 0x20ec42689bd073d 0x19cc33486670bd6 0x1d2c2b0841f01de 0x6621cfc7d31026) (w 0x15b4244848303a6 0x162c2c484c90a5a 0x120c27386a68a0b 0x1bcc29983df0862))) (q (q (w 0x153405f809907ee 0x1a9c21486f28bbf 0x144428784c709ce 0x175e04e85d68c07) (w 0x122c1d6803702b5 0x102426385010d4e 0x15b411082910b0e 0x7ec53d81990602)) (q (w 0x11241d78603040e 0x10542ef85e70cd6 0x207c42c82ad0a0a 0x15341a080b7073e) (w 0x8ec00d84931016 0x20543a6816304fe 0x39c40d87e71002 0x1bca00dc0291422)))) (q (q (q (w 0x20543a68925020a 0x11c36882d504c2 0x9fe3ce8801008a 0x28a41f382bf1061) (w 0x2fc2ba809908c2 0x17ac43a883b109a 0x3bc33986690cce 0x118c2a88561083e)) (q (w 0x9fe400879d04fe 0x207c42c82ad0ba9 0x124c40580b7073e 0x11c368821107a6) (w 0x200440a874d0082 0x284440d802904fe 0x1a9a16ac0e70fce 0x175a224c3bf0792))) (q (q (w 0x288424587150276 0x15b42c384c70a02 0x180c10381fb0332 0xab428284070892) (w 0x2dc1cf881f10b2 0x20543a6854d0682 0xe7e249880a816f 0x9fc40082d5016e)) (q (w 0x284440d80290036 0x20aa00dc0e70fce 0xb32014c9430c3a 0x242447f40b794fe) (w 0x9fe2b6858681cf 0x173c17e81651285 0x20ec4ba41658c6e 0x2414317851910ea))))))))) (q (q (q (q (q (q (q (q (w 0xb2c0b5816905fa 0x282441441698ac2 0x5a620f816882d7 0xfd4166c4e90915) (w 0x13242c342d58a92 0x25b21fac199123e 0x158441e409b8136 0x118e0078a68880f)) (q (w 0x17c43358a6701d1 0x27405f85e30bce 0x179c0f489a28a03 0x27428080bf00c6) (w 0x14061ed8a1280c7 0x233a282c2b914a9 0x196228cc59d0572 0x25fc0ec885103aa))) (q (q (w 0xedc22741d98202 0x6622ebc41d0bab 0x8c22efc20703f6 0xc2a2f8c119022a) (w 0x97422646038bbe 0xfdc29984888c3b 0x18ce20f879e8c5f 0x29f241cc26f0ab9)) (q (w 0x902428c33d0686 0x19ca42ac62d106e 0xb64031844b02ca 0x5964ca82fe80c7) (w 0x1e2433c86705fd 0x74c0ad40798596 0x268a463c4890906 0x2fc0b389058bce)))) (q (q (q (w 0x59e16581691352 0x1e520b4c4af08b9 0xb2c08f445d8926 0x242624987aa823f) (w 0x6a4bac2d111b1 0x21ac2c8498587fa 0x265626d886b8896 0x1b9a4d0c2eb1355)) (q (w 0x1ccc3f18233131e 0x2dc38389a1043e 0x1cc429f84930fbe 0x87c2a587e10f6e) (w 0x1f743d2878f04ca 0x2de4c287e90036 0x16744d1c49d0fc9 0x6c3c787dd0d32))) (q (q (w 0x1f7a05bc985016e 0x170c53249ab8926 0x280c43882fc9407 0x107c0b38a8d0142) (w 0x1edc39882cb0ac2 0x1fa43d280b70fc2 0x24120b3c9850fba 0xd843008a0503b6)) (q (w 0x6641ca83bf09d6 0x15b42b584c91506 0x146415c88c50b16 0x107420b86e70596) (w 0x1cc439987e3082a 0x21c62ce87e10f6e 0xfd24d5c5471355 0x10a41108a8309d6))))) (q (q (q (q (w 0x1f8c52a82370afe 0x4dc15c84c70e66 0x13241e980fb144e 0xf4c28886010dce) (w 0x58c0ed81e90d8e 0x18c383859d0a7e 0x13d400d816710e2 0x18e4c287a5016e)) (q (w 0xb2c03185c105f9 0x26143d2801b10e2 0x1f744d18167016e 0x26ac2ae4063930a) (w 0x9bc4c287dd0a7e 0x180a05bc01b00c6 0x16ac05b43f59322 0x13c200dc01b00c6))) (q (q (w 0x6c4d140638742 0x19fa00dc9850fba 0x69425f832b0c7e 0x12ec194882e816f) (w 0x3a225dc83b10ea 0x95a2e0c09d0592 0x4a40bf4603828e 0x19fe22285b28c7f)) (q (w 0x1612438c3e50a71 0xc401949a38982 0x26ae26185108067 0x199c501c58f07d9) (w 0x282628a83ec940b 0x1da2502ca050895 0x11b2509c7610936 0x18ec1954a37939a)))) (q (q (q (w 0x266c09b432b8b72 0xacc36d45b9846a 0x292e267858c8c77 0x294e262813108d1) (w 0x1212533c5470ab9 0x11a2067c483019e 0x7544f14a7b88b6 0x29f62ce855c93c7)) (q (w 0x223433385151405 0x7e44b3488d889a 0x24cc225429f853e 0x151c22d80ce9267) (w 0x130442e8a7c9407 0xa7c4bf485d8a7a 0x4040fc8308853f 0x261e15a898692ff))) (q (q (w 0x15ee14b857b05fd 0x29fe2b088610b25 0x2a1e0878111047d 0x1552544c0a507dd) (w 0xc6454486a98d52 0x126c3df4a978636 0x16bc08489249533 0x1cb420f87bb0dc6)) (q (w 0xf9a54dc2610f92 0xc6c54d8a9d8caa 0x2a6e3b987d7062e 0x169415686551269) (w 0xc5c18d82611536 0x11943df4a9b8ee6 0x162c08e84b30982 0xc7418b85a514aa)))))) (q (q (q (q (q (w 0x229613688a4953f 0xc4c186828b1195 0x107c1fc87ba9197 0x1b8c1558a9f0fae) (w 0x21d433d8a3f082a 0x2a5c2aa87b70d2a 0x1dcc3e78a9b0f16 0x2a7e41b86929537)) (q (w 0x2a8e1208aa18aaa 0x28fa552c5610c95 0x21241f94aa7883e 0x2aae16588489553) (w 0x2a2405285a10f42 0x1dca556c3190636 0x1f5c3718aad118a 0x2a2432d8875154e))) (q (q (w 0xc6c18c83ff0f76 0x2abe3db84090822 0x2aba558c4d91405 0x2a22557c78b07fa) (w 0x1dca559c31b0632 0x22fa55ac589055a 0x243c3494ab78b42 0x1954553490f8aaa)) (q (w 0x2aee34985549573 0x1eda55eca970f6d 0x20ac3814abf87f2 0x9b425087589057) (w 0x27416c80e49583 0x17d437180cb0e06 0x1e2c06085550d3a 0x1dca557caaf0fa6)))) (q (q (q (w 0x18dc47c4ac38a86 0x23e614985550d3a 0x2b163c58a97157d 0x120a563c133046d) (w 0xc644874ac9867e 0x28c4330490f8636 0x2b2e34e85549463 0xc7418d82811469)) (q (w 0x297e2a68a5e946b 0x28c41f94acd88b6 0x1a521f9c31b0632 0x15143a249b7936e) (w 0x28c624f87588e8b 0xfba567c69b0aa9 0x116c4634ad18d52 0x1f0c3df854d0682))) (q (q (w 0x2b4e3ac8499093e 0x1eda56ac2b30b15 0x232c1174ad395a6 0x4ac136822e9197) (w 0x2a5e54b8ad295af 0xab4117826d0f16 0xc540948a3095a7 0x8cc1368a3095b3)) (q (w 0x150c3df8ad90126 0x2b5c54b4a31855a 0x1e2c1568ad31462 0x26de4db85549463) (w 0x1eea54bc4910f7d 0x1f5c1fc8ad39572 0x1e2c5188abd957a 0x4140444a318ee6))))) (q (q (q (q (w 0x2af655e878a95b3 0x61a395c72b0cc1 0x289451aca35033a 0xb2c44b8adb85f2) (w 0x1a4c31b85cf109a 0x2b762aa869d0d2a 0x1e842b987c70e52 0x28c63c58a31157a)) (q (w 0xc6c18c80a51551 0xfce05383f29553 0x2aa455ec3fd0f6d 0x2562554c7a10596) (w 0x2b863298adf8b1e 0x1e2c5188aa90fa5 0x9bc06c88ca9553 0x14ec298822b117e))) (q (q (w 0x8ca465c2b30b42 0x14942ae4ae384de 0x2b9e571877295cb 0x14ec3e482b31196) (w 0x232e51887d31552 0x354146828715cd 0x14ec5578aa91196 0x1b8a143ca310fa6)) (q (w 0x72447140cd819a 0x1f24396830d0626 0x34c0818434851b 0x34e1c6828d01b2) (w 0x34c06cc26f0ee5 0x16842c48587019a 0x211c22540cd8a76 0x1eea069c2c9013a)))) (q (q (q (w 0xc6420a842b1292 0x2ab42c4428d8636 0x1622146c53b051a 0x1dcc119855b086a) (w 0xfcc38180c70a76 0x24c14682cb0182 0x162421786e28183 0xff43db80c10b3e)) (q (w 0x30629d80cd0f42 0xb2c55e89130b29 0x1e82066c31b0632 0x24c2af80cd15ce) (w 0x1dca049c0c10a76 0xa1c04986e30572 0x28c43e98aaf0f16 0x30642a82f88127))) (q (q (w 0x9c43ac8ac702cd 0x14fc1498ae30466 0xc5406386e2819b 0x15e410c8773019a) (w 0xc7418d85610d16 0x195c35586530fae 0x1f5c3dd8aa7083e 0x2a9c329884d1056)) (q (w 0x1f4c3c587d70f76 0x2a9a066c0931462 0x1eec066816795c2 0x24e04987d70632) (w 0x1f4a066c10908a9 0x24c518828787fe 0xa362f9861e8127 0x120c0ab83a909e1))))))) (q (q (q (q (q (q (w 0x2c41fb41578912 0xfce26084688593 0x1f5a2f9c863154d 0x59e18c853b02ce) (w 0x4ec2cc84d90915 0x1dca329c6810596 0x194c3d046578a7e 0x24fc35a877304de)) (q (w 0x195c1a2855d1566 0x194e2a387b70632 0x2ab454485f30fad 0x194c3db831b0632) (w 0x194e3c5809307fa 0x194c340c3ff0f75 0x20ae11684688ca7 0xfaa42ac53f15c5))) (q (q (w 0x236a431c31b0632 0x232e15c8271113e 0x22ac471c415147d 0x125c24987cf0f7e) (w 0x1b8c15c88cb0eb2 0x2a9c3eb8773114e 0xc64544865b10ea 0x1e2c1fe87b70636)) (q (w 0x1a0634086530f86 0x24442d588930f41 0xc642ce87d707d6 0x16843d048cb8636) (w 0x16642b082cb0fae 0xfac48884db112a 0xc6c18c88cb0f9e 0x1edc32987c30d02)))) (q (q (q (w 0x1f4a329c78b07fa 0x28d2340c653121e 0x1ca417e82f90376 0xb2c2e786370f8e) (w 0x1f4c2aa86951572 0x1f4c565878b0ca6 0x25ac36248cb8ca6 0x1b8c15980e100b2)) (q (w 0x10fc0078a3f082a 0x10363e4840d01da 0x1c40cc805d001d 0x32c07080f700de) (w 0x1b8c15980fd0192 0x2c42068a3f082a 0x1f2439682d90e06 0x21fc34a8875057e))) (q (q (w 0x13d42d885550d36 0x1e8454d87d3088a 0x145c551405d8fa6 0x1036430859500e3) (w 0x1edc04988cb00ba 0x194c3e9878b0d02 0xee402c86c480bb 0x1f2421f844d001e)) (q (w 0x217c4e381989197 0x281a396c7c90e5a 0x232c39681b5035e 0x324065854301c2) (w 0x1b8c3b982b301fa 0x2ae454d84150fae 0x1e8404e8703147e 0x1a6c43f869510ea))))) (q (q (q (q (w 0x2b720d7c0990aaa 0x1cb63e387291572 0x1a043db805d035e 0x1e2c04986530fa6) (w 0x15b420880d480bb 0x232e54b87c2835f 0x1eda489cab90fad 0x2b0449a490f921e)) (q (w 0x15543b9869510ea 0xc5c18d82b31536 0x276249acab90fae 0x10262c485870812) (w 0x244a49ac9350dc5 0x2ae43e949139586 0xfda4e3c7d70ca6 0x2c429785250686))) (q (q (w 0x1044005856d01ae 0x13f446787ce8687 0xbe417e844d0526 0x1adc35a863710fe) (w 0xd0c21f8891001e 0x10440d780d70596 0x2c3e4855f0ada 0x6be3e989350f42)) (q (w 0x6bc47c84450811 0x24d43d08913138e 0x194c3e9878b00ba 0x21d447143438126) (w 0x15543b98695118a 0x17404981af0686 0x271c3c586530fa6 0x17632987d3121e)))) (q (q (q (w 0x2afa049c5411345 0x17602e87bb0d02 0x1f1c3948adb05f9 0xa3412041af8596) (w 0x17a456740e581ca 0x834288428d817e 0x158443088908687 0x5dc0e783108813)) (q (w 0x104643c82fe839f 0x135213fc4c104fd 0x116c23644fd836a 0x1a062a089c08ca7) (w 0x122a394c2cb05ed 0x231a3e3c54d0682 0x2b1414348798682 0x238e46d8772850f))) (q (q (w 0x28fc3eb84151569 0x164416585610f42 0x24fc43a86b50b32 0x14943c58ab30cb6) (w 0x238c2a387c309b6 0x151c24b87c291c7 0x9bc4bc87a091f3 0x1572487c78b0ee6)) (q (w 0x198431b890f11f2 0x238c3ac878b1566 0xfaa32bc657157a 0x1eec18d83190be6) (w 0x16843eb85f3850e 0x2ab42da48e38cae 0x1e2c32b84f5050e 0x1eda32bcabd11c6)))))) (q (q (q (q (q (w 0x8ca2f9c3fd0be6 0x2aca2abc52b0aae 0x1edc3c580a51556 0x3642ae48e387fa) (w 0x238c3d085ab0a76 0x2b8a06cc6570f9e 0x14ac3b986e30556 0x59c2f987d701b2)) (q (w 0xff43db82870f76 0x22a06cc8e30f42 0x20e20b3c3cf00b2 0x13d454d43cf8a7e) (w 0x1e2a2f9c0d90fa6 0x1f4c14387bb0e5a 0x17cc3d0465781b2 0xefc28745f38cae))) (q (q (w 0xe84284465789d6 0x116c233472d8a22 0x1f4c1438ad28f77 0x2744be428781b2) (w 0x41438187590d8a 0x1e82362c0fd15ae 0xae406e86c5035e 0x28fc20a87730dc6)) (q (w 0x18dc14387d700ba 0x21d434e85eb0b9e 0x1554349884d0d2a 0x2a643c580d90fa6) (w 0x3643e985f30f9e 0x366275850880bb 0x29f20d7c15102f5 0x53c0bd42878a7a)))) (q (q (q (w 0x116c096846c8be7 0x1c0e2a088768d8b 0x97a3c5c5a31155 0x14ec53e48398aa2) (w 0x23e60a7825a91c7 0x1632487c1d50331 0x151411a4913882a 0x3441484935843e)) (q (w 0x25e6131823281a3 0x268e131812b1269 0x90a4e0c04f02f5 0xa1412b49c79096) (w 0x263c32c82bd0a3a 0x87c11782350352 0x27660e684f0857b 0x281e09582210461))) (q (q (w 0x95a450c1f31141 0xf645684a318a9e 0x24de2a78936946b 0x28fe37088c50ee1) (w 0x29f620f8561107d 0x6b400ec01d0269 0x1614296846912de 0x2a5e2ce84c11156)) (q (w 0x1b9254cc2b90dc1 0xf044fa4aa388b6 0x107c2b0886a93eb 0x664497865c954f) (w 0xef41e3800e8cbb 0x2944258240878f 0x23c2554c58f106e 0x24fc4164aad8596))))) (q (q (q (q (w 0x146a559c61f155f 0x44c08883d9155e 0xfb44308830955f 0x1ce255ac2d10d52) (w 0x126424887191346 0x1d3c46a86d69573 0x2abe1328aaf0ac2 0x1bda55ec3fd0e61)) (q (w 0x2abc04c809f1066 0x152c29f87410216 0xf3a557cabd04ca 0xb8c3014abf8b42) (w 0x22de05a88b69583 0x1ce2561c14d0c55 0x27c55a4ac58922 0x1d3c1ec8aa4956b))) (q (q (w 0x2b1e08981110a86 0x1d04085898f0dad 0x2a4057862a9597 0x2b2c0a382eb04aa) (w 0x2b1c11982350252 0x98c10f85550d2a 0x1bda563caaf0e96 0x2abc3a58ac7156a)) (q (w 0x18ac09481768def 0x279412b80ad0392 0x154413188b7028e 0xaf40bb4ac7843e) (w 0x2b431581290f46 0x22dc3a0810b04b6 0x2b1c10f855104c6 0x53c55c873c857b)))) (q (q (q (w 0x1d2c37b8731057a 0x23456142bd955e 0xb7c148882504ae 0x147c09481230332) (w 0x1964119822f0a3a 0x98c10f87410216 0x1cf2046c2bd0e4a 0xb8c0a38a31158a)) (q (w 0x268c15e8725011a 0x2abc3a5821f04c6 0xaf61e8850a811b 0x1d2a315c15512bd) (w 0x18aa37bcaaf1572 0x127c3a3873909d2 0x1bdc39e854f0942 0x23438c8aaf0e96))) (q (q (w 0x257e1a089d28def 0x4a4e9c49f0e72 0x29a419683e1129e 0x253e260846908ce) (w 0x139c4a788850e9d 0xd040ac848309b2 0x116c2a7874113a6 0x126439e849f0e72)) (q (w 0x192a4a7c4a10e8e 0x44c088855f07b2 0x14e41eb8aa493a7 0x153c089811113a6) (w 0x1cc424c873d08b6 0x127c39c8545129e 0x2abc3a5808d0e32 0x244c1f34113843e)))))))) (q (q (q (q (q (q (q (w 0xc9c0cc856d07b2 0x130423484670262 0x1cc4089874f123e 0x1a4c43a884d129e) (w 0x1d0408585550d2a 0x116c2a286f7043e 0x126439e849f0e72 0x23438c84a10e8e)) (q (w 0xfb2046caaf0e96 0x186c27241139112 0x112c1bd859114c6 0x2a84481461b889a) (w 0x2226088810f0def 0x240a489c08d0e42 0x161a4a7c111021e 0x1c924e9c42b09a6))) (q (q (w 0x167c2d3874b0dee 0x2343908111021e 0x1c6413688ae8def 0xc2c487850e954b) (w 0x9b445083d10992 0x127c24d87190e8e 0xab42c587410216 0x1bdc2a188bf0ada)) (q (w 0x2a92487c9130e4a 0x1ce426087470942 0x22fc2c58531121e 0x1c9415686f70a86) (w 0x52c0bb46f79226 0x4ac50381991142 0x125438c873d04da 0x130426787470942)))) (q (q (q (w 0xab42a187410216 0x1bdc21786d6917f 0x1b5c1ff874a8daf 0x1bde05282428daf) (w 0x20b2487c96507d9 0x24fc0468721014a 0x43c05282430c3e 0x2af404687210222)) (q (w 0x259609889929227 0x177c288835308cd 0x1d1c39e827f08b6 0x26142508499117e) (w 0x1c94156826d0e32 0x1c843a0810b0596 0x1cd43988543011a 0x1b5e489874b0dae))) (q (q (w 0x1c8436b8aa1150d 0x1b5e489874b011a 0x1b5c0528aa10485 0x244c3a58111021e) (w 0xfd236bc08d0e42 0x150c3a0810b055a 0x15543a5410b8dae 0x2a1a39ec91307eb)) (q (w 0x253c392810b057e 0x1c8439e869d0b9e 0x2224392410b811a 0x14c445f85868e83) (w 0x1b5c2a1812b0462 0x1b5e15689130e96 0x1d1c36b849b0e71 0x1b5e489874b0216))))) (q (q (q (q (w 0x1d1c36b84a10e31 0x1d04489874b0216 0x244c3a5808d0e42 0x1b5e09589ca8217) (w 0x11c23a0c12302ed 0x7344ae4889839a 0x1cc40528aac929f 0x1adc30f893f07fa)) (q (w 0x43c08889030b9e 0x1a4c1fa808d0e42 0x4440878903106e 0x1b5a1fac08d0e42) (w 0x1c6439c826d117e 0x1d1c3a584a10936 0x150c15685a50b42 0xfd4392410b8216))) (q (q (w 0x158444a410b8216 0xb360a582cc87eb 0x1cd436bc88b01dd 0x1d2c085874f07f2) (w 0x21cc349410b9226 0x1c962b087198aaa 0x43c34e85cf0ded 0x1cc404687210222)) (q (w 0x281a046c73d0216 0x42e1368545053a 0x95a087c3450911 0x14f42ae4111844a) (w 0xe440da84d28def 0xed620e83b48e43 0x1cc62a5826b0ab9 0x18aa39ac2d105f1)))) (q (q (q (w 0x8944d7462b8a9e 0x1cf61d7844c8e73 0x142428883a109e5 0x131c1e685108e8f) (w 0x1d2e1598680879b 0x1c723a7c2b3119d 0xc7422c408d811a 0x186618e861888b3)) (q (w 0x13f218ec31d0c89 0x16943a743918722 0x191613187a289fb 0x2682067c547019d) (w 0x15144c3471d8a9e 0x9fe2a0827e8e9f 0x2ada3d1c59d10b9 0x154445b485d8a7e))) (q (q (w 0x22de2a28a0690e7 0x12ea2abc51d0aad 0xdb40e544bb8846 0x22fe13089248397) (w 0x227a470c51d11c1 0x150c4c6489f8a3a 0x73e0f981ce9227 0x122a492c53d152d)) (q (w 0xde2243c4870a4e 0x127c3fc43798846 0x144368448b8932 0x12c3ea49858ed6) (w 0x48c52649878ed6 0x105c20e8360931b 0x118e00984629343 0x162c4e5c72101c1)))))) (q (q (q (q (q (w 0xcae046832a940f 0x38400280ff01ad 0x35e4ea813701be 0x1eac51184e7019d) (w 0x90c46281410852 0x167410c85310a6a 0x256c35042438a32 0xefc19f84e706b6)) (q (w 0x15ac21488c48d43 0x1e9c067890892b7 0x167445587a907fe 0x238c138875709d6) (w 0x14b42b684c90332 0x1c9c462858b0a4a 0x293615c859d0f5e 0x167429d85570ab9))) (q (q (w 0xff43d24a878572 0x13ac1a98506952f 0x4c4296819912de 0x1674260827f0d02) (w 0x1a844844aa18572 0xc9c3d487570b3a 0x90c11b8aa107ce 0x198432d85cf10ea)) (q (w 0x2a5c1ec80a5105a 0xae429d87af0e4e 0x9943c482710eae 0x10bc3d38415150e) (w 0x256c28c8a23149a 0x163c4e342438b3a 0x90c37046a1906e 0x2116422882c8487)))) (q (q (q (w 0x242613d827d047d 0x162a4e3c7fd14d5 0xf9a526c4c9056e 0x20ec43a842306fe) (w 0x29c16c88f086ff 0x29ae217858c91e3 0x25e2436c86d1129 0x1a5c2aa4979843e)) (q (w 0x2a1e14b85788d2f 0x2a8616c80a70489 0x44a552c5670b21 0x27c1f64aad813e) (w 0x1c60388592955f 0x112a321c6430675 0x6e21bdc44d06f6 0x23427141b9811a))) (q (q (w 0x6046800089c7 0x1712429c08d10a5 0x2344b645c5811a 0x170e04685c292db) (w 0x184a308c08d0c21 0x2344c44613811a 0x16f604685bc9313 0x2a4a304c08d0c11)) (q (w 0x2344594a93811a 0x182e046860a9167 0x61a532c08d14c9 0x23404d4187811a) (w 0x246604689188137 0x1cc2046c08d1459 0x17f40a14a2d8b3a 0x1e5255bc4770b86))))) (q (q (q (q (w 0x184255cc7930922 0x7944594abd8b86 0x116c3e84ac38776 0x2b1e279850a958b) (w 0x1a22516c53b1459 0x1fc40098009001e 0x254649889509597 0x2b461e884c10a21)) (q (w 0x3b606f80ed01c1 0x161c2c5856b0869 0x5f400b817695a7 0x6d40d980e0802f) (w 0x188608b8620836b 0x6ac1874ad7890e 0x98c4c14adb8366 0x5441a3848895bb))) (q (q (w 0x6fc2724ae18a9a 0x9640a3894695c7 0x251e135854b04aa 0x33a47cc54f11f1) (w 0x1fc2573c4af095a 0x2b9e5738ae987fe 0x1f42575c54f1589 0xcd424347d18a9e)) (q (w 0x121401e848295db 0xcea577c4af095a 0x204219dc98b0c72 0x12643b3820d092a) (w 0x2bc624c88148c73 0x164a579c53b0b0d 0x18e440a4af589c6 0x269e0a089a695ef)))) (q (q (q (w 0x2bce25584b115e5 0x141c57cc35312dd 0x12bc25584ad0b56 0x125c4084afb95ee) (w 0x2bee3b387fd15f6 0x2bea57ec4b91165 0x2bca57dc7670926 0xffc21a4aff8b42)) (q (w 0x1614159837306d2 0x14ec2d0843595fe 0x12c440c8639102a 0x2a9c56546398956) (w 0xdcc1b7836907fe 0x8344088af709b6 0x2ba231cc63915f6 0x2b9c4034af7819e))) (q (q (w 0x2b7c3494ae78c72 0x120c56fc3350aaa 0x1f8c57388150a9e 0x201c25684af14be) (w 0x4ec5764afb8c72 0x1a4c2c786a107e2 0x2bec3cc80a50aaa 0x20542578a5f0fc6)) (q (w 0x12b431c880715ce 0x297e05286a08c73 0x190a573c0a507e1 0xcd44d846438b8a) (w 0x7423349b184be 0xe40ad4afb88d2 0x16a41ea850695ff 0x12ac25680cf0fe2))))))) (q (q (q (q (q (q (w 0xd043f14b01895e 0x153c44987989607 0x1a4c42684af0906 0x1ebc2d188190aaa) (w 0x12b425583d50a0e 0x84c10a8b01102a 0xf560ca818f0c72 0x20541ea8adf1605)) (q (w 0x63c10982151602 0x186a1eac639032a 0xfac28a8831059e 0x1a6c2c7884d10fe) (w 0xcd43f185550d26 0x13d403a84730682 0x2c0440a83d50fe2 0x1ebc0c78213042a))) (q (q (w 0x47a03ac1950c72 0x3ec06a461b814e 0x186c38880f701f2 0x11040058039006e) (w 0x1e64176815b0fc6 0x120c243854f0a9a 0xdcc1b78197095a 0x84c1ea81db095e)) (q (w 0x18e43d78195031e 0x3e6052811e81ab 0x35208fcaab07e1 0x76c394407580ea) (w 0x1ff4447846881ab 0x12bc2558197032a 0x12bc25687d0832f 0xdbe165889685db)))) (q (q (q (w 0x33c40a82ed0f32 0x1fc40ed84af095a 0xf5603a86390f5e 0x173c42688e7047d) (w 0xb2c220c69d0d26 0x186e31c87af0276 0x173c0528a1b1511 0x1c46349858f0d3a)) (q (w 0x153419a87e30596 0x12b430d8485090e 0x155431c87af095e 0x186c1ff88148c37) (w 0xbb43cc43d587aa 0x95a03ac07507aa 0x15140cb43d5843e 0x1e04248861b8ffa))) (q (q (w 0x96a394c075100e 0x152c29f821f0cde 0x1f461fe87e28cdf 0x18e43d781db01f2) (w 0x286e3378780911f 0x223c3cc826b07fa 0x95a394c729102a 0xf4c283488f8a46)) (q (w 0x84c25584ad0ab6 0x65431c818f042a 0x3e450d8798831f 0x1ebc0ed83fd0fc6) (w 0x63e394818f0c72 0xccc23488350f01 0x84e25784ab06d2 0x1d4403818f15e1))))) (q (q (q (q (w 0x97a0c7c7290ece 0x15d210ac2bf0132 0x225a1b4c5630836 0x14ac118472983b6) (w 0x184c34348358a3a 0x2b7e0b7846a9437 0x5bc56f832f0425 0x126424887670ffa)) (q (w 0x63c03a88070956 0x186e30d87808427 0x58256fc3fd07c9 0x5bc03a8195124e) (w 0x2bc60c78213102a 0x5343cc813b1139 0x86431c87af15e2 0x14fc0b78173046a))) (q (q (w 0x1e041098815031e 0x87c56f85388c73 0xdcc25887810a7e 0x152c0af800b095e) (w 0x63c0ca863902ba 0x1d6109881500ea 0x1d9c0aec497100d 0x204413584af15ee)) (q (w 0x12ac25680750a12 0x1214577815a831f 0x12bc0ca84ad0a8e 0x18e613887808427) (w 0x18e43b3821302b9 0x12b403a85091022 0x10d20aec18f0956 0x12ac25888190a76)))) (q (q (q (w 0x2944d98884831f 0x84e2a487e309b6 0x201c10983cf0f01 0x142440884af019e) (w 0x63c25584ad00ea 0x10544ab418f95d2 0x14ec57985850526 0x1ebc16584ab0962)) (q (w 0x14fc3c0418f831e 0x2064109855d086b 0x12bc0678807031e 0x12b403a85091022) (w 0x63e574815d0956 0x1d9c176848f100d 0x204429e87fd093a 0x12ac25680750a12))) (q (q (w 0x63c3cc854b0aba 0x2a9c40c415d82ba 0x33c40384db0b42 0x12bc25685ad0fe2) (w 0x63e0ae85ab1022 0x2aac425872f0b31 0x65a109c0a50596 0xf94005815f091e)) (q (w 0x12c410f866f0a72 0x204429d8373032a 0x1fc406788070b3a 0x12bc256815d0b3e) (w 0x84c3cc87810a96 0x33c40384db07d2 0x167440884af095a 0x167c3f8818f0f5e)))))) (q (q (q (q (w 0x5742ad87d102ba 0x65e5058af4832b 0x65c16588fd0f31 0x213447f857b0526) (w 0x199c31b883b0976 0xebc22786730cd2 0x16d44038a8d0a16 0x12b422280cf083e)) (q (w 0x1d43e484af0956 0x15840c787af02ba 0x65e57481951032 0x25bc1ff835311f5) (w 0x12ac25681970ffa 0x63c0ae8075095e 0x245a0c7c781032a 0x2aac08f884b08fa))) (q (q (w 0x47e05282cb0426 0x5742ad8435031d 0x2124425872e82bb 0xb2c0528893031f) (w 0x12ac2568508832b 0x20520cbc81100ea 0x142c1d7815d1162 0x1fc425584ad00ea)) (q (w 0xbb640887af0b5e 0x65a11fc21b047d 0xbcc33f419785da 0x1fc2176c15d0ae6) (w 0x12ac25682ed057a 0x14240cb881100ea 0x204403a84ab095a 0x142c1d788b0832f)))) (q (q (w 0x1fc403a84ab095a 0x20440cb88190b46 0x12b4284815d102a 0x1d640880750956) (w 0x65e4c4813f12d9 0x20543b384a100e9 0x28c2e242bd82ba 0x50c30485fa85db)) (w 0xb3c162861086e7 0xaf424d861a886b 0x1d60ae881500ea 0xaec3d906fd)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26374324230),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,85771705958532),(11,828759099802173573),(13,1026920227353051177),(14,887308094182588581),(18,673457819261086098344911110151),(20,68723168034847),(25,1108012517093875847),(31,7932847631706153353351),(46,1491011),(49,131957436063918),(56,14093857468346309992470),(58,235),(60,227053513662486),(70,218257487749143),(73,9445872513900143747292),(75,968373436358566035),(77,1788082988123496479),(85,9150553421901131186296),(91,4132561619851005173821),(96,2398355985748178911254),(102,77379554490089513994952861),(103,1121527164602957921),(104,75564874335441879278280851),(105,436899745752342559),(106,1441249191900184631),(107,37887561966790434683153743409923268765),(108,9445818463005751771311),(114,2287643990609361059862),(115,563000535318773820),(118,8228238752157246136460),(119,23623344225),(124,47833118335024),(133,1031430430090764457),(134,160535408902181),(135,1108012517094113415),(136,9076653871010986516646),(137,1720563081526566934),(143,549495785227034679),(144,1040432680804884615),(151,828761848849604741),(154,810742502202318980),(155,1026915284316102788),(156,1026919682631049348),(161,10847144907794660253702),(162,10847144912193109417990),(171,74357793383910848532627591),(173,819750800968704134),(174,1878069772278227021),(175,1035923583082487942),(176,1035927981531652230),(178,4612172457769041362992),(179,72845344589573134576918664),(180,15436906723),(181,68725987049534),(195,4575269945379467411500),(199,1724926490199908374),(202,68725315739703),(203,262463237744594295481530916903),(215,8523224517304988532871),(218,1067474069577007261),(220,945823066384076886364528320556),(221,1396146124343336982),(222,208915598762076),(229,557135889458790364289495687303),(231,77378373727307269114462368),(236,633896029395834130855070261393),(252,8633945523490613641361),(254,77380144655278989489987729),(258,7121289990348714803263),(260,626470506292979725095851516049),(265,60478978531383),(266,9076622340864583655447),(270,222105241567283),(277,100067639189659),(279,103366442524836),(284,77380587377133459514605728),(287,1396149973305188390),(289,9335174030108285902912),(298,855785096552431766),(302,2892057),(319,9445872508951535780027),(323,9335174032860353700024),(326,8120352776),(327,9076897086833086128283),(332,1747431843885957164),(335,633896029395834120409508454545),(353,1441220604597854239),(356,74357129229057803179778183),(358,9076883578782177681577),(362,75264524642103917297320087),(374,224855966892055),(394,80273342496835),(398,224307217989731),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,124804368744580),(405,450401748809957382),(409,125358017388676),(411,1540287703248683087),(413,262474119257666047147430658054),(417,9445818463005819019433),(420,1035945575865442438),(432,15053020595190753755202),(434,923326993851793540),(436,208915598770267),(437,932334193106534532),(439,66524816007216),(440,986377388634980484),(441,262474118076930293647676858374),(442,119860593524899),(444,1711554783766782029),(445,23623114829),(447,1878069772278186061),(450,633901471333153051283838861484),(453,8412652155195163213956),(456,138554573168781),(463,1117019159478968361),(465,2810177),(474,193521630584909),(477,277330608654923736974124138512),(483,1053966022494265479),(486,9445872508951267483824),(487,1153058410314866869),(490,9076653869361651949734),(498,119861130453138),(505,9335151512112632447140),(506,210015110439015),(514,15385134047211947704346),(515,68725987049532),(516,68727597441079),(517,833265998501306502),(518,66524614680598),(520,66524816048176),(521,1139531116677685405),(538,1819512527936544812),(544,207262103035942),(548,1117025213370474616),(556,222108194734179),(558,1035927976631779369),(561,8634058124478226407589),(565,129757741613220),(568,130857387319462),(575,18791604246),(576,1585329198691262513),(579,130857387475110),(581,126459139006505),(605,229256563826765),(607,13429734148748914294828),(617,1080994217999302828),(618,1135039063399170220),(619,1135037413527748780),(625,33551491928950896100589612),(626,13503521126143398363182),(631,131957436235982),(632,131957436039342),(633,131407076245678),(637,28790497372),(638,1139543210634780829),(640,186923487027268),(642,9445872497403442266269),(652,9335174030109158318237),(653,1927607717301207090),(660,522466313918402277334697787524),(683,136905775087797),(690,1711436584052072507),(696,138555311210682),(701,14020966716625669070893),(709,1153060608667254972),(711,3383639),(715,25637544058),(732,73752887540551840397852804),(733,819741999438938135),(734,1751958533056086060),(735,136902151184438),(736,1288065231247106062),(737,27179630598),(738,27448066054),(739,945855437886111891),(740,1878069772278399068),(741,436899745752383536),(742,436896997980028950),(743,3547447),(744,72845455256526777146785932),(746,1585320401323008017),(747,193520556679185),(748,3350799),(750,3481873),(751,8892384591956164354210),(752,3547409),(754,176478126571600),(755,3449113),(756,3514649),(757,3547417),(758,3318043),(759,3350811),(760,1098981675520925859),(761,8523224525001905701000),(762,3547423),(763,3252517),(767,3350823),(768,9335174030111373131952),(769,74355948497810652570968233),(771,3547433),(773,3910993500093186162732),(774,5838921759),(775,14352044320389790793794),(776,1819512527466643500),(777,1842030525603495980),(778,11252991316006586122306),(779,14942340130748496445506),(780,218259904036963),(782,18858385488),(784,8634116660276118233255),(785,106115557138556),(786,864779649812004880),(787,3350845),(788,3350847),(789,1071983720276615343),(791,74357461301979076122427542),(793,1135007168165814326),(795,3547457),(797,1139516821281767464),(798,32040223973969267557703746),(799,6789217067426034811013),(800,80273342496875),(801,459410047710543878),(802,1139511323186765957),(803,2271904730338006202848682145497134),(804,14020088513050473963612),(805,1878068121400131634),(806,756685010740740136),(807,1098984424568447157),(808,1441187618913329169),(809,1099005318040944804),(810,2793593),(811,1153054009650970799),(812,8633945525140149616802),(814,5132053815798301307210009802981533),(815,623995531359238163929329189020),(817,1026900988382969956),(818,864771401797632064),(824,1134987379439861884),(826,1080944183911415920),(827,963850593599782998),(828,819735405523927094),(829,3416421),(832,9445872513900143747260),(833,1035908187637710950),(836,1008886589873487968),(837,1860053722890649650),(838,98965845491844),(839,136901815623861),(840,9445872477612233072813),(843,563017031751532604),(844,140754199961781),(847,70730683699002957085638806),(848,1860034478551121942),(850,1099004218328064164),(851,1117012568181407864),(852,2809977),(854,227053513662502),(855,1040455772025577638),(861,869283249304879120),(866,9003051565391419875461),(869,8120967260),(875,8389599329),(882,1040455772025577641),(891,1153058410315161784),(897,1139543212245663940),(898,711649014467035166),(904,1697904892972613687),(908,8188272750),(910,8523224525002509770911),(912,131957302001805),(914,8389599342),(916,97314899763262),(917,1544768760739938326),(918,1153054011597381808),(920,1153058410180567209),(922,175926223011871),(924,75564874335441879613825181),(926,23624032353),(928,6789217067426303516838),(929,9445818464106740195533),(930,1031425481885687955),(931,9445818463007295275182),(933,77380587633869977577595037),(935,8449437548707872874653),(941,66524816048159),(954,131956831846511),(965,9335137994716412084412),(966,9002839869819446435973),(977,9335174030110769250488),(988,131956697628793),(989,1099008066954502340),(990,1080989267109290038),(992,1135039062794535033),(994,131956831363173),(995,130857387614374),(997,47832917008406),(998,117658684211351),(1002,1116972980930379896),(1004,68916889132195395157622941),(1040,1080990366620917814),(1041,18858385500),(1042,9076653869361651949718),(1043,846777897163497605),(1044,25636610110),(1045,73753182891143742732312757),(1046,22951944214),(1047,14021056788619290443844),(1048,25636266046),(1049,4990076947966431863398354908340374),(1050,1112492474403037348),(1051,3383607),(1052,7932955736241568268438),(1053,3416445),(1054,563017030140919868),(1055,563017030879158364),(1056,210015110045727),(1057,1720442135448969278),(1058,18858303510),(1059,194067963502614),(1060,188570405363734),(1061,188022327238678),(1062,3383679),(1063,6936696435076882391180),(1064,70730204196258027511496836),(1065,3911083585281550991366),(1066,1121502422705283250),(1067,1067452076055724132),(1068,134702322122872),(1069,1157564209166024768),(1070,9335178538107838931125),(1071,8633945526239057166495),(1072,3137657),(1073,22951944259),(1074,9150310206077084893214),(1075,209461327659056),(1076,2892119),(1077,67077592064092),(1078,549501283859177552),(1079,27716960318),(1080,619044377583625478490983645330),(1081,7932928714643804070023),(1082,3416405),(1083,9335151512112632447172),(1084,74357461319993473558184070),(1085,23690330174),(1086,1108012517094514854),(1087,3514721),(1088,5213094309532466471032427897823368),(1089,21542740048),(1090,25636610158),(1091,1927609368179343420),(1092,1040429932092973222),(1093,2891897),(1094,3579060207452061687830),(1095,9076901570639759335590),(1096,210014908719159),(1097,210015110045751),(1098,210014909112423),(1099,66524816064560),(1100,1026943868463800416),(1101,68723839205407),(1103,135802304004277),(1104,8633945523490613698722),(1105,175926222970928),(1106,77380144655277889508679840),(1107,16712114300),(1108,210014103388211),(1109,9445872508951536042172),(1110,1153060608666992819),(1111,73752924452056035795288233),(1112,8120967248),(1113,262470492037476332793191841836),(1114,16980549752),(1115,8449455565305607004329),(1116,1098981675520925843),(1117,968383332164452484),(1118,846777897163530409),(1119,633898146528692003997742284960),(1120,9445872513898734166197),(1121,3449175),(1122,9445872513898734067869),(1123,74357461319984127709347974),(1124,210014305050686),(1125,126459139006531),(1126,9445872508950931939516),(1127,9445872508949925167261),(1128,105565935476894),(1129,1071983718196240553),(1130,1139511873076895901),(1131,3137857),(1132,60477502111792),(1133,1153058410314768553),(1134,101166412488840),(1135,3449209),(1136,633901773785977887723682726069),(1137,1139547611433148600),(1138,25636331582),(1139,25636094003),(1140,1121523316177813670),(1141,1139536614974398628),(1142,9445872513899069612189),(1143,9445872508950126370985),(1144,1720563079982800927),(1145,7932928714643804045462),(1146,8892199939422498898056),(1147,117658348609669),(1148,8523224525002509721750),(1152,208915598770236),(1153,1396151622304153638),(1154,154485746286640),(1155,7121289990348647751840),(1156,1396149423549374502),(1157,5213203265182545509298726564601992),(1158,74357940935341591244529842),(1159,3210102794234831880214),(1160,3137879),(1161,9445872497403912192181),(1162,175926222913567),(1164,3911115110478942584838),(1165,76471568700152851159310493),(1166,623995533130319274531454812356),(1167,9335106447525834768546),(1168,9335169515514481582200),(1169,9150553435095270719608),(1170,76473745654667421699965096),(1171,136901480063140),(1172,9335151505515361181892),(1173,864795044452089920),(1174,76473634987712128386293907),(1175,9335106447525364908189),(1176,8633945525139679756445),(1177,67076719607870),(1178,1031425482020004004),(1179,75566866777478066511241399),(1180,210562987032656),(1181,102767697741326871419387986),(1182,3121495),(1183,3514711),(1184,2810167),(1185,170427993604127),(1186,25637642302),(1187,616564868735153834017265303702),(1188,436899747228958790),(1189,68725987008582),(1190,208915598770268),(1191,131957435982001),(1192,5192876282482411811793592221188253),(1193,9076694401758298259591),(1194,5192893616363044901254203937390749),(1195,436899745752399932),(1196,22951944262),(1197,1153060607526084765),(1198,131957435981998),(1199,127008962699430),(1200,1445724208050831420),(1201,5192876272810673208979631618916509),(1202,1139536614974202029),(1203,633896029395834128106291191965),(1204,5192893616363044919269152202686623),(1205,193521630584849),(1206,26642759686),(1207,1121526064957112516),(1208,9445602263833815408807),(1209,9445602263833211363488),(1210,60477501997087),(1211,9076870067985174544455),(1212,1098981675453817001),(1213,1130537659506557109),(1214,153934379532305),(1215,4746561749540568281227065086435473),(1216,5192923329947815094563755007525026),(1217,9002857885867559002276),(1218,1116968032187777040),(1219,9150242661430939549736),(1220,1783483730447679532),(1221,14610298737421724516418),(1222,9334921796642577686697),(1223,8633927506343123763357),(1224,1098981675722277045),(1225,1139536614974136484),(1226,549501283859177564),(1227,1130537659506532516),(1228,76473634987712128721838227),(1229,1098979476296319149),(1230,77380144655275690485457056),(1231,71333560125763489279221905),(1232,15053020599040051101762),(1233,125906363785385),(1234,123314603042287727034376258),(1235,11437445230550092947487),(1236,279253416017051656),(1237,9445818459157528420528),(1238,115461492400044299980554362),(1239,75564874335441879278280861),(1240,846825343151766333608108015703),(1241,25703407638),(1242,846777897163235461),(1243,68727597662268),(1244,563000535318757431),(1245,186930197921874),(1246,153935319212039),(1247,1108012517093662791),(1248,828755251310133381),(1249,9335178524911887360157),(1250,68725315657759),(1251,1026940575633997924),(1252,1022420481855627428),(1253,72544293960510362747142301),(1254,124806919266468),(1255,1153054011731746992),(1256,127008761372838),(1257,42540427933790804778689814218281549996),(1258,125355601207437),(1259,131956697145385),(1260,131957436039345),(1261,9150296698028592652343),(1262,7674638256169192398983),(1263,4990076947966727015808234675257494),(1264,1031425481885761669),(1265,9076874545743393079471),(1266,9076626847213997645974),(1267,8523251547150365376687),(1268,8523251547150365401238),(1269,9076626847213796245567),(1270,8117414159882596360325),(1271,210562315862038),(1272,4501397412237050896406),(1273,4612077876679308206102),(1274,8781650092015765151889),(1275,5192876282482411811793592086970527),(1276,1099010815599329485),(1277,9335106449725394895010),(1278,1117019159479066665),(1279,1108016365720871110),(1280,66524815949855),(1281,1121527164602982497),(1282,436899747228958742),(1283,633901773527669423098173849757),(1284,188024743452694),(1285,6510305342),(1286,968380035039142047),(1287,74961333785352945877303326),(1288,136354743590953),(1289,1080989266169765928),(1290,23623114843),(1291,9002880406064719110308),(1292,1080994217999442092),(1293,1652879341253935148),(1294,9445872510600199241915),(1295,210014103330847),(1296,9150589481488032718968),(1297,981897982156210240),(1298,1720545485649223727),(1299,7674638256169058181253),(1300,9076667383459068944534),(1301,210014908669983),(1302,1139547611097129129),(1303,1396149973036711967),(1304,8523251547150365376678),(1305,193522435891280),(1306,66526292525078),(1307,9003042540049418068132),(1308,229256563884124),(1309,1711436585461653596),(1310,210014908588079),(1311,9445872513898734157888),(1312,25635987503),(1313,74962403692009473789198500),(1314,1139542110049312935),(1315,9298127387684947132540),(1316,139101174423733),(1317,76473782561666368001245357),(1318,9445872508950931742893),(1319,14832050273),(1320,9482446177196128600118),(1321,9003096601389706944685),(1322,9445872497403912167588),(1323,175930249584699),(1324,3129451),(1325,25636094011),(1326,25636118587),(1327,227054990057510),(1328,175934544551998),(1329,1720568579890094159),(1330,14905446628855839596585),(1331,1153058410180960440),(1332,108312969494662),(1333,76473782561670216627486877),(1334,175926222913583),(1335,7932969250889076744342),(1336,65893578449967793822720146),(1337,9076883578784056795311),(1338,74356870862035935812698271),(1339,210014103388219),(1340,564563529583912254038936363153),(1341,1099008066954502308),(1342,8389492833),(1343,68727597809726),(1344,28991823964),(1345,981902380337037398),(1346,614081130122138649675026276472),(1347,14020088513049064382509),(1348,1540278906820018231),(1349,563000535318749215),(1351,563003285909807159),(1352,67074571878460),(1353,7748142939086975578280643652861996),(1354,186923151482948),(1355,136902083264576),(1356,1139516271526060096),(1357,106110993170499),(1358,66526628167748),(1359,3088695),(1360,1396163716931960863),(1361,1040457421293019305),(1362,25636487259),(1363,8389509217),(1364,227054990114871),(1365,188570606690326),(1366,1720563081526566943),(1367,188022327492639),(1368,1121523316177100897),(1369,20871569430),(1370,66526292484127),(1371,4095474447230379024390),(1372,1035953270835585078),(1373,3375225),(1374,3911007013090755969030),(1375,1139547611432755381),(1376,74356059178275094828277929),(1377,152464114477142015958780054190553332850734),(1378,9076870067985376010409),(1379,72846488530926476014780590),(1380,1108016365720846543),(1381,1008926177124515936),(1382,130857387729111),(1383,3506297),(1384,9445872508951536083120),(1385,633901773675279406684966453404),(1386,9445872506202152771741),(1387,71939720383737310022566057),(1388,62871263855893024783581320),(1389,9445800424966601416864),(1390,9002857885317668872356),(1392,1040455773166313607),(1393,13503521126143398363185),(1394,1153059510028239032),(1395,188022327394359),(1397,1071983720276615337),(1398,130857387212871),(1404,1121526064957112529),(1405,73753182891143742128226472),(1406,20771479616327491572077834781940203566),(1407,819750800968704151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695797,get4 s2695797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf62d3842f15a9 0x22ca23ec13b0489 0x10842ea44ab8732 0x171419c83ee895b) (w 0x9f417b433985da 0x141213ec21d0506 0x2212141c5a3085e 0x12be1f583ef873a)) (q (w 0x2241d380670691 0x158c34b434986b6 0x12f42bb43a78836 0x136e1568a988963) (w 0x14162c6855f0b21 0x161607e81090e11 0x872078c0c901e1 0x5741b0459f8b86))) (q (q (w 0xa5c25845d58ac2 0xab42d383128963 0x18261ce85048bf7 0x26b230dc1590911) (w 0x66231cc5250abe 0x96c16f82e3022e 0x1a2a337c07504b2 0x205a253c4a9094e)) (q (w 0x28aa254c4a3129a 0x159c1b0467f8ad2 0x1cbe1698a5a8d17 0x1d9e2b4827b0b29) (w 0x262a22cc61708b1 0x1baa211c4230836 0x11aa3c0c7eb085e 0x70c03247998982)))) (q (q (q (w 0x1ebe28b85748387 0x1d2e36e874b0f05 0x1f262d185a50f4d 0x1f4608c811704ad) (w 0x217a0ccc0750331 0x1d434f47e380ea 0x1fc603a88328d3f 0x242a3fec07512cd)) (q (w 0x1d41c2480780ea 0x204603a892e870b 0x247240ac075131d 0x1d432c481980ea) (w 0x20ce03a89308cb3 0x25a242fc07512c5 0x1d445f489d80ea 0x23ee03a89f6917f))) (q (q (w 0x247a47ec07513f5 0x1d44ef48ff80ea 0x2603a80089217 0x7e248bc0751301) (w 0x1d400741f980ea 0x4e03a8012801f 0x762104c0750411 0x1d42ef41d980ea)) (q (w 0x247603a89548bbf 0x25fa428c07510a1 0x1d414f491f80ea 0x228603a88a0853f) (w 0x19721e3c075078d 0x1d4231465d80ea 0x24be03a894688c7 0x2b5a498c07512a1))))) (q (q (q (q (w 0x1d4310494780ea 0x1886155864e80eb 0x1a324a8c7910dd2 0x2bc12a49558012) (w 0xb1e163861092c7 0x19e214cc5bd0531 0x19c22dec0090026 0x3c34149678026)) (q (w 0x1bc24b4c0090026 0x1ae24bfc7b101fa 0x1896312810101fa 0x1ae615581091149) (w 0x1b52495c92b045d 0x26062c286e90206 0x25524c7c1470cb1 0x19624aac013001e))) (q (q (w 0xc220e7c12b039e 0x19324d6c7e31142 0x274a4efc0090026 0x228448b810b0ada) (w 0x17ec45281f30d22 0x22822fdc543055a 0x245e189830d05be 0x259a02ac055003d)) (q (w 0x8d24b3c009001e 0xd6a4e9c119022a 0x194a4fbc3c1067e 0x27ee2a286538256) (w 0x1f3608b87cd04b5 0x28ae0fb82030331 0x40c37f4a8d82f2 0x15140958adc9533)))) (q (q (q (w 0xbac174819895ab 0x2b5e29189ae85d3 0x28da56ec4291445 0x158c2024a378256) (w 0x158e00789de880b 0x6622dec00f0b79 0x87c47c49df85be 0x23e429a86e495bf)) (q (w 0xbb41cb836095d3 0xc642268a1506f6 0x1ed446a86e0872f 0x1b943414aef8f12) (w 0x2bce0a78a3095e3 0x3744d6c0c91359 0xe3c105805e95eb 0x1f8c57a80db0612))) (q (q (w 0x2a643c8438f935a 0x17ee2d385fa935b 0x23024b1c14d12c5 0x25ee2a182ad12f6) (w 0x1ae254cca2b02f9 0x22840bf46b98b5e 0x66257ac12b0216 0x7fc3f14af78ada)) (q (w 0x277e17189de9603 0x2c0e2a185f10bf5 0x50a582c8c90ef9 0x147430141438bfe) (w 0x4bc11a881505d2 0x17fe10f8129104e 0x180e05480af0d11 0x1bd2578c32515e1)))))) (q (q (q (q (q (w 0x17fe00386450bfe 0x2c1e40688d50dd9 0x2c2640188d50dd5 0x153c551895d1589) (w 0xd441128a98958b 0x2a660a78ae911f2 0x2c2e2d183c308a9 0x1cfa48ec5af1239)) (q (w 0x20ca586c11911f2 0x217e48b885f03e6 0x45438f89270e99 0x2bc05487d4961f) (w 0x2c4e4ae84849623 0x257200fc391003d 0x11c412a839183aa 0x2ba60a78ae911f2))) (q (q (w 0x21fc416839707d5 0x242a1cbc3d9127e 0x266e10f899b0cde 0x196258ac1a50531) (w 0x27c4f94ac19582 0x2b0610f8ac093e7 0x21a6416886912d5 0x1b940ea8a9912b9)) (q (w 0x96c29a825508e2 0x2ac43be4a998a96 0x264a44ac8950b22 0x22f41c74ab1824e) (w 0x12121c7c2ab104e 0x109c3534b1789d2 0x2c6e21d86a69633 0x1432585c43b1615)))) (q (q (q (w 0x23fc2c181f709d6 0x2c76555882c8a1b 0x2c7e20a88c50de5 0x1bca590c0a51639) (w 0x1d343fa85fb0212 0x1ad44a24b238f66 0x20b4502893f163e 0x8342d2830b057e)) (q (w 0x26824a2c2ad07b2 0x137c12381438286 0x166447388c909ba 0x1d3407e838e89bf) (w 0x9c1234b1f8de6 0xb6447384df01d2 0x17d435a8b1f0e2a 0x20b4330893f0b9e))) (q (q (w 0x9e4a2881b02c6 0x281226fc0890da1 0x2c8c3d9802707b2 0x168c0494027903e) (w 0x2c7e2678198928b 0x22dc4e489930331 0x5ec0bf81c711fe 0x2c8e095822e916f)) (q (w 0x2522592c1f502f9 0x13642424b27883e 0x4ac46e88b69653 0x6be02581ae916f) (w 0xd8c595c33306b5 0x121c0e689d900c6 0x12c0a88121068a 0x884091819880c7))))) (q (q (q (q (w 0x2054596c233045e 0xd142818486965f 0x2a22598c1510242 0x2b9442e4a89866a) (w 0x199242ec53f0b42 0x1eac41388b900c6 0x105426d885d0486 0xd5c4034ae58a7e)) (q (w 0x12de25b8afc900f 0x274c51b8745063d 0x109c21680128e8b 0x1b741598770946f) (w 0x29458e877095fb 0x202a59ac76f1667 0x241405f4b37890e 0x2ce605287ca920b))) (q (q (w 0x143242fc10910bd 0x10b458c43c38786 0x130c196846a8a1b 0x2cee156889e9633) (w 0x2cf613888e30486 0x255257ccaf90a21 0x121a59fc4250856 0xcbc2354b4189b2)) (q (w 0xcbc00f8b43825a 0xba4497401f825a 0x24f649e882c925f 0x19c24a9c9530641) (w 0x113a5a2c0a9015e 0xc0c0884b478772 0xbac12f41119142 0x2d2e0a78ac51693)))) (q (q (q (w 0x14424edc9db0f39 0x99c42f4b4d8792 0x2d3e29e873090bf 0x2d4608a811702ed) (w 0x53c372835102f9 0x2d561ff879096a7 0x9525a0c3351681 0x53c5758ac503aa)) (q (w 0x2d660f782fc96af 0x20b25adc06d0111 0x220c5ac472b8e56 0x153c5a548838772) (w 0xfa422284009697 0xb0616082c696bb 0x15044a2852d07e5 0x204451580d8858f))) (q (q (w 0x2c5c0cc40d9854e 0xba412f8535044a 0x277c18542a78a9e 0x2516133820d0992) (w 0x1fca5afc05102fd 0x31c4384b6187fe 0x10c456e422b8456 0x4541f9874890e3)) (q (w 0x29c4f78a1e95bb 0x1ff4580830c93df 0x165c0674b0181fa 0x6600c80da8b2f) (w 0x15fc26781350456 0x10a429d896f08da 0x8e4229891281b7 0x22a45174135855a))))))) (q (q (q (q (q (q (w 0x82418786fd057e 0x180426c84e911fa 0x25f435f821107a6 0x24fc2e785eb0d6a) (w 0x1dbc052882d0cc2 0x1442115c5a10e3e 0x11a41a9801d040e 0x14ec260845b12de)) (q (w 0x25f435f44538b42 0x1b7433081050bd6 0x15fe3b780a5105a 0x72300c5c51341) (w 0x1a044b784690562 0x22a61378b3a803b 0x1222489c2d90e55 0x28fc09d8871074a))) (q (q (w 0x164428b855f121e 0x280c34c84d90f12 0x28be37083d908b6 0x24624cbc9d5132d) (w 0xed450a80450762 0x19842f580bf089a 0x28fe416858f0cce 0x2bbe3c4826515dd)) (q (w 0x2bbc59dc0a5147d 0x1d5c3d082430f62 0x121a5b1c85b0ae6 0x2caa5b2c33f09ce) (w 0x8ac3c14b678062 0x15fc249849d0efa 0x10544dd80da8457 0x225437e855f0b12)))) (q (q (q (w 0x116c22987830c1a 0x9a42bf83e907b2 0x196c43a82730ea6 0x294416893f0d6a) (w 0x157436e82b30b7e 0x36e2d083cf0a76 0x250c3c182090df9 0x36c3be8141092e)) (q (w 0x173c38f86dd0566 0x19842f5897d0d7e 0x1dec2df80a5105a 0x9a413987530456) (w 0x16841e7853b0aba 0x8ae4d7819881b7 0x1ea449f86b5145d 0x1d5c052849d105a))) (q (q (w 0x1ec434c88db0f12 0x2b9450244538486 0x15fe13883d908be 0x1ea43298357116d) (w 0x2945b182710afe 0x1dc43d584530a76 0x1dc42b98aef01b6 0x16044e4445381b6)) (q (w 0x22dc1ab846d08d6 0x1ea446d82710256 0x114c24b848f0eae 0x14ec3b882430f62) (w 0xffc3af40db81b6 0x15fe1ff877888a7 0x216e06d885b079e 0x36c42d83ff0f4d))))) (q (q (q (q (w 0x5c158813881b7 0xafc09d830b02ee 0x1cae1ec872b121e 0x1684260820d15f1) (w 0x26ee59e88e090b7 0x28be2a388a90ef9 0x9cc3a94ae581b6 0x22a43a94aef84de)) (q (w 0x250c23b859a9153 0x1ff418586fd057e 0x145c36e871f0566 0x1ad433085cf0e56) (w 0x834052882d127e 0x123c22f85a10f06 0x168415689ba88ef 0x1cac23b876e8e57))) (q (q (w 0x2bbc22f854b1152 0x11de06d8ae50926 0x72454c2ad0465 0x125c3bd878310ae) (w 0x149c292853b0ae6 0x9cc1378a2f0b42 0x7613782730ea6 0x1684292874b0ef5)) (q (w 0x125c295853b1152 0x1d4a3a5c01d145e 0x215e295853b1152 0x1b72395c72b0ef5) (w 0xacc36e49439602 0x1dd44f786fd1286 0x16842a383d90e3e 0x22be15688ae8eeb)))) (q (q (q (w 0x215c395885b0eea 0x1cae29585270a76 0x1d543b788af0f25 0x11dc00e874b0e56) (w 0x36c2a5852b0a76 0x9d412187b0803b 0x1dc223bc163092e 0x1eac23b875704e2)) (q (w 0x36c2a5801d0a8e 0x90e121877088ef 0x1eac24b874b8f62 0x1dd606d801d0a8e) (w 0x151c3d5848f0e95 0x8d23a5c01d01b6 0x1d2c3d487710256 0x7423b87750eae))) (q (q (w 0x7629d80db0a56 0x36e2a383cf0efd 0x1dfa23bc26f0efd 0x123c3b2880f167a) (w 0x1a04407474b8926 0x1dfc39582ad092e 0x152c3cb874b0ff6 0x201423b855d0a4a)) (q (w 0x743d685a101b6 0x139c287401d8a76 0x1a9c22485df01b7 0x11de3a6856b0ada) (w 0x157618789af0bbd 0x244a037c06f0331 0x71c243472b814e 0xcbc099846c8e97)))))) (q (q (q (q (q (w 0x215e01c84888eeb 0xc2a42dc0270f39 0x10bc3af48af83e6 0x1e063c0849f0db6) (w 0x177c196872d08c5 0x118e23484670ad6 0x1d7c396c49f0fd5 0xfce2a083f29227)) (q (w 0x46c38d849f0e76 0x275c5094943822a 0x2374450817c9377 0x9fc296846291bb) (w 0x118e26085410d02 0x275e3f9849b0fd5 0x284e3bd849f0ea5 0x28be2cc839d0c85))) (q (q (w 0x2524333802b109a 0x2b961ec8a050896 0x2bbe3c184a10ea5 0x2ac4450807502ed) (w 0x2be622d810b0256 0x2c063b184a11011 0x20b2362c32f0d89 0x13a44e746a98d52)) (q (w 0x206c2318800967b 0x2d8e3a684970926 0x1a0420a852d1275 0x24ee2a084c11156) (w 0x10025b4cb130911 0x11de27e84771386 0x10bc4e1ca3f0fe9 0x1bcc3e98813140e)))) (q (q (q (w 0x4244e14a079036 0x270e37987d31026 0x281a3e5c2bf0f95 0x1bcc23b881b1386) (w 0x9843ce80a507d2 0x28fa23bc01d08be 0x1e7405287d31026 0x7e402f4a0784c2)) (q (w 0x10bc2b684cd01c2 0x281c3fa88ed057a 0x270c379874d061e 0x1f2c130879d014a) (w 0x206c130879d014a 0x116c4b2874d08c6 0x74400845b0eea 0x1e1445a880b08ee))) (q (q (w 0x1cac38a42bd803a 0x8cc3ce80fd0432 0x1d343798a490472 0x743c288b5057a) (w 0x9e05280268473 0x743e988130ae6 0x277c51842bd84da 0x9b410f814f131a)) (q (w 0x11dc15e879c88ef 0x8e43b5801d0e9a 0x8e600e880b0f0a 0x8e415ec2ad0f09) (w 0x5541154239803a 0x1e12115c54f04be 0xf04542472b803a 0x32c06380590d4e))))) (q (q (q (q (w 0x1e723e5c0dd01c2 0x1f4c4098a491676 0x1fd42d2881b0e56 0x1cae11c801d0b4e) (w 0x1e72476c26d0f09 0x270e04c80a515d2 0x270c3c2847710b5 0x1f4c409876b11da)) (q (w 0x15cc00e85a50e9a 0x7440582390e56 0x1cae00e8b628473 0x277a42dc5411001) (w 0x9c3ce48ed931a 0x206c106830b11da 0x9b45918801091e 0x1d343e985730f0a))) (q (q (w 0x74409872b0ed6 0x1cae24b881a804f 0x169c4c6cb5d0fe9 0xaf400e8239004e) (w 0x118c3c94027803a 0x1faa11cc7230f36 0x1d2215ec7f308c6 0x270e25081631286)) (q (w 0x58c3c184631425 0x1aa2503c9c30942 0x292411c8b23814a 0x281e50384a1093e) (w 0x2cee15982ad0db9 0xe5c5674a07940e 0x3725aec77f159f 0x1b74084830f0516)))) (q (q (q (w 0x13a42738199167e 0x1dec47784910efa 0x83423183d1139e 0x2d743a987830ef2) (w 0xe5c34d428b940e 0x2cfe3b28ace91df 0x9b44bd841515c9 0x834136830b057e)) (q (w 0x124459c823892f7 0xc2c15f88ed12f6 0x2a6c59f826d041a 0x11dc3e287fe8473) (w 0x1da4591879b15aa 0x1f6414142398472 0x1d7c36d87810212 0x281c145823908c6))) (q (q (w 0x2c5c4e787ec8fb3 0x8840cc897103aa 0x8bc11981230a6a 0x8341858543113e) (w 0x27c4d6497184da 0x12444b8497b814a 0xaf435c86ea92e3 0x196c43a89711276)) (q (w 0xc2c476897b105a 0x1f64136820d114a 0x281c145823907b2 0x17ec08486f0857b) (w 0xaf43b487f304da 0x8e6503828b0472 0x8345a8826d0e3d 0x281c11c871b0e92)))))))) (q (q (q (q (q (q (q (w 0x2b1417188ae8473 0x1dec3b7877d04ce 0x126c24a84f50ea6 0x29243aa428b9646) (w 0x208457c87bc857b 0x11dc3fc45fb84da 0xa2c15e85fb15aa 0x2c8c24d849509ea)) (q (w 0x1cec56287228517 0xa2c0c8871b0e7e 0x13d424a849b1646 0x1f4211cca070472) (w 0x8e4013428b85ca 0x1e4459e87948473 0x8e659d823885cb 0x95a35cc49b0f05))) (q (q (w 0xb8c1a28321044e 0x2b14551854f029e 0x1504133877d0d8a 0x1e0c3bd876f092a) (w 0x1ae438f8b2315de 0x1ae611c85a5004e 0x155440788ef0fe5 0x2c8c52847d98942)) (q (w 0x1f144dd874908ee 0x9c2b9845f0936 0x22be35c82390b4a 0x1fe63ff84950ff1) (w 0x17c42fd8ad508ee 0x22bc59182bd04da 0x9c35c85430fb2 0xab411c85a70b4a)))) (q (q (q (w 0x9fc2ef40278d72 0xaf601387708473 0x24aa23bc32d1251 0x143c0b9814b02de) (w 0x288c1df84e716ca 0x17ee370895b119e 0x1eaa06dc3bf01b5 0x127c3ab84910bf6)) (q (w 0x9c00e87b3057a 0x141a2fdc2bd09b6 0x66451184e9077e 0x1c9c340827f0ad6) (w 0xd2c3a546b98982 0x23fc27485070a12 0x2594233832d0d72 0x1c9c24c87ab08b6))) (q (q (w 0x2a3235cc4c10a86 0x14242888a4506aa 0x1a0447f82a503ee 0x4ac3cc84690a5a) (w 0x1ea426086b90eae 0x9c3d987270bf6 0xd5615e8543003a 0x66403a84ed0909)) (q (w 0x14942b5856d1446 0x105454e44ed8e4e 0x194c19385890bf7 0x23ac4c984ed0a86) (w 0x1eac26d845b0256 0x126c24a87570f52 0xaf41aa87b10942 0x7401387b307b2))))) (q (q (q (q (w 0x97c04c8a3486ab 0x1ec456787c889db 0x9c3d987ad0942 0x1002329c355003a) (w 0x168c00e840187d2 0x2c8c3c446b986aa 0x116c234858115aa 0x12543d487ab0256)) (q (w 0x1d5c35c87b10936 0xd5415e85430ca6 0x7600e80270f66 0x662013c27514cd) (w 0x33c27484e706ea 0x1324296856b0ada 0x92411542bd898e 0x2c3c37e82a705d2))) (q (q (w 0x281436e8099013e 0x132415e8589082a 0x21aa115ca6707b2 0x14b42af80cf09b2) (w 0x8ac2c58587082a 0xbcc1ff80270ef2 0x662115c785003a 0x15b4539858b0992)) (q (w 0x143a124c5890a5a 0xbfc24381db069e 0x204431a84e902aa 0x7414986dd072e) (w 0xffc3bc871f0efe 0x1e1400e82f3004e 0x168c4c640278456 0x2b22013c0270b3a)))) (q (q (q (w 0x71c284422b89ce 0x9e45a8026854f 0x1df215ec7390331 0xa9a1aac77b0926) (w 0x9c1aa42a783a6 0xd4c0d38510804f 0x11a21a9cafb08d2 0x149c3408afb035a)) (q (w 0x167426085410a4a 0xd4e1a9896e86ab 0xa9c502821512ad 0x1a0414986dd1022) (w 0xd4c3bc852d0a6a 0xa1c38f827507fe 0x1674492841506aa 0x150400e82f307b2))) (q (q (w 0x11a2013c0270982 0x163213acafb034e 0x142a143c56b0852 0x4ec5a04353838e) (w 0x1d4c013878486ab 0xdd609d8486804f 0x14b42b68a730331 0x194e17480f68a13)) (q (w 0x1fb235cc49d0fd5 0x157c2cb474b892e 0xec422645978a5a 0x1f2624787628f33) (w 0x22cc3ecc3b30899 0x21ae2b68b1e8fff 0x163426782e90579 0x22be4a083ec857b)))))) (q (q (q (q (q (w 0x512467c045017d 0x10d40d0816d092e 0xbfc2e182cf0bfa 0x181405180bd05fa) (w 0xe5c07c8a3f0c6a 0x1dfc0a2c01d03d6 0x9c2bf87830ee6 0x21ac2c542ff8ea6)) (q (w 0x2d222fec8110b12 0x10bc2fe486b82aa 0xf2c02c839291d7 0xe4e266832d0862) (w 0x9c3b5849d1035 0xbfc3c2402785fe 0x21ae2a7886a91db 0xa4404a840f07c9))) (q (q (w 0x2b7a04ac225126e 0x168c1e6429184c6 0xf9602889f6879b 0x2b72207c26f10b9) (w 0x15143ba485d8236 0x23be2d18ad08eeb 0x214a494c54f14e5 0xc5c195431b8636)) (q (w 0x18be2a6862e8657 0x1f32321c3190c85 0x9b456047cd8232 0x24ae1368af490a7) (w 0x2c0a48bc267122d 0x42448e493784da 0x25064e98b2e923b 0x2cb200fc04f003d)))) (q (q (q (w 0x15042fe45f18be2 0x23ae2a088ea8bfb 0x18f23f8c9d30fe1 0xc6419d4317862e) (w 0x17fe13185fe8677 0x4421c7c26d071d 0x15143a24111860e 0x12de25184b6860f)) (q (w 0x242a31ec5a51289 0x14c431c474593a6 0x73e13681ce8c73 0xf0a09ac5a70269) (w 0x3ec3e543c38b46 0xaf62a082bc8f97 0x22e20dcca590371 0x2172485c5430572))) (q (q (w 0xab449b485d8a82 0xe3e07e838e926f 0xaf24a2c09f1409 0x151c47142bd9022) (w 0x1304415868092df 0x141c0e6819892e3 0x2acc122497b8a22 0xefc4b2897a931b)) (q (w 0x2ac40cc497b8a5a 0xaf615e852d0ada 0x6642cc822513d5 0x113410081f509f2) (w 0x14433386b502fa 0x20b435f858f127e 0x53c574809910d2 0x2702434c7830e3e))))) (q (q (q (q (w 0x258c054868d025a 0x6241758147125e 0x166215ec71f057a 0x199c35a844d09f2) (w 0xafc416858f127e 0x53c57482570132 0x22dc03144f9843e 0x242c41386790096)) (q (w 0x4ac1f940638572 0x10de21b8b1a92c7 0x25924c9c52d0b19 0x9fc34081990a5a) (w 0x26b628381cd11fe 0xba40cc856d0129 0x116c435896511fe 0x27f44f5c21f0a86))) (q (q (w 0x71c0ad49f78e9a 0x23ba503cb6501b6 0x26fc2cc49ad935a 0x1bbc51f86da948b) (w 0x1ba446a86f10dc6 0x266c47188d50132 0x14ec587854b04ca 0x281c00446e385fe)) (q (w 0x2c842de46ef8006 0x281c018835a8b7b 0x1bbc199833f16ca 0x11743c94a3f877e) (w 0x2946052845d8eaa 0x28fc5288b1d08b9 0x167428c895b0b7a 0x2c8436f445d803a)))) (q (q (q (w 0x130413f897a947f 0x256c22e85bd0d02 0x7451f82b90a32 0x2c84391427f8b3a) (w 0x1e6a13fc01d04fe 0x1743cb8755028a 0x9fe00e827f1642 0x2d5222ec6b90ebd)) (q (w 0xbfc371827f1642 0x11c482427f803a 0x78c3b3818685ff 0xbf417c81dd0a33) (w 0x4ec532816c8b7b 0x2f4051825f0b86 0x3ec36846b98132 0x10542f580e112fa))) (q (q (w 0x1b8e1f68a050cc2 0x1b8c35c854f073d 0x1f4c409880113aa 0x25221cfc11d0ed6) (w 0x16340b6841508f2 0x1ae42e1852514ca 0xeea05ec0bd0146 0x14144be844d09c2)) (q (w 0x105c20e85eb0cce 0x2814330858f082a 0x202c05e83d907da 0x1d341ec83e913d6) (w 0xb1415f8605116a 0x1e7410f82d10e2a 0x18d435a85bd0596 0x13043c28573072e))))))) (q (q (q (q (q (q (w 0x1f4c00e81451036 0xe7c0998b111026 0xb143ce8715043e 0x16f415f82cb05a2) (w 0x1ad415c8a43023a 0x1e1445a86350c0a 0xf642b986f3072e 0x74179876b1026)) (q (w 0x264205ec27f0fea 0x2d6208ec543054a 0x35a0a2c3b90bca 0x162c52a856d0362) (w 0x22bc55040d792b6 0xffc05e427f814e 0xe7c0138800873f 0x10bc06b88c4804f))) (q (q (w 0x265c53540d78572 0x10bc2a189cb01c2 0x16f606b85a30572 0x740f582d105fd) (w 0x41c38a86d1013e 0x168c40d85bd01fe 0xe7c3b580bd01ae 0x9e1cf86f3004e)) (q (w 0x3da06bc09f13e1 0xba421b80731622 0x9dc06b871501fe 0x4cc26682330d4e) (w 0x29542c585310abe 0xbcc15c88c512b6 0x23ac00e87850312 0x2f41ec86f3085e)))) (q (q (q (w 0x9c2a0839f0e9a 0x41e58889f680e7 0xe4c3e581cb0d4d 0xb2c05282ff0da2) (w 0x6641e381070f3a 0x32c06380c90faa 0x1d341f480ff01ba 0x32e15c842f03d6)) (q (w 0xb4417e83a31059 0x32c38a4107813e 0x290c0988133020e 0x9c2a086f30572) (w 0x1dac2d387b303d6 0x2f403985a31036 0x1dba013c8ed073e 0x14ec01387311642))) (q (q (w 0x123c3be4073803a 0x1dbc2a5826b10d2 0x2ccc2ce8783004e 0x1dec3bc82f300e6) (w 0x2d3c59a4073803a 0x2f6013801d05e6 0x24bc4b6819b1311 0x232404c80a3059e)) (q (w 0x22543be8a050ad2 0xaf435a8869082a 0x2cd41cb854b04d6 0x1c7c05e859d0f06) (w 0x1b741ec87730efe 0x1cc013801d05e6 0x1ad458240738ef2 0xe5c16888690f06))))) (q (q (q (q (w 0x2cd42a5826b145a 0x1cc37e801d05e6 0xffc3bf80270ef2 0x1b7c15c855680e7) (w 0x2f61388a2d11c6 0x32e3cd88d50de1 0x232427c80510d99 0x199c35a817d12d6)) (q (w 0x163c49f82bf0392 0x2640a383ed04ae 0x23543a288ff0dd2 0xf642a58979043e) (w 0xbcc29d827113a6 0x41e0138073003a 0x1e54095848f0f25 0x1b7c15c8063045e))) (q (q (w 0x9c405e80cb020e 0x74590802700e6 0x1ce3c2806387fe 0x98c05ecb210f39) (w 0x1cc0318027003a 0x2c8446a879c804f 0x7401380630de6 0xb2c2cc402780e6)) (q (w 0x1ce47f85f080c7 0x41e326849f0cc5 0x72e37d849f0e15 0x122c3b084910ec5) (w 0x1d7c24c87ec857b 0x9c2a9840085ff 0x125424c8768873f 0xf1e52c83968747)))) (q (q (q (w 0x143c19a81c909d9 0x153c0aa84e9090e 0x133622287808917 0x92447f83d10915) (w 0x150c15e854f099a 0x168c0138943043e 0x13041e889ac8493 0x9e44a185a30492)) (q (w 0x154c00e82f304ee 0x1222124c39f004e 0x94405480af0642 0x116c3ba854f13d6) (w 0x1c4c25086fa89db 0x155e4e1871a89f3 0x2ad458084ed09f1 0x9dc12489bb0746))) (q (q (w 0xbcc2a983e904f2 0x9260138557003a 0xfac22083550b31 0xb2c349884d0b1e) (w 0x14141ce81b88883 0x157c00e83d907d6 0x11dc56544ed8b1a 0x15a622d85410456)) (q (w 0x13042a085fb0b19 0x1e541658a2e8b7b 0xfb41f5802b109a 0x742aa86930b1e) (w 0x1e6a2f2c02707b2 0x1e4a2fdc7550942 0x9a35cc755093e 0x1a4428846e39426)))))) (q (q (q (q (q (w 0x87c24581990992 0x9242ab86e3023a 0xe7c1e885a3057a 0x13a41ba448b804e) (w 0x1c440cc8245066a 0x155c2668a4d014a 0x155434e85cf057a 0x1ae4165839f0b46)) (q (w 0x284c08e801d0916 0x16f208ec249004e 0xc9c4b288ff0a12 0x153c260854108ce) (w 0x13b21bac45b1252 0x163c27a819b035a 0x29ec2398693109a 0x119c19383e7082a))) (q (q (w 0x474260854108b6 0x155434a887507b2 0xae4304448b804e 0xfb401586df0676) (w 0x1104280841d14b2 0x1a4c426858f07d6 0xf641f3841508e6 0x742aa869510ea)) (q (w 0x227c2b444cd804e 0x133437482b9050e 0xdd423383270492 0x150422d848b15f6) (w 0x9c2ab811d0982 0x11d43be437587b2 0x149c29a82588917 0xc9c0d685bc899b)))) (q (q (q (w 0x1334233846915f6 0x213426085410c72 0x1d52276c5550d26 0x13b416587950932) (w 0x9242458599057e 0x26442683eb023a 0x1a4c2c7837507da 0x9c1ec801d0aaa)) (q (w 0x119c293899a8917 0x13042a082490aae 0x163c1f68099023a 0x9c1ec85550d26) (w 0x126436d44ed8916 0xc9c2de82b9160e 0x9242b9863909da 0xfb404c884d023a))) (q (q (w 0x1554349858f06ea 0x122e245802707b2 0x126423a80630ea9 0xfac18c848b0bca) (w 0x1a4c2c7884d06ea 0x9c00e83d90aaa 0x29ec0d68afa8633 0x76c20841ad88b6)) (q (w 0x21d449d829311de 0xc642d185550d2a 0x9c00e83d9023a 0xb4452283ea823b) (w 0x9c08e8aee8633 0x27ac18c84f886eb 0xfb42fd80990a9e 0x155c1ec83e90882))))) (q (q (q (q (w 0x26ec1d18b0108b6 0x21342c78375023a 0x9c00e85550d26 0xc6659185fa823b) (w 0xdd63bd84910ef9 0x1662245c8990fd9 0x14d426c825f057e 0xcd404c8489090e)) (q (w 0x163c42683eb07da 0xf6455d84ed8a9e 0x1dba280c14f09f3 0x14041ec85550882) (w 0x76013801d023a 0xdd2220c2cb1551 0xfaa00ec027003a 0x21341e3450188ea))) (q (q (w 0x14262aa86930d36 0x1b722abc0270ef2 0x168c47781f711d6 0x47400e885d0aae) (w 0x150c039401d89ea 0x53c27c80268aaf 0x124458444f9823a 0x155a2b4c8d50dda)) (q (w 0x28d419a82cd13a6 0x150c148854f0132 0x9c08e801d04c6 0x23fc50e81988b7b) (w 0x124439f45e58a86 0x16f42b446098e76 0x47400e82630ae6 0x2a241724569804e)))) (q (q (q (w 0x64c0fb84e9128e 0x2c8c36f42e588e6 0x1b622dec027085e 0x1792141c1150506) (w 0xf642de8a4d05ca 0x1a4c2c785a3088a 0x9c2b4811d0aaa 0xa0e00e839f0506)) (q (w 0xa0c2b48b231571 0x241924283804e 0x1a041e1800f0026 0xfcc212842b0a5a) (w 0xa0c095885d058e 0x13d400e839f0b46 0x126c584401d823a 0x1fe2065c2630196))) (q (q (w 0x14842c442838f8a 0x2c8c3de42c78a5a 0x15cc11d80ca85cb 0x7408e82e50f72) (w 0x126c37840cb804e 0x126c38942e58dd6 0x126c39d439f8e16 0x75456243c38e92)) (q (w 0x1e0c24a877c884b 0x7401384f90ad3 0x16f6591876e89f3 0x43a27cc02709f2) (w 0x884111831f00ea 0xae411b86c50a56 0x4ac2a087230dbe 0x268c22d8ab113f6))))))))) (q (q (q (q (q (q (q (q (w 0x47406584f91646 0x2c8c410410f804e 0x47406584f91346 0x76013801d021e) (w 0x1222065ca630371 0x12743bd410f92ba 0x6e61ce8642823b 0x13e621a8a6505f9)) (q (w 0x2a62321c4a10f61 0x53c239826b161a 0x1ae60e481988d23 0x163c42684d90225) (w 0x113419a8667090e 0x18f428845cd8b9a 0x11c44d8463d841a 0x164415f84d9090e))) (q (q (w 0x153c27685151062 0x1b92276c84d0b1e 0x17ca36cc3250642 0x1b6412682e9024a) (w 0x2baa126c0af0152 0xa2c3e64425884a 0x13b60a784ec8517 0xafc24685351461)) (q (w 0x44c418833509b2 0x163c42683ed07e2 0x25dc1f5448d8a9e 0x1b8e2cc883109b2) (w 0x155426c8aed0e21 0x11f4052884d00e2 0x2aec038c0a5106e 0x1a841aa811288fb)))) (q (q (q (w 0x2942c7884d15ce 0xd5605486d88227 0x16ea36cc0a3119d 0xf041d645bb814a) (w 0xfb21d6c06d067e 0x190c3ab471187ba 0x20e03380828c87 0x29ea34fc9df0d3d)) (q (w 0x13040d647238a82 0x1e06052897c835b 0x24a3e2c2730ded 0x29c406f47cb8ad6) (w 0x2494296882a8f9b 0x130404987a31156 0xb3c0ee82fc8f47 0x136e26d8afc8ff3))) (q (q (w 0x13962c881c509c9 0xfac1f6802b0675 0x1d5c2d287688057 0xd0e2d283428677) (w 0x23d2415c3c116b5 0x110434942a7854e 0x11e41f844418aaa 0x1ea223cc58f0d42)) (q (w 0x1c2350c7ab0922 0x21bc34940718596 0x98c2a783d49063 0x16943d943d5829e) (w 0x2aac50448378b3a 0x1d5208fc0a5023e 0x139c4ff48698596 0x3362d780cc90df))))) (q (q (q (q (w 0x1554349884d14b1 0x22be1fe87e09133 0x226645788991025 0x65a25ac4b514f9) (w 0x16a440e4197827a 0x147c56b48af8fee 0x120c01e815a916b 0x14ac4d748cf890a)) (q (w 0xa742ef48eb8a4a 0x267444e88fb11db 0x9c4ed881e91eb 0x15d425c8298804f) (w 0x23ee2b0841b0af2 0x1d72482c49b0fc9 0x12843f249258942 0x24be01e825e9253))) (q (q (w 0x1dda158c2b10b15 0x1474447493b803a 0x250e24c87de911f 0x1f9a4a3c01d0e65) (w 0x98409a494987fe 0x1f7424f87e6826b 0x217c37349658eba 0x742d383f90e66)) (q (w 0x74399813490bf 0x15040d68462826b 0x127c3f287df0fba 0x1d7439984a10932) (w 0x169c1ff87e7003a 0xfe400e813510be 0x6b600e8a82826b 0x153442fc4950d05)))) (q (q (q (w 0x25ee26e859892ef 0x265e4428b4107d5 0x2cc41c817304b1 0x3420b9c55105d2) (w 0x21ba068c56d0542 0xeea150c54d067e 0x6ea0f0c1df03c2 0x6ee44b8555153e)) (q (w 0x2fc10d80231579 0x17ac0dd8241048a 0x8e2aa869d0b9e 0x1e3a0ddc8611449) (w 0x16ac45f486f803a 0x17ce13585f2935b 0xe061b18381158d 0x26c613686590be1))) (q (q (w 0x12224e1c01b0eb9 0xd044e5c1170236 0x2d424edc7330a9a 0x276c39f49eb841a) (w 0x27de249866293e3 0x1c8a4ffc4970c99 0x130423747238982 0x11be08d81150a82)) (q (w 0x1a92504c48f0cc5 0x11a426a811b022a 0x62e08d81150316 0x62a352c2d314ed) (w 0x12544f84a1d8a7a 0x4400387d5003a 0x126c3ea49f1801a 0x28b60068011000e)))))) (q (q (q (q (q (w 0x1cec38f85450315 0x1cee4f884f5145a 0x19da4f8ca390d29 0x28be00e8a2d87fa) (w 0x28ba51cc11f0cf1 0x287400680070022 0x151c08780ce943b 0x2874331848f0e7e)) (q (w 0x1c00884f50e76 0x64408d8117001a 0x43c1ff8736821f 0x62e0c583c2821f) (w 0x45c24a89d10e7d 0x1c08787d50236 0x272a1e1c00d0022 0x62c39f851d1626))) (q (q (w 0x46c08b84f5092a 0x1c08787d50322 0x43e00e800d0022 0x3408783c30ced) (w 0x1f52087c011000e 0x46e2a4854d10be 0x1f520c5c819138d 0x2b2a1e1c3fd0aaa)) (q (w 0x120621c85990902 0x1c14240897707ed 0x79c0118099013a 0x18dc426887f05fa) (w 0xf0c34e86930d36 0xdc418a86410596 0xc8c1b2836b0642 0x79e1fe87d5021e)))) (q (q (q (w 0x7ac326849515e1 0xf0e0878321112e 0x179424a886b0d05 0x22cc0cd868d043e) (w 0x285433883b1082a 0x3bc1da844d0896 0x16dc2aa869b10fe 0x2cc1fb84391596)) (q (w 0xb3c16282d10e0a 0xc5432084f50786 0xd941b5832106e2 0x1f54179810f0646) (w 0x79c33c855107fa 0x120c0e984f083cf 0xc9427a83c38912 0x46c087836b0642))) (q (q (w 0x2822326c85f0903 0xdc432686a70a7a 0x1a0c087836506d6 0x168440c473b8902) (w 0xc9427a8a090f8a 0x46c0f38a23063e 0x1a9c39d84810d06 0xd941b8836b0c9a)) (q (w 0x120434189ff021e 0x13d424d818a8237 0x62c2a289c68317 0x214c56a418b8936) (w 0x120629e881883cf 0x123c34185470785 0x13d40d684810cc6 0x46c190831f064a))))) (q (q (q (q (w 0x43c1b2836b06e2 0x1f5400e818a8903 0x2a0c18f83250902 0xd941b583710236) (w 0x20a0c5c68d021e 0x15f411940838092 0x16d2240c5430a62 0x22242f845578aae)) (q (w 0x16ac37b457d8466 0x231a134c54b04d2 0x1f8c18445a190ae 0x6940cf84108be3) (w 0x119628984648c9b 0x2622289c53b10b5 0x19cc14b863714da 0x170c53280ef0b96))) (q (q (w 0x25b441d85650efe 0xdfa2e5c773083e 0x1b642e5437f8ac2 0x222c22745cb8eee) (w 0xde620f83790d4f 0x19ac46f85550f09 0x17ac1fe85ca8e77 0x2d322e5c73b0ce6)) (q (w 0x172c334473b8996 0x214419e80088b97 0x1a344cc8074867b 0x2b842a68ab110fa) (w 0x15a42a0845b0d8a 0x24ea03ac7b915de 0x134a39fc78707fa 0x67417c44d386c6)))) (q (q (q (w 0x192444a877a8f8b 0x19a4333883b109a 0x1872324c73f0ac2 0x65a30ec97d0772) (w 0x225408e41978436 0x1cfc2b0893f0d6a 0xb4c16b8298823b 0x107c1ec89448437)) (q (w 0x21463c2873f0533 0x1b744a287fd0df9 0xff420f877707b2 0x215e3c2873f0e3e) (w 0xe1242dc293080d 0x217e41982af09d2 0x20ca0c7c18f1051 0x1c7c42b889d03f6))) (q (q (w 0x251437e80fd0b56 0x1ddc36e841f07b2 0x215e3c2873f07fa 0x215c2df80a51409) (w 0xff420f877707b2 0x20b242bc7850e7e 0xff43bb80a5023a 0x9cc2df87530f0a)) (q (w 0x47642b87830f0a 0x1ddc2ba80a51279 0x1dcc25b83fd083e 0x1e0c3c2873f0ac2) (w 0x9ce16b82d310ae 0x1ddc1cb86ab11f5 0x1e1439f877f07fa 0x28ca25bc2d705a6))))))) (q (q (q (q (q (q (w 0xec444286b510fe 0xec63c2873f09ba 0xec417984b704e5 0x63a139c8570f06) (w 0xff43bb83b1814a 0x9ce3c2873f04e6 0x20a425bc3970d69 0x1cfc3bf83fd0eee)) (q (w 0xabc48f45bf8f0a 0xabe12c869f044a 0xc140fc85970e71 0x1a341cb8a270d6a) (w 0x1dfc15780af0152 0xafc139876f0a96 0x111c1d780fd0b7e 0x19245a386bf053e))) (q (q (w 0x1bf439f86dd083e 0x1e0c1fe877710a2 0x1e1438f811d10ae 0x1df425b83f4823b) (w 0x1e0c1fe8777023a 0x1e1439f877f10ae 0x299a08ec7850afe 0xf420542738a7a)) (q (w 0xfaa01ec483090a 0x26aa14fc885137e 0x23f411c42af8792 0x130c3dd423983f6) (w 0x2cc2a883f6860b 0x10541d786a687d7 0x86a205c4510ef2 0x11443bc421b8596)))) (q (q (q (w 0xcdc19c85d488a3 0x100c3a984ed0efa 0x1dcc21983d90b96 0x11142b983830efe) (w 0x199c2c786690ede 0x11441d78415089e 0x4743b887850e7e 0x11844a643378816)) (q (w 0x24e4449433987ce 0x1cfc22883af082a 0x102c08e87710f0a 0xff43bb4337866e) (w 0xcde2058785066e 0xe0e16c809d0819 0x15cc39f88b10f09 0x169447e84628817))) (q (q (w 0xb3440886dc881b 0xdd41a08a130a9a 0x1cfc3c2893b00ea 0x1622219c71f0ae6) (w 0x1e12228c58d09fe 0x130e2b9873f0d96 0x4ec276c6ad0edd 0x13b22cbc4890dca)) (q (w 0x121a276c13b029e 0x1484276852d08a2 0x1d426184150b2e 0x10cc1a0854d1426) (w 0xdd449d85550d26 0x10ce2b9873f0f0a 0x24ec21983f90ef1 0x1bf420986dc8867))))) (q (q (q (q (w 0x13644aa8a1f08a3 0x18f428784c70ede 0xb3438f88fd0686 0x21342d280db0a9a) (w 0x1dc410685550d26 0xd0403a8a130866 0x1cfc3c283751276 0x1a6c43f873d0ae6)) (q (w 0x24ec1fc87790aaa 0xd0e2b9873f0f0a 0x195c19b87cb12a9 0x8e420682af0a22) (w 0xd0c260871f0b4a 0x1cfc3c2893b00ea 0xebc20542398ae6 0xd0c03a88ef0ef2))) (q (q (w 0x15cc39f87851276 0xcde1688598855f 0x1554349884d08a2 0x142c26c82390ee2) (w 0x1d41a184c1055e 0x15cc39f87851276 0x28940ce818686eb 0xb2c35282fd05f2)) (q (w 0x5d401f440b8ae6 0x14a41f9868d02e2 0x2cc1f5853307c2 0x1d42608b430e3e) (w 0x15cc39f87851276 0x1dfc20541758686 0x1304157850b09b2 0x1a742e786370ede)))) (q (q (q (w 0xd0c49d80750aaa 0x1dc42b9873f0f0a 0x155446f86b30472 0x102e2b9873f0f0a) (w 0x5d437e8861066d 0x1df424c87530816 0x25541d482a10756 0x1dc438f8375067a)) (q (w 0xabc28584d90472 0x24ec03a83430982 0x5d62b9873f0f0a 0x1bf453a80630edd) (w 0x1554349884d066e 0x116c27981d303aa 0xd8c23b85270a6a 0xabc28584d902ea))) (q (q (w 0x1d41a184c10a82 0x15cc39f87851276 0x1df2031c2390ee2 0x1d4c13a849908b6) (w 0x1e141b7876e82eb 0x1e1213ac5730e7e 0x1bf42b9873f1402 0x28ac13a822502e6)) (q (w 0x18c0ed81750406 0x150426082390ee2 0x24ec38f80750686 0x18e2b9873f0f0a) (w 0xd0422d81d30911 0x1d627784f10a9a 0xf9a0b9c4e50b29 0x75427841758636)))))) (q (q (q (q (q (w 0xa140d486b88473 0xabe094892684eb 0x3c2041c3cb0105 0x3c607d81f905c2) (w 0x5cc3b381c51435 0xc6e2b08aa51052 0xd0e2a783450c35 0x8cc12582390909)) (q (w 0x8e610f854f012a 0x87c11982510b8d 0x18ac0ea825e84a3 0x8e20eac54f02aa) (w 0xe94142801313f2 0x116c2a786af04be 0xf842978545043e 0x8ca11cc3e30122))) (q (q (w 0x92e10f82850496 0xe2426a822b0025 0xa94116846d08d2 0x116c2a7809513d2) (w 0xf84297818d0a8a 0x121204ac3e30122 0x153c04a824b0472 0x4a04ac54508b6)) (q (w 0x12141d2895d13f2 0x25429c856f0d5e 0x15142a7845b043e 0xa3c14482510326) (w 0x116c2a780950a72 0x8da04ac545043e 0x64e09884690366 0x87c22d81550332)))) (q (q (q (w 0x8ae04a80110a8a 0x4a0c9c5450325 0x206211cc4770ad6 0x8e42b88367069a) (w 0x2c5c0ea80910a72 0x12141d281930332 0x4404a822b0d5e 0x151410f845b0a9e)) (q (w 0xf0c0ac836a8123 0x153c3ba89530912 0x256048821f08b6 0x19da0eac45b0685) (w 0x98c04881d50492 0x1d22115c45b0eea 0x8e608a810f0e46 0x754260831f08cd))) (q (q (w 0x8e41158775012a 0x256048854508b6 0xc82115c2390ea1 0x120c08b81590eea) (w 0x24422d854f090a 0x87c22d819282b3 0x1a6438c87d48327 0xf0c233856109fe)) (q (w 0xc841b5831f0ce2 0x151422d854f03aa 0x2540ac84d90122 0x28d204ac45b0eea) (w 0x1a643a68a7f042a 0x8ac23484ff066a 0x43c3a487331396 0x136404a8115022e))))) (q (q (q (q (w 0x87c22d854f02b2 0x151452940958a8a 0x5660c58674822b 0x7562a783470c35) (w 0x2415284e709a9 0x29a4198823708d2 0x8562a2845b063e 0x107c11cc9f10aa9)) (q (w 0x1a643ea83f90d12 0x19d426084ff0ce2 0x119c09984b30236 0x664486821508da) (w 0x120c4e581550326 0x151410f854f0912 0x116c04a81d50122 0x1d22048c0950682))) (q (q (w 0x4c450b4095821e 0x46e2a289df0cb2 0x1f9a0c9c01d0eb9 0x106c20241d5803a) (w 0x87c13c421587b6 0x20c2124c25f04aa 0x9ec58a424b8ac2 0x2d9419f8b6684a3)) (q (w 0x9e650384630dde 0x62a13dc4d10561 0x151409982330446 0x43c42e4285845e) (w 0xbdc0cf8576821f 0x7144424289852e 0x32407a428f9052 0xac6237809481eb)))) (q (q (q (w 0x25217bc3a31601 0x150423b433193d6 0x34617080d0867f 0x46a1a3c55114e9) (w 0x1694231411b85c6 0xdd629e87a286df 0x266a128c4a304a1 0x16bc47a43a393a6)) (q (w 0xe061c48380874b 0x7821e1c54112e1 0x1c2a0c1cac30306 0x200a0f0c70d0922) (w 0x273a1edc80d0922 0x22843a043e38b5e 0x53c1ea82df13be 0x26cc41443318662))) (q (q (w 0x1db4250881c880b 0x227c29084888817 0x48446e829d0afa 0x24ac141834502a2) (w 0x9b404a81590096 0xb940848308853b 0x1a742e78245057e 0x8bc0b78555014a)) (q (w 0x25409d814b0cb2 0x9b414183310f7a 0xb941c7839e881b 0xa0c19887bd138a) (w 0x25400e83070f82 0x2e14e800b04da 0x13c0bd892b0819 0x254136800b0252)))))))) (q (q (q (q (q (q (q (w 0x28c214ec5bd0017 0x10941a18321011e 0x116c5518b57029e 0x1dec00f8569012a) (w 0xa7413387830936 0xc64005c01d0016 0x163c426829e803f 0x153c047c5550d26)) (q (w 0xbdc205845b003e 0xf6400e800b1376 0x24403885fa8017 0xbdc2aa869315de) (w 0x2e00586431376 0x26405282910f79 0x163c3dc882d0506 0x7e00585550d26))) (q (q (w 0xa762b489a31041 0x135407f84150369 0xcb42dd86df07ce 0x27ec0488469064e) (w 0x116c1ec85450256 0x1a5443a80a5053a 0x7c005801d0aaa 0x89c3628158836b)) (q (w 0x1bf41a18b4b0a46 0xa7422d81b50ede 0x1aa404c80a5013e 0x2bca005c01f0016) (w 0x1e1a00fc9df04ce 0x6d600e809f8122 0x6f61f381bd062d 0xf642a7808f0369)))) (q (q (q (w 0x8444e7408f88b6 0xcb418241b589b2 0x74591879e853b 0xaa047c08f053f) (w 0x57423982e594b2 0x213425786950ac2 0xf642aa86930b1e 0xda40d2831a860b)) (q (w 0x12bc182835f074e 0x1a4c41d858f109a 0xf6404785550d2a 0x23e239800b09ea) (w 0xe9c1b480b71529 0x20ec43a835d0836 0x233a05bc5550d2a 0xc162858485038e))) (q (q (w 0x1e1a183c5011109 0x203424c876d1346 0x23e14f801d011e 0x2134257830705c9) (w 0x1a54349815d0b1e 0xf642aa8561016e 0x23c22f800b09ea 0x167c2538360811f)) (q (w 0x61405180a505da 0x2a520c2c2ed06c2 0x106c1b480b708c2 0x155434a883b10ea) (w 0xdfc2578184816f 0x163c34a83d90d52 0x232c2aa8693109a 0x7404783db016e))))) (q (q (q (q (w 0xce20c2c00b09ea 0x6f60de883b10ea 0xa7e401849f0ed9 0x33418787e30885) (w 0x132c1b3810910be 0x1e7a066c511071a 0x2b6c15f847d14fe 0x1bd20d9c1b3122e)) (q (w 0x6cc26b80cd110a 0x1444047801d07d2 0x26040c280db07a2 0x8344e784d9155a) (w 0x21342c7800b0b5e 0x33622285550d26 0x33408b89970ea1 0x163c0c283d9003a))) (q (q (w 0x3362aa8693109a 0x1584257815d05c9 0x33408bc29f016e 0x2c27a83d9003a) (w 0x1a540c28473011e 0x1554349884d0b1e 0x20ec43a81bc819b 0x240414a821c8367)) (q (w 0x12fc0cf827c837b 0x186433e864b037a 0x2c8c211860f0c2e 0x1a7431b87a90ff6) (w 0x15840ae81b31076 0x1a4c426858f095e 0xf642aa8695016e 0xf6400e8116833f)))) (q (q (q (w 0x11cc047800b09ea 0x21342c78695030a 0x250208bc5550d26 0x1b94166852104c6) (w 0x12ec17241bd8a9e 0x13d41ec80b7095e 0x1a540c284730016 0x1554349884d0b1e)) (q (w 0x9f60de8786843b 0x17fc148834506a9 0x1c5c37a878704fa 0x1ed40388ab50f3e) (w 0x2c00e821d0ea2 0x3342aa8693030a 0x1efc0cf4117822e 0x7406681171006))) (q (q (w 0x11cc047800b09ea 0x240ac400b830a 0x129c22c864a822f 0x1a2c3438172830b) (w 0x67e20f869682e7 0x171210ec5ab079d 0x95a13ec0bf0142 0x1e92172c26113be)) (q (w 0x20a176c7b30016 0xd2c182408380b2 0x116c2a684830256 0xc162a287bb14f6) (w 0x2d7a183c01d0fbd 0x9ac57943178416 0x1447b80bb049a 0x7be0f788a28177)))))) (q (q (q (q (q (w 0x152c3c382650e89 0x87c131878c849b 0x42c45081768633 0xf6a085c26d0256) (w 0x1e1a133c2670662 0x1d44247880303ce 0x2d4a0f3c81d0a96 0x9ac29a82251142)) (q (w 0x1b4c1dc85cc844b 0x5c52387e900a2 0xb7c0ff809911ba 0x894579801f11f2) (w 0x20740f3880d029e 0x9ac1ff87f70ea2 0x89610e878683cf 0x207a0f3c1e70a96))) (q (q (w 0x100416fc3ff0016 0x2d1439a87168637 0x8cc4f086350526 0x99410f8397049a) (w 0x14f413487b50f0e 0x125c249881d1006 0xb7c3fb876d102e 0x27c401424d8636)) (q (w 0xce63cf824d101a 0x8cc47b871d1029 0x87c1d186f50b72 0x1d443c3885904ca) (w 0xc6c2a5855307d2 0xce422f824d101a 0x151c112424d8f3e 0xc6c3b68493101a)))) (q (q (q (w 0xce659087b4844b 0x1b4a112c24d044a 0x178c38b878103b2 0x20340a08a5f04fe) (w 0x1ed42d5826f04e6 0x89440187871642 0xc6c1ec8751103a 0x2220ecc24d0eda)) (q (w 0xd3c1a881cd03ae 0x243c09d88e912ba 0x1ad408085910a2e 0x20b430e893f0da6) (w 0x27bc38b84f5014a 0xf6418d8a0309b2 0x203419c82df0fee 0x76424e84971006))) (q (q (w 0x21520ebc76d049a 0x1cfc10e852b0c46 0x52c4d841d98636 0x5f4401848f101a) (w 0x1b4c028820b1256 0x20b42c7866712d6 0x1e7c0ec881d014a 0xb7c3fb875103ce)) (q (w 0xc6c39f8271114e 0x16d453341d983ae 0x75c39f8271114e 0x79e16f81d90636) (w 0x1cfc34c811f0f3d 0x20340ec87b50636 0xb7c0ec85b503ce 0xbec1cc8182823f))))) (q (q (q (q (w 0x223416883370cfe 0x105c20e86370d6a 0x2814330893f0e2e 0x264149882d168a) (w 0x1f5c1d189790632 0x13d40ec87b507b2 0xb7c3fb8271023e 0x229c40b873f0a96)) (q (w 0x1e7a08fc1d70636 0x7643da811f1642 0xfdc1f585a0823f 0x75e1ef854d087a) (w 0x259c19683c906b5 0x213450f871703ae 0x231c01885550d26 0xa844af83410f3e))) (q (q (w 0x116c56684d90a9a 0x203414f811f0fd2 0x27c205876d0932 0x1db414f8499101a) (w 0x75e10f88f2813f 0x25943bb80910fbd 0x170c27c41e78932 0x18dc2f5857b0db2)) (q (w 0x47c2b287730efe 0x3ba112c7771276 0x24ec08f82250ce6 0x21fc07742258eee) (w 0x24ec08f82250d56 0x12f40b242258eee 0x8920b2c1e3052e 0x28c2e14225883e)))) (q (q (q (w 0x1dc40ca873e849b 0x9ce3b78553023a 0x24ca14fc4450afd 0x30c10a42df85a2) (w 0xa5c21a84e30bda 0x24cc5538669052a 0x30e2b0844b107a 0x1dda10ac56105bd)) (q (w 0x219c258427384e6 0xa3a16fc29703c6 0xf9a17dc7f911ae 0x2a9a18cc41f07b2) (w 0x1de439f894b08ea 0xc6e1fe8777053e 0x2702139c3fd04e5 0x2c9c39f4125824a))) (q (q (w 0x1de41fe877707b2 0x13645534339853e 0xcd413988d30687 0x1d4c18d877d0672) (w 0xa7c3bc83fd044a 0x154c39f811d0ee2 0x8963268900823b 0x2534139c2510af1)) (q (w 0x174218dc561053f 0x26c4c5433980ae 0xd3e2a08a4a8697 0x15d21aac5230b19) (w 0xd76210844706fa 0xd7e10883d313b9 0x1e1c08e86d70f09 0x1dda031c77900c6))))))) (q (q (q (q (w 0x1e14031800b07f2 0xc40b04063823a 0x5864408658823b 0x16ac18688ed0621) (w 0x150c4c885de8623 0x73c1c24367855a 0x12aa0e7c2a9041a 0x19fc1bd844d033a)) (q (w 0x1cd419b8a4111ca 0x1a6c31b884d10fe 0xb4444b869d0d26 0xda632c8062866f) (w 0xdf615686810035 0xdfe2a9893712c9 0x1f8c32c8131045d 0x116c08a438585ce))) (q (q (w 0x2aac42580c0871b 0xae257802a8183 0x26b41cfc6210de1 0x14fc13783fd0516) (w 0x73c452428b8a96 0x269c2cd875f09b2 0x198449f85cf0d6a 0x1fdc0538561105a)) (q (w 0x29e3ed87ed0e12 0x73e2b0841f1265 0x73c1d3c11f0fd1 0xd9c18940a7814e) (w 0x299c05342ad855a 0xc443f182bf0a7e 0x9bc2d582ad133a 0x1bfc14c878e814f)))) (w 0xc443f180a70f22 0x16ac15683a7133a 0x274c1ff83fd04de 0x53c53f04de)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26374324230),(4,119860593524869),(5,15100485719),(7,119860593524871),(9,119860593524883),(10,85771705958532),(11,828759099802173573),(12,6936718953624775114885),(13,1026920227353051177),(14,2072663),(15,69822587350213886613987490),(17,299613528476544799992709480470),(18,673457819261086098344911110151),(19,1116992773750194263),(20,68723168034847),(21,7748727257364652334173314980921420),(25,1108012517093875847),(30,74357719596934551144153265),(31,7932847631706153353351),(42,7231862353554427674757),(46,1491011),(49,180),(55,6862963503626974257287),(56,15238051002924304703543),(57,76473560930495114478166178),(58,1080995317578129614),(60,227053513662486),(65,7563885733583007129735),(70,218257487749143),(71,125909181866071),(72,127008962437301),(73,9445872513900143747292),(74,1966243),(75,968373436358566035),(77,1788082988123496479),(79,138549740404857),(83,9187564022332640370848),(85,9150553421901131186296),(91,68727597826139),(93,41376907135316090328843698297090654341),(94,1116992771199787073),(96,3210026236890128506902),(97,2535563674878206241411637516443678),(101,945892579987666630615304249388),(102,123708011126871),(103,1121527164602957921),(104,9334921798841399500947),(105,436899745752342559),(106,1441249191900184631),(107,549486988798468127),(108,5192923329041194458282832027730077),(109,1153054011261837488),(114,2287643990609361059862),(115,563000535318773820),(118,8228238752157246136460),(119,23623344225),(120,477898356109135971996419629198),(122,67102393593621030745907342),(124,47833118335024),(131,8412471982622296277113),(133,8449478080004202217634),(134,160535408902181),(135,16980418723),(136,636375536251859229494211821730),(137,227064653996087),(138,1085493419445756077),(139,8855419053362740609158),(141,8449478085502700003490),(142,1035927981531652233),(143,16912449623),(144,1040432680804884615),(146,828757450534731909),(151,828761848849604741),(154,139103321989303),(155,1026915284316102788),(156,1026919682631049348),(161,17614339990118185811017837992636375046),(162,4169401060404111065105),(171,74357793383910848532627591),(172,131951194325124),(173,819750800968704134),(174,1878069772278227021),(175,1035923583082487942),(176,42705668583689965552067585973433802888),(178,4612140932571649646633),(179,72845344589573134576918664),(180,15436906723),(181,68725987049534),(185,1010274528605191611555638771778),(186,102762605791361158047367174),(193,18611342099260499994968268333807779889),(194,567659611894114294978831787170373013356594),(195,4575269945379467411500),(197,80273342496881),(199,562997786338320406),(201,139102583586856),(202,68725315739703),(203,32038969437731422795538471),(204,102266259734690),(207,563017031751573564),(214,1139530566855147724),(215,1040432680335081607),(217,126035128795224168095924300),(218,9445818456957498040431),(220,61029741027334),(221,1396182408629723183),(222,72846303919356805270282397),(225,9961593115210722435078),(229,1026913084621398046),(231,8389402686),(234,139104865665144),(235,7932928714644005372054),(236,138551418126423),(240,1035953269224972318),(243,74961296846821655426285609),(247,1441214007528054801),(252,869296994543485073),(254,77380144655278989489987729),(258,7121289990348714803263),(260,76473450290566916352499857),(265,60478978531383),(266,563003285909807135),(269,477416199211638828),(270,1121531563320287413),(274,14020088512497496588333),(277,127008962273404),(279,103366442524836),(284,68727597793372),(287,1396149973305188390),(289,1139547611097202752),(292,614092615507860424894467850390),(293,25301065790),(294,222656943636503),(296,490927547983831086),(298,855785096552431766),(302,2892057),(307,623990695692817163112957313145),(308,1121528813735911607),(313,940872213290248463011388317742),(314,105016045478050),(316,23386847569632648407329669038190413877402072842402),(317,9445872497405053116589),(318,1842126183652057096),(319,391858251249270815),(321,131956832239737),(322,8449455563656137850993),(323,9335151509363181977757),(324,114859759342613973703311405),(325,9187347844052901167216),(326,8120352776),(327,25636610095),(328,1040432131384615062),(332,68725987008543),(334,1099010815733571789),(335,114852565098897935354552366),(336,1085494519158989007),(339,633898146602478980841933709448),(343,1121496924677283973),(344,139103590449315),(350,126459139391609),(352,14905446628856175190060),(353,1441220604597854239),(355,1153060608063275196),(356,74357129229057803179778183),(358,9076883578782177681577),(362,75264524642103917297320087),(367,4612235513111626752041),(370,609124836751527081486377599138),(372,860288145685758111),(374,1117016417008877632),(379,131956831748217),(381,68723839197225),(383,1035951070872805472),(386,596759038729724023150615118005),(387,139103657705574),(394,80273342496835),(395,869295894495002769),(396,1531292599292977220),(397,14020088496554510901294),(398,224307217989731),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,124804368744580),(405,54980682227718),(408,8523265057949247512745),(409,125358017388676),(411,113945723088179528672485407),(412,72845455256526777952116878),(413,9482765956958927716392),(414,981902929958592674),(415,139103590695117),(417,16040042593),(419,7932955736241568268447),(420,4665484110048072876624641868832904),(421,693278461854797997441164845087),(423,9335178527112722612397),(425,8892402629995650212007),(426,9335178530961013309619),(430,14021110831815758454861),(431,8892199926227688104071),(432,15053020595190753755202),(434,923326993851793540),(436,106115557081250),(437,932334193106534532),(439,9335137994714264338594),(440,986377388634980484),(441,262474118076930293647676858374),(442,77380587629366377950445736),(444,14021056788620162900045),(445,23623114829),(446,5192923331761461956801687104176169),(447,5132014198391760179744691964551254),(448,8892366584155462828206),(449,8120623135),(450,69218124476438668184404127),(453,8412652155195163213956),(454,1085494519158710445),(455,7121258456904046469277),(456,131957435982015),(457,1139536613564719249),(459,235852358492247),(463,9003092077995984593008),(465,9076897063741529956502),(466,596755108134178589692453453983),(467,16913186940),(470,8781690632659352674449),(472,68725315715127),(474,193521630584909),(477,277330608654923736974124138512),(481,633901773896662856317873365173),(483,235870880538711),(486,1139543211977056432),(487,1153058410314866869),(490,1040435979809628329),(497,1085498367181070512),(498,1040445326530781329),(501,8191322758108935544991),(503,210015110160455),(505,1139543212245663908),(506,210015110439015),(512,16644833367),(514,68725315715094),(515,68725987049532),(516,68727597441079),(519,1139547609687924917),(520,66524816048176),(521,1139531116677685405),(529,14610384314611744227394),(538,1819512527936544812),(539,9150598493085333971064),(544,66526292484151),(548,1117025213370474616),(553,136900472733736),(558,1026943871617998944),(562,13134635782615773773860),(565,129757741613220),(568,130857387319462),(572,1860043276791767062),(574,1040398040215044151),(575,18791604246),(576,1157564209300963509),(579,130857387475110),(581,1035953273654157408),(582,124830114099735463992156182),(596,208924121587804),(598,1585335794821341201),(599,14094852772111974023247),(600,14020088513049668362285),(602,68727060865121),(603,210563591053399),(605,229256563826765),(614,1022421581367271574),(617,1080994217999327404),(621,16980090944),(623,614081130122143145027645145104),(625,33551491928950896100589612),(632,131957436039342),(633,131407076245678),(637,28790497372),(638,1139543210634780829),(642,115461750924706449433526382),(644,8120967255),(646,9150598491985956544632),(649,139104663568484),(652,945823670625441094667944181801),(653,1927607717301207090),(683,5213173547064266558391782328311970),(686,348490686990447881973653780134568473649309),(689,981897982156013608),(706,869283249305419806),(709,1153060608667254972),(711,3383639),(720,74357461319984127709347991),(732,73752887540551840397852804),(736,1288065231247106062),(737,27179630598),(738,27448066054),(740,1878069772278399068),(743,3547447),(747,193520556679185),(748,3350799),(750,3481873),(751,1085473625552068770),(752,3547409),(754,77380587498728999716487330),(755,3449113),(756,3514649),(757,3547417),(759,3350811),(760,477901681466873220910678278303),(761,9187518980837935972488),(762,3547423),(763,3252517),(766,77380587539282836839481501),(768,3911146643922805604358),(769,8264965591174996852832),(771,3547433),(772,126459139350649),(773,3910993500093186162732),(774,5838921759),(776,1819512527466643500),(777,1842030525603495980),(778,11252991316006586122306),(779,14942340130748496445506),(785,106115557138556),(786,88521356869648),(787,3350845),(788,3350847),(791,8523395679381877997718),(793,1135007168165814326),(795,3547457),(796,1720513058714345622),(797,1139516821281767464),(799,6789217067426034811013),(800,80273342496875),(802,1139511323186765957),(803,2271904730338006202848682145497134),(805,1878068121400131634),(807,1098984424568447157),(808,1441187618913329169),(809,549700692145365843807275499662),(810,2793593),(811,1153054009650970799),(812,869298644079460514),(814,626471413061253001856599474333),(815,623995531359238163929329189020),(817,1026900988382969956),(818,864771401797632064),(823,74356059178275094828253334),(824,1134987379439861884),(827,963850593599782998),(828,819735405523927094),(829,3416421),(831,25636069407),(832,9445872513900143747260),(833,1035908187637710950),(836,1008886589873487968),(839,136901815623861),(840,1121523313090568342),(843,563017031751532604),(844,140754199961781),(848,1035953271506673728),(850,210014103363639),(854,227053513662502),(861,869283249304879120),(869,8120967260),(875,8389599329),(876,153937466695687),(881,945889562248446120852344987710),(882,1040455772025577641),(891,1153058410315161784),(897,1139543212245663940),(898,711649014467035166),(904,188022595969046),(910,8523224525002509770911),(912,131957302001805),(914,8389599342),(916,97314899763262),(917,1117024657037123625),(918,1026943868463743017),(919,25636069431),(920,1153058410180567209),(922,175926223011871),(925,1153054009516753069),(929,9445818464106740195533),(930,74357940782199960312914070),(931,9445818463007295275182),(933,1035951067181613097),(935,8449437548707872874653),(941,66524816048159),(954,125909249466501),(960,1261055728110870545),(965,9335137994716412084412),(972,193521630584911),(983,1711436585126035507),(989,1099008066954502340),(990,1080989267109290038),(994,1441187619047612461),(995,130857387614374),(996,1035920280856076328),(998,4462669912998103529003875686301836),(1000,1107989974287311011),(1002,1116972980930379896),(1004,193520556695569),(1009,869299742987010207),(1016,74357940746170613403738262),(1020,175926222905385),(1022,77378373727307818400473245),(1023,58488181990141856741339920216015339537),(1027,636377351706831180216216756393),(1032,1139514621251829917),(1034,851279847053607069),(1041,18858385500),(1042,9076653869361651949718),(1043,846777897163497605),(1044,25636610110),(1045,7637744768021773295752),(1046,22951944214),(1047,14021056788619290443844),(1049,869298643609600157),(1050,1112492474403037348),(1051,1157564208629350464),(1052,7932955736241568268438),(1053,3416445),(1054,563017030140919868),(1055,563017030879158364),(1056,210015110045727),(1057,1720442135448969278),(1058,18858303510),(1059,194067963502614),(1060,188570405363734),(1062,3383679),(1063,6936696435076882391180),(1065,74356059200793093166407842),(1066,1121502422705283250),(1068,134702322122872),(1069,103912238227548),(1073,22951944259),(1074,9150310206077084893214),(1075,209461327659056),(1076,819747495520755752),(1078,549501283859177552),(1079,139102583701558),(1080,9335047910077265846336),(1081,7932928714643804070023),(1082,3416405),(1083,9335151512112632447172),(1084,74357461319993473558184070),(1085,23690330174),(1087,3514721),(1089,508960088569397265),(1090,25636610158),(1091,1927609368179343420),(1095,1103486374659940518),(1096,210014908719159),(1099,66524816064560),(1100,876630),(1101,68723839205407),(1103,135802304004277),(1105,175926222970928),(1108,9335151485721333113010),(1109,9445872508951536042172),(1110,1153060608666992819),(1111,9482761497890326970464),(1114,9039760383413524357277),(1115,9335083926778918805640),(1116,1098981675520925843),(1117,968383332164452484),(1118,846777897163530409),(1119,77380144655275140729553056),(1120,9445872513898734166197),(1121,3449175),(1122,9445872513898734067869),(1123,74357461319984127709347974),(1124,210014305050686),(1126,9445872508950931939516),(1127,74357719596934550942761128),(1128,105565935476894),(1129,1071983718196240553),(1130,1139511873076895901),(1132,60477502111792),(1133,1153058410314768553),(1135,3449209),(1136,633901773785977887723682726069),(1137,1139547611433148600),(1139,25636094003),(1141,9113547359708362563741),(1144,1720563079982800927),(1147,117658348609669),(1151,1139514621721690274),(1153,1396151622304153638),(1154,1080981566434091094),(1155,7121289990348647751840),(1156,1396149423549374502),(1157,1139511872942481555),(1158,74357940935341591244529842),(1159,3210102794234831880214),(1160,3137879),(1161,1026943871618064480),(1162,175926222913567),(1164,3911115110478942584838),(1165,76471568700152851159310493),(1166,72846082535910472508784797),(1168,9335169515514481582200),(1169,9150553435095270719608),(1170,963862687355117654),(1171,136901480063140),(1172,1080981566433968169),(1174,76473634987712128386293907),(1175,74356280566225577106915463),(1176,633893309312739995191453434013),(1177,67076719607870),(1178,1031425482020004004),(1179,9335065917328211648672),(1183,3514711),(1184,9002839869819178000541),(1185,1035945570160263209),(1187,16980295843),(1188,123709420404822),(1189,68725987008582),(1191,131957435982001),(1192,9003020020401811750966),(1193,609126650177158998776142250116),(1195,436899745752399932),(1196,22951944262),(1197,1153060607526084765),(1198,131957435981998),(1199,127008962699430),(1200,1445724208050831420),(1201,9335137994716478873769),(1204,1035947774888738918),(1205,193521630584849),(1206,26642759686),(1207,1139547611097522360),(1209,9445602263833211363488),(1210,60477501997087),(1212,1098981675453817001),(1213,210014304854078),(1214,153934379532305),(1215,1080952431926181952),(1216,106113677393950),(1217,9002857885867559002276),(1218,1116968032187777040),(1219,9150242661430939549736),(1220,1783483730447679532),(1221,14610298737421724516418),(1222,391847256132993046),(1223,58337644489923968843964578),(1225,9335151509363719110844),(1226,549501283859177564),(1231,71333560125763489279221905),(1232,15053020599040051101762),(1234,123314603042287727034376258),(1236,279253416017051656),(1239,75564874335441879278280861),(1242,846777897163235461),(1243,68727597662268),(1244,563000535318757431),(1245,131956697530489),(1246,153935319212039),(1249,8412679167448890220630),(1250,68725315657759),(1252,1022420481855627428),(1254,124806919266468),(1258,125355601207437),(1259,1080989269927862368),(1260,131957436039345),(1261,15503482966),(1263,869299743725289634),(1264,1031425481885761669),(1265,9076874545743393079471),(1266,9076626847213997645974),(1267,8523251547150365376687),(1270,8117414159882596360325),(1273,562997787680579615),(1274,8781650092015765151889),(1275,8412372896833289904169),(1276,1099010815599329485),(1277,1040457421158785193),(1278,1117019159479066665),(1281,1121527164602982497),(1282,436899747228958742),(1285,6510305342),(1286,968380035039142047),(1287,74961333785352945877303326),(1288,136354743590953),(1290,23623114843),(1292,1080994217999442092),(1296,9150589481488032718968),(1298,1720545485649223727),(1299,7674638256169058181253),(1300,9076667383459068944534),(1301,1085469776657326242),(1302,1121476580557750358),(1304,8523251547150365376678),(1305,193522435891280),(1306,66526292525078),(1307,1013431426018943123),(1308,55011511845290075386208321),(1309,1711436585461653596),(1310,210014908588079),(1312,25635987503),(1313,74962403692009473789198500),(1316,139101174423733),(1319,14832050273),(1322,9445872497403912167588),(1323,175930249584699),(1325,25636094011),(1326,25636118587),(1328,175934544551998),(1329,1720568579890094159),(1330,14905446628855839596585),(1331,1153058410180960440),(1332,108312969494662),(1334,175926222913583),(1335,7932969250889076744342),(1340,564563529583912254038936363153),(1342,8389492833),(1343,68727597809726),(1344,28991823964),(1345,981902380337037398),(1346,614081130122138649675026276472),(1347,14020088513049064382509),(1349,563000535318749215),(1351,563003285909807159),(1352,67074571878460),(1353,7748142939086975578280643652861996),(1355,136902083264576),(1358,66526628167748),(1363,8389509217),(1364,227054990114871),(1367,188022327492639),(1370,66526292484127),(1371,4095474447230379024390),(1372,1035953270835585078),(1374,3911007013090755969030),(1375,1139547611432755381),(1381,1008926177124515936),(1382,130857387729111),(1383,66527567814743),(1385,633901773675279406684966453404),(1386,1031427681043259561),(1388,62871263855893024783581320),(1389,9445800424966601416864),(1393,13503521126143398363185),(1395,188022327394359),(1401,8523251547150365376681),(1403,1139548706112372898),(1407,819750800968704151),(1413,76473450434699699634307231),(1416,9150409306713055330424),(1420,132506520756388),(1424,5839003703),(1426,6789190041979778637960),(1428,1108012517094113391),(1429,8412652158497523302532),(1432,9482711948402848243847),(1435,9150657026134043983974),(1437,16980123837),(1440,127004733988935),(1443,1585329197751697425),(1449,8523413676736950698153),(1450,136901412257846),(1456,136905304703072),(1458,132506654990502),(1460,9076879075184429351078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d42bc828f04a1 0xe5c35586b5031e 0x47c20f8561055b 0x1fcc3f280a5003a) (w 0x203c17983ff07fa 0xa2c053879b0623 0xff43f240a780c6 0x148c28f855c8517)) (q (w 0xb9c262874686cf 0xa9a180c3010fc6 0x834288874706b2 0x101c1498854854f) (w 0xaac3744359883e 0x14fc1ff83590466 0x16ac1d383cf0a56 0x18c00e83e904de))) (q (q (w 0x1c1c07e86e686b3 0x5041be83a70052 0x9bc29f8a670fbe 0xf3c29286990f1e) (w 0x22a41d340298b56 0x1d7415384b314fa 0xf3c3ed852b0052 0x299c1ac83fd07fe)) (q (w 0x16ac031826f0a7e 0x29e1888029814e 0x14fc053839f0f35 0x206a053c0630052) (w 0x2c3f242a785ee 0xc46053881b07f2 0x1f9400e86d71039 0x29c40d83110fe6)))) (q (q (q (w 0xdf615586f086b3 0x4cc11b85350ee9 0x20c367439f8a8a 0xf6e1ca83b3001e) (w 0x18c3788095071d 0x3c21e80f687bf 0x22402b83c10fc6 0x19c04180f10102)) (q (w 0x152040c0b10092 0x5641978133009a 0x20604b80950102 0x5d2041c39f00c5) (w 0xedc1ed832b1342 0x262a058c7cf101e 0xedc1d980b10806 0x2340418159089a))) (q (q (w 0x11c4be89bd04fa 0x6c22f80810d9e 0x25fc04b83df0ed2 0x17ac43a887f0de2) (w 0x155434e86950d36 0x1f3c40782f306fa 0x1fcc03180a71036 0x2061ac83e90622)) (q (w 0x206c04083830e25 0x2441534081814e 0x2b544c7810a811b 0x23604a808d0163) (w 0x984085c3310505 0x2043cd8063011a 0x2344dd80a71036 0x1e6c053881b00c6))))) (q (q (q (q (w 0x42c4dd40818102 0x87c031408d84c2 0x5d613080628217 0xa9e05a80ad02b1) (w 0x424188c00b0dcd 0xcac45f80628657 0x2c39943598b5e 0xd661fc808106b2)) (q (w 0x72c24c80910e19 0x99a0e5c0630df6 0x1b5c3a8809f0162 0xcc4245409f80c6) (w 0x19644f382fe84cf 0x1cdc10f826110a6 0x244c106863e8663 0xcc411989b50a8a))) (q (q (w 0x10043ed80ad0d12 0x9844ef82e50072 0x22f201cc737043e 0x151448943318552) (w 0xe415483310466 0x122a01cc21f04c2 0x1cdc17fc2ff0162 0x18c01c854f00c6)) (q (w 0x1cdc2a782fe8073 0x46c130826685ff 0x46c48987371452 0xe439b82ff1452) (w 0xd6404080a7013e 0xe60318a4900c6 0x1f6a04fc33d07ed 0x743ee4261803a)))) (q (q (q (w 0xbfe1fe878e84cf 0x27ea198c3fd10dd 0x22121bec45b100e 0xff43c78797096e) (w 0x33c26c83310f3e 0xe9a067c45b16aa 0x140c5a9439f87fa 0x246048806287b7)) (q (w 0x253c5a940cf819e 0x9ac2a386e5090a 0x2a419243df829e 0x4940d388d1035e) (w 0x49629a8af3029e 0x85c47b833307c9 0x254088812505d2 0x2bcc2788363029e))) (q (q (w 0x4e2088c53513c6 0x7e04a801f0aae 0x18a092c87b0895 0x5dc00f81398246) (w 0x53c4f18111002e 0x1a4439883ff0a8e 0x9ac1ef853507fa 0x69c0e4801e802f)) (q (w 0xd4405d85f302fa 0x2bcc00b88d3068a 0xff434883df0a6a 0x9ac04a873107fe) (w 0xe442424017829e 0x5c290888f0dca 0x5e0a7826b0a8e 0x5a00fc3d913e5)))))) (q (q (q (q (q (w 0x12d43cf4017819e 0x1e443cd80cf0f26 0x2ee00b8331002e 0x5c05d844516a9) (w 0x5c24e8754802f 0x2ee06787930f36 0x1b9a088c2970c25 0xb8c4f341a7803a)) (q (w 0x1da400d87f28393 0x15cc2da8698842f 0x85c040801d103a 0x9ae04087b0842f) (w 0x2ec1ff821700c5 0x18a10bc0cf002e 0xd4605d82e384ca 0x18a1c8c49d0fb9))) (q (q (w 0x72432c401b8036 0x1db20e4c21f0d1e 0xf7e3b08193096a 0xe4434c801d0b69) (w 0x18c04a81c907be 0x5c067835107fa 0x2ee10b83ff0176 0x11720e4c49d0ebd)) (q (w 0x5c1ff82170176 0xf6c2424017819e 0x9d44bc40bb829e 0x230c1f8421787aa) (w 0x6f442083350d66 0xc94056865f0fb6 0x2ec10b817d005e 0xa4430180990e12)))) (q (q (q (w 0x1cdc0a783d5055e 0x25bc27a88af043e 0x1e9c13285470a7e 0x16e205dc6990b56) (w 0x99429f821f019e 0x5c3c880630176 0x1c7416a80b88177 0x1a3c374881502aa)) (q (w 0x1cdc05d80050006 0x1e440318265043e 0x151c3a24005802e 0x16ac00282650a7e) (w 0x5c3c880630d32 0x28c0dc400587fe 0xf644a58a05154e 0xbfc0028473083e))) (q (q (w 0x28c198879e8147 0x2e634c80628147 0x216c11940bb8146 0xff41d3841f043e) (w 0x1674051800504ca 0x156403180170176 0x151c10e40058176 0x28e27f8468802f)) (q (w 0x17412081970489 0xb6449940bb8476 0x5563e680e0819f 0x1a8c16b841f053d) (w 0x15840ca8113031e 0x3c08b4197814a 0x10b451b8427022f 0x45e00981168373))))) (q (q (q (q (w 0x1e920dec3b51231 0xdf446d4217803a 0x2af210ec0630a8e 0x17ac52b87f9137a) (w 0x87e11d805d0c6e 0x1f6c0028195023d 0xffc1fe87a704c2 0x9d62a388da84cb)) (q (w 0x241c0e6847110a9 0x1ba44c082ab0612 0x271438482e704de 0xfa4002826103b2) (w 0x3da14fc26500c6 0xdc0ab83851302 0x233c0ad8aff12ba 0x1fac22d821d16d2))) (q (q (w 0x5c04a826f0476 0x9840ec89c50e12 0x151c13283e9000a 0x1fca0abc29f00c6) (w 0x55c37489410392 0x5c137853f053e 0x1f6a00bc06304ca 0x5e00b815787fa)) (q (w 0x5c2d68547079d 0x280a00bc06304ca 0x14fc22d812b0146 0x151c03188db002e) (w 0x18c1fe89c28147 0x13a457b415b802e 0x280c115838d0786 0x1674138815b08b6)))) (q (q (q (w 0x15cc00e828b12de 0x1ada0e4c01700c6 0x26e42c98297043e 0x13643ae82cb0ac2) (w 0x1420f8a030146 0xa2c00b81c9073e 0x2cc433b40a38fc2 0x26e414988271172)) (q (w 0x28c4e1827111b6 0x18c29f85470516 0x140e4839f083e 0x12051c3fd002e) (w 0xe7a051c0a31642 0x1e9400b81c9032e 0x1405380a307fa 0x140cb80168147))) (q (q (w 0x58409185f0832f 0xc5c028820b0202 0x2d1c22786c7075e 0x33c355870710fe) (w 0x141fe87dd1476 0x8741388197012a 0x18c46d85b50ac2 0x13d400b84450a8e)) (q (w 0x5c20f85730146 0x56c1a18a02819f 0x33e00b8197019e 0x23620b0c3fd0eb9) (w 0x58450181eb09b2 0x2afc3d282cb02b6 0x742a3806307fa 0x5c05180cf073e))))))) (q (q (q (q (q (q (w 0x52c5924197800a 0x1b1c0cb805100e6 0x14fc2ad82cb028a 0x1405184f5012a) (w 0x151c0318abf0f4a 0xff4067839f003a 0x9d40cb4073802e 0x18a039c06300e6)) (q (w 0x2560398415081e 0x136416581eb11b1 0x5841fe8a030f4a 0x28c002801d02b6) (w 0x27ea002c095002e 0x163200bc8b706ae 0x121c29689d909a6 0x4841a281230912))) (q (q (w 0x209c0ac8151035e 0xff40d382b91216 0x28c27a853f0a8e 0x9c400b8073082a) (w 0x33c1cf800500c6 0x10a42188116800b 0xb64423844c802f 0x9745a34073813a)) (q (w 0x28e1388062812b 0x1fb2067c48f0fc9 0x123c3ef4121891e 0x158420f89948247) (w 0x65e155806282b7 0xa20d7c26f00c5 0x56c3b141c989ea 0x1da41ff875f000a)))) (q (q (q (w 0x18ec2c541c98392 0x740b041d9882a 0x7260e4876d02c3 0xaac11082e1135d) (w 0x8ae1198062843b 0x7243b580cd0eb9 0xe43aa40cd87f2 0x7243b582338706)) (q (w 0x1af4159820884bb 0x1c6c1bc83b70eda 0x155434a883b10ea 0x7243b580cd0ebe) (w 0x10c13e87548413 0xd841dd85c50072 0x1d943ac844f0412 0x285434e85eb09ea))) (q (q (w 0x1dac2aa869b10fe 0x826066875f0392 0xacc1b782790579 0x82420f876d0072) (w 0xd8c27a871b0db6 0x1d7c1df839506da 0x8260e4876b019a 0x13d4104825d0df5)) (q (w 0x169436b876c8413 0x1d7c0e4876b0412 0x2dc0d94209819a 0x6ce20f856102ba) (w 0x7243b584f50465 0x131c20985628467 0xbcc19d81d90db6 0x1a6c43f844b09ea))))) (q (q (q (q (w 0x7660e4876b0aaa 0x8240ec80ef0ed9 0x1a6c43f82330df6 0x1dac066875f0aaa) (w 0xfbc0d941d98392 0x64c4ac83d90eda 0x163c42681d90eba 0x13d42aa86950d26)) (q (w 0x7243b580cd0ebe 0x21d430083e6819b 0x15541ad8695064e 0x84019875f07ae) (w 0x168446383f9013e 0xd0438d87650eb2 0xe841d4845b0a9a 0x1d41ca836d06c6))) (q (q (w 0x1dac4dd82f7159a 0xbdc04880cd0392 0x7243b580cd1376 0x6ce11284348067) (w 0x7661ff800b0ed5 0x1bea104c22300c5 0x107c3b642238532 0x112c0ae8668844b)) (q (w 0x1d943ac85610186 0x7243ab80050ec6 0x8943ae822301c6 0x18a0e4c76d07fa) (w 0xad403142238d1e 0x8c61188062844b 0x18a119c23500c5 0x2094031412f825e)))) (q (q (q (w 0x9761548062846b 0x18a11bc23700c5 0x14fc031422f845e 0x9962a1806284c3) (w 0x18a137c54500c5 0x4a4031426d84da 0x98e13180628253 0x18a110c22100c5)) (q (w 0xa9403142718546 0x4ae095806284eb 0x18a098c13100c5 0x8b403141338266) (w 0x9e615c8062845b 0x18a145c2b700c5 0x2314031429f90b2 0xa9646d80628547))) (q (q (w 0x18a154c98300c5 0x235403142ab8fe2 0xace40a8062855f 0x18a15ac92700c5) (w 0x23fc03142b7936a 0xaf64f280628573 0x18a16ac9e100c5 0x273403142e19392)) (q (w 0xbfe507806285ef 0x18a04bc09700c5 0x238403143178c8a 0xcd651480628663) (w 0x18a19dca6f00c5 0x290c03143439492 0xdb6327806286a3 0x18a1bcca0d00c5)))))) (q (q (q (q (q (w 0x2954031437d8c46 0xe463a78062870b 0x18a1cfc85500c5 0x24d403143a19182) (w 0xede4ad80628753 0x18a1e1c83500c5 0xa4403143a38746 0xf3e56a80628523)) (q (w 0x18a1eac93700c5 0x227c03143d792a2 0xe3e1c7806287b7 0x18a1efc8b900c5) (w 0x242c03143e5916e 0xfc63ba806287df 0x18a201c96300c5 0xe94031440b8bca))) (q (q (w 0x10362408062874b 0x18a08dc11b00c5 0xa140314115822a 0xb961728062850b) (w 0x18a182c30500c5 0x2c403141d783ae 0x23604680628163 0x18a1bfc37f00c5)) (q (w 0x874031438d871a 0x87601387e680c7 0xdfa207c42f0621 0x16421bfcb3b0f16) (w 0xb1c20589731652 0xe842af85251676 0xef422a42c78b4e 0x2b6c17881ad0876)))) (q (q (q (w 0x1f7c163818904f6 0x15b41bf87e5092e 0xe843ae858b0ad6 0x169c39983d51676) (w 0x4d42aa8693109a 0x23209ac32b081e 0x1552058c7330162 0x92e09a83a70496)) (q (w 0xb64383838f0621 0x92e399878f0496 0xcac39983a51251 0xb64383824b0eba) (w 0x14b401e427b8f1e 0x1f7c03188eb09b2 0xc3c24c85df110a 0x9ec25087e50b5e))) (q (q (w 0x21341958733032e 0x92c3ae85550d26 0xafc09a83a70622 0x20a43c782d90e0e) (w 0x1a4c4268135074e 0x4d61ac803d8aaa 0x92e05780a90ced 0xf427a80b11249)) (q (w 0x125c3f2403d826a 0x4d624787dc8163 0x8da13dc01d0e0d 0x11b2163c22104e2) (w 0xee426f42f185ee 0xa54088432b875e 0xdfe247880a8223 0xdba1c7c4910cc5))))) (q (q (q (q (w 0xdec4c543a19676 0x47e00e811e877b 0x1bca03ac0751599 0x12643f343d58622) (w 0x103e09581348817 0x1f94091c0050245 0x108619b85548837 0x97a1d2c1030749)) (q (w 0xbe1ad8031005e 0xbe017803b125d 0x2cda01dc1950fcd 0xcea212c13b0282) (w 0x1c9408f42a7854e 0xcec23a89588677 0xcee2aa86930b1e 0xbe434a883b0365))) (q (q (w 0x6ce2aa869d0c6e 0x18a41f680a505b9 0x5ce323817307ba 0x112a16ec131046d) (w 0xfe43af43dd8832 0x10ce1fe876a884f 0x1dac221c1c908a5 0x10ca223c573092a)) (q (w 0x111c08f875d092a 0xdd62ce83748867 0x237c2aa876b0886 0x2e2221c4330ed2) (w 0x21a40e4875f0b52 0xcec08f88290ed6 0x1d7a19dc75d0326 0x19ac3b683f901de)))) (q (q (q (w 0x1da422186b30676 0xd4c32e44478866 0x1c6c26c84e30336 0x285452e84c10a82) (w 0x11341d786db06f6 0x1bec05982490cd6 0x1d943ac876b0842 0xcec4348551057e)) (q (w 0xdd417984430d66 0x9262198769088e 0x225a1a9c2790a09 0x138c12484518f8a) (w 0x28541bd86db06a6 0x150433586310eb2 0x110c3598a5d0982 0x1da422383750ed6))) (q (q (w 0x1acc19d84270866 0x92621987690886 0x1d5c21980cd0ed1 0x1b2c3b542498492) (w 0x10ce20f80050677 0x1642221c0330325 0x1a4c11c884d09ee 0x2c3af8555083e)) (q (w 0x1db42b080330eba 0x1dac06687690886 0x10cc3af4033800a 0x1dac3ae811f0016) (w 0x142db4443800a 0x2b340e9871b0bfa 0x1d8c019844312be 0xa1c2b140338492)))))))) (q (q (q (q (q (q (q (w 0x204401982a109fe 0x74c38d86db0bfa 0x1504221895f159a 0x9243b1845b067e) (w 0xfe43af84330eda 0xce12487630886 0xca0e9ca6908d1 0x5840e44033949e)) (q (w 0x1d7a019c0330ed6 0x1d720b0c03303b2 0xcc3af816107f2 0x1f220b0c9bb0067) (w 0x293c3b54249800a 0xff419d433f87fa 0x2fc012829a8677 0x60c02186270822))) (q (q (w 0x1af41d989191342 0xd444ea80e101f6 0x1d5c01987590eca 0x99413c841d0ed6) (w 0x17ac27a841f0eda 0x21fc50a869d0bc2 0x1a4c4268a5d0d36 0x11343ab876b0aaa)) (q (w 0x155434d887f0676 0xcfc1fe876b019a 0xff43b584210df6 0x3343ab87590eca) (w 0x3360b08025884e 0x1d8406682490ed5 0x9601287690066 0x1d72066c56d00c5)))) (q (q (q (w 0xaa0b0c02503b2 0x2dc25d858f109a 0x126c24886950d26 0x1d7c0e4876b0aaa) (w 0x64c08f83d902c2 0x1d843b280250eba 0x9aa012c6db0066 0x10ac466402b8942)) (q (w 0xfe400e803c8067 0x2dc1ff81d4816f 0x28642c440b787f2 0xbac41c41618b0e) (w 0x1bd20a9c0b502a6 0x172434a4183883e 0x64e54e85550a2a 0x72643a883b105d))) (q (q (w 0x7663c8800b0f1d 0x69a124c01d0d8d 0x157c49941a784f2 0x16741ba8681082a) (w 0x1418384970fca 0x6c0d381630596 0x2e43c783ff0fb6 0x195c0cc40b98b3a)) (q (w 0x131c2648a2b1506 0x16242c5856b0ada 0x942ce853b0e66 0xf6c15241a78172) (w 0x1494152429b8146 0x14ec39980d90b0e 0x36605c80250b3a 0x2a0c06c85830535))))) (q (q (q (q (w 0x942ce84310852 0x1b9a05cc6e70172 0x2e40d380d984f2 0x2e401487a48173) (w 0x1f7c058802989ea 0xa94058c025000a 0xcc409583c28173 0x28c01480b901b2)) (q (w 0xd5c23640b98162 0x1f7409583e505c2 0x28c014853b0836 0x103c3ef40d98162) (w 0x11a409a41a7800a 0x28c00287df05ee 0x2e406c8581034e 0x2c401487e50a76))) (q (q (w 0x2c62fa86b68053 0x1c1c58587431505 0x16542c882d109b2 0x2134049855f0ad6) (w 0x1e942d185550d26 0x24e01487e7016e 0x24c05cc42f0dcd 0x1e94149875a8127)) (q (w 0x36601487e7016e 0x36438380ff0dcd 0x2e43c540938126 0x28f453640938126) (w 0x185c1b081b30222 0x18dc2b084ad07ba 0x21fc349884d0d3a 0x9205cc5550d36)))) (q (q (q (w 0x2cec11540d982fe 0x46c153411184ca 0x4ae0958024826b 0x5fe2d781fb0625) (w 0x1d2a0d3c319023d 0x12840d9c7f5000a 0x5ee0bd802483f7 0xa6e21f843d1595)) (q (w 0x79e01281e70fcd 0x1b42152c0050fbd 0x1d32153c6c70016 0x31c06e42f787fe) (w 0x72e0e5871481bb 0x126c38680910e15 0x125c3864313892a 0xc4c1fe87148633))) (q (q (w 0x238a189c71704f6 0x1c4c0e5854b05c6 0x6620e5c7170626 0xf3c09c8169125a) (w 0xaf414882b90552 0xc5c38280ad07c2 0x15440e5826310e6 0x1be4132801d0e0e)) (q (w 0x8aa0b4c10b0e2e 0x72e085826304ca 0xb34201838f0d05 0xc5c15c832512a6) (w 0x42c13188730aa2 0xbbc3e842cd815a 0xb3415e42ef8322 0x72c13a82ef0572)))))) (q (q (q (q (q (w 0xb3613182f30aa2 0x149c201849104cd 0xa441838263057a 0x179c23f817c84cf) (w 0x99c04c87350c62 0x9d415c8a2b028e 0xb344a382630526 0x2ad40f341cb8396)) (q (w 0x72e0e583f90aa6 0x21e2019c5a30065 0x41c3ea41e78a9a 0x74c381410787fa) (w 0x56408385410982 0x107c0c94107864a 0x64c1fe874c8327 0xc9c08386710966))) (q (q (w 0x9bc2344107863e 0x9408389f70327 0xc9411d81e70d06 0x276c304410794d2) (w 0x79e279850683a7 0xfe433b800b05ed 0x6440f34267863e 0x64618f800502b2)) (q (w 0x19c420f82150185 0x1a0c39381910b3a 0x19040c58005014e 0x99c344831f062a) (w 0xddc1b181590792 0xc7a061c3330712 0x64606187d503a6 0x1a241938655034d)))) (q (q (q (w 0x64406187d504ce 0x298c1ee8a928187 0x19e408386768323 0x8cc17183c70146) (w 0x7242ba86b10d56 0xc9c29e84690966 0x107c2b0831f0232 0xfcc33882670d12)) (q (w 0x5641928a690186 0x8e42598192820f 0x1a2420f81070faa 0x30c1f9867104ce) (w 0x30e0ac832514d2 0xac41fe81d30fa9 0x251c33883e90186 0xfe434441078ce2))) (q (q (w 0x64e05188e28233 0x47c1fd801b0d11 0x6b42a48193004a 0x41c1b5836506e2) (w 0x1c120c9c1590ce2 0x6b40ac80b30396 0x41c1b5836506e2 0x69e33880b70cca)) (q (w 0x342083c011020d 0x2cc12540d18452 0x72e21c829a8393 0xdba0e9c94b023d) (w 0x4041af410f821e 0x5760ae811e83cf 0xb92114c299023d 0x9bc178424b8216))))) (q (q (q (q (w 0xa46252864684cf 0xd9a060c2cb0181 0x7fc012429b81fa 0x806100802483ff) (w 0x92101c2030049 0x7cc01241398272 0x82e105802483e7 0x92106c20d0049)) (q (w 0x83c012426d84da 0x5be0b78024841f 0x920fbc1f70049 0x14401241f583ea) (w 0x12e025802480a3 0x92094c1290049 0x51c012426384c6 0x5260a48024828f))) (q (q (w 0x920a5c14b0049 0x53c012415182a2 0x49e0938024829f 0x92096c12d0049) (w 0x5c4012404f809e 0x5360a6802482e3 0x92051c0a30049 0x5f4012417782ee)) (q (w 0x960bc802482fb 0x4da0afc16302bd 0x58c13b413782c6 0x289452e818682c7) (w 0xb2c45182f908a2 0x1a742e786370c82 0x1f542aa8693109a 0x8343fe41798326)))) (q (q (q (w 0x5e433285a504da 0x5641c18705002a 0x19c400e801b020e 0x8a00ac1930faa) (w 0x245439a8023833a 0x4620bcc2cb013a 0xdac1b881ad002a 0x56338810706ca)) (q (w 0x8e44b802305f1 0x1c1421081a70d11 0xc5432083eb07ee 0xdc40d685510642) (w 0x41c191836506d6 0x19e40c987d50ce2 0x98c31c4119802a 0x1c140e581c90036))) (q (q (w 0x213408c859505a2 0x157c00e85550d26 0xdc40d685510a72 0x994085836506d6) (w 0xc8c19280150cf2 0x64c3ea8671020e 0x41c1a18664820f 0x21dc33880150cf2)) (q (w 0x9940ac80c3064a 0xa4c11540158ce2 0x42c17184070187 0x1a2400a841f04c2) (w 0x29c3328a3907fe 0x1f5400286830316 0x1a22083c7d5145a 0x5408383f90dae))))))) (q (q (q (q (q (q (w 0x2c2848688802b 0x5600a8677020e 0xd74397839d02e5 0xec4147888515ce) (w 0x4664788561032a 0x28840b9c34d07ed 0x11ac234832d0a4e 0x288428e81728317)) (q (w 0xcb419780ab0316 0x14402417388d6 0x9b4185418b9026 0x80c0fb81988327) (w 0x6b641b88aa834f 0x88412081f90409 0xb404341f78432 0x14d4371402d8116))) (q (q (w 0x26412a825b057e 0x163c2a7814f091a 0x80c06c4087909a 0x80e1018176840b) (w 0x31c064806f020d 0xea2037c0f301ee 0x7fc0be40c78256 0x41e0a7817c81e7)) (q (w 0x78c53282c1047d 0x180c1748234847f 0x9de39b81290272 0x9741b481470495) (w 0x66409c80d88497 0xc60bb81490062 0x4c00780090029 0x15c10081b68013)))) (q (q (q (w 0x6c406c400f824e 0x4e415440138356 0x53405a81d6824f 0xa2c093414d84c6) (w 0x5e2093c26504c6 0x45a0bcc23b00ba 0xb4044805900d2 0x1a6036800880b3)) (q (w 0x152007c4cf001d 0x4e41024055865e 0x11a429a8236822f 0x6c625981ab84de) (w 0x44003800d0029 0x3624a87ec800f 0x8c2008c2930361 0x80404541b18442))) (q (q (w 0xd2a02bc0fb00ae 0x22e1da8799142a 0x5660ac88bb0591 0x5620dbc9ed046d) (w 0x89416e4159800e 0x88448641d784de 0x4c4267899e840b 0x13402a425d84f2)) (q (w 0x65c14240558266 0xde01b815e8517 0x127c3f680910fd5 0x6942ba42a98932) (w 0x26c4c442b18d2e 0x8ec02e85c2857b 0x78c14b84108583 0xb3609580248593))))) (q (q (q (q (w 0x4b6027812d01b1 0x1fbc3c881790e11 0x1a404442dd8c6e 0x83c034c0fb02ce) (w 0x1a41e280088113 0xfca172c20f02ce 0x10fc32942ef9326 0x2cc1e2806d0672)) (q (w 0xb92036c00701f6 0x14c41aa42e581f6 0xbde26c87c685e3 0x11244c280890da1) (w 0xa7414380088113 0xaec007430b8982 0x1e9c20f87b4801f 0x22e43f808a8577))) (q (q (w 0xc4e35b86b50bd6 0x15c03580d10331 0x26141058a850656 0x3f41d783b90da2) (w 0x125c3d84057800e 0x346003819880d7 0x1ff20ccc0070fc5 0x1c1594315800e)) (q (w 0xc5e00388328567 0x7e215cc0070571 0x1c2ef41f9800e 0xc86003833c863f) (w 0x24c2191c0070cb9 0x1c1744325800e 0xcae003891c85d3 0x3c208dc0070235)))) (q (q (q (w 0x1c18040f1800e 0x27e003809e8603 0xe9214dc0070535 0x1c1d04331800e) (w 0xcee00388ba8673 0x4d2037c00700dd 0x1c0fb4135800e 0x69e00381a683ef)) (q (w 0x92a018c0070061 0xb6438a4007800e 0xc360cc830c8497 0x200428984c1050d) (w 0x3f40ff830c850f 0x47406c430d862a 0x75440f411d82ee 0x2abc48883f4867b))) (q (q (w 0x44c3f3433f87b2 0xd2e32d83ec8227 0xd361e9820f1509 0xc5418681f3062d) (w 0x7fe0ff80d0862b 0x3c218bc19900dd 0xa43f4406780ce 0x3c61e080088053)) (q (w 0x521a8c11f0051 0x52027c04f0096 0x7cc0ff43558042 0xd7e252888483ff) (w 0x19ba1b1cb0b0011 0x2b62a880ad044e 0x22113c05105c9 0xfe43c840db81b6)))))) (q (q (q (q (q (w 0x3c61e580f085cb 0x1d41d5843f01ed 0xa841854075959a 0x1fe415e430b8a82) (w 0x7b41dc807e857b 0x104c0344365808e 0x79c513801480d3 0x162080c1010422)) (q (w 0x16651380150092 0x4020f3c0f103f2 0xf43d2410187a6 0x166078805883f3) (w 0xcc1e6829301a9 0x35624d80808067 0x342108c20501a1 0xb1c068436783e6))) (q (q (w 0xda61708468858f 0x8ec02e84790231 0x21342c786951076 0x155434d887f0d26) (w 0x1744b64119814a 0xd7c08c436b8476 0x4662aa8693109a 0x13041b7ca610355)) (q (w 0x67c008823886e3 0xdd624c87aa8023 0x9bc0d4801306d1 0x2682009c12b01b2) (w 0xebc020844f04fa 0x136409d850f059a 0xa04352890914c6 0x67420485b3030e)))) (q (q (q (w 0xbe41b881db0376 0x111416588a31132 0x173c31b812b05e6 0x1a4c426869d0bd6) (w 0x6a62aa869b10fe 0x4ac26082790355 0x112c36f86330357 0x6a42aa869b10fe)) (q (w 0x1e5c56741a980ba 0x84400442cd9642 0x846566829d09d2 0x1a940a08a6315c5) (w 0xbe4532823f0502 0x1a1416588991146 0x213443f89bd0582 0x1a6c31b85cf0bd6))) (q (q (w 0x13d42aa869d0d26 0x1632140c2cd0352 0x9e426088ab081a 0x105436f8633053b) (w 0x1a6c43f844b04de 0x6a40b182810aaa 0xe120d4c2cd05e6 0x734163428184f2)) (q (w 0x3ec19089f51056 0x104c00b8431001e 0x3e028812b04de 0x67420f872f030d) (w 0x228c17c81bb0d96 0x173c31b82cb1132 0x1554349884d0d3a 0x1b7c1408632802f))))) (q (q (q (q (w 0x16dc095844b082a 0x1a6c43f844505e6 0xb340d480170aaa 0x6a400b879b0942) (w 0x4540cc41a9859a 0xdf407e830905c2 0x1bd438b826d041a 0x1b820e6c12b0f6a)) (q (w 0x6ae0e683390356 0x420e6c1a9083e 0x4ac0e681ab0ac2 0x2462008c3830352) (w 0x1b4a0d5c9bd0fb2 0x107420b81ab0202 0x107c1c18717102e 0x60c1d38717012e))) (q (q (w 0x107c1c184450576 0x16940b1822a8203 0x130426d82f11156 0x17ac13784150202) (w 0x155434d887f0d3a 0x1b2c008805d0352 0x40610d85948023 0x4ac0e6c26d045d)) (q (w 0xf7c15b8014858f 0x18cc36542b7832e 0x443c483390022 0x13dc53f40118352) (w 0x26dc11c84b90436 0x1eb415d87b50f62 0x65c1634239888a 0x67c14982c6859b)))) (q (q (q (w 0x8e416686f50ac2 0xaa11cc1a90022 0x8e611c81a90022 0xb1e2db82810dc1) (w 0x52166c12b0061 0x3440f982cd025a 0x14c41048221069e 0x136c163826d0462)) (q (w 0x4ac222826f082a 0x21c421f800e825b 0x2d1c16386e10d86 0x111410b87b10e02) (w 0x2cec0e642098256 0xe0c0968209042f 0x155434d887f0256 0x107420b81aa825b))) (q (q (w 0x8e4015812c8357 0xd9a015c1a90022 0x12c11080d90026 0x9bc0cb828b0462) (w 0x1b7c096c26d0256 0x6a43c480110f36 0x3340f341a98056 0x79e07e80970826)) (q (w 0xac3cd84a10351 0x9e417740118022 0x105420f881f0982 0x732015c12b04de) (w 0x4ac54787b3032e 0xada0d4c81b0056 0x83413680d90096 0x1c52025c12b04de))))))))) (q (q (q (q (q (q (q (q (w 0xfcc29980d302e6 0x47c40f87e70982 0xac02587b30352 0x207a015c81b0256) (w 0x9bc20a841f053a 0xa5c10f8a808353 0x58c0d488131372 0x1e7440d802b05e6)) (q (w 0xb0411f41cd8022 0x173c2f588a3137a 0x50422586730c6e 0x9e4409830b1016) (w 0x73408f881f0fce 0x206c17981630352 0xae008879d0056 0x105420f81ad103d))) (q (q (w 0x204c05282ac8353 0x6a422541ad8ac2 0x73640d87b3032e 0x15d42bc81a50201) (w 0x65c0d488130ac2 0x20ec40f881b0f66 0x734333884d0cd2 0x406008879d0056)) (q (w 0x1ecc0808197021d 0xae008881b0056 0x13041f9853302e5 0x4401586f28203) (w 0x107c140881e8057 0x43e22285b7082a 0xa041c98a21001d 0x5ac40f41738256)))) (q (q (q (w 0x51438a86d102e6 0x16dc095810f01a6 0x2c843f3844509ea 0x43e37987b30596) (w 0x1e74087812d0de5 0x6f2087c02b0022 0x84426887f12f6 0x282c142862d0c6a)) (q (w 0x7ac16581631146 0xac409805d05e6 0x3920b1c0110f3a 0x1cbc47385ef018a) (w 0x1cc1898a0b134a 0x6aa062c09d05b2 0x176c2ee85e70cda 0x10540aa805306ca))) (q (q (w 0x4f4086816c81cb 0x24841ca80650302 0x14c2fc85d302aa 0x1fc03e85c30002) (w 0x17ac30385e1137a 0xee40728b470ce6 0x79c368804703da 0x1c542098097019a)) (q (w 0x9e40b187b3018a 0x117c08f881f0fce 0x13d43ce881300ba 0x6008810f0056) (w 0xb2c0b1829301cd 0x14e008841f0f3a 0x540558067061d 0x65c09881330332))))) (q (q (q (q (w 0x562032c0fb012e 0x11b41f8832d1442 0x14ac29a853704de 0x65c27a826f046e) (w 0x21b44054067812e 0x1b4403a83b900fb 0x4cc03281990156 0x16c42b080670262)) (q (w 0x3f422284f50ae6 0x6b43f380c50e2a 0x420f80530f66 0xac3ce881300ba) (w 0x22a000c011021e 0x2543c0402b8bd2 0x4400086f280a7 0x47c1fe80288003))) (q (q (w 0x9c40d840118002 0x19e20f8a8e80cb 0x8bc1498397110d 0x28c1fe87a50ac2) (w 0x1d63d6841f0256 0xb5c35182730f5d 0x15841d88479121e 0x1e941ec808b814a)) (q (w 0x1eac03a814107fa 0x29c002841f00ce 0x256149822e80eb 0x146a055c3fd0001) (w 0xa5c23d82cf0c16 0x74c0b58aa7072e 0x3161ec8561080e 0x18cc3c480ab0f1e)))) (q (q (q (w 0x29c03a87970f2a 0x442b98001000a 0x1d604a89b88023 0x99a04ac12b045d) (w 0x1d2055c12b06ae 0x1d65908029083e 0x4c0bd81c701a1 0x9bc03280ab01b2)) (q (w 0x28c03a40138256 0x1d600083fd0256 0x126024804d0029 0x136008849700e9) (w 0xff40268b210fbd 0xd42026c001000a 0x4403ac3fd02b6 0x134055c0050f2a))) (q (q (w 0x65c376404d8002 0x1403a80950f56 0x40518011009a 0x187c0fb839e80eb) (w 0x14c1cb86bb0d9a 0x1f7c20f80a50452 0x6bc0cb83fd06a2 0x1424b818b0f56)) (q (w 0x125c37640538aa6 0x403a800500a6 0x4055804d0022 0x4624c87b28003) (w 0xe3418284e901a1 0x18dc095836e809b 0xb2c26085550d3a 0xce43d340538932)))))) (q (q (q (q (q (w 0x1fda029c00100a6 0x43f980530812 0x126402586e880a7 0x43f980530f4e) (w 0x16341c3800880a7 0x13413a856d040a 0x1304150854d0f76 0x9bc08f87f70fb6)) (q (w 0x842026c45b0002 0xa841c6845b04de 0x1fcc02987ed0a9a 0xd541b540758002) (w 0x105410c80dd036e 0xc6c0c2898b032e 0x1ba4384858505ae 0x11f40ae87110f4e))) (q (q (w 0x1c41ec860d095e 0x158403a87db014a 0x213402987ed009a 0x1a54349883b0b1e) (w 0x174137845f0aaa 0x13600087f30fde 0x134029c3fd0fe9 0x4ec4d440758002)) (q (w 0xb2c06c81770082 0x4ac0518065034e 0x263204ac0a504de 0x2540a080a50596) (w 0x400287ed0dd2 0x25405387a6812b 0x1343fa80750fb6 0xfe4026c0010fe6)))) (q (q (q (w 0x24e00e809280eb 0x1340498409074d 0x24c1d3409580ea 0x24c1ff803a8127) (w 0xee0268075012a 0xbb2049c00b03f1 0x12c1ea409587fe 0x52055c3ff0097)) (q (w 0x213c18b80f5006a 0xfc44fc805f086e 0xc7c10380630a5a 0x9bc0cb830f03fa) (w 0xc0401ac3d50b5e 0x9fc38a88650662 0x24c05387e707b2 0x25405581410b5e))) (q (q (w 0xec03a800108e6 0x141764095809a 0x6d436840ab8f56 0x178c35a897d0b36) (w 0xb645578aa9127e 0xd2072c0a50b5e 0x39438a88650332 0x202c1ec838d0096)) (q (w 0xe9c2b080a70fce 0x25404980ab016e 0x13401d80750002 0x2c1ff881a806b) (w 0x13401a80750fca 0xee00082e4806b 0xb0c15e404b806a 0x17ac31b82d10512))))) (q (q (q (q (w 0x155434a883b0d3a 0x2d543ce404d8ac2 0xd4025807583b2 0x72c00740358002) (w 0x13d400082810726 0x1b24374812b006a 0x1a7431b82dd03de 0x13d42a985550b6e)) (q (w 0x14c000803505e6 0x85c3d3400f8002 0x3e000812b001e 0x3c025c4a10069) (w 0xd400780010366 0x1ba2007c0010fee 0x1024049c7a7025a 0x14c01a800f0002))) (q (q (w 0x6cc025800f8002 0x3e0008035001e 0x155434980710125 0xd400787db001a) (w 0x4c374400d8002 0x343fa80a30002 0xd400081fb0002 0x15d2007c3f9001b)) (q (w 0x25b430884230972 0x1ca401240138b86 0x92402882cb0256 0x155434e863703de) (w 0x8da012c00b03f2 0x210c3ef814b0572 0x4ec48182190a2e 0xe9c2e7884d004a)))) (q (q (q (w 0x1554204869d0d26 0x9bc00581f90596 0x4ac007800d006a 0xe9c1a881d4804b) (w 0x14e09683d480a3 0x1f9c02981950f65 0x34012800f00a2 0x9600683ff006a)) (q (w 0xa943f3404b8096 0x14424b819500a7 0xd400780250096 0x24e06e801480e3) (w 0x12c02883b10fcd 0x3c0894095801e 0xc72055c04b1016 0xd2c1ec864b0b8a))) (q (q (w 0xf642b0813f047a 0x10ec1d640e5814a 0x75c0dc842d00be 0x8400a80dd109e) (w 0x164426c84dd0026 0x243c49f82190d6a 0x3427a805d105a 0x2941ec80350ac2)) (q (w 0x65c072845b07e2 0xb5c05586a307aa 0x125c405809505a6 0x204c176821d0206) (w 0x14402e845f0fce 0x3400780250096 0x341ff8071006a 0x403a803b001b))))))) (q (q (q (q (q (q (w 0x98c0634001801a 0x3e24c800d8002 0x61a009c4970019 0x24540f180258cfe) (w 0x21341f488990e6a 0x1a7431b87f90d26 0xbe201ac00d0aaa 0xfa444c88970a32)) (q (w 0x18dc3fc8693109a 0xee00685550d3a 0x8402a80970029 0x299436685c30dda) (w 0x341f4889903d2 0x12e00080910f86 0xb141f48899030d 0x1b41c9896880bf))) (q (q (w 0x5b420980470d9a 0x104402f81a10dda 0xb141a3813b0096 0x181c085803b057e) (w 0x155434e86370ff2 0x4048880d001a 0xd40b4800f1012 0xc8a007c0010122)) (q (w 0x494004841509d6 0x1b4426c839304ba 0x9bc0ed81e90a16 0x112416884c1001a) (w 0xd622f8279050e 0x179c43f809b0779 0x25d4318863509c2 0xee1688a0b122a)))) (q (q (q (w 0x3401d80350de5 0x202c3e983e91132 0x34201ac0010122 0x25c00a81531236) (w 0x96411686f30216 0x404098813305d2 0x42c01a87150166 0x207c3fa80010aa2)) (q (w 0x1a2007c00f1036 0xd61e980970092 0x32007c3f9001d 0x4c40540478942) (w 0x3c0008091008e 0x341548000801f 0x155434d887f01de 0x11e00783f90027))) (q (q (w 0x11c3fa81cf001d 0x158417a883c8093 0x1fd4007841f0092 0x13ec302404b808e) (w 0xa5c4338a8680bf 0x1b622f810c80d3 0x5b4022c0450b85 0x262402f85f700da)) (q (w 0x1f4c1f48899086a 0xb14167804b001a 0x85438a83470276 0xafc00787f5083e) (w 0x408580470092 0x1fd4025841f00d2 0xfe4023800f0ac2 0x2624411809a801f))))) (q (q (q (q (w 0x2a2c0f181dd083e 0x75c3794047883e 0x3a024c0010216 0x12640ea400f87fa) (w 0x3404883a7060e 0x1f9a025c00f0002 0x340078899009a 0x12c00f800f0f6e)) (q (w 0x1f6c023803a8097 0x1edc3ef86f70b52 0x3404888990fca 0xd4400082e30a96) (w 0xd4400f804b001e 0xd4201dc04b001e 0x3c01d81eb1136 0x1f7a01dc04b001a))) (q (q (w 0x400780910816 0x9bc1554047801a 0x12e00082e30a96 0xb8c02582d50391) (w 0x40858707008e 0x20f2023c03b001e 0x42c137841f0186 0x13608f85610002)) (q (w 0x4e0238013023d 0x204c3fa841f0189 0x24411d80131016 0x4e023811f0002) (w 0x1ba02fc0ff00dd 0xfc44fc8115086e 0x9bc293824f04a6 0x24a034c0ff0002)))) (q (q (q (w 0x42c196842d005e 0xba2017c0ff0002 0xec38a80010092 0x74421b80f68093) (w 0x1b611682b31632 0xa4c25989610ca1 0x154041846b054e 0x10da02ac133065e)) (q (w 0x1be02f84cd13f2 0x17c07b8189006d 0x244041802f086e 0x42c12f80ff001a) (w 0x42c12f806d0002 0x1a41e880ff0002 0x3c02a800c805f 0xbc1c8806e801f))) (q (q (w 0x1bcc024800f1622 0x4c00587151036 0xec000826f0ac2 0x180a007c047023e) (w 0x134384804b05aa 0xec08586f70b52 0x400782e30a96 0x1345b04013808e)) (q (w 0x400782e30026 0x12844fe400f808e 0x3400780010122 0xec04883188027) (w 0x3e007800d0002 0x2bc05482d50029 0xb8c085800f0096 0x1eaa007c0010026)))))) (q (q (q (q (q (w 0x13841a940118022 0x105404d86e11316 0x112c50a84c106f6 0x1c043d387b10f6a) (w 0x17ac007826f0f42 0x21fc349884d0d3a 0x4e00685550d36 0x1eaa017c0390001)) (q (w 0x3c00080910026 0x4e00088990072 0x4c01786d70f4d 0xac3ed4013801e) (w 0x1e9a01bc7b70e0e 0x343d087010056 0xb5409a402b801e 0xdc01581750077))) (q (q (w 0x155434d801309ea 0x444c800d0216 0xae0c184068027 0x154419a82d51245) (w 0x1ecc3f3811b02ea 0x3c000810b0026 0x24401783748027 0x12840068001001e)) (q (w 0xf8c3d9402f801a 0x278c0e3872b001e 0xcd412b80b502be 0x1f9c08d81750aa2) (w 0x4c01787b31016 0x3400080910216 0xa643fa4013801e 0xfa4017871500a2)))) (q (q (q (w 0xcac40d402f8026 0x202c38a833f07aa 0x740ba83a7011e 0x4c1f4802f05da) (w 0x4e00780010122 0x3c000809106e9 0xde44a1401d801a 0x340008091003a)) (q (w 0xbfc3f3401d8026 0x3c000823b0f66 0x7600e801301c6 0x3400080910021) (w 0x128401c4011801e 0xbe008800d0002 0x4c198804d0fe9 0x40088175003a))) (q (q (w 0x202c006872b005e 0x4601780010122 0x1e9a009c00f152e 0x152c37b85a9009a) (w 0x4c000801105c6 0x1eac006806b001e 0x360008091001e 0x4400682690101)) (q (w 0xec014400f8002 0x3417182690216 0xaa009c0010022 0xff4008401d8ae6) (w 0x1f7c0ad87da8057 0x4c00080910056 0x3e00883ff001e 0xa4c134801d0fe5))))) (q (q (q (q (w 0xe9c137836d032e 0x3400880010686 0x1bb2009c00f07d2 0x8ec00983d702b6) (w 0x65c1a183a70122 0x9bc00783e906da 0x441ff800d0002 0x1e7c1c1881e8003)) (q (w 0xe0c380400d8e2e 0x1c1a007c7890f66 0x463c787e70706 0x342009c1290465) (w 0x8040fa81610ada 0x1ffa00ec00104ca 0xae16282cf03ca 0x1b040ef8a5b030d))) (q (q (w 0x1b7c3cd879f006a 0xbe4414819d03b6 0x1a4c4268637112e 0x1a7402e83370dfe) (w 0x10c0e1402f8aaa 0x119201ac07f00f6 0xebc1ad8591064e 0xa441b085d9006a)) (q (w 0x6940d081a30fb2 0x175c0158411030e 0x1e7c20982270d82 0x1a4c426867b0bc2) (w 0x25c027879b142a 0x1a7434a87930dbe 0xcdc37f869b10fe 0xb14167805d0aaa)))) (q (q (q (w 0xd040778001005e 0x1a6c43f8ab90922 0x5c3c985551132 0xbda015c0010036) (w 0xbe48486a50276 0x28401783730d59 0xbe401181bb033a 0x18dc16585cf1146)) (q (w 0x1a4c42688990d3a 0x122c248849f0aaa 0xac3c887eb00ba 0x5c3de40238002) (w 0x162015c00109ea 0xbe04b80fb0826 0x8c27a802b13ad 0x2c42e040238002))) (q (q (w 0x419d838a8057 0xde510809e806b 0x6dc02d852b0a6e 0xee04b80e1006a) (w 0x69c01f81490701 0x37c19980c901d6 0xcec00a803506b6 0xfe0008097009e)) (q (w 0x14dc17884c7006d 0x3b431740378a56 0x4a419d8035007e 0x13c01d823702e2) (w 0x9e401b8449012e 0x1dc05f40358826 0x18b42f1844d05fa 0xee1658079108e)))))))) (q (q (q (q (q (q (w 0x9e401b80350455 0xac2cc40358826 0xec1dd83990736 0xae165809d00e6) (w 0x22401d80990069 0x204c01587150826 0x107440f829f1036 0x282c02e8415083e)) (q (w 0x2ada015c79d0596 0x213435682fd144a 0x199c05086370b9e 0x112c092803b0ce6) (w 0xd3436880358596 0xac0698715012e 0x1e743fa805d1036 0x1c5403085c08057))) (q (q (w 0x3c42fa802f010a 0x1b444c286b7003a 0x13d416588831122 0x1c842af83b704f2) (w 0x207c13c858b0546 0x427a8415083e 0x207c00e802e806f 0x1b444ab816b0526)) (q (w 0xdc06981450e2a 0x1fd401584f50b6e 0x6c379879d0596 0x8e00080230fea) (w 0x89c02c85b70039 0x1b8413c86c30c4a 0x9f40218918803b 0x104c00e87d91342)))) (q (q (q (w 0x25c15d841d082e 0x17ac3d687a70dc2 0x155434d887f0d3a 0x112c3d3401d8f66) (w 0x155434d887f003a 0x1e9c007801b0f66 0x402e80230f12 0x5409782e8801f)) (q (w 0x42c059809704b2 0x760a682630aa2 0x1cd4520819d0049 0x18dc0778169122a) (w 0x21fc349884d0d3a 0x112a011c5550d36 0x96417481270306 0x21fc01180b3003a))) (q (q (w 0x6c2aa82630d36 0x3c44c85510216 0x29040c340238002 0x1cd40ce8a5d1052) (w 0x7438482d1122a 0x1a4c426869d0c6e 0xaa444c86e90aaa 0x942011c00f0046)) (q (w 0x2a9c53e816b038a 0xabc15d87b5080e 0x6c37082630f4e 0x400780230f4e) (w 0x207c16881ce8047 0x98c00e82af0e2a 0x1ecc3fa801b0de6 0x3e000800f0046))))) (q (q (q (q (w 0x1e943f380170fb5 0x98c1574017801e 0x298c05c83ba803b 0x107c25d8a3b1466) (w 0x1b9c00e83a70ac2 0x5c3c78a150036 0x1a6c41d884d10fe 0x1f6c2aa86950d26)) (q (w 0x1edc3f387dd0fc2 0x3e000800f0f4a 0x65c07e81990611 0x7613680f2802f) (w 0x2cec10685a50325 0x54094822e8047 0x66409c811c804b 0x2b400a402b85ce))) (q (q (w 0x53413681390252 0xde24d8038805f 0x4e409780310029 0x5604b8017031a) (w 0xe8a018c0010035 0x45c00b403f8132 0xc5402785b1041a 0x8a021c26d012e)) (q (w 0xae136820d0056 0x67c158821b1051 0x1a5441d8561083e 0x11e2aa8693109a) (w 0x169427e83b701b5 0x126c0f08713041a 0x1c2c3878047001a 0x41c1823b0daa)))) (q (q (q (w 0x1bd42548046801b 0x1a5441d80430306 0x437540498aaa 0x8ec01582828097) (w 0xd9c0be402b8002 0x13c0128151003a 0x2cec1368097019a 0x132439d8ad2803b)) (q (w 0x8342d280230332 0x12c06a8b3b04ca 0x34024802b003a 0x22b4118400d801e) (w 0x8c0cc81390992 0x2cec132826d0b4a 0x20fc16d82508047 0x1bfc2b08933080e))) (q (q (w 0x8ba015c79f0c66 0xbcc0cb802b005e 0xe436f402b84da 0x126c04687928073) (w 0x4015803909ea 0x4a41df8b2a8057 0xedc06c83210012 0x13c10685a509fa)) (q (w 0x26000826d07de 0x1b7c00083430f7a 0x1b7a015c02b0686 0x1ef201cc3790086) (w 0xac1bc80390046 0x36000800f001a 0x3c1c180430e11 0xae00686e9001a)))))) (q (q (q (q (q (w 0x1c24015802313ad 0x4007800d0706 0x8c01b87908047 0x4007800d0fd6) (w 0x34018872c801b 0x1694482400d8002 0x1b9c0238315074e 0x1f843ee823b0022)) (q (w 0x343ed801b04da 0x1f72008c001001e 0x3c008878f006e 0x73a006c001001a) (w 0x5438a401185b2 0x9b440f87f50022 0x5640d86f3041a 0x9b400883150e29))) (q (q (w 0x5427a85b10de6 0x8ba008c7f5103e 0x1e742a8802f000e 0x1fd400d826d0022) (w 0x4007800d0fce 0x82c082802c800f 0x11344b583af0da2 0x23240e081428023)) (q (w 0x213412380e912f6 0x19cc33385cf0bea 0x1f4c04e82d90022 0xdfa008c0211026) (w 0x1c840088715003a 0x1e7440084150b1a 0x9440d82650686 0x145c1368b3b07de)))) (q (q (q (w 0x25ea008c0010abe 0x7fc1b080170496 0xf9c11081390652 0x21d44268111045e) (w 0x112c33486670b8a 0x200440987d30022 0x8440d83430f3a 0x9b459d83ef004a)) (q (w 0x1fd400085670a2a 0x1c00687e70012 0x82c56c4011801e 0x25ac03083af0da2) (w 0x17d443f80e9089a 0xb642ca86b70d6a 0x7403e4015813a 0x261c00a871500ae))) (q (q (w 0xc40d83430f3a 0x9b459d83ef004a 0x1f9c00880090fea 0x1bcc003800f001a) (w 0x343fa801b001a 0x19c40140038002 0xa003c0010f52 0x59c53c400987fa)) (q (w 0x3ec10783d30692 0xf7c02780350d8e 0x8544dc87070526 0x28c1308005083e) (w 0x400180290f6e 0x51c1758256801b 0x85438382230566 0x1e3c085854b083e))))) (q (q (w 0x243d28029001a 0x1b9a006c0030146 0x1f72006c00d0012 0x341fe8053019e) (w 0x3600080030aa6 0x29c00681570005 0x14c3ee848f0006 0x400185530012)) (q (w 0x400487db0036 0x1c441cc86148007 0x212422681f106f6 0xec0ce81bf108e) (w 0x3e410982cb0182 0x8ec02e88130f66 0x9814a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,1835094),(2,2040039),(3,1135012665925312567),(4,614076292352613152731062263848),(5,15100485719),(9,1098979476094623784),(11,7121271971551890366621),(12,6936718953624775114885),(15,68725315739679),(19,1116992773750194263),(25,96723400707162850021875767),(30,1013427576855535702),(31,1108019661101260823),(34,222655534145545),(49,1126006022265364637),(50,1098981125764972701),(67,15238051037565363609640),(69,309516143055792913240440627238),(73,66497856775239681491124356),(81,16711622696),(83,16711688304),(91,16980385985),(92,309521583738535046932978999313),(93,93695662009130803884531734),(94,1116992771199787073),(98,309517050156031035329307222070),(101,945892579987666630615304249388),(107,549486988798468127),(119,23623344225),(131,8523224525002375233576),(133,1499315),(140,4612231015561461162039),(143,1015895),(144,1035951067181654112),(145,1121513962543554646),(148,11074052136),(155,1026915284114505769),(156,11611185192),(163,100617059360808),(167,127005875298344),(178,4612140932571649646633),(181,68725987049534),(183,97317987590184),(186,12953526455),(188,11806461201007503663135),(191,72846082535912671599255712),(199,562997786338320406),(200,520009945222611798336601833894708668383276),(202,68725315739703),(203,12953559197),(204,106115691282591),(219,73752592410659409079017605),(234,139104865665144),(249,106114751782952),(255,106115355779112),(257,8892159400978337267752),(262,132504104607784),(270,1117010367547162744),(272,1532083),(274,12684992669),(276,6510272543),(279,12617973924),(282,1107989974287310998),(283,134153036513444),(289,1139547611097202752),(294,222656943636503),(298,855785096552431766),(304,2040053),(305,12416639016),(309,16107044928),(310,12953526312),(315,609134205963531583061456846888),(317,139102583504926),(326,8120352776),(327,25636610095),(333,633899355712766039507611148445),(340,1008906929965891625),(345,12685000861),(346,16711606436),(349,1135030264285339712),(356,563016478237237289),(367,4612235513111626752041),(369,16711622839),(372,105015642783903),(381,68723839197225),(390,77378373745326614755123240),(392,123709420699769),(399,132504104681649),(402,77379554359465331444269213),(405,8892344059559383851165),(408,1085491218207932575),(414,136353804157048),(424,16711860348),(428,1013416031312355440),(430,14021110831815758454861),(431,25636610155),(433,626470505961059945454511587487),(475,140754468692125),(477,277330608654923736974124138512),(490,136354543091868),(493,16577429688),(512,16644833367),(514,68725315715094),(516,68727597441079),(530,74962182358064795186700327),(538,1819512527936544812),(544,66526292484151),(581,1035953273654157408),(600,14020088513049668362285),(646,9150598491985956544632),(711,3383639),(743,3547447),(757,3547417),(774,5838921759),(793,1135007168165814326),(795,3547457),(805,1878068121400131634),(848,1035953271506673728),(876,153937466695687),(1044,25636610110),(1046,22951944214),(1053,3416445),(1058,18858303510),(1062,3383679),(1073,22951944259),(1087,3514721),(1095,1103486374659940518),(1099,66524816064560),(1114,9039760383413524357277),(1141,9113547359708362563741),(1183,3514711),(1188,123709420404822),(1206,26642759686),(1220,1783483730447679532),(1282,436899747228958742),(1288,136354743590953),(1304,8523251547150365376678),(1306,66526292525078),(1329,1720568579890094159),(1342,8389492833),(1343,68727597809726),(1352,67074571878460),(1363,8389509217),(1416,9150409306713055330424),(1440,127004733988935),(1458,132506654990502),(1460,9076879075184429351078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xc0048119023d 0x51c17582548013 0x47c001400d84c6 0x21fc25880ca801f) (w 0x1a4c34d883b109a 0x1e4c24885550d2a 0x4600085610f12 0x113405c84190775)) (q (w 0x218c1af8a630896 0x163c426887f06ba 0x1a54349869b1076 0x562b080030aaa) (w 0x28c417481390405 0x8a43508701029e 0x42c13180150f62 0x3c00180090022))) (q (q (w 0x21c40540118002 0x107c07780c50cce 0x204c3d9879d04c6 0xc004800f0022) (w 0x461f483508013 0x22a00ac0090006 0x196c325818f047a 0xaec22b83d9105a)) (q (w 0x2940ca80070f56 0x1e2b085730006 0x6e00a8009000a 0x1e5c3ca86330189) (w 0xfc502401d8ae6 0x152c010c3d9083e 0x984002801d0047 0x1e22012c0030146)))) (q (q (q (w 0x98400180250046 0x2400a801b0146 0xa3c16481908013 0x21fc1ae8693109a) (w 0x1a5441d85610d36 0x127c3d940158aaa 0xd7c00a401b8f52 0x1a4c2c7884d10c6)) (q (w 0x6a00ac0030aaa 0x93421a401b8002 0x107c0b28a0502d6 0x1f4c409880107b2) (w 0xc007801b002a 0x82004c0010012 0x7400ac54b05c6 0x9840028003032a))) (q (q (w 0x4600480030022 0x1ed400380150f11 0x98400887b10486 0x1e0018009000a) (w 0x65c00b8139045d 0x1004001400984da 0x29f2003c007014e 0x1c0078aa709ee)) (q (w 0x3e00c8136800f 0xc00384410f4d 0x1fd400281208023 0x83400486e8802b) (w 0x44306849f0e12 0x1c3f980030fd6 0x6543d340118002 0x47c00887f5014e))))) (q (q (q (q (w 0x29fa008c003000e 0xafc04c8a351682 0x53c2a78a3104b6 0x47c154848b04c6) (w 0x443c8810b0006 0xad200bc001000e 0x1fd42a582e304ee 0x1c240088791002e)) (q (w 0xf642b087a701ae 0x124c0038003023e 0x5c3fa80050fda 0x29c00080070fd6) (w 0xe00380170fea 0x1c3f5849b0029 0xfe4001c0010006 0x1e00087dd000b))) (q (q (w 0x1c005c00b0005 0x461ff8002800f 0x5600080071002 0x4240cb817f0649) (w 0x5e106826d0b5e 0x10bc1db80ff06c5 0x9ec2d180330622 0x155434e863702f2)) (q (w 0x143f480030fc2 0xf400287a50812 0x41a00cc0050006 0xa3444b804103b6) (w 0x95c15f825b0132 0x42c131854f029e 0x54248849f0fbe 0x143d280190f1e)))) (q (q (q (w 0x1400c878f06b2 0x143f240198006 0x5d419540198032 0xc00289488037) (w 0x7622080198032 0x62010c4910029 0x65440f400b8016 0x9b43ce87b303aa)) (q (w 0x2c00c83e904c6 0x961f4833c8047 0xa600c800b032a 0x8bc11a81291621) (w 0x223c009402b87b6 0xacc00681471622 0x8ba006c10b0056 0x341748139044a))) (q (q (w 0x1bcc38a80290f3a 0x942b083d901ae 0x3600c800b0046 0x343d980170de5) (w 0x52005c0030016 0x5d4198400d893e 0x5e006800a8027 0x8e00b80270031)) (q (w 0x9e00c80170179 0x14340db83450125 0x6645b2829b084a 0x5040cd84d91016) (w 0x2ec2cd82190276 0x173c35a8241048a 0x204c4168661127e 0x207c2b085af014a)))))) (q (q (q (q (w 0x65c0018103016e 0x1ecc3ce800b0032 0xa600b8023004e 0x324000800f046d) (w 0xc3c18f82070442 0x65c08185af0536 0x3c15f8028801f 0x9c3d980230016)) (q (w 0x5c37980170006 0x1ecc00f811e801f 0x6c379401f8e2a 0x5c007801f0006) (w 0x1b644b6401b8032 0x1adc14a85eb1312 0x158417d88291522 0x1ecc3e98813023e))) (q (q (w 0x2fa00fc0030026 0x10d41268045108a 0x6408f856105be 0x158416f801f002a) (w 0x6c00987b3023e 0x5c40987d3001e 0x6400a80030016 0x2022005c00307fe)) (q (w 0x1a4c1318021010e 0x3400e85550f36 0x9ac00580191036 0x2002005c0110016) (w 0x36000800b092a 0x34007c48f0015 0x2c24d87e6801b 0x48c00080050fba)))) (q (q (q (w 0x400287dd0016 0x2c24d8006800b 0x1c05e8004800f 0x5bc5b440138022) (w 0x23ac45a80650a5a 0x7cc0ff830300c6 0xc34007880b0012 0x9b410e83d5032e)) (q (w 0x13d400187b31002 0x4c003800507d2 0xc1ff80010016 0xffc000800b1422) (w 0x1c01240038006 0x10140024009800a 0xafc12d80990012 0x42c131814f04ae))) (q (w 0x1c006880b0a9e 0x40058a110006 0x22 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h16 h28 h42 h44 h47 h52 h58 h59 h63 h64 h100 h108
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u9 := (R u42 (R u12 (R u10 Z463 10) 12) 42)
  have u14 := (R u42 (R u12 (R u10 Z472 10) 12) 42)
  have u2 := (R u42 (R u12 (R u10 Z474 10) 12) 42)
  have u26 := (R u42 (R u12 (R u10 Z475 10) 12) 42)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695797 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4145,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1220,(R u108 (R (R Z2272 u76 76) u106 106) 108),Z3510⟩,⟨Z400,(R u21 Z1456 21),Z2639,Z3820⟩,⟨Z811,Z1637,Z2889,Z3966⟩,⟨(R u21 Z1044 21),(R u101 Z1932 101),Z3199,(R Z4045 u26 26)⟩⟩,⟨⟨Z88,(R u121 Z1268 121),Z2343,Z3579⟩,⟨(R u12 Z520 12),Z1530,(R u52 Z2665 52),Z3868⟩,⟨(R (R Z908 u2 2) u26 26),(R u101 (R u65 Z1698 65) 101),(R u121 Z2932 121),Z3985⟩,⟨(R u21 Z1081 21),(R u101 Z1987 101),Z3303,Z4065⟩⟩,⟨⟨Z141,(R (R Z1364 u28 28) u59 59),(R Z2429 u127 127),Z3645⟩,⟨Z618,Z1554,Z2790,Z3902⟩,⟨Z945,(R u100 Z1799 100),(R u121 Z2977 121),Z4006⟩,⟨(R u21 Z1141 21),(R u100 Z2044 100),Z3322,Z4088⟩⟩,⟨⟨Z300,Z1421,(R u52 Z2553 52),Z3724⟩,⟨(R Z723 u74 74),Z1582,(R u63 Z2823 63),(R Z3946 u14 14)⟩,⟨Z988,(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3106 57) 63),Z4026⟩,⟨Z1191,(R u121 Z2106 121),Z3399,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4150,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1224,(R u101 Z2311 101),Z3517⟩,⟨Z404,(R u85 Z1482 85),(R Z2644 u116 116),Z3830⟩,⟨Z819,Z1653,(R Z2907 u116 116),Z3972⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),Z3207,Z4050⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1280 121),Z2365,Z3612⟩,⟨Z550,Z1537,(R u37 (R u21 Z2720 21) 37),Z3876⟩,⟨Z923,(R u42 Z1729 42),(R u121 Z2937 121),Z3989⟩,⟨(R u85 Z1104 85),(R u101 Z1998 101),Z3307,Z4071⟩⟩,⟨⟨(R u100 Z174 100),Z1369,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3665⟩,⟨Z647,Z1559,Z2794,Z3909⟩,⟨Z968,Z1817,(R u121 Z3028 121),Z4010⟩,⟨(R u85 Z1157 85),(R u100 Z2049 100),Z3331,Z4092⟩⟩,⟨⟨Z333,Z1427,(R Z2589 u116 116),Z3759⟩,⟨(R (R Z749 u16 16) u47 47),Z1591,Z2839,(R Z3952 u14 14)⟩,⟨(R u52 Z999 52),(R u101 Z1892 101),(R u63 (R u57 Z3118 57) 63),Z4030⟩,⟨Z1199,Z2170,Z3437,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4155,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1228,(R u101 Z2322 101),Z3524⟩,⟨(R u65 Z447 65),Z1496,(R u52 Z2649 52),Z3854⟩,⟨(R u21 (R u1 Z847 1) 21),Z1657,(R Z2911 u116 116),Z3976⟩,⟨(R u85 Z1065 85),(R u101 Z1941 101),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z4056⟩⟩,⟨⟨(R u65 Z117 65),Z1336,Z2375,Z3616⟩,⟨Z556,Z1541,(R u101 (R u85 Z2746 85) 101),Z3882⟩,⟨Z927,Z1757,(R u121 Z2941 121),Z3997⟩,⟨(R u85 Z1109 85),Z2019,(R Z3311 u127 127),Z4075⟩⟩,⟨⟨(R u100 Z186 100),Z1375,(R u108 Z2472 108),Z3694⟩,⟨Z656,(R u63 Z1563 63),Z2799,Z3915⟩,⟨Z972,(R u108 (R u100 Z1853 100) 108),(R u121 Z3041 121),Z4014⟩,⟨(R u85 Z1167 85),(R u100 Z2054 100),Z3341,Z4096⟩⟩,⟨⟨Z344,Z1435,(R Z2593 u116 116),Z3763⟩,⟨Z771,(R Z1605 u127 127),(R Z2856 u127 127),(R Z3957 u14 14)⟩,⟨Z1017,(R u101 Z1898 101),(R Z3155 u127 127),(R Z4035 u26 26)⟩,⟨Z1205,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3460,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4159,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1235,Z2332,Z3560⟩,⟨Z512,(R (R Z1521 u14 14) u26 26),(R u52 Z2656 52),Z3861⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1672 1) 37),(R u57 Z2928 57),Z3981⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z4060⟩⟩,⟨⟨(R u65 Z128 65),(R Z1340 u74 74),Z2415,Z3620⟩,⟨(R Z560 u76 76),Z1545,Z2768,(R Z3896 u14 14)⟩,⟨Z934,Z1785,(R u121 Z2945 121),Z4001⟩,⟨Z1129,Z2031,Z3317,Z4084⟩⟩,⟨⟨Z288,Z1390,Z2511,Z3716⟩,⟨Z701,(R u63 Z1572 63),Z2806,(R Z3942 u14 14)⟩,⟨Z982,(R u108 (R u100 Z1862 100) 108),(R u108 Z3090 108),Z4020⟩,⟨Z1180,(R u57 (R u42 Z2067 42) 57),Z3390,Z4100⟩⟩,⟨⟨(R Z374 u16 16),(R Z1446 u76 76),(R u52 Z2604 52),Z3774⟩,⟨Z776,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u52 Z2865 52),Z3962⟩,⟨(R Z1038 u116 116),(R u37 Z1906 37),(R (R Z3181 u58 58) u64 64),(R Z4041 u26 26)⟩,⟨Z1216,(R u108 (R u100 Z2254 100) 108),Z3495,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1221,Z2276,Z3512⟩,⟨Z401,(R u21 Z1458 21),(R Z2641 u116 116),Z3823⟩,⟨Z813,Z1641,Z2894,Z3967⟩,⟨(R u21 Z1052 21),(R u101 Z1933 101),Z3204,(R Z4046 u26 26)⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1271 121),(R u42 Z2346 42),Z3598⟩,⟨(R u12 Z521 12),Z1532,(R u37 (R u21 Z2710 21) 37),Z3873⟩,⟨Z920,(R u101 (R u65 Z1703 65) 101),(R u121 Z2934 121),Z3986⟩,⟨(R u21 Z1084 21),(R u101 Z1995 101),Z3304,Z4066⟩⟩,⟨⟨(R u12 Z146 12),(R (R Z1365 u28 28) u59 59),(R Z2434 u127 127),Z3651⟩,⟨(R (R (R Z639 u5 5) u9 9) u14 14),Z1556,Z2791,Z3903⟩,⟨Z959,(R u100 Z1800 100),(R u121 Z2979 121),Z4007⟩,⟨(R u21 Z1143 21),Z2045,Z3325,Z4089⟩⟩,⟨⟨(R Z323 u5 5),Z1422,(R u52 Z2554 52),Z3735⟩,⟨Z724,Z1584,(R u63 Z2824 63),(R Z3947 u14 14)⟩,⟨Z989,(R u101 Z1889 101),(R u57 Z3111 57),Z4027⟩,⟨Z1193,(R u121 Z2109 121),Z3432,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1225,(R u101 Z2313 101),Z3519⟩,⟨Z405,(R u85 Z1487 85),(R Z2645 u116 116),Z3833⟩,⟨Z830,Z1654,(R Z2908 u116 116),Z3973⟩,⟨(R u85 Z1061 85),(R u101 Z1938 101),Z3208,Z4051⟩⟩,⟨⟨(R u1 Z103 1),Z1282,Z2369,Z3613⟩,⟨Z551,Z1538,(R u101 (R u85 Z2736 85) 101),Z3878⟩,⟨Z924,(R (R Z1735 u2 2) u36 36),(R u121 Z2938 121),Z3990⟩,⟨(R u85 Z1106 85),(R u101 Z2000 101),Z3308,Z4072⟩⟩,⟨⟨(R u100 Z177 100),Z1372,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3668⟩,⟨Z648,(R u63 Z1560 63),Z2795,Z3910⟩,⟨Z969,(R u100 Z1845 100),(R u121 Z3029 121),Z4011⟩,⟨(R u85 Z1158 85),(R u100 Z2050 100),Z3333,Z4093⟩⟩,⟨⟨Z334,Z1429,(R Z2590 u116 116),Z3760⟩,⟨Z752,Z1596,Z2842,(R Z3953 u14 14)⟩,⟨(R u52 Z1008 52),(R u101 Z1894 101),(R u121 Z3137 121),Z4031⟩,⟨Z1200,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3439,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4156,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1229,Z2325,Z3525⟩,⟨(R u65 Z449 65),Z1500,(R u52 Z2651 52),Z3858⟩,⟨(R u21 (R u1 Z849 1) 21),Z1658,(R u57 Z2923 57),Z3977⟩,⟨(R u85 Z1066 85),Z1957,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4057⟩⟩,⟨⟨(R u65 Z118 65),(R Z1337 u74 74),(R Z2376 u106 106),Z3617⟩,⟨Z557,Z1542,Z2753,Z3883⟩,⟨Z929,(R Z1763 u106 106),(R u121 Z2942 121),Z3998⟩,⟨(R u85 Z1111 85),Z2020,(R Z3313 u127 127),Z4076⟩⟩,⟨⟨Z247,Z1377,(R u108 Z2474 108),Z3707⟩,⟨(R Z668 u69 69),(R u63 Z1566 63),Z2802,Z3916⟩,⟨Z979,(R u108 (R u100 Z1855 100) 108),Z3052,(R Z4017 u26 26)⟩,⟨(R u85 Z1168 85),(R u100 Z2056 100),Z3384,Z4097⟩⟩,⟨⟨Z346,Z1438,Z2594,Z3764⟩,⟨Z773,Z1606,(R Z2858 u127 127),(R Z3958 u14 14)⟩,⟨Z1020,(R u101 Z1901 101),Z3158,(R Z4036 u26 26)⟩,⟨Z1213,(R (R Z2196 u47 47) u59 59),Z3465,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4162,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1248 57),(R u42 Z2335 42),Z3572⟩,⟨(R u12 Z517 12),(R (R Z1525 u14 14) u26 26),(R u52 Z2658 52),Z3863⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1677 1) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3982⟩,⟨Z1076,(R u37 Z1962 37),(R u63 (R (R Z3237 u47 47) u59 59) 63),Z4061⟩⟩,⟨⟨(R u65 Z129 65),Z1341,Z2417,Z3632⟩,⟨(R Z562 u76 76),Z1546,Z2770,Z3897⟩,⟨Z936,(R Z1788 u36 36),(R u121 Z2973 121),Z4002⟩,⟨(R u21 Z1130 21),(R Z2034 u36 36),Z3318,Z4085⟩⟩,⟨⟨Z291,Z1391,(R u121 Z2516 121),Z3718⟩,⟨(R Z718 u74 74),(R u63 Z1573 63),(R u63 Z2811 63),(R Z3943 u14 14)⟩,⟨Z983,(R (R u100 Z1867 100) u116 116),(R u108 Z3097 108),Z4021⟩,⟨Z1182,(R u57 (R u42 Z2070 42) 57),Z3394,Z4124⟩⟩,⟨⟨(R Z377 u16 16),(R u21 Z1449 21),Z2606,Z3776⟩,⟨Z805,(R (R Z1630 u16 16) u64 64),Z2869,Z3963⟩,⟨(R Z1039 u116 116),(R u37 Z1907 37),(R (R Z3184 u58 58) u64 64),(R Z4042 u26 26)⟩,⟨Z1217,(R u108 Z2255 108),Z3500,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1222,(R Z2299 u47 47),Z3514⟩,⟨Z402,(R u85 Z1475 85),(R Z2642 u116 116),Z3824⟩,⟨Z817,Z1647,Z2900,Z3968⟩,⟨(R u21 Z1057 21),(R u101 Z1934 101),Z3205,(R Z4047 u26 26)⟩⟩,⟨⟨(R u1 Z99 1),(R u121 Z1274 121),Z2358,Z3602⟩,⟨(R u12 Z522 12),Z1533,(R u37 (R u21 Z2716 21) 37),Z3874⟩,⟨Z921,(R u101 (R u65 Z1704 65) 101),(R u121 Z2935 121),Z3987⟩,⟨(R u21 Z1085 21),(R u101 Z1996 101),Z3305,Z4069⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1366 u28 28) u59 59),Z2435,Z3661⟩,⟨(R (R (R Z643 u5 5) u9 9) u14 14),(R u63 Z1557 63),Z2792,Z3904⟩,⟨Z962,(R u100 Z1801 100),(R u121 Z2981 121),Z4008⟩,⟨(R u21 Z1144 21),Z2047,Z3327,Z4090⟩⟩,⟨⟨(R Z326 u5 5),Z1424,(R Z2566 u58 58),Z3756⟩,⟨(R (R Z747 u16 16) u47 47),Z1585,Z2829,(R Z3948 u14 14)⟩,⟨Z995,(R u101 Z1890 101),(R u57 Z3112 57),Z4028⟩,⟨Z1196,(R Z2112 u106 106),Z3433,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1226,(R u101 Z2317 101),Z3521⟩,⟨(R u65 Z443 65),(R u85 Z1490 85),Z2646,Z3835⟩,⟨(R u21 (R u1 Z836 1) 21),Z1655,Z2909,Z3974⟩,⟨(R u85 Z1062 85),(R u101 Z1939 101),Z3209,Z4052⟩⟩,⟨⟨(R u65 Z115 65),Z1325,Z2370,Z3614⟩,⟨Z554,Z1539,(R u101 (R u85 Z2742 85) 101),Z3880⟩,⟨Z925,(R u100 Z1750 100),(R u121 Z2939 121),Z3991⟩,⟨(R u85 Z1107 85),Z2009,Z3309,Z4073⟩⟩,⟨⟨(R u100 Z180 100),Z1373,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3670⟩,⟨Z650,Z1561,Z2796,Z3911⟩,⟨Z970,(R u108 (R u100 Z1846 100) 108),(R u121 Z3039 121),Z4012⟩,⟨(R u85 Z1159 85),Z2051,Z3337,Z4094⟩⟩,⟨⟨Z335,Z1431,(R Z2591 u116 116),Z3761⟩,⟨Z754,(R Z1601 u127 127),Z2851,(R Z3954 u14 14)⟩,⟨(R Z1010 u28 28),(R u101 Z1895 101),(R u121 Z3138 121),Z4032⟩,⟨Z1201,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3447,Z4134⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4157,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1230,Z2329,Z3551⟩,⟨(R u65 Z450 65),Z1504,(R u52 Z2652 52),Z3859⟩,⟨(R u85 (R u65 Z862 65) 85),Z1659,(R u57 Z2924 57),Z3978⟩,⟨(R u85 Z1068 85),Z1958,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z4058⟩⟩,⟨⟨(R u65 Z125 65),(R Z1338 u74 74),(R Z2377 u106 106),Z3618⟩,⟨Z558,Z1543,Z2764,Z3885⟩,⟨Z930,Z1765,(R u121 Z2943 121),Z3999⟩,⟨(R u85 Z1112 85),Z2025,(R Z3314 u127 127),Z4077⟩⟩,⟨⟨Z284,Z1388,Z2485,Z3708⟩,⟨(R Z669 u69 69),(R u63 Z1569 63),Z2803,(R Z3940 u14 14)⟩,⟨Z980,(R u100 Z1857 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4018⟩,⟨(R u85 Z1170 85),Z2057,Z3385,Z4098⟩⟩,⟨⟨Z353,(R Z1441 u76 76),(R u52 Z2600 52),Z3769⟩,⟨Z774,Z1608,Z2859,(R Z3959 u14 14)⟩,⟨Z1029,(R u101 (R Z1904 u69 69) 101),(R (R Z3179 u58 58) u64 64),(R Z4037 u26 26)⟩,⟨Z1214,(R u108 Z2205 108),Z3467,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4163,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1256 u9 9) u26 26),(R u42 Z2340 42),Z3575⟩,⟨(R u12 Z518 12),Z1527,(R u52 Z2660 52),Z3864⟩,⟨Z883,(R u37 (R u1 Z1678 1) 37),(R u121 Z2930 121),(R Z3983 u26 26)⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),Z3301,Z4062⟩⟩,⟨⟨(R u65 Z130 65),Z1352,Z2421,Z3635⟩,⟨(R u12 (R u10 Z567 10) 12),Z1550,Z2771,Z3900⟩,⟨Z941,(R u100 Z1796 100),(R u121 Z2974 121),Z4003⟩,⟨(R u21 Z1131 21),(R u100 Z2042 100),Z3319,Z4086⟩⟩,⟨⟨Z293,Z1392,Z2537,Z3719⟩,⟨(R Z720 u74 74),Z1574,(R u63 Z2814 63),(R (R Z3944 u14 14) u26 26)⟩,⟨Z984,(R u37 Z1875 37),(R Z3100 u116 116),Z4024⟩,⟨Z1187,(R u57 Z2076 57),Z3395,Z4125⟩⟩,⟨⟨(R Z378 u16 16),(R u21 Z1452 21),Z2613,Z3810⟩,⟨Z806,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u52 Z2878 52),(R Z3964 u26 26)⟩,⟨(R Z1040 u116 116),(R u37 Z1908 37),Z3188,(R Z4043 u26 26)⟩,⟨Z1218,(R u108 (R u100 Z2257 100) 108),Z3505,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4149,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1223,(R u101 Z2304 101),Z3515⟩,⟨Z403,(R u85 Z1481 85),(R Z2643 u116 116),Z3825⟩,⟨Z818,Z1650,(R Z2906 u116 116),Z3971⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),Z3206,(R Z4048 u26 26)⟩⟩,⟨⟨(R u1 Z100 1),(R u121 Z1277 121),Z2359,Z3604⟩,⟨Z531,Z1536,(R u37 (R u21 Z2719 21) 37),Z3875⟩,⟨Z922,Z1712,(R u121 Z2936 121),Z3988⟩,⟨(R u85 Z1103 85),(R u101 Z1997 101),Z3306,Z4070⟩⟩,⟨⟨(R u12 Z158 12),(R Z1367 u59 59),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3663⟩,⟨Z645,Z1558,Z2793,Z3908⟩,⟨Z967,Z1811,(R u121 Z3027 121),Z4009⟩,⟨(R u85 Z1156 85),(R u100 Z2048 100),Z3328,Z4091⟩⟩,⟨⟨Z331,Z1425,(R Z2588 u116 116),Z3758⟩,⟨(R (R Z748 u16 16) u47 47),Z1587,Z2838,(R Z3951 u14 14)⟩,⟨(R u52 Z996 52),(R u101 Z1891 101),(R u63 (R u57 Z3117 57) 63),Z4029⟩,⟨Z1197,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3434,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4154,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1227,(R u101 Z2320 101),Z3522⟩,⟨(R u65 Z446 65),(R u85 Z1493 85),(R u52 Z2648 52),Z3840⟩,⟨(R u21 (R u1 Z842 1) 21),Z1656,(R Z2910 u116 116),Z3975⟩,⟨(R u85 Z1064 85),(R u101 Z1940 101),Z3210,Z4055⟩⟩,⟨⟨(R u65 Z116 65),(R Z1335 u74 74),Z2371,Z3615⟩,⟨Z555,Z1540,(R u101 (R u85 Z2745 85) 101),Z3881⟩,⟨Z926,(R u100 Z1754 100),(R u121 Z2940 121),Z3992⟩,⟨(R u85 Z1108 85),Z2011,Z3310,Z4074⟩⟩,⟨⟨(R u100 Z183 100),Z1374,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3689⟩,⟨Z651,(R u63 Z1562 63),Z2797,Z3914⟩,⟨Z971,(R u108 (R u100 Z1849 100) 108),(R u121 Z3040 121),Z4013⟩,⟨(R u85 Z1166 85),Z2053,Z3339,Z4095⟩⟩,⟨⟨Z343,Z1433,Z2592,Z3762⟩,⟨Z755,(R Z1603 u127 127),(R Z2853 u127 127),(R Z3955 u14 14)⟩,⟨Z1016,(R u101 Z1896 101),(R u121 Z3150 121),(R Z4034 u26 26)⟩,⟨Z1202,(R (R Z2194 u44 44) u59 59),Z3449,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4158,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1232,(R u42 Z2330 42),Z3557⟩,⟨(R Z455 u74 74),Z1515,(R u52 Z2654 52),Z3860⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57),Z3979⟩,⟨(R u85 Z1073 85),(R u37 Z1959 37),(R (R u63 (R Z3235 u47 47) 63) u64 64),Z4059⟩⟩,⟨⟨(R u65 Z126 65),(R Z1339 u74 74),Z2412,Z3619⟩,⟨(R Z559 u76 76),Z1544,Z2767,Z3886⟩,⟨Z932,Z1782,(R u121 Z2944 121),Z4000⟩,⟨Z1128,Z2026,(R Z3315 u127 127),Z4083⟩⟩,⟨⟨Z287,Z1389,(R u57 Z2490 57),Z3713⟩,⟨(R Z670 u69 69),(R u63 Z1571 63),Z2804,(R Z3941 u14 14)⟩,⟨Z981,(R u108 (R u100 Z1859 100) 108),(R u108 Z3088 108),Z4019⟩,⟨(R u85 Z1171 85),Z2064,Z3388,Z4099⟩⟩,⟨⟨Z372,(R Z1445 u76 76),(R u52 Z2601 52),Z3773⟩,⟨Z775,(R (R Z1628 u28 28) u64 64),(R u52 Z2860 52),Z3961⟩,⟨(R Z1037 u116 116),Z1905,(R (R Z3180 u58 58) u64 64),(R Z4040 u26 26)⟩,⟨Z1215,Z2222,Z3491,Z4139⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4165,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u121 Z1265 121),(R u42 Z2341 42),Z3578⟩,⟨(R u12 Z519 12),Z1529,(R u52 Z2662 52),Z3866⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),(R u121 Z2931 121),(R Z3984 u26 26)⟩,⟨(R u21 Z1080 21),(R u37 Z1974 37),Z3302,Z4063⟩⟩,⟨⟨Z139,(R (R Z1363 u28 28) u59 59),Z2426,Z3639⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1553,Z2776,(R Z3901 u26 26)⟩,⟨Z944,(R u100 Z1797 100),(R u121 Z2976 121),Z4004⟩,⟨(R u21 Z1133 21),(R u100 Z2043 100),Z3321,Z4087⟩⟩,⟨⟨(R Z296 u69 69),Z1393,Z2541,Z3722⟩,⟨(R Z722 u74 74),Z1580,(R u63 Z2815 63),(R Z3945 u14 14)⟩,⟨Z985,(R u37 Z1885 37),Z3105,Z4025⟩,⟨Z1190,(R u121 Z2102 121),Z3397,Z4126⟩⟩,⟨⟨(R Z379 u16 16),(R u21 Z1455 21),Z2636,Z3816⟩,⟨Z807,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2887,Z3965⟩,⟨(R Z1041 u116 116),(R u37 Z1911 37),Z3192,(R Z4044 u26 26)⟩,⟨Z1219,(R u108 (R u100 Z2266 100) 108),Z3506,Z4144⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
