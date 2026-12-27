import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2752633 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3691405331) (lf 68725718556749) (lf 3375413)) (node (lf 12013707411) (lf 4094074925) (lf 1062975421309026468) (lf 3359103)) (node (lf 6241361947) (lf 47833655336967) (lf 140753461969072) (lf 14362001443)) (node (lf 2751766537) (lf 14027448521) (lf 1711436585126035516) (lf 15302418532))) (node (node (lf 13221568645) (lf 101716973625493) (lf 139103053652125) (lf 3178821)) (node (lf 12147925139) (lf 1135011022429847708) (lf 1925227) (lf 138548129792016)) (node (lf 794641) (lf 5436416071) (lf 2056403) (lf 100066832859176)) (node (lf 1433773) (lf 14698586323) (lf 141304358756543) (lf 15772221512))) (node (node (lf 13356032135) (lf 105015642841255) (lf 140202833862875) (lf 3490135)) (node (lf 1237015) (lf 175926021685296) (lf 16980484301) (lf 16644276252)) (node (lf 99517413531813) (lf 1794255) (lf 17114800375) (lf 13087703092)) (node (lf 15906250925) (lf 1098995421161226388) (lf 17249018081) (lf 138552827412566))) (node (node (lf 13490266249) (lf 16711622837) (lf 141302345490653) (lf 3244399)) (node (lf 10134659209) (lf 117111747322053) (lf 140203773452463) (lf 1925150)) (node (lf 56628540137479) (lf 7449731143) (lf 140754200461496) (lf 123157516910646)) (node (lf 16040583343) (lf 104576584825608357357961242) (lf 3211529) (lf 15772467302)))) (node (node (node (lf 1597573) (lf 12550856883) (lf 123709890977949) (lf 3522869)) (node (lf 14161207443) (lf 8389107741) (lf 127008828350631) (lf 3506559)) (node (lf 846763051944411276) (lf 127007486189767) (lf 679987) (lf 15301640227)) (node (lf 97318121824393) (lf 14027432137) (lf 139104664527037) (lf 1925315))) (node (node (lf 13221666949) (lf 9002839869819446395028) (lf 1826911) (lf 3244363)) (node (lf 117110136283283) (lf 4228309039) (lf 1007723) (lf 10940022812)) (node (lf 811043) (lf 110514274869385) (lf 1728691) (lf 116559507521576)) (node (lf 1433763) (lf 14698569875) (lf 9445881521099197104318) (lf 123159530176596))) (node (node (lf 92918464454791) (lf 9076653869361651925142) (lf 140202699612375) (lf 3318163)) (node (lf 47832447049751) (lf 680003) (lf 9298226494919463764140) (lf 1335326)) (node (lf 125905424130181) (lf 6241755205) (lf 17114783975) (lf 123157382692916)) (node (lf 15906349229) (lf 1540282755446358086) (lf 3195139) (lf 15033262176))) (node (node (lf 112710479093893) (lf 94905178124558541550665754) (lf 123709958095056) (lf 3391859)) (node (lf 10067542152) (lf 125907571875973) (lf 16040960177) (lf 11274616867)) (node (lf 127005338443943) (lf 16040730831) (lf 8523833403) (lf 15772074038)) (node (lf 97318524493969) (lf 16846151899) (lf 3211543) (lf 2031723)))) (node (node (node (lf 1335443) (lf 33538661834773) (lf 123709890928845) (lf 3506487)) (node (lf 29139004465171) (lf 139100906021045) (lf 1071983720075411622) (lf 10939924496)) (node (lf 253981) (lf 127008023109831) (lf 2007267) (lf 1925283)) (node (lf 6789194545579406164104) (lf 15101206729) (lf 9445872513899808129212) (lf 16913031292))) (node (node (lf 9597689991) (lf 34638307680279) (lf 53332690001951) (lf 3375445)) (node (lf 12147925125) (lf 8523341855) (lf 2056427) (lf 10469531676)) (node (lf 1859747) (lf 110514207752328) (lf 16712114389) (lf 126455112319016)) (node (lf 1925307) (lf 1531274456545771588) (lf 17249067261) (lf 16644735060))) (node (node (lf 110512261111943) (lf 101717107974313) (lf 1144037465621479630) (lf 3514795)) (node (lf 12282159251) (lf 1728707) (lf 13503516619794991923246) (lf 548894)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 16577781943) (lf 16644472884)) (node (lf 7449600047) (lf 12617996332616565440534) (lf 3293443) (lf 139653010145376))) (node (node (lf 936828446616682632) (lf 12819325083) (lf 140752589652176) (lf 3187075)) (node (lf 12349243528) (lf 125908377182341) (lf 17248919761) (lf 12214255651)) (node (lf 127005875364007) (lf 16040845519) (lf 17114816731) (lf 13422362691)) (node (lf 11879686313) (lf 9224371956933029675162) (lf 3211559) (lf 17046683755)))) (node (node (node (lf 4630683653) (lf 11363464594523139899412) (lf 123709890863261) (lf 3375425)) (node (lf 46732801122309) (lf 139100905971869) (lf 6913040457) (lf 13087408144)) (node (lf 794655) (lf 8486430125394151096454) (lf 2023651) (lf 16912769148)) (node (lf 828759099802157192) (lf 5839167571) (lf 1720444884832075870) (lf 123158724870216))) (node (node (lf 11208351879) (lf 1396149973036613654) (lf 52232641437727) (lf 3539285)) (node (lf 117108525670533) (lf 140200551833775) (lf 13429720636300764741676) (lf 123155772080156)) (node (lf 55528894308389) (lf 1695949) (lf 16980549813) (lf 138549740404776)) (node (lf 7315234853) (lf 1531274456545656852) (lf 17249067233) (lf 125358687682646))) (node (node (lf 11342520453) (lf 136901614297257) (lf 6510338141) (lf 3244397)) (node (lf 14429905047) (lf 55531042054213) (lf 17114718415) (lf 14362001438)) (node (lf 30239724216359) (lf 15906611405) (lf 1153058410315284664) (lf 13087719478)) (node (lf 16040468655) (lf 1108007568553951382) (lf 3449251) (lf 16644866148))) (node (node (lf 1543675923) (lf 9224227824150620029082) (lf 7315693605) (lf 3416479)) (node (lf 119859250954395) (lf 8412670172895966150788) (lf 140753462198480) (lf 13422362659)) (node (lf 8486285992611741450374) (lf 53331750412361) (lf 2072701) (lf 14362894422)) (node (lf 3691421747) (lf 68725718605853) (lf 3195179) (lf 139654889193596))))) (node (node (node (node (lf 1106053) (lf 12282405043) (lf 68725718556701) (lf 3391797)) (node (lf 14161191059) (lf 4094074909) (lf 1099004218327990436) (lf 3383707)) (node (lf 33537051025429) (lf 56630687948871) (lf 140753327751344) (lf 14362632278)) (node (lf 10920688686960707141640) (lf 15101206735) (lf 139105067049149) (lf 15435874371))) (node (node (lf 11074117765) (lf 6936804533563976614036) (lf 9298167940976811344076) (lf 3293509)) (node (lf 14295408787) (lf 1564735) (lf 893035) (lf 139647641436176)) (node (lf 303139) (lf 5436416069) (lf 2056371) (lf 11274838056)) (node (lf 1417379) (lf 14295916691) (lf 9445881521099734106334) (lf 16644636744))) (node (node (lf 9740061023700435124228) (lf 105015642742935) (lf 123710025162959) (lf 3539287)) (node (lf 47830836371475) (lf 1597507) (lf 16980484269) (lf 138548935098396)) (node (lf 125905692598437) (lf 1925327) (lf 16712130791) (lf 109963242962996)) (node (lf 12684992677) (lf 1098999269653250196) (lf 1157564759124410592) (lf 139652339056726))) (node (node (lf 86321394720901) (lf 16711622825) (lf 141302345490641) (lf 3285391)) (node (lf 12416376981) (lf 125907840344261) (lf 9372022478413690945710) (lf 2031646)) (node (lf 88859811084653856798556166) (lf 7449862223) (lf 2056315) (lf 125356540198966)) (node (lf 1450033) (lf 14967087323) (lf 3490067) (lf 16644882534)))) (node (node (node (lf 1204359) (lf 12282388627) (lf 139103053766869) (lf 3359031)) (node (lf 14161240211) (lf 68723570810925) (lf 131407143297191) (lf 3539327)) (node (lf 990878240020267148) (lf 127008023060679) (lf 1666398938913718322) (lf 15302156388)) (node (lf 101716168335497) (lf 15101206733) (lf 9445872513900345131228) (lf 2031683))) (node (node (lf 13221798021) (lf 9002857884217955877012) (lf 53332690034775) (lf 3293515)) (node (lf 10537312389) (lf 4228309023) (lf 1941739) (lf 92369446043676)) (node (lf 1351843) (lf 114912455598217) (lf 9224480056518695862450) (lf 117659019165736)) (node (lf 1532079) (lf 8043744303020015894674) (lf 9445881518900173848766) (lf 125358553464916))) (node (node (lf 110510650499207) (lf 9076626847213796245654) (lf 140202699579599) (lf 3375457)) (node (lf 47832446984199) (lf 811075) (lf 1957999) (lf 11274616862)) (node (lf 125906229502117) (lf 7315497029) (lf 17114783959) (lf 125356405981236)) (node (lf 3288719399) (lf 1540282755446358038) (lf 3227907) (lf 15772418144))) (node (node (lf 112711552966797) (lf 12819341499) (lf 140752589668572) (lf 3506547)) (node (lf 12349259924) (lf 125908377247941) (lf 17248936145) (lf 11275624488)) (node (lf 100616656707719) (lf 14966972615) (lf 17114833147) (lf 16644489270)) (node (lf 11879702697) (lf 14967070875) (lf 3277079) (lf 2031851)))) (node (node (node (lf 1597587) (lf 1387141674136125476) (lf 139103322218709) (lf 3522871)) (node (lf 46732801122323) (lf 139100906021021) (lf 1108012517094375590) (lf 98965710602256)) (node (lf 6509813789) (lf 118211393151111) (lf 2007251) (lf 2031651)) (node (lf 828759099802173604) (lf 123709085524113) (lf 9335178535360133824700) (lf 17046683715))) (node (node (lf 10134560903) (lf 1396149973036711974) (lf 69825498701855) (lf 3391829)) (node (lf 14295408773) (lf 69823216672815) (lf 1941613) (lf 13087506460)) (node (lf 1351717) (lf 114362699792520) (lf 16712114357) (lf 11275165736)) (node (lf 1053944579064430754) (lf 1531274456545771540) (lf 141304359002337) (lf 138552693194836))) (node (node (lf 9731907717) (lf 12416639157) (lf 1144037465621446862) (lf 3228003)) (node (lf 14429642899) (lf 1859779) (lf 17114718439) (lf 1597470)) (node (lf 8412526037914533249156) (lf 15906513101) (lf 16577650871) (lf 138550545711156)) (node (lf 11879702695) (lf 122609976533143) (lf 3326211) (lf 126459138850916))) (node (node (lf 936845489248256140) (lf 16845889723) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 120407060603027) (lf 7822338331541218279556) (lf 17248919729) (lf 12215148598)) (node (lf 127005875298439) (lf 14966972559) (lf 17114816699) (lf 14227767363)) (node (lf 11879686289) (lf 1810525) (lf 3309863) (lf 17047576702)))) (node (node (node (lf 4630814725) (lf 1387141674136010772) (lf 139103322218653) (lf 3408193)) (node (lf 10182836931262867980292) (lf 139100905906333) (lf 6913040425) (lf 116557896908816)) (node (lf 237585) (lf 8486466157489704943750) (lf 2023635) (lf 17046683683)) (node (lf 385069) (lf 6107603027) (lf 1720444884832075838) (lf 125357748158536))) (node (node (lf 13355835527) (lf 105015777091751) (lf 69825364418591) (lf 3359063)) (node (lf 117110136348821) (lf 105015844192430) (lf 16980484325) (lf 125354795368476)) (node (lf 55528894341157) (lf 1679555) (lf 16443547861) (lf 139649252048936)) (node (lf 7315365933) (lf 1098999269653364932) (lf 17249050873) (lf 126458199326806))) (node (node (lf 13490004101) (lf 16711622839) (lf 6510338129) (lf 3309933)) (node (lf 118209782145171) (lf 46734143692805) (lf 17114718383) (lf 15033171998)) (node (lf 30239321546759) (lf 14832738445) (lf 1153058410315284664) (lf 109963377180726)) (node (lf 12819226791) (lf 1108003719927611542) (lf 3514795) (lf 138553766936676))) (node (node (lf 1812111379) (lf 1548349) (lf 59930162274341) (lf 3441021)) (node (lf 119859250946194) (lf 1630279) (lf 140753462198448) (lf 13423108168)) (node (lf 8486322024707295297670) (lf 53331750395977) (lf 1711436586065690716) (lf 15033172035)) (node (lf 3959857203) (lf 53332555767885) (lf 3244331) (lf 3959857203))))) (node (node (node (node (lf 1204357) (lf 12550840499) (lf 123709890978005) (lf 3424565)) (node (lf 10403111059) (lf 8389107765) (lf 1099008066820014244) (lf 3408255)) (node (lf 51131384569883) (lf 56630687883271) (lf 1007699) (lf 15033172003)) (node (lf 92919941079177) (lf 123709085573265) (lf 141304224522429) (lf 15436636262))) (node (node (lf 13221601413) (lf 9002857885867424759972) (lf 9298167940976811278492) (lf 3408201)) (node (lf 99516339626131) (lf 4228341815) (lf 909419) (lf 10469228572)) (node (lf 319523) (lf 12101424440460528091144) (lf 1859795) (lf 13087604776)) (node (lf 1532077) (lf 14698602707) (lf 9445881521099734106302) (lf 138551887888456))) (node (node (lf 9740205138888510980100) (lf 7010591510958326464662) (lf 140202833862871) (lf 3391835)) (node (lf 47832446984211) (lf 565315) (lf 15906480301) (lf 139648446742556)) (node (lf 99517145063557) (lf 1794243) (lf 16712130775) (lf 116560312827956)) (node (lf 11611185293) (lf 1761367) (lf 3162371) (lf 125359358771296))) (node (node (lf 95118293082253) (lf 1116994424628740264) (lf 141302345474257) (lf 3342703)) (node (lf 12416360585) (lf 125908377215173) (lf 17248936173) (lf 16912449566)) (node (lf 100617059377319) (lf 14027448519) (lf 8523849851) (lf 126456051843126)) (node (lf 3288719401) (lf 16846135515) (lf 3178773) (lf 138553901154406)))) (node (node (node (lf 1335431) (lf 6863008549520194945170) (lf 121510733455517) (lf 3408183)) (node (lf 7748434236364146507923) (lf 68723570810909) (lf 1108016365720846534) (lf 85771570872336)) (node (lf 990895282651824268) (lf 118210990497927) (lf 2023669) (lf 15435874339)) (node (lf 97318121808009) (lf 123709085556881) (lf 9445872513900345131196) (lf 2031811))) (node (node (lf 1105927) (lf 9002857885867424645268) (lf 53332690001999) (lf 3342667)) (node (lf 12147990677) (lf 8523341879) (lf 1958123) (lf 98966515908636)) (node (lf 1368227) (lf 114362699792580) (lf 16980582645) (lf 123156577386536)) (node (lf 1925295) (lf 1744981) (lf 9408965512754617893054) (lf 126458065109076))) (node (node (lf 11342520455) (lf 9076653869361651826838) (lf 1008928926708973774) (lf 3408225)) (node (lf 10256632915856606773254) (lf 1614019) (lf 69826438291535) (lf 12080021534)) (node (lf 125906229436549) (lf 7315628109) (lf 17114783927) (lf 126455917625396)) (node (lf 4228259887) (lf 1540278906820018198) (lf 3252619) (lf 16644833376))) (node (node (lf 113261375774854) (lf 12685107355) (lf 1153045214564942032) (lf 3252619)) (node (lf 101165137297544) (lf 117111747289221) (lf 17248936113) (lf 12080021539)) (node (lf 127005875314855) (lf 16040714439) (lf 16980599003) (lf 138550679928886)) (node (lf 11879702673) (lf 14698569883) (lf 3178789) (lf 16912449643)))) (node (node (node (lf 873787397950718084) (lf 1387141674136125460) (lf 123709890928797) (lf 3359035)) (node (lf 29139004465157) (lf 103915996946589) (lf 1108016365720617126) (lf 100065222246416)) (node (lf 253969) (lf 127008023044231) (lf 2007219) (lf 2031779)) (node (lf 828755251310133384) (lf 14027399313) (lf 9445872510601273245884) (lf 17047249022))) (node (node (lf 11208302727) (lf 1396149973036711958) (lf 52232909938719) (lf 3424597)) (node (lf 14295670933) (lf 69823216672799) (lf 68726792429645) (lf 109961632350236)) (node (lf 29140078370853) (lf 114362699776136) (lf 16980549861) (lf 15771959336)) (node (lf 3288703013) (lf 1531270608053633044) (lf 17249067257) (lf 139652204838996))) (node (node (lf 92918464454789) (lf 136901614297269) (lf 1144036915530088654) (lf 3342691)) (node (lf 12282159239) (lf 1613893) (lf 16040911055) (lf 13422362654)) (node (lf 8412526040113556504708) (lf 14832738501) (lf 141303956283577) (lf 139650057355316)) (node (lf 12819243183) (lf 1108007568553951430) (lf 3350935) (lf 15301697636))) (node (node (lf 936845489248256136) (lf 12550824091) (lf 15504023779) (lf 3375485)) (node (lf 120409073885339) (lf 8412634141899923931268) (lf 15906513073) (lf 1335363)) (node (lf 6715398561535624495238) (lf 8781650092566125265038) (lf 16846119099) (lf 14228676692)) (node (lf 11879653521) (lf 53332555817045) (lf 3408169) (lf 16913465468)))) (node (node (node (lf 10000343173) (lf 103915996995749) (lf 121510330736797) (lf 3522881)) (node (lf 10182981046450943836164) (lf 851282596235411612) (lf 6912811049) (lf 123154966773776)) (node (lf 6509797393) (lf 1646665) (lf 2023603) (lf 17046986878)) (node (lf 483373) (lf 5839151123) (lf 1720444884831944766) (lf 126457259802696))) (node (node (lf 11208417415) (lf 105015777091735) (lf 69825364353055) (lf 3408215)) (node (lf 117110136283269) (lf 139650796044462) (lf 15906676941) (lf 126454307012636)) (node (lf 55528894275589) (lf 1794253) (lf 16443547829) (lf 100067638165556)) (node (lf 11879686309) (lf 990909030104334484) (lf 141304224751841) (lf 15772336214))) (node (node (lf 11342585993) (lf 12416622761) (lf 1585320401457348688) (lf 3342701)) (node (lf 118209782145159) (lf 55531042086981) (lf 16040714415) (lf 15301640222)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 136905708437688) (lf 116560447045686)) (node (lf 11745419407) (lf 1108007568553853078) (lf 3547567) (lf 139653278580836))) (node (node (lf 82814444134824463330082835) (lf 4094124085) (lf 1099008066820260036) (lf 3506557)) (node (lf 1286173) (lf 47834058006599) (lf 130857723101360) (lf 14227767331)) (node (lf 1384489) (lf 12396576851988690042896) (lf 1711436586065690684) (lf 15033983072)) (node (lf 3557187603) (lf 68725987057749) (lf 3309867) (lf 3557187603))))) (node (node (node (node (lf 1335429) (lf 12148170899) (lf 139103322218715) (lf 3506485)) (node (lf 12013723795) (lf 8389107757) (lf 1892455) (lf 3441023)) (node (lf 6241361941) (lf 118211393167559) (lf 1007667) (lf 15033720928)) (node (lf 101716705222823) (lf 123709085556937) (lf 139104664527069) (lf 1925187))) (node (node (lf 11074183301) (lf 9002857885867424759956) (lf 9298154428528259072156) (lf 3195211)) (node (lf 117108525670547) (lf 8523341883) (lf 876643) (lf 10469269532)) (node (lf 417827) (lf 114912455614661) (lf 1859763) (lf 109962437656616)) (node (lf 1925293) (lf 14430134419) (lf 9445881521099733975230) (lf 139651399532616))) (node (node (lf 9731907719) (lf 9076653869361651925158) (lf 140202833862863) (lf 3490139)) (node (lf 47830836371463) (lf 581699) (lf 139104127590573) (lf 286750)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 16712130743) (lf 117659824472116)) (node (lf 15906218149) (lf 52232641372183) (lf 3187075) (lf 126458870415456))) (node (node (lf 112710479126669) (lf 4228358203) (lf 1153045214564942032) (lf 3359091)) (node (lf 101165137297544) (lf 117111478853765) (lf 16040960209) (lf 17046683678)) (node (lf 96218610196615) (lf 14966989007) (lf 8389615675) (lf 12214689846)) (node (lf 3288703017) (lf 14832853147) (lf 3227925) (lf 139653412798566)))) (node (node (node (lf 1597575) (lf 1482805) (lf 139103053766813) (lf 3424567)) (node (lf 1220629) (lf 103916399665309) (lf 1108016365720846502) (lf 9663922192)) (node (lf 2080612369) (lf 127007083520135) (lf 2056437) (lf 15436374118)) (node (lf 101716168319113) (lf 14027432081) (lf 9445872513900345000124) (lf 16912449603))) (node (node (lf 2617434119) (lf 1499191) (lf 69825498701911) (lf 3244369)) (node (lf 14295474325) (lf 8523341871) (lf 1925347) (lf 100066027552796)) (node (lf 1466531) (lf 936859236700815496) (lf 16712114405) (lf 125355600674856)) (node (lf 1532067) (lf 51132995510293) (lf 141304359002361) (lf 15772319828))) (node (node (lf 13490004103) (lf 9076653868811560468630) (lf 1144037465621479638) (lf 3490145)) (node (lf 10256777031044682629126) (lf 1630403) (lf 69826438291503) (lf 12214255646)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 16577781975) (lf 15772057652)) (node (lf 7449485359) (lf 1540282755446259734) (lf 3260675) (lf 138553498501216))) (node (node (lf 792713258540826760) (lf 16845873339) (lf 140752589668560) (lf 3449251)) (node (lf 12349259912) (lf 125907840311429) (lf 16040730801) (lf 12080930868)) (node (lf 127004935774343) (lf 13893165199) (lf 16980598971) (lf 139650191573046)) (node (lf 97318390276241) (lf 16846119067) (lf 3309861) (lf 16913358972)))) (node (node (node (lf 2483200005) (lf 1387137825643986964) (lf 139103322218701) (lf 3522875)) (node (lf 46732801187861) (lf 139100905971885) (lf 9076870067985174806694) (lf 9664225296)) (node (lf 6509813777) (lf 7896134315035445444742) (lf 2056439) (lf 16912449571)) (node (lf 828759099802173576) (lf 15101206673) (lf 2089087) (lf 116561655005256))) (node (node (lf 13355786375) (lf 1396146124410372118) (lf 69825364418639) (lf 3490133)) (node (lf 99516339626117) (lf 140200551866551) (lf 68726792429613) (lf 116558702215196)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 16980549845) (lf 16644374568)) (node (lf 7315267629) (lf 12544200348022960848916) (lf 141304358969569) (lf 123159664394326))) (node (node (lf 110510650499205) (lf 12416639145) (lf 1843297) (lf 3178861)) (node (lf 14429642887) (lf 46734412161093) (lf 16040911023) (lf 14227767326)) (node (lf 1368103) (lf 15906480325) (lf 140754200477940) (lf 12214362166)) (node (lf 11879702671) (lf 999917328870719638) (lf 3416479) (lf 15772450916))) (node (node (lf 936845489248239752) (lf 16845856923) (lf 1876069) (lf 3391869)) (node (lf 119857237680274) (lf 8412670170696942895236) (lf 17248690353) (lf 1597603)) (node (lf 8486322024707362447522) (lf 1712209) (lf 9372081034554964132026) (lf 14362001475)) (node (lf 797232803100295312) (lf 68725718605909) (lf 3162411) (lf 17047683198)))) (node (node (node (lf 11074084997) (lf 103916265447589) (lf 139103053717661) (lf 3547567)) (node (lf 10537312403) (lf 1135011022429913260) (lf 6778593321) (lf 16644177936)) (node (lf 794653) (lf 4899528773) (lf 2056419) (lf 98967321215016)) (node (lf 10994736881380318609442) (lf 14430150867) (lf 1720444884026638398) (lf 13422649416))) (node (node (lf 13355901063) (lf 101717107859607) (lf 123710025195735) (lf 3424599)) (node (lf 7822230220957683957892) (lf 516157) (lf 15906676909) (lf 15771861020)) (node (lf 88255274378863047984037892) (lf 1695939) (lf 16443416757) (lf 12080144436)) (node (lf 12685025453) (lf 1098999269653364884) (lf 17249050849) (lf 16644751446))) (node (node (lf 13490069641) (lf 136901614280873) (lf 123710025212113) (lf 3211631)) (node (lf 963870385950048390) (lf 97926681079912863791333380) (lf 140203773452495) (lf 15435874334)) (node (lf 56628540203047) (lf 7449747535) (lf 140754200477880) (lf 117659958689846)) (node (lf 16040452263) (lf 6376104027) (lf 3383707) (lf 15435915366))) (node (node (lf 10134659219) (lf 68723570860085) (lf 1099008066820260004) (lf 3539325)) (node (lf 1946378261) (lf 56630687899719) (lf 1153052362329948336) (lf 14228414548)) (node (lf 26940786663461) (lf 123709085573321) (lf 1711436586065559612) (lf 15301640259)) (node (lf 3959873587) (lf 68725987057693) (lf 3326251) (lf 3959873587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf223fdc2ff0791 0x9323fec303085a 0x8b2122c2450a3a 0x922111c2230a2a) (w 0x15942ce422d8406 0xf2a3ffc2b5049b 0x14142ce48018732 0x165428785909007)) (q (w 0x152c22583d48b23 0x2016341863a8b2b 0x19da305c6830c15 0x202632688078cf2) (w 0x120624085110909 0x67c15981590465 0x17342f685fb027e 0x42e285cb0b8e))) (q (q (w 0x1474293848e82b3 0x146c29085a2890b 0x12ec01482f48bdb 0x15b42c583bb077e) (w 0x3ea2b6c3a10a6e 0x42c086880b84da 0x16742838234901b 0x17642ed86870c22)) (q (w 0xf2a407c63f0c82 0x29c00a48118a12 0x204e1dd83bf0052 0xef61e185130779) (w 0x8d21e1c521077d 0xeca40ac0c903f2 0x152c1ec48178732 0x206e34186809033)))) (q (q (q (w 0x15fc2ce881d8cea 0xf3240fc5650876 0x208e1cc88218192 0x32421d880f0795) (w 0x146c1ee48258732 0x110c18383d787ae 0x209e17383c087bb 0x12ec3d54829817a)) (q (w 0x145c2c5482b8f66 0x20be05a83be905b 0x18ec418c6830c61 0x20d633c861a9067) (w 0x15862b0850d0abd 0x119a313c6730c4d 0x15ac2c748378722 0xf2441983b49073))) (q (q (w 0x177c333850a9077 0x20f629885568ccf 0x20fe12e82610e6d 0x1802420c66f0c09) (w 0x19e431948438c16 0x1802423c64d108b 0x194432748498bbe 0x20d641a86028c9f)) (q (w 0x156a425c30b07b5 0x19bc31a484d8a5a 0x21462828598909f 0x20fc38f82630ea1) (w 0x21562b5858c90a7 0xf5a417c53f105d 0xab42ce4857861a 0x20e62d9883890b3))))) (q (q (q (q (w 0x1ada066c5e90199 0x89a2f4c6ad016a 0xb841de485b8a3a 0x217e1c8847090bb) (w 0x2186299852d0ea5 0x20aa431c4bb0b21 0x21962c785910a6e 0x219e3aa80b50f69)) (q (w 0xcdc2fe86490c55 0x15142ad4869833e 0x14e4296875090d7 0x21be0a0822290db) (w 0x17fe0cf85d50bfd 0x1574438c51307b5 0xefa439c545061a 0x15341244875873e))) (q (q (w 0x21e640183c890ef 0x21ee14c85390b1d 0x17a405680af0e89 0x21f628a824a8bd3) (w 0x21fe206841d068d 0x220638f82570e79 0x220412e82530e41 0xcc41a783329103)) (q (w 0x22160de81b29107 0x52301c6790c05 0x1daa3c6c7150f1a 0x1642443c25704c6) (w 0x181a444c4210982 0x89a445c6370ca2 0xadc0d9488d8532 0x22463288636911f)))) (q (q (q (w 0x652449c5af0ab1 0x215a44ac12b025a 0x14a41254857887e 0x153412548978a36) (w 0x17f62fe819e9133 0x11c244dc5410ab5 0xf9c235489d87e6 0x22860b78196913f)) (q (w 0x138a451c41b10f5 0xd541a348a586da 0x11c41b588a787c6 0x7c428148a988de) (w 0x200c1e548ab8986 0x35c0698014915b 0x1b243698014915f 0x80c29c888c8d93))) (q (q (w 0x2106420867a8da7 0x15fa409c87f1025 0x107442e487f9082 0x2cc0518014911b) (w 0x22ce02f80e89163 0x109245ac1190db1 0xefc40982ed07ca 0x22bc106852b0782)) (q (w 0xefa071c0e301a6 0x83645883c1114e 0xf62176c60b0ce9 0x8ca106c39f041a) (w 0x1594156857f05da 0x204e130874485db 0x229e12d82610e79 0xbb2457c2ad0465)))))) (q (q (q (q (q (w 0x2ac07848b1850a 0xf442ee8642916f 0xb9424148b98c26 0x22f62ba852a9177) (w 0x134419b86270cbd 0x1a1c32088788c4f 0x183c30885d90bb6 0x197e156842f0466)) (q (w 0x1a1c43cc66f0c7d 0x2164460c3c9117f 0x10bc32f85070a12 0x230e2b585a28cbf) (w 0x183e343866f0c1d 0x172a462c59d0466 0x231e00085fb0cda 0x232614882970365))) (q (q (w 0x232e2eb86770afd 0x84a404c8090afd 0x80c11448cd83f2 0x234621783c8919f) (w 0x6ca469c1f90465 0x1b2149c2930536 0x17542e948d583ba 0x1756103808c8ba7)) (q (w 0x19d246bc2090a55 0x194432048d9900a 0x6ca46ec61111b7 0xafc12648df8412) (w 0x176433a86870afe 0xf2431d863f0bbe 0xafe1fe85650732 0x23122efc2ad11a5)))) (q (q (q (w 0xad446248e1855a 0x15fa471c5650866 0x14bc2ab48e58cea 0x23a6142821491cf) (w 0x13e2475c3990791 0x155a0e0c5010382 0xf3a476c5a50a1e 0x70426448ef91ba)) (q (w 0x61c0ba48f189f2 0x15cc0d948f383a6 0x23de46e823691eb 0x19ea47cc2d90761) (w 0x14141d948fb909e 0x176c33d86370afe 0x176e30286070bb2 0x172e2e685cb0001))) (q (q (w 0x14242ec86350765 0x176c2bf82150cf6 0x1766297847c8b9b 0xe641d9883311a1) (w 0x14041a984c88c0b 0x10bc15f463589f6 0x18de1d288bc857f 0x15ea45ec5ff0cc9)) (q (w 0x177430948fd8696 0x23fe0b481b28c27 0x67a2eec5dd0c11 0x9544674609918e) (w 0x233e2ed8214918f 0x17ec0cf49018a0e 0x240e47d83b28bf7 0x6ca314c629066d))))) (q (q (q (q (w 0x15fa482c295051e 0x19dc282c3b10a0a 0x89a2ebc5d70c66 0x210c45746338386) (w 0x131e263847e8cef 0xec2483c5070b39 0x1714000490987f6 0x23dc1e645c58b8e)) (q (w 0x23d625888f48b8f 0x169247bc2ab0471 0x4b4479490b8ad6 0x24361cc88d091e7) (w 0xefa487c1190dcd 0x120a488c08f07e6 0xa142be491385e2 0x14542aa8248922b))) (q (q (w 0x24660328072922f 0x3aa48dc1110d99 0x464372491d811e 0x248608c86ca923f) (w 0x1572491c1190da9 0x14b448f49258a62 0x24a6296855c924f 0x155a495c1f911c1)) (q (w 0x24be2a1892d8b76 0xefa498c1190d9d 0xad44124933883e 0x249c497891e926b) (w 0xa3404b88ce924f 0x1b5c0fc88e2919f 0x238e29881570f6a 0x243a49bc2ab11a5)))) (q (q (q (w 0x238c1fe828505da 0x24c4493815703f2 0x24e6158859c91c7 0x24ee06c82bf0db1) (w 0x1594142891d0b99 0x46436b893b07fa 0x14c42aa88e3121e 0x1572471c92705f6)) (q (w 0x2476471854304b6 0x22c636781f91161 0x249c1fe8157123a 0x24ae49586ce923b) (w 0x4a445e493b82ae 0xd7c0e8850b09a2 0x128c0dd827f0422 0x15fc22e8599049a))) (q (q (w 0x192c343866b0af6 0x1a0c33786510cea 0x181431d863f0c82 0xff42b28399121a) (w 0x96c49286d686bf 0x98c49246058a86 0x1594302893a8c77 0xf62302c91d124e)) (q (w 0x18fe3d787bd073e 0x1b6416783110419 0x1b5c0208543025a 0x1814214842f0c7e) (w 0x8364718543123a 0x15940ab842f1255 0xe7c0714605916a 0x5d40d586050622))))))) (q (q (q (q (q (q (w 0x4b4492825b04c6 0x122402082cf0a86 0x83c493857908ae 0x22c2071c20d11c6) (w 0x14aa106c15704b6 0xd7a13ac27704ea 0x15721afc6d9085e 0x38c36b83fd041a)) (q (w 0x1b8447189270a86 0xf22071c90f0232 0x774037420d90f2 0x1816136829e8913) (w 0x38a31fc06101e1 0x46436b40e38b6a 0x19be06486d68c83 0x984458c5330ab9))) (q (q (w 0x238e08c86cc917b 0x38e0718543117a 0x1b12486c11f0d6d 0x98c2af491d823e) (w 0x1042a1812d02ea 0x96c2af492b81c6 0x216249dc0e30a86 0x24fe217893d8aca)) (q (w 0x15e42ab852f0c69 0x24ac0d081ad03a6 0x150c24580e31276 0x68431a40e3924e) (w 0x23cc296852f02ea 0x15842ab825b04c6 0x5d231ac12d0fe6 0x76c2af825b04c6)))) (q (q (q (w 0x104096863511da 0x18d642182148abf 0x23b629982550ab1 0x249e010802500e1) (w 0x157e24585430abd 0x24ae241835708fd 0x157c07185c10fa1 0x160447d83b09277)) (q (w 0x150c45e494185b2 0x2516297855c9287 0x157e2af85b51275 0x233a49dc39f0781) (w 0x44436d48cf8806 0x10ec49c49478d72 0x14041a984fa9273 0x252e20183b29293))) (q (q (w 0x25360d081a50579 0x253e1d2843f07a9 0x154c06d83a707b5 0x240e481857e92a3) (w 0x10412549538806 0x133c4344955807e 0x11d424744cf899a 0x256601a80ee92af)) (q (w 0xbfc40b88330799 0x10ec3ff495b8732 0x105c1c384708fff 0x2126424868092bb) (w 0x11ba340c8310d01 0x110c23748318706 0x1064238495f8706 0x258e204846a92c3))))) (q (q (q (q (w 0x3540bc4965887e 0x91c124812d03a6 0x25a602d88b692cf 0x25ae21482a30499) (w 0x1f043fc843b0dc9 0xede44583b692db 0x76077801d01d5 0x15824b7c5431289)) (q (w 0x2b411149718b82 0x163c291822692e7 0xec41da83f3011e 0x25de0b8824692eb) (w 0x16324bcc8bf1001 0x754442497b8976 0x10ec4bc87fe910b 0xdc24947ff8192))) (q (q (w 0x25f605a83c092f3 0x25fe28885270449 0x260628885270451 0x260e29f839f12f9) (w 0x92a2e9c5d30001 0x9ac15e498582e6 0x207e158881e930f 0x8a2447c2b9111d)) (q (w 0x92a4c4c53d029a 0x262e101822d03b6 0x8b24bbc55112ed 0x262c4c3498d8aa2) (w 0x18cc1144987845a 0x263e22288188c67 0x37e002800301bd 0x207a4c8c26f0a55)))) (q (q (q (w 0x18724c9c2890806 0x223c116461d8c3e 0x26561cb8076845b 0x10ec49c88bf0795) (w 0x261c11349978aca 0x153411649878406 0x26662b2857e845b 0xefa4cdc3910665)) (q (w 0xb8c23e499d8826 0x10a4235499f897a 0x268e04b894a9343 0x125a4d2c4750919) (w 0x841e049a78996 0x143405980f11353 0x10ec10649ab8a36 0xc3c4cd420d8d0e))) (q (q (w 0x24e62b28938935b 0x16ac2d384db11e9 0x8d415185a6935f 0x1db24d8c5070ac6) (w 0x16aa4d9c6e50192 0x9322d4c5a90a2e 0x7140a845ab8876 0xe446a40238046)) (q (w 0x8e09580228073 0x15da0bbc12d02ed 0x12b427141c58962 0xc6e167831a89c7) (w 0xc5a18cc2cf0631 0xb441d54317859e 0xbe616682f88757 0xbd2179c2cd05e5)))))) (q (q (q (q (q (w 0xb3417b42f5859a 0x5d6096817485ef 0x5e20bdc12d02f5 0x12ac2644179825a) (w 0x54609581508993 0x54a0a7c12b029d 0x4ac0aa41538256 0x15de25688a482ab)) (q (w 0x231a452c5451079 0x151c47648c78a66 0x23b62a2892491ab 0x12e2442c12b1109) (w 0x4940b144b98946 0xb7e16282de82c7 0x11ca268c4a509a1 0x48c09f4473894e))) (q (q (w 0x228602888a0827f 0x131a45dc53b1175 0x14ec48944c78a6a 0x245e2a389169227) (w 0x25f24dac5430ab9 0x32447b497d8a7e 0x22a616688a891ef 0x15b2432c57910c9)) (q (w 0x1294267456d868a 0x25d629c8974899f 0x20acc12302b1 0x172400045d18ba2) (w 0x62e780008b93 0x67a03ec5e300f9 0x17e40cf45cf8bee 0x178e30a8268833f)))) (q (q (q (w 0xcda134c61704d1 0x18b419b45f78c56 0x17e632283e0866f 0x11ca1f0c64707c1) (w 0x195423946158ca6 0x185e334850a88e7 0x178a285c66b0a15 0x19e42fc45e38d06)) (q (w 0x185e33c86168bf3 0xf8203ec65100f9 0x187c13443e18ca2 0x173e33885ce84d3) (w 0x67a2e4c6730b91 0x19b42f3419f8ce6 0x185633686148bcf 0x188a000c6630001))) (q (q (w 0x19242e8461f8c92 0x17de32485f68ba3 0x52311c7890029 0xb4400a433f867e) (w 0xb36166801485a3 0x52161c2c30029 0xb4c00a42cf859e 0xcee19d801485a7)) (q (w 0x521a2c3450029 0x1e0400a462b8e4a 0x19163ba80148c5b 0x52323c7910029) (w 0x1de400a46498f2a 0x194e3ac80148ca3 0x5232ac7850029 0x1d0400a46638efa))))) (q (q (q (q (w 0x19ae34c80148cd3 0xd1a00ac6b30029 0x1bdc1a340138026 0x2600483468cdb) (w 0x19b2007c00f068d 0x1c4431143478e22 0xb0e37a82c28c47 0x11ca169c13105a5)) (q (w 0x4a430a44738252 0x18ae375862a8c2b 0x1912316c70b0c59 0x1c6432346458dfe) (w 0x192638e86488c8f 0x194a328c7030ca1 0x1c3c32a46538de6 0x198e38386628cab))) (q (q (w 0x19aa334c6ef0cd1 0x1aa400a466b8d22 0x15b619e856c802b 0x1b0a336c04f1359) (w 0x1822338c283050a 0x85409b81fd03f6 0xb9419a41fb8436 0x542339c39103fb)) (q (w 0x19e61148633003e 0x2400780130f19 0xba419a46838fd6 0x34416646918722) (w 0x3443c6469981aa 0x32411a46a981aa 0x154424946b38556 0x8d2379c16d0ddf)))) (q (q (q (w 0x1bfe34586f78c26 0x1c4625e838b09f1 0x1c962208447001d 0x22840ca81bd02a9) (w 0xad440a474182de 0x18cc15082268eb3 0x21da2b9c5230ae6 0xc042e54775911e)) (q (w 0x1de61e583cf073a 0x1df615882ab0edd 0xcc23c0c1f90d65 0x34406a8699059e) (w 0x15ce28785728f0b 0x1e2614282890d59 0x1e46223838308cd 0x22123cac3a30599))) (q (q (w 0x65c0ca8247056e 0x5b42a684d3090a 0x7e431a881490ef 0x5b424746358556) (w 0x15a62b488589143 0x26b611180230219 0x163a2e6c9010b99 0x11742ce83f30ac6)) (q (w 0x26de10082349203 0x1b424dcc4490d05 0x2ec1df49bb8556 0x240078648937b) (w 0x15c03b49bf8fe6 0x15f43f6405780c6 0x15ea3f6c4a30952 0x14fc41449c18952)))))))) (q (q (q (q (q (q (q (w 0x7340e7859a9053 0xb2416283b0839b 0x12b40ef88c8839f 0x128c4e049c3825a) (w 0x271626985009383 0x271e25484a50b31 0x26f24e4c30b0919 0xb324e5c53f073e)) (q (w 0x3c31649cd8056 0x16b24e7c0090026 0x4ac4e645ad89a6 0xdf6317837c939b) (w 0x230a317c66109a1 0x4c167466189b2 0x17dc32d84b893a3 0x134633284d093a7))) (q (q (w 0x19960f281e70bf9 0x275626b8171091d 0x4c004800f0ca1 0xacc2fe49d78f7a) (w 0xe041c4868293b3 0xf041aa82f493b7 0x1405489dd877e 0x27862b7858c93bf)) (q (w 0x26fa4f1c2bd048d 0x21524dfc7f30026 0xff43b648558b5e 0xc1c18689d093cb) (w 0x1864305823493a3 0x220c17c833093cf 0x12340ef817493d3 0xe5419941df8926)))) (q (q (q (w 0x84196404b8096 0xbe419649eb8666 0x27be1d382d093db 0x23c24f8c5650b31) (w 0x241411349f389b2 0x16d42ab49f58176 0x73c3b949f78a82 0xb7c30f865a93f3)) (q (w 0x57c119461f8972 0x444371415f8552 0x27f622483d493f7 0x12342afc55f091d) (w 0xc5a4ffc5410b2e 0xf4e01f836b07a6 0x11ba500c08501f5 0x185c3424a0386fe))) (q (q (w 0x21362de884c940b 0xf0244dc5b71135 0x15344854a078a62 0x282e2df858a9413) (w 0x162a506c4130779 0x19e40784a0f8976 0x26162a889849423 0x25e2509c365062d)) (q (w 0x12f42404979806a 0x269e4d3859e942b 0x1a1250bc0d907b1 0x3c2465c5651196) (w 0x16ec2ad4a1980a6 0x36444b83da9437 0x28762da8560912f 0x3c250fc04f05a1))))) (q (q (q (q (w 0xb7a019c0eb0066 0x89a16fc5c50c42 0x52c23f46218a7e 0x20144004a21897e) (w 0x1234071848e9447 0x1fec41988f8944b 0x28a623a847e944f 0x1172515c5b50ab1)) (q (w 0x20142eb864b0646 0xff41cc87fb0c7a 0x192e23a85d88647 0x286a516c03d02f1) (w 0x20b629784bb105a 0x11ba50dc3910a05 0x49c1194a2f8722 0x7e410a4a31824a))) (q (q (w 0x28d608c86d09467 0x28de1dd8029077d 0x1b4251cc2610e7d 0x17042354a3b8222) (w 0x28fe1f383eb147b 0x1b4451f81190ef5 0x22de02c88b6947f 0x2732520c3fd039d)) (q (w 0x290e1118227040e 0x291621d880f07a1 0x291e21782ad101d 0x1b42524ca350ef5) (w 0x28ec3584a4b9326 0x73e20181ce9477 0x293605c82e70779 0x208616482c71041)))) (q (q (q (w 0x123251fca3f0f15 0x152426f8a4f8612 0x152426985a294a3 0xa1433388e494a7) (w 0x239616582c903f2 0x1a5a034c0691019 0x153c4e44697822a 0xb241638a449393)) (q (w 0x111c2d44a458192 0x2416145a989b2 0x295e1c18a558026 0x8521dbc3b70429) (w 0x153c1ed4a59812e 0x29760e3814e94b7 0x295a425c54f1095 0xb941e04a578716))) (q (q (w 0x14dc20f859294bf 0x27b64f589ec8b27 0x267237bc6f70c85 0x98c2ae4a618a6e) (w 0x163c2b780fa94c7 0x202c2de852d0836 0x28fc51a877b01ee 0xdac1ed480b8f16)) (q (w 0x1e1c0098a6587b2 0x299e2a280850116 0x29a62de85af08a1 0xf6419c852d0b1e) (w 0x29ae042808b0a8a 0x105c1ac885508a1 0x22c29683d914d6 0x299c19c8545010a)))))) (q (q (q (q (q (w 0x299e130822690ab 0x28d43bd841b1475 0x28ee52286d0946b 0x28d42c785af0f26) (w 0x21543bb89bb0a5a 0x21561568a3a8b5f 0x26ee29685bd0aad 0x16be2d785171492)) (q (w 0xeda51ac5430aad 0xede16282c9012e 0x1acc30888db1041 0x3e414c873f03f2) (w 0x155a07cc26d0da2 0xf6c1b5852d14d2 0x214045854507b2 0x3e62d780f90eee))) (q (q (w 0x202a136c52d1339 0x1e2c51f875701f2 0xefc1aa83c081f3 0x202e18885948b5f) (w 0x28aa410c53314cd 0x1e1c52b499d8a5e 0x169a51dc46f1457 0x11a2138c27704e2)) (q (w 0x1cfc47283f31456 0x28ea13bc56504c2 0x2052472c7930b6e 0x1ddc15580c91172) (w 0xb2416384450da2 0x281449e4a3b8852 0x10a451d87930aca 0x28160fc82cb0592)))) (q (q (q (w 0x1cfc502827711c9 0x1e3c524897104c2 0x1d5c51f878b01f2 0x9de156859a81f3) (w 0xb2c16481f90a15 0xfc1ec450b8aca 0xc4c1eb48e587aa 0x28ee24e87708627)) (q (w 0x98c1eb8723061a 0x2394289855d01ae 0x28145244a3f8a8a 0x28fc2a288bd0e7e) (w 0x24b6296892c940b 0x3e43ab8a050f1e 0xe940074a058a8a 0x220c1ed83d706ce))) (q (q (w 0xd401e85450666 0x28fe2e085569107 0x35c1ed4a458a8a 0x295e18a85450a4a) (w 0xf41ed85131489 0x299e2a283150926 0x1e3c52086811279 0x10a42ab87730b76)) (q (w 0xf6c1eb8513073e 0x12ec23f46818a8a 0x134c340879294d3 0x120a340c545091a) (w 0x1a043bd4a6b85e6 0x295c249803d14ce 0x1d5c5028783062a 0xaea340c54501f2))))) (q (q (q (q (w 0xfbc2d185a709c2 0x3e4005827101f6 0x1a5a138c5b70a86 0x3dc20c8471071a) (w 0x1e1c1f587250da2 0x3e413885b70016 0x16ec3c742719492 0x10bc46d8689127a)) (q (w 0x168e16482c711a2 0x168c34bc5c10ef5 0x208c36845a38f26 0x1e3c28588db0e4b) (w 0x14c4296873f0ee6 0x1e4c2d185570a66 0x1ddc3ab82c704e2 0x8d2138c5430d02))) (q (q (w 0x11fa285c1f9055a 0x146c2ab45a3843e 0xd9c1c5800e940b 0x295e235847107d6) (w 0x27e431888050e49 0x3da392c2c7075a 0xf9c3928773082a 0x295c3bd800b07e6)) (q (w 0x1ddc3bd87870b82 0x3de3ab868101f2 0x23da07cc15d0cbd 0xf44321861302ba) (w 0x32416382c90862 0x97c3c0873e8e4b 0x184c39287230ac2 0x32421883d10c86)))) (q (q (q (w 0x1ddc16482c70da2 0x9c43c187570d02 0x24fc3c9427181ee 0x1e3c46888bf0b6a) (w 0xb1c2da85bb0f26 0x30407746438592 0x3dc32182708e4b 0x3de3ab86810eee)) (q (w 0x24ca138c53b14bd 0xe7c321c537015e 0x22fe1bb845c8d03 0x283a42ac8550f25) (w 0x106c23548d18a6a 0x3de07b878a91ef 0xcba1f5c3eb113d 0x28aa171c38705c6))) (q (q (w 0xe9c046489f801e 0x24ce06980a1040e 0x215e1ee8857001d 0x29524fcc3a3077d) (w 0x12ec4f04a0f801e 0xe0c3c3889e93c3 0x283e3c38a0e913f 0x110c189c0d70625)) (q (w 0x1a4602d86909457 0x35c18682e310ad 0xe8c13842e3809e 0x295623a848290af) (w 0x283a4bdc53512f5 0xfc252bc43f0886 0xeda52fc4410ae2 0x299e35883b7851a))))))) (q (q (q (q (q (q (w 0x1d6606488b90eb1 0x1dda45cc05b065d 0x1e4c2e0886b1496 0x1e3c29982611136) (w 0xede0fc83b69497 0x1e3c3588a4b0e7e 0x104420b84190ee6 0x1e3a525c46907e6)) (q (w 0x20cc0e743b7876e 0x98443587770792 0x1ac41db873f0a66 0x106423087730f1e) (w 0xb1c1f98411082e 0x73e52584290592 0x1e2c0e785c108e1 0x102453341cf8eae))) (q (q (w 0x9842ad43b787e6 0x1b42358c5330ab7 0x1104368c7930eb2 0x1d6621482c9058e) (w 0x1d6450784470da1 0x1ddc21482c9058e 0x73c2378a3914ae 0x1e2c2b087570f16)) (q (w 0x23920e7c78b0b82 0x28c16142c9874a 0x1d6651f878a8da3 0x150c3c183911475) (w 0xeda419c1cf0f16 0xfc439f877303f2 0x143c28985330a62 0x1d5c44f88330eb2)))) (q (q (q (w 0xede0e7878b01ee 0x1e2c1db89bb0f1d 0x3dc1f8889e8e7f 0x3dc203889e81ef) (w 0x1e3c39f85170a36 0x215207bc1cf076e 0xd9c3bb8a0f0882 0x73c3ab80f714ae)) (q (w 0xede131856081ef 0x1c8c3c5873f8b82 0x3de0e7838b01ee 0x84a0e7c2850b01) (w 0xe9c4254757850a 0x77c44184928eb3 0x1b420efc30b0a8a 0x30411a46d18166))) (q (q (w 0x215623a81de9067 0x21d233cc0610cf1 0x1da441c531015e 0x218a1c7c38f00ce) (w 0xe04280489f8532 0x28e623a847c941f 0x292251dc1330901 0x136428040f781ee)) (q (w 0x292602780e8947f 0x251243ac0b510e9 0xe941ec4a4b84b6 0x299e1c8833494af) (w 0x3dc536c25b0f15 0x29c60b6819494df 0x3ba42bc0a310ad 0x3040754a73806e))))) (q (q (q (q (w 0x1e4c15f878e94eb 0x224e29688928f27 0x158449485b50f25 0x151c16389250ee6) (w 0x29b43c582c781ee 0x29bc075479381ee 0x1e4c3bb80f701b2 0x29dc53986d094ef)) (q (w 0x3642a9839f07b6 0x1e4c3bb8a6f01ee 0x29ce28a855c8da3 0x3dc06c85530492) (w 0x193445f833494ef 0xc640bc884500c2 0x25540718a4107fa 0xf6c3c7842906d6))) (q (q (w 0x154c289852d07b2 0x76c07b824101b2 0x1ddc537878b14ee 0x3dc2a9855d0f26) (w 0x1ddc537878b0ee6 0x29cc12542418f26 0x3dc06c85530482 0x1e4c3bb878b14de)) (q (w 0x25c43bd42418da2 0x90607b825b0482 0x1b4612d85470ab9 0xcd23b9c25b12e1) (w 0x1e2a3c7c39100c2 0x14dc1dd42418482 0x5b412547938826 0x2d429f8228917f)))) (q (q (q (w 0x8401480ec9483 0xd401b889694df 0xcf422848978aa6 0x23b42b082f90b42) (w 0x9241ec83071496 0x151c10583a712a2 0x168612d80d914de 0x25462a3825b1249)) (q (w 0x29ce15181e30581 0x1e2a53bc9250f15 0x29b407b8a770a8e 0x21cc1614a7781ee) (w 0x3dc06c8a6f0b42 0x151c52542c38482 0x158416386968b43 0x212c53782f68d2f))) (q (q (w 0x1e0c34b877701b2 0x144c5258a770482 0x90607b85470aba 0x1dec16182c70eed) (w 0x90424c87710b82 0x151c2b08a4b0efe 0x284114424181ee 0x1e2a161c53d028e)) (q (w 0xa407842418482 0x19e633c80ec858f 0x11b2330c4470cc1 0x3cc04646978852) (w 0x902079c3a9011b 0x89a120c0f714da 0xe0c4f9477184a2 0x19123bbc5b90672)))))) (q (q (q (q (q (w 0x1ebc00780090026 0x28405886448eff 0xf6418a89ee8f07 0x18224f7c54f07ae) (w 0x57c11b82a500f2 0x154c525415f8466 0xbb422c88c4846f 0x892304c2ad0aca)) (q (w 0x13ea4f9c147040a 0x164414984d703d6 0x5a40f581969497 0x29b62a8824682d3) (w 0x1232494c5431251 0xf7c19b4a778a92 0x154446b4a79869a 0x29ee015814e91af))) (q (q (w 0x147c23f85d90386 0x16ec25d88630b16 0x29fe12c856094fb 0x1a3a540c4750de5) (w 0x174a541c1210232 0x175a542c0930132 0xe1c0074a8787fa 0x223c5044a8986fe)) (q (w 0x72413581b29413 0x29e2545c58f0b16 0x8542be80170ba6 0x27f2546c2130afe) (w 0xf5a4fec54b074a 0x6e42c043d781b2 0x201c301828b0426 0x6840d5829e8373)))) (q (q (q (w 0x48c09387568357 0x184446d8800853f 0x2a3e40a87578192 0x1c12548c1190d8d) (w 0x1c12549ca910b82 0xbec1e74a919522 0x2a5e2a388bc952b 0x1c4a4abc17112ad)) (q (w 0xe5c03a4a97952e 0x214642883ca9533 0x2a6e29c841310e9 0x8a254ec5bd0ac1) (w 0x9842b04a9f8a52 0x134c2a4890a9543 0x28c415586c69217 0x16ec55087128d8f))) (q (q (w 0x9844354a318e26 0xd5c179486b8a66 0x9842a288b09547 0x2a9613089709163) (w 0x2a9e492851d1481 0x2aa62b2842f0b31 0x1bc4093812511c1 0x28c438b8565152e)) (q (w 0x1c144588701085e 0x150445e48e1954a 0x205a470c8e10e36 0x2384389481787fa) (w 0x35402680e691c3 0x1bb4301829e9463 0xa7c3764a9791c2 0x13645074aab91c2))))) (q (q (q (q (w 0x2ab62a18924941f 0x2aaa557c4d313fd 0x2a5c3064aab8bba 0x96c2b046c78d8e) (w 0x1b1c3788713152f 0x1b1c54987128d8f 0x151c12c855c8d8f 0x1c6c30685de9563)) (q (w 0x4942b1856b0c2e 0x23843768129024e 0x127451a870c8253 0x1b1c38b87130a5a) (w 0xbec1bb832c8e1b 0x197c217890105aa 0x106c1f987050762 0x25c13d86a70b1e))) (q (q (w 0x193c34582170426 0x18443098603108a 0x1c6c2ef82ad0c1a 0x1c3437c85570a82) (w 0x14b40918127024a 0x238437681290e26 0x1ba436387170732 0x1c4c2b0871304c6)) (q (w 0x151c12d85588253 0x14b409486f106ef 0x16ec36387170e26 0x4a636387170e26) (w 0x1a9a327c41b0b1d 0x9ec141858f083e 0x22bc30686030426 0x151c2a086f10e36)))) (q (q (q (w 0x48c09381250a2e 0x1bf429b88e10dda 0x20f436387170252 0x48e54981290dfa) (w 0x1c4a093c36708e1 0x15444ab41238246 0x156428889fe8253 0x19fa353c5b509a6)) (q (w 0x8e437846c79556 0x169c060823d0546 0x494222898f0ac2 0x143c09187010a8a) (w 0x18043058a910a26 0x1c5c47086ed053e 0x1be211ec5b50a5a 0x964374849f10be))) (q (q (w 0xfcc1fe87050ac2 0x19fc2ef89990de2 0xa7c30085dd0c16 0x1c2429886fd024a) (w 0x238437682850a5e 0x14b438b823d0e36 0xff4363857e824b 0x159409285c10e0a)) (q (w 0x1c5c142823d0e36 0x1bb4298852d0dfa 0x15142ab412591c2 0x48e09281230e02) (w 0x4962b2867f0afd 0x1d62091ca930245 0xda4271423d81a6 0xbca14fc4fb0a06))))))))) (q (q (q (q (q (q (q (q (w 0xe5c23745a78056 0x1ba61c584708d8f 0x1852091c1230e25 0xb2c23946158596) (w 0x11ce2d8890a8597 0x224a376c0b50f05 0x14fc43a46f18a82 0x1a9e2a486a68df3)) (q (w 0x289237ec5b90f21 0x14d44f047018a86 0x1c262dd882c8e0b 0x27ca386c4a314f1) (w 0x97416147138a7a 0x1c5e1308aa68587 0x15b238dc2571461 0x15ac2b9440b8816))) (q (q (w 0x15ce29f89de8adb 0x1d023acc3430eed 0x14fc4fa47418006 0x1e0e2978a7c8eef) (w 0x114a2d6c5490b59 0x1252227c44f0682 0x2672229c4910a32 0x81c16144918a82)) (q (w 0x12561d185728587 0x27a22b9c0510e81 0x227a3a0c3310052 0xf0c43d47918836) (w 0xf0e29b841f0176 0x99c2fd84cf0c29 0x9342cc81bb03a2 0x17e434489c10af6)))) (q (q (q (w 0x18f446d88070c2e 0x804062807b1002 0x48c1cc822f01ee 0x74413385fa80f7) (w 0x15ec12685990376 0x236c40386891382 0xc0406583cd0c7a 0x3dc2f285e70b8a)) (q (w 0x2762100c123045e 0x15ec12681bb04ce 0x236c40386891382 0x17ea2f3c1230c7a) (w 0x19d44e3857b0376 0xacc30b86670d0a 0x17e6091823104ce 0xcdc04d810307c1))) (q (q (w 0x201c30b89c10422 0x17e42ce86850d12 0xf2417e82ff0596 0x172c2e885d30bce) (w 0x80411780f70196 0x195c25c41038246 0x6ec13382b30b9e 0x1a244e0857b049a)) (q (w 0x200431e88db100e 0xb641cc807b0206 0x1ee09182d705b6 0x8c42e982cb0ccd) (w 0x93418082ff018a 0x201440d83c90796 0x40e091822f01ee 0x18c42bf807b0765))))) (q (q (q (q (w 0xb6416d81030cea 0x17fc268407b8732 0xbfc13382b30376 0x271c2bd857f05fa) (w 0x19f41e4824d0b32 0x18c444888051036 0x48c1cc807b0762 0x40e09182de80f7)) (q (w 0x15620ddc5b31185 0x86a100c54704b2 0xfcc13d83b31116 0x169a108c58b0b1a) (w 0x23ec4a5423186aa 0xace28385090afe 0x105c16fc7d7139d 0x2a2c4d743e1880e))) (q (q (w 0x110446184db0392 0x20e42c584c105be 0x1c2c3eb866107c2 0x111436342df8ad6) (w 0x35c069864887c3 0x2c00180be8b4f 0x100447e83b0817f 0x26a2f3c807108a)) (q (w 0x26e09185c50bca 0x3aa2fcc0b11431 0x1f0a2fdc0d30142 0x1b9a219c4330862) (w 0x10ce21986d9085e 0x476347811d0d49 0x47408981170d19 0x143412b88be8227)))) (q (q (q (w 0xa1430441178a2a 0x49c235411d83f2 0x314065809a824f 0x185610187708137) (w 0xab40fc89e70581 0x8cc01780ce8c2f 0xc2c4a740cf846a 0x32411c46898a9e)) (q (w 0x15144964239856a 0x133e09184ce8ee3 0x17120fdc12303f5 0x48c00045c58246) (w 0x172609185c88003 0x172a2e9c1230ba5 0x48c2e845cb8246 0x17f609185fc8ba3))) (q (q (w 0x173a2ffc1230bfd 0x48c0cf45cf8246 0x1de60918778833f 0x1992416c12310d1) (w 0x48c0af46658246 0x20e60918a8c82bf 0x1132091c1231509 0x16ec3d9444d87c6)) (q (w 0x8062dd820090d3 0x21d604f80ab0f19 0x121402c86a90495 0x21ee2a8816d14e2) (w 0x17ce2e885f302c5 0x36408bc1171561 0x227e242824a9127 0x6ca450c4751141)))))) (q (q (q (q (q (w 0x148c2b7824b02ca 0x17442f748c38a2e 0x14b4100413f827e 0x15042a187e68403) (w 0x13041c484f88bdf 0x174e2e9833691c3 0x64a47ec4bb0a05 0x23fa00fc197003e)) (q (w 0x262a47fc453025a 0x5c09f490184a6 0x33209fc213042a 0xc5424940cd8b92) (w 0x18a20b7c54f02de 0x237a485c42d0856 0x237e122877502ca 0x252e05882531311))) (q (q (w 0x174a4abc28314b1 0x154445f498985ae 0xb9c05983bc917f 0x22862a888a09317) (w 0x25f24c7c037062d 0xcc1138a430a52 0x92a4cec53f016a 0x10bc03d49c781b2)) (q (w 0x1fc078407b8aca 0x57446949cf81de 0x91c516824893b3 0x278605980f093bf) (w 0x164e3f785930d7d 0x279e23f8a7b08f9 0x27ce25784ab034e 0xf2a4fac0ab01cd)))) (q (q (q (w 0xf44ac49ff818a 0x17041cb84f892b3 0x12ac25687010f96 0x3640774a19895e) (w 0x7dc50c87ea944b 0x26a50cc1ad034e 0x1b8200cc3b10032 0x28b63e5809b8232)) (q (w 0x3a4055809f059d 0x123c0c389709463 0x12bc25687eb0a86 0x164a257ca2d1432) (w 0x12c413d8283050a 0x80c12345938956 0x94014880c9433 0x169453f82ba901b))) (q (q (w 0x12c404d87cb0b6e 0x15040d881ad095a 0x200c3fd409b8fd6 0x278a15dc8051036) (w 0x12c62a38ab10a2a 0x3c241ac8350581 0x98c38b80b5031a 0x24f421b8838831b)) (q (w 0x7e43c384a10aca 0x12842dd87ee8943 0x32c40d8603100e 0x185c30c861b018a) (w 0x6343a785930582 0x2ac43de8769055a 0x15840f1853111da 0x48c386418d84c6))))) (q (q (q (q (w 0x15f44cc8161099a 0x234c2cd8859042a 0x182c40d8603100e 0x7e416086190c36) (w 0x12861428565055a 0x98c0d881ad0961 0x1fbc250874e8963 0x78c3c3852d0a66)) (q (w 0xa82250c4af0fc2 0x8961128229015a 0x16ec3f787ff0dc1 0x12842ae85450f7a) (w 0x6343d784b10ed2 0x1fcc3f582630ac2 0x17c199409b8136 0xbec17f87a1031b))) (q (q (w 0x15143e587bd0cbe 0x15842ae85c109ee 0x128613084af0fc2 0x12bc3f0849b0fad) (w 0x12844f944b18e6a 0x1f840ae84b10a5e 0x69c0fb8735095e 0x96c3b444a1835a)) (q (w 0xaf44ef44b18942 0x6c4258855d0a2a 0x151c2cb81ad095e 0x1fac04d84a10ed2) (w 0xe5c2dc84f88363 0x1fcc51684ab095a 0x69c04d81f70362 0x3640bd409b835a)))) (q (q (q (w 0x5e20d3c0ef12b2 0xc620c4c0350312 0x25640bd41b18082 0x61c25781ad045e) (w 0x100c35f44a18136 0x1e8405587ef12b6 0x23c311852d0182 0x273c55880ef0e82)) (q (w 0x1ef418d85a101e2 0x12bc0c487e10686 0x24943d7816b035a 0x61c25087690a8e) (w 0x6240d387eb0136 0x26c0c381ad095e 0x6262e08a2c830f 0x5dc12d85610fd6))) (q (q (w 0x12bc04d81ad030e 0x12ac25684fb0fd6 0xe641d8409b8312 0x281c057842482ef) (w 0x204437f41878776 0x69e49e880f0313 0x15ec0d6c8fb11f1 0x276442182128687)) (q (w 0x4e4109442583f2 0xee01d83188943 0x8ca255c2d90769 0x173c32b41ff83fe) (w 0x159c13f857c8467 0x12b601f831684ff 0x27d204dc09b0fd5 0x5fc46944af80b2))))))) (q (q (q (q (q (q (w 0x42f544b18582 0x2642e54001819e 0x2dc052862c819f 0x16fc14c864e814b) (w 0xf241b089f0816f 0x16fc3c84567886e 0x4e4141821a8af7 0x173e1c8832c8b27)) (q (w 0x17ae05682530da5 0x234230bc2531131 0xbf42e946238ad6 0x5cc24945d385b6) (w 0x195e10186168c9f 0x129e25484a70ccd 0x4e40fc813502b1 0x10041fb862882b3))) (q (q (w 0xed41a481028953 0xc042e941038766 0x31c091434985ae 0xb5c1a48337079a) (w 0x217a19bc0930732 0xa0416045d38836 0x4bc09682468cbf 0x1f6062807c8d7f)) (q (w 0x6ea369c51f08f9 0x26da270c54909c2 0x26c0d946e1818a 0x1bfe04d88a88367) (w 0x2412149c09b0525 0x26c478470d8136 0x1d0604d88848e6b 0x23223a7c09b111d)))) (q (q (q (w 0x26c11647698136 0x1dd604d8774845b 0x223c3c09b10ed 0x26c00740098136) (w 0x4e04d8012801f 0x27423bbc09b0eed 0x26c17147918136 0x77e04d81de85c7)) (q (w 0x292a3d0c09b1411 0x26c42a47af8136 0x1f2e04d8a888f7b 0x237a3ebc09b11fd) (w 0x26c46147e18136 0x90403c80cc8137 0x1fbe00486688fd7 0x194a154c2a90bf9))) (q (q (w 0x191a2fec0090026 0x1f2c00487f38026 0x19523e5c38706fe 0x20460048013001e) (w 0x1fbe009800f0fdd 0x18aa41cc4bf08fd 0x6ea42ac0090026 0x163c2c8850d09ce)) (q (w 0x216a2c7c46d0ad6 0x141c10948598a1a 0x21de269873490b7 0x1fce004800f0fe5) (w 0x84c09f81b50581 0x6d642d857e827f 0xf3242dc0611335 0x47c35743cd8602))))) (q (q (q (q (w 0x4bc0958228910b 0x1aac08886ca911f 0x7e435986e69133 0x230e02e80f09153) (w 0x65a2c7c2930b1d 0x44435548c983ea 0x1d3c386886e91bf 0x5ac30b486f8572)) (q (w 0x1a4e08a86928c2f 0x198a2c7c5b30b1d 0x6ca478c09f0156 0xf3247fc1eb03e2) (w 0x1d3c3f043cd818e 0x23fc26d84fe8fc3 0x16341a882910ed2 0x14e42b584c10b16))) (q (q (w 0x136e10186168983 0x84a2c5c3910a01 0x163a140c2810276 0x45435044e189c2) (w 0x138620d84e08b1f 0x17f230bc00f10a9 0x80c45f45fd801e 0x22fc29386f290ab)) (q (w 0xb6e16d89888de7 0xb02482c43b0d95 0x172c25441cd839a 0xed41d880930132) (w 0x12ec29a86d28763 0x6fc3a746d391a2 0x256e2a682470322 0x254a3a4c8e30e91)))) (q (q (q (w 0x1afa471c5650512 0x263c0cb42bd857a 0x836106893892a7 0x1a0a4c4c4d7091d) (w 0x1064341498f8812 0x1b8a4cdc4470882 0x27463e689b78232 0x1b024f1c9fb0d81)) (q (w 0xe5c23849f1823e 0x27d624c87e293e7 0x284c280416982d2 0x12643f184d70fae) (w 0xa440f58169009a 0x1e8c38a83c50ed2 0x10bc523880082d3 0x162c4e181968faf))) (q (q (w 0x1da40b481eb00c2 0x1b020b4c5bf0e2a 0x324371458b8222 0x25ce14c89729387) (w 0x6ca503c5bf11a1 0xcf422a44c7898e 0xe4423382f906d6 0x28262df878f10b6)) (q (w 0x1e3c504841705f1 0x1e3c26082f89413 0x25fc26344c18b66 0x6640e987690e26) (w 0x51c03084c7832a 0x6b60d6857e8e27 0x25fe36181110dc9 0x192203dc3fd00f5)))))) (q (q (q (q (q (w 0x46436e4a13809a 0x2b43868222945b 0xd9417c83349497 0x1af217cc9e90672) (w 0x47c35a46bd823e 0x29662dd85608d6b 0x131a423c84711f1 0x2a8a263c147112a)) (q (w 0x29c6241847f0052 0x29e628c851d0452 0x1b8a53dc2af0499 0x1dac412c2ad104a) (w 0x15042db855694fb 0x25d414b816894ff 0x10ec400863d108a 0xb4a0b4c3990dc6))) (q (q (w 0x131c5348059009a 0x1f8a14bc1470586 0x2dc4f142c394a6 0x37c53740b78ad6) (w 0x137c2a481ba81bf 0x131e20c898e8377 0x25d622084470d05 0x263e20384170fdd)) (q (w 0x12141b688ff12a5 0x5b445f86f30412 0x73615781cc8de7 0xcc419a83650635) (w 0x254e08a869e855f 0x2a1630e85dd027d 0x2ac04f8a1301dd 0x27d2509c26301d6)))) (q (q (q (w 0x265c36d49f582da 0x289e1cc8a269513 0x255a545c91f0f9d 0x74c0bd488b9116) (w 0x2a360cc819502f7 0x10c4548c2ab151d 0x2a4e105878c8863 0xec2119c2330971)) (q (w 0x21e41e482fd0692 0x1a1434383f7108a 0x10ec40f80c3018e 0xc6a061c9971272) (w 0xf341d840c7941e 0x10d442288db066e 0x2a3c30686110872 0xe6431a82ab102a))) (q (q (w 0x268a17ec6e3050a 0xbf219bc1f91116 0x18d437142fd8f16 0x266440e893e8693) (w 0xf3622086828763 0x1aca21ac60312ad 0x1b7a21cc82311ba 0xadc3a0481d8232)) (q (w 0x222e24886dc9047 0x12be2578a93117d 0x1832412c8250fed 0xb5441d4435886a) (w 0x6c1da483b85f6 0x180c42282170206 0x40e37b88008037 0x1a0a37bc8f70d81))))) (q (q (q (q (w 0x171a203c407082e 0x1b8a20bc161060a 0x13a422948dd822a 0x1ebc35483d3003e) (w 0x1e8a1e9c715095e 0x269a257c7cd12ba 0xa8c2a888bf0a4e 0xbec17f82450fc6)) (q (w 0x201440d83c913ea 0xe6416c83b50c62 0xa9415444e98fee 0x281c28f8a68854b) (w 0x50c04d42a98a6a 0x14d425d8a0b0552 0x4de09b81588137 0x171a0a1c0cb082d))) (q (q (w 0x11720acc15b0602 0xb1416d4417908e 0x10ec15a8102858b 0x276c26a84f88207) (w 0xb6e20785870d06 0x40e0fc80c90205 0x161e174814d0905 0x171e37d80611129)) (q (w 0x6c10a810500f9 0x7e41cc80970766 0x40c371401b908a 0x416184845280fb) (w 0x278a229c39111f9 0x1e8237dc7cd0ba6 0x26dc37d48478986 0x28d43d14895946a)))) (q (q (q (w 0x6fc27d4895912a 0x2a3c3b548bf8986 0xa8c37188bf0f42 0x294c26984730852) (w 0x2742151c7150ad6 0x22fe2dd87a18b7e 0x1daa44fc551113d 0x22fc44a48f780fa)) (q (w 0x5d44238590912b 0xc3c34181db07c6 0x294453b88e1091e 0x294c26984730546) (w 0xfc2151c7150b62 0x3d6289850f01ea 0x3d21f8c4d5149d 0x164426181b3089e))) (q (q (w 0x1b0444482db0d06 0x1c541e28457023e 0x14444ea83f10a5a 0xbec2e740f58a1a) (w 0xed421d82d50792 0x181c40288910dc6 0x25c141821b0c02 0x3d43e685d30d82)) (q (w 0x1fdc43681390732 0x21b447b852d0f46 0x13ea07ac52d0fee 0xa4c26b898903a6) (w 0x162437d811f0d82 0x1c54288850d01ea 0xa8c3d0852d0f46 0x14b443687a30fb2)))))))) (q (q (q (q (q (q (q (w 0x2254286850f0a22 0x16ec296837681eb 0x1f7424d87e68547 0x1e7216dc52d13ee) (w 0x1562227c79b0936 0x14b41178547114e 0x137427c44c38b76 0x1b7424d881c89f7)) (q (w 0x40c36f45598232 0x6a2c4c49b0eca 0x183430886bb0c06 0xab40a189d90ba6) (w 0x1f4c3b187c503f2 0xb6c22785590b12 0x3d41cc82a301ee 0x14b44fb401b8b76))) (q (q (w 0x10ec3ab823885b7 0x57416d87550d9a 0x6c3a684c30e7a 0x126c3f1401b81ea) (w 0x6e07a801b0fb2 0x11fa07ac1bd0a05 0x25ec4f3844f8386 0x12ec29a85170a32)) (q (w 0x145e2ab84c38b76 0x6c29a85898b76 0x279c07a847e8b9f 0x1634207851f13b6) (w 0x3d625d85350b22 0x188c2a68661080d 0x279c0de847e8b1b 0xdc436381f68b23)))) (q (q (q (w 0x11d44bd84e3037e 0x7642c685910a3e 0x1f34229839109f2 0x26dc3d184bb0a6a) (w 0x1a0a0fbc01b0b9e 0x108420789db09f6 0xa4c4f3851f11a2 0x12ec29a80f50536)) (q (w 0xa0c1a440f58e2a 0x1dac07a86c1012e 0x1d443d1801b03ee 0x6e2e787a10b9e) (w 0x1cec39081030d95 0x1c7c2ab89f70a8e 0x6c39b85bb0a5a 0x166415384ce8037))) (q (q (w 0x10c436e40f58b3a 0x1f720fbc49f0ec6 0xbfc07c4293893e 0xd2624f874a854f) (w 0x7de00d82a303ee 0x6a207c9d50365 0x150416f4421893e 0x1b7216fc5bb0a5a)) (q (w 0x1f1416f87dd0206 0x7dc15184210ec6 0x1b6a0fbc01b0692 0x7da16fc1f90872) (w 0x7de2dd852d0a2e 0x1cc417f84390d95 0x1c840fc8a350843 0x16ec0fb871f0546))))) (q (q (q (q (w 0x27440fbc01b0a5a 0x86c099847e8547 0xa0c1d986390bba 0xfcc20d86c1012e) (w 0xe644bd88630a3e 0x127c3ec84bb0a6a 0x147c4f3421b8b7e 0x14d420d829b11a2)) (q (w 0x16fc24f87d90976 0x1d4439b82a30436 0x1f8a14dc01b03ee 0x4cc5148431893a) (w 0x14d41cc85830422 0x16fc24f87d90976 0x113c14e42118436 0x844468851f0ade))) (q (q (w 0x127c3ec84bb0a6a 0x1b0404b821b0b7e 0x1cdc151829b0ea2 0x1f4200dc01b03ee) (w 0x17c34741f7921e 0x4de09b82128423 0x86e36281110dcd 0x11aa14dc9210e59)) (q (w 0x4d4109429d879a 0x22c1f683aa8547 0x180c48382148117 0xb0430c861b1036) (w 0x235c0458278879b 0x20d410a408b8412 0x138213cc1f9055a 0x32c0ac43ed8852)))) (q (q (q (w 0x113e101894a82b3 0x28d2229c25110a9 0x16cc33044e18a5e 0xf862dc83e089c7) (w 0x161a27dc5c1145d 0x15444ea45178a7a 0x33612080cc8adf 0xa5a2c1c25d0e25)) (q (w 0x100c159429784ba 0x161e128886e8567 0x21ea2c8c50d14f1 0x14a41df459d84ae) (w 0x2ec29c841f044e 0x14d414b42998532 0x173e08f87d0852f 0x174e29685bd1469))) (q (q (w 0x1f72311c2610de1 0x16ec55046618936 0x46435246fb8036 0x24c43b04713823e) (w 0x1d5e13189b48e97 0xbcc240479d8a5a 0x211e1318a588f43 0x21b64e888558df6)) (q (w 0xe6442d883b0f1d 0x18c40608a229077 0x12ae1cc84ab09d2 0x21b4255883b0f45) (w 0x10ec00d876b110e 0x12ae42a86e30fee 0x2a04379836d0959 0xb5436944ad9142)))))) (q (q (q (q (q (w 0x21141d983b507e6 0x12b43f187fb0c7a 0xf142df883b0f46 0x1dac21d87150732) (w 0x12ac3ec801b110e 0x1d4437187f70206 0x1f821d9c86d10aa 0x1e1c455831b007e)) (q (w 0x16cc030839110b6 0x16721dac54d09c6 0x11cc354801f1046 0x1f8c379816d09a6) (w 0x1f641da87a30932 0x1dac2d987150b1a 0x10a437b43b5910e 0xed431a8a910506))) (q (q (w 0x1b8c1d9886d0b66 0x21541e287510036 0xed62f589f08767 0x278a239c04f0665) (w 0xecc42a876b0bd6 0x12ac42a88248957 0xe1c1bf80088957 0xb644e18168895b)) (q (w 0x138e2df82970fb2 0x278a274c855136d 0x1f342d9856b1146 0x21541d984ab09d2) (w 0x130406f878e8767 0x130643a80ea8957 0x280a14ec1270539 0x12bc14e8407088e)))) (q (q (q (w 0xa763e685b30f46 0x37e3c780df1411 0x12ae12e85830955 0x12be35a82a70d79) (w 0x1fdc00d83b514f9 0x6a1dac6fb0f9a 0x26dc1da84e98c46 0x163602980e88b07)) (q (w 0xed42c184e90f99 0x1cf404b86ae876b 0x15ac451858a89d3 0x1bec00d86e3076a) (w 0x1dac2f5858a8b07 0x1b8c2c187f7126a 0x29f22c1c01b0df6 0x160c2d987f70bd6))) (q (q (w 0x278c00d86fb076a 0xc14066401b8df6 0x23fc0b28196819b 0x14e430a82910ed2) (w 0x115c14e8824876b 0x215400d888710da 0x6c03e88868b07 0xfb43f1407d90aa)) (q (w 0x1f6437184991522 0x1b0420d8715140e 0x6c443886d012e 0x1fdc2b585830766) (w 0x11b203ec85500fa 0x1aa41e9801f09ea 0x1c543d786f302da 0x1aa21e9c5bf0836))))) (q (q (q (q (w 0x26c36982a90056 0xf4c3f184990fb2 0x1e8c20d87150e36 0xb0a04dc5bf0c7e) (w 0x1fdc21482ff0ad6 0x1b8c0818a910872 0x16fc04d876b03f2 0x1f431f87a3078a)) (q (w 0x6c43680970d82 0x1d4442a83b3011e 0x5f441f407d90aa 0x37a04dc07d0036) (w 0x1e8c03083b50956 0x114a06fc2970e2a 0x138c0b4876b0182 0x1f8c16c85bf0fee))) (q (q (w 0x21b404d80df0932 0x1f641e283ad011e 0x1f41d9801b052e 0x14e443680b710aa) (w 0xbca00dc85500fa 0x20f203ec327069e 0x3438a86450b76 0x1c7a04dc011000e)) (q (w 0x9c1de40b78692 0x37e23a88ba804f 0x6ca03ac36700e9 0x4c166410383aa) (w 0xbc41758347001e 0x1de41b0862e82d3 0x200a0eac3cf10a2 0x75442883cb03a2)))) (q (q (q (w 0x60e09a818283a3 0x142c523860f1159 0x7420eac42f055a 0x5a20e8c8051036) (w 0x249c17a42978742 0x17142f2809c8553 0xe744ff409d8482 0x1fac1ce83ca8587)) (q (w 0x44436442eb813a 0x28c0598662864f 0xb4416687928693 0x3c0048013068e) (w 0x11c4093840b0716 0xd862df841310be 0x7ea1b3c5ff09a1 0x14d4514402d805a))) (q (q (w 0xe7641a84a083f7 0x12821d9c52d125d 0x23bc35943b583f2 0x1c3a1e7c1f90192) (w 0x294a1e9c131155e 0x15043e843ed8882 0x1e0c28f85a28817 0x12ec468870910c6)) (q (w 0x14dc502826c8837 0xd1e1a382d084db 0x22b20ddc4470375 0xad4064880f0312) (w 0x7b60f681b28313 0xcba161c2c30139 0x5c04e432f80be 0x114e4bc80e88873))))))) (q (q (q (q (q (q (w 0x5b412885511431 0x11b62a1883c84a3 0x12ae39d82ad0e41 0x84a0c4c43b0311) (w 0x17c409e819f04fa 0x32c14081630be6 0x177446986e1046a 0x64209ec1f90c26)) (q (w 0x51452581e90912 0x97402e800700c6 0x154c43886d082c7 0x7a626a89a4833f) (w 0x9f6130891b0d59 0x272140c1110d85 0x172c31484a907f2 0x170435c409d8482))) (q (q (w 0x10ee2e087ce87f3 0x184c2ee8269026d 0xbb433f80ff02b6 0x7e404881071332) (w 0x178c41640ff8aca 0xf7c1b1834d0202 0x24f42cd8999122a 0x7940f3881b0cfe)) (q (w 0x85413c86010bba 0x16d43e8856501fe 0xfe421d85c10f92 0x9f40fc86710482) (w 0x3fc2e0872c81ff 0x29fc36d40ff84c6 0x1b9c2aa80ff0556 0x3fe07f82ad0556)))) (q (q (q (w 0x3fc35781110d9d 0x266207fc71304b6 0x206c33f893d08b2 0x1e92080c6010bba) (w 0x1f3c3d987db0ce6 0x56e1a584b8826f 0x5d2134c4990f55 0x9f6247848d0082)) (q (w 0xfe63a2801b0e8d 0x1dfa21dc4431405 0x125a254c9d70036 0x125e2a783d50a4a) (w 0x134626f831114ed 0x138e06e80db0599 0x1b5227ac5431349 0xa8a108c0f10422))) (q (q (w 0xb0c175428b8516 0x134c2cd86488547 0x21242cd42c38996 0xab409c821305d7) (w 0x98c329862b03f2 0x1594334828504b6 0x191c299862d0996 0x28d44b884e1091e)) (q (w 0x153c16985c10ee2 0x14de08c86c88a6b 0x89a29cc5c111a9 0x83c13d82890bd2) (w 0x15ae32087a88aab 0x15aa071c0e310f9 0x5e22c1c25b12e2 0x4c4249459d92b2))))) (q (q (q (q (w 0x153c18585a3825a 0x170451a45b38e06 0x172e08886ac8b8b 0x14bc2418a5d0bb1) (w 0xa1408084a08bc7 0x14cc112410183f2 0x6bc095812f0346 0x89629789f68347)) (q (w 0x18ac2f2c49b0c59 0x1284112870a8be3 0x1b2449b860d0c06 0x57416d8719050a) (w 0x19a432981f907a6 0x98c130825b0c56 0x340038011143a 0x1cfc29785f085b7))) (q (q (w 0x44003800d148a 0x17c429a870e8be3 0x4b436481190e0e 0x1c00882db0e3a) (w 0x5c2f942db801a 0x5fc0e5802f00f2 0xb0428588cd042a 0x1a2c30e86130bba)) (q (w 0xab40fc811d0586 0x1bd400680070022 0x1c1c38782850aca 0x4e4156842480f3) (w 0x151c12d82bc82ff 0x3400380110ca6 0x1c620d4c1af0352 0x16ec383862b0202)))) (q (q (q (w 0x442b089710b8e 0x18aa080c00d000e 0x4040d7c2630936 0x3400380110932) (w 0x68c00d86ec857b 0x4bc29982610452 0xb6c381812b001a 0x1c7415e81a8825f)) (q (w 0x1c006812f0cd2 0x6bc50e41a38022 0x44003800d0346 0x1c642e280788347) (w 0x44322809b0a62 0xf4c38e800d000e 0x4c438a8543091e 0x233203cc70f025a))) (q (q (w 0x1c64142856505d6 0x18ac09c80790036 0xc5c18e810104c6 0x123c15684cb09aa) (w 0x150c38e81a90926 0x4b40d1870f07a6 0x19a416d87030262 0x1c0068715025e)) (q (w 0x139451a40798022 0x11fc0968543091e 0x26e098852f0256 0x7e40ae86090e0d) (w 0x194c31585c10e3a 0x1684531855713ee 0xa1400680070022 0x4ac23f84bb0e32)))))) (q (q (q (q (q (w 0x4fa080c1310a5e 0x177c37089d902c2 0x19fc30e86130bba 0xab42b281f90afa) (w 0x4042a0871d0352 0x1c64142809b0caa 0x14bc23f84b30976 0x4c409580790e16)) (q (w 0x19a416d87030dea 0x1c0068715025e 0x12ec0fd400d8022 0x1b2408a866a80f3) (w 0x24c04c80008137 0x24c067410183f2 0x4be1b28318819f 0x4c6098812b1255))) (q (q (w 0x272a09fc4150779 0x14ec1e041a3882a 0x954299889a8353 0x7ee2a1863a835f) (w 0x61a15ec3270029 0x10fc47241878a62 0xb6e05983c08587 0x1882175c0d509b5)) (q (w 0xc244f64327816a 0x109640381b487a7 0x86428385091205 0x180c21242198bb6) (w 0x136e130899c884b 0x87413085311421 0xcc324421d89b6 0x12743d344db8746)))) (q (q (q (w 0x5343f384db04e2 0x1cec130821d12de 0x16bc31f82f4843b 0x9842ae851b12fa) (w 0x8740a381450a62 0x8763aa87b510ce 0xa7a0f4c31103d1 0xa7e0d081bd038e)) (q (w 0x9a10ec21d0fed 0x12f423e40278056 0x54c270829e89b7 0x104c013820f029e) (w 0x54e48787d10b7a 0x1f9a14fc9510edd 0x1df430589d90b8a 0xa1446686e70c02))) (q (q (w 0xa7c11781530ff2 0x4cc39d890f0fa2 0x284a0a9c7f70a62 0x1804362860b1066) (w 0xa143be88cd0222 0x1fe44a8876f03f2 0x4cc3738263153a 0xa7c08c87d0853f)) (q (w 0x8740a987f70dce 0xdac0b441538f6a 0xe7c4f783db07c6 0xdc41ea421d8a9e) (w 0x1b1214fc54f091a 0x10340044371881a 0x10443744507883a 0x1fc04281088a13))))) (q (q (q (q (w 0x3ee1f380fa810b 0x4321f3c04f0c91 0x119a085c10b0c0a 0x295229ac3830b82) (w 0xb9c16d45578a5e 0x171e20683be85b7 0xa0c36286430ff1 0x2bc09f45db850a)) (q (w 0x17c620a8468827f 0x11d42f7855f09e9 0x157e24e873889eb 0x3c41df80210f29) (w 0x8620a813f0066 0x222f7c5b91389 0x24f2183c791060e 0x17ce45387891196))) (q (q (w 0x17fe1c683850fdd 0x24e4302c60f0471 0x29fc52287550e8e 0xedc38f815d0d9a) (w 0x1d3429783770e7a 0x16243a9460989c2 0x170429783b70c12 0xcf420c80688b13)) (q (w 0x1b34363869280d3 0x1a4c2ff84708c13 0x172a2ffc7550b6e 0x1b343f785ff0832) (w 0x172e3aa8441088e 0x32443c88010e89 0x17cc3668687082a 0x172c1f98429127a)))) (q (q (q (w 0x3262308561114e 0x3243a9841307f1 0x17cc2b040c9878a 0x263c3f787530832) (w 0xf8c06487470886 0x172c21483f308c2 0x217c05b87428193 0x3242c4873f0b82)) (q (w 0x2de3a485c10c12 0x2aba064c1e10365 0x3221fcca350a22 0x9ac28185010392) (w 0xff4404845c8193 0x14ac1f781c488c3 0xfa429541c584ea 0x20603f808107b2))) (q (q (w 0xf9410e80870a55 0xe7c04083bf0782 0x20623a854f0a76 0x28e2043c54f03d1) (w 0x2020f4c169097a 0xb2418c4081800a 0x14ec17a421d93fa 0xf0605b875085eb)) (q (w 0x16521f2c553142d 0xda41b283e98bda 0x1be029806e86d3 0x287a1f7c9cd0661) (w 0xb5c484450180b6 0x162618a8a5a85af 0xeea2e5c0b31351 0x2ac03443bb8a62)))))))))) (q (q (q (q (q (w 0xc2c4f44069800a 0xca42ab45ed80c2 0x11d40c5818f0926 0xc2c1f7418b8a86) (w 0x344322418f847a 0x6fc081432981aa 0x98c464410384d6 0xc3c32743ef80ba)) (q (w 0x8fc2ea45578aa2 0x93a11fc203044e 0x15440b8812903c2 0x4c4cf831683c3) (w 0x11d4377836d0bab 0xea41d3800b0a7a 0x9ac11d82268be7 0xfc4009423b8406))) (q (q (w 0x11fc1ab82f304d7 0x22c4c6821f0906 0x1429e84750aa2 0x2241d383a30a42) (w 0x17cc24740898752 0x154404180890476 0x1752041c53d08ea 0x123c127836d01b6)) (q (w 0x9cc2ba800b0dde 0x11d410180830a56 0x9aa005c53d0aa2 0x29c4241847f06ae) (w 0x2a403f898d0442 0x15d4139800b047e 0x20c295827504de 0x14f410184750aa2)))) (q (q (q (w 0x724050822a8017 0x5c40d9814b08fe 0x4429e820308ea 0x88441c40838016) (w 0x1fc0f0824b0366 0x2c008853d0406 0x1fe2a884750106 0x52c23f81c90455)) (q (w 0x26240d940898a7a 0x2c041807f0112 0x80c23a85510022 0x6cc1d589908017) (w 0x29c425f83410456 0x53428b847f062e 0x5cc167853d0006 0x123c2468129025a))) (q (q (w 0x2c10184750aa2 0x29c42ab82cc8023 0x52c04484830052 0x2c29e820308ea) (w 0x1bbc12989548053 0x80c23a855102e6 0x139446a878c80ff 0x1fc166847d0107)) (q (w 0x44005853d08ea 0x2882008c00d089e 0x136c007407f8a7a 0x9cc29583a102d2) (w 0x122c18b803f049e 0x1fc0d9853d0406 0x4400684750ade 0xb32044c4d50aa2))))) (q (q (q (w 0x20a045c4831226 0x5cc0458083829a 0x14f400580890926 0x1544008800d08ea) (w 0x5cc04589cd08fa 0x14f423a80890926 0x1544008800d0016 0xb3c0a6808a8113)) (q (w 0x11d4247848d02e6 0x44006800b0a7a 0x139c19640a98aa2 0x145c17282cf08fa) (w 0x3405480890aae 0x2c29e84750022 0x22c4e689828023 0x14f423a80110016))) (q (w 0xc543274089801a 0x1354004408b8aa2 0x11f2054c2cd05de 0x18dc05484830106) (w 0x168c0b880290366 0x80c2a88493091a 0x22c044800b0a7a 0x41c4750022)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920250671667920900),(4,119860593524869),(5,1040457420286369939),(6,163),(7,119860593524871),(8,1040457422366761141),(9,119860593524883),(10,702641815212294172),(12,462799306899207946952516221462738133770261),(13,16979255381),(14,12349259909),(15,828759099802173573),(16,73752776990693435527897236),(17,125355601207437),(19,120960574595205),(20,69823915646394332278530210),(22,51178016225478991900676069276831260692),(25,12349243527),(28,13825794191),(29,1035941177416278159),(37,110514207334535),(43,7674750854955835465861),(52,123708816728197),(55,792713258540826757),(58,8228180198764080906376),(60,139103724937380),(61,38388006895679902000422967),(62,954878033323925636),(63,125909249466541),(64,69823915677937124003561619),(65,1040457421293019317),(66,846763051743076492),(67,127008962699471),(68,8523427203478751453318),(69,1040455773166428295),(70,66196437058138960729112723),(77,80274013601924),(78,2535563671855190644012429787316228),(82,8412530535465772695652),(91,16711581748),(95,954862087519248519),(97,172884213733421723996520405304915253436447),(99,633902377621581288099164848262),(100,9445669819477828960418),(102,255041944849045824154621853700),(103,14647097636781151133702),(111,1040457422299799716),(113,5050929131863824086133699901571169),(121,8080475631340185878675),(122,7748194942240954539450896461873196),(123,1491011),(124,38387195238940657773371433),(125,121508518387858),(127,1157563659410940060),(128,51509329334361160360861263422269071366),(129,105016045478050),(130,1071983718800367782),(133,76170444013856571673182348),(137,10470162529),(139,1121523313090568342),(142,4686035998005652791334),(145,15089819494550180372486),(146,1945624866401779772),(147,140752589652175),(151,1035942826683719814),(152,134155788198051),(155,76167344708611022822998088),(158,589386673847065438610858651662851745628200),(159,123709353918621),(161,3800421137435417001991),(167,810742502202318980),(168,1026915284316102788),(169,139649050722388),(170,1026919682631049348),(172,26297162171439285639913479),(173,1639370194458026028),(175,421967749342159458715783104809592705564676),(177,815244451823886469),(183,1040455773166313607),(186,819750800968704134),(187,1531274456680013892),(188,1035923583082487942),(189,1035927981732978822),(191,38387195256940211869229097),(193,89462466222551896017911816),(195,623997043697225916068012851396),(196,69824827285535),(197,75264155698207547941265545),(198,114362699792529),(199,8523364146485690171526),(207,1121514518004293782),(209,1013428127954018461),(211,38388006882169101574660118),(212,1031441426750668948),(213,138551150149807),(214,309521885785499995704404811836),(215,1148554809278128309),(216,1035941177416278183),(217,102266259734690),(218,114859316620739711664037924),(220,15385147558008279416877),(221,1148557008704381135),(224,140753461969069),(226,628949711360505988119847649435),(230,14094753694022032130095),(231,1711436585126035509),(232,8376949633909195151592244694401028),(234,4685909891718528278550),(239,75264155684704446714396840),(244,73752998423698609201070285),(246,837766849014022289),(251,17047486590),(253,136904701550761),(254,1031441426616492168),(255,1396149973305188390),(256,139104932520105),(262,4686035992509906731039),(264,828743700128710672),(268,37782326446705681499455508),(269,17046929534),(270,631423777459952433327421112520),(273,846777897163456660),(274,17114800357),(278,77075810226509984157679766),(280,995412079304810661),(281,32947139744644019507281964),(283,136904567349431),(284,11437553330685045162015),(286,127008023060627),(288,67),(290,855785096552431766),(294,1720444885033271358),(296,1040435979809628329),(308,1026937270185918537),(310,9445872513349314060436),(312,1031441426750709908),(315,1720444884832075831),(316,4685743240939995267092),(318,74357719596934550942761128),(319,1711436585125765173),(320,138548935098399),(325,11363757328498919055401),(329,1144039658133987369),(331,1031441426817859781),(332,1139527816062607517),(333,15033761832),(334,1148557009844174920),(335,8523413693781193121990),(337,6936816843473492701227592122941444),(338,1819512527802261548),(339,38387195238940657974698025),(340,68916446482412814499717262),(343,8486466154740724072582),(345,4612068857384486019092),(349,124826276812127629019258942),(350,85771705958532),(351,4686035998007800537158),(353,9076811514592211124359),(354,262470492295739760873408970758),(355,108314244481157),(356,1108007568822427783),(357,224307217989731),(358,887298196832829572),(359,896305396087570564),(360,950348591616016516),(361,124804368744580),(363,12544222866021097775177),(365,1098995421161267333),(367,67703388065141287540940853),(369,1031448024156020871),(373,1148518522441506951),(374,38388006873147058443141158),(378,9039863975001919627396),(379,1026937276696404100),(380,8412670174545501552772),(382,614056042328513177039824937013),(387,8043748802220925706402),(393,122060220784775),(396,1035941177416278150),(397,1035945575865442438),(401,309516143240291881925116239932),(403,959370087072440498),(404,954863736451006548),(407,936859236700815505),(411,4612068869479382556701),(413,923326993851793540),(415,932334193106534532),(417,309521886043794948981476966473),(418,986377388634980484),(419,65894242622850078675615876),(420,1008923424519667808),(431,4340750129734131392958632408031262),(432,16980386005),(435,33551602663459632861003820),(436,9445881505704490705103),(440,9371941405372919562268),(443,140754200461495),(446,14610186140833836236816),(455,923334691171475592),(462,30527664611779644701933609),(472,38388006895682650913603639),(473,16980582631),(474,11363649245956488470569),(475,17181909161),(477,1121517267790217412),(478,120960574849172),(480,1474612),(481,1153060607123431581),(486,38386863039906499495591956),(487,3468379737511575330847),(489,69823878752919930499858633),(491,122060220711095),(494,1013428127551529110),(496,140202833797265),(498,122060220809399),(499,9371851293243097514110),(500,77380661366792630587482310),(501,140752589643931),(502,9445881521098727366875),(503,136900540416145),(504,1108012517094449353),(508,140754603155687),(515,1139547060267884750),(517,1121532111934701664),(519,74357461319977530706722978),(523,250093207855174734044971270217),(525,77380587629368027217887400),(528,569503196165815055808589086760),(530,15385147558008749203492),(536,136354877481001),(537,139652338819167),(538,1400666216913584157),(540,3099219652963989602310),(541,1153045214095073481),(550,1008928926910300366),(551,125906363785349),(553,9076838540033903460487),(560,37783433305411993446514748),(566,140754200355029),(569,114362699792519),(576,129757741613220),(578,130857387319462),(580,6494042135699504857224),(584,140204444524728),(586,1026937826452086931),(587,8781690632659889864870),(592,11363649245956354228265),(595,227056332455986),(596,9335034403677772824780),(597,1144014372185038888),(598,1013429776953188485),(599,569512870118211819394541477929),(600,792375319181330021054232731685),(604,1639370194458083372),(608,1116993873194958982),(609,9335174033409303806120),(611,1117016417478754461),(612,1135037413527748780),(615,314470321470415540720478142508),(616,1148544913740849359),(624,140754200355045),(625,7932987261437885997188),(628,6715425576530815139861),(634,9187550532427632853094),(637,136904298971337),(640,950370033166598281),(642,114860497212360430753185852),(643,995412629462950021),(644,140752589594829),(645,1396185707164639254),(666,1121520017173348559),(667,80273342496865),(668,136904298651829),(682,73751264213560902250299453),(683,1040455772226904199),(684,126459138809897),(685,1153058410315284661),(687,1134999473396441161),(688,17181909176),(691,115465033918169381509677135),(692,1720444882952609847),(693,15034122324),(694,9408969982265559056532),(697,69823878703367138647023751),(699,1144045712428294318),(701,1139536614907093149),(705,136903426236500),(707,631407152995754114171500994708),(708,1040449725516660871),(709,16644276255),(710,82473305383045),(711,138548129792031),(712,74659618924862195027583140),(713,11363649242107258052628),(714,1148536116574019782),(718,1035929081043288231),(720,16711983287),(723,1144032512986611838),(724,1153061707440578750),(725,14093884498192089202719),(726,1148555359436914878),(727,1098995421161300116),(729,127007083225174),(738,136905574113505),(739,9002997513400737833108),(740,1769950938648330244),(741,1098995421160743045),(742,4612100396326377136148),(743,139653010145309),(744,1823994134176776196),(745,139104932913377),(747,15385147558010427047996),(748,1121526064957112516),(749,9371905371622259269685),(750,3547445),(751,1396185707164639270),(753,75264081897717705106325636),(754,8412372896833289904169),(755,15385147574503101579341),(756,81919253839900),(757,139100503318685),(758,69823878766432928002285700),(759,1148544913673683120),(760,1013431976244936861),(763,14942340130748496445506),(764,101167217647749),(765,118209849499795),(766,981897982156128310),(769,3416373),(770,14130777965446639697951),(773,3383607),(775,3137847),(777,3547447),(779,981897982156013608),(782,3547457),(783,32946918275626545650696196),(787,274854729019115366590001463342),(789,756685010740740136),(793,9002839869819446468756),(795,74357940935341591244529842),(797,136905708183721),(800,14227873876),(801,139102516822173),(802,954843394345042004),(803,1134987379439861884),(804,1143994578694602878),(805,1121526065091354820),(808,963850593599782998),(809,819735405523927094),(810,1035908187637710950),(811,1148518522441482390),(815,1441185969176182829),(816,1144039658134233129),(817,1008886589873487968),(818,1819512527466668073),(819,1860053722890649650),(822,127008694149255),(823,954810955395948567),(824,138548934582325),(827,1391682107537244198),(828,604183655359403487494155714708),(832,139102651064477),(833,136354073264332),(836,1040455223679312073),(840,125909182521477),(843,1153045214430625887),(844,887309742778802308),(851,140204444541112),(852,136351724003460),(856,140754200477877),(863,1107989974287311011),(867,140752589668497),(868,80273342496798),(872,16712106167),(880,1396163717401862163),(888,140204713124024),(892,120960709206197),(894,140202833838287),(895,1153045213625245893),(896,1121527164602957921),(898,1153060608197230779),(902,851279847053607069),(904,1153052361860325581),(905,1278049),(907,136903493329060),(914,12349145111),(922,9445868003702574022860),(927,16711950505),(928,105015844151461),(933,15033876534),(935,1148522920622260386),(939,136905574113449),(940,1148556458747240655),(952,16980582615),(953,16711950519),(954,77075810226508334890238102),(955,64382089111547529435299997),(960,1396163716932083743),(962,7416415365433624952964),(966,136349240836228),(974,139104932913321),(976,71335072920924164893999236),(990,75264155698215245596508328),(997,9298172442926567202940),(1003,4685909891720541560854),(1013,1992383480595245744132),(1014,208924121587772),(1017,1135026966690889852),(1021,12618036868861838114889),(1022,12618036870511105556559),(1023,4686035992510107934751),(1027,3416445),(1029,1148544913002610895),(1030,8117549285463402102917),(1032,1035947774888738918),(1033,1121512867863625780),(1034,11437373172956055117855),(1035,12544348973408069525524),(1036,1148539965200285846),(1037,3383679),(1038,15435874401),(1039,4686035995259021262879),(1040,1121499673456427156),(1043,9002970490153102114949),(1044,959382182841196677),(1045,1067469668241670228),(1047,120960574963893),(1048,140752589668559),(1051,1153045214564942025),(1054,140754200477909),(1056,3121461),(1057,2548021),(1058,3416405),(1059,16980582569),(1061,1040449725517078678),(1062,1139547611433017528),(1063,3449173),(1065,12415565864),(1067,125908377215123),(1068,1112492474403037332),(1070,990909029768831124),(1071,140752589652169),(1072,136905640345652),(1074,77380587633858429953278036),(1075,1143996227424780340),(1076,1157562007659970644),(1077,140754200223925),(1081,9187446933140509212807),(1082,136349979156614),(1083,77380661429847974045417676),(1084,3449175),(1087,1391681012522254396),(1088,101708449873960),(1089,1121517267924459677),(1090,100066027905078),(1093,1148554806525984798),(1094,959379434061930644),(1095,1098979476296196244),(1096,3514709),(1097,1121523315238166697),(1099,968375087236456583),(1100,11275567144),(1102,140752589553757),(1103,8781690611767021191318),(1106,140754200223957),(1107,136901613240372),(1108,11438125309280345579573),(1111,1396185707164614694),(1112,16711868597),(1113,110510986133649),(1114,14362091606),(1115,101166412439685),(1116,936859236700815493),(1118,16712122549),(1120,1724930340168548422),(1121,101166412365969),(1122,38387896201690914952200230),(1123,1121496924677243028),(1126,1387141674270367780),(1127,562996686222671901),(1132,3121495),(1133,3514711),(1134,2031633),(1135,92369446043679),(1137,4686035991410394767380),(1139,140754200477925),(1140,1387177408264028180),(1141,1540282755446382662),(1142,136903627808952),(1144,1008892638194090080),(1145,833265998501306502),(1146,1148555905367113890),(1148,12544240884268099321929),(1149,3121493),(1152,1107986125795221654),(1154,756674562762661928),(1157,119687567288493311217205314),(1158,116558702321748),(1159,17046683745),(1160,1098995421160382485),(1163,9482747984896851370134),(1164,7674638263315883761806),(1166,139648446742625),(1167,16912449633),(1168,11275083816),(1169,13422567496),(1170,136905708183736),(1172,139104932913336),(1174,16980582646),(1176,12214607926),(1177,118209647952019),(1178,572004987136565279),(1179,1396146124611698719),(1180,1720444885033213983),(1181,1098996520874180756),(1182,1720444885033271351),(1183,14093884498192760496183),(1184,309517654545131344502293340220),(1185,16711999669),(1186,136905708314808),(1187,15033663584),(1188,140753461944496),(1190,17047216301),(1191,1108009218089869510),(1192,16711852215),(1193,16644177951),(1195,1387155418031472669),(1196,12349399175),(1197,42372976196676532995588376372647837832),(1199,140752589611215),(1200,1153045213625295005),(1201,1153045214564933789),(1202,1153045214363574429),(1203,609136019573626447386241278120),(1204,110513267908741),(1205,1720497666020860029),(1206,1144052858179518559),(1208,16711950520),(1209,1139511872942538909),(1210,1148554259522642124),(1211,8523251547150365376687),(1212,1108012517093875847),(1213,1153060609606852796),(1214,117112082825397),(1215,16912711804),(1216,1022418282630906004),(1217,118211795779765),(1218,8523224525002509566087),(1219,628947897897719350262158770324),(1221,120960574890117),(1225,4686035992510107738141),(1226,1013406682913538184),(1227,4686035992509906411542),(1228,1711437685778513980),(1229,9408956494009484419229),(1232,140752589652063),(1233,12544348966810663952413),(1237,135803981725829),(1238,564567155771016743521914953876),(1239,77380661402821425928437922),(1240,767600205018338591858888204310),(1241,1135007169977704471),(1242,136905574113464),(1243,2031713),(1244,9408956492909435797708),(1245,139104933036257),(1246,9003002017000365400221),(1247,1144034165945630846),(1248,208915598762076),(1251,9076766459352336187558),(1252,1071983720075550921),(1255,12349235336),(1256,2031840),(1257,269902968788186869195566759980),(1261,136354073288905),(1262,73752887671172173986431108),(1263,609136019573626447386241253544),(1264,117110337503365),(1265,2031772),(1266,9297978721614351212598),(1268,8412670171246765342852),(1269,114362699792517),(1270,8412670175095459225798),(1271,8523395679379461947524),(1272,16644276321),(1273,140752589652113),(1275,17114800372),(1276,1098999269652856979),(1277,2031645),(1280,119859250946199),(1286,1139534415078654100),(1290,125907840303268),(1293,1153051262080065712),(1294,17114800312),(1298,118209849516168),(1299,31133566520768538924982345),(1300,1099008066954502308),(1301,123709488226439),(1302,15301640289),(1303,140752589668553),(1304,7342533810797765787782),(1305,1387141674270367764),(1306,140754200461543),(1307,1098999269653364869),(1308,1099008066954502340),(1309,129757741613093),(1310,136904298971356),(1311,1153061706299728048),(1312,959367887847833764),(1313,73751743860435318383739014),(1314,136905574064343),(1316,110510986133639),(1317,6789217066326187851933),(1318,990909029500035205),(1321,1153061709118496990),(1323,1108007568822427798),(1327,9408852908469007302810),(1328,1139534415078768788),(1330,1108003719927685270),(1331,123708548612232),(1333,604183958513321708272353575044),(1334,8523251547150365376678),(1335,108314244595845),(1337,175934679687228),(1338,12349243415),(1341,1720444885033271343),(1342,1116992771669549141),(1343,140204444647649),(1345,1179745),(1346,71946493676245762537683182017566621702),(1347,15385147560759206117436),(1348,67704531934416691828244502),(1349,16913268860),(1350,69520023849408354581545094),(1351,28412966877252667945951263),(1352,3468379745757912539167),(1354,1540340480276619286),(1355,17181909175),(1356,1013406682913554568),(1357,1139534415213011125),(1359,9002961468658854166676),(1360,17181909173),(1362,16711950517),(1364,14093884498193632993367),(1366,136904701550776),(1367,140204444541154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752633,get4 s2752633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbbc0048637081d 0xa4167814d0906 0x2c29e82030aa2 0xc4423a808b0112) (w 0x29aa005c0110106 0x2c003812b0262 0x22c04480830616 0x1e29e84750022)) (q (w 0x261a005c0d51309 0x4610186330eea 0xa6394801b0e55 0x1a74041c1150db5) (w 0xaca045c1130113 0x1b8a054c8cf012e 0x6c3df411392a6 0x8243a041298f62))) (q (q (w 0xb3c16683308257 0xb841c48334825b 0x28e411880788263 0x170427040798976) (w 0xb040db857c8297 0x10fc2374169850e 0x5ce298837682e3 0xfe20dbc48709e9)) (q (w 0x16f413641c98b6a 0x67e06c819e83c3 0x6a210fc3a50585 0x112c1b441a9873e) (w 0x8c6297841a8443 0x32211dc311053d 0x112c1f440c98206 0x2a614680a88207)))) (q (q (q (w 0xf4a11fc4a506cd 0x223c008424f8672 0x40612081008023 0x1dc03881d700d9) (w 0x10942598a3a83af 0x201c16a83af039e 0x74c13e426b850a 0xfb2136c4fd091e)) (q (w 0x3ca137c5b90ae2 0x1d3c4d740f38416 0x1db40c486e484e7 0x342a6827284eb) (w 0x23d40e9848e84e7 0xdd20e9c5490a3e 0x17044f9427d8706 0xa36262835c850f))) (q (q (w 0xa7e06980d70cc5 0x27e2159caa50e85 0x1f413640a7814e 0x153c246814d028e) (w 0x14f451c8a2908ea 0x9b612f89b480fb 0x8fa161c2b10799 0x21842ad423f84ce)) (q (w 0x105414040b7816e 0xd3c09f828084cf 0xefc057828085c3 0x14c409387f30742) (w 0x1b9413382e10dca 0x1fcc4b1897e84cf 0x11ac23783510442 0x11ba110c4450b6e))))) (q (q (q (q (w 0x1ce2170c46b06a2 0xbe418d42f38e7e 0x99c2088470862b 0xaac05b8a8f0f66) (w 0x111c22086e50fe6 0xaae21485410b6e 0x1eca18bc5310b89 0x157c3f28317126a)) (q (w 0xc5e179817d0dca 0x9da155c2ab0ff2 0x11aa13bc48f0996 0x183442288f907e6) (w 0xc5c3fc85b70556 0x1e0437242ab8732 0x1fe42db8541016e 0x1f92155c2ab062e))) (q (q (w 0xaac3ed84e1093a 0xc5c3fc85b705e6 0x110420887f28557 0x99c2378471088e) (w 0x11c420c86c284cf 0x1e9430187cb12ae 0x7e43c082ab0c1a 0x150405b825b0eda)) (q (w 0x11043f982210f82 0x2de3d98561088e 0x258c350811b0d85 0xaac3d287cb0726) (w 0x158412d876d08de 0x1b92110c2210f82 0x2de1d68221016e 0x2de05b82670f65)))) (q (q (q (w 0x88612d83170ed9 0xe44199805f0b1d 0x25b41cc83d105f6 0x236c11087a51366) (w 0x1d4c3e088150c22 0x2dc3fc82b504c2 0x158412d876d0dca 0x4dc072827084cf)) (q (w 0x126c3d987a50fb6 0x11b43f2883d0a36 0x1f0411082670f66 0x2dc3fc82f308ae) (w 0x88645281378ac2 0x110c3f984190501 0x4dc372846f02e2 0xe342c7417188e2))) (q (q (w 0x49c235843f0fe6 0x99e0b881370dca 0x30436184350469 0x8d60fc8a5712ca) (w 0x8d43f983850b1d 0x5c4133845f06a2 0x4dc2a282210f66 0x9843b68753056a)) (q (w 0x1fe4372856104b6 0x27b205bc5c1016e 0x299a09bc32d06aa 0xbc40d441718dfe) (w 0x184c30e84b08353 0x2a2c05b87f48443 0x99e12a855c846b 0xa0606b80d30c8d)))))) (q (q (q (q (q (w 0xaae1d08405105d 0x27ac0cc84ef1391 0xc2c54642b5951a 0x144c54f42b5856a) (w 0xc5e2dc883685e7 0x1cd20f6c1f303d9 0x14bc522435786da 0xc3402f8a3086bb)) (q (w 0xce41a08422861b 0x5de1fe817686cf 0xda6188844307ad 0xdb60be822f1101) (w 0xea055c0ab0b19 0x111c418403b86de 0xdd623a807e86df 0x144c28d82530021))) (q (q (w 0x177411088cc870b 0xe2622589b88443 0xf021d2c0d70b11 0x94c52043a98ada) (w 0x2e441343ab8406 0x5e00b82a28173 0x2172151c34b0c3d 0xebe05a834b8822)) (q (w 0xf3629f8a431275 0x27aa1acc3590991 0x68426443d18616 0x138c167832c87a7) (w 0x20da06dc0dd01b6 0x17043a540dd887e 0x1e411843d789c2 0x16841eb40798a5e)))) (q (q (q (w 0xbbe177800887af 0x1eda1f4c0b70f9d 0xe344b043ed8036 0x860578020871b) (w 0xfe606089970db9 0x42215cc2b912ed 0xe54044440f81f6 0x273c09644118f32)) (q (w 0xcd402f8707058e 0x20c2ab869d00be 0x1e6412d89b50a22 0x1f12041c7610822) (w 0x20e04183d7093e 0x18ec2c183991511 0x224c08b87b70182 0x1f4410083e90a86))) (q (q (w 0x20c39682590d4e 0x21044cc40838ec2 0xf0427482850b26 0xf5c3b18a350a66) (w 0x20f43ae86af0806 0x5c208bc5430b82 0x127c3ad41718722 0x9663b980828403)) (q (w 0x177433f889d1331 0x17f2163c2850722 0x45c23884090832 0x20f41eb8391049e) (w 0x1cfc39085430b82 0xecc05b81c90ede 0x1c84100808304b2 0x20c12c87630e7e))))) (q (q (q (q (w 0x10bc20b408387ae 0x24c404140b78732 0x8061e984fc822f 0x45a127c1210d29) (w 0x141c51b4259952e 0x14941f8850687a7 0x15fa05cc0b9149a 0x9345548a7b047e)) (q (w 0x18c4448881b0cfa 0xde41a188f9096e 0x159421780b70732 0x38c0cf40b787fa) (w 0x20c2a186d101b2 0x20a071c11704b6 0x20a071c0e3116a 0x16ec11a423f9246))) (q (q (w 0x254408b434384b2 0x2643f581d086f3 0x15fc2e683010cea 0xde42c183fd057e) (w 0x10bc08b84870482 0x20c08c856501c6 0x46436a8343050a 0x29400841d18106)) (q (w 0x2dc08f86bb07f2 0x2ab400585830732 0x20c07183d7090e 0x45c12a82030686) (w 0x150c0e883c10a66 0x1b4408b40a5847e 0x36e06d884a816f 0x19d440d8aa90db1)))) (q (q (q (w 0x46414283fd0afe 0x132c29983c10aca 0x3406d85310b06 0x20c288870109d6) (w 0x29405b851304b2 0x9642dd8235022e 0xbec08c835e81b7 0x36c1e889eb046a)) (q (w 0x16ec08b84870b06 0x14cc1e08531014a 0x2dc288870109d6 0x99a052c2590106) (w 0x243c04140b78a66 0x20e12c85b5014a 0x243c052c73f0fa1 0x38e275833281b7))) (q (q (w 0x22a208bc1f911d1 0x1f720e8c6010c16 0x7e439d84a10296 0x1f0c14281d10106) (w 0x243c3e880830782 0x6c11a80db1286 0x127c3d340db8f86 0x8fe272847e8297)) (q (w 0x138414282130266 0x11d4297808303f2 0x9560a587dd036e 0x192c14282d50a09) (w 0xff40db84e109ca 0x1f7406d835d0fa2 0x19fc30388910296 0x1e20a5c2550bba))))))) (q (q (q (q (q (q (w 0x1fe414983ad0b76 0x1e63d3817d0296 0x23c09088c30d45 0x1fe414283fd0b9a) (w 0x1e439d82631252 0x1e603c873b014a 0x36a052c53304d9 0x1e603c83c11162)) (q (w 0x15cc288818f0569 0x98c3ab80610bda 0x2941d68083045e 0x169a0a5c0db00f2) (w 0x144451a846313d6 0x77c29283d51096 0x150c041822f0296 0x7dc06d80790616))) (q (q (w 0x1ef40c580e28297 0x52c0db88e7128a 0x150c06d80790616 0x1ed203cc083045e) (w 0x36e2a180790c76 0x8f410981d10f85 0xf040fc81390bb6 0x36c45e83a30e76)) (q (w 0x150c0a980df0fba 0x36e04180790f6a 0xcd2025c30f0095 0x12c09682e7072a) (w 0x36c03c87b50e3a 0x26fc2e783708097 0x1f4206fc4650702 0x171402586a30242)))) (q (q (q (w 0x12e03c87b50a62 0x262c292897905a1 0x37a071c5430776 0x1c7419580e306a2) (w 0x12c03c87b508da 0x16c32440df81b6 0x36c025832d061e 0xb9c1f340df81be)) (q (w 0x1ed406d804b01be 0x11c168404b80f2 0x1cea06dc0e90156 0x9841e040df8c76) (w 0x11d411f81b681c7 0x1e43da853102a6 0x52c14980de8297 0x1e9c2988543146a))) (q (q (w 0x12e03c87b50096 0x277203ccaa10781 0x72c09e40df87a6 0x206c13b413d8582) (w 0x2664176867502ae 0x48434d414b8aca 0x1ea408e815707de 0x150c31d80830b82)) (q (w 0x15aa0c5c2630ac2 0x62c02583b70b6e 0xf020c5c5430c76 0x15aa0c5c18b014a) (w 0x62c0fd87b3109a 0x1b6a0c5c2630a86 0x98c353804b0ffe 0x62c041873f0f6e))))) (q (q (q (q (w 0x63c3ce83e8831f 0x52c353804a831f 0x7e42888543050a 0xff404180a50782) (w 0x98c4da852d046a 0x4020c7c18f0316 0x6440b402f805e 0x1a1414288450fae)) (q (w 0x8bc07b893f0762 0x142a00cc3fd0732 0x10a4060859f0c1e 0x40615683d507b6) (w 0x19fc309802f0a15 0xab408e81191332 0x2abc025402f850a 0xf620dbc7570a22))) (q (q (w 0x1ae421488b7053e 0x55c4678565118a 0x150c380848f07d2 0x14b4289851103f2) (w 0x6dc15682630eae 0x23422841578106 0x84c10b8671011e 0x10a42cf868b0bba)) (q (w 0x4cc16780d313de 0x4042458193003e 0x17040ab84cb09da 0x8ec0db8597055a) (w 0x144c28a852d02de 0x98c3ab85610a22 0x150c05283c103f2 0x340c7818b0106)))) (q (q (q (w 0x2361f687a8803f 0x72404182ad0095 0x40635883c0814b 0x66c0f2839d0971) (w 0xd8c2fb86270cb6 0x24f42cd83df069a 0x1a2c4cc81338afa 0xf040fc82210cfe)) (q (w 0x3dc2a18487117a 0x1cb43e480a5045e 0x12c2b28083003e 0x22f41e041578392) (w 0x150c0ab828502df 0x55c1d983e882af 0x26643f6813282af 0x1594110867f0d16))) (q (q (w 0xa140fc822f01ee 0x62e0e4804a8267 0x2942e983e90266 0x63e0ab84870106) (w 0x1cac36586130f01 0x185c49e843f0d16 0x49c235838b0852 0x14440a583f308e2)) (q (w 0x17040e485c50096 0x150c0fc8285031e 0x55c2e983e90106 0x52e2a1816f003e) (w 0x171a0abc3cd0781 0xab4099418f8742 0x6de41083c08337 0x72e29782611369)))))) (q (q (q (q (q (w 0x77e08c81330d95 0x12c15681cb0782 0x20c2438475155e 0x28b42bc814b003e) (w 0x4640a541cb8296 0x187409e41fb8db2 0x474099868b0e66 0x15e411780f7127e)) (q (w 0x20c243818b050a 0x7ec0e5814b003e 0x6436b40f7814a 0x98455686a70096) (w 0x7ec04180f70782 0x3de0a58119023e 0x3da099c5790335 0x77c02540f79162))) (q (q (w 0x121c07b83c10392 0x52c2bc8083003e 0x247c0a5401f814a 0x27aa00fc3b3003e) (w 0x241a3404b895a 0x2960c486da8107 0xf02041c00f0105 0x41c10a40f784be)) (q (w 0x41e14481f91332 0x7640d084c91435 0xe444f687350aee 0x29e20a80a6827b) (w 0x52e3968a7f0e75 0x10820c5c545129d 0x1c820cdc1f9003e 0x66e2e0819b152e)))) (q (q (q (w 0x66e0cd885312e1 0x185a0e4c2e7055d 0x11c42358387087e 0x2bc44641cb8876) (w 0x12e344804a83b3 0x77e398801f0e6d 0xf020fdc41511bd 0x46439641a38346)) (q (w 0x2ee05d83c0842f 0x14d211dc5b70d61 0x2b41e0423f8886 0x95614285cc815b) (w 0x8761a084490439 0x7a2103c2070781 0xa541e041e98a76 0x5060a083c084b3))) (q (q (w 0xf02114c2290781 0x2d41e04227844e 0x8ae11583c0816b 0xf02111c2230781) (w 0x2c41e040a18142 0x2f605e83c08163 0xf0212fc5330781 0x14f41e042618a7e)) (q (w 0x97612e83c084cf 0xf020a2c1450781 0x80c1e0425384a6 0x81610283c08407) (w 0xf02136c28f0781 0x51c1e042778522 0x5360a683c0828f 0x53a132c20f04c9))))) (q (q (q (q (w 0x83c0aa414f841e 0xa3e41783c082ab 0xf02148c70d0781 0x25f41e04295918e) (w 0xb564c183c0856b 0xf0217dc6330781 0x8b41e04301930e 0xc3e4c083c0845b)) (q (w 0xf02195c4950781 0x1ddc1e043439052 0xd364d683c0868f 0xf021a8c9330781) (w 0x2a6c1e0435f90d6 0xdc652083c086c7 0x6aa1bcc6790781 0x1be41e041ab841e))) (q (q (w 0xe762bd83c0870f 0xf021d9c7170781 0x17e41e043b78bf6 0xf0e1e183c08777) (w 0xf0205fc20f017d 0x113c1e043cd9202 0xf4e2f583c087a3 0xf021eac6570781)) (q (w 0x21641e043d78b0e 0xf7e52583c087b3 0xf021f3c5910781 0xa641e043ed92e6) (w 0xfbe10784c28533 0xf02128c2510781 0x15541e0416382c6 0x104610785e287f3)))) (q (q (q (w 0xf0220bc5390781 0xc9c1e0441b9162 0x42e107810a864f 0xf02107c2eb0781) (w 0x441e041af835e 0x1fe03f83c08023 0xf02003c0070781 0x1f41e042ab8556)) (q (w 0xbae17983c080fb 0xf02179c3ab0781 0xe141e040b7816e 0xeae1d783c0870b) (w 0xf021bac3750781 0x8ec1e043af937a 0x1ec400f87ac8477 0x108653e87f68783))) (q (q (w 0x12f4281834f0901 0x10d61eb82508847 0x8ae102826d0455 0xb32136c445145d) (w 0x38c4b842cd801a 0xfbe1f789ba8877 0xfbc224c49b0f55 0x10ec3d8873f0e52)) (q (w 0x974111444b8f62 0x6c11a425d8162 0x11462e0835e889f 0x115e286851d0451) (w 0x49a207c40f0219 0x109e19c8341084e 0x101e4af840708e1 0x29fa08ec15d0239)))))))) (q (q (q (q (q (q (q (w 0x115c080445f8a5e 0x126c395446381c6 0x1cfc3dc801f0f76 0x151c05b44658f7e) (w 0x14bc53f87c2816f 0x23141f989a088db 0x11b4156856505da 0x7e41f787c1050a)) (q (w 0x1d7c0ae856101c6 0x14bc00f87bb06ee 0x1efc23285c10e56 0x9521bbc7bf0e7e) (w 0x1eda017c3fd005e 0x2a1a1bbc377116a 0xff412a828504d6 0x4062da810084d7))) (q (q (w 0x3aa1f7c0ad01e1 0x2bc1384465815a 0x11b640f86e284e3 0x215c006850103f9) (w 0xd4c1b2808283fb 0xb9429d847d0662 0x3428083a10a4a 0xb3a0fec1fd10ae)) (q (w 0xb3e19a832d009e 0xe541c882710115 0x215c29d82db059e 0x22e17281fd001a) (w 0x20e1d183a10105 0x13f20fec74f0b49 0xe442f8427189ba 0xb6e2dc85a8859f)))) (q (q (q (w 0x1cb2172c0d714c9 0x1cdc2988921148a 0x7ec51e8736865b 0x190a0fdc29b0d96) (w 0x1cb2198c92d0a36 0xcc4355811f06c2 0x41c00b43318e6e 0x21e440a8a330426)) (q (w 0x58430985dd100e 0x231434586850d0e 0x1cec2558565049a 0x10a4196872b075a) (w 0xa1400f873103f6 0x7e419887390e6e 0x5cc03c8a7f0e42 0x1cdc490872d0a62))) (q (q (w 0x184c3708a84802f 0x24f4462868b02c2 0x1c84255828503f2 0x1cb42e08016820f) (w 0x8c200bc7371242 0x41c07141fb8b76 0xd744b886d10e56 0x1ce449085650e5a)) (q (w 0x11dc391852f03f6 0xa6a083c7370b2e 0x66c39b41fb86ba 0x1c9c0cdc0170e52) (w 0x1cb422f87368427 0x41c39d82319242 0x87c18c410783be 0x1cda0c5c5450316))))) (q (q (q (q (w 0x241439d41fb83f6 0x41c0fd872b0462 0x7ee4c9844e820f 0x62e00f83410315) (w 0x66c395835d0e6d 0x113a0cdc29b0e4e 0x58454240198032 0x28cc176867f0126)) (q (w 0xa140fc82c71332 0x151c39084ab10a6 0x52c4b885c111ce 0x7c297873114fe) (w 0x1ca4391844f0e6e 0x41c1f98477002e 0x52e490872d0336 0x41c20c84090c2d))) (q (q (w 0x22e210fc9210e5a 0xf74069862b05d2 0x102410f830706fe 0x1cac17188990832) (w 0x66c490872d0296 0x4da083c6eb020e 0x102430b830706fe 0x41c00b86eb0832)) (q (w 0x72c2e08736826f 0x4de3658217026e 0x73c543847b0849 0x52e40383fd050a) (w 0x40e18384d90205 0x41c397849903bd 0x4f209bc1370e4e 0x66e00f85c10eb2)))) (q (q (q (w 0x4f40e5c44108cd 0x4f61c8833d0812 0x41c00b819b0c2d 0x66c20c885e8337) (w 0x7c0148107027a 0x4dc00b87370b82 0x4dc109872a802f 0x5e44c829b002e)) (q (w 0xa6341801f1021 0x1a0a083c3610251 0x6243714137887e 0xef434c8384827b) (w 0xbcc05a828f004e 0x1ee03d844e804f 0x5c02a80490f19 0x156488857e8093))) (q (q (w 0x28520cdc9e50eb9 0x30a0efc00905de 0x5a061c399050a 0x51c00b42138332) (w 0x144c2948226828f 0x2841038228842f 0x4b62d9812c843f 0x1e32118c3bb0d3d)) (q (w 0xf6a14dc0d301ae 0x35c0768037042e 0x5de0bb844e806f 0x85e2878523044d) (w 0x28ca026c04d002d 0x156301880700aa 0x89e3b1808b0eb5 0x4b20cac195002d)))))) (q (q (q (q (q (w 0xa42096c3c5047a 0x80c35f824702ca 0x18c03742c786da 0x35406881dd0d92) (w 0x1d3c1638967048e 0x6dc17d80110522 0x1a3c05686e304be 0x153410182530d4a)) (q (w 0x47c08c8121001a 0x194042840e8023 0x662037c1a504b2 0x17412981ef0282) (w 0x6661dd86c8810b 0x8b4068820f0222 0x7be0068253010a 0x58c0a282950d81))) (q (q (w 0x7d401c8a9882c7 0xe602e8663067e 0x7bc01c80b102c5 0x1d3c116824701a2) (w 0x342a68203010a 0xe610782530022 0x256c12182c70d81 0x16412e80e7052a)) (q (w 0x153410180b1028a 0x284075408584a6 0x94c042809b01a2 0x4443474085841e) (w 0xe4042809b8236 0x16741ea4039801a 0x94c2a68085879a 0x354068819882c7)))) (q (q (q (w 0x46c088868f02c6 0x1b720ccc03904a6 0x1b241e881ef8936 0x1b7c0b180d501a2) (w 0x8c43c64163802e 0x1a6409f8328841f 0x8b606880d5002a 0x35412981af041d)) (q (w 0x58c0d7c11501a2 0x12244ef42318072 0x14c3a78967048e 0x198c056806300de) (w 0x34411886b90d3a 0x342a6820301aa 0x6640b1811504a6 0xe404280110072))) (q (q (w 0x7f2008c54d04a6 0x42410b8a01034a 0xae41ef82910046 0x80c129800d015a) (w 0xa3201cc0070a9a 0xe2035c06b0716 0x44269826f0b72 0x3405683d68073)) (q (w 0xe6008803904a2 0x1b2408d83bb0d1d 0x2c06881af0d4a 0x44101803904a6) (w 0x16b415b80fa8073 0xd9c011844d0212 0xd1c1ef8217069a 0x2b415c84350522))))) (q (q (q (q (w 0x94c00680d107a6 0x36400880070406 0x1c4c4a340078072 0x222003c0070072) (w 0x94c23240239506 0x2c405082bc8073 0x2c01c80eb00df 0x80c008800704a6)) (q (w 0x46c029868e800f 0x1a32005c6a50d92 0x44408a801500a6 0xcc07880d10016) (w 0x26c360400b81d6 0x3bc12580470a8e 0x2c03780d512b2 0x238a005c2530406))) (q (q (w 0xe400540118732 0x1b8c08a820e8017 0x2c06a80d1082e 0x14dc331400b84a6) (w 0x541dd8022802b 0x2c12980d501a2 0x97c2a383008073 0x1edc008823480a7)) (q (w 0x1b6a008c7a9011a 0x2b4389406f8016 0x94c01c80ea810b 0x1f32037c06f010a) (w 0x46435c80ad00a6 0x2c01c806f0222 0xcba003c00704a6 0x10442f2400b872a)))) (q (q (q (w 0x1a0c0148847002e 0xd1419f82cd05a6 0xa6323800d0676 0x3416882cd056a) (w 0x12a42dd835e8073 0xcfc19d8647068a 0xa60148039001a 0x7a201cc2bf089d)) (q (w 0x9841d740538672 0x2162a5821c80df 0xfe2044c4a30465 0x128c4e9409b850a) (w 0x426191844e81f7 0x732002c0051019 0x98c00b41638aca 0x5a0d2c5610333))) (q (q (w 0x50400b41af83e2 0x7360fa80168283 0x5a0f4c1eb002d 0x18400b405d80ba) (w 0x16602c801680c3 0x5a028c051002d 0x95c00b4145828a 0x5960b2801683d7)) (q (w 0x5a0b3c167002d 0x52400b416d82da 0x6160c280168293 0x5a0b5c16b002d) (w 0x64c00b40f781ee 0x6460c880168327 0x5d200bc197002d 0x5f40bc417582fa))))))) (q (q (q (q (q (q (w 0x5460be815082f3 0x9920a7c17d029d 0xa43c6417d82fa 0x120c0e3814e8053) (w 0x15720a7c52f0bb2 0x14bc2a281978332 0x7c60cc8970838f 0x179200ac78d002a)) (q (w 0xb34071814f829e 0x1e3400f865505a6 0xb4c0a741f5802a 0x7c1668655002a) (w 0xa241d840158f1a 0x194c3288019029f 0xff400a80b70836 0x198c0c386490c8a))) (q (q (w 0x7d42b085c10b6a 0xb440148579059a 0x1e3400683450676 0xa62a08100802b) (w 0x2de03181cd1329 0x4060f580610329 0x61e2a981eb138d 0x7d60d781e90365)) (q (w 0x6d20e7c3fd039d 0x18e444885dd0cfa 0x72600181c8836b 0x4da0fec0610665) (w 0x2400a41378886 0x62c004c013001e 0x1704170895f145e 0x1dc0188072801f)))) (q (q (q (w 0x3bc06a80148027 0x27c00a4031939e 0x36407780eb112e 0x1f1204fc01d00ef) (w 0x21cc47842038936 0x6644a2420f81da 0x16d40d242178a82 0x8c602c80f0843b)) (q (w 0xb5207bc0f70ab9 0x2784018423385e2 0x9462dd81a4848f 0x61c0cf836b0361) (w 0x5a0c3c01f07ca 0x51c1d9419f83c6 0x84c279847e8363 0x2c40a2822284a7))) (q (q (w 0x9662c2828e84af 0x8a207bc25f01ed 0x214c1958207028e 0x76c0bc425d84c2) (w 0x82c125824902f3 0x13c02d866301a2 0x13e12d8547003e 0x16840edc4990f89)) (q (w 0x67a124c01f0f8e 0x2d4070827912b2 0x2772070c08f0692 0x1f4404d80e11356) (w 0x8743e7851b0a3a 0x1d840cc8251124a 0x14c41d687990492 0x2943e8409b88ee))))) (q (q (q (q (w 0xd220cfc21701c3 0x85e07580ef009a 0x85c04d819f0f89 0x1e6412487610332) (w 0x51c1f3855c8137 0x4435c421784be 0x76a008c08f015a 0x7c3e38199042e)) (q (w 0x1ea416f809b0f32 0xbfc12487610136 0x26e00f87c70f32 0x5ee109817b0329) (w 0x914125812b002d 0x9140b281b28257 0x5963ba874f0412 0x1b6c4cb8a1d0fa1))) (q (q (w 0x29bc22783990182 0xc0e482af0f52 0x1840cc801f078a 0xc544f440038136) (w 0x7c2d0816b12a2 0x25640bd41c980c2 0x66400f81950392 0x4420541db80c2)) (q (w 0x3b40de815501ee 0xc6c020803f002e 0x66400f89e905f2 0x382008c1db00c2) (w 0x67c00889250a82 0x26c00181990ec2 0x7240954011878a 0x76c00885470f0a)))) (q (q (q (w 0x66404d80610006 0x265a001c3c50e0e 0x28743e886db0e4a 0x24943d4844f0732) (w 0x1f4405287608023 0x4600885410a8e 0x1f1c2a089450405 0x13c3b080e1003e)) (q (w 0x272008c0030022 0x50c2f380990126 0xa1408b89990ace 0x1ea422783990aca) (w 0x1a2c24d87c50116 0x184c301880711b6 0x1f24457860d0c22 0x1d840ae80e303f2))) (q (q (w 0x1f1c001801104b6 0x8943e84011803e 0x7c3e382030022 0x12743cc40118006) (w 0x7c3e380030022 0x5a008c7cd0007 0xa940ff401782da 0x652027c1e70cca)) (q (w 0x5ac028809b8256 0x6cc0a0821280a3 0x5201ac167006a 0x74a052c69105c6) (w 0x38626985ef0382 0x64a07bc383147d 0x10140e54035806a 0x5061c180088257)))))) (q (q (q (q (q (w 0x520b3c4410011 0x67e026819380b2 0x443db41bd8416 0xd40c982128383) (w 0x2b41ef822b03d2 0x51c4298267043e 0x64e0f58a24806b 0x220e4c4190011)) (q (w 0x2140e5c83105c2 0x1e82042c4450b72 0x25a401841d3897e 0x22018c06103d6) (w 0x3420c84090206 0x40e22285b9106e 0xfba01ac00d0069 0x5ea0edc06110a6))) (q (q (w 0x3ba020c1950082 0x7d400b40ef833e 0x29b406882b7033e 0x5b424281eb113e) (w 0xe2c004401789a6 0x147c07084d103eb 0x9bc2dc844514a6 0x80e24f876283ff)) (q (w 0x8260dc82a3039d 0x201c543815b0b01 0x1004044415b87fa 0x42a044c57f0afa) (w 0x7e41454217811e 0x72620481c88493 0x22110c2850441 0x134c2dc826f0e22)))) (q (q (q (w 0x161401b815684c7 0x9fa01bc387016a 0x7fa07dc19d01f6 0x2cc00a4157801a) (w 0xe7c05a85ae833b 0x18409841ff84c2 0x99614987a68263 0x65a13cc01f0dbd)) (q (w 0x65e4db85450a5a 0x9fe1f988830e25 0x26dc13f83fd0c81 0x65e0cb891f04ff) (w 0x1a0a145c0550d09 0x2072029c08700a6 0x96c04f428d803e 0xa4614689b6813f))) (q (q (w 0x197a149c0d9013d 0x15a42cf84cf03ce 0x184c30c868b08b2 0x57415685df0c16) (w 0x220c3b887b283cf 0xa564db827f07e6 0x1ecc47680ff1149 0x26dc13f82950ee2)) (q (w 0x66c0f387f881ff 0xfd41d68237044a 0x66e3b8824107f6 0x1dc40cd849b0fb5) (w 0x9fc4db829101fe 0x8943e240ff832e 0x3740c541978fa2 0x170423881f50b82))))) (q (q (q (q (w 0x220c3d480dd847e 0x66e14282c28317 0x62e07f83f30315 0x159421e80fb0111) (w 0x65c124893d02c6 0x180c40386190d16 0x183430586130936 0xa4c3b0815d126e)) (q (w 0x1f1c3bd82850db6 0x12643cc4089803e 0x7c3e381c70f8a 0x83c4b4829e81f7) (w 0x3ee0cc80fb00c2 0xfa420083f70112 0x2260c580ff0ee2 0x22604483f301b9))) (q (q (w 0xfcc04480dd128d 0xe5c4a9408981fe 0xe2c09b40dd88d2 0x58e2df840708d6) (w 0x39403681a10215 0x19c1c7801300e6 0x7cc10b819a80e7 0x1cc26040e583c6)) (q (w 0x1b8c03380e50026 0xe2c14d89530fea 0x111409b87f700d2 0x58c37184290886) (w 0x1f34033c6e301ba 0x1ce04483f301fe 0x36400e81eb00ed 0x1cc4f1401d83d6)))) (q (q (q (w 0x4bc03840738112 0xdcc03a403b8076 0x1d602c829a80e3 0x2203bc87f1465) (w 0x6ca044c41d081a 0x3419f40dd801a 0x3fe006834681cb 0x202064c00d0191)) (q (w 0x342804081801a 0x62e00681ec825f 0x36a0cdc00d0619 0x3401040db801a) (w 0x686006822c8043 0x5a013c00d004d 0x340704017801a 0x36006816481c3))) (q (q (w 0x12a03bc56500ed 0x20400a404b8616 0x20405981a88103 0x14e1cf83a500a6) (w 0x7e404880950001 0x58430985dd022e 0x266417681110cfe 0x60fc8283055a)) (q (w 0x56a040c10f0dc5 0x1da048c425026a 0x131c0b187f5050a 0x3a404788751456) (w 0x2dc14d89e300e6 0x1dac08a869f00ba 0x1fda00ec9e3003a 0x2744371801d010a))))))))) (q (q (q (q (q (q (q (q (w 0x17421887a280bb 0x7600e87f680bb 0x274402e86e30206 0x5f44b4407793c6) (w 0x131c1ee80d90536 0x274402e807700ce 0x55c00e405d93c6 0x764e886e300ba)) (q (w 0x9f424b81dd02e9 0x135418884430626 0x7403384c706d2 0x7602e89e313a2) (w 0x39202ec5830eb9 0x884092406785ca 0x7ba03bc2ad050a 0xbc36740958232))) (q (q (w 0x243c059c1190dae 0x144c28a8187123e 0x66412889250aba 0x1f9205bc545078a) (w 0x127c36e40e58266 0x43e07287648207 0x43c498811d123d 0x40e08186d4824b)) (q (w 0x7c09282370232 0x2de4878771016e 0x61c35c80010ec1 0xfa4289851501f6) (w 0x9443e887c70aba 0x7c1e2819903e2 0x49605b82410a8a 0x1d843ad835d0405)))) (q (q (q (w 0x27c00786b88267 0xac4088824d0852 0x4cc06c82370206 0x266433a80771036) (w 0x2dc3b883e9050a 0xd74132400f824a 0x2dc092800f0fa2 0x8741128094801f)) (q (w 0x1f1a04ac28d001e 0x1f1204fc01f010a 0x126c00f8225010a 0x3c10e8095013e) (w 0x1ed405987b2801f 0x243a042c22f078a 0xf14042891f005e 0x15140cc89250ee2))) (q (q (w 0x2163b8891e805f 0x66449283c50165 0x25ac1f240958a8a 0x206c04a80d9122e) (w 0x144c0d289990cea 0xa142a281990aba 0x64c3b74085810a 0x3c030802f010a)) (q (w 0x245c0bc824a805f 0x1b442b088730a2a 0x151400f80d904b6 0x66c1748280810b) (w 0x17c1ca818d066a 0x47c3ed86a10d86 0x2563f2849b0242 0x7c04a8077121d))))) (q (q (q (q (w 0x24c4017800f0ee2 0xbe007802f010a 0xf9409d842901e9 0x1d8410c839b05ba) (w 0x404b89a30772 0x19ec35c881b109e 0x15944cc80fb0cea 0x1f1c3e287a90a26)) (q (w 0x7c4492855d0fa2 0x7c1e281c70332 0xfa414282410a8a 0x1982000c771005e) (w 0x1dc3f387d106ba 0xbc3b883e9003e 0x126c3b140958002 0x2543b0876506ba))) (q (q (w 0x7c0178001010a 0x126c0cb4001801e 0x8742ac826d0f8e 0x42cb85b5044a) (w 0x1cc00e801f001e 0x3e20a83168003 0x1efa00ec8c10b31 0xbe00087f7027a)) (q (w 0x5b412581bd0135 0x672039c1eb0aa2 0x4e40da40858146 0x52c104409591f2) (w 0x26414288070bae 0x91a04bc3fd04aa 0xd3c4ba409f83d6 0x113a059c46b08e2)))) (q (q (q (w 0x41205bc7b105fa 0x16e405940d989be 0x184c34589390fee 0xd843fa86e30f02) (w 0x27ec3608415027e 0x26dc3e680010f7e 0x1e8c05b80b38ed6 0x1dac00087bf0fd2)) (q (w 0x1fdc2dc8170816f 0x2cc3d8844f1272 0x1b8c3c086130d16 0x2dc1c8806103fa) (w 0x1f3400087bf0ed6 0x27e04f80b3936e 0x67c05180d101d5 0x27e05981eb013e))) (q (q (w 0x113c1cc820d0dc5 0x1f8c17f809f0f62 0x1efc05980a380e6 0x26a07ac7a30002) (w 0x1b04073887502d6 0x1fdc2a686e30222 0x26e05981eb01ea 0x84c4ba81af04e5)) (q (w 0x1f64360814900d2 0x5c3f184990222 0x1b8c4cb87f70b72 0x1f3404d80c10d52) (w 0xe6405981eb136e 0x1e8c04f87b1089e 0x28a00bc0010f7e 0x2cc00b819f01a2)))))) (q (q (q (q (q (w 0x26e3d180010f7e 0x1a0a051c42303a5 0xbdc3ac84c700d6 0x1b0443a80f30146) (w 0x1b8c0d781850222 0x16e42a6800d0496 0x344105809b0fee 0x5c0cf804d00b2)) (q (w 0x1f34000809f0252 0x5e05981eb136e 0x404122894d02a9 0x1ec4045808502d6) (w 0x43df87f703f6 0x3b437180310d82 0x299c05981eb14de 0x5c4db87cd00c2))) (q (q (w 0x1440d780c680d7 0x1ac2dc854d001a 0x2cc0f5800100e6 0x1f3400b839103fa) (w 0xb6c18d400d936e 0x7ec0b682430fee 0xb9c01587b1032a 0x1b8c00686a901aa)) (q (w 0xc453381fd0d82 0x7ac00b839100c2 0x1f3400087bf0166 0x1e2c061400d936e) (w 0x1fdc22787a30fd2 0x5e37180010f7e 0x19448c801300d9 0x43408581ab037e)))) (q (q (q (w 0x14244ba86c68027 0x5c3d8402b8b72 0x29c06d83be802f 0xaa4002853b0342) (w 0x3f419c834106e6 0x2bc09f85f1075a 0x63c03182f4800b 0x1422a8013067a)) (q (w 0x2dc2f8813f015e 0xe5c00089e3020e 0x1a7c00b89b70f9a 0xfcc236400591ba) (w 0x1fd414287bf000a 0x26dc3e68001020e 0x27cc34f40058fee 0x1f3400285b911ba))) (q (q (w 0x7cc07b4013936e 0x25d413988dd0d3e 0x16e40098419098e 0x1f3405b89e3000a) (w 0x2043604005936e 0x23c01688748027 0x79402b86a901d2 0x201c160816903c6)) (q (w 0x1a2c342861d0bba 0x1dac14289390562 0x15944f186e3005e 0xe4c02f81070fea) (w 0x1fa43c587f70226 0x1400680010f7e 0x2922006c9b70f9a 0x75c00580bf007e))))) (q (q (q (q (w 0x109c4ba835b06aa 0xac42f86c7053a 0xc74009869f00be 0x342dc80050722) (w 0x28ba005c9b70f9a 0x2c009c85f1336 0x1f34002800d0b72 0x5cc2c14005936e)) (q (w 0x362d087dc8017 0x70400bc28d0009 0x3341e4402d8002 0xdec192402f8796) (w 0x10ac48582c50086 0x18f43fd87fd0242 0x17242f083990c4a 0x52c0dc815a8063))) (q (q (w 0x48c067865d0062 0xa141cc81f90286 0x60a018c0990126 0x4840af804f008a) (w 0x172430685f50bc2 0x50c0ae80970ba2 0x264049839903f2 0x1eac22f87b4807f)) (q (w 0x57433b81168087 0x154306404583f2 0x1460008432809f 0x1563d3808b0fb9) (w 0x1e6402bc5c11079 0x15c3e2405f8116 0xc0c00e405780be 0x233200ec437099a)))) (q (q (q (w 0x17e0fc82150872 0xaec06280cb0c02 0x47c14282ad03aa 0x18e0008377085e) (w 0x1b7c4a881890ec9 0x12032c01f0fce 0x18c367406b834a 0x16ec4a882750232)) (q (w 0x14000837700d6 0x25441e7876e80c7 0x19417f80630dce 0x41bb8433000a) (w 0x1b5c0c4805c80c7 0xddc00280630f6a 0xa9c02e40638002 0x24c2032c01f0f5a))) (q (q (w 0x1ae00285bb0016 0x18c036c49d002d 0x18e0368005043a 0x24f414285650515) (w 0x1ce128800480db 0x1cc040c2750ff1 0x1ce0008377045e 0x1cc4a882510ed9)) (q (w 0x13dc0fe4073800a 0x1e9c03082130082 0x157428d806d02a6 0x7c1178199034a) (w 0x14403980050a62 0x2544367404180c6 0x10600280410232 0x1ed402e866f03a9))))))) (q (q (q (q (q (q (w 0x41bb80050082 0x1aea020c005043a 0x9ec4bd8865083e 0x158c301811f00be) (w 0xc1446280c50c1a 0x3e415681d5115e 0xddc0fc806300aa 0x16ec020815d0002)) (q (w 0x14400b849b000a 0xddc11780810082 0x17e03580518002 0x14402f89510ed9) (w 0x3943f34051800a 0x15202fc005003e 0x15e402f811d0936 0x7c4a8876480d7))) (q (q (w 0x126c4a8822680db 0x144035806d80da 0x27dc0208063000a 0x13e2028c0050a62) (w 0x20ac34d84cb072a 0x1a2c24d81210b3e 0x47445788690c26 0xddc3da842f055a)) (q (w 0x1740ae81f90002 0x1ae002801f0f5a 0x1e5c03582250891 0x18c02080510f5a) (w 0x702020c005003e 0x14000805183e2 0x141b083e880c7 0x17a035c0010382)))) (q (q (q (w 0x1a52039c579093a 0x207c08a83f3050e 0xa14005876f0d9e 0x17041bb806b00e6) (w 0x1040e08063000a 0x210c3c0400b8002 0x1f4c36f83b500e7 0x41bb8005003e)) (q (w 0x10141f58a5e8103 0x14241b780090106 0x1040e085c10016 0x13a005c0050002) (w 0x15c2b288af0a36 0x7e4002853100aa 0x15e402f815d050a 0x7441da404f80c6))) (q (q (w 0x17c142804f02fe 0xddc031806b0af2 0x27dc00580010082 0x7c2027c0050a62) (w 0x704005804f00da 0x2e00280010082 0x7c400f849d0f59 0x1a5c462404f800a)) (q (w 0xab403b856507e6 0x1cc36b405583f2 0xe4402a8043076a 0xfa4142804f0f2e) (w 0x1740f8844b02ba 0x7042e0800b0f5a 0xddc002801f0082 0xc412a400b8002))))) (q (q (q (q (w 0x7c3f387f105fe 0x113c1fe8241000a 0x2c000837700f6 0x1f5417f80308083) (w 0x904002801f0fa6 0x41bb844f07fa 0x250423c81b48063 0xa1412a803111f2)) (q (w 0x140cc80410922 0xddc22783fd0732 0x1f9a018c00b0002 0x1ec002801f093a) (w 0x199a020c00106ee 0x10a41e386311362 0xc8418f845d02ee 0x10e22783fd0732))) (q (q (w 0xb5c19281810369 0x10b4485845b058a 0x193402188eb0856 0xb2c30686250c7a) (w 0x1042a085b50122 0x19640498123050a 0x113c1fe8255019e 0x7e401881590482)) (q (w 0x41bb800b0732 0x1274002801f0fbe 0xe640188285012a 0x41bb844f07fa) (w 0x10cc08440318016 0xddc00b844f050a 0x222a020c00b0002 0x46400280410332)))) (q (q (q (w 0x1b3a00bc0170932 0xc4002849104b6 0x46436e81190082 0xff400b8285012a) (w 0xddc0058399089e 0x402880178002 0x49c0fa4031800a 0x1f4a020c5c108e2)) (q (w 0x1400f805f044a 0x10c24e80308087 0x2c01883770036 0x127404040438002) (w 0xa14018804308ee 0x41bb800b089e 0x7c54b87648087 0x70400280430b82))) (q (q (w 0x10200bc001002e 0x7242e0846b0882 0x127400b404186de 0x23ec0e740178062) (w 0x113c16e84b502ee 0x10e08f80188063 0x28742d087e70eca 0xddc002801f0fa6)) (q (w 0xba027c00b0002 0x6408c842f0c7a 0xe643cd87a704d6 0x140cc804f002e) (w 0x95404c80930152 0x41bb844f07fa 0x18407840198016 0x140cc8019009f)))))) (q (q (q (q (q (w 0x113c1fe8255011e 0x66005800106ee 0x62006c00d0edd 0x660028199143a) (w 0x1f4c3f385a1021d 0x2c00d8005003e 0xba028c00106ee 0x464217899911b2)) (q (w 0xa141cc8005001a 0xff412a80990126 0x2c0008377089e 0xfa006c01900a2) (w 0x14400680770fe2 0x6412a80170482 0x41bb844f07fa 0x239c3e9400d8016))) (q (q (w 0x8943b1402f803e 0x2702028ca1d04b6 0x7e401f84a70cea 0x16d42a0802f00a2) (w 0x1400c8255001a 0xff400b83990482 0x41bb844f0022 0x33c1be400d8016)) (q (w 0xc1423082550242 0x159401c842f003a 0xff400b83990482 0x44018844f050a) (w 0x41bb800b001a 0xddc48780108033 0x87401680190002 0x126c13c4019800a)))) (q (q (q (w 0x4400680190232 0x360008377000a 0x1f9c2b0825b021d 0xddc005801b003e) (w 0x340f885c10002 0x100404e4011800a 0x1dc0a180930132 0x140f881f9008a)) (q (w 0x15941cc801d001a 0x41bb800b089e 0x643b9875a8033 0x1400b879f0f4e) (w 0x1b3a00bc011001a 0x6442f83f3103e 0xddc005844f050a 0x158412d80110002))) (q (q (w 0x1400685c1002e 0x10a454886e68033 0xddc005876f09f6 0x5c2b0825b0002) (w 0x6e002800d0b82 0x643b3815d00a9 0x15841c8825b0036 0x2c2278011002e)) (q (w 0x7c42e0800106ee 0x1d92008c005001a 0x7c2b0825b0102 0x113c14281f10b82) (w 0x89400083770016 0x5e002800d0022 0x1aea00cc5c10081 0x14200dc3370936))))) (q (q (q (q (w 0x5c00c801b0936 0x340f88011044a 0x14005844f0732 0x502000c00106ee) (w 0x1bf40b340058716 0xd2c20a86e7001e 0x111c0708a528017 0x7344a9400d8706)) (q (w 0x16e40068262801f 0x16c11e8014801b 0x44025812c8023 0x4640e040118cda) (w 0x283414b8a60802f 0x6e02380148033 0xdbc284812b0011 0x16e443b401d8b72))) (q (q (w 0x97422b8066805b 0x22c05a814710a6 0xbe0008233073e 0xd7c0718545006d) (w 0x1a044f840318002 0x401883630f9a 0x40d84031846a 0x51c1f689f0806f)) (q (w 0xa3a01fc00110a6 0xdc01f87cd0826 0x2d40a3885305d6 0x16ec03c40378002) (w 0xf4c4f8403f8002 0x401f813d0ed6 0xbac12c82228083 0x38c03c86f102a6)))) (q (q (q (w 0x2d41d68041136e 0x1f8a020c00106ee 0x6243fb849d0376 0x9c3d1876b0dc6) (w 0x70420981e10032 0x22c05a80370082 0x8d4018800106ee 0x9e00080068033)) (q (w 0xc600082770e09 0x2400a83e30591 0xe1c1198457043e 0x99c05a8853005e) (w 0x40ff8001028e 0x1fc150402f86ee 0x1a7a01bc001006a 0x30409080e70092))) (q (q (w 0x214c21782ad034e 0x2d4429821f0002 0x40a3801904ce 0xf40764041805e) (w 0x6fc00a804d0322 0xad410282a105e2 0xbac1148021043e 0x99c05a88530446)) (q (w 0x40a380190af2 0xbc1e280410382 0x1e8c0298430805f 0xbe01788b50116) (w 0x43e681a313c5 0xbe09e802f06ee 0x15e41b88205006d 0x51c18782230032)))))))) (q (q (q (q (q (q (q (w 0xde0008853016a 0x8cc1c4829b1031 0x41bb839f03fe 0x5e1e28016807b) (w 0x1fdc08a802b0d3d 0x1fdc01e86e3002e 0x1c3b5402b805e 0x106a015c0010056)) (q (w 0xddc015802f8002 0x38c53a81a6807b 0x421782ad0176 0x1ba020c01f095e) (w 0x702022c001082a 0x41e280410876 0x22c00c8037007a 0x54c1d940198056))) (q (q (w 0x401583ad044a 0x24c400140198032 0x401588a712e2 0x40038019007a) (w 0x1e00088528007 0x6600a805902f5 0xae000886900f1 0xac227841b06ed)) (q (w 0xde4db80010006 0x99c0a3806104a5 0x17a4108403d8002 0x574090811f0472) (w 0x24fc3458613007a 0x25141bb87b50a32 0x204c03c841b143a 0xc7400183c100ba)))) (q (q (q (w 0xec4487403d8002 0x405681b704f6 0x11c021891c808f 0x5bc28e893107fa) (w 0x38c20d8a1d06ee 0x44db8037007a 0x19401a890c806f 0xddc00187970f6a)) (q (w 0x407184910836 0x1244021890e806b 0x106c1bb8037006a 0xf600089b701c6) (w 0x1d6c3b782ff0071 0x124401a803d0eca 0x7c071841b06ee 0xd600089b7006e))) (q (q (w 0x2b401983bb0029 0x113c1bb40338002 0xc4098970806f 0xc3d487b10002) (w 0x41144039806a 0x11e00080ba807b 0x2c2024c0010141 0x405e404b8002)) (q (w 0x14e000820680a3 0x98202ac00104bd 0x413340578002 0x16e000814c80b3) (w 0x229a02ec0011025 0x416a405f8002 0x19e00082fa80c7 0xcaa035c0010751))))) (q (q (q (q (w 0x41a1406d8002 0x1de00080fe80e7 0xde203cc00106a1 0x41ce407b8002) (w 0x20600083b280ff 0xf0a041c001076d 0x41ec40858002 0x23e00088668117)) (q (w 0xaca048c001064d 0x403e40938002 0x25600083aa80fb 0x1ba04bc00106e9) (w 0x414c406f8002 0x26e00082aa8133 0x38a04ec0010475 0x4056409f8002))) (q (q (w 0x28e00080b48143 0x8aa054c00108c5 0x422840ad8002 0x2c60008456815f) (w 0x512059c001028d 0x401440b58002 0x2de000821e8053 0x76a05dc00104ad)) (q (w 0x41f740bd8002 0x2343b887cc8003 0x8d401a800300fe 0x113c1bb877113c6) (w 0x27203fc2350072 0x25640ca408d8a82 0x16405b8019009a 0x6624380b3000e)))) (q (q (q (w 0x1360e0802f0f99 0x22cc089409d806a 0x2bc05280d30092 0x3a4055801a8093) (w 0x12743d1401b8142 0x1260578049014b 0x25c2055c6050b55 0x2ac37180b3813e)) (q (w 0x2ae1bb815d055a 0x1b8c2c585b90025 0x2de05987f70027 0x2ac05b80b30149) (w 0x1fc00c809d0092 0x1f1c00f87cc8033 0x372024c019006a 0xc04b807d09ae))) (q (q (w 0xddc018835d0fc6 0x8d422784bb0b7e 0x5414d84528007 0x13c423440158a9e) (w 0x28a40ef813712ca 0x131c02c805b00d2 0x712018c35d010e 0x540298079074e)) (q (w 0x44436080a10062 0x11d42a7800d0dc6 0x15e402c835d0fc6 0x1f8c0068420802b) (w 0xc00a83770166 0xe02480190072 0xc3b080b30ed5 0xcc34f4003806a)))))) (q (q (q (q (q (w 0x5604987a2801b 0x284000807501d5 0xa000c9e3000e 0x2d401e4003804e) (w 0x274200cc05700a2 0x1b3a018c377005e 0x27c201ac119004e 0x113c3d880070132)) (q (w 0x2201cc031046a 0x4c44ed833306ae 0x32024c00300c2 0x63c024806d0242) (w 0x3600180a300ae 0x3436083ff029d 0x1ec42bc8031000e 0xe42bc85c30086))) (q (q (w 0x1daa006c0310b2e 0x9c3b14039804e 0x3600680348093 0x14600682510469) (w 0x2241ac838104e1 0x1bc03389dd03d2 0xc00c804700ee 0x146c2bc851d0e26)) (q (w 0x3402a81990aba 0x2a544f4401980a2 0x2c403d80b50182 0xc28e80610142) (w 0x16602186b680a7 0x66402a80530ab9 0x1e5c13483c080a7 0x21e402c80530086)))) (q (q (q (w 0x10bc49e811f0d0e 0x3400c80310006 0x289c3ad400d80a2 0x9c00187630eca) (w 0x3600680348033 0xe601c813d0061 0x8d2028c06702a1 0x249201fc039007e)) (q (w 0x542029c09f0116 0x14c28d81c300e6 0x28c04f89250102 0xe400680538006) (w 0x106020803080ab 0x9c4428033049d 0x10402f800300da 0xfc01c800d00aa))) (q (q (w 0xf1401b802a8067 0x62405082108057 0xc740908059013e 0xe40198035023e) (w 0x1943cb40358062 0xff40218018807f 0x10bc0158035007e 0xe400f800d0062)) (q (w 0x14a44ee400d8066 0x36006804c8033 0x1ee400680af0fb1 0x62436e401f8006) (w 0xc0248003003e 0x15c0038020803f 0x5400887e28043 0x2008c49f0936))))) (q (q (q (q (w 0x2bc0084001805e 0xddc000801f001a 0x6013876b027a 0x4600180510079) (w 0x600680b30001 0x8c2006c0a3009d 0x20c077829b0096 0x7e00187d8802b)) (q (w 0x62015c7130f99 0xc00380910176 0x1c00a87be8033 0xbe05e89e2802b) (w 0xbc3d18499003d 0x144a4802c805f 0xc26985b904de 0x16940648018805b))) (q (q (w 0x134c2dc8005001a 0x26c05180570a92 0x1c01080a300d6 0x1f3401787e30fee) (w 0x1b8a003c001136e 0x1fdc3f1802d001e 0x4a401789b70f9a 0x400a83c5000e)) (q (w 0x1c0f881f6800f 0x1e003821d0002 0x400380530fed 0x3600087a70f6a) (w 0x8d401585b10109 0x3e0068029001a 0x563d8805d1439 0x6600f849b000d)))) (q (q (q (w 0x440ba88f30401 0x364184852708e6 0x276c00480b907e2 0x63c0ec854909a6) (w 0x15c00c87a30fc6 0xc00a80470af2 0x54007802b000e 0x5402b89f7001a)) (q (w 0x1c2006c027001a 0x4bc16786a30316 0x29c02280ad022a 0x25400480570016) (w 0x23c10d80010136 0x400687a702a6 0x26c002801c8013 0x26004800d0017))) (q (q (w 0x24006c0150f69 0x40fb40098002 0x1654405803a801f 0x37c2e5802501ae) (w 0x18c036801b13ba 0x1b8c00b8377073e 0x11c02b831d0052 0xaa008c0030046)) (q (w 0x3c00480110052 0x24000800c8013 0x1fdc2e080a88013 0x40048153011e) (w 0x2c04687b0801b 0x1fda004c009001a 0x4c3d140018002 0xe344ba846e8017))))))) (q (q (q (w 0x27440058000801b 0x11144b181ca8017 0x4600089d10b72 0x1b0408d83e10d3d) (w 0x4600089d10022 0x1408a800d0d3d 0x2c24e87e304de 0x1c4e880010b72)) (q (w 0x29cc2d2400d8dc6 0x134c2dc800509fe 0x1f8c30d854904de 0x12742eb85630966) (w 0xa2420181ad1282 0xdc1cc800d0d82 0x2c16c80110f7e 0x244e880010fb2))) (q (w 0x3a000c003000e 0x2001c0010052 0x30166 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h16 h28 h32 h44 h52 h58 h59 h60 h64 h76 h79 h108 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752633 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1251 57),Z2346,Z3563⟩,⟨(R u65 Z440 65),(R u32 Z1511 32),(R Z2590 u116 116),Z3880⟩,⟨(R u16 Z675 16),Z1774,(R u120 (R Z2910 u116 116) 120),Z3997⟩,⟨(R u52 Z1005 52),(R u120 Z2043 120),(R (R Z3184 u58 58) u64 64),Z4088⟩⟩,⟨⟨(R u65 Z65 65),Z1328,Z2375,Z3632⟩,⟨(R u76 Z488 76),(R Z1550 u96 96),Z2700,Z3916⟩,⟨(R u32 (R u16 Z797 16) 32),(R u52 Z1824 52),(R u121 Z2940 121),Z4018⟩,⟨(R u85 Z1060 85),(R u121 Z2096 121),Z3247,Z4109⟩⟩,⟨⟨(R u65 Z130 65),Z1378,Z2411,Z3722⟩,⟨Z512,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u120 Z2793 120),(R Z3958 u60 60)⟩,⟨Z920,(R u101 Z1895 101),(R u121 Z3026 121),Z4037⟩,⟨(R u85 Z1106 85),(R Z2167 u108 108),(R u120 Z3307 120),Z4131⟩⟩,⟨⟨(R u76 Z187 76),(R u76 Z1436 76),Z2464,Z3821⟩,⟨(R u76 Z593 76),Z1749,Z2850,(R Z3976 u79 79)⟩,⟨Z956,(R u37 Z1970 37),(R (R Z3104 u108 108) u116 116),Z4056⟩,⟨(R u85 Z1170 85),Z2299,Z3352,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1274 121),Z2359,Z3570⟩,⟨(R u65 Z447 65),(R u32 Z1516 32),Z2636,Z3885⟩,⟨(R Z718 u80 80),Z1797,(R u57 Z2928 57),Z4001⟩,⟨Z1021,(R u120 Z2049 120),Z3202,Z4094⟩⟩,⟨⟨(R u65 Z70 65),Z1338,Z2382,Z3665⟩,⟨Z495,(R u32 Z1558 32),(R u37 (R u21 Z2720 21) 37),Z3942⟩,⟨(R u21 (R u1 Z849 1) 21),Z1848,(R u121 Z2944 121),Z4023⟩,⟨(R u85 Z1065 85),(R u121 Z2109 121),Z3261,Z4115⟩⟩,⟨⟨Z173,Z1390,Z2420,Z3756⟩,⟨Z531,(R u37 (R u1 Z1677 1) 37),Z2804,(R Z3962 u79 79)⟩,⟨Z925,(R u37 Z1910 37),(R u121 Z3036 121),Z4041⟩,⟨(R u85 Z1111 85),(R (R Z2191 u44 44) u59 59),Z3319,Z4135⟩⟩,⟨⟨Z291,Z1470,(R (R Z2483 u80 80) u108 108),Z3835⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1754,(R u120 Z2889 120),Z3981⟩,⟨Z969,(R u101 Z1987 101),(R u57 Z3118 57),Z4060⟩,⟨Z1214,(R u101 Z2316 101),Z3424,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1294,Z2366,Z3578⟩,⟨Z465,Z1533,(R Z2643 u116 116),Z3899⟩,⟨(R u32 (R u16 Z780 16) 32),Z1808,(R u121 Z2932 121),Z4008⟩,⟨Z1036,(R u120 Z2054 120),Z3208,Z4100⟩⟩,⟨⟨(R u65 Z115 65),Z1353,Z2389,Z3707⟩,⟨(R u76 Z499 76),(R u32 Z1563 32),(R u101 (R u85 Z2746 85) 101),Z3947⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1868 u108 108) u116 116),(R u121 Z2975 121),Z4027⟩,⟨(R u85 Z1073 85),(R (R Z2138 u44 44) u58 58),(R u120 Z3292 120),(R Z4121 u60 60)⟩⟩,⟨⟨Z177,Z1422,(R Z2432 u79 79),Z3763⟩,⟨(R u76 Z541 76),(R u101 (R u65 Z1703 65) 101),(R Z2829 u56 56),(R Z3967 u79 79)⟩,⟨Z932,(R u101 Z1933 101),(R u121 Z3040 121),(R Z4047 u60 60)⟩,⟨(R u21 Z1144 21),(R Z2196 u59 59),Z3325,Z4140⟩⟩,⟨⟨(R Z401 u80 80),(R u85 Z1487 85),(R (R Z2487 u80 80) u108 108),Z3866⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z1758,(R u120 Z2899 120),Z3985⟩,⟨Z980,(R u101 Z1998 101),(R u121 Z3143 121),Z4079⟩,⟨(R u120 Z1221 120),Z2325,Z3500,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1313 u58 58),Z2370,Z3614⟩,⟨Z479,Z1545,(R u52 Z2650 52),Z3905⟩,⟨(R u32 (R u16 Z787 16) 32),Z1814,(R u121 Z2936 121),Z4014⟩,⟨(R Z1041 u116 116),(R u57 Z2067 57),(R (R Z3232 u59 59) u64 64),Z4105⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1366 u28 28) u59 59),Z2400,Z3715⟩,⟨Z503,Z1597,(R Z2776 u56 56),Z3952⟩,⟨Z898,(R u101 Z1889 101),(R u121 Z2979 121),Z4032⟩,⟨(R u21 Z1083 21),(R (R Z2143 u44 44) u58 58),(R u120 Z3298 120),Z4125⟩⟩,⟨⟨(R u76 Z181 76),Z1429,(R u16 Z2439 16),Z3813⟩,⟨(R u76 Z548 76),Z1726,(R u120 Z2840 120),(R Z3971 u79 79)⟩,⟨Z941,(R u101 Z1939 101),(R Z3100 u116 116),Z4052⟩,⟨(R u85 Z1159 85),(R Z2219 u108 108),Z3333,(R Z4145 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z1496,(R u52 Z2554 52),Z3875⟩,⟨(R (R Z668 u69 69) u79 79),Z1763,(R u120 (R Z2906 u116 116) 120),Z3993⟩,⟨Z985,Z2016,Z3158,Z4084⟩,⟨(R u57 Z1239 57),Z2339,Z3519,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1265 121),Z2348,Z3564⟩,⟨(R u65 Z441 65),(R u32 Z1512 32),(R Z2591 u116 116),Z3881⟩,⟨Z677,Z1782,(R u120 (R Z2911 u116 116) 120),Z3998⟩,⟨(R Z1010 u28 28),(R u120 Z2045 120),Z3194,Z4089⟩⟩,⟨⟨(R u65 Z67 65),Z1335,Z2376,Z3639⟩,⟨(R u76 Z489 76),Z1553,(R u37 (R u21 Z2710 21) 37),Z3917⟩,⟨(R u21 (R u1 Z836 1) 21),(R u52 Z1830 52),(R u121 Z2941 121),Z4020⟩,⟨(R u85 Z1061 85),(R u121 Z2100 121),Z3258,(R Z4111 u60 60)⟩⟩,⟨⟨(R Z162 u12 12),Z1384,Z2413,Z3724⟩,⟨Z525,Z1659,(R u120 Z2794 120),Z3959⟩,⟨Z922,(R u101 Z1896 101),(R u121 Z3027 121),Z4038⟩,⟨(R u85 Z1107 85),(R Z2169 u108 108),(R Z3313 u96 96),Z4132⟩⟩,⟨⟨Z284,(R u76 Z1440 76),Z2469,Z3823⟩,⟨(R u76 Z594 76),Z1750,Z2858,(R (R Z3978 u60 60) u79 79)⟩,⟨Z959,(R u37 Z1972 37),Z3105,Z4057⟩,⟨Z1182,(R u101 Z2304 101),Z3408,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1277 121),Z2361,Z3572⟩,⟨(R u65 Z450 65),Z1518,Z2639,Z3886⟩,⟨(R Z719 u80 80),Z1799,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4002⟩,⟨Z1023,(R u120 Z2051 120),Z3205,(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),Z1339,Z2383,Z3668⟩,⟨(R u76 Z496 76),(R u32 Z1559 32),(R u101 (R u85 Z2736 85) 101),Z3943⟩,⟨(R u85 (R u65 Z862 65) 85),Z1857,(R u121 Z2945 121),Z4024⟩,⟨(R u85 Z1066 85),Z2112,Z3262,Z4116⟩⟩,⟨⟨Z174,Z1391,Z2425,Z3758⟩,⟨Z532,(R u37 (R u1 Z1678 1) 37),Z2806,(R Z3963 u79 79)⟩,⟨Z927,(R u37 Z1911 37),(R u121 Z3037 121),Z4042⟩,⟨(R u21 Z1130 21),(R (R Z2193 u44 44) u59 59),Z3321,Z4136⟩⟩,⟨⟨Z293,(R u85 Z1475 85),(R (R Z2484 u80 80) u108 108),Z3840⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z1755,(R u120 Z2893 120),Z3982⟩,⟨Z970,(R u101 Z1995 101),(R u121 Z3132 121),(R Z4062 u60 60)⟩,⟨(R u120 Z1215 120),(R u101 Z2317 101),Z3427,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1310 u28 28) u58 58),Z2367,Z3579⟩,⟨Z469,Z1536,(R Z2644 u116 116),Z3901⟩,⟨(R u16 Z781 16),Z1809,(R u121 Z2933 121),(R Z4011 u60 60)⟩,⟨(R Z1037 u116 116),Z2055,Z3209,Z4101⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1363 u28 28) u59 59),Z2392,Z3708⟩,⟨(R u76 Z500 76),Z1571,Z2753,Z3948⟩,⟨Z883,(R (R Z1869 u108 108) u116 116),(R u121 Z2976 121),Z4028⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2140 u44 44) u58 58),Z3293,Z4122⟩⟩,⟨⟨(R u76 Z178 76),(R u76 Z1423 76),(R Z2433 u79 79),Z3769⟩,⟨(R u76 Z542 76),(R u101 (R u65 Z1704 65) 101),(R u120 Z2837 120),(R Z3968 u79 79)⟩,⟨Z933,(R u101 Z1934 101),(R u121 Z3041 121),Z4048⟩,⟨(R u85 Z1156 85),Z2214,Z3327,Z4141⟩⟩,⟨⟨(R Z403 u80 80),(R u85 Z1488 85),Z2511,Z3868⟩,⟨Z651,Z1760,(R u120 Z2900 120),Z3986⟩,⟨Z982,(R u101 Z1999 101),(R u121 Z3144 121),Z4081⟩,⟨(R u120 Z1224 120),Z2329,Z3505,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1314 u28 28) u58 58),Z2371,Z3615⟩,⟨(R Z480 u12 12),Z1546,(R u52 Z2651 52),Z3907⟩,⟨(R u32 (R u16 Z791 16) 32),Z1817,(R u121 Z2937 121),Z4015⟩,⟨(R u21 Z1044 21),(R u57 Z2070 57),(R (R Z3233 u59 59) u64 64),Z4106⟩⟩,⟨⟨(R u65 Z127 65),Z1372,Z2401,Z3716⟩,⟨Z504,(R (R Z1600 u79 79) u96 96),(R u120 Z2790 120),Z3953⟩,⟨Z901,(R u101 Z1890 101),(R u121 Z2980 121),Z4033⟩,⟨(R u21 Z1085 21),(R Z2164 u108 108),(R u120 Z3301 120),Z4126⟩⟩,⟨⟨(R u76 Z182 76),(R u76 Z1430 76),(R u16 Z2444 16),Z3816⟩,⟨Z554,Z1727,(R u120 Z2841 120),(R Z3972 u79 79)⟩,⟨Z944,(R u101 Z1940 101),(R Z3101 u108 108),Z4053⟩,⟨(R u85 Z1166 85),(R Z2220 u108 108),Z3337,Z4146⟩⟩,⟨⟨(R u1 Z411 1),Z1500,Z2560,Z3876⟩,⟨(R (R Z670 u69 69) u79 79),Z1765,(R u120 (R Z2907 u116 116) 120),Z3994⟩,⟨Z988,Z2022,(R (R Z3179 u58 58) u64 64),Z4085⟩,⟨(R u57 Z1242 57),Z2340,Z3521,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1268 121),Z2356,Z3566⟩,⟨(R u65 Z443 65),(R u32 Z1513 32),(R Z2593 u116 116),Z3882⟩,⟨Z681,Z1785,(R u57 Z2924 57),Z3999⟩,⟨Z1018,Z2046,Z3200,Z4090⟩⟩,⟨⟨(R u65 Z68 65),Z1336,Z2379,Z3653⟩,⟨Z491,(R u32 Z1554 32),(R u37 (R u21 Z2716 21) 37),(R Z3940 u79 79)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1840 u44 44),(R u121 Z2942 121),Z4021⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),Z3259,Z4112⟩⟩,⟨⟨(R Z163 u12 12),Z1388,Z2414,Z3735⟩,⟨Z528,(R u37 (R u1 Z1666 1) 37),(R u120 Z2795 120),Z3960⟩,⟨Z923,(R u101 Z1898 101),(R u121 Z3028 121),Z4039⟩,⟨(R u85 Z1108 85),Z2170,Z3317,Z4133⟩⟩,⟨⟨Z287,(R Z1442 u96 96),Z2475,Z3825⟩,⟨(R u76 Z605 76),Z1752,(R u120 Z2887 120),(R Z3979 u79 79)⟩,⟨Z967,(R u101 Z1985 101),(R u57 Z3106 57),Z4058⟩,⟨(R u32 Z1187 32),(R u101 Z2310 101),Z3412,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1282,Z2362,Z3574⟩,⟨Z455,Z1519,(R Z2641 u116 116),Z3896⟩,⟨(R Z723 u80 80),Z1800,(R u121 Z2930 121),Z4003⟩,⟨Z1027,Z2052,Z3206,(R Z4098 u60 60)⟩⟩,⟨⟨Z88,Z1340,Z2387,Z3670⟩,⟨(R u76 Z497 76),(R u32 Z1560 32),(R u101 (R u85 Z2742 85) 101),Z3944⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1865 u108 108) u116 116),(R u121 Z2973 121),Z4025⟩,⟨(R u85 Z1068 85),Z2117,Z3263,Z4117⟩⟩,⟨⟨(R u76 Z175 76),Z1392,(R Z2430 u79 79),Z3759⟩,⟨(R Z533 u12 12),(R u101 (R u65 Z1692 65) 101),Z2823,(R Z3964 u79 79)⟩,⟨Z929,(R u37 Z1913 37),(R u121 Z3038 121),Z4043⟩,⟨(R u21 Z1131 21),(R (R Z2194 u44 44) u59 59),Z3322,(R Z4138 u60 60)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u85 Z1481 85),(R Z2485 u80 80),Z3854⟩,⟨(R (R u76 Z615 76) u108 108),Z1756,(R u120 Z2894 120),Z3983⟩,⟨Z971,(R u101 Z1996 101),(R u121 Z3137 121),Z4063⟩,⟨(R u120 Z1218 120),(R u101 Z2320 101),Z3488,Z4158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1311 u28 28) u58 58),Z2368,Z3589⟩,⟨Z476,Z1543,(R Z2645 u116 116),Z3902⟩,⟨(R u32 (R u16 Z785 16) 32),Z1811,(R u121 Z2934 121),(R Z4012 u60 60)⟩,⟨(R Z1039 u116 116),(R u120 Z2056 120),Z3210,Z4102⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1364 u28 28) u59 59),Z2395,Z3710⟩,⟨(R u76 Z501 76),Z1572,Z2770,Z3949⟩,⟨Z894,(R (R Z1870 u108 108) u116 116),(R u121 Z2977 121),Z4029⟩,⟨(R u21 Z1077 21),(R (R Z2141 u44 44) u58 58),(R u120 Z3295 120),Z4123⟩⟩,⟨⟨Z179,Z1424,(R Z2434 u79 79),Z3774⟩,⟨(R u76 Z546 76),Z1712,(R u120 Z2838 120),(R Z3969 u79 79)⟩,⟨Z934,(R u101 Z1936 101),Z3091,Z4049⟩,⟨(R u85 Z1157 85),(R Z2217 u108 108),Z3328,Z4142⟩⟩,⟨⟨(R Z404 u80 80),(R u85 Z1490 85),(R u121 Z2516 121),Z3873⟩,⟨Z654,Z1761,(R u120 Z2901 120),Z3991⟩,⟨Z983,Z2009,(R u121 Z3150 121),Z4082⟩,⟨(R u120 Z1227 120),Z2330,Z3509,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1319,Z2373,Z3619⟩,⟨(R Z481 u12 12),(R Z1547 u96 96),(R u52 Z2657 52),Z3909⟩,⟨(R u16 Z792 16),Z1818,(R u121 Z2938 121),Z4016⟩,⟨(R u21 Z1046 21),(R u57 Z2080 57),(R (R Z3234 u59 59) u64 64),Z4107⟩⟩,⟨⟨(R u65 Z128 65),Z1373,Z2402,Z3718⟩,⟨Z505,(R (R Z1603 u79 79) u96 96),(R u120 Z2791 120),Z3954⟩,⟨Z903,(R u101 Z1891 101),(R u121 Z2981 121),Z4034⟩,⟨(R u85 Z1103 85),(R Z2165 u108 108),Z3302,Z4128⟩⟩,⟨⟨(R u76 Z184 76),(R u76 Z1434 76),(R (R Z2456 u44 44) u64 64),Z3817⟩,⟨Z558,Z1729,(R u120 Z2842 120),(R Z3973 u79 79)⟩,⟨Z945,Z1957,(R (R Z3102 u108 108) u116 116),Z4054⟩,⟨(R u85 Z1167 85),(R Z2221 u108 108),Z3339,Z4147⟩⟩,⟨⟨Z429,(R u32 Z1501 32),(R Z2588 u116 116),Z3878⟩,⟨Z671,Z1770,(R u120 (R Z2908 u116 116) 120),Z3995⟩,⟨Z989,(R Z2034 u56 56),(R (R Z3180 u58 58) u64 64),Z4086⟩,⟨(R u57 Z1245 57),Z2341,Z3524,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1271 121),Z2358,Z3569⟩,⟨(R u65 Z446 65),(R u32 Z1515 32),Z2594,Z3883⟩,⟨(R u16 Z684 16),Z1796,(R u57 Z2925 57),Z4000⟩,⟨Z1020,Z2048,Z3201,Z4092⟩⟩,⟨⟨(R u65 Z69 65),Z1337,Z2380,Z3663⟩,⟨Z492,(R u32 Z1557 32),(R u37 (R u21 Z2719 21) 37),Z3941⟩,⟨(R u21 (R u1 Z847 1) 21),Z1845,(R u121 Z2943 121),Z4022⟩,⟨(R u85 Z1064 85),(R u121 Z2106 121),Z3260,Z4113⟩⟩,⟨⟨(R u76 Z172 76),Z1389,Z2416,Z3739⟩,⟨Z530,(R u37 (R u1 Z1672 1) 37),Z2797,(R Z3961 u79 79)⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),(R u121 Z3029 121),Z4040⟩,⟨(R u85 Z1109 85),Z2188,Z3318,Z4134⟩⟩,⟨⟨Z288,(R u21 Z1449 21),(R Z2482 u108 108),Z3833⟩,⟨(R (R u76 Z612 76) u80 80),Z1753,(R u120 Z2888 120),(R Z3980 u79 79)⟩,⟨Z968,(R u101 Z1986 101),(R u57 Z3112 57),Z4059⟩,⟨(R u32 Z1193 32),(R u101 Z2311 101),Z3415,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1288,Z2365,Z3575⟩,⟨Z459,Z1532,(R Z2642 u116 116),(R Z3897 u79 79)⟩,⟨(R u16 Z779 16),Z1801,(R u121 Z2931 121),Z4004⟩,⟨Z1029,(R u120 Z2053 120),Z3207,Z4099⟩⟩,⟨⟨(R u1 Z102 1),Z1341,Z2388,Z3691⟩,⟨(R u76 Z498 76),(R u32 Z1562 32),(R u101 (R u85 Z2745 85) 101),Z3945⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1866 u108 108),(R u121 Z2974 121),Z4026⟩,⟨(R u85 Z1069 85),Z2135,Z3291,Z4119⟩⟩,⟨⟨(R u76 Z176 76),Z1393,(R Z2431 u79 79),Z3762⟩,⟨(R Z534 u12 12),(R u101 (R u65 Z1698 65) 101),Z2824,(R Z3965 u79 79)⟩,⟨Z930,(R u101 Z1932 101),(R u121 Z3039 121),Z4045⟩,⟨(R u21 Z1133 21),(R (R Z2195 u44 44) u59 59),Z3323,Z4139⟩⟩,⟨⟨(R Z400 u80 80),(R u85 Z1482 85),(R (R Z2486 u80 80) u108 108),Z3861⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z1757,(R u120 Z2895 120),Z3984⟩,⟨Z972,(R u101 Z1997 101),(R u121 Z3138 121),Z4064⟩,⟨Z1220,(R u101 Z2322 101),Z3495,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1312 u28 28) u58 58),Z2369,Z3596⟩,⟨Z478,Z1544,Z2646,Z3904⟩,⟨(R u16 Z786 16),Z1813,(R u121 Z2935 121),Z4013⟩,⟨(R Z1040 u116 116),(R u120 Z2057 120),Z3211,Z4103⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1365 u28 28) u59 59),Z2399,Z3713⟩,⟨Z502,Z1592,Z2771,Z3950⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),(R u121 Z2978 121),(R Z4031 u60 60)⟩,⟨(R u21 Z1080 21),(R Z2142 u58 58),Z3296,Z4124⟩⟩,⟨⟨Z180,(R u76 Z1428 76),Z2435,Z3810⟩,⟨(R u76 Z547 76),Z1723,(R u120 Z2839 120),(R Z3970 u79 79)⟩,⟨Z936,(R u101 Z1937 101),(R (R Z3099 u108 108) u116 116),Z4051⟩,⟨(R u85 Z1158 85),(R Z2218 u108 108),Z3331,Z4143⟩⟩,⟨⟨(R Z405 u80 80),(R u85 Z1493 85),Z2541,Z3874⟩,⟨(R (R Z666 u69 69) u79 79),Z1762,(R u120 Z2905 120),Z3992⟩,⟨Z984,Z2011,Z3155,Z4083⟩,⟨(R Z1229 u96 96),Z2335,Z3517,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1325,Z2374,Z3620⟩,⟨(R u76 Z486 76),(R Z1548 u96 96),(R u52 Z2663 52),(R Z3915 u60 60)⟩,⟨(R u32 (R u16 Z793 16) 32),(R u52 Z1821 52),(R u121 Z2939 121),Z4017⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2093 121),(R (R Z3236 u59 59) u64 64),Z4108⟩⟩,⟨⟨(R u65 Z129 65),Z1375,Z2409,Z3719⟩,⟨Z510,(R u32 (R u16 Z1609 16) 32),(R u120 Z2792 120),Z3956⟩,⟨Z906,(R u101 Z1894 101),(R u121 Z2982 121),Z4036⟩,⟨(R u85 Z1104 85),(R Z2166 u108 108),(R u120 Z3304 120),(R Z4130 u60 60)⟩⟩,⟨⟨(R u76 Z185 76),Z1435,Z2463,Z3820⟩,⟨(R Z564 u79 79),Z1735,Z2849,(R Z3974 u79 79)⟩,⟨Z954,(R u37 Z1961 37),(R (R Z3103 u108 108) u116 116),Z4055⟩,⟨(R u85 Z1168 85),(R u37 Z2278 37),Z3341,Z4148⟩⟩,⟨⟨(R u65 Z434 65),Z1507,(R Z2589 u116 116),Z3879⟩,⟨(R u16 Z672 16),Z1773,(R u120 Z2909 120),Z3996⟩,⟨Z990,Z2042,(R (R Z3181 u58 58) u64 64),Z4087⟩,⟨(R u57 Z1248 57),Z2345,Z3525,(R u57 Z1248 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
