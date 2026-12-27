import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080971828) (lf 57349) (lf 57349)) (lf 35737416605713) (lf 53331750395921) (lf 62129856946225)) (node (node (lf 13892722831) (lf 15301640259) (lf 13892722831) (lf 13892722831)) (lf 1531963) (lf 15101272277) (lf 9372081034554964132026)) (node (node (lf 17593662603272) (lf 136355548954736) (lf 17593662603272) (lf 17593662603272)) (lf 17114325179) (lf 140202833862875) (lf 3178761)) (node (lf 56628540203047) (lf 1712327) (lf 1892521) (lf 3277149))) (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (lf 3557187603) (lf 1728595) (lf 811059)) (node (node (lf 5570224147) (lf 117661971955796) (lf 5570224147) (lf 5570224147)) (lf 4362575931) (lf 14832853147) (lf 69827243663423)) (node (lf 414364153214615572) (lf 35738154827808) (lf 53332690051153) (lf 3178789)) (node (lf 876589) (lf 1794253) (lf 1925347) (lf 3187075))) (node (node (node (lf 1543577607) (lf 12214362166) (lf 1543577607) (lf 1543577607)) (lf 32988905898004) (lf 50583239802900) (lf 9224480056518695862450)) (node (node (lf 46732801122323) (lf 136353804124246) (lf 46732801122323) (lf 46732801122323)) (lf 106115557187765) (lf 68725987057741) (lf 141304359002353)) (node (lf 6510092321) (lf 1859779) (lf 9445746396616225063072) (lf 3178801)) (node (lf 4094042157) (lf 14832771277) (lf 139104396091565) (lf 139647641436176))) (node (node (node (lf 1140924421) (lf 117660629778496) (lf 1140924421) (lf 1140924421)) (lf 9076653868811560468630) (lf 51682885648454) (lf 16577781975)) (node (node (lf 5838659603) (lf 138553766936676) (lf 5838659603) (lf 5838659603)) (lf 69823216672815) (lf 1008927827197329612) (lf 141303419248833)) (node (lf 1466531) (lf 125908377182341) (lf 61029808136231) (lf 3342661)) (node (lf 7449485359) (lf 7449862223) (lf 110620845065368920025317422) (lf 14362632278)))) (node (node (node (node (lf 548871) (lf 1597608) (lf 548871) (lf 548871)) (lf 11215908654132681342992) (lf 12396716465226540220432) (lf 62129789829168)) (node (node (lf 44533509398541) (lf 876611) (lf 44533509398541) (lf 44533509398541)) (lf 4228341811) (lf 1117015867454570708) (lf 68727664902236)) (node (node (lf 2147647496) (lf 139654620758136) (lf 2147647496) (lf 2147647496)) (lf 17114325167) (lf 15101321431) (lf 3293449)) (node (lf 127005875314855) (lf 647245) (lf 1876137) (lf 3244383))) (node (node (node (lf 4630585349) (lf 116560312827956) (lf 4630585349) (lf 4630585349)) (lf 12282405043) (lf 6107619411) (lf 2056437)) (node (node (lf 12013707411) (lf 14227955796) (lf 12013707411) (lf 12013707411)) (lf 8389107771) (lf 16846119067) (lf 69827176546366)) (node (lf 10805797015) (lf 12953460897) (lf 53332622934096) (lf 3326245)) (node (lf 10994736881380318609442) (lf 1794243) (lf 62129722662989) (lf 10939924496))) (node (node (node (lf 4764917767) (lf 123157516910646) (lf 4764917767) (lf 4764917767)) (lf 103915996881045) (lf 117112149942421) (lf 16980549845)) (node (node (lf 3556941829) (lf 126458870415456) (lf 3556941829) (lf 3556941829)) (lf 139101174472885) (lf 6241820749) (lf 141304358969569)) (node (lf 53330676293649) (lf 55530505150469) (lf 59930162520133) (lf 3277107)) (node (lf 7315234853) (lf 15906480325) (lf 139104127393965) (lf 12080930868))) (node (node (node (lf 11342520455) (lf 12885778496) (lf 11342520455) (lf 11342520455)) (lf 12953510057) (lf 9076798002144061571270) (lf 2056315)) (node (node (lf 47832446984211) (lf 131956831289446) (lf 47832446984211) (lf 47832446984211)) (lf 11732696719620923899950) (lf 53332690034775) (lf 9482770504547611443392)) (node (lf 55528894341157) (lf 56630687883271) (lf 60480052314150) (lf 3293511)) (node (lf 4228243471) (lf 14966989007) (lf 132507192058031) (lf 15435874339)))) (node (node (node (node (lf 1335429) (lf 15302197348) (lf 1335429) (lf 1335429)) (lf 132504104607919) (lf 123709085573265) (lf 16175194349)) (node (node (lf 7674566190327676371080) (lf 16107044931) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685107379) (lf 8255152219) (lf 141304224653501)) (node (lf 14698373275) (lf 35738356260897) (lf 140202699612375) (lf 3293453)) (node (lf 127005338427527) (lf 647235) (lf 1117024664420122792) (lf 3342687))) (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (lf 1482805) (lf 14698586323) (lf 2056439)) (node (node (lf 12013756563) (lf 138552693194836) (lf 12013756563) (lf 12013756563)) (lf 4362575917) (lf 68725987057755) (lf 141304358887647)) (node (lf 999903581619568782) (lf 1597507) (lf 123709890961617) (lf 3309863)) (node (lf 1433763) (lf 5436448837) (lf 62129722466349) (lf 9664225296))) (node (node (node (lf 13355786375) (lf 15772074038) (lf 13355786375) (lf 13355786375)) (lf 34638307680279) (lf 9003002018649834406036) (lf 16443416757)) (node (node (lf 5704687637) (lf 136354475212896) (lf 5704687637) (lf 5704687637)) (lf 1135012671898730668) (lf 123709890978005) (lf 141304358772929)) (node (lf 123708011454609) (lf 14295867589) (lf 59380406698052) (lf 3277119)) (node (lf 11611185293) (lf 8707854109071898083468) (lf 69826572574823) (lf 12886237248))) (node (node (node (lf 756683911430455428) (lf 138551351017536) (lf 756683911430455428) (lf 756683911430455428)) (lf 16711688373) (lf 9076798002144061472918) (lf 8523833435)) (node (node (lf 14429642899) (lf 16107044971) (lf 14429642899) (lf 14429642899)) (lf 140200686117051) (lf 69825498701903) (lf 3195139)) (node (lf 10773348923200854310916) (lf 15503909063) (lf 131407143297191) (lf 3244363)) (node (lf 12819226791) (lf 16040845519) (lf 140203773452463) (lf 1925283)))) (node (node (node (node (lf 1597575) (lf 16107503728) (lf 1597575) (lf 1597575)) (lf 132504104607889) (lf 123709085556881) (lf 1007715)) (node (node (lf 7674638256168252833928) (lf 16912449603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16845856923) (lf 4501428942933745877018) (lf 9445872513899808129212)) (node (lf 4093911061) (lf 35738289143856) (lf 14967038159) (lf 3293463)) (node (lf 1384615) (lf 876635) (lf 876643) (lf 3211631))) (node (node (node (lf 11074117765) (lf 136351522422836) (lf 11074117765) (lf 11074117765)) (lf 32988906012708) (lf 14698569875) (lf 2056403)) (node (node (lf 172051) (lf 126458199326806) (lf 172051) (lf 172051)) (lf 68723570810925) (lf 8389369947) (lf 9445881521099197104318)) (node (lf 532513) (lf 811075) (lf 8302034753247350751392) (lf 3244331)) (node (lf 1925307) (lf 7315497029) (lf 110016824881924623630434348) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 139650191573046) (lf 13356032135) (lf 13356032135)) (lf 34088551858198) (lf 1761367) (lf 16712130743)) (node (node (lf 98966046916740) (lf 15301697636) (lf 98966046916740) (lf 98966046916740)) (lf 35738356211759) (lf 139103322218709) (lf 141304224686273)) (node (lf 417827) (lf 15369543813) (lf 15906676933) (lf 3178821)) (node (lf 15906218125) (lf 7449747535) (lf 69826572574767) (lf 1597603))) (node (node (node (lf 112161729912964) (lf 14362001475) (lf 112161729912964) (lf 112161729912964)) (lf 136352328237236) (lf 136903762043093) (lf 16980599003)) (node (node (lf 14429905047) (lf 16912449643) (lf 14429905047) (lf 14429905047)) (lf 12953575599) (lf 12913288357932669026390) (lf 3293443)) (node (lf 125906229436549) (lf 127007486173319) (lf 15504023721) (lf 3178833)) (node (lf 1450033) (lf 62128917192783) (lf 8855513644349823500462) (lf 16912449571))))) (node (node (node (node (node (lf 155653) (lf 12215189558) (lf 155653) (lf 155653)) (lf 62126769446957) (lf 62127843418129) (lf 62129856716849)) (node (node (lf 113811198713999) (lf 15302418532) (lf 113811198713999) (lf 113811198713999)) (lf 4228358203) (lf 136904298930389) (lf 2072701)) (node (node (lf 2147663892) (lf 138554572243056) (lf 2147663892) (lf 2147663892)) (lf 12819292335) (lf 15101321435) (lf 3211529)) (node (lf 56628540137479) (lf 1777863) (lf 1974501) (lf 3342685))) (node (node (node (lf 872488965) (lf 105565196386356) (lf 872488965) (lf 872488965)) (lf 3959873587) (lf 5839167571) (lf 679987)) (node (node (lf 3025491222364862709779) (lf 123159530176596) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 68723839311931) (lf 16846151899) (lf 69827243532351)) (node (lf 414364153214615564) (lf 12953575585) (lf 53332690051105) (lf 3195173)) (node (lf 483375) (lf 1925325) (lf 2056427) (lf 3219847))) (node (node (node (lf 2617319431) (lf 13087719478) (lf 2617319431) (lf 2617319431)) (lf 12148170901) (lf 46734747664404) (lf 16980582645)) (node (node (lf 172037) (lf 138552827412566) (lf 172037) (lf 172037)) (lf 139101174472891) (lf 6510321741) (lf 141304359002337)) (node (lf 4362346513) (lf 1613893) (lf 6913040483) (lf 3211569)) (node (lf 7315267629) (lf 15906513101) (lf 132507057627309) (lf 1376291))) (node (node (node (lf 1188959098322862084) (lf 123158187999296) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12953510069) (lf 51682885648406) (lf 16577781943)) (node (node (lf 3691175943) (lf 139653278580836) (lf 3691175943) (lf 3691175943)) (lf 11732417495893935570990) (lf 1135030266232520908) (lf 9482770506747171700960)) (node (lf 1859747) (lf 1630279) (lf 60480052543558) (lf 3162439)) (node (lf 4228243495) (lf 7449731087) (lf 110621361578709332567638062) (lf 15033172003)))) (node (node (node (node (lf 9518817198302440767492) (lf 14228455508) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11216124826914795126800) (lf 15101206735) (lf 508967238280806448)) (node (node (lf 26940249612297) (lf 1925187) (lf 26940249612297) (lf 26940249612297)) (lf 4228341787) (lf 1794139) (lf 68727664902204)) (node (node (lf 1269787) (lf 139654889193596) (lf 1269787) (lf 1269787)) (lf 9371810785588751548590) (lf 140202833862863) (lf 3326217)) (node (lf 127004935774343) (lf 630851) (lf 2040049) (lf 3277151))) (node (node (node (lf 2483134469) (lf 117659824472116) (lf 2483134469) (lf 2483134469)) (lf 12148170899) (lf 5839151123) (lf 2007267)) (node (node (lf 14161191059) (lf 15772319828) (lf 14161191059) (lf 14161191059)) (lf 35738221977645) (lf 9224371956933029675162) (lf 69827176415294)) (node (lf 12819112087) (lf 17248559281) (lf 53332622934048) (lf 3211559)) (node (lf 1433773) (lf 1925339) (lf 62129722662957) (lf 11275468816))) (node (node (node (lf 4765048839) (lf 125356540198966) (lf 4765048839) (lf 4765048839)) (lf 9002857884217955877012) (lf 121510330671253) (lf 16980549813)) (node (node (lf 5704425477) (lf 15033262176) (lf 5704425477) (lf 5704425477)) (lf 139101174472877) (lf 8389369941) (lf 141304358969537)) (node (lf 12953329809) (lf 55531042021381) (lf 59930162520101) (lf 3309875)) (node (lf 7315365933) (lf 15906611405) (lf 8855504637150434525356) (lf 12214255651))) (node (node (node (lf 9731907717) (lf 15772155968) (lf 9731907717) (lf 9731907717)) (lf 16711688375) (lf 8191327264458147414166) (lf 8523849851)) (node (node (lf 47832446984199) (lf 136354877866086) (lf 47832446984199) (lf 47832446984199)) (lf 11732696719070832541742) (lf 69825498701915) (lf 9482761497348356702400)) (node (lf 55528357404677) (lf 12027664488512300269574) (lf 495452590436827174) (lf 3342663)) (node (lf 7449600047) (lf 16040730831) (lf 140203907735759) (lf 15436374118)))) (node (node (node (node (lf 1597573) (lf 15436415078) (lf 1597573) (lf 1597573)) (lf 106114751766673) (lf 15101206733) (lf 17248952559)) (node (node (lf 7674638247921714299016) (lf 16107724912) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685107355) (lf 6376087635) (lf 9445872513900345131228)) (node (lf 119859250946194) (lf 35738356162593) (lf 14967070935) (lf 3326221)) (node (lf 127005875298439) (lf 745551) (lf 1925227) (lf 3178861))) (node (node (node (lf 9463472261) (lf 12080472116) (lf 9463472261) (lf 9463472261)) (lf 33538661834789) (lf 14295916691) (lf 2023635)) (node (node (lf 14161240211) (lf 139652204838996) (lf 14161240211) (lf 14161240211)) (lf 68723839311917) (lf 6510321755) (lf 9445881521099734106334)) (node (lf 999903581619536014) (lf 565315) (lf 141302345474265) (lf 3326247)) (node (lf 1532079) (lf 6241787981) (lf 68726792429645) (lf 13087408144))) (node (node (node (lf 10134610055) (lf 131953610063926) (lf 10134610055) (lf 10134610055)) (lf 30239992635415) (lf 9002984002601856041108) (lf 9298276040562678857908)) (node (node (lf 46732801122309) (lf 138553498501216) (lf 46732801122309) (lf 46732801122309)) (lf 1564735) (lf 139103322218715) (lf 141304224751841)) (node (lf 1335331) (lf 13758931077) (lf 59380406698020) (lf 3309887)) (node (lf 15906218149) (lf 1695823) (lf 62129856897103) (lf 548899))) (node (node (node (lf 1155085) (lf 139650862661696) (lf 1155085) (lf 1155085)) (lf 16711590057) (lf 9076798001593970114710) (lf 8523833403)) (node (node (lf 118209782145171) (lf 16108052592) (lf 118209782145171) (lf 118209782145171)) (lf 106115691372719) (lf 69825364451415) (lf 3227907)) (node (lf 99517145063557) (lf 14430036103) (lf 9076870067985174806694) (lf 3260747)) (node (lf 16040452263) (lf 16040714383) (lf 131407143362735) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 16644374648) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 16175079633) (lf 1007699)) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (lf 9224227824150620029082) (lf 14967087323) (lf 9335178535360133824700)) (node (lf 6241624097) (lf 35738289143840) (lf 17114587351) (lf 3326231)) (node (lf 1450153) (lf 12175328519692063703106) (lf 1007723) (lf 3285391))) (node (node (node (lf 11074183301) (lf 138550545711156) (lf 11074183301) (lf 11074183301)) (lf 32988906012692) (lf 1744981) (lf 2056371)) (node (node (lf 3556941843) (lf 14362173526) (lf 3556941843) (lf 3556941843)) (lf 8389107765) (lf 53332555767885) (lf 9445881518900173848766)) (node (lf 794657) (lf 1614019) (lf 9445746397716005191840) (lf 3260715)) (node (lf 1053944579064430754) (lf 5167947789) (lf 110016824868412175078228012) (lf 126453501706256))) (node (node (node (lf 7305658333200028598407) (lf 12885450816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239925518358) (lf 52232641470535) (lf 17114783975)) (node (node (lf 116558232961156) (lf 15772450916) (lf 116558232961156) (lf 116558232961156)) (lf 69823350956087) (lf 139103322218701) (lf 141304224555201)) (node (lf 811043) (lf 125908377247941) (lf 9003074083391570215076) (lf 3195205)) (node (lf 1433647) (lf 6375989319) (lf 69826438291535) (lf 14227767331))) (node (node (node (lf 1215997189231337478) (lf 14362894422) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 136351657132200) (lf 15101272279) (lf 16980598971)) (node (node (lf 118209782145159) (lf 16913358972) (lf 118209782145159) (lf 118209782145159)) (lf 140200686117039) (lf 12913288357932669026382) (lf 3318163)) (node (lf 6641602578041397330052) (lf 127008023044231) (lf 1974503) (lf 3211601)) (node (lf 35737416622097) (lf 53331750412305) (lf 9372022478413690945710) (lf 16912769148))))) (node (node (node (node (node (lf 548869) (lf 12886278208) (lf 548869) (lf 548869)) (lf 62125695672337) (lf 62128917192721) (lf 62129722499121)) (node (node (lf 26939175837705) (lf 15435874371) (lf 26939175837705) (lf 26939175837705)) (lf 4094124083) (lf 16711885013) (lf 68727731888189)) (node (node (lf 1476558856) (lf 139654083887216) (lf 1476558856) (lf 1476558856)) (lf 140200551833775) (lf 123710025162959) (lf 3227913)) (node (lf 10846928735012479320070) (lf 1777873) (lf 16175112361) (lf 3162463))) (node (node (node (lf 1409359877) (lf 12080144436) (lf 1409359877) (lf 1409359877)) (lf 3691405331) (lf 6107603027) (lf 67076786634802)) (node (node (lf 10134659219) (lf 125358553464916) (lf 10134659219) (lf 10134659219)) (lf 4094124085) (lf 14967070875) (lf 69826438225983)) (node (lf 414364152811913228) (lf 17248559295) (lf 53332689952801) (lf 3227941)) (node (lf 876591) (lf 1695939) (lf 1941613) (lf 3342715))) (node (node (node (lf 4764803079) (lf 116560447045686) (lf 4764803079) (lf 4764803079)) (lf 12685058213) (lf 50583239688212) (lf 16712114389)) (node (node (lf 434197) (lf 139652339056726) (lf 434197) (lf 434197)) (lf 139100906021045) (lf 8389402717) (lf 141304359002305)) (node (lf 6509830161) (lf 55531042086981) (lf 8634112179769926238370) (lf 3244337)) (node (lf 4094009381) (lf 14027432077) (lf 139104127590605) (lf 1376419))) (node (node (node (lf 92918464454791) (lf 125357211287616) (lf 92918464454791) (lf 92918464454791)) (lf 12282405033) (lf 47834259308566) (lf 16577650871)) (node (node (lf 5838659591) (lf 15435915366) (lf 5838659591) (lf 5838659591)) (lf 11732696719620923932726) (lf 1135028616763703500) (lf 9482770506747171700928)) (node (lf 1351717) (lf 56630687948871) (lf 60480052543526) (lf 3211591)) (node (lf 3154436111) (lf 4058707078566841466894) (lf 140203907735783) (lf 15033720928)))) (node (node (node (node (lf 1106053) (lf 14362673238) (lf 1106053) (lf 1106053)) (lf 97318524493969) (lf 14027448465) (lf 62129789599792)) (node (node (lf 44533509398537) (lf 1597547) (lf 44533509398537) (lf 44533509398537)) (lf 8254906427) (lf 6376104027) (lf 68727664771132)) (node (lf 1270064576834265106) (lf 1581121) (lf 15101321423) (lf 3178765)) (node (lf 100617059360903) (lf 745549) (lf 1974441) (lf 3293535))) (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (lf 12282388627) (lf 102157552558725185994768402) (lf 2007251)) (node (node (lf 10403111059) (lf 131955623329876) (lf 10403111059) (lf 10403111059)) (lf 4362575925) (lf 1810525) (lf 69826371108926)) (node (lf 14966595735) (lf 17248559265) (lf 53332622835744) (lf 3227943)) (node (lf 1417379) (lf 1053962173398220994) (lf 68727060930637) (lf 98965710602256))) (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 1499191) (lf 9003002018649834406084) (lf 16443547861)) (node (node (lf 5704687637) (lf 15772418144) (lf 5704687637) (lf 5704687637)) (lf 139100905971885) (lf 8389369933) (lf 141304358904033)) (node (lf 15100813457) (lf 11953868503918561476612) (lf 55531981545509) (lf 3277117)) (node (lf 11879686285) (lf 14832738445) (lf 9298240007368015970476) (lf 12215148598))) (node (node (node (lf 11342520453) (lf 131954281152576) (lf 11342520453) (lf 11342520453)) (lf 16711606441) (lf 9076798002144061571222) (lf 8389615707)) (node (node (lf 10256777044238822162438) (lf 138553901154406) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 106115691405495) (lf 53332690001999) (lf 3162371)) (node (lf 55528894275589) (lf 12027736546106338197510) (lf 16040911047) (lf 3162443)) (node (lf 4058562945784431820814) (lf 14966972615) (lf 140203907735727) (lf 1925155)))) (node (node (node (node (lf 1204359) (lf 1376363) (lf 1204359) (lf 1204359)) (lf 132504104607917) (lf 14027432081) (lf 16175194321)) (node (node (lf 7674638256168252850316) (lf 16643981379) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819325083) (lf 8255168603) (lf 9445872513900345131196)) (node (lf 4093911067) (lf 35738221944865) (lf 17114587355) (lf 3293455)) (node (lf 6715398561535624495238) (lf 876623) (lf 893035) (lf 3309933))) (node (node (node (lf 10000343173) (lf 15772057652) (lf 10000343173) (lf 10000343173)) (lf 29140480991253) (lf 14698602707) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8389140541) (lf 68725718605909) (lf 9445881521099734106302)) (node (lf 1318945) (lf 581699) (lf 141302345474257) (lf 3162411)) (node (lf 1925295) (lf 7315529805) (lf 68726792429613) (lf 116557896908816))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 34638307581975) (lf 9003002017000365523092) (lf 17114800375)) (node (node (lf 117110136283283) (lf 139653010145376) (lf 117110136283283) (lf 117110136283283)) (lf 35738356244535) (lf 139103053766869) (lf 141304224751809)) (node (lf 303139) (lf 15369674949) (lf 55531914428452) (lf 3326271)) (node (lf 12684992653) (lf 5436465223) (lf 62129856897071) (lf 1597475))) (node (node (node (lf 5167521805) (lf 14227767363) (lf 5167521805) (lf 5167521805)) (lf 16711688361) (lf 123709622509781) (lf 114248139091603012690067514)) (node (node (lf 12282159239) (lf 16643981419) (lf 12282159239) (lf 12282159239)) (lf 12953575607) (lf 69825364418639) (lf 3252619)) (node (lf 125906229469349) (lf 15503777927) (lf 16175128805) (lf 3293515)) (node (lf 16040583343) (lf 8781650092566125265038) (lf 140203773255855) (lf 16107462768)))) (node (node (node (node (lf 1597587) (lf 16912810108) (lf 1597587) (lf 1597587)) (lf 3691421747) (lf 15101206673) (lf 1007667)) (node (node (lf 3422724115) (lf 17046683715) (lf 3422724115) (lf 3422724115)) (lf 1548349) (lf 14832853203) (lf 9445872510601273245884)) (node (lf 270233571573268492) (lf 292768064666468384) (lf 17114587343) (lf 3244315)) (node (lf 385069) (lf 1695949) (lf 1941739) (lf 3342703))) (node (node (node (lf 13221666949) (lf 139650057355316) (lf 13221666949) (lf 13221666949)) (lf 29140413874196) (lf 51132995510293) (lf 1859795)) (node (node (lf 5704425491) (lf 15772336214) (lf 5704425491) (lf 5704425491)) (lf 8389107757) (lf 68725987057749) (lf 9408965512754617893054)) (node (lf 4362346513) (lf 1630403) (lf 9445746397716005126304) (lf 3309867)) (node (lf 1417261) (lf 7315628109) (lf 139104396091621) (lf 15771762704))) (node (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (lf 34088551759894) (lf 47834326425623) (lf 17114783959)) (node (node (lf 1237015) (lf 131956697071716) (lf 1237015) (lf 1237015)) (lf 69823350956079) (lf 139103053717709) (lf 141303956250849)) (node (lf 1351843) (lf 117111747289221) (lf 1892455) (lf 3227973)) (node (lf 3288719399) (lf 7449731143) (lf 69826438291503) (lf 14228414548))) (node (node (node (lf 9731956871) (lf 15033172035) (lf 9731956871) (lf 9731956871)) (lf 136352328237224) (lf 136904298930391) (lf 17114816731)) (node (node (lf 2214780949) (lf 17046683755) (lf 2214780949) (lf 2214780949)) (lf 17114341567) (lf 12913288357382577635406) (lf 3326211)) (node (lf 1368103) (lf 8486466157489704943750) (lf 16175128745) (lf 3342673)) (node (lf 62126769446959) (lf 62127843434513) (lf 1974385) (lf 17046683683))))) (node (node (node (node (node (lf 155655) (lf 1376323) (lf 155655) (lf 155655)) (lf 62126769446929) (lf 12396644407632502292496) (lf 62129789829200)) (node (node (lf 44531361882121) (lf 15436636262) (lf 44531361882121) (lf 44531361882121)) (lf 8254890043) (lf 16711950553) (lf 68726792364093)) (node (node (lf 2147663880) (lf 138555109113976) (lf 2147663880) (lf 2147663880)) (lf 17114325175) (lf 140202833862871) (lf 3260681)) (node (lf 10847144907794593103878) (lf 972891882010476680) (lf 2040037) (lf 3211615))) (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (lf 92484965266054652776169490) (lf 5704933395) (lf 2023669)) (node (node (lf 10403094675) (lf 126458065109076) (lf 10403094675) (lf 10403094675)) (lf 68723570860085) (lf 14698569883) (lf 69827176546398)) (node (lf 414364153214566412) (lf 12953559201) (lf 53332555735073) (lf 3309861)) (node (lf 876603) (lf 1794255) (lf 68727060930661) (lf 9663963152))) (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 12685058197) (lf 121510330785989) (lf 16980549861)) (node (node (lf 696341) (lf 125359358771296) (lf 696341) (lf 696341)) (lf 106115557138605) (lf 68725718556749) (lf 141304358969585)) (node (lf 6510092321) (lf 46734412128261) (lf 1876069) (lf 3326257)) (node (lf 3020201997) (lf 14832738501) (lf 139104127590573) (lf 12080021539))) (node (node (node (lf 9731907719) (lf 126456722931776) (lf 9731907719) (lf 9731907719)) (lf 16711606453) (lf 51682885550102) (lf 2039929)) (node (node (lf 5838921751) (lf 15772467302) (lf 5838921751) (lf 5838921751)) (lf 11732696719620923932718) (lf 1826911) (lf 9482770506747171569856)) (node (lf 29140078338053) (lf 56630151012359) (lf 56631426072614) (lf 3227975)) (node (lf 7449468967) (lf 14027448519) (lf 132507192058063) (lf 15302156388)))) (node (node (node (node (lf 1204357) (lf 15033761888) (lf 1204357) (lf 1204357)) (lf 106114751783057) (lf 132506252353743) (lf 62129655382064)) (node (node (lf 44533509529617) (lf 1925315) (lf 44533509529617) (lf 44533509529617)) (lf 12819341499) (lf 6241869907) (lf 68726725247036)) (node (lf 14698111123) (lf 35738356260913) (lf 17114603743) (lf 3244301)) (node (lf 127005875364007) (lf 876621) (lf 2039977) (lf 3318163))) (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 6863008549520194945170) (lf 14430150867) (lf 2007219)) (node (node (lf 12013723795) (lf 136353669906516) (lf 12013723795) (lf 12013723795)) (lf 68723839311925) (lf 53332555817045) (lf 572024230268092478)) (node (lf 999903581619568790) (lf 9445602264933595480224) (lf 53332488618016) (lf 3260711)) (node (lf 1925293) (lf 1679437) (lf 68727060930605) (lf 100065222246416))) (node (node (node (lf 11208302727) (lf 12214689846) (lf 11208302727) (lf 11208302727)) (lf 34638307680295) (lf 8117540287063797563540) (lf 16443547829)) (node (node (lf 3556941829) (lf 131956428636256) (lf 3556941829) (lf 3556941829)) (lf 864795044787683500) (lf 105181121531399715726983244) (lf 141304358904001)) (node (lf 15101075617) (lf 11953940561512599404548) (lf 59930162274341) (lf 3211583)) (node (lf 15906250925) (lf 15906480269) (lf 1957999) (lf 12885426211))) (node (node (node (lf 11342585993) (lf 136352327729216) (lf 11342585993) (lf 11342585993)) (lf 12953493673) (lf 9076770979996205891734) (lf 8389615675)) (node (node (lf 12282159251) (lf 139653412798566) (lf 12282159251) (lf 12282159251)) (lf 12953575611) (lf 69825498701911) (lf 3187075)) (node (lf 10773132750418740527108) (lf 14430101703) (lf 131407143526599) (lf 3195211)) (node (lf 16040468655) (lf 16040714439) (lf 140203773452495) (lf 1335403)))) (node (node (node (node (lf 1335431) (lf 1925288) (lf 1335431) (lf 1335431)) (lf 132504104607913) (lf 132506252353741) (lf 9445818464107209818288)) (node (node (lf 7674638256168252850312) (lf 16644595832) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550824091) (lf 6376087579) (lf 9445872513900345000124)) (node (lf 6241624091) (lf 292768064666468384) (lf 140202699579599) (lf 3277079)) (node (lf 8486285992611741450374) (lf 745539) (lf 909419) (lf 3342701))) (node (node (node (lf 10000375941) (lf 131953475846196) (lf 10000375941) (lf 10000375941)) (lf 33538661720085) (lf 14430134419) (lf 2056419)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 4094074925) (lf 6241869909) (lf 9445881521099733975230)) (node (lf 270353) (lf 680003) (lf 9445746397716005191888) (lf 3195179)) (node (lf 1532067) (lf 6241755205) (lf 110016382146554406048989228) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (lf 34088551858214) (lf 9003002018649834291348) (lf 16712130775)) (node (node (lf 117110136283269) (lf 126459138850916) (lf 117110136283269) (lf 117110136283269)) (lf 69823350956091) (lf 123709890928845) (lf 141304224686305)) (node (lf 319523) (lf 14295801989) (lf 59380406452260) (lf 3350935)) (node (lf 15906349229) (lf 6376005711) (lf 69826572574799) (lf 1335363))) (node (node (node (lf 9887797121270329483268) (lf 14228676692) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 105565331554472) (lf 14564384981) (lf 17114833147)) (node (node (lf 14429642887) (lf 16644923512) (lf 14429642887) (lf 14429642887)) (lf 140200686117047) (lf 12913153249393756520526) (lf 3260675)) (node (lf 125906229502117) (lf 118211393151111) (lf 1892581) (lf 3342667)) (node (lf 16040452239) (lf 1712209) (lf 9372026984762366017710) (lf 16644333688)))) (node (node (node (node (lf 873787397950718084) (lf 17047027838) (lf 873787397950718084) (lf 873787397950718084)) (lf 3959857203) (lf 16174948497) (lf 811091)) (node (node (lf 1812127763) (lf 17047249022) (lf 1812127763) (lf 1812127763)) (lf 35738222026805) (lf 16846135515) (lf 2089087)) (node (lf 414348759649124364) (lf 35738289045536) (lf 1843297) (lf 3293467)) (node (lf 483373) (lf 1679555) (lf 1958123) (lf 3252619))) (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (lf 270245118056103956) (lf 50583239802948) (lf 1728691)) (node (node (lf 3556941843) (lf 131955757547606) (lf 3556941843) (lf 3556941843)) (lf 95509714830349899919687724) (lf 6510321749) (lf 141304359002361)) (node (lf 6509830161) (lf 1728707) (lf 9445746397715736690848) (lf 3326251)) (node (lf 3288703013) (lf 14027432133) (lf 139104396091597) (lf 136349106503696))) (node (node (node (lf 1140924423) (lf 116561118134336) (lf 1140924423) (lf 1140924423)) (lf 105015642742935) (lf 52232641372183) (lf 17114783927)) (node (node (lf 3691175955) (lf 136354743648356) (lf 3691175955) (lf 3691175955)) (lf 69823216705591) (lf 9298167940976811344076) (lf 141303956119745)) (node (lf 1368227) (lf 125907840311429) (lf 56631493189671) (lf 3293509)) (node (lf 4228259887) (lf 5302181903) (lf 69826438094895) (lf 14362001443))) (node (node (node (lf 11745239183) (lf 15033983072) (lf 11745239183) (lf 11745239183)) (lf 136352328220840) (lf 16711885015) (lf 17114816699)) (node (node (lf 17593662603272) (lf 17047576702) (lf 17593662603272) (lf 17593662603272)) (lf 140200551866551) (lf 123710025195735) (lf 3350935)) (node (lf 30239724199943) (lf 14564253893) (lf 2040039) (lf 3277139)) (node (lf 62125695688721) (lf 62128917192781) (lf 62129856946257) (lf 17046986878))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118233ac59b0ce9 0x1aaa486c36509da 0x108c231490f8cd6 0x1a2430d843e9223) (w 0xbc417d81ba9227 0x245e30d86aa922b 0x1a6248cc6d10a81 0x8ea34cc69d0c52)) (q (w 0x246e10e869d819a 0x247632e851708d1 0x5c248fc0cd0205 0x2c37686ef0e42) (w 0x248e07381029243 0x1aca492c5d10d51 0x962493c6330c72 0x188c23149298c3a))) (q (q (w 0x115c316844e9257 0x1a4c31c8450889f 0x87412c44578c92 0x192433b8692925b) (w 0x24c62118440925f 0x11c2499c65d08d9 0xdbc235c46b0c66 0xd5c22949358a0a)) (q (w 0x8ea49cc0d7126f 0x24f6156893b818a 0x1e6c397493f8c46 0x250630f85628e5f) (w 0x53c438494388c2 0xbe40dd494591a6 0x150c2b142ef85de 0x19dc3628696928f)))) (q (q (q (w 0x23440a7886e9293 0x1b2c35f88709297 0x242c36a8872929b 0x1e8c3b7494d929a) (w 0x254633b8696929f 0x254e164864b1291 0x53c28786d10a75 0x255e2c7883892ab)) (q (w 0xb3434b49599002 0x24ca4adc6c30cee 0x20a441e842f0a36 0xbf435b495d9056) (w 0x2424362886e92bf 0x21924a6c94d120e 0x219a4b0c8050b12 0x11ba4b1c8050b02))) (q (q (w 0x19ac353496586e2 0x25a610e823c92cf 0x1a9a4b5c50908d9 0x25be230896d8c36) (w 0x110a4b8c3510899 0x19ac35449738846 0x25de33b869492eb 0x197428d837308e1)) (q (w 0x25e61b9846a88e3 0x19ac4bdc2db0d55 0x203c2c788d092fb 0x2606283897892ff) (w 0x25420c5c18b00b5 0x79412b49838d86 0xd4422741e583d2 0x2616169831e83d3))))) (q (q (q (q (w 0x261e25685a50d35 0x187410f86a705d5 0x262e2de86989313 0x22ba37dc6fb0e31) (w 0x20a238cc6430c92 0x1dd24c6c64b0c92 0x6a41cd873d0f1e 0x167c2f681ba931f)) (q (w 0x25ba4c8c2c30596 0x7a1efc3df07c6 0x192434b43e386e6 0x264e164869692df) (w 0xa7434b49958c96 0x265e08f811d095a 0x1cfe0d486ff0e7d 0x6ea4ccc2fd0265))) (q (q (w 0x1744356499b8cf6 0x267e273852c933b 0x7a38dc6ff0e35 0x25a244bc7f7112e) (w 0xdcc23749a1804e 0x269616d831e9347 0x115217fc2ff0375 0xf8a4d3c24b0c7e)) (q (w 0x19c435543e3867a 0x26ae33c84aa9353 0x110a4d6c4db0a6d 0x1cf40d449af8c46) (w 0x192426c89828e7b 0x26ce250853a9363 0x150c4dac5d10ac5 0x53c2878998936f)))) (q (q (q (w 0x26e626281269333 0x26ee26282bb0d19 0x19024dec5a70d1d 0x19ac34649bf893e) (w 0x270e273897a9383 0x1cd24e2c2db04ad 0x1dc0d4870d0f42 0x2726311823a938f)) (q (w 0x17841cd894f0f31 0x272e33b86b28f33 0x1ce44e6c79f0de5 0xb340dd49cf8016) (w 0x27343b842c5858a 0x14a24e6c39b0016 0x87411c49d18982 0x27563cf877093a7))) (q (q (w 0x11824ebc6190aa5 0x188412b49d989de 0x277610e825693b7 0x154237ec6ff0df9) (w 0x1a2237fc43f0c3e 0x19e432049df8cd6 0x278e068844093c3 0x51c29549e5897e)) (q (w 0x9d613a880c93cf 0x27a642585a710a5 0x202a33fc67f0375 0x16bc34549eb890a) (w 0x27be300868a93db 0x2a4f8c4050a59 0x1102379c6f50de6 0x1a3237ac23d0c46)))))) (q (q (q (q (q (w 0xabc34649f3853a 0x27de06e810293eb 0xc7a4fcc3b90d11 0x3344b449fb83f2) (w 0x273e4e781a893fb 0x3344ffc61d0475 0x6a24fac9f5055e 0x186c34447398e72)) (q (w 0x18642a84a018882 0x1dc63b8839a9407 0x1a32160c2c10375 0x281e21f8a058c36) (w 0x8f2504c4bf0889 0x18744bd4a0b819a 0x283e30e86aa941b 0x1bb637786ed0015))) (q (q (w 0x14aa508c4bf0881 0x4ec2954a13897e 0x285e17b86b4942b 0x19fa50cc0dd08cd) (w 0x145435e467f8b46 0x1c040314a1b8cfa 0x2dc08146ef8dde 0x1db250fc0dd143b)) (q (w 0x1ad2377c39b0dde 0x18743534a218cee 0x289610e825a9447 0x96a513c6030a59) (w 0x1a22514c4650c46 0xc1c35e4a2b8b4e 0x28be0648108945b 0x8ec518c61d0d19)))) (q (q (q (w 0x28d605b84549467 0x28de40684ef103d 0x28e6219822d0c81 0x28ee06884bf1261) (w 0x11b251ec2bb0d39 0xae43454a3f885e 0x253c3c34a418b5e 0x290e27e894f8736)) (q (w 0xb02522c2070f5d 0x142429c42c1858e 0x291e1a1844e858f 0xc82524c5a50c11) (w 0x1a32525c2b50272 0x293e15d8a4d8996 0x344528c4cb1261 0x25064a0846494a7))) (q (q (w 0x25a52ac0c714a1 0x17443534a5780fe 0x296e265844094b3 0x11a252ec5f10375) (w 0x11ba52fc43509fe 0x298633280f3086e 0xb02531c0f3112d 0x1ada532c2c911f6)) (q (w 0x150c2b24a678a1e 0x1d6e3d1875a94d3 0x14da526c66b1499 0x17744c74a6b89ca) (w 0x187c2b34a6d8bb6 0x29c62e88a6894df 0x1502539c6190ac5 0x29de26d8a758826))))) (q (q (q (q (w 0x14fa53cc2490ab5 0x169c3454a7b8a12 0x29be537846494fb 0x28fa53fc3630acd) (w 0xd0c2aa4a3f88ea 0x97c02a81949503 0x1744453405583e2 0x19842b94195915a)) (q (w 0x97e1e1854083e3 0x11aa37ec6fd0015 0xc1417f4a838a0e 0xc16265868e85ff) (w 0x24ca542c5cf0d69 0x17443044a878a0e 0x2a2e2e786bc9513 0x150c2b34a8d85a6))) (q (q (w 0x2a4604083f4951f 0x6ea549c4d908a1 0x296a54ac2cb0586 0xad442b4a9781a2) (w 0x1adc2f6867e9533 0xad44764a9b8d76 0xe6c4ea875c953b 0x156a54fc34f13ab)) (q (w 0x1ada550c6930c6e 0x2a8e33f81bb0602 0x1ae635c86310d75 0x8ba02ac15f00a9) (w 0x168c340422f82c2 0x17ee2cf85fa8d03 0x17e21bec33d06f9 0x167c2fb45f98b3e)))) (q (q (q (w 0x15161a085448bef 0x65a35dc47b1269 0x16742e5419782be 0x17362ce85cc8b97) (w 0x16ea0bdc15d02f5 0x16542dc45bb8b2a 0x16de2ca85b68b73 0x61a0c2c1570309)) (q (w 0x564113418782ae 0x10b619b842c844f 0xdaa1a7c333069d 0xcd41b6436b866a) (w 0x5be0aa816e86db 0xd322f1c5970bc5 0x165c2f0434d8666 0x5c60aa81708bc3))) (q (q (w 0x260249ac64b12b5 0x3dc238495b88f6 0x26063238aa088e3 0x29b21efc4f507bd) (w 0x8744c44a6d8b2e 0x24860aa89209313 0x2a37cc6f90015 0x1bdc00546f18de2)) (q (w 0x1bde39a81a88017 0x6a239ac7370351 0x1d2411341a98e76 0x89e3a582268e6f) (w 0xe6a39dc76d0735 0x1dcc1cd47498ede 0x1db63ba839a8e97 0x10b21cdc7770735))))))) (q (q (q (q (q (q (w 0x1e9433a442d8efe 0x1d8e3d087628ceb 0x1bda3b7c7a10f09 0x1e8439d46f78f42) (w 0x1c8e3d187228e77 0x1cd2378c7a30de1 0x1e8c3a447358f46 0x1c163cf87048e93)) (q (w 0x1cb2392c79f0e49 0x1e7c3ae472d8f3e 0x1d9e3cf87668ebb 0x2a383c79b0e0d) (w 0x1e6c0d4400b8f36 0x1d2e3cd874a8353 0x1c42384c78f0e11 0x1e3c38a47118f1e))) (q (q (w 0x1c7e3c7871e8e2b 0x1da23afc78f0ebd 0x1e3c3c647698f1e 0x1be63c786f88ee7) (w 0x1d523b6c78f0ed9 0x1d5c39447558eae 0x1cce3ab87328e53 0x1c4a385c7570e15)) (q (w 0x1d5c3a347138eae 0x1d5e447801e8e8f 0x7a1d2c3a5003d 0xcec00f433f867e) (w 0x1dd63ea801e8677 0x7a3bbc88d003d 0xcf400f43318662 0xd061a0801e867b)))) (q (q (q (w 0x7a1cfc39f003d 0x202400f43a98752 0x1e16441801e8eff 0x7a3c6c877003d) (w 0x226c00f478f90ba 0x1e7e44f801e8f37 0x7a3d0c893003d 0x210c00f47a390f6)) (q (w 0x1f56443801e8f4b 0x7a404c87f003d 0x1ecc00f4827904e 0x7600e83ac803f) (w 0xeb23d9c7d90759 0x641d640138026 0xeb63f887b28033 0x15123abc7f10ead))) (q (q (w 0x54c3ba454582c6 0x1dde3f787768eeb 0xd02198c7d70661 0x1f143bf434182c6) (w 0x1e163f387848eff 0x1e3a3c6c7dd0f19 0x1fec3cd478f8fa2 0x1e7e3ff879e8f37)) (q (w 0x1e8a3d0c7f50f41 0x1f343d247a38fc2 0x1ece3f587d48f4b 0x209a3eac7e51011) (w 0x1ea400f47d98f92 0x1ea6310823c803f 0x202634785a50ab5 0x113c2198357067d))))) (q (q (q (q (w 0x209e32484d908a2 0x210e110821f139d 0x4c00c801d112d 0xab4190485d91ee) (w 0x21ee0eb869690ef 0xf2431c887f8b96 0x115c3248451089e 0x87411d488389b2)) (q (w 0x20dc2e88830910f 0x223e103831e911b 0x14da43fc87f0d25 0xf2443f4893881e) (w 0x19244978677089a 0x1d641a6489b89b2 0x154c30c8688913f 0x109c21289cc91ef))) (q (q (w 0x2a860e985ca939f 0x266a552c9af0475 0x266e34c8697039e 0x6ea553c6770d6d) (w 0x1bca109c213041e 0x13ac4d44aa981be 0xfe41ff839a9353 0x2ab62d486069557)) (q (w 0x261e29789870c1d 0x2abe2ca85970c11 0x12fc558c0c70881 0x3b400587169567) (w 0x1db43ca85ba8e2f 0x2ade1128258956b 0x4d44fb4ab981be 0x2af6275852a9577)))) (q (q (q (w 0x146c5534abf895e 0x19745534ac18cba 0x2b162d289769587 0x68e17281a305d1) (w 0x1a5a172c62304b1 0x20404a42e98cf6 0x146c17e8ac2958f 0x12cc55e4ac98d8a)) (q (w 0x2b2e23b8450957b 0xcc2566c4e70d55 0x1a5a567c0d501ae 0xdbc48e4ad18796) (w 0x2b5626e897095a7 0x11a405380d707c5 0x135428884ab08a2 0x11dc5698ad510ba))) (q (q (w 0x19dc21787f70c96 0x35c2284ad78cba 0x1464289885c95b3 0x199407c846d15b7) (w 0x2b76217847715aa 0x1e3a56fc0b90df1 0x2b860098019003a 0x1e7a571c61d04ad)) (q (w 0x2b9647f80130032 0x1102573c6c5154d 0x16943034ae9895a 0x2bb617e832e95d7) (w 0x2aa2577c3ff0a5d 0x3dc4bc4aa981c6 0x2bc62d3855092f3 0xccc19c88811132)))))) (q (q (q (q (q (w 0x2bd625e852e95e7 0x16542cd868b11f1 0x2be63358a7c95ef 0x2bee2d384bd11ed) (w 0xa0c17381a90ea1 0x2bfe17b86bc95fb 0x268a580c59b0d11 0x88c31249a381ee)) (q (w 0x2c16337868c9607 0x197435e4b078552 0x2c2e17e86bc9613 0x225a49cc6511271) (w 0x298a586c0f101ee 0x7843544a6381f6 0xccc21f4b0f83be 0x7843564b11866e))) (q (q (w 0x1b144bb4b1383be 0x7745718b0e962b 0x1b3c5764ae383be 0x2c6637b8740962f) (w 0x102458dc73b0ef1 0x19841b88468963b 0x2c860e185b8963f 0xbc1a686fd0ec1)) (q (w 0x11dc2364b238666 0xc1c5534b25885e 0x2ca62cc8552964f 0x57c2cf81f30589) (w 0x77c0ee825c9657 0x2c062ca8b00965b 0x2c12597c1c10d1d 0x52c58b4b058546)))) (q (q (q (w 0xec45018688962f 0x1242b34b318b66 0x7840ee8a689667 0x2cde2a18552966b) (w 0x11042228345139d 0xf842b14b399622 0x2cca59ec3db1677 0x146c35b4b33808e)) (q (w 0x2cfe33b83070cba 0xd323a2c6f30e89 0x150c2a84b418762 0xe4c1c684089687) (w 0xedc1de85568813 0x1dc405c86f2968b 0x2d2617186a8968f 0x226444886d910b5))) (q (q (w 0x2b2e2178aca9697 0xb24125863b0d2d 0x1cfc3cb4b4d8c96 0x1a9a590c5951642) (w 0x1aaa5a7c59b0b2e 0x21b25a8c2d70ce6 0x2c8a5a9c6c10d8a 0xef42a84b55887a)) (q (w 0x2d6632888b096af 0x1a4a5adc5431665 0xf643534b5d8b4a 0x2ca25afc4f10a5a) (w 0x7043454b298b2a 0xb5c18d4b618b6a 0x152e2a5862496c7 0x2d825b2ca030d15))))) (q (q (q (q (w 0x1e125b0c5b513ae 0x2d9e009801d0032 0x2592597c1c3165d 0x2d625b4c42f08ee) (w 0x35c3cd4b598c96 0xb243fd8a6496d7 0x2db607c826094cb 0x3745b7c4e708d5)) (q (w 0x2b864358ae096e3 0x2dce1d883b50dfd 0x15425b7c36316dd 0x1aa25bac5950b32) (w 0x2c9443a4b778ce6 0x114c1e384e296f3 0xb342e0897696f7 0x1b044a84b7d8c96))) (q (q (w 0xcf25c0c64b16ff 0xed44894b83803a 0x1e542db49138762 0x1e742f04b858eda) (w 0x2e263b38770970f 0xc7a5b1c2a316c5 0x1b045be4b8b85ba 0x4c00c87a2971b)) (q (w 0xbaa5c7c8bd003a 0x3ec2374b918ea2 0x10fa5c9c66506e6 0x2b6c2354b95884a) (w 0x283412c4b0d961a 0x2e5e17e86b8941b 0x2e6610c814b065d 0x2c7e23b842f163d)))) (q (q (q (w 0x2a8a5cdc3d70a55 0x2df456189cb03ea 0xb142e0869496fb 0xad43464b9d8376) (w 0x13ac3b64b9f898a 0x13ac3b84ba189e2 0x745724ba389e2 0x11e42284ae591fe)) (q (w 0x146c44e4ba5885e 0x2ea635f8976974f 0x14aa5d5c4ad0a55 0x10042974bad897a) (w 0x2ec6262852a975f 0x84610a82110375 0x1bfa10ac36308e5 0x2e0a37fc4bd0b4e))) (q (q (w 0x1e825c1c36f06e6 0x2ece479801d0032 0xcf25dac3b10aa1 0x10bc49c4bb781aa) (w 0x2eee33686889773 0x11a25dec2b30641 0xeb25dfc36f0a32 0xd0419e816113c2)) (q (w 0x283616d8a0c93c3 0x114a2a2c5a10a89 0x7d42fc4bc181aa 0x2f1656189cb1787) (w 0xe1a568cad11751 0x10541c34bc7809a 0x24925e4c06b06a6 0x3ec2354bcb8cd6)))))))) (q (q (q (q (q (q (q (w 0x13744974bcd86e6 0x1fc04a4bcf8b7e 0x2044132884a97a3 0x2f561eb8a4297a7) (w 0xc7a5ebc0c714b5 0x2c4443a4bd9966a 0x2f7628d86bc97b7 0xdaa59ecb3d0a59)) (q (w 0x16343754bdf8096 0x2e6c2974be18a3e 0x2c6658c820a9737 0x95a5f1c37308e5) (w 0x96a5f2c2d90302 0x1be45548be78306 0x158a5f4c73d0e72 0x2cf45f5c3d907aa))) (q (q (w 0x19b42d98bd4967b 0x14ac346868f0a5e 0x201c40882b5098a 0x147c373869f102a) (w 0x2f5610d86248dcf 0x2fb604b80330129 0x1b9a5f7c2010641 0x163440246e797c2)) (q (w 0x147c37586e717c3 0x32c22246e78276 0x173c2b24bf18696 0x2fd6157868a97e7) (w 0x1e25fbc13b1761 0xce04a80970066 0x2625fcc1411425 0x102c29f4bfb80f2)))) (q (q (q (w 0x259a5ffc50d17fb 0xf3403c4c018ba2 0x24404b81cd006e 0x2461f6837c806f) (w 0x18220e6c64508a5 0x197c5104c038b4e 0x301e36b8692980b 0x1a4a604c4d9089d)) (q (w 0x156443f4c0b8b7a 0xabc2d38b64981b 0x7cc2b88196981f 0x1b145104c1180b2) (w 0x30563898aaa9827 0x207a60bc4050a5d 0x139c4bc4c198caa 0x1bb43ac834e9837))) (q (q (w 0x3bc07a877e983b 0x35c06a877e81df 0x30860fc8608983f 0xf92611c5d70d4d) (w 0xe7427043df87be 0x309e217844c984b 0x1ada614c655154d 0xd5422646cb8d96)) (q (w 0x136434c4c2b8902 0x12c4274852a985b 0xacc5978320985f 0x102c5e386ba965f) (w 0x134422584d70032 0x106c29f4bc786e6 0x124c2204c3188f6 0x56412b4c33891a))))) (q (q (q (q (w 0x39c2324c3582ae 0x30e619b8335186f 0xccc19b80cd0885 0x30f606384429877) (w 0x226261fc333066e 0x1b4436d889d0cd6 0x310e16d889c9883 0x1142622c1390205)) (q (w 0x1914623c44d007a 0x312e09d81029893 0x4ec2974c4d818e 0x314625e8b10989f) (w 0x4ec629c0c50205 0x315e0a3810298ab 0x248a62cc58f100d 0x31c5044c5b818e))) (q (q (w 0x317661c88789413 0x18924f7c9ef0d51 0xce419b8c5f843a 0x318e2778bf898c3) (w 0x1ae2588c4cb1621 0x30ec4124c658bda 0x19243258c6790ea 0x1b3c335889c98d3)) (q (w 0xcdc57988910c4a 0x2212635c6830672 0x1acc2e785e50ac6 0x2244312866b113a) (w 0xce419b833515e6 0x3444b94c6d8d06 0x31c6588887498df 0x14da639c47518b9)))) (q (q (q (w 0x36263ac41b08f6 0x114422680a7007a 0x114263bc4a1094e 0x31b263cc46d0c4e) (w 0x1924326889918d6 0x11dc63b4c6b8c4e 0x30e443a887918d6 0x12a4118821d1876)) (q (w 0x201a635c841094a 0x282443a4c7b84de 0x31ac63d882498fb 0x21d44f2882498d7) (w 0x226419b86490c96 0x21d425f8bda98ff 0x320e61b88789903 0x321619b833508ee))) (q (q (w 0x321463b4c8788a2 0x129c6408c87159e 0x8ea63fcc7f0942 0x322e10e8c89855a) (w 0x1542621cc430635 0x2204646c3390666 0x1b5c34985a50b7a 0x92a647c4a10952)) (q (w 0x1b0c6214c9182ea 0x310e34d8693053a 0x1e4443c84fb08c1 0x80c44e873f1586) (w 0xb4c16c82db05aa 0xa74348831b0642 0x1f4c19b8391066a 0x14e2348c3971112)))))) (q (q (q (q (q (w 0x107423d8ac3829a 0x81c3d88c3910f2 0x260c44e82db063e 0x12942548c430d22) (w 0x21f464788910942 0x31a409c889918fe 0x31ac42d88411132 0x1ec62d38c8c8d23)) (q (w 0x28f63268a3d10e9 0x189c25284a918da 0x2bca254c841043a 0x12a43668891147a) (w 0x874312866b113a 0x1a0c4208339066e 0x194463844a98d22 0x12a634884a9104a))) (q (q (w 0x21d46398ad918ed 0x210425084a71622 0x43c19884a90d22 0x22604489c6821f) (w 0x2cbc18d832105b2 0xad42978123160a 0x43c43e8141098a 0x1f4c635885b0d22)) (q (w 0x21041c580051112 0x224190410f8216 0xad42978123165e 0x22243e984c50282) (w 0x1aca044c38b000a 0x2762254c65b0bca 0xc6a348c337066a 0x28f615789c78282)))) (q (q (q (w 0x2c0a56cc2b50635 0x103c00e4c43850e 0x31c628586b898d7 0x4c1984c778bd6) (w 0x3446444c7f803a 0x114a649c21d191f 0x24cc44e4c9586aa 0x25963308964992f)) (q (w 0x1ae264cc58d100d 0x147435c4c9b8a1e 0x323264fc5eb193b 0x328644086950b4a) (w 0x26dc06e89651109 0x227409d8c850206 0x1b6c3628b4b10fa 0xc3419a86831942))) (q (q (w 0x30e443c842f1102 0x22643248c3b10ea 0x314443829d0576 0x18943348c3b10ea) (w 0x210419c8337043a 0x1a52650cc7b104a 0x171c32386770596 0x328c48a8ac09947)) (q (w 0x329644587d70d8a 0xa4c08980a7190d 0x21d4217864d0d2e 0x329e61c88791876) (w 0xce419b86690c49 0x32ae39281709953 0xadc04380770e1e 0x42411d89970a5e))))) (q (q (q (q (w 0x136443e813b12d2 0xe2c0028ca7095a 0x32a406285470216 0x87461d88750c9a) (w 0x265e4da88848717 0x321408180dd12ca 0x1b6c5a5887d0276 0xce419a80c50716)) (q (w 0x2274341842f061a 0x21e461d8875194a 0xaec11d438b9872 0x2264653c0c5194b) (w 0x874650838b195b 0x21040878c7b104a 0x328610e893a8717 0x296c43a4caf856a))) (q (q (w 0x32c619b80b7159e 0x114c05683610661 0x10bc43e8c73150e 0xb5443a889d0112) (w 0xc6c58882d905b6 0x32bc412864f1962 0x21e40858139056a 0x21e2657c85b1872)) (q (w 0x299a658cc3908f6 0x227443e865d0d9a 0xc6c16c82db0112 0xad41408299052a) (w 0x42c00781130272 0x1ec44488c3910f2 0x216c0878caf1102 0x3e44c88410716)))) (q (q (q (w 0x21d416d8c73192d 0x4e415a8b110636 0x2cc61c88790a12 0xb640444281815a) (w 0xad4262831b160a 0xcc4140887d028e 0x216c420810b001e 0x1552007c8990716)) (q (w 0x5d444083390666 0x21e423d8a868113 0x30f443a42819872 0xa56199833708ea) (w 0xa542368661132d 0xcd461c88790a12 0x16fc63542998672 0x265e36b86930a6e))) (q (q (w 0x265c25684d917b5 0x142414a846d0c62 0xa644488c5d1116 0x2b40598281113a) (w 0x43c00788410c96 0x9f40b280888503 0x199c18d829d0496 0x3214499408990b6)) (q (w 0x22416d889d174e 0x30e443c8a0910ea 0x4e432588410666 0xa0443e808990b6) (w 0x2cc053800f0716 0x24f2058c0b1015a 0x192454940b3843a 0xa5605988248503))))))) (q (q (q (q (q (q (w 0xe2c42d88410162 0xa662408c468163 0xa644cbc42f18b9 0x2c46198864909b2) (w 0x31ae125817304f9 0x25aa639cc3f10e9 0x31ca64bc25901ba 0x2c400788411622)) (q (w 0x32be1998a089623 0xa4c14a8acf18d5 0x199c0878113052e 0x32bc43a864910b6) (w 0x2c41988b1110fa 0x3e00788410716 0x2c623683ed08dd 0x43e32b847908d9))) (q (q (w 0x12b426d89e710f9 0xa5e35f8c28852b 0xe2e22883c708a5 0x2252588cb7b08a1) (w 0xc6a007c00f18b2 0x173c2b14b7b855e 0x31ae28488789853 0x11b2659c14d0a7d)) (q (w 0x172a02bc46900ae 0x11e402b4cb58792 0x2e9a65bc657085e 0x14da65cc4e712fa) (w 0x14da65dc3f709ce 0x15646044cbd8a1a 0x2f0c35b455988ae 0x330632a8cbf8d66)))) (q (q (q (w 0x2102661c4ef12f9 0x193464a4cc59872 0x12b460d852a992b 0x331e23b842f08a2) (w 0x192402b8cb91131 0x10bc23b8cc70c4e 0x313443a4cc7828e 0x21e40078cc7189b)) (q (w 0x210462b80b7198a 0x332628c8018998f 0x11dc56ac64915a9 0x5144f84ccb885e) (w 0x646658c4c999b 0x333e44584a50a32 0x333c4bc8c851899 0x21d423b8470989b))) (q (q (w 0x313444c86e318a2 0x2212371c51f0bfa 0x3dc12789650ace 0x10bc23b866b0c4a) (w 0x30fc3678875113a 0xcd437188911696 0x1b8e42d8339066e 0x227260dcc1b121d)) (q (w 0x21d423b8c1b08e2 0x5f412e4c3f98a2 0x1984239863d0ae6 0x139c2e785d1110a) (w 0x3dc1b986ab0d52 0x2d2c362889d1252 0x216c3718c3f1132 0x331443c800f198e))))) (q (q (q (q (w 0x1892371cc591082 0x22643358c1b04a2 0x129428c80191996 0xcdc445847712f2) (w 0x2d2e63982518672 0x197444c8c5116f1 0x2d2c44e8ba70d8a 0x21d25a5c0dd10b6)) (q (w 0x21e43718caf04a2 0x306e0078841198a 0x306c44e865d16f1 0x21e437180dd195e) (w 0x284c43a4c1b998a 0x306c2738ba704a2 0x3c3718b4b028e 0x94666288791082))) (q (q (w 0x332c23584a51991 0x128422846e386e6 0x3642294b4b894e 0x30fe28c89789837) (w 0xd4406c8b4b0032 0x10bc44584771836 0x3463d8c3910f2 0x2e9c43c4c4d802a)) (q (w 0x31b46308c390cd6 0x19244128899043a 0x189c31486510c9a 0x31ee23b846a974f) (w 0x2e9c626437786ee 0x32e46364ba79902 0x19443268825043a 0x31a444c8c5110ea)))) (q (q (q (w 0x189c3148c3910f2 0x30e45bc8878989b 0x19ac5cf4b7998a2 0x30e443c865d113a) (w 0x9440078ba710b6 0x3dc65c8b791082 0x216c44c8c3910f2 0x2104128800f174e)) (q (w 0x18e43188be296f3 0x19dc44e89c301ee 0x270e5d3885b0cd2 0xa4c00c82950d2d) (w 0x139c25281130a32 0xdda14ac0151116 0xf2c270801901ee 0x222c34b86950942))) (q (q (w 0x11dc37143778a3e 0x36c31a80888dc7 0xb3c1b986e308e6 0x128407b869303ae) (w 0xddc1498113094e 0xa5400680151116 0x216c6268b791386 0x22544208251174e)) (q (w 0x210462e800f18b2 0x44e3238c0a8113 0xc6a128c25f0d31 0x11ec4bc425f8272) (w 0x30e443c82938a12 0x2104007808910fa 0x22610e8ca4801f 0x210214ac4a51365)))))) (q (q (q (q (q (w 0x143c29e43779962 0x129e1aa844e894b 0x31fa371cb1f1109 0x4f419049b38032) (w 0x26ce44589b29387 0x11325bcc589100d 0x2b3c641842f178e 0x2e7e19b888b066a)) (q (w 0x22625d3c50d0a71 0x22444cb8a930f62 0x26aa4cbc6511102 0x26dc44249ab89fe) (w 0x14145698b1f113a 0x21e444c89ab0032 0x112c2248c390f62 0x265c5678b9f06a2))) (q (q (w 0x3c44583350ca2 0x2de444083771082 0x3e6398c991122 0x319a224c6db1325) (w 0xb6c18c47b1801e 0x265e61d88749327 0x2e7e1f483eb0d71 0x2dc4d984311525)) (q (w 0xa7448a823b173e 0x24bc4c181d70786 0x32b444587d70c92 0xa7449d4a93843a) (w 0x22643248697178f 0x874549889d0cd6 0x24f442d4a938cd2 0x318410e8a93127b)))) (q (q (q (w 0x14dc61c8c6a9527 0x310449e4a939526 0x1ec410e83771526 0x2104007882518c2) (w 0xddc26c8cac86ef 0x2094420821d0f62 0x32a434d400f801e 0xdde10e8887053a)) (q (w 0x11343d8c6390d25 0xefe32483bf0786 0x96249ec2b313d9 0x2a4e10e89ed85b6) (w 0x143c6594be381ce 0x310606e82589817 0x1f4e44487d31631 0x267a58cc6c116f9))) (q (q (w 0x374031846b080a 0x1c9c08181090e12 0x2b3c0b783730276 0xddc43a8825190a) (w 0x1419b80b70886 0x32342d585a50012 0x2bcc6348c3910f2 0x2104007887d0aaa)) (q (w 0x326444883330672 0x321a002cb791102 0x31a461c8879085e 0x32644488b7915e6) (w 0x21f463e80051082 0x1b8a002c333001e 0x227429589b709ce 0x13544d98ad30276))))) (q (q (q (q (w 0x2f6c6428ccb085e 0x2bcc43c8005095a 0x22445bc88811872 0x3c43e83351932) (w 0xd5461340059082 0x10d4289846c801f 0x1b8e21a846c86ef 0x982420c2ad0635)) (q (w 0x1b04349499f8cca 0x26ce32386770b7a 0x28b22f1c1e70bc5 0x19242264acf8cbe) (w 0x1b0c4974af389b2 0x86c11d4b7989b2 0x2f6e28386b296fb 0x26d619c83351369))) (q (q (w 0x9820e8c1d102f5 0xe1a613c65f060e 0x3344914c4d80d6 0x3166495825a98a3) (w 0x64009801d0f19 0x1f40c54c5d9156 0x108c232418b86f6 0xef4246839a86f7)) (q (w 0x2da63308b6898c3 0x319e16f82e1131d 0x158c2b381e70309 0x2a462068a9098d3) (w 0x26ae26984351355 0x18e431986c314cd 0x102c209801898d7 0x18e453c869a98db)))) (q (q (q (w 0x301253cc63d0c5a 0x24ac12c42ff85fe 0xa3c0dd4c0581ce 0x31ce34b869303ae) (w 0x2ece47980131765 0x1a2c01686fd18c1 0x31f611c868d0476 0x3a421c8430475)) (q (w 0x19ac4dd400f8c9a 0x25c626b897098ff 0x1a3a640ccab0e71 0xfcc2fc4c838392) (w 0x320c11c41f783ee 0x12c23243f38572 0xdb2641c0eb04b6 0x163c3e14c8587aa))) (q (q (w 0x32662e88564990f 0x2d025dcc4771771 0x9943e14ca593aa 0x32b609c8ad89953) (w 0x1af4657c4e708c5 0x25b64b684629963 0xb4c32e8507154d 0x55c4e28c350ffa)) (q (w 0x55c12d4cb382b2 0x27143fe4cb982b2 0x55c36d86c30f9e 0x331665487cb02b2) (w 0x32cc12d80e70fbd 0x1f2c662815902ae 0x9bc3e14cb39952 0x32ce6598cc58f9e))))))))) (q (q (q (q (q (q (q (q (w 0x3312663c0e704b5 0x30d465487cb05b6 0x3252664cca90f96 0x2b02667c42f08ee) (w 0x33243fe8c3505a6 0x331c65487cb0fbe 0x5640ab8ca90f96 0x179432d8a209583)) (q (w 0x5640ab89c4998f 0x169414e869a9993 0x14bc3078321095a 0x334610384050292) (w 0x15b631f856d08e5 0x11ca032c0650315 0x1f6a0c5c6410ade 0x62c210842f1422))) (q (q (w 0x1f8c32580b70486 0x10dc3ba42439966 0x15b4125818b02e6 0x17c403282c50486) (w 0x1af42e785650fd2 0x39c3ef865d0a36 0xb4c3e18cd10f4e 0x1fcc65c80dd186a)) (q (w 0x1b1436086770f9e 0x56c3f6815302ae 0x1f8c3258ca90f96 0x32e2032cac11966) (w 0x32643f9415381ce 0x5ce0ad81570db2 0x5ce0b98cc90f9d 0x5cc3f485810f85)))) (q (q (q (w 0x32a43e580650ffa 0x18e423940659582 0x1a9a0b9c3630d7a 0x24c20c5c66b09de) (w 0x16dc3454243897a 0x32a40a987ca8adb 0x18e410a856a82a7 0x173c0b942158b9e)) (q (w 0x56c0ab85650ace 0x11aa0b9c51b0cba 0x1fa428d837108f6 0x5ce0a987df02e6) (w 0x179435c85750dcd 0x146c03287f9061a 0x5cc3f181530fbe 0x96c06e8c3505a6))) (q (q (w 0x33243fe815902ae 0x15ae65487cb190e 0x1adc31c837108e5 0xc34032856b0dd6) (w 0x54c3ef851b0cba 0x37461a82d302e6 0x1ff40ac815704b6 0x32a43e58c871992)) (q (w 0x1bac5f986b88ad7 0x321c032815b02ae 0x1ae410a86b680cb 0x85632e815b02ae) (w 0x1af431c8a7f08e5 0x56c03282150c26 0x1f7c28d865d061a 0x30d4169817302a6))))) (q (q (q (q (w 0x5640ab825b01ba 0x32a43e58cc90ffa 0x1942b587e880cb 0x54e09b810880cb) (w 0x1152032c0651989 0x172a0abc64d06aa 0x2bba0adc3cf03b2 0x56411e41738976)) (q (w 0x55603287c702aa 0x2a520acc0b7148d 0x83452b42158bda 0x15ae1f48540841b) (w 0x5522b7c4ef13cd 0x19603287c7018a 0x55620d84810a81 0x2d7c1ea861b13b1))) (q (q (w 0x139c1fb852c8aeb 0x197c17b8c128bcb 0x1dd625e8a328dcf 0xcba128c4db04a1) (w 0x1d8c3ac47a78336 0x1f1e32684508f87 0x2e923e5c6431751 0x10bc08747cf8c8a)) (q (w 0x1f6e3628ca2821f 0x3a3efc6c1198d 0x86458b400f88ee 0x1f8e3268c2a8433) (w 0x1b2a1dfc3c1077d 0x192c22446cb8caa 0x1fa62ca8c608893 0x2b423f6c481104d)))) (q (q (q (w 0x192456e47f38cee 0x1ff6361889a8ff3 0x2f12413c5951569 0x192c5ce489b8cba) (w 0x295e0df8b60948f 0x1fca53fc2031779 0xecc5b947f38d7e 0x2b061d98b30956b)) (q (w 0x2c62489c4c71225 0x1bc3df4ad18cba 0x12ec1cd4add9036 0x30c56f4aef895e) (w 0x5b411e4adf80ca 0x2c660328c1c962f 0x1a62598c6c31395 0x10742a04b618792))) (q (q (w 0x6041418be896e7 0x2e76032825b04b2 0x2c9a5d2c41b0a79 0x17643534b278cbe) (w 0x8ec0b4861d1086 0x1cf25d4c0650482 0x87c35386f90bb2 0x153c11e861d0442)) (q (w 0x1d125dec0650b56 0x1d16032820b0fa6 0x7840ef89db0ac9 0x276e07381048fa7) (w 0x19025b3c8db16cd 0x1a625e2c6770cbe 0x14da5f9c5c1059a 0x2c8a60ec41b0902)))))) (q (q (q (q (q (w 0x19408481070136 0x30d607084629857 0x1cec37684e90852 0x3186032834d0eb2) (w 0x118407083651399 0x13ea4e6c0651222 0x2eda643c7490f0e 0xdfc2284bb781ae)) (q (w 0x10fa1bfcbb708aa 0x2cda5dbc4c713f2 0x275c53e4c998b4e 0x167c52e49d78b4e) (w 0x16e252ec65b0ae6 0x328e2aa85510392 0x64009801d003d 0x15ac29d4ca98f7a))) (q (q (w 0x32ce35f89ca8ad7 0x32e60ee81e70c19 0x2bca611c61b1845 0x142c29e4cc588ea) (w 0xbf45334cc78816 0x18340e1882694cf 0x50c5f74cc98c0e 0x134028846a97df)) (q (w 0xee42d5898e809b 0x14603285550aa6 0x297e330837114bd 0x1a9a626c3571899) (w 0x1aa2669c67109e6 0x1dac1b64cd59252 0xd1e1a3844299af 0x19427984f5131d)))) (q (q (q (w 0x336e10f869c99b3 0x115266ec6c3164d 0x14aa66fc62b0c7a 0x29b2670c52d0766) (w 0x1943764a6d80ca 0x2e032800a8ddb 0x273a378c0650de1 0x19437e49cf80ca)) (q (w 0x1bce03286f28dfb 0x1cf237cc0650df1 0x19439f473d80ca 0x1ce603287388e7f) (w 0x1cd237bc0650ded 0x1940d4473580ca 0x2ce60328b388353 0x263a38bc0650e2d))) (q (q (w 0x1945aa498f80ca 0x2d1e0328b4696ab 0x2c82591c0651645 0x19457e4b2180ca) (w 0x2aa60328aa895fb 0x319a5f4c06517d1 0x1944214c6780ca 0x31f60328c7c9087)) (q (w 0x61a032c0651901 0x1e02640c6f90e62 0x1be439e47818e96 0x1be4398818499c7) (w 0x339e390817099cb 0x33a658e8201131d 0x1c0603186ed0e01 0x1be43934ceb962e))))) (q (q (q (q (w 0x33ac013892099db 0x612675c0cd1416 0x32ca677c7390e5a 0x13d43564cb38caa) (w 0x4c00c87d499e3 0xe6a3eac8cd003a 0x5045d84cf38dfa 0x96c310856499eb)) (q (w 0x60417089dc99ef 0x1994079846c99f3 0xf1c5b04cfb886e 0x85610a8c1296c3) (w 0x8e411d802d1241 0x25d40f389dc9243 0x131c25a8c67131e 0x181a67ec2b9054e))) (q (q (w 0x33fe2eb86a707ae 0x34060d581b3059d 0x39401381bf1085 0x340e08181090482) (w 0x341627684e90ee1 0x341e26580d11465 0xd5c2278035070d 0x87407382589a13)) (q (w 0x34360c485729a17 0x23ea687c581102d 0x167425684bd0d32 0x344e277890e9a23) (w 0x16742d186490d29 0x214410e8c969a2b 0x325e316862705a6 0x345e3b8876706d9)))) (q (q (q (w 0x16742d1864b0d29 0x346e53686a89a33 0x412601c5d11805 0x2c6c2034d1d819a) (w 0x347e2cf8c9a9637 0x263a690c4d9125d 0x2ec5914d238b5e 0x349e352825c9a4b)) (q (w 0x23ec53286c51a31 0x162446d4d29836a 0x34b632e8bdc9a57 0x14ba697c59f0b46) (w 0x34ce2028d31828a 0x190269ac5a71a55 0x16842d1842f0cca 0x316269bc6510452))) (q (q (w 0x39c2334d3981ce 0x335e37e8cd69a77 0x15cc13083631431 0x299468c4a198cc6) (w 0x189269ec8fb036a 0x3a42314d3f8856 0x350e32d8c129a83 0x1a6a6a2c4ad0a5d)) (q (w 0x1b6c6a3c64b09c2 0xe8c2d188fb1a7a 0x28b26a4c59d0756 0x352e2cf85a309ce) (w 0xf601e80a70679 0x283627780e71419 0x1a4a6a6c3d719e5 0x353e2ce85a30c92))))))) (q (q (q (q (q (q (w 0x30da12bca0f04ad 0x1af2172c0e705ca 0xb4c16d88ff0cb6 0x20d26a8c59f0b46) (w 0x10bc6624d53855a 0x19242178c46998b 0x198c6864d5589b2 0x11526abc5a10b3e)) (q (w 0xb644c74a819502 0xb6c5ee88fe9ab3 0x168c28386bc9ab7 0x143c35e4d5d8b3e) (w 0x3586016816e9abf 0x167c2d182d31ab5 0x7140e585529ab7 0xb6c32e88fe9ac7))) (q (q (w 0x19745ed4d5b9ab6 0x263a5edc59f0b46 0xaac39f4d6583d6 0x3741304d67853e) (w 0x3ac5374d6985a6 0x51c18f40eb86d2 0x5bc392873894df 0x19b425a86889ad7)) (q (w 0x167c1698c9a9adb 0x35be2c788169937 0x205a6b8c139063d 0x66c40b4d738b1a) (w 0x35d632f86b28337 0x1a2a6bbc5d5131d 0xc46304d798cd6 0x35ee16d86ac98c3)))) (q (q (q (w 0x9026bec2db1795 0x16a44c74d7f82ca 0x10842204d818b56 0x168c32f8a169b07) (w 0x35cc4794a178b3e 0x35ce554873891e7 0x34ea01dc03b02f5 0x3e45924d3b89de)) (q (w 0x87c11c4d858cca 0x13c42ed86a69b0f 0x142423a85389b13 0x363625a8b949b17) (w 0xe6a6c7c6f70f25 0x19245654d9189ea 0x364e0668aa49597 0x1cfa6cac2d716ed))) (q (q (w 0x11ec1634d9783ce 0xf546118460858f 0x366e39f8aaa9b33 0x21446cec0e71221) (w 0x367e32e865f117a 0x21446d0c3071abd 0x167c2d1891101ce 0x19746ae4d9f9b3e)) (q (w 0x19b424686889b47 0x244407e89309b4b 0x369c69688bc9b4f 0x167c2d184bd175a) (w 0x14b42588aaa9b53 0x39437e4dab8a56 0x19443204dad81c2 0xa9c3454daf906a))))) (q (q (q (q (w 0x16044734db18cde 0x18346dac5d11b67 0x355a6dbc81711e6 0x355e23088e706c6) (w 0x23cc338842914b2 0x164c58d4db9902e 0x2a246d94b1b9116 0x366458d8dbb876a)) (q (w 0x205c47981431b6e 0x2c6e16d88511b72 0x239c2d4857911b5 0x72c2e885d7131e) (w 0x222c2c9860f0c1a 0x263a6dbc81711e6 0x36dc6cc82b11b76 0x164c6dc8b1b0642))) (q (q (w 0xb7440b88f31116 0x2c6e16d885105ae 0x23fc64dc6c31935 0x355a58dc8cd1636) (w 0x1ab448b88510ba2 0x366640b88f3180a 0x1b0c6908d9f1155 0x167458d8d9911fe)) (q (w 0x13646a74b1b919a 0x39c13488509a43 0x1b6c69088ab1222 0x205c58d8d4f90d6) (w 0x354a58dc8fb119a 0x356c4288d5384ca 0x366640b81390642 0xcba6dbc269102d)))) (q (q (q (w 0x214448d829d029e 0x20d44558db99b6e 0x21ac36d8d3d1a42 0x23ec0cd82d31b32) (w 0x12b414e86989b33 0x245c50784410476 0x23fc41a88ab019a 0x1b6c5ed8d3d1a42)) (q (w 0x22f46cc8d7110d6 0x23ec466859d1636 0x39467785649637 0x174452c896d0c32) (w 0x164c16b8db31ae3 0x9346ddc81711e6 0x23fc16d8dba9b7b 0x35c46ab4dbb9936))) (q (q (w 0x23cc2c98b51122e 0x355e40b8c0510a2 0x1b0c6cf8d211155 0x7f46dd8d5711fe) (w 0x205c6a788f30406 0x2ea46554d4f91f6 0x42412080290082 0x164c0668d930206)) (q (w 0x28fc45588f31116 0x3e42848265106a 0x23fc33282d70e72 0xc3c6ad8c9b10a2) (w 0x80c40b85930626 0x1ab25d4c8f303fa 0x326e47988171b6a 0x326a655c6c317b5)))))) (q (q (q (q (q (w 0x2ea665588ff1752 0x22ac0cd82d31b71 0x263a6abc6db1a42 0x175c1db8d718382) (w 0x110433886730476 0x1aac50786ad0886 0x3345898d57122e 0x34f469088351156)) (q (w 0x23fc5d4886b0db6 0x2c6c6a788bd1956 0x2334479888b0b26 0x24f46de4b1b91f6) (w 0x25f433582dd10a2 0x197c6af497d91e6 0x23fc169859f0b46 0x2ea64668b1b12fa))) (q (q (w 0xd9430485ad131d 0x354449e88e70ac2 0x118c287861b0852 0xb5462c82d908ce) (w 0x164c5d4885101ce 0x23fc47988cd1116 0x1bca4becb1b12fa 0x1ce4025842b004a)) (q (w 0x119c23181070206 0x214407382d518b2 0x80c0fe83131752 0x23cc445859312fa) (w 0x167c2d18da092fb 0x23fc4288ba98cbe 0x23344be890f180a 0x1b4450b497d9636)))) (q (q (q (w 0x16044738c0111fe 0x23cc58d88cd102e 0x36ca4bec97d10d6 0x353e40b88f314b2) (w 0xc45ce4d578c36 0x2bc42a986090382 0x158446d85a714fa 0x23fc52e88e70b12)) (q (w 0x186c30f842b1aae 0x118c495817d06c6 0x21440738c5908ce 0x6e43f881af12fa) (w 0x205c44585a10b26 0x353a4bec8f31636 0xb4c6ae88ff0cd6 0x25f445e88cd0cca))) (q (q (w 0x2ea447f4b9d9636 0x2e7458d88cd121e 0x12d42d78c66973b 0x164c4e0868b098e) (w 0xe6a6a7c66b1116 0x1a2439f84250b5a 0x33467e82b90882 0x164c6a7826f106a)) (q (w 0x19ac47988171116 0x22aa67ec2df05c2 0x356c4358cfd163e 0x1a9c47385d70a12) (w 0x22f4466866b14b2 0x214458d88f312fa 0xb4c6d188ff173a 0x33f64be88bd119a))))) (q (q (q (q (w 0x96410d821d1b5d 0x168c2178a3f01ba 0x29f46954d4f8b42 0x156a695c8f3102e) (w 0xad46954d578c9e 0x34ae5ed86d110d6 0x357615982030631 0x236c41a81751aad)) (q (w 0xd0c018834b13fa 0x2f945f480cb0886 0x164c30e861b0cde 0x205c44585a10b3a) (w 0x239c6ae81759a56 0x21ac6a788ab1a1e 0x2f6c283865d0da2 0x233455c890f11fe))) (q (q (w 0x25f445e88f31636 0x25f667e8b9d10a2 0x183458dc1c30c0d 0x33bc0c287331556) (w 0x15942b181e30096 0x174430c86710ce6 0x164c68788e714b2 0x23cc4be824d1116)) (q (w 0xe1c1a18972973b 0x39437983630196 0x12243b8846101c2 0x10ec25784231222) (w 0x25f428f888b0b26 0x318267ec8bd1ade 0x29a42a885630096 0x222c2c98b370a86)))) (q (q (q (w 0x180c302858911b6 0x192434d829d0642 0x168c45e8cfd1156 0x14ac2568ce10b3a) (w 0x1ef403783f907ee 0x51c2968817080a 0x20d2630c97d11e6 0xaac34d8cfd8c96)) (q (w 0x168c1018321053a 0x146c6304d578b3a 0x304c435858111ce 0x2e7447f865f0d7a) (w 0xb4c40b859f0b46 0x945a34b9d91f6 0x40c083842907f2 0x118c025852d19c2))) (q (q (w 0x164c62c813b08ce 0x39c4be88f31116 0x2cf40658b469827 0x222c2c98ce10206) (w 0x367e25d898e9abf 0x954025813b1abd 0x186433885650ac6 0x239c47985d114b2)) (q (w 0x2e74428897d1a1e 0x197436286b49abf 0x1e26d0c59f0b46 0x52c23b8099188e) (w 0x12b41fb87bd00de 0x10bc295852d13e2 0x357c45586490276 0x356c4358da111fe)))))))) (q (q (q (q (q (q (q (w 0x2e744288c13117a 0x66c1d181af05a6 0x23ec4be88f3102e 0x23fc3628a1680f3) (w 0x239c630886b133a 0x22f460988511a1e 0x285e479807911f6 0x263c34d829f19f9)) (q (w 0x12b425783f9053a 0x338418d820303fa 0x51c537852b0a5a 0x222c2ce85930b46) (w 0x1e447d897d11e6 0xa74324869a895f 0x14ac18d88ab095a 0x16742d18147095e))) (q (q (w 0x12be03c88fb12fa 0x2e7647f82fd1b41 0x285c257886b1936 0x36ca03cc07911f6) (w 0x23cc03c88171802 0x2d044e8834c895f 0x150c59b8af10062 0x1d6c2c488db0b4e)) (q (w 0x160447381a30e9e 0x1ad4375830d049a 0x168c47f865f05a6 0x23cc2fe8d6f0b3e) (w 0x1e4341897d0a3e 0x12bc47f8da9102e 0x68e4be807905a6 0x1d6e25e8da71759)))) (q (q (q (w 0x32924e8c13b12f9 0x14b46708b3d0962 0x2bc401889d10a56 0x236c2d38543166e) (w 0x343c473875b0b12 0x205c4458593117a 0x1d6e03c88f312fa 0x36a40a382f710d5)) (q (w 0xbdc5ee49d1975a 0x34dc41a8a3d10d6 0x197c3ad89d11156 0x168c0d1890f11fe) (w 0x68e4be80790b3e 0x68e0d18c1310a1 0xb4c2578d2d11fd 0x68c45e859f0b46))) (q (q (w 0x51c17e886a895f 0x243c47f8d2f1762 0x25f40d188bd095e 0x9a4435407980f2) (w 0x12be40b81390347 0x38407280290df9 0xe6c25781030212 0x222c2c984f509e6)) (q (w 0x347a3adc3b700f2 0x31c3ad88ff0d86 0x33623adc8fb119a 0xc7c15882a103fa) (w 0xbd443581390636 0x1e4479888b0b26 0x1b0c6ba497d85a6 0x1d6a4e8c59f0b46))))) (q (q (q (q (w 0x25cc49883b712fa 0x23344e888ff018e 0x1d6e03c84e711f6 0x33641d983bd0c0d) (w 0xb5c09c83210406 0x222c2c986a505ba 0x14e24bec07911e6 0xc4c30683f70902)) (q (w 0x1e427388f3026a 0x348436d886b09b2 0x1bcc01f87ec8627 0x340c05b80c90176) (w 0xa7444585930fe2 0x13642ce86490d36 0x99441a4a178b46 0xc841018739142e))) (q (q (w 0x1a9416e82d70626 0x23fc40b88f30b26 0xa7403c84e713a2 0x13642ce86490d36) (w 0x348436d886b0b46 0x1b6c14e886b04be 0x13643248d210d36 0x16742d1875b1156)) (q (w 0x18a189c8cd11f6 0x1dc4382875b826e 0xa402283b713a3 0x276c4b9893107b6) (w 0x31c1bd8c331246 0x39c03c888b0b26 0x97a1bdc31310a2 0xa7447f886b05b6)))) (q (q (q (w 0x348434d86c30db6 0xdec45584d90c92 0x16742d1831310a2 0x210a189c8cd11f6) (w 0x20d455282410062 0xb74132830f0406 0x23cc44585931b32 0x31c65588ff102e)) (q (w 0x354c18d437b91f6 0x424020881706f6 0x21aa1bdc0c70206 0x12bc1bd89739b6e) (w 0xdee4668313117a 0xcbc34a847b192d 0x34f441a821d178e 0x4e443586db0d2b))) (q (q (w 0x66c2ce85a3026a 0x233447d8313117a 0x26250bc37b10a2 0x12b429a811f00e6) (w 0x168c3258d190d36 0x33aa039c19b0b3a 0x42c0398835043a 0xac43de814d025e)) (q (w 0xc2c18d888f053a 0x6e40da830d05b6 0x1e427388f31116 0x17407180df01ba) (w 0x23fc06381030212 0x53c34a407390a2 0x285c039886b0db6 0x16742d1837b10a2)))))) (q (q (q (q (q (w 0xc4c45e8cab0336 0x1d5a039c8cd11f6 0x42e3328cfb00ae 0x2144097c2db0635) (w 0xa7443581390216 0x10bc34d86db1aaa 0x13643248d2108ea 0x32ac47f80731156)) (q (w 0x16742d18313117a 0x233447d807909ce 0x23fc32f8d4a80e7 0x1084559410b89de) (w 0x192c11486410617 0x22f433285a10b46 0x1cf2189c0790216 0x2e8414e81fd19b6))) (q (q (w 0x12ec6888d570c1a 0x222c2c984ad0a42 0x1a7c374814700f2 0xc3447985fd1ade) (w 0xc44e7437b8a3e 0x110422286f507fe 0x13c42e8837b0a5e 0x343c473888b0b26)) (q (w 0x40c084804100f2 0x51c1898835019a 0x1994516431391e6 0x42c18988bd11fe) (w 0x1e4273859f0b46 0x32c02286f28627 0x248c61b8107017a 0x164c2118d0501ce)))) (q (q (q (w 0x351a1bdc0791116 0x16741d583a30b46 0x356c18d829d0a3e 0x33aa1d5c14710a2) (w 0x277448f8109008e 0x223c41a80cd043a 0xc7c55c82030756 0x21441bd88bd1ab6)) (q (w 0x222c0a381730626 0x25cc023c43b11e6 0x319c55482588627 0x13c444585931746) (w 0x4ec03943ab80f2 0x6d45328d488a6b 0x9c1d58b9c8d2b 0x8746198109038a))) (q (q (w 0x20d4066891b12d2 0x5cc1bd88bd0d2a 0x21ac18988510a6a 0x23ec03c843b008e) (w 0x28a2023c8f300e6 0x39c189c0450086 0x3414382806286f7 0x9403c888b0b26)) (q (w 0x1a56261852e8a6b 0xdec29a470587fe 0x21ac081810719a2 0x23fc4288d2901ce) (w 0x1e42d184ef0216 0x22ac324813b0e0a 0x23cc47d8073008e 0x86c6208b248a6b))))) (q (q (q (q (w 0x3454374865d0c82 0xc346ad831b053a 0x139c2fe85a10b46 0x1924479851f00f2) (w 0x1d5e6b7842f0276 0x1bc49c814b17f5 0xfdc20287bd08ee 0x299434d84ad0a5e)) (q (w 0x34dc428875710d6 0x6bc29a88bd085e 0x16741d181b50b46 0x192447988170336) (w 0x23ec02388ab0276 0x39c629419b80e6 0x22f40858851036b 0xe8e41a813b00f2))) (q (q (w 0x14d603c84e71b09 0xffc15b80270755 0x14bc443810912d2 0x23fc25680c509d6) (w 0x21ac5e38b150d36 0x14d44288757043a 0x4ec0cd88350746 0x1cc02388ab0c92)) (q (w 0x1e4479859d0b46 0x107429e404791f6 0x222c2c98c8680e7 0xe8e13288168337) (w 0x88c1d5c7350e55 0x9642ec804b030e 0xb945e5897504ba 0x164c33582db127a)))) (q (q (q (w 0x205a29ac8f3008e 0x4e42cec86b04de 0x1ef6169831a8eaf 0x1e440b8d351b49) (w 0x250247dc8f3008e 0x66c47383db07c2 0x18a0cdc4e71aa2 0x1c1c159893997de)) (q (w 0x13ec3c3878b0e6a 0xb5416c819b0712 0x941bd88fb15b2 0x39c29a8103020e) (w 0x1e42c983a310a2 0x66e41a8757008e 0x66c29ac26f10d5 0x66e45e8817106a))) (q (q (w 0x16b434483b30c0d 0xecc5208c668767 0x19ac27a84f30d4a 0x11c03c888b0b26) (w 0x1ae2383cd0b11e6 0xb4c38388ff0da2 0x21ac25788511a16 0x1e4273859f0272)) (q (w 0x12be0cd88bd119a 0x1d5e023897d1381 0x1d5c47f865f0d79 0x168c157831b05a6) (w 0x22f403c84e70b3e 0x68c257819b008e 0x1b4413c41a3902e 0x1c1c16988ff0d72))))))) (q (q (q (q (q (q (w 0x8c40d188511a16 0x139c2cf88bd0336 0x66e4668d6f00f2 0x19746a781751155) (w 0x343c4738bcb11fe 0x21446ad8d5d1572 0x11c03c84e70746 0x16740cd88cd11e6)) (q (w 0x68e265868882eb 0x61a257c0f9147d 0x2dc3e343ab8756 0x1a3411d88db095a) (w 0x1676479804714fa 0x20d2383cbcb1b65 0x11c3358175149e 0x1e2e1d9898e8eaf))) (q (q (w 0x139c257c665095d 0x1f1e45588cd00f2 0x214410e82bb0b39 0x22ac23a842f0f8e) (w 0x2334023866b0eae 0x16760ba88350336 0x221c07e89291a55 0xabc18d8ba910a2)) (q (w 0x368c36882d310d6 0x20d42ce88ff17b6 0x11c466819b02ea 0x205c6ad853482eb) (w 0x1c1c03c84ef117a 0x5d440b83a310a2 0x1baa0cdc8f3008e 0x66c47f86b904de)))) (q (q (q (w 0x35bc2cf807909ce 0x5d428f88f30bfa 0xe8e40b80470d06 0x24f43c5453585a6) (w 0x239c43585610302 0x88c0be8a5d05fa 0x96412e83630746 0x39c29a82e51252)) (q (w 0x13b4274810b10a2 0x164c0dc87f1035e 0x5d403c888b0b42 0x66c47f88f3008e) (w 0x1af417e86ea8217 0x42c45e865d0d66 0x167c2d1819b11fe 0x1a0c03c84e70bfa))) (q (q (w 0x23cc02381750a3e 0xb5c39e410b9ade 0x31fc023419b85ba 0x221c05d8c7c835f) (w 0x222c2c98a4115fa 0x17f435c86eb061a 0x78c27686830a3e 0x39c10e825b0306)) (q (w 0x197c428865d117a 0xb4c35e865b11ce 0x167c2d1807909ce 0x42c41a81af11fe) (w 0x5d46b788f3008e 0x1cd426083f28373 0x19bc173874f0e92 0x13a412d81e30372))))) (q (q (q (q (w 0xc3410e80e709da 0x19743758851117a 0x23fc35e86b90cbe 0x167c2d182d3035e) (w 0x139c2fe888b0b26 0x5d428f868300f2 0x20d46b788f3008e 0x1c1c40b41af8216)) (q (w 0x6e64798047035e 0x167c2d1865f15fd 0x22f432e8b0a8747 0x23fc1d188511a16) (w 0x6bc51e886b0372 0x168c0ba810b106a 0x11c03c84e70b3e 0x1e65398924808f))) (q (q (w 0xe6a085c423176d 0x1ccc0c2417587ba 0x6e60be8568835f 0x29641d1c6190ac9) (w 0x13045d745358ba2 0x3ae0c180ea8b27 0x15922cec173131d 0xe1a2cfc1e303d6)) (q (w 0x188c4f245a187ee 0xf7430645a3991e 0x1bc43b28c8506da 0x244423080e101ca) (w 0xf5c30647078846 0x50c447475787c2 0x1f1e158819a8f17 0x108c23083350e0d)))) (q (q (q (w 0x1fc62878cdc8e0f 0x18c10387570e0d 0x1bf4378839b0e06 0x39401484b70992) (w 0x424220844301c2 0x205409c80c70206 0x2a9a383c423100e 0xda423248178d86)) (q (w 0x10fa41acdad0dfa 0x1892428c34516ae 0x69e2cd81a70e6e 0x1cde4e683651675) (w 0x1184435c3dd12cd 0x50c031488b89ea 0x69c39b87709157 0x69e211800b0de6))) (q (q (w 0x69a39bc1390211 0x12dc08180e101ca 0x110c1db83330272 0x69e2a184230882) (w 0x204a45ec6cd103d 0x8c40d388cd8af6 0x69e21184430696 0x151c333855d0b21)) (q (w 0x69e0d388190e0e 0x69a2dac5b50d15 0xdec37741a7818e 0x30cc1db834b0286) (w 0x1104221892313b6 0x108c61b83db1872 0x205406380e71222 0x1fc443941a7834e)))))) (q (q (q (q (q (w 0x2bba377c863107e 0x13b408187079b5a 0x236e21184410a46 0x200a173c74f05cd) (w 0x98c40248e784c6 0x20720d3c803034e 0x239c40248f394a2 0xd2c1bd89d091f7)) (q (w 0x248c4ed8c33076e 0x30dc1ed84410886 0x23fe07389110846 0x201c40a81a7018e) (w 0x1a6c33486a6834f 0x25ce337868a9253 0x1aa24bec60711e1 0xedc58c49d185b6))) (q (q (w 0x28a60148b18942f 0x244407080e50e6e 0x110c1db8807034e 0x2a7a516c4230882) (w 0x119408283db0052 0x2976014810894a3 0x110c22088db0a46 0x364440f48db8846)) (q (w 0x207401487f11b5a 0x203c09c8a5b0212 0x2944073880311b6 0x201c0d38a2d1866) (w 0x110422183b7102a 0x30cc5284a2d8846 0x110422183b71222 0x39c4734a5b8846)))) (q (q (q (w 0x201c516880514b6 0x204a0d3c1a7102a 0x158412e4a2d8aee 0x13ec16d8aff99aa) (w 0xf6c3788cd70f0e 0x2c56103860e9617 0x69a59dc3b10a5d 0x1fc441e41a7818e)) (q (w 0x2d5e410883b105a 0xb8a5cec11b0481 0x36445ab4ba983d6 0xe6a5d7c8331b5a) (w 0x13cc27a866b0216 0x3940708b189763 0x51c2974bb7866a 0xaac0b48240978f))) (q (q (w 0x1ab4248817497b7 0x5d637c819b0d56 0x3341a58bdb1b5a 0x2f7607280e1076e) (w 0x11025dbc3b7176d 0x108c40080cd096e 0x2ef43034bfb834e 0x32141ee857b1032)) (q (w 0x2fec4e6839b1026 0x118422083b7102a 0xd2c6d6876b01ca 0x108c40080cd0886) (w 0x2ef640381a71222 0x2ef440f87f111e5 0x200c4078801019a 0x2ef60d3891101ce))))) (q (q (q (q (w 0x4245db80311739 0x3840728bbd1452 0xedc403891108c2 0x200406684410886) (w 0x22aa5dbc1a70846 0x11940828103008a 0x9fa455c70b1b5a 0x1d6a5dec667034e)) (q (w 0x11940828103008a 0x13d41cd870b1b5a 0xd2c6198441076e 0x1d6e21180cd0886) (w 0x197c17b8ae711e5 0x23fc401875b103e 0x20040668815100e 0x2ef45db84e7034e))) (q (q (w 0xc45ce8a2e91e7 0x201c5cecdad0052 0xe1429e4bfb819a 0x207c368853b1827) (w 0x53c5fd839b09ea 0x30cc5de88f314b6 0x201c4078bb709ce 0x110c1db84ad102a)) (q (w 0x108c40080cd0882 0x69c4008a3b034e 0x16d615985b4834f 0x25ca479c6cd1749) (w 0x1bf40ba4ba58546 0x166c2cc862482eb 0xf541ee8606976f 0x2fee338839a977b)))) (q (q (w 0x1aaa02dc07d00b5 0x238a620c6730506 0x318642588c70fe2 0x1f4263ec65f04c1) (w 0x197c51082ff05ee 0xa9c6c34c97808e 0x110450b84429937 0x12441438674942f)) (w 0x1b4432d8a66850f 0x923 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(5,1805979735667294212),(7,125908847091925),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(25,62871669684270893737582734),(27,66800826099900788803485832),(29,810742502202318997),(30,7342691439533838475398),(35,235),(38,999917878961578119),(40,18777495625973433720823837405930176548),(42,105014636109975),(43,9076798002144061571207),(45,7305658333200229924999),(50,32040223829836485148057604),(57,9445746397716004733073),(60,4685981961960171290686),(68,68723168157716),(72,1035950524204638342),(88,9076770979996205965462),(89,4362526773),(117,56630687752199),(119,100616589467780),(133,563017029469773901),(135,1121518367436087446),(137,9445872513900143747292),(151,571992890830938144),(169,1342316552),(170,9445818456959310536864),(171,1031445275242807444),(172,990910679572062229),(173,131957302001805),(183,1315079681447600132),(184,1315106069726666756),(185,508960089911697440),(186,1416241615450584450150274533054819426436694020),(189,810742502202318980),(194,1324087980348203014),(195,1324114368627269638),(197,572025879535558743),(202,8855473099851636269140),(203,1035923583082487942),(205,14905541226988472623148),(209,68727664902229),(211,92367097618517),(212,1806001728584532012),(215,1842001937495810054),(218,47832447229984),(220,91816603738182),(230,9187451443338951557268),(232,810740302977540228),(242,30239925592079),(244,990910679573176468),(248,8781690634858913120422),(251,131957436235919),(262,7674633757517434462344),(264,8892384591956164354210),(265,8633945523490613641361),(266,5172640920948884651417298712109218),(268,1148550409084174481),(275,14905230450026009223186),(279,837769598330101906),(289,563003285574426644),(296,77380587521266241387331744),(299,572008833883758630),(303,4362584124),(314,136903560536150),(320,9335065929974743187604),(323,15053110685878018875453),(329,15101255815),(330,9445746396066468855963),(331,1148557009912316094),(332,9003024538846994514053),(352,8633945525140149616802),(354,9335106447525834768546),(355,1013430876867526816),(370,47833453936695),(371,14462814842529937571886),(372,9445872510600199241915),(375,1053948428495978658),(383,633902378470239620021729198242),(386,68726725189692),(389,14160765013),(393,391843405627465735),(408,80273342496835),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(419,382851053470777349),(422,1459212463857246212),(423,1459221259950268420),(437,1468220762757849094),(438,1468229558850871302),(443,1108005919353659542),(445,47832446869511),(446,1035945575865442438),(447,604181237950603219490953248902),(453,9002984002601856114836),(461,15053020595190753755202),(463,923326993851793540),(465,67627347927078),(466,932334193106534532),(468,986377388634980484),(469,32040297616812779986280454),(470,119860593524899),(473,563017031214809165),(479,9445872495206566863053),(495,38387453479846891496267846),(497,968383332164452484),(505,563000534513369133),(516,1513271053555212304),(534,14757800630218742456338),(548,9335178524913699397813),(551,990910679573102740),(555,77380587570808037050065044),(565,999917878962077846),(568,140202229817479),(584,1148555359436939457),(594,9445881507354093682848),(595,1031445275444158612),(596,9445881521099398504670),(599,1013431976379195575),(666,572019281996005414),(674,15436906723),(677,4501496501875354517541),(684,633901773121827542679561085076),(693,9445746396616225054880),(694,901258132033129809412350246956),(695,572010485164728385),(698,4685909891720273322016),(713,563003284902903825),(718,153825244086824922074596353730906146832416),(719,56631426015279),(720,972886384317628497),(721,53332018733109),(730,563017030409134125),(731,13429734148748914294828),(732,13429788193594314162220),(733,13429788191944442740780),(741,1080994217999302828),(742,1135039063399170220),(752,13503521126143398363182),(753,13503584177088541343783),(754,122609573044256),(763,1144046262788341934),(764,1080995317645164718),(765,1144045712428351662),(826,15053110685878018850874),(831,1148555905367113890),(832,1144052860663316666),(840,69825498636355),(842,53331683287072),(844,1153060608667254972),(846,46733271146546),(860,1153061708313116862),(861,123709488226454),(869,9408965514402811355326),(881,9076798003793396162710),(883,1148557009173881015),(886,1751936540138848260),(887,9334917261701163778102),(888,1769950938648330244),(889,1787965337157812228),(890,414377898519330836),(891,1751958533056086060),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,4612194980717128228932),(896,2435051291319650533380),(898,62128917159968),(899,2150175606465433851069546549665796),(900,3318025),(901,3350793),(904,3318029),(905,3350797),(906,3318031),(907,25994340335139282386731012),(908,139104663568468),(909,3350807),(911,3318043),(913,3219749),(914,3252517),(916,3350821),(918,3252519),(919,3285287),(921,3350823),(922,1769972931565568044),(923,4362240008),(924,1783483730447679532),(925,14352044320389790793794),(926,1819512527466643500),(927,1842030525603495980),(930,2271773491464582780496249394085892),(931,3350833),(932,14499618272979467206722),(933,14794766178158820032578),(938,3350847),(939,62128782958640),(941,314468810239376570185897492533),(942,3252549),(943,3318085),(945,3187015),(947,3252551),(948,3318087),(950,14942340130748496445506),(951,3187039),(952,14610298737421724516418),(953,3318111),(954,4612122914324513988628),(955,80273342496875),(959,92368775725188),(960,12876304794493026664514),(962,1026900988382969956),(965,62126769553425),(966,954843394345042004),(967,864771401797632064),(972,2271904730338006202848682145497134),(973,1134987379439861884),(975,1143994578694602878),(976,1080944183911415920),(977,963850593599782998),(978,819735405523927094),(979,9445602264933595422880),(980,54429382639636),(984,9445872510601273245907),(985,1035908187637710950),(990,105007723020320),(993,2679109),(995,14905541226988472623165),(997,1148557009912430780),(999,1121517267924459668),(1001,463901001477644326),(1002,1008926177124515936),(1004,810728206269186100),(1005,1148557008569901229),(1007,1148557009375518910),(1009,1031448024491663570),(1012,15053034108739421585474),(1014,9335065928322052685958),(1016,140204712927415),(1017,9408979025203169960124),(1020,9335169512216416673912),(1022,631425893449098665299034153170),(1028,604183958513249628683049336892),(1035,9408979023552627589310),(1043,307042076661112988414421516332),(1050,123616465476733269268643844),(1056,35738289086496),(1057,2150098844208105591415719610859524),(1064,454917444139106381),(1070,1117012568181407864),(1077,572025878461669447),(1083,35737685065760),(1085,77380587633871627382128813),(1087,633901773896676373164203933900),(1089,633901773527669425848832401556),(1091,32989040254996),(1093,572025877991931983),(1094,8855473082259450224692),(1095,508942496181780497),(1097,77380144799411771899838671),(1099,1116972980930379896),(1101,633902378470248625024578281678),(1103,1747442840008957956),(1109,123615875158396116266024964),(1118,1157557610486235262),(1126,16174612582),(1133,32040113316027771843526676),(1139,106115020161078),(1145,9408924968812025708704),(1147,563009333827960868),(1149,99517077127222),(1151,32040260853950463714189332),(1158,463924093772251215),(1159,69827377741886),(1160,51682885672982),(1161,68725181653069),(1162,9408893426020367302818),(1163,69825297276990),(1164,77077323026176458423279776),(1165,46733271162933),(1166,9408812373322977894598),(1167,46732801212438),(1168,247607957346947703477347958790),(1169,47832447057940),(1170,572024230469492798),(1171,1153061708313116883),(1172,626471413061253009550160543838),(1173,51682885394454),(1174,34088551882774),(1175,9445881522748330311893),(1176,50583374045204),(1177,9408839395470833500310),(1178,9408979012007419617453),(1179,9002984002601855647877),(1180,79791502441535825030201348),(1181,4026966066),(1182,563017031214440493),(1183,5570568245),(1184,495452589698629654),(1185,495452590168531014),(1186,1134995625105686592),(1187,60480052568134),(1188,9408979022452780179644),(1189,1116981226327769152),(1190,1157494381789249600),(1191,12950091770787864870978),(1192,9445881522748867182780),(1193,1148557007965921461),(1194,1148541614803321025),(1195,98967388880948),(1196,12080578612),(1197,1148541614467235975),(1198,65288635762665729982890036),(1199,9445881521099733975233),(1200,12885721152),(1201,12885737536),(1202,1040450275608510614),(1203,69827377872990),(1204,30240126828564),(1205,9076811512942943682710),(1206,572017632124526614),(1207,9445872513898734330044),(1208,9003024536647971258573),(1209,68726724984891),(1210,69827377872958),(1211,9445881522748867313852),(1212,122060287959175),(1213,572024229194113079),(1214,1080924390957080656),(1215,15033368672),(1216,77380587570812985120686244),(1217,9408979022453115945148),(1218,105007722922016),(1219,5132068673494926788620288161873952),(1220,96113661366432238636785710),(1221,9445872508951536042172),(1222,139104663273524),(1223,262470492037476332793191841836),(1224,77078356138432821710004386),(1225,571992890830938160),(1226,9445872513898734166197),(1227,14227628085),(1228,1148541612990840974),(1229,5192923329947815094563755007525026),(1230,572019281996005438),(1231,7932955736241568268438),(1232,247727117905764357),(1233,1108004270019068039),(1234,571992890495336480),(1235,604181237950540163048856125588),(1236,69825498669118),(1237,1139534415481462938),(1238,77380587521269540660576461),(1239,46733808001044),(1240,1148557008301629628),(1241,1148557009375502556),(1242,69826572509251),(1243,572019281996062790),(1244,4612122900578739322892),(1245,68727664812085),(1246,563012082607030332),(1247,74357940935342691024781490),(1248,69827377725500),(1249,35738154827793),(1250,571992890495352870),(1251,53330676531260),(1252,45633759518740),(1253,9445881522749001547998),(1254,144296839291692997547935750815164783443972),(1255,262468981064678267941168398340),(1256,572024230267854903),(1257,32989040255012),(1258,11990861078954968186946),(1259,563012082606768164),(1260,572010484829143110),(1261,47832446959624),(1262,34088551882790),(1263,69827377856604),(1264,42041825443638678169279933591151755396),(1265,50583239802933),(1266,53332018872373),(1267,53332622934081),(1268,8855464076159572877366),(1269,136903761657940),(1270,571992890495352854),(1271,38388007008284184792236081),(1272,508960090515308561),(1273,103912238432348),(1274,563000536660975669),(1275,10133700628),(1276,563017029805252677),(1277,97311141642272),(1278,46732935602212),(1279,67623992074260),(1280,563009333223923732),(1281,67627213692996),(1282,68725651431484),(1283,563000536661000252),(1284,6510256196),(1285,46732801359908),(1286,572010484829003831),(1287,69825297104947),(1288,53332018872340),(1289,53332622876704),(1290,6510329948),(1291,247613700556306142509884555268),(1292,4827785482278566801817606686490711),(1293,1148553160883396798),(1294,9999482902),(1295,10134659104),(1296,9445881522749001547966),(1297,69826371108915),(1298,30240126844950),(1299,4169464113549619372064),(1300,30225949706249592599814150),(1301,563017031214735452),(1302,15369306214),(1303,29139205685253),(1304,68725651243059),(1305,563000534983155732),(1306,9003002017000365522965),(1307,1144031964371361887),(1308,75566940623001156706558099),(1309,53332153114677),(1310,563003284097843253),(1311,9076811516241478590614),(1312,563017031214342189),(1313,311992929939422362203222278210),(1314,6715263423303387627569),(1315,5192923331761462141452026243301538),(1316,130299712094256),(1317,8389140528),(1318,69827377668156),(1319,68727664713781),(1320,144296340851476987808024374821576117501972),(1321,68725315903541),(1322,8389320789),(1323,68726255132717),(1324,572024230469492830),(1325,32040223960462316294815764),(1326,37935298805765),(1327,1040455223679320279),(1328,972895730301067411),(1329,9150553435095270719608),(1330,869298644079460476),(1331,9445881521099733999809),(1332,60480052568102),(1333,5192920848324896149784143857320140),(1334,314470321470415540720478142508),(1335,53330676531248),(1336,572019281996062758),(1337,67627347927110),(1338,9445746396616225038496),(1339,9445872500154570481824),(1340,626468994951359375908892221589),(1341,9445746394417134698656),(1342,563017031214735420),(1343,563012080190726176),(1344,604181237950603191448037507108),(1345,9408852906269715513494),(1346,9445881521099733713007),(1347,9408852906269715611798),(1348,572019282331623472),(1349,9408965512753543889007),(1350,9408965512753543241791),(1351,56631627399206),(1352,1071978770998018193),(1353,571992890495377430),(1354,9335106449725394895010),(1355,68725181661237),(1356,1135007166018068534),(1357,633902378211998707192077582498),(1358,1135033556780195901),(1359,262473514794756239832709087236),(1360,1080994217999302821),(1361,633902378211967181993612247202),(1362,382843355748802580),(1363,9445881522749001416894),(1364,1787965339640979460),(1365,123314603042287727034376258),(1366,508967237811044429),(1367,7584178224),(1368,6174711890),(1369,6510256210),(1370,55531042119757),(1371,34088551628819),(1372,4161200147),(1373,10805764116),(1374,69825498669088),(1375,572010485097603104),(1376,68726255394893),(1377,8302034753247350751377),(1378,9445881522748866920557),(1379,7674777876553801015436),(1380,140204712845505),(1381,1139531666433941652),(1382,122604070322238),(1383,1148555359906676919),(1384,631425893486019173394882666658),(1385,1148536666665402575),(1386,1139529467276443853),(1387,77078356169944826304176248),(1388,68723839320096),(1389,1117015317564457080),(1390,136348636741648),(1391,222655533981702),(1392,981897982156210240),(1393,69822679752751),(1394,1144034165945630846),(1395,9408979023552426025150),(1396,121501739794452),(1397,130299712094288),(1398,9445881489759759892640),(1399,123314344747336099095494722),(1400,563012082607079492),(1401,9335065929974743187652),(1402,563003285440167968),(1403,16912310332),(1404,572025879736918076),(1405,4612194980717128228900),(1406,38085074315869460290191404),(1407,4685936904520669257750),(1408,8389484636),(1409,549493036112371767),(1410,68725651284027),(1411,8389361723),(1412,9408965508355497582782),(1413,130684215305682987609829792197967079325700),(1414,74961370777932934717407352),(1415,69827176046639),(1416,623995532539951399431013286036),(1417,69825296998447),(1418,508966136890007569),(1419,454892702778163205),(1420,30225949706249592599789572),(1421,508967236401504301),(1422,277330608654923736974124138512),(1423,127008492937429),(1424,307042983687456031321362907180),(1425,3099395315889445421062),(1426,1108007568553975958),(1427,1153061709319749815),(1428,7181475876),(1429,1139542110049312935),(1430,30239858483222),(1431,563000535318634528),(1432,9408979023553500029150),(1433,56631425687559),(1434,56631627227183),(1435,59380540940324),(1436,262473817100029646078455365636),(1437,436899746557763616),(1438,463924644199129120),(1439,1153061709319692471),(1440,1459212464192790532),(1441,59380540940356),(1442,55531578957860),(1443,262470492037476332790708486148),(1444,787368252881775604444546121774),(1445,9002997515050206584980),(1446,77380587498735597255950484),(1447,8523702366),(1448,69825297129531),(1449,1157565308946219072),(1450,3431436709216217350150),(1451,6641395388264651079732),(1452,134702322122836),(1453,56631627014151),(1454,9445872513900345000045),(1455,572024229395554336),(1456,1153060606586691772),(1457,572025876515348512),(1458,563009333827764284),(1459,1026940575633997924),(1460,127008023158934),(1461,76170185763930494244798588),(1462,9076766462650871070886),(1463,972895727079120967),(1464,972895730300346391),(1465,9445746396616224669841),(1466,7181475908),(1467,69826370846779),(1468,1148557009039925461),(1469,562985691710398496),(1470,98410317651988),(1471,9408979022454189686972),(1472,9408979020803512697013),(1473,70730204196258027511496836),(1474,2271899778577775274351287710793772),(1475,15053047628335000698926),(1476,12064648055249806393410),(1477,571992890025566240),(1478,1148557009375109293),(1479,981902380337037398),(1480,14757962747159199006766),(1481,972895731106373767),(1482,50583642480708),(1483,1153061708313116865),(1484,9445818439365111021713),(1485,53332488609824),(1486,1012663062870791358482986754068),(1487,1153061706366836926),(1488,122408425186410819356295234),(1489,119688342092277903713206338),(1490,68726725025851),(1491,8302025743848535875744),(1492,11732629165626513375286),(1493,121502545199136),(1494,563003286044188704),(1495,2007235863874411869402933874027032540761743364),(1496,1010197460063806521014512951362),(1497,1080983771162443888),(1498,486444291670548557),(1499,7181320242),(1500,118211795656837),(1501,68726725247067),(1502,62129655373895),(1503,1108004270019068111),(1504,73752444949314404689027219),(1505,1080995317645164735),(1506,77078356151936474907336882),(1507,53332488618049),(1508,972890232742617221),(1509,572025879736934462),(1510,999917878961954951),(1511,9445881522748665798861),(1512,7674638264415596716172),(1513,125356473090102),(1514,98414478770258),(1515,8389304402),(1516,3800484178484821090336),(1517,454899300049461268),(1518,11601851323299260587757382152198328815997503840279),(1519,1468220762757849127),(1520,16174809152),(1521,572004985794388021),(1522,463906499438460975),(1523,463901001544548359),(1524,17614360195764928077450771906454241284),(1525,56631426162767),(1526,7674638256168252850309),(1527,35738154803217),(1528,55531511914501),(1529,9445872508950931742893),(1530,563017030878896181),(1531,8389402718),(1532,53332622876737),(1533,123315119627687931564097602),(1534,9445746397715736682656),(1535,1153045214162182304),(1536,572025879736934494),(1537,4686036006804967432240),(1538,51682885484599),(1539,76473782561672966145056988),(1540,9335065929974743072916),(1541,9445881507353825247377),(1542,5192923331761572848966106428833989),(1543,4612194980715181908021),(1544,131404995559591),(1545,9445746397716005200032),(1546,81304430810679363213336642),(1547,508960090381090833),(1548,136905774923902),(1549,604180029024783603212443861124),(1550,9445818456959444811989),(1551,959366237707739270),(1552,97314363261036),(1553,572019281391935567),(1554,1008927827197329615),(1555,1148518522240155798),(1556,131398552535110),(1557,3099395315890183536646),(1558,9445872506202488479932),(1559,563003285842878496),(1560,9445818456959444770976),(1561,52232909922324),(1562,51682885648403),(1563,47834259308599),(1564,5839020087),(1565,5704802357),(1566,5704925252),(1567,118761685901447),(1568,69825297096763),(1569,441397847553171511),(1570,4362256404),(1571,9003002018649834406021),(1572,9187469459386929922181),(1573,6509740052),(1574,7969952820925654245509),(1575,6510313552),(1576,391859900516835360),(1577,3557031958),(1578,6509994006),(1579,53330676203540),(1580,423386197419933718),(1581,47834460512288),(1582,981901280825409620),(1583,549493036112338997),(1584,9335079391288017813558),(1585,572010484829167681),(1586,9445881516150320775343),(1587,2576128490155799620174094440783916),(1588,10847149439983603335174),(1589,1148557008301613246),(1590,1053966022494265479),(1591,47834460618805),(1592,9445881514501254799550),(1593,5192923331761572821935160869372066),(1594,9445818456959444811991),(1595,9445881516150522241214),(1596,549711876332749477534313398420),(1597,999917329072046230),(1598,9408695262138332397718),(1599,69827377766453),(1600,30830043577577798159613956),(1601,391858251249369095),(1602,1468229559052197894),(1603,311992929976338370547801489474),(1604,35737685082132),(1605,35737819324436),(1606,7248584771),(1607,46733606690866),(1608,73752924452054386326446228),(1609,46733606707253),(1610,1031443076219551892),(1611,77380661434355418943291456),(1612,563012082741321764),(1613,68723436593188),(1614,1153061708312993982),(1615,1153061708514320574),(1616,4026982453),(1617,110016824881920225047052356),(1619,8389042226),(1620,981897982155816976),(1622,8389140542),(1623,122601385639958),(1624,631424986976139899957829845014),(1625,1148557009912447198),(1626,1080994217999245484),(1627,1121518367436087431),(1628,62127776063527),(1629,9445746396616224137297),(1630,9445746396616225063119),(1631,633902378359595187678180262094),(1632,633902378359608698477062373582),(1633,4686035998007800373303),(1634,1139534415213011140),(1635,9445881507354093674656),(1636,2515298598550835422096582739853378),(1637,139102651064525),(1638,62128917299217),(1639,125908511531156),(1640,76473782561602588071436305),(1641,69826371084375),(1642,572017629976780822),(1643,30830486412040401280090116),(1644,2576128491667288936085707345477676),(1645,46733271195701),(1647,1022438075987951764),(1648,53332622811168),(1649,262463237744553761983627837444),(1650,19949268479188366558019588),(1651,1747451633954234372),(1652,152464114477142015958780054190553332850734),(1654,1319590975911280644),(1655,32038674285319895036256262),(1656,572017631654699070),(1657,262470492037476332790507159556),(1658,68725987065921),(1659,495452587550883862),(1660,572013781216305199),(1661,999917878961954963),(1663,572024230469533775),(1664,105565801316527),(1665,2150150839503402592754188985565204),(1666,119687567288493311217205314),(1667,68725181481013),(1668,8117540287063663362181),(1669,47832917008437),(1670,74357719596934552016576681),(1673,572025878663061566),(1675,262474119257666047147430658054),(1677,2576168108166508387948204992708652),(1678,46732801130504),(1681,20771479616327491572077834781940203566),(1682,3099395315891592929286),(1683,4685972946511357853718),(1688,53332488618001),(1689,62128917282833),(1692,51682885427238),(1693,572010484829044791),(1695,549493036447842323),(1696,423386199232012307),(1697,9408979019154983493822),(1698,121502545084448),(1702,2150170653798360943369593620054020),(1706,9335065929974877429893),(1708,17614096554156082120668585983862038572),(1712,1315079681447600149),(1713,55531914371117),(1714,2251609936497372893390938420232236),(1715,15089914069593136472110),(1716,9076622340864583655447),(1717,32038674276312695781498884),(1718,68726725238869),(1720,2150158270771006118243477641109550),(1721,262463237744594295481530769412),(1723,18777597050402363529304283675741339692),(1724,69827377856572),(1725,572017632124346423),(1726,4686036006804967137335),(1727,90713736257556),(1728,2292182188181463838263381710028846),(1729,116004651442196),(1732,572024229798355023),(1733,8302025743299115614368),(1734,68725584339012),(1735,1643872141999194156),(1737,46733808074805),(1738,69826370871355),(1739,15089936610131060293671),(1741,2292174757820739162940200808988716),(1742,51682885673015),(1743,17614238568165740802326436309092384812),(1746,68726725271643),(1747,423388948346871841),(1749,1010196855158174857030877593632),(1750,1842020080779714564),(1752,68726724976693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233a652c57b10cd 0x2c9a655c6c30d82 0x35fc4c04cdd8d82 0xa746bf4ceb853a) (w 0x16f4675898a99fb 0x343e33c8ae499d7 0x218a688cb271091 0x235268ac6d70db2)) (q (w 0xe40e84d119a22 0xbdc57340398ab6 0x1b6c46a41d18cbe 0x1b1436188629a33) (w 0x347c68c88729a3f 0x3486593883e9a33 0x1ada051c0e90145 0x3442694c65f05ee))) (q (q (w 0x13b427a88d31a32 0x1d7c3934d2b89ce 0x19dc6944d2d869e 0x1b1441e88211046) (w 0x1892697c83d1046 0x17c45984d358d46 0x3a455b4d378cb6 0x24560238914956f)) (q (w 0xbba0ddc0470375 0x11c16042ef808e 0x2a560238a948583 0x2a8a162c0470589) (w 0x11c0094aa3808e 0x266e023899a8027 0x62109c0470425 0x11c00e4019808e)))) (q (q (q (w 0x2b460238ad0803b 0x842523c047148d 0x11c5c14211808e 0x31ce0238c729707) (w 0x31b217fc04705fd 0x11c10a4c6d808e 0x8561278624808f 0x2c0a127cb0111f1)) (q (w 0x4c3ec4b038cde 0x351e1ed8c869a7b 0x20ea6a4c2d90e79 0x104c2e54d2f9a5e) (w 0x24d429b86930836 0x24d632586c30cee 0x352e009801d0f49 0x1eca6a7c01d0f35))) (q (q (w 0x3546009801d0032 0x2ac26a9c06f070d 0x8746414d578846 0x2f865f0886c9ab7) (w 0x34f2080c05d0201 0x202269ec01d0032 0x743bf48098686 0x16244714d5d8026)) (q (w 0x35be1848c649abf 0xc240dd4d75858a 0x36165998c689aff 0x41c37e804508c9) (w 0x108c0a380bd1b5a 0x364630e82389b0f 0x214a6ccc265034d 0x646a74da18b1a))))) (q (q (q (q (w 0xaac39e4d4f8026 0x3344164da3853e 0x36be2c088ee9b53 0x20c26d9c5430aa9) (w 0x173c35c4db58b02 0x36e62c488009b6f 0x2e026c3c0cb1b0d 0x355a5c0c6c11aea)) (q (w 0x108c61b4d75897e 0x36f62c4884a9b77 0x36ea6dfc8ff14b5 0x132442b8d479a8e) (w 0x146ab848d0996 0xf5c1f08aea9b83 0x2e04643869310a6 0x21243e684c90d86))) (q (q (w 0x19dc002848d09ce 0x355c2568dc10c96 0x2bac2648d4695d7 0x35d40028d57091a) (w 0x351e151831a95d7 0x36fa575cd9915d5 0x20946dfc0e7018e 0x12346434dc195d6)) (q (w 0x236e6c388da9b87 0x355a6c3c05f020d 0x29545ab4dc39b86 0x2bac6e08d751b8b) (w 0x23fc0738a5a95d7 0x21dc0fe8d0291ff 0x34ac6558139055a 0x21f42738c871a22)))) (q (q (q (w 0x110c1db88ff11a6 0x108c6ba887d1b52 0x2bac1188d57091a 0x72467348ff94aa) (w 0xc434586ed0a9e 0x364c11d82410c3a 0x339e06680e501c2 0x147c4a2814f0ddd)) (q (w 0x1ae432d81f69a07 0xbf4361899915ce 0x21c24ccc857107e 0x7443774d1184d2) (w 0x340c47989991a22 0x7ec43b48f38a3e 0x71c42180771333 0x1c3c38e810d023a))) (q (q (w 0x336c12080310de6 0x38447982ad0272 0xf6c23280dd01ca 0x108c61d8443190e) (w 0x147c24684ad09ce 0x2bac06881a711fe 0x23fe6ab84c90996 0x340e42685771095)) (q (w 0x344640e87f11005 0x207440181d11009 0x18942a681709a57 0x1bf437686750e42) (w 0xa9408b82b70146 0x25a411d84430062 0x87400280d10996 0x2bac47f824d1ab6)))))) (q (q (q (q (q (w 0x45e6ab848d0846 0x216440f826910e5 0x236c5774675822e 0x366442c48db89da) (w 0x21403b48ff822e 0xb4c08e8317038e 0x1c3c38e8261021a 0x23bc37986630312)) (q (w 0x42412085630052 0xab410d8621043e 0x3940708c8f0272 0xf6c1f0846501ba) (w 0x33422183b71b86 0x19d446d88ff107a 0x207c6ab848d0846 0xc5e08b8859113a))) (q (q (w 0xc5c08b889d1b7d 0xc5e137883e822f 0x369c29546759b32 0x208413488228e1f) (w 0x1c3a33ac67511b7 0x1682387c117097e 0x1686084852d00ba 0x16041a589cd10cd)) (q (w 0x1aca47fc42312c2 0xfb61be83ed07de 0x1bf42a682870c49 0x145428e8ae08a9b) (w 0x8ec58b854c92c3 0x20ba2a6c443047a 0x163441b4aeb8b12 0x367433a81a69aeb)))) (q (q (q (w 0x2cd418e4da7822e 0x34dc4e6884c863b 0x110c08482c50052 0x31c09c86970a1e) (w 0x192c36184c9096e 0xcd425688570cee 0x273621184610092 0x2ac269bc66d0931)) (q (w 0x1f344248423139a 0x37144888d9914aa 0x36746d3870f022e 0x9a443149cd822e) (w 0xabc6734da7901e 0x15340188a1699cf 0x86c2a64dc1847a 0x6642c48c7d118e))) (q (q (w 0xc1c6d38ce710fa 0x212406e80e501c2 0x36a44f18d9d1222 0x273411881170846) (w 0x1536387880f10fa 0x1c3e2218dc10881 0x369e15581690471 0x23ca6d4ca531399)) (q (w 0x12b46d480dd0a1e 0x45c48884230882 0x27342a681a701a2 0x31c54b870e8a9b) (w 0x356c002891101d2 0x108c2a6824d043a 0x2732074c9cd022e 0x2664031454d819a))))) (q (q (q (q (w 0x1be45ed87030e7a 0x4240188a290de2 0xab409c821f0482 0x11840248c3b191e) (w 0x108c2218441076e 0x3a42a6891101c2 0x3572074c117139a 0x646a5454d8032)) (q (w 0x266617681ba91e7 0x36744e6c26910b1 0x3a4439881f022e 0x356e1a58cf29a97) (w 0x367442c8d991079 0x16826aec11701d2 0x10ec46a8489028e 0x11841b1866708b2))) (q (q (w 0x108c06684430686 0x16e42ea860c8913 0x50c1198407166e 0x2cd42cf831f0632) (w 0x1df43cb8bdb0e7a 0xedc6d68a170df2 0x278c244851f0886 0x334387821f0c42)) (q (w 0x244407280e119ce 0x11841b28d5d113a 0x45c2118d4b01d2 0x45c1a58d5e822f) (w 0x108c066881f0886 0x207c6d780e91aba 0x7f418f40e981d2 0x16043d9411785b2)))) (q (q (q (w 0x16e60a788488913 0x19d412680051b7d 0xbcc4cc4675834e 0x1cc43b4836c8e1f) (w 0x79c0258999830e 0x119466a825d0ac2 0x3a416d84f50846 0x15840f3899899cf)) (q (w 0xb6c356825707ba 0x244421184610092 0xd2c455425781d2 0x1bf24ccc423087a) (w 0x29426a5c0bd0196 0x2741134a519332 0x2c144ef85490c4a 0x19ac017843d153e))) (q (q (w 0x29441cd42278eda 0x13cc2218931076e 0x3a4232833509ea 0x4e452e45498846) (w 0xedc1cd88ab14a3 0x1406389310886 0x13d427986750846 0x339a455cd9901d2)) (q (w 0x17643544a5d81ce 0x42c2118226953f 0x614534410b8cd6 0x30f62118c3c844f) (w 0x1c0c15889390e6d 0x12419a86f102ea 0x29440bac42308c2 0x24c41db88ab1222))))))) (q (q (q (q (q (q (w 0x30f40748675018e 0x22ae455891101c2 0x42c498899915d5 0x13d461e88251762) (w 0x3a433a880109e6 0x29445d7410b9156 0x31c4988549076e 0x13bc2798c3d0216)) (q (w 0x22ac41280e90cea 0x5d41a58aea8217 0xedc21e80e11002 0x15261b28db482eb) (w 0x244461e81751561 0x3a433a84230216 0x297412b410b9156 0x31bc085c6750216))) (q (q (w 0x95e0e4823882eb 0x19d636b840f0a79 0x1822455cb0f0631 0x2e7452d49398bb2) (w 0xe6c21e810b0eb6 0x3a427a84f3076e 0x355c3adc1750666 0xc418882409333)) (q (w 0x3845148a170212 0x10f4199842317ba 0x323c5078049076e 0x108c230810b01d2) (w 0x23fa528c9991222 0x118402482690666 0x1d3c17148ff8846 0x12dc47f4a5b8e6a)))) (q (q (q (w 0xedc4cc891114a2 0x5c411e48ff82ea 0x2976396877094a3 0x12dc2cf8b9d830a) (w 0xd944ce85350a86 0x16042c4884d1096 0x214c48884610092 0x266407484230b1a)) (q (w 0x23fc0ba83b70666 0x3a421189e281d3 0x3672074c1a70216 0x108c4f180e90eb6) (w 0x9bc43440e98216 0x165c2cd86a905b6 0x213a085c0e9102a 0x20cc08581759b32))) (q (q (w 0x1594472410b81d2 0x16642cb817d0312 0x3a40ba88328313 0x13ec3b7877882eb) (w 0x181c1038521080e 0x16545c088f1155e 0xe641c783950fde 0x12b427388fd0b2e)) (q (w 0x193c64841a79262 0x2dc21e8b7511b2 0xdec0148b0a89f7 0x12f427d8443020a) (w 0x16543458689053a 0x9bc43488890732 0x20544198dbb01ce 0x166c31282250436))))) (q (q (q (q (w 0x5d407485990846 0x23e406381a689f7 0x9bc434810b09f6 0x42e07488151066) (w 0x94c2b2858111c9 0x166c21189110c4a 0x5d408585990b2e 0x2392085c0e9102a)) (q (w 0x117c13085630cc6 0x1aa41698c4501ba 0x165c46587f111fa 0x23e406681890436) (w 0x213c134886917ea 0x16642118625043a 0x16542cd810b102a 0x374613417581d2))) (q (q (w 0x13bc29188fd0206 0x278c0c4821b02ea 0x8740668815109e 0x1664211859b0c4a) (w 0x23f20bac0e90216 0x244435380dd184e 0x874427818902ea 0x166c21186250436)) (q (w 0x3a440a85990b2e 0x42e4ab80e98216 0x49a0bac0e50df1 0x4c203ac4c900ea) (w 0x1afc4a8413183ee 0x69e2c488de8313 0x3a413682651071 0x9b6286885c84a7)))) (q (q (q (w 0x14f227dc50d0ce9 0x143c43f86930786 0x217233ac6770d86 0x101458a475b8a2a) (w 0x1de62e88a728edf 0x24e247fca031455 0x6fc3044931961e 0x255e6338d1a92a3)) (q (w 0x2666276836508cd 0x1754539c1810ac9 0x2dd62d68d229617 0x316a365c2fd0d95) (w 0x2154137886f0272 0x94e13980e904a6 0x110a139c66b1455 0x94c0854baf8052))) (q (q (w 0x94e0218c808217 0x2ec62f7865b1661 0xbba3adc51d0eb5 0x136c69e4bdd8b82) (w 0xb744554c3d89a6 0x108c54b810a9157 0xabc4ff8bf4952f 0x3a454b890693ff)) (q (w 0x316e0fe8938952f 0xe6a54bc58f152d 0x7dc35e4c6f9b5a 0xc455241338266) (w 0x305e0a48c169923 0x159a673c2d51ab1 0x12d44c74d1b8086 0xc422144c7898e)))))) (q (q (q (q (q (w 0x96c0f18afc9a47 0x363c2db4d579a16 0xc0e18182609ab3 0x50c6aec2070641) (w 0x27d26c7c7bf1abf 0x196c09849f58996 0x366620b85408263 0x19f414a813114cd)) (q (w 0x14fc1e08b9f10ba 0x143c35c814f0a76 0x5a44c7413185fa 0xda41b28cf2852b) (w 0x8f46918a1699e7 0x223e0a4888e942f 0x5c2691ca3b0215 0x36a611d823d0556))) (q (q (w 0x23426adc3451ab5 0x21bc4a686db09de 0x356c2214daf8d06 0x108c6adcc8f0442) (w 0x31126ddc10b019a 0x33444a8dbb01ca 0x13cc27a810b1b5e 0x2a5c46886c31212)) (q (w 0x36ee07481a701d2 0x247a6dfc6f90335 0xd2c3834dc1828e 0x370421184430882) (w 0x13b408580cd112a 0x3a454b8dbb1b5e 0x36be07281028e0f 0x1c1e0748707034d)))) (q (q (q (w 0x175c5118c8f0215 0x42c06684231ab6 0x1aaa511c91101ca 0xd2c37c8bdb0336) (w 0x38406684230886 0x2444511867101ca 0x24040d38a238216 0x1b6c36b890910de)) (q (w 0x225454b88d10d86 0x42c4f2870701d2 0x136c42e47078846 0x1fc44684c8f89a6) (w 0x33c62eb8cf09ab7 0x28826a4c2d51a91 0x36ee32d85f10612 0x24022e3c5c712ed))) (q (q (w 0x36b2511c58d1446 0xe6c081810900c2 0x4e415680cd00ea 0x2ac203ac4f309ea) (w 0x5340398ab1895a 0x108c27380750f7e 0x1fc44848a23112a 0x23443838895152e)) (q (w 0x215469180e90216 0x1d607481a701d2 0x902511c75d069d 0x324c03a4a97804e) (w 0x9a443740758216 0x3142691c0e900ea 0x139c03987bf026e 0x108c57488d1029e))))) (q (q (q (q (w 0x21540738911019a 0x21bc08587071a46 0x33450880e900ea 0x163c383c10b0846) (w 0x2d631a80b498a3 0x348e07283691281 0xb746e0c20319dd 0xa744c14dc385ae)) (q (w 0x145428e88f29b8b 0x1adc1698d0a9b8f 0x19dc32a891109ce 0x372630e8a589223) (w 0x33023edc7db1229 0xe9c24d86b30c22 0x25dc3f9894909c2 0x2a9a270c6770c86))) (q (q (w 0x330633b86b507e2 0x9ac2778d9d1005 0x134c2a64dcb8b1e 0x2ffc128853b1b9b) (w 0x139c48d829d029e 0x200c36a84871b3a 0x2002128c26b101e 0x163c6e5825104e2)) (q (w 0x2446073891084a3 0x207c488826b1005 0x244612886d50b1e 0x207c164857f09c1) (w 0x163c21d89111002 0x306428f82510daa 0x299a270c2510b1e 0x1b5440786770caa)))) (q (q (q (w 0x163c12884e1103e 0x21fc33c8ae084a3 0xb142e38aa289c3 0x20122e3caa70612) (w 0x206a128c58f04a2 0x244612880e90e0e 0x23d22f8c5f11a85 0x946128891101d2)) (q (w 0x2a5416589150be1 0x244630c8a588be3 0x6ea551c2690f99 0xc040dd45c18b82) (w 0x350e53b8dcc9833 0x29b26cec58b1035 0x372e35586a705ae 0x1ef26bfc3011afd))) (q (q (w 0x17e45104dcd826a 0x2ba62118ae89b9f 0x34426e8c4e7164d 0x374e12886831926) (w 0xa44130817d0ac9 0x31cc1678537025a 0x34040eb83c314ee 0xc3434b869310fe)) (q (w 0x375640885430f8a 0x37226ebc40b1979 0x1534209853709ce 0x19a433c86251bae) (w 0x200c32c8ae91baa 0x150c24384231926 0x374c40f85d104a2 0x15fc40988191022)))))))) (q (q (q (q (q (q (q (w 0x196651d8643101e 0x196251dc2db1339 0x207a32ccd9d01a2 0x1b4c35f880f18c6) (w 0x153232cc2510cb2 0x161c32c4ae98a2a 0x318e3b6819a8cb3 0x20026e4c3f9104d)) (q (w 0x14546a846598cb2 0x375610f898e9ba7 0x373a6ecc3c310fd 0xa3c1674dcf9982) (w 0x37666ec8692851f 0x368a181c18f0605 0x174c6bb4ddb83fa 0xc0e33183029aef))) (q (q (w 0x297a3f9c6430fe5 0x11d46aa4a5f88f6 0xa1e34282869aab 0x299a342c3b716a9) (w 0xcdc4e74a678da2 0x2b4628d8ad0939f 0x2c62590c1c31641 0xcd466b4b198666)) (q (w 0x28a619a8a2896ab 0xdfa051c2250145 0xcd468b437f8ca2 0x2dd62ca8b7499af) (w 0x33ca68bc5951b01 0x1b440984cf3866a 0x35de2cb8d768263 0x2dda3e9c1810fa5)))) (q (q (q (w 0x2ca40284d8185be 0x28a60228a2880a3 0x341a051c42b0145 0xc045234d078576) (w 0x140c26985369bbb 0x378609c89229bbf 0x196412882671006 0x378e08d84448cb3)) (q (w 0x1702676cced02dd 0x170634b86990cf6 0x98232cc58f0cb1 0x9b26f2c6310c76) (w 0x1d440d426d8a06 0x1d632c825111ea 0x206a128c1cb0c11 0x162440d41a7834e))) (q (q (w 0x36ec6ee87de8cb3 0x2ff23efc6c10cee 0x192c2e34dbb8a16 0x1d22e3c6bf0caa) (w 0x140c29d4075818e 0x102c5d34de789a6 0x2c661d88b18974f 0x1d26f4c2db1005)) (q (w 0xba40dd4deb81d2 0x1a5a174c64b058a 0x2d52315c6370c56 0xf7466b4ded89ea) (w 0x37be6f5880a99af 0x210a6f8c0e10205 0x37ce5ed824102da 0x1db4642848f08c1))))) (q (q (q (q (w 0x3942314c858ed2 0x123e3b68c85091e 0x123a6fac19b0635 0x15fc40d448f87f2) (w 0x37e633c887e9bef 0x15326fdc4110a71 0x16a6fec4d509ba 0xbdc660405b80ce)) (q (w 0x139c0e88a369bff 0x380e2f889489c03 0xa74197820f1335 0x19dc43d892e9c0b) (w 0xc3413f487b8c92 0x2aaa703cdf70cce 0x276419b84290dfa 0x2d3c29683f916aa))) (q (q (w 0x38141204e0989de 0x38243d580270296 0x207c2bd8819080a 0x14b402084ad1c06) (w 0x37c408481030a56 0x20143248e0105ea 0x11643e2880b1002 0x200c703855d1bd6)) (q (w 0x199c13f4e058276 0x15d42964df79bee 0x283c5d486a69c0f 0x90411e8c410c3a) (w 0x382464280270ea6 0x3384296804107f2 0x37c408481030a56 0x20047008819103e)))) (q (q (q (w 0x1b643628807102a 0x157422c8df7061a 0x16a5d4c8031c0a 0x98202dc19306ea) (w 0x4ec5d443758436 0x245c1ee8d649753 0x118c233896d0852 0x35962778b5119c2)) (q (w 0x8ec387818f06e9 0x198c14e82cb152a 0x16942ff892886eb 0xc6c6ed831e9253) (w 0x12045b94ddb8336 0x38061ed8b5496e7 0x381626984db18b9 0x19242e2835b0ab5))) (q (q (w 0x266c0c78de49c13 0x203a4cdc32f0d2e 0x57c6f24ba99752 0x9824cdc6971336) (w 0x266c1ba816102be 0x37417a83758cc6 0x1a5c31c82989337 0xa6636d84d90c92)) (q (w 0x11941ed804516a9 0x8ec31182211256 0x3bc0108299053a 0x266c2ae82f506ea) (w 0x41432484d90db6 0x136432488011336 0x37bc5d4814f0db6 0x2e4214cc8031bee)))))) (q (q (q (q (q (w 0x137442e43758352 0x160414c499b89aa 0x2d560fe8df28533 0x4e46228d690635) (w 0x2ea6101819a9723 0x2df61568b7d1721 0x37ca5c8cda31be5 0x37be16e8d698622)) (q (w 0xc4408180e102e9 0x1cf20bac23b162e 0xc826fbc2a10562 0x12625d4c31b1752) (w 0x126627984290ce2 0x382e15282b70e79 0x383612081691085 0x301a707c0290aa9))) (q (q (w 0x301e2df8ad50c72 0x376c5d4819d1b45 0x384610f823a9bb7 0x1cd2709c42b1901) (w 0x3204395842b176e 0xdec0e28283030e 0x276c44381e3004e 0x8744b48d0b04b6)) (q (w 0x3856073824d000a 0xa642ae85811002 0x118c1708e128533 0x9340028c0518b2) (w 0x6fc1904e1381ce 0x119a70bc2ab0482 0x12044414e198096 0x129e24084a69c37)))) (q (q (q (w 0x386a70ec4d91c36 0x7419d4e1b816e 0xd841ad83ad0032 0x2d3c2478dda86b7) (w 0x14b4277814719c2 0xd860a384ef0ade 0x1182247c0c50531 0x200219bc335066e)) (q (w 0x123e2478e1f8b02 0x39c62c8e191c25 0x38662c788009c27 0x2922710c7f10ffd) (w 0x5c2444a4983d6 0x1c02244c01b0022 0x388e002880306f6 0x38966f585811015))) (q (q (w 0x34f2713c5cf159d 0x118a714c4d509ba 0x38b62798e2b8852 0x1eaa6a0c42b1a81) (w 0x1eaa02dc20700b6 0x2dc2274e2f840e 0x2e1e39f8b869c63 0x2c5a6ffc65f1bfd)) (q (w 0x135443f4e33819e 0x1354218844c9c6b 0xadc57e4e378c92 0x214c134881895fb) (w 0x21b409d81b51c73 0x38f60738c549c77 0x14544a489910d71 0x2f3c324854d1bfa))))) (q (q (q (q (w 0x1ae24c8c2fd193e 0x135428a892f0c22 0x4441674611875a 0x1354255887b0d2e) (w 0x327c35b8ae10c66 0x19dc5e789610c92 0x35bc32f8dc68223 0x258617e8a95008e)) (q (w 0x371e09d81b51399 0x258271fc7c51321 0x38f447949619c7a 0x25844a4826909aa) (w 0xbf464f8bcf0c92 0x2f3c64f8e3f0c22 0x187c540461185fa 0x9bc40c48f38842))) (q (q (w 0xc061808c9e92c3 0x11e1658915008d 0x58c1d684310c81 0x36422a491582c2) (w 0x740098019067e 0x19242e2835b075a 0x19dc1848c729503 0x38fe09d89228613)) (q (w 0x2eca720c0c518ad 0xf242274e438cf2 0x19dc324892f10fe 0x391e31c844c9c8b) (w 0x192422a80b719d5 0x156c01d845499d7 0x392628e8d6e8077 0x19e42a6814f09f5)))) (q (q (q (w 0x4d450e44fb932a 0x30b42df84fa932b 0x170227dc4d90592 0xbf464f45c1952a) (w 0x135426e87d4943b 0x31c617d8c709c97 0x2ec064837b0df1 0x150c640825a9c9b)) (q (w 0x11541a185510c42 0x2dc06180b906f6 0x393e0738103020e 0xb6416a8e4d0e79) (w 0x342c6d38103020e 0x375a726c21d01ce 0x3442728c4d90902 0x260c14e86831942))) (q (q (w 0x254c40084d90c92 0x390c43f4d1189b2 0x343e687887e9c87 0x15ca638c5f518e1) (w 0x6462f9819106f2 0x37ac44380eb1a49 0x39121bcc5430aa2 0x39c2408a77132a)) (q (w 0x192433b84d910fe 0x39163b0834c8be7 0x5b46468551106a 0x318431086230442) (w 0x37ac062823b0482 0x1a7c7018269109a 0x260c14e8b790b4a 0x19dc26c887f075e))))))) (q (q (q (q (q (q (w 0x9a441085f30c92 0x13644a985f31546 0x10846578aa69547 0xb4c05b84550c66) (w 0x39c3248d0b110e 0x4e470d8102995f 0x1bba70dc0e710da 0x102c29b46ef8d3e)) (q (w 0x1ae272ac4811ca7 0x395e680828f0bf2 0x14da72cc0a501b1 0x185a72dc4810826) (w 0x103c65e4e5d8bf6 0x120c26c8558997b 0x2a043d88af28ab3 0x1ec626c864906b6))) (q (q (w 0x373a540c3ad067d 0x143429f4af39a02 0x142c5d84e5f881e 0x2fce5f982e89763) (w 0x1f742f385e91c0a 0x16fe2df8c5c8bcf 0x30622f4c2df0e79 0x2d9a60ccc9f1c92)) (q (w 0x14745744e618a2a 0x19dc40984a91cc7 0x14746e94e65979e 0x291c1808d509ba7) (w 0x374c5c08d6f09aa 0x2f3c33b87eb1062 0x291e28a8b808603 0x188c6a8cda719dd)))) (q (q (q (w 0x374e0f3898e9adf 0x207a733c8fb1001 0x264640287c51322 0xe6c58e80610df9) (w 0x3140848df11b5e 0x13bc2968ce1157a 0x204c2a18b3d1b5f 0x205440385fd091e)) (q (w 0x39a609d89911002 0xb8406185611901 0x40c62c896d0096 0x39c69d813b180a) (w 0x39a41188e671a82 0x3016403899109de 0x2042733c081006d 0x271a602c80f180a))) (q (q (w 0x37f464f82ad05a6 0x15441a18cae9cd3 0x24bc34b85a5053a 0x19dc73285431cd2) (w 0x2ba2732c649103e 0x2f3c1838b27193e 0x3014732881f1006 0x327c7248ddc95d3)) (q (w 0x37f45234ddd8cee 0x20045e78ddd0a9a 0x291e57487c5103e 0x150c59b8b3d0529) (w 0xb74590857b1026 0xab455e831b0642 0x2d445a786910d06 0xa562778ce10bfa))))) (q (q (q (q (w 0x37cc5908235166d 0x50414a42358642 0x263c1588bee852b 0x76c574c575163a) (w 0x14ac67084ad17e6 0x20040a08abd0a5a 0x2d3c34885fd0f8a 0x291c14a84ef16a2)) (q (w 0x39845c04295980a 0x2ba2523c7e71bba 0x2d442968ce1157a 0xa544084ae989de) (w 0xd5401d4295901e 0x18dc31c82cb0592 0x16f432481131316 0x18de2568a148077))) (q (q (w 0x20144c884ef0076 0x754019403b852a 0xd5467541d5812a 0x11524c8c1130c72) (w 0xd5432489810492 0x44c31c85bd1002 0x327a089c9911316 0x207c6fe81410f7a)) (q (w 0x207a124c113053a 0x16f4324824912ee 0xec08984ad0ade 0x275201dc80f052a) (w 0x14ac2968b410966 0x15440b68d2b09ce 0x150c59b8379167a 0x207c4008e031026)))) (q (q (q (w 0x20443e28815100a 0x19246f58683100e 0x172c1d785a5053a 0x84c5e8411383ae) (w 0xb0c54a813f0f56 0x92609a87c5100a 0x172c1e783c30226 0x52c04a411383ae)) (q (w 0x1eac109807f052b 0x20144f882c3152a 0xf0c27787c51032 0x44c0eb85cb079e) (w 0x172c1e183cf0492 0x123c409411383ae 0x207c277881914b2 0x44c49786930cd2))) (q (q (w 0xb2440241138c92 0x3272089c03b0226 0xca124c2fb0bea 0xfdc3d582130106) (w 0x14ac2948135027e 0xb2c54a8249146e 0x1f144028dfd0586 0xce26e84ad08b2)) (q (w 0x4d457640838226 0x1eac0a58ac68227 0x44c29783f7080a 0x37f42e581cf03b2) (w 0x25dc4a483cb095a 0x200a0e7c8190c92 0x123c131813b1c9e 0x1a9c52c81eb1026)))))) (q (q (q (q (q (w 0x169431c86690d56 0x201c32486990d2e 0x28dc40f88191022 0x28dc31b8459039e) (w 0x20c22c8805039e 0x34942a840838076 0x251c1b485431be6 0x1814301848f1026)) (q (w 0x204440a88191002 0xc840ef8deb100e 0x73e2968ce10636 0x197c3b68d491005) (w 0x13a443f86b7075e 0x80c33b84e709da 0x205440c881f039e 0xb4c1908649100e))) (q (q (w 0x4b461341cf8636 0x2c9c03f8b2b012a 0x3524401822905fe 0x12cc43f876d079e) (w 0x38bc1fc8677125e 0x206440f82c50406 0x192440387c5102a 0x33841fb82cd03f2)) (q (w 0xc8418d852b0a5a 0xec041829d039e 0x200c1d78ce6812b 0x80c33b8b2710fe) (w 0x201c40a8819103e 0x25427384ed09d2 0x20c32483210636 0x20c0a0829d0076)))) (q (q (q (w 0x263c16a8802812b 0x207c10183ff164e 0x77c40388151032 0x139c27684e9025b) (w 0xc8418d852b0a5e 0x2542568141053a 0x1db204ac03b0106 0xc845d4860319a6)) (q (w 0x33842ba8819039f 0x13bc5a786910a5a 0x20c14e80950282 0x7f46fb40958076) (w 0x1db46a4831f0636 0x2c9c27483ff1006 0x50428e852b0a5e 0x37f42e583d3037a))) (q (q (w 0x25dc34b83cb095a 0x205440386490cee 0x1244ec41d99032 0x66c4c78c850852) (w 0x63c0dd81bd1aca 0x173c40988031432 0x1a9c52c897b05a6 0x18ec334867b0d56)) (q (w 0x15d434b862b18b6 0x14b467084ad1252 0x20543e288070a56 0x28dc0a0818f96a2) (w 0x116440c81d9103e 0x7ac30441d98c92 0x20c04a81d88427 0x28d444340838076))))) (q (q (q (q (w 0x325c51088030c66 0x2dc12040958c92 0x82421881bf08aa 0x173c2fa86090a9a) (w 0x2aac1aa8747012a 0x14ac29684b3080a 0x1f6c40a88070c92 0x16940ed88050f8a)) (q (w 0x248204ac92f0b8a 0x173c11c80bf12a2 0x1ae410e888701d6 0x169404a84e71a56) (w 0x20044098033125e 0xb2c16487db0be2 0x2064402881f152a 0x151c34188070f8a))) (q (q (w 0x4ec041803b053a 0x173c610832e812b 0x139c3d586b90296 0x766297852b080a) (w 0x7e4304851d1b6d 0x12b46fe81d90226 0x1f6c4bb89490b4a 0x1f1440c8805103e)) (q (w 0x20c01d80950c92 0x17140bd8980812b 0x1fc0a581d517da 0xfdc3d58355041e) (w 0x2a54277852d13e2 0xb2401982cb0f8a 0xce40c813b100a 0x267452c828d05c5)))) (q (q (q (w 0x44e3348b5c80ff 0x254041803b0065 0x2dc14c88128067 0x18e4334815714b2) (w 0x8c429584ad0d2e 0x388a0bdc4ef0c92 0x38fc6a089f1004a 0x39c12684ef020e)) (q (w 0x76647381d59032 0xec40c817b1002 0xce01980950106 0x2563248e470d2d) (w 0xca0bdc1910031 0x2062019c8050276 0x197c57941918076 0xb4c2568caf1006))) (q (q (w 0x2004247831b0a56 0x83e1aa829d061a 0x38fc233804b15bd 0xc6c1018d4918b2) (w 0x1532124c0e70642 0x14542568cdf1c12 0x33045538247048a 0xb4c401865f0a56)) (q (w 0xd54107831b0492 0x83e40a8807053a 0xb6416a820317d1 0x204c19080c90176) (w 0x123c081821d1a16 0x39c40a88071002 0xb5434a898e848b 0xc8418d8203025a))))))))) (q (q (q (q (q (q (q (q (w 0x200c12282c503b6 0x139c27684e9164e 0x1f1440a881f041e 0xcc041803b100e) (w 0x33ba01dc191053a 0x7f4101853505ae 0xc842e8831b1a46 0x201c400824506c2)) (q (w 0x366a041c4ef102a 0x2d442968abd0406 0x20c16281db0642 0x1f1440a803b09de) (w 0x64414e8033100e 0x388a01dc0330282 0x38fc08380c30172 0x1474593880301ce))) (q (q (w 0x1a5c6688dfd0282 0xcc324881f0cee 0x63a041c1910076 0x20c0a084ef0c92) (w 0xce019803b0322 0xee52c81131511 0x2c5a019c033101d 0x296402187010c3a)) (q (w 0x4246f885d114d2 0x4ec062881313e2 0x8c44008807091e 0x1b1451b881f1022) (w 0x201436c881908b2 0x762041c51f0066 0x207c04188010276 0xcc40286d90d8a)))) (q (q (q (w 0x1cbc3a840838a3e 0x78c073807f030a 0x29a44ce896d06d2 0x3522089c5d1136e) (w 0x4b6190831b0406 0x50419087c714dd 0xb745898a6e831f 0x1b0440f8a3715d2)) (q (w 0x205440384590bfa 0x292434d41918282 0xc84537829d1bee 0x8c08e41d98282) (w 0x155a08ec0c30212 0x24ec08e816f1682 0x1cf418d82890516 0x7f410186051bee))) (q (q (w 0x1dc4394875d03b2 0x12cc1fc8aab0eda 0x37ac670852b0a5a 0x20640a08815100e) (w 0x1db41ff8986841f 0x50419081d9053a 0x199c118827e848b 0x23cc2324249861a)) (q (w 0x41c05b8b47008a 0x4746d6816f188a 0xe6c4c787250516 0x13b40a084c31a0a) (w 0x47403b429989d2 0x1c4c091c28b0246 0x14bc1ff8aab131e 0x201c18d82490532))))) (q (q (q (q (w 0x13b440c8141102a 0x12b4107424989d2 0x922107c1410a56 0x9140fe82031bee) (w 0x201c276876d19a2 0x13a40a088190e0a 0xc343748677041e 0x147c01981910cce)) (q (w 0x204a124c8150c92 0x200c5348acf0bde 0x37dc6a481eb03c6 0x20541908a6f0562) (w 0x48c18d42c38282 0x7f4101898f1bee 0x9242568dfd0586 0x13a43b6839b0e26))) (q (q (w 0x1c1410784e709da 0x1ba440c867719a2 0x199c32481410322 0x2054403851f0066) (w 0x20e041830d1022 0x83e2e98365128d 0x381a124cb4f11f9 0x12cc12242c389de)) (q (w 0x78c03f42cd895a 0x28b403fc535133a 0x2af43a5875103aa 0x205440380831c0e) (w 0x11643628a37103e 0xcc40286d91032 0x1b1451b8ce10a3e 0x147c0198459100a)))) (q (q (q (w 0x1a9c0f585e083ab 0x1054206854c85f7 0x75609d81d485ff 0xde627484b30a55) (w 0xac46fb88270425 0xcc0c888188427 0x2d1a0c8c1d50a3e 0x31140838467008a)) (q (w 0x271c145811d1b5a 0x7f41018df7131e 0x2054555876d03b2 0x12b419b870506f2) (w 0x76629683f90a56 0x2b3c6fb812d1005 0x332416685cf03fa 0x1db433b86830a5e))) (q (q (w 0x15d63828807102a 0x37dc4c78123138d 0x1c343b681fd0406 0x29ba091c7050e76) (w 0x148409183210426 0x201c40a876d0aea 0x19dc66887050d06 0x19dc0ec84ed09ce)) (q (w 0xde40c885fd0dd2 0x147c01986670c92 0x75418680830a8e 0x20e2c188188067) (w 0xce0ea81410065 0x18420c8c019067d 0x163401941d58db2 0x14ac2598aaa83b3)))))) (q (q (q (q (q (w 0x174466942138a5a 0x4b408b8df68aeb 0x4422f0c76d0b7b 0x1f4432486c10612) (w 0x16542cb897c8223 0x17d66fb812c8be3 0x3482308c6c5172d 0x18ae27386c103aa)) (q (w 0x1782088c1d50221 0x83454a41d58e0a 0x52e4a4814b00de 0x83606480bb0df9) (w 0x19ee434826f1065 0x119c1ea84b3168d 0x1c36296852b19c2 0x1c3468284010d29))) (q (q (w 0x1bcc378870300c6 0x19ec200c0250172 0x14081810706f6 0x38f409d80e7049a) (w 0x5040da467b8066 0x2362389c67b0d2b 0x16140b78301166e 0x23c439386c10fbe)) (q (w 0x16543f781a11066 0x94019840115be 0x41c1bd8005020e 0x93438980e718ae) (w 0x2e438043018cf6 0xdec1808cd1004a 0x19240738c57020e 0x93433d8677000a)))) (q (q (q (w 0x1c32180c67b0282 0x23f4200467b8492 0xdec012867b09de 0x140738103020e) (w 0x21ca180c301049a 0xc0233dc0331b8e 0x2f5463e43018276 0x158a386c17d0abe)) (q (w 0x38ea389c61f08b6 0x52c3d741118222 0x1c020a5c7cd107e 0x41c21587298192) (w 0xda419b84630206 0x35dc2b2472f88ce 0x188410f82b70e1a 0x9c11e82410c3a))) (q (q (w 0x31425981090e02 0x39406e845d0e1b 0x29723d7c30701c2 0x10a42b18d850b2e) (w 0x1cbc3d784610c3e 0x4441fc84050296 0x14ac67083f7095a 0xcc32483370a5a)) (q (w 0xc0401988db0602 0x10a40648b468223 0x338419b84630206 0x19ec7038dae8297) (w 0x1ebe08883370492 0x17443a78cd30e91 0x2734439407f80fe 0x33843d783f900fe))))) (q (q (q (q (w 0xcc19b82490a5a 0xcc46d81110602 0x9a4019407f8602 0x4464338301109a) (w 0x1fc426826910cd 0x1fe24783010066 0x1ebe1808da10065 0x145432080130321)) (q (w 0x17b448a81bb0522 0xb4c55386b51982 0xa742a289c71472 0x2f3c5bf89b310f6) (w 0x19dc24786490d82 0x1140a541918cbe 0x1cbc083846707f6 0x184679414b8a5a))) (q (q (w 0x3141bc8109163a 0xa4607088f106ca 0xa441fdc93f08c1 0x1ebc0c888f10296) (w 0x14ac2568ce1066e 0x2d52148c07f0a5a 0x212c43b82ad018a 0xcc2c4884f01ca)) (q (w 0x1c322f6c3370602 0x19dc668845d060e 0x38407280dd0c92 0x17b4670833707f6) (w 0x14ac3248cd10e5e 0xa4603f82910cee 0x40c23380450801 0x89a1fdc337020e)))) (q (q (q (w 0x84c30181fd0e66 0x14b41fc852b059a 0x19dc19b882f044f 0x20cc1fd80e5106e) (w 0xa4441081910b12 0x12b418080330c92 0x383a148c07f0a56 0x328a166ca2f02da)) (q (w 0x1bf43b087971682 0x23722f6c543059a 0x3842f681d90b12 0xcc124814b01ca) (w 0x37ac19b852d19c2 0x1d544c4414b8d06 0x180c0fe89c70476 0x21dc15680c50426))) (q (q (w 0xcdc0a585ed8a5a 0x2c4c0c7414b8492 0xcdc1bc8ae90eda 0xea0c7c2c319c2) (w 0x73c4ce86e9061e 0x20f41618d750bfa 0x192414882490296 0xc34019851f0cce)) (q (w 0x12b4670852d066e 0x23a20a5c07f0a56 0x12b419b81910bda 0xc04426807f0a56) (w 0x123c0a5883111ca 0xb0c1b08dae8323 0x2394418819111de 0x123c03f83370296))))))) (q (q (q (q (q (q (w 0x2d4c6e8885280ff 0x9c3d48d848297 0x40c084845f1b5a 0x34141cd872d018a) (w 0x20fa0c8c4e909da 0xa4633b8acf0c22 0x213a1b0c7050321 0x158a0e8c86903a2)) (q (w 0x7441b083350672 0x18ac0a582910b9e 0xd820a5c4e70602 0x52c33d41d191fa) (w 0x139c18086831a5e 0x6420a5c07f09de 0x64603f83010986 0x39404680270e89))) (q (q (w 0x385c0ef82890442 0x90411d81030212 0x21dc15680c5138e 0x2360a581910a5e) (w 0x6464278cdd11e1 0x2340028cdd1121 0x1fc27383010322 0x13bc0ec8904811b)) (q (w 0xd84046c08d00fe 0x40a0c8c30100fe 0xda411081070e52 0x1c4c2b18bb708be) (w 0x33440c885970b32 0x52c03f86490cee 0x13bc18081d1011a 0x2a2a046c08d00fe)))) (q (q (q (w 0x197c18385630cee 0xcd40028339113a 0x37dc14c89c68323 0x80c0fe876d1992) (w 0x14bc30684ad0e0a 0x167a0e8c4e909da 0x37dc15885bb0a86 0x48c53783210c12)) (q (w 0xffc39d87930eda 0x20dc66881d10a42 0x19dc35e86c10b9e 0x20cc32f8307164e) (w 0x6440468821107a 0xc0432486830296 0x13a427684ef09ce 0x375411d408d80fe))) (q (q (w 0x314382820303fa 0x21da0a5c60d055a 0x33440a585210246 0x1af436085cf11d2) (w 0xc1c59386770222 0x20c444288ef0cbe 0x13a4046884d11ca 0x1fc27384ef09da)) (q (w 0x1fe1808649091e 0x31ba046c265062d 0x2cdc2a88b3d0062 0x1b041bc8a470a86) (w 0x2f3c2c2892f0b4a 0x446019807f0d82 0xfec088826510a5 0x1fc29584ad19c2))))) (q (q (q (q (w 0x213a088c0330602 0xcc088814b84ca 0x20fa088c07f0602 0x2eac4a941d184ca) (w 0x89c6de429180fe 0x39408886770c92 0xc0414881d107f6 0x1fc132803300fe)) (q (w 0xc04019814b0066 0xc5c019411180fe 0xca0a5c07f0602 0x52e03f814b04ca) (w 0x924180818f10b1 0x9120c7c1110296 0x2674669830f0cd2 0xb0c2e881cf14b2))) (q (q (w 0x12b41328859031e 0x924296852b19c2 0xcc32481110296 0x2162088c07f0602) (w 0x12b414c414b84ca 0xc840ed81230406 0x192414e82c5138e 0x13a4276807f0462)) (q (w 0x48e18087cd109e 0x15440b28343134d 0x192434d85a5166e 0x33cc68d418f8a86) (w 0x14bc1ff80b90802 0x2dc012818f095a 0x213c2748103020e 0x192466881230a86)))) (q (q (q (w 0xcc180807f011a 0x16a45a1408d8222 0x1cac37887490692 0x117c07280e11b0a) (w 0x13a42768543011a 0x36f4180884f0222 0xcc18081d910a6 0xcc03f82650cee)) (q (w 0xcc08884ef0296 0x642046c07f0602 0x23419b869109ce 0x9c0148556811b) (w 0x21342c080328223 0x1fc132808d0602 0xcfa019c13b0066 0x3145be407f8026))) (q (q (w 0x1bb444486f6811b 0x88407281710e42 0x385c12081df043e 0xc8418d823b0206) (w 0x422091c2ad018a 0x314091814b952e 0xcc4074123855a 0xb742ee86a8831f)) (q (w 0x73e0a788048323 0x120426c8649180d 0x32f46ef854c83a3 0x120420d81d10dae) (w 0x37da0e8c18f09b2 0x73c29d41d995be 0x204440f811309ce 0x1b6c26c88191a22)))))) (q (q (q (q (q (w 0x89e019880f100a 0x2541648dd70f61 0x1b6c11383551c6e 0x203c24084d9100a) (w 0x1e2c20342278066 0x1db43a4819b0ef6 0x182430685ab0b52 0x7443338590848b)) (q (w 0x1b0c1848c6a8493 0x1a6c67e88008523 0x18f431c8a790ab6 0x5345d34299816e) (w 0x1714544854d1c5e 0xa4440f82990b4a 0xd543f184a71c6e 0x136424082270492))) (q (q (w 0x192440787c51032 0x167a113c1d10066 0x32ec30642498c42 0x204a01dc5d10076) (w 0x53c0aa4227844e 0xa662c6822682ab 0x1a7c0628afd110d 0xb0e68580331196)) (q (w 0x44c4db845b1a69 0x87468582c311aa 0xb0e2a18b0b0066 0x20b210ac6a30429) (w 0xb0e01982c304de 0xb0c180c2691091 0xcc46388cf044e 0x85466a42c38532)))) (q (q (q (w 0x1cac11086f0842b 0x167c35181850c4a 0xc5e09b87b88613 0x390c27381131a1d) (w 0x53c53b853b0ad6 0xcc55184d90c92 0x2d9a19bc6db0902 0x53c6eb8de714ee)) (q (w 0x136436d8481066e 0xb0e14c82270586 0x260c14e8caf0ddd 0xcc43184d90c92) (w 0x9942f9883e866f 0x21fc1e483371046 0x1364324867716f2 0x138219bc03310c6))) (q (q (w 0x44c2738e551cb6 0x21b4324833710e6 0x2194019886309b2 0x32e42d48b9c866f) (w 0x99441143398c0e 0xfdc29c813518a6 0x854240883f0672 0x139c22f845b06d2)) (q (w 0x44c4db8a6919a6 0x83c19b8d190ba2 0x21b443284d90a86 0xb0c431885b10d2) (w 0x44e11380330532 0x143c43f839d1cad 0x19dc361898310f6 0x33b2161c4d90c92))))) (q (q (q (q (w 0x2d0c18c81bf0062 0x260c2d2829d166e 0xcde26c864916f2 0x33bc19cc1bf1511) (w 0x334c1b48d1700a2 0x17444db820f14d2 0x1462a18853109e 0x345c1a4c2031511)) (q (w 0x29a4669836919de 0xb5c2e889b7041e 0x2bfc172436185ba 0x100607382db07f7) (w 0x1a9c1b4861d1aa1 0xb7416b8a69128e 0x11845ad8d6e89c3 0x2f6a2f6c56108ce))) (q (q (w 0xda41848cef0192 0x1a9453489470e26 0x17ce16e82d70a86 0x1f32301c1391081) (w 0x369c6df46119c42 0x18ae231892b0856 0x155459b83b90469 0x368c5c8816901fa)) (q (w 0x117437c86250336 0x159c1b4862b01c2 0x2d3c27086a10bda 0xb7416b85430802) (w 0xb340648dee846b 0x2ec06486f888bb 0xc446d3823b1a92 0xc460758e4d043a)))) (q (q (q (w 0x138621580e11961 0x29a44a3836919c9 0xa3414486248bdb 0x1d443b882eb0852) (w 0x119a005c00b0de6 0x2a144c0e506d2 0x145427087d5075e 0x232c43e86b10a3a)) (q (w 0x2354424865f05a6 0x13862158c3485d7 0x21f41758e270bd9 0x21242a1859f11aa) (w 0xb340648d6885d7 0xa2427082eb0a3b 0xc442a1859f041e 0x5d2175c87d1196))) (q (q (w 0x17b20bac2210176 0x61439881750a3a 0x167c534894706d2 0x139c17541858a86) (w 0x6142e78a210d7a 0x21f418888490cbe 0xb4c46a86771196 0x311456f85f485d7)) (q (w 0x39c07583118272 0x17b413288488bdb 0x150c2cf82eb105a 0xbae01988cb10fa) (w 0x21f42a18b0b0bd9 0x20b2315c0331196 0x18ac424860304ca 0xbae01988cf05d6)))))))) (q (q (q (q (q (q (w 0xcc4828cab1c35 0x321c24a86248c57 0x10ac6a08225176e 0xc41a687590dda) (w 0x21fc59b8b43075e 0x37ac5bc86c30b4a 0x13642a180330c92 0x10ae10780eb1872)) (q (w 0x10ac33dc8fd0bd9 0x10ae61c830d0c56 0x10ac33b867b1209 0x167c11382eb1872) (w 0x10ae14c81130a86 0x61432f8cab1509 0xb4c4788853120a 0x44c18682c2830b))) (q (q (w 0x2d0a161c2310532 0x1be42d48b9102b2 0x2e42005c5430016 0x120400580bb02ea) (w 0x23f410785430b3e 0x41405b87ec8017 0x3941b48a8f0086 0x14740054159807e)) (q (w 0x136416188fd02b2 0x10ac30885430b3e 0x89c089829905d6 0x241433b81848017) (w 0x44c14c80330016 0x16945bc400b8856 0x20da0acc89d191a 0x616429817584ca)))) (q (q (q (w 0x19d4190814d1489 0x1a0c5ab82650272 0x19244c18185053a 0x20f2161c03309b2) (w 0xb0c28ec85904ca 0xbac0ac842b0016 0x2e0898299044e 0xb0e00586030225)) (q (w 0x2ae40758159066d 0x241447e8310866f 0x3ac12e8181066e 0x97a0acc15901ce) (w 0x13643248983053a 0x2c16181590a3a 0xa64089822705d6 0x1b0c6578c608017))) (q (q (w 0x19244718983053a 0x56601988c709b2 0x9940ed85ed1095 0xf240ac882f05d2) (w 0x1b0c4c181d70b96 0x237447184d916f2 0x231c44087e711b2 0x89c01986490016)) (q (w 0x1172005c1130532 0x23c42f982350512 0xc220acc5430802 0x2d3c1b4816d08b6) (w 0xd844db8a691652 0x150c20081590ba2 0x8d64da889082b3 0x8d434181590c05))))) (q (q (q (q (w 0xd84132883282b3 0xb5c16e805102ea 0x3702028c2350802 0xda42cd8245166a) (w 0x24946698a6916ee 0x6142e8820f136e 0x1004019815900a2 0x4e40914051846a)) (q (w 0x2c11380510247 0x20ba0acc2990226 0x1004028815917a6 0x89c08982990016) (w 0x119a005c2270b12 0xb944a080518d4a 0x95c544411381ce 0x38520acc2030556))) (q (q (w 0x9a44264175818a 0x9bc418418582ea 0x6160058227030a 0x21320bac00b02e9) (w 0x232447781750fe2 0x393a0bac0330016 0x4e442681db0522 0x5d44188265058a)) (q (w 0x23bc5bc89830b4a 0x1fac44282270c92 0x235c01988c909b2 0x5d6005818510ce) (w 0x314c16e80e51be5 0x4e430180c5055a 0x5d446b88e5110a 0x916005818510ce)))) (q (q (q (w 0x95e07382651099 0x10842328ded08c5 0x2e43f68281007e 0x311408380b7004a) (w 0x20c412b84810272 0x6144338175048a 0x2c46487eb044e 0x1624113400b8066)) (q (w 0x16040c7400b8016 0x160400540338016 0x616247800a82eb 0x63e34d8aa10495) (w 0x5ee3f6817b0589 0x201401986d709f5 0x2d8422a4227830a 0x1a640e986390b96))) (q (q (w 0x1b6c1648b4d0892 0x91613e84d90c92 0x4dc53b8b731951 0x201436d8ba71bce) (w 0x248c09a848109b2 0x199c1268245016e 0x5ec0c742458066 0x89c12288fa82f7)) (q (w 0xd440bd418f830a 0x18e431f863d0862 0x19241408c090c66 0x5ee3e2848109b2) (w 0x3bc130805b1309 0x64c09c86630452 0x35c60f88191006 0x7440bd80b71bc2)))))) (q (q (q (q (q (w 0x63c01981850016 0x16e13787d08067 0x2c2bb81750065 0x82c37b87408017) (w 0x3be6f4881e8067 0x1aaa0bacb610b95 0x17e20bdc67305be 0x11cc0f9857107de)) (q (w 0x1adc35c86391bca 0x11ec23441858cbe 0x160440a418f8a0e 0x12f4346419391ca) (w 0xdac0d7876a83a3 0xe542b185650096 0x64c2cc8597034a 0x10bc23a84688327))) (q (q (w 0x20cc5fa8868835f 0x91607c846a844f 0x110212bc62d08d1 0x134429c427d9392) (w 0x14346fd42998a06 0xb16361889a8587 0x19e420d87e31bb1 0xe0423542eb89a6)) (q (w 0x14ec4d581290613 0xbaa19bc4d30a6e 0xbae45787190862 0xbac6f583371181) (w 0x3762175c4d30a6e 0x134c321841b0b0e 0x134c29b82eb0cf2 0x1a5c14e832085d7)))) (q (q (q (w 0xcdc43b898c866f 0x1ed420d88ad040e 0x19e46f5800b10be 0x357445f433789a6) (w 0xc2443087b706c3 0x4d417583370836 0x4a414e8537029a 0x134c34b853b029e)) (q (w 0x106c1b043098cf2 0x26ac43087b706c3 0x19e434b829d0612 0x4d40a782eb066e) (w 0x134c29b853b029a 0x20ac15683608613 0x4a423688610f6e 0x189c316864b0956))) (q (q (w 0x53417583370612 0x4d429b8679029e 0x2182175c4d30a76 0x299a184c85f0016) (w 0x53403943378cba 0x5840b1864080e7 0xb2e165869886c3 0x13fc36d847b05d5)) (q (w 0x20a46f5882a8803 0x230403a87188857 0x1156005880a80eb 0x1404694445b9bd6) (w 0x2c6f5878c88bb 0x147622d880c89f7 0x100620082691019 0x202a2b8c2691035))))) (q (q (q (q (w 0x9ac2b845ed84d2 0x15c4134845a8ae3 0x2c2b844018802 0xdbc234445b8bda) (w 0x355406c82808ae3 0x1f742f6c42f08ea 0xcea2f9c01b0fc2 0x332c5c98b8314c2)) (q (w 0x10bc23a8cc51aaa 0x17cc405880d0802 0x394a22dc45b04c6 0x9a422d45f38a0a) (w 0x180e6f5880c88b7 0x15c222dc26908b6 0x11ca2b8c50508f6 0xc340e7461181f2))) (q (q (w 0x14145fe462b84d2 0x29dc2a6866388f6 0x9a420086db0c56 0x202a200c45b08f6) (w 0x37ac62e445b8c06 0x18f42b94603971e 0x2cc2315c66108d2 0x13fc17546758cba)) (q (w 0x95e31382568cf7 0x314a0c7c65d031d 0x107406e8ca9026e 0x14240a78a7b08d6) (w 0x1a8636d847b0cf6 0x1a843ec826f0a99 0x1a8636d847b0cf6 0x11ec33d8b83074a)))) (q (w 0x198a358c2930db6 0x1ac41d686b5829e 0x1ac636d847b0cf6 0x1b6c358814f14ed) (w 0x7400986b188f6 0x198c55d86ba8ddf 0xe1b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(5,139102516093015),(7,125908847091925),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(25,33853833920188962826453008),(27,66800826099900788803485832),(28,604186074244249544311061151885),(29,42540427918929781171698221403683479600),(30,7342691439533838475398),(35,77078356160951919358484642),(38,999917878961578119),(40,4685972942114318180374),(42,105014636109975),(43,9076798002144061571207),(45,99517145047104),(50,32040223829836485148057604),(57,1153045214564941969),(58,1139547061610004600),(60,4685981961960171290686),(63,65894242622850079749456006),(65,15369306224),(68,68723168157716),(70,1107986124787687477),(72,1035950524204638342),(74,77380587498748243787415740),(81,391843405895991315),(88,9076770979996205965462),(89,4362526773),(90,9113637413006729183379),(116,8120885333),(117,56630687752199),(119,1144014372185055295),(128,75318694166548),(133,92914571714612),(135,1121518367436087446),(136,59380405968901),(137,572013783363928119),(139,508942495712141344),(142,32987496529925),(145,54981420392501),(150,122105677222655503660146720),(151,571992890830938144),(152,77078171666480789949259896),(153,5172633493308612027649046307143830),(165,270245116848013317),(169,1342316552),(170,9445818456959310536897),(171,1031445275242807444),(172,38387564200831633959829549),(173,131957302001805),(183,1315079681447600132),(184,1315106069726666756),(185,508960089911697440),(186,633901773527709959893470904492),(189,69825297080375),(194,633902377990552206066352316566),(195,1324114368627269638),(196,9408979025203170083004),(197,572025879535558743),(199,1148541614467727558),(200,572024229798092847),(201,7181353014),(202,8855473099851636269140),(203,1035923583082487942),(205,14905541226988472623148),(209,68727664902229),(211,16643981412),(212,1806001728584532012),(215,9076811516241478590662),(218,47832447229984),(220,91816603738182),(221,102266259734690),(230,9187451443338951557268),(231,123706333732928),(232,563017030140862524),(234,2292174757820739149429402396712992),(236,32038969482772916761436166),(242,30239925592079),(244,990910679573176468),(248,8781690634858913120422),(251,131957436235919),(262,1842008535035191302),(263,508963389520404559),(264,1085473625552068770),(265,123314603042287727302688800),(266,314470019054515717622022332438),(268,1148550409084174481),(275,7084360440965059412075),(279,837769598330101906),(282,131949919002691),(289,563003285574426644),(290,999917878962077879),(292,56629077106735),(295,16912310364),(296,508967235126427693),(297,30830043577577798159638532),(299,1103503968993730758),(303,4362584124),(310,1117016417612955768),(313,572025879736918108),(314,136903560536150),(318,414377898989232148),(320,9335065929974743187604),(323,1837537925454864445),(324,56631157776391),(327,864796144500637868),(328,77078356151935925822840994),(329,15101255815),(330,7674714826158011170956),(331,1148557009912316094),(332,8302021240249244057760),(352,869298644079460514),(353,8302025743848468381841),(354,631425893449107672498691563726),(355,1013430876867526816),(357,9445872506202152771757),(358,454917441991213061),(370,47833453936695),(371,14462814842529937571886),(372,77380587498728999716487330),(373,9445872500154973249752),(375,106115691282594),(381,906210496653181138927253831743),(383,119860794556561),(384,1008912430745255990),(385,1040432131183337622),(386,68726725189692),(388,9335016377178527531072),(389,14160765013),(392,279806487847978711745428635654),(393,391843405627465735),(395,123154966773793),(398,31133566390147655244570656),(408,80273342496835),(411,1148555359034204353),(412,4685981960860659458085),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(419,382851053470777349),(420,4685981960860659621933),(422,1459212463857246212),(423,1459221259950268420),(429,1031444175731146949),(432,1126035163149123747),(437,1468220762757849094),(438,1468229558850871302),(442,38085074311363111413989420),(443,1108005919353659542),(444,53332421566496),(445,47832446869511),(446,1035945575865442438),(447,66498779337645340180627590),(453,9002984002601856114836),(461,15053020595190753755202),(463,923326993851793540),(465,67627347927078),(466,932334193106534532),(468,986377388634980484),(469,32040297616812779986280454),(470,119860593524899),(473,563017031214809165),(479,9445872495206566863053),(495,38387453479846891496267846),(497,968383332164452484),(502,633902378359595182179548192902),(505,563000534513369133),(509,4685936913316762279958),(512,139103321989303),(516,1513271053555212304),(533,1139528367697461300),(534,14757800630218742456338),(548,9335178524913699397813),(551,990910679573102740),(554,1139503072822354004),(555,77380587570808037050065044),(557,139102583947432),(558,77380661420837475651690679),(565,999917878962077846),(568,140202229817479),(580,11342733414),(583,139103724535895),(584,1148555359436939457),(588,572007736318550042),(594,9445881507354093682848),(595,1031448024491663508),(596,9445881521099398504670),(599,1013431976379195575),(611,2535563671855448907461402672087084),(624,6308945939),(637,9334710100518767632471),(654,139102583586937),(666,572019281996005414),(674,15436906723),(676,6641589022706522185780),(677,4501496501875354517541),(678,119860593524904),(684,77380587629359780612186260),(693,9445746396616225054880),(694,901258132033129809412350246956),(695,572010485164728385),(696,1108009217821393103),(698,572019281995980887),(713,563003284902903825),(718,153825244086824922074596353730906146832416),(719,56631426015279),(720,65289300052602024003633172),(721,53332018733109),(730,563017030409134125),(731,13429734148748914294828),(732,869294794445946934),(733,13429788191944442740780),(734,14905478176593689370656),(735,76473450488741795987046484),(736,633901773675301922483341738146),(739,77078356174456123116920994),(741,1080994217999302828),(742,1135039063399170220),(752,2292174755704676234238833056997408),(753,13503584177088541343783),(754,122609573044256),(755,5192923329041305246853459437068372),(756,122106193731488467680346156),(758,9335065929424987127954),(760,16107003984),(761,9445746396616225120463),(762,122105677222655503324528672),(763,1144046262788341934),(764,1080995317645164718),(765,1144045712428351662),(769,9335034403677772824780),(776,9076798001593970114743),(789,71939609662750368669941926),(795,14831853662),(812,16644874360),(817,1153045214095073440),(826,9408979019154581078231),(829,9445872500154771898583),(831,1148555905367113890),(832,1144052860663316666),(834,418872699906048006),(840,69825498636355),(842,436896996973273141),(844,1153060608667254972),(846,46733271146546),(848,42041399441235270206015358934413525124),(856,9335065929423644672132),(858,1153045214095073473),(860,1153061708313116862),(861,123709488226454),(869,1148555360644874433),(881,9076798003793396162710),(883,1148557009173881015),(886,1751936540138848260),(887,76472860107361394691244225),(888,1769950938648330244),(889,1787965337157812228),(890,414377898519330836),(891,1751958533056086060),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,4612194980717128228932),(896,2435051291319650533380),(898,62128917159968),(899,1116985623434682453),(900,3318025),(901,3350793),(902,1153045214095073300),(903,869299743725289634),(904,3318029),(905,495452590235639891),(906,3318031),(907,25994340335139282386731012),(908,139104663568468),(909,3350807),(911,3318043),(913,3219749),(914,3252517),(922,1769972931565568044),(923,4362240008),(924,1783483730447679532),(925,14352044320389790793794),(926,1819512527466643500),(927,1842030525603495980),(931,3350833),(932,14499618272979467206722),(933,14794766178158820032578),(938,3350847),(939,62128782958640),(941,1148554259388268664),(942,3252549),(943,3318085),(945,3187015),(947,3252551),(948,3318087),(950,14942340130748496445506),(951,508966138030858257),(952,14610298737421724516418),(953,3318111),(954,4612122914324513988628),(955,80273342496875),(956,572024780225306694),(959,92368775725188),(960,12876304794493026664514),(962,1026900988382969956),(965,62126769553425),(966,954843394345042004),(967,864771401797632064),(972,2271904730338006202848682145497134),(973,1134987379439861884),(975,1143994578694602878),(976,1080944183911415920),(977,963850593599782998),(978,819735405523927094),(979,9445602264933595422880),(984,5192923325414011220623765154676916),(985,1035908187637710950),(993,2679109),(997,1148557009912430780),(999,1121517267924459668),(1001,56628540219439),(1002,1008926177124515936),(1004,810728206269186100),(1005,9408979014204631015586),(1009,1031448024491663570),(1012,15053034108739421585474),(1014,9335065928322052685958),(1016,140204712927415),(1017,1148557009912176828),(1020,9335169512216416673912),(1022,631425893449098665299034153170),(1028,604183958513105492052281958460),(1035,9408979023552627589310),(1043,307042076661112988414421516332),(1050,123616465476733269268643844),(1056,35738289086496),(1057,2150098844208105591415719610859524),(1064,454917444139106381),(1070,1117012568181407864),(1077,572025878461669447),(1083,35737685065760),(1085,9445881522747256512685),(1087,633901773896676373164203933900),(1089,633901773527669425848832401556),(1091,32989040254996),(1093,572025877991931983),(1094,8855473082259450224692),(1095,508960088569397265),(1097,77380144799411771899838671),(1099,1116972980930379896),(1101,633902378470248625024578281678),(1103,1747442840008957956),(1109,572024227247915055),(1118,1157557610486235262),(1126,16174612582),(1147,563009333827960868),(1151,4612194984565687418948),(1158,463924093772251215),(1159,69827377741886),(1160,572019281996046430),(1161,68725181653069),(1163,69825297276990),(1164,77077323026176458423279776),(1165,46733271162933),(1166,9408812373322977894598),(1167,46732801212438),(1168,247607957346947703477347958790),(1169,47832447057940),(1170,572024230469492798),(1171,1153061708313116883),(1174,34088551882774),(1175,9445881522748330311893),(1176,572024230469533743),(1177,9408839395470833500310),(1178,631425893006363295082123821237),(1179,9002984002601855647877),(1180,572019282331172911),(1182,563017031214440493),(1185,495452590168531014),(1186,1134995625105686592),(1187,60480052568134),(1188,9408979022452780179644),(1189,1116981226327769152),(1190,1157494381789249600),(1191,12950091770787864870978),(1193,1148557007965921461),(1194,1148541614803321025),(1195,172883715272962920245334912622559960162348),(1196,12080578612),(1197,1148541614467235975),(1198,65288635762665729982890036),(1199,9445881521099733975233),(1200,131954348826736),(1201,12885737536),(1202,1040450275608510614),(1203,69827377872990),(1204,30240126828564),(1205,9076811512942943682710),(1206,572017632124526614),(1207,9445872513898734330044),(1208,9003024536647971258573),(1209,68726724984891),(1210,69827377872958),(1212,122060287959175),(1215,15033368672),(1217,9408979022453115945148),(1222,139104663273524),(1223,262470492037476332793191841836),(1225,571992890830938160),(1226,10805747734),(1227,14227628085),(1228,463924093772226582),(1229,9335169515514951745656),(1230,572019281996005438),(1231,7932955736241568268438),(1232,247727117905764357),(1233,1108004270019068039),(1234,571992890495336480),(1236,69825498669118),(1238,77380587521269540660576461),(1239,46733808001044),(1240,1148557008301629628),(1242,69826572509251),(1243,572019281996062790),(1244,4612122900578739322892),(1245,68727664812085),(1246,563012082607030332),(1247,74357940935342691024781490),(1248,69827377725500),(1249,35738154827793),(1250,571992890495352870),(1251,53330676531260),(1253,9445881522749001547998),(1255,32039670540121858879045636),(1256,572024230267854903),(1257,32989040255012),(1259,563012082606768164),(1261,47832446959624),(1262,34088551882790),(1263,69827377856604),(1264,42041825443638678169279933591151755396),(1265,50583239802933),(1266,53332018872373),(1267,53332622934081),(1268,8855464076159572877366),(1269,136903761657940),(1270,571992890495352854),(1271,38388007008284184792236081),(1273,103912238432348),(1274,68725181521973),(1275,10133700628),(1276,563017029805252677),(1277,97311141642272),(1278,46732935602212),(1279,563009331411722260),(1280,563009333223923732),(1281,67627213692996),(1282,68725651431484),(1283,563000536661000252),(1284,6510256196),(1285,46732801359908),(1286,572010484829003831),(1287,69825297104947),(1288,53332018872340),(1289,53332622876704),(1290,6510329948),(1291,2028451434957260068077355105665030),(1293,1148553160883396798),(1294,1153061708514320577),(1295,10134659104),(1297,1787984032748314628),(1298,30240126844950),(1299,4169464113549619372064),(1300,3689691127350883926025),(1301,563017031214735452),(1302,15369306214),(1303,29139205685253),(1304,68725651243059),(1305,563000534983155732),(1307,1144031964371361887),(1309,4685981958111276572727),(1310,563003284097843253),(1311,9076811516241478590614),(1312,563017031214342189),(1313,311992929939422362203222278210),(1317,8389140528),(1318,69827377668156),(1319,68727664713781),(1320,88255274419400942658158596),(1321,68725315903541),(1322,8389320789),(1323,68726255132717),(1324,572024230469492830),(1325,32038895686787773938122796),(1327,127008694296791),(1328,972895730301067411),(1329,9150553435095270719608),(1330,869298644079460476),(1332,60480052568102),(1333,5192920848324896149784143857320140),(1334,314470321470415540720478142508),(1336,572019281996062758),(1337,495452590436704303),(1338,9445746396616225038496),(1339,9445872500154570481824),(1341,9445746394417134698656),(1342,563017031214735420),(1343,563012080190726176),(1344,65894242622850078675615876),(1345,9408852906269715513494),(1347,9408852906269715611798),(1348,572019282331623472),(1350,9408965512753543241791),(1351,56631627399206),(1352,1071978770998018193),(1353,571992890495377430),(1354,1139516821281816738),(1356,1135007166018068534),(1357,633902378211998707192077582498),(1358,1135033556780195901),(1359,572024230469156911),(1362,382843355748802580),(1364,1787965339640979460),(1365,123314603042287727034376258),(1366,508967237811044429),(1367,7584178224),(1368,14831755346),(1369,6510256210),(1370,55531042119757),(1371,47832917008403),(1372,4161200147),(1374,69825498669088),(1375,572010485097603104),(1376,68726255394893),(1377,8302034753247350751377),(1378,9445881522748866920557),(1380,140204712845505),(1381,1139531666433941652),(1382,122604070322238),(1383,1148555359906676919),(1384,9408979020803177095330),(1385,1148536666665402575),(1386,1139529467276443853),(1387,77078356169944826304176248),(1388,68723839320096),(1389,1117015317564457080),(1390,136348636741648),(1391,222655533981702),(1392,981897982156210240),(1393,69822679752751),(1394,1144034165945630846),(1395,9408979023552426025150),(1397,98967388717108),(1399,123314344747336099095494722),(1400,563012082607079492),(1402,563003285440167968),(1403,16912310332),(1404,572025879736918076),(1405,4612194980717128228900),(1406,38085074315869460290248750),(1408,8389484636),(1409,563003834994483255),(1410,68725651284027),(1411,8389361723),(1412,9408965508355497582782),(1413,508963389318815791),(1414,74961370777932934717407352),(1415,69827176046639),(1416,623995532539951399431013286036),(1418,508966136890007569),(1419,454892702778163205),(1420,3689713644246086500356),(1421,508967236401504301),(1422,277330608654923736974124138512),(1423,127008492937429),(1425,3099395315889445421062),(1426,1108007568553975958),(1430,30239858483222),(1431,563000535318634528),(1433,56631425687559),(1435,59380540940324),(1436,262473817100029646078455365636),(1437,436899746557763616),(1438,463924644199129120),(1439,1153061709319692471),(1441,59380540940356),(1442,55531578957860),(1443,262470492037476332790708486148),(1444,787368252881775604444546121774),(1445,9002997515050206584980),(1447,8523702366),(1448,69825297129531),(1452,134702322122836),(1453,56631627014151),(1455,572024229395554336),(1457,572025876515348512),(1458,563009333827764284),(1459,1026940575633997924),(1460,127008023158934),(1461,76170185763930494244798588),(1462,9076766462650871070886),(1463,972895727079120967),(1464,972895730300346391),(1465,9445746396616023343249),(1466,309519165997544756919495245870),(1467,69826370846779),(1468,1148557009039925461),(1469,562985691710398496),(1472,77078356138423477673042082),(1473,8043748802220791185540),(1474,2271899778577775274351287710793772),(1475,277332120402588641210264829996),(1476,12064648055249806393410),(1477,571992890025566240),(1478,1148557009375109293),(1479,981902380337037398),(1480,8194355953691415560143200380420102),(1481,972895731106373767),(1482,50583642480708),(1484,9445818439365111021713),(1485,53332488609824),(1487,1153061706366836926),(1488,122408425186410819356295234),(1489,119688342092277903713206338),(1490,68726725025851),(1492,122106193763037305243140128),(1494,563003286044188704),(1495,382851049645481989),(1496,1148557008704381135),(1497,1080983771162443888),(1498,486444291670548557),(1500,118211795656837),(1501,68726725247067),(1502,62129655373895),(1503,1108004270019068111),(1504,73752444949314404689027219),(1505,1080995317645164735),(1506,77078356151936474907336882),(1507,53332488618049),(1508,972890232742617221),(1509,572025879736934462),(1510,999917878961954951),(1511,9445881522748665798861),(1515,8389304402),(1516,3800484178484821090336),(1517,454899300049461268),(1518,9335137999112310874274),(1519,1468220762757849127),(1520,12885819456),(1521,572004985794388021),(1522,463906499438460975),(1523,463901001544548359),(1524,17614360195764928077450771906454241284),(1525,56631426162767),(1526,7674638256168252850309),(1528,55531511914501),(1530,563017030878896181),(1531,8389402718),(1532,53332622876737),(1533,123315119627687931564097602),(1535,1153045214162182304),(1536,572025879736934494),(1537,4686036006804967432240),(1541,9445881507353825247377),(1542,5192923331761572848966106428833989),(1543,4612194980715181908021),(1544,131404995559591),(1545,9445746397716005200032),(1546,81304430810679363213336642),(1547,508960090381361169),(1548,9445881516149313994914),(1549,604180029024783603212443861124),(1550,9445818456959444811989),(1551,959366237707739270),(1553,572019281391935567),(1554,1008927827197329615),(1555,1148518522240155798),(1556,131398552535110),(1557,3099395315890183536646),(1558,9445872506202488479932),(1559,563003285842878496),(1560,9445818456959444770976),(1561,52232909922324),(1563,47834259308599),(1564,5839020087),(1565,5704802357),(1566,9335065932723052249140),(1567,118761685901447),(1568,69825297096763),(1569,441397847553171511),(1570,4362256404),(1571,9003002018649834406021),(1572,9187469459386929922181),(1573,6509740052),(1574,7969952820925654245509),(1575,6510313552),(1576,92915846799445),(1577,3557031958),(1578,6509994006),(1579,53330676203540),(1580,423386197419933718),(1581,572019282331312175),(1583,549493036112338997),(1585,2576128490155799620174094575067180),(1586,9445881516150320775343),(1587,2576128490155799620174094440783916),(1588,10847149439983603335174),(1590,123709689569415),(1592,9445881507353221144751),(1593,633901773896676362166604251298),(1594,9445818456959444811991),(1595,9445881516150522241214),(1596,549711876332749477534313398420),(1597,999917329072046230),(1599,69827377766453),(1600,30830043577577798159613956),(1601,391858251249369095),(1604,35737685082132),(1605,35737819324436),(1606,7248584771),(1607,9335169517714511872120),(1608,3136216737647807332357),(1609,46733606707253),(1610,1031443076219551892),(1612,563012082741321764),(1613,68723436593188),(1615,1153061708514320574),(1616,4026982453),(1618,132504036884544),(1619,8389042226),(1622,8389140542),(1625,1148557009912447198),(1626,1080994217999245484),(1627,1121518367436087431),(1628,62127776063527),(1631,633902378359595187678180262094),(1632,9445881522749001294014),(1633,4686035998007800373303),(1634,1139534415213011140),(1635,9445881507354093674656),(1637,139102651064525),(1638,62128917299217),(1639,125908511531156),(1640,76473782561602588071436305),(1641,69826371084375),(1642,572017629976780822),(1643,33551602663466231138934790),(1644,2576128491667288936085707345477676),(1645,46733271195701),(1648,53332622811168),(1649,262463237744553761983627837444),(1652,152464114477142015958780054190553332850734),(1655,32038674285319895036256262),(1656,572019280922140734),(1657,262474421489161483201370275844),(1658,68725987065921),(1659,495452587550883862),(1660,572013781216305199),(1661,999917878961954963),(1663,572024230469533775),(1664,105565801316527),(1665,100062404050998),(1666,119687567288493311217205314),(1667,8389304373),(1668,8117540287063663362181),(1669,47832917008437),(1670,74357719596934552016576681),(1673,572025878663061566),(1674,1157564208629153856),(1675,279807395833728110513388732462),(1678,46732801130504),(1679,1157565308946088000),(1681,60480052453383),(1683,4685972946511357853718),(1686,1319609671501783044),(1688,53332488618001),(1689,62128917282833),(1691,4612109407376003186714),(1692,51682885427238),(1693,572010484829044791),(1694,981897982156111924),(1695,549493036447842323),(1696,51682885427219),(1697,633901772974235573491680477344),(1698,121502545084448),(1699,562985691710447648),(1700,14905446628856175190060),(1701,1842018981268070406),(1702,2150170653798360943369593620054020),(1703,1135026966690889852),(1705,7969930297429825233041),(1707,20937491084451323974820405619779272726),(1708,277331515939669825596911108140),(1709,9408979024649319809120),(1711,62126769537041),(1712,1315079681447600149),(1713,55531914371117),(1715,15089914069593136472110),(1717,32038674276312695781498884),(1718,68726725238869),(1720,2150158270771006118243477641109550),(1721,262463237744594295481530769412),(1722,98967388815412),(1723,279808000370424893023302664236),(1724,69827377856572),(1725,572017632124346423),(1726,4686036006804967137335),(1727,140200551743650),(1728,69826370822199),(1729,116004651442196),(1731,17593662578695),(1732,572024229798355023),(1733,8302025743299115614368),(1734,68725584339012),(1735,9150233644884560453692),(1736,67623992074276),(1737,46733808074805),(1738,69826370871355),(1739,15089936610131060293671),(1740,77380144799410672119685280),(1742,16174612600),(1743,17614238568165740802326436309092384812),(1746,68726725271643),(1748,88255274473445787856699396),(1749,1010196855158174857030877593632),(1750,1842020080779714564),(1752,68726724976693),(1753,56631627382820),(1754,98967388733492),(1756,15369404468),(1757,9445881507353825239200),(1761,2576145826151573220057150113767430),(1762,9408979022453115945021),(1764,20605326116852563957543899932555493420),(1765,2576168108166656024956687278940204),(1766,105014165512252),(1767,633902378470275652120437309614),(1769,2251609936497372893390938084573223),(1771,1153045214430691535),(1772,633901773896676373164203933905),(1773,122106193763037305243082784),(1777,382843355815747604),(1778,1130507972356915350),(1779,9445872500154771898528),(1781,16979255381),(1784,47830903455763),(1786,122106193731489567527501856),(1787,1819512527936528430),(1788,633901773675297423283573186764),(1790,1139532216055480488),(1791,9445881522746383933623),(1792,3763563672035219521540),(1793,77078356151939224357576866),(1794,9335065932723455115348),(1797,1819512527668027438),(1798,2150185501824502583400235148558340),(1800,32989308690452),(1801,4685932413567103328260),(1802,459414994439020564),(1803,292763115857379348),(1804,16711581748),(1806,9445872508401511735444),(1807,15503622196),(1810,139103724798039),(1811,1148555358832615535),(1812,9335047913926496256052),(1813,51683154124822),(1814,69825095983126),(1815,756683909819277361),(1816,990910679573102613),(1817,55528894382085),(1818,5192923331761572848961158559473868),(1819,1139531116745236676),(1820,131954348261430),(1822,53332152868917),(1823,53332152868884),(1824,53330676457494),(1826,1837514832556367876),(1829,9335061429123894853728),(1832,1153060607929000143),(1836,98966181159044),(1837,9445746397716005167309),(1838,5192925804921273132636621099106478),(1839,9445818456959042052256),(1841,140202699489448),(1843,66800826311576018872311944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec36d867b0ddd 0x1bbc36d86b48ddf 0x13c42eb86ac8d6b 0x3ec079833a8ddf) (w 0x1cb615d8ca08e53 0x9608380250205 0x1ce20b5c16b0aa5 0x23c2397cb2f160a)) (q (w 0x141c40b4733955e 0x10459c47458cba 0x1d465f881030212 0x1a6434d86770dd1) (w 0xd6c26b844c8eb3 0x19a4566846c8f53 0x273a3d7c6310c72 0x111422080410052))) (q (q (w 0x159a3dcc1030212 0x2d6c0838043008a 0x7ec0fe8b1c8f7b 0x1f1e596831e83f7) (w 0x41c111804319c5 0x1f1c12c825d004a 0xcfc23447df9572 0x1d143cf4817867a)) (q (w 0x2112440c2d305b6 0x2182444c8471bd6 0x1e5c2dd489d81d2 0xffc55645bb8e7e) (w 0x19bc3368b748f2f 0x239e273896691b7 0x228a479c143020d 0x34f247dcdeb0016)))) (q (q (q (w 0x10aa48ac5170a22 0x1ce2215c82b0016 0x2ef40df836b0ece 0x7c2494cb371512) (w 0xc620f8c16302be 0x1afc6e7492b855e 0x6c3bf493b8caa 0xd8249fc0170022)) (q (w 0x19dc1b0c42f0c92 0x253e4a784f69283 0x335233ac5070ce9 0x16043bf495185b6) (w 0x5c008801b12ef 0x7c23f5c7eb12f7 0x12b434741f186e2 0x16343bf497d889e))) (q (q (w 0xd0c2a7897c9303 0x261628c83ac92fb 0x1dfa4a0c65d1281 0x17142ad49878b12) (w 0x262e21384409313 0x144c4c240c18182 0x26462c7877e930b 0x269e00b80110036)) (q (w 0x134426b840b0759 0x29d24d5c53b0a7e 0x14041d689b389ae 0x26ae36889ab0a16) (w 0x1e924e4ca050881 0x58400d82db16da 0xb4c0af80170022 0x27563a18208939b))))) (q (q (q (q (w 0xfc458f49d98e6a 0x16a45a341f183e2 0x14b4303878509d6 0x5142c48103004a) (w 0x7c0c187c5080a 0x3743d28a9119ee 0x2614234846b0cca 0x7c43d985f70ba2)) (q (w 0x6c42fe83d306de 0x11dc66587ef0fae 0x1e8c4a087ff085e 0x5c00d801109f6) (w 0x299444387d883e3 0x199434d87a5053a 0xd8405b85cb0dd2 0x19e4565800f10fe))) (q (q (w 0x25040f883ad09aa 0x6b42fe8ccb0c92 0x1e8c341851f0362 0x6c008889709f6) (w 0xf5c3dc41f1802e 0x1c14509852f06c3 0x1fbc09d80c7097e 0x6c00889868b97)) (q (w 0x2e241b545f7802e 0x15945ef8562930b 0x17de2fb87e693e3 0x7c60f885cb0fb9) (w 0x39122e5c26f0f89 0x25cc25e84c10e7e 0x77c101802f0d1e 0x51c4e3832116ca)))) (q (q (q (w 0x443f785cb0f1e 0x1fec2d380170036 0x51c08b497383e2 0x1c843c787a50dee) (w 0x5bc337826f04ca 0x2bec0e286890f8a 0x19443ee84bd0196 0x1f244b9829d0496)) (q (w 0x2dc3f7815d02c2 0x169c00b801b0022 0x118a4b9c1f10ff6 0x1f846d689c79a0a) (w 0xd3423b87610eba 0x13041a1861f089e 0x23dc2ab8553095a 0x443c687ef0fae))) (q (q (w 0x271a2abc0170036 0xd343f0875d01ca 0x186c260868508ee 0x2d9453e868f12fa) (w 0x2ec3c68557046e 0x169c4b980cd0192 0x7c43fd87ef0fae 0x2dc00b801b0022)) (q (w 0x25ce2588bba8aaf 0x108448688350736 0x17341d783cb02ae 0x1f843d9855b0b4a) (w 0x333c2bb864d06aa 0x33406480bb0f1a 0x5c008801b035a 0x1fbc3eb816302ba)))))) (q (q (q (q (q (w 0x1a3a0abc0b70ff6 0x156c2d283cb898a 0xa743fd816306aa 0x5740b0864f0496) (w 0x12f44048a068b9b 0x92c14e85cd0fba 0x1f9c0ab87c90c9e 0x5842fe80b70aae)) (q (w 0x7c43fd816302ba 0x155e13287a482af 0x173600b80110036 0x267c3ec82d31479) (w 0x37c3d187a50b9a 0x4443b7870101c2 0x40c08480dd0082 0x1f5c0af8161028e))) (q (q (w 0x1fec0ab85f70b4e 0x5c00d801103e2 0x2c2c39e476f927e 0x150c0b482a71013) (w 0x1e943d98969110e 0x9bc13485810fb2 0x1fec3f780630e12 0x442fb815703e2)) (q (w 0x1f4449f80170036 0x9a43d247098ede 0x5c008801b01be 0x1c240a28102906b) (w 0x1dbc3e88835000e 0x20d40828157127e 0x1dbc3e8893f02ae 0x1145478488800f)))) (q (q (q (w 0x4140a287010086 0x2022244c7d70206 0x36c44b4854302d2 0x9bc2c087d90f66) (w 0x9a43d280e30df2 0x169c3f787d70912 0x7c43fd81570bee 0x24fc00b801b0022)) (q (w 0x1e003876f0fa2 0x9bc3ec821d162d 0x1f4400382690f4a 0x55c2fb893f0ede) (w 0x163c00b80110036 0x5c008801b0efe 0x55e2838a3e800f 0x2520f8c14f14f5))) (q (q (w 0x25626c8c2d02ea 0x13644a0803b0ffd 0xa7412580db08ea 0x1f940ae81610642) (w 0x13ec3d1864b000e 0x444d388970272 0x14da01dc0170036 0x19ec1ad85090822)) (q (w 0x11d426c8cc5012a 0x6c0d6824b01b6 0x192c0ae801102c2 0x99444087a4812b) (w 0x25414e81758636 0xec103801f0f8a 0x1e8c00387e50bfa 0x4e44d3889709f6))))) (q (q (q (q (w 0x1fac008801b002e 0x16e02d877e8077 0x5c00d80110076 0x13ec00787a28077) (w 0x6c00889a7112e 0x1c3f284d9002e 0x18c44e687ae812b 0x25465a869b13ee)) (q (w 0x36c23a84d9198a 0x6b42fe824b016e 0x1e8c325815d02c2 0x225c36187ff09f6) (w 0x1b6c3c78139134e 0x5c00387e50076 0x1f1204ac0110036 0x4e404a829d02ea))) (q (q (w 0x1e8c01d86db0f1e 0x225c00387e509f6 0x4400d8017134e 0x256137877e8077) (w 0x5c0d681b705a2 0x36e01d80110036 0x156a0bac4d10a75 0x17343e241ad86aa)) (q (w 0x92c05b8c4501ce 0x194406d815d02c2 0x269c44b80e90f1a 0x16c00b801b0022) (w 0x16e00b801b0022 0x31c12586510f19 0x440b0801b016e 0x1ffa0dbc15d002e)))) (q (q (q (w 0x99454387a505b6 0x40c56c87c501ba 0x1c3f28475085e 0x1e3c09c803b0ff6) (w 0x1e8c06d85cb036e 0x4400d801700b6 0xb4626589c880b7 0xad40db805b0fba)) (q (w 0x1fec06d85cb0f1e 0x5c00d80110076 0x58407c8c268077 0x10f4347405b82be) (w 0xb6c4f7899281b7 0x1cb43d241b78cd6 0x6c00b84fb0ff6 0x197c046443d8022))) (q (q (w 0x1f643c7843d02be 0x444d388970076 0x2dca046c0170036 0x53425685fd0dca) (w 0x27046af801f0fca 0xabc003808d0ffe 0x1f6427d87fb0f1e 0x444d388970076)) (q (w 0x1f72046c0170036 0x225c046843d81d2 0x5c00d8011134e 0x169432681ac811b) (w 0x57453e868b0fce 0x1fec3ff866b02c6 0x225c27d80e90f1a 0x5c00d8011134e))))))) (q (q (q (q (q (q (w 0x1fec01d87d90576 0x444d3889709f6 0x26aa0aec0170036 0x1f940b1c14f0902) (w 0x10f40ae808d000e 0x4400b89a7112e 0x1c342fc408d8036 0x6c42fe82fd0d72)) (q (w 0x1c3f286d10a0e 0x6c008808d0f46 0x1f644bd80cd002e 0x6c00880170076) (w 0x221c02d87a482bb 0x16e00b80110036 0x5743c780cd055a 0x1e8c01d87d90fba))) (q (q (w 0x5c00d8011011a 0xabc062805a82bb 0x5744a087fb0f1e 0xec3ec808d0f46) (w 0x16e00d8011002e 0x1f9402d816302b9 0x10c082405b800e 0xec39687d882bb)) (q (w 0x58e00b801b0022 0x1f940b186b10ff5 0x4404687a3000e 0x9820b1c0170036) (w 0x1e9433280f905ea 0x1e8c0af816102c6 0x5c00d8011011a 0x15e45e587b282bf)))) (q (q (q (w 0x1e9433289cd04fe 0xabc53e81b70fce 0x2343d1878f0cd6 0xec3ec805b0ffe) (w 0x6c00889a702be 0x21043c74161802e 0x440af803b0fb2 0x1e9201dc0170036)) (q (w 0x6c44089cd0cca 0xea0b1c0170022 0x5843fd81630272 0x16c3ff815f0f1e) (w 0x1c3f2808d0f46 0x1e00d8011002e 0x1eca01dc41d058d 0x173c2e8817d0ae6))) (q (q (w 0x3e43d28cd504ba 0xcf41a0847301ba 0x11ca02dc007067e 0xacc6a4408d8a36) (w 0xcf40c7415f825a 0xe1a0b0c007067e 0x1f620b1c4690bca 0x1ddc48f87df0aae)) (q (w 0x374046418f8662 0x197419f833d031e 0x4e418f877f0406 0x11dc226418f800e) (w 0x6b6003833f0676 0x14bc1fb84771aa5 0xcf419d81ad095a 0xe940b087d50272))))) (q (q (q (q (w 0x192400383a9073e 0x223c00f818f0f1a 0xe940b087d50efe 0x63e00383a9073e) (w 0xcfc19e847708dd 0x2eb43c641ad800e 0xcf423981ad09ce 0x1e6c32e8139067e)) (q (w 0xe7c1d281610faa 0x6c607c80070752 0x3694555443d831e 0x1314295852f0c0a) (w 0x80c18d82a30e7e 0xcc43bb8117063e 0x1f5421e87a50272 0xea41cf83a502c2))) (q (q (w 0x63e0c7879b000e 0x1c28d847f102d 0x2e54555443d8cba 0x28ac2978173069e) (w 0x11dc3af878d004a 0x29fc0af86690e7e 0x131421e86eb0d6e 0x4e419887770d06)) (q (w 0xe9418681610faa 0xb4c2fe83a9073e 0x205c06e82d505b2 0xcfc19e851b08e6) (w 0x57e0c7865d000e 0x1cf4096820304a1 0x41c02180bd0df2 0x1ddc12d802518ae)))) (q (q (q (w 0x11dc3c6443d8662 0x1af410d85cf087a 0x1e6c33b864b0c82 0x11cc40b80dd02be) (w 0xd0416c82d50a36 0x197409c833f067a 0xe7c1d281610faa 0x63c16980070752)) (q (w 0x1e9434181b082bf 0x192c5e2418f82be 0x63c3cd41b18452 0xcfc0af87a50362) (w 0x205a0afc0070682 0x63e003865d08ee 0x4e40c7891f0f19 0x37428d815f0fb2))) (q (q (w 0x197419f833d011a 0x10746a9408d800e 0x26745b88cd482bf 0x289c3ea418f8ba2) (w 0x6c627385090d5a 0x158c3b483db06d5 0x24945bb86190e7a 0x19843d985d1133a)) (q (w 0x37407181b108e6 0xc7c10181fd0fbe 0xea4198877705b6 0xcfc1cf83a5067a) (w 0x1e7c09c8459000e 0x173c68641b1811a 0xd044ce86ad0f66 0x86e3bf8007067a)))))) (q (q (q (q (q (w 0xcfc19e84e70c21 0x6c43d28665000e 0x2a2418187b2887b 0x1f640e5822905d2) (w 0x6f41018ddb1752 0xfe4256898f0eda 0x14b42958abf0f36 0x6b43c68bad02e6)) (q (w 0x11cc28487d50dd2 0x86c16e82d701f2 0xcc43bb85fd087a 0xe7c1d2833d0752) (w 0x4e41868007067e 0x19944c8808d0f3e 0x10fa046c1b10f4a 0x6b61dc89f10c3e))) (q (q (w 0x70c39e8c670ed2 0xb8416f86070c1a 0x31c3dc41b18ba2 0x6c41ff85250437) (w 0x1ecc22c83310eee 0x11dc3c684f109d6 0xba633086650f4a 0x181c30681c3131d)) (q (w 0x1e3417485210976 0x1ddc27584f108ee 0x174417082df0662 0x19843d986650f4a) (w 0x2f406586f885d3 0xba423d87d48607 0x1c1cf83a9074a 0x26dc1ed8d1685d3)))) (q (q (q (w 0x16241fb87850c0e 0xcf419d8331070e 0x7a21ec5d1000e 0x1740378107026e) (w 0x2d9a21ec77f087a 0x10f2244ca2b130e 0x1c19e846b01ba 0x12243cd443d89ce)) (q (w 0x13ac24687d50d42 0xcf435182e9087a 0xea41d2808d15c2 0xb8416f8007073e) (w 0x19843d986650f4a 0x18340a289d485d3 0x16ac1fc8b3d0e6a 0x1ddc2c487851a2e))) (q (q (w 0x261221ec77f0662 0x10f43038bbd07fe 0x19c435885630faa 0x29640c1879b0c32) (w 0xcc43bb85351802 0xb7c0468ae108b2 0x174433287a505c2 0xea417486610f66)) (q (w 0xba6003839f074a 0x11a20e6c4790399 0x1a8423d879b11ce 0x234570833f067a) (w 0x1c1cf83a9074a 0x25dc3d985d105d2 0x2341378ae08913 0x1c1d4839f074a))))) (q (q (q (q (w 0x1d9c4f8455b8efe 0x6c22e6c7710b97 0x1e3448f85250a46 0x13c407c87a508ee) (w 0x1164198877709d6 0x25dc3d9855b0fb2 0xe7c1d284890faa 0xcf423980dd0752)) (q (w 0x1c1748817067e 0x247c29384408363 0x10f43c680c50c0e 0x1f542e8808d08ee) (w 0xea41cf83a50912 0xcfc19e847301ba 0x78c00382e9102e 0xa3430d86190a6a))) (q (q (w 0x1f640d88a590ce2 0x6c64bb87b30ab6 0x24a4174c58916cd 0x158c025877f087a) (w 0x78c30c828d0ce2 0x6c4273853514b2 0xea43bb84890faa 0x1164003839f074a)) (q (w 0x25dc3d985d1011a 0xa36328844c8363 0x2f2c3d9866100b5 0x6c43cd890f09ce) (w 0x2343588ae08913 0x1c1cf83a9074a 0x37463d44898912 0x1aa430e82590bcb)))) (q (q (q (w 0x139c19e86650f4a 0x1ecc00385d1133a 0x24a22fbc1b10cc2 0x2ae40668a17087a) (w 0x23422c83310eee 0x2c2c338861b16ee 0x27740c186190ac6 0x1aa430e855b0fb2)) (q (w 0x1ecc2e886650f4a 0x17dc3c681b10cc2 0x17de0e28d9e887b 0x1e6c21e86b10fa9) (w 0x19843d985d112ea 0xea41d2808d15c2 0x10f60d88007073e 0x181621e81b100b5))) (q (q (w 0x176450585f70475 0x1ab450786730882 0x181427386ab122e 0x1f641988777019a) (w 0x1f544d486ef0ab6 0xea41cf83a50912 0x2da2244c1b1000e 0x27743d285f781f2)) (q (w 0x1ecc2e7857302fa 0x156c4ce86ad0fb2 0x1e3419e834109ce 0x1c0d8843d0912) (w 0x16e0d8843d00b6 0x58a0d8c51b0d95 0x11bc06e810700ba 0x16c28d879e82c7)))))))) (q (q (q (q (q (q (q (w 0x16c0b0879e8683 0x8dc04a87d8887b 0x12f457d8a010d1e 0x1e6c2d384770f1a) (w 0x2b8421e87d51592 0xe7c1d483a5011a 0xcfc19e834108d2 0x16c3cf865d000e)) (q (w 0x1c0202dc9870f0a 0x42408187bd01c2 0x13b44c740958a86 0x12c40ff820501c3) (w 0x34cc2c9860f0a5a 0x382102c145080a 0x14b40f084c10962 0x386303860f0a5e))) (q (q (w 0x30ac38080bb0129 0x150c5a187bd059a 0x8141ff85810f66 0x13ec3cd85a71b62) (w 0x1ddc198805b171e 0x1c1cf83a50752 0x295c07040958efe 0xcc43bb80950c1e)) (q (w 0x13ec3cd85a71b62 0xe7c1d2805b171e 0x364204ac0070752 0x38652082b902d2) (w 0x225c3ea813b0129 0xe941d484850902 0x25621d8007073e 0x113c102c23101b1)))) (q (q (q (w 0xcec2c48785012a 0x1a3a198c77f000e 0x1e6c2d384ad0576 0xcc432686490f0a) (w 0xcfc19d8c1a8663 0xcc600383310462 0xea4198809505d1 0x1dfc003839f074a)) (q (w 0x2e3c3bb8c50812b 0xe7c1d283a900b6 0x2543c6877f000e 0x1c8458586f6812b) (w 0x358c132816f0f4a 0x150c347866f0062 0x169c47b8a2b1686 0x16242c087850f66))) (q (q (w 0x1e6c24087d5098a 0x225c27d810b0f1a 0xe9402d8b8f0b1e 0x1ddc00383a9073e) (w 0x155a174c0950fb2 0x57c00f81371246 0x113422980b709c6 0x42c3c6865105d2)) (q (w 0xcec2c7889709f6 0x16c5c7833f067a 0x1c1cf83a50752 0x113202dc0950fb2) (w 0x16c3bf4095890a 0x42e0628a3280b7 0x24c44c7415f8576 0x133425c82a9057a))))) (q (q (q (q (w 0xcc6282805685d3 0xbaa1a0c4ff00ad 0xaf4345443d8d86 0x29f2244c73f16ea) (w 0x19ac4ef8cff05d2 0x167c18e42e98b4e 0x26c12c431d8a86 0x1439a86f105aa)) (q (w 0x167c5ec409b849a 0x4c02d44fb8a86 0x31b400e85579766 0x1504280855b8826) (w 0x121c364853b0ad6 0x8fe518823e8ae7 0x156624185591105 0x115c31c83c91819))) (q (q (w 0x115e3248451089e 0x24a302c4c10a5d 0x53c5ff461180fa 0x1ac630e8a7c8d43) (w 0x1e7a0e6c42f0399 0x40a374c0f101ee 0xdcc09d85a116e2 0xfbc1f8846a8b43)) (q (w 0x13fc2688c7887e3 0x189c4b54709885e 0x1dde3288bc08edf 0xc823c2c4d71b31) (w 0x2c8a3c6c1cb0386 0x10cc3bb47a38772 0xaf42d7868e8eef 0x1ece09c81068f5f)))) (q (q (q (w 0x1d0c0728d870415 0x77c39e87350df2 0xdd2072c3210636 0x1f46190831b03be) (w 0x1b8a3ebc2b51385 0x35422847dd89fe 0x12aa3f3c6510866 0x1f7427f80a70c62)) (q (w 0x902384c42f0e12 0x4ba3f5c1c1037e 0x1c2406c47ef856a 0x11d42288c471cb2) (w 0x1c2621a864d09a2 0x1fee25e89130a5d 0x1ffe5c1836f0025 0x126c1f483c11a79))) (q (q (w 0x10642088d3c9013 0x205e71787d68833 0xfc61f8812b0a7d 0x1d245d1867114b1) (w 0x173241ac7650ece 0x1ce22e6c173167a 0x1ffc23745cb8b96 0x10bc6658b250a26)) (q (w 0x3406c484181f2 0x103c20b8d3c9103 0x225e06e895c9107 0x208210ac55f0429) (w 0x6fc59b48e7895e 0x2082489c5ab1512 0x169c5a1492581f2 0xdc44db88309253)))))) (q (q (q (q (q (w 0x142c69e493186c6 0x27c249fc49b09ae 0x5143d64941906a 0x19343d48d3c92d7) (w 0x11b425186408f53 0x24ca054c0a50152 0x5146a244a3922a 0x102c206882d0f5a)) (q (w 0x313c416497787ee 0xfdc4bb8c3d12f7 0x297c69e4977895a 0x102c69e49858816) (w 0x34f420584e2930f 0x25ea4c8c9770782 0x12b41fb899109a2 0x12741c284689323))) (q (q (w 0x137c330880906e2 0x3a4415898512ee 0xe161e089911052 0x313a24ecbc71045) (w 0x42226fc4ad07ee 0x16b46bb85631452 0x187c21386891456 0x4dc22084450c36)) (q (w 0x20a40638b070f5e 0x34f43d6848b09a2 0x137c416840b083a 0xf042568825106e) (w 0xe1441889771076 0x1eb4698882c870b 0xfdc1c2841f0836 0x249c48e4385895a)))) (q (q (q (w 0x137e10387d6883f 0xe144ac48098f5a 0x39c1838820870b 0xfac1f3841e924f) (w 0x11e42178468883f 0x169c57549598cae 0x1eb42d38b1492ef 0x1f8c4c8c41d105e)) (q (w 0x1e24d3c38507ee 0x2dc62240798ba2 0x270e06389c89357 0x272615a89c78996) (w 0x1ee24eac58d1001 0x27be41980c70272 0x34f2502cb3317cd 0x1f62503c5130a32))) (q (q (w 0x15dc4464a1781e2 0x19743ed8cc09433 0x2886564883c8fb7 0x1f6a513c4e70489) (w 0x12fc4f747db8d8a 0x28a63ff846a93df 0x187c23483630ac5 0x9142154a358842)) (q (w 0x208251cce191072 0x11ac06e8a3912a2 0x28e670c88390856 0x13c40a3817313dd) (w 0x11ec23b882d1052 0x386441c842b1472 0x20bc215893109ce 0x28e670c88391b72))))) (q (q (q (q (w 0x36e441789310855 0x291670c8839147b 0x2db413fc19904fd 0x1994186846f0c7e) (w 0x291435680f905a6 0x386441c842b1472 0x1db46b18ba8948b 0x14b455583f90e7e)) (q (w 0x291423d882d028e 0x20945b4882910a2 0xb745a8882f1066 0x1a9c338861b0c32) (w 0x28e46dc86ad01f2 0x214670c88390856 0x244c522c04b19dd 0x21444188a690ac6))) (q (q (w 0x1a9c5a882dd0c32 0x20bc419824d0d5a 0x2082428ca391b72 0x214651c88511af6) (w 0x17f44288e1f1119 0x28e620e8c0a90a3 0x291e416847b0d86 0x26c4104a498f5a)) (q (w 0x18c07c809d0e06 0x41c01287bd0e02 0x10ac41988250206 0x20c4417854301ba) (w 0x36e470c88391c3e 0x26e10381fd0406 0x1eb404d8147148d 0x386441c842b040e)))) (q (q (q (w 0x292204dc851107a 0x20e421581470286 0x2b7c39e409d9c32 0x1ef41418d630e07) (w 0xc7c19084fb0206 0x20c42a1809b013a 0x20cc41280dd1c3e 0x214441e8db9105e)) (q (w 0x11dc66584a28137 0x386441c842b085e 0x128c1c18472948f 0x214441e865d122a) (w 0x26c70c88390856 0x150c59e89ee8707 0x26c5238829105e 0x128e6dc8851107a))) (q (q (w 0x20b4162c5070589 0x160441889ef8946 0x10ac1c1839d075e 0x20e42fe8851107a) (w 0x27ba1c1c8011c32 0x386441c842b0aba 0xe74428883d0bfa 0x27be4008db5075e)) (q (w 0x20b40b984a31b69 0x10d44f78d3d0d76 0x291c414842b0706 0x20e4428883d0136) (w 0x376204dc8011c32 0x146c41e4383870a 0x20f404e809a8947 0xc2c414409b90a2))))))) (q (q (q (q (q (q (w 0x386441c842b085e 0x1b6c1c181f0813b 0x18b404e882d08f6 0x20e46dc842b0c72) (w 0x26c41185fd1c32 0x1b6c20981f0813b 0x386441c842b08f6 0x386441c842b0d6a)) (q (w 0x1732185c09b1046 0x13ac6334383957e 0x63c489852b0f2e 0x21fc418888d095a) (w 0x2efc12b86310cc2 0x20bc4198825140e 0xc2c41685fd1b72 0x20f41e987c90ffe))) (q (q (w 0x2742158d3d15a6 0x20a20c7ce191072 0x12b468485cd9426 0x11a402d83e90a56) (w 0x19945c98a61144e 0xc2c416818f1042 0x10ac69e87c90ffe 0x63e70c8839013a)) (q (w 0xc2c35ac13b1059 0x38d20c7c18f10a3 0x27be33c8829131a 0x20f432e8915197d) (w 0x24562fe83711262 0x11ac06380dd1895 0x386441c842b140e 0x63c4f7830b105a)))) (q (q (q (w 0x19e448a8db90bfa 0x20e4215818f074e 0x63e6dc882f1c32 0x36e441789311441) (w 0x20e4215809b1046 0x12fc29449159c32 0x22344a083f909e2 0x20c42a18ac9107a)) (q (w 0x17f422c8833104a 0x20bc1d7809b1046 0x63c66588291b72 0x20e4185882d0856) (w 0x25ac0b149319c32 0x16c0b1c3531792 0x63c48a89a301e2 0x2594330830b105a))) (q (q (w 0x20e4215809d1262 0xd5c1c3418f9c32 0x1b1451e883c86a7 0x20e404d8823031e) (w 0x186c55949159c32 0x2594273883114b2 0x245404e842b08d6 0x1b1441e830b105a)) (q (w 0x20e404d8823031e 0x4ec1c149319c32 0x2094418888d0a86 0x20b42fe84591066) (w 0x20f46dc882f0616 0x26c411818f0d8a 0x25ae70c88390856 0x19842348163140d))))) (q (q (q (q (w 0x3dc078805b12d6 0x245404e842b1262 0x386441c830b105a 0xf4c7148c4682c7) (w 0x150c3cb894100b6 0x25e4418888d01e2 0x332c5038b1f08d6 0x24540b18829131a)) (q (w 0x20940c786c5107a 0x20bc21584591066 0x26c41185fd1b72 0x20e4185882d013a) (w 0x19cc4ec41639c32 0x36240a2860d1972 0x1e5c4a0838307f2 0x20f444689130aca))) (q (q (w 0x116441988251592 0x20a404d88230bfa 0x20c42a1842b08ee 0x36e4417830b105a) (w 0x26e0b18e191072 0x58c27384770b99 0x20e4215830b105a 0xc2c416813b1c32)) (q (w 0xc2e0638102831f 0x63c23980dd10a2 0x58c23b8829013a 0x20e4215809b0cc2) (w 0x10ac04d83711c32 0x20da04dce191072 0x26e04d809d93aa 0x58e2358979142d)))) (q (q (q (w 0x1aaa0c7ca030d55 0x220c29b42fb85f6 0x14fc1c2853a8b9b 0x24560a3812e90a3) (w 0x19ac0cf8c410ad9 0x281c06c838a833f 0x54237846b0c4e 0x10bc23b8373001a)) (q (w 0x1b4442840d981ee 0x358c6b5446f8a0e 0x24c604d883a8adb 0xcf24b5c7c90ffd) (w 0x256465b810f014a 0x280e273863693df 0x1414513c4d71a79 0x280e24d8a03105a))) (q (q (w 0x281a50bc0f7142d 0x2d2501ca0303d2 0x285c3ff846d0942 0x3641ab87d902c6) (w 0x2d6501842f0f92 0x189c2368357142d 0x280c21780b508a2 0x9741118dd2816b)) (q (w 0x13ac633897504b2 0x285427880d9942a 0x72c2d980f91042 0x20bc4e089df01ba) (w 0x1934256846d1076 0x114c22786270c92 0x20cc412882d016a 0x20ba05aca03085e)))))) (q (q (q (q (q (w 0x1b8441b8a2b199e 0x20ec335814f14f6 0xad4411842f0502 0x10bc140883b1382) (w 0x2d605a84ad070a 0xd5c25580ad0751 0x15c0b1c42f0ffe 0x189c314825708da)) (q (w 0x1f2405a8451089e 0x285a05aca03085e 0x189c236844f06ba 0x10bc05a838b1406) (w 0xd7606c89248503 0x18dc4e084f1057a 0xa0425684d7105a 0x1924236883b01ba))) (q (q (w 0x2d41d7838b0c4e 0x10bc41988251406 0x209406e835c816b 0x255c41042819066) (w 0x11b433086651062 0x2d7c55e84e70502 0x270415482bd0a56 0x20b441d866b0276)) (q (w 0x209425684d709ba 0xa061d7842f1066 0x29b42db85431605 0x25d421688310ba2) (w 0x319c3ca80df0cc2 0x2e8406c846d0e96 0x28540e584e709d6 0x1164419882513be)))) (q (q (q (w 0x13144e0842f0876 0x263c15982e281b3 0x1aac4b381eb1882 0xd763b687530cd6) (w 0x11b41d4c4e717ed 0x10bc06c88210cca 0x2d7a216c82d075e 0x20b4335842d0276)) (q (w 0x1dbc4b8442d9262 0x1e12216c42f085a 0x105c6c544a18dc2 0x20cc41282e9106e) (w 0x17b441d882f0502 0xe84217839d0f52 0xa0605a842d014a 0x2dc14081350205))) (q (q (w 0xa0605a842d01ba 0x3741408c4b1059 0xa0605a80b7085a 0x362216c0151101) (w 0x20ec27889df076a 0x12b4714852b189e 0x1994410896b074e 0x374235842f08da)) (q (w 0x4ec05a80b70206 0xf425540d98502 0x25ac06c803d889a 0x11ac23686270c62) (w 0x374140842f0f92 0x10b405b813b0206 0x3661408a07016a 0x16de27f85051a79))))) (q (q (q (q (w 0x106404080371b15 0x4d409b805d0f5a 0xde05b8103020a 0x34f401b80dd0d75) (w 0xa0406c882d016a 0x11ac6848e58806f 0x20c44db88368833 0xc6c16d88e68bdb)) (q (w 0x17b43708823056a 0x14dc09a841906c6 0xa042db80b50a72 0x297c384882f09a2) (w 0x20ec06c882d006e 0xba441b40b58136 0x26c41d80b50836 0x1c244178833104a))) (q (q (w 0xde06c882d006e 0xc7a05ac6290955 0x1f7c48a80d98382 0xda140c14705b6) (w 0x1314498403788ee 0x16de33e8cbe8833 0x104c4c2841b1a7a 0x1b440d7853707ce)) (q (w 0x20f432e84750a0e 0x106441643e7806e 0x17b625683e70833 0x128a04ac6450129) (w 0x1b045e744a3806e 0x31cc0fa89ca8c6f 0x20b20fac6770d6e 0x2940b04709898a)))) (q (q (q (w 0x2a1c02b8c4708a2 0x58632e842f08ea 0x11e462489ef0f9d 0x58420c474b885e) (w 0x128c01b883d106e 0x1b342e64161895a 0x12b401b883d08ea 0x58438485cd8946)) (q (w 0x113a0b0c9310742 0x169c5b283431356 0x2a1c2e680dd106e 0xad4262882d08ea) (w 0xe8401b883d085e 0x17b44118931095a 0x5860b0864d105e 0x19f40b18e310205))) (q (q (w 0x5843e484ad0ffe 0x6bc2f688230272 0x374251865d00ae 0x10bc01b883d150e) (w 0x289a0b0c41908ea 0xf3429c416389a2 0x1ca45b443c5878a 0x3244d043cd86ae)) (q (w 0xe41e84419945e 0xf46062882a8073 0x18fc1b181b916d9 0x6e607c846d08d6) (w 0x21d223ac0290699 0x26fa251c8990016 0xad442f44398872 0x1c2602d87a08b9b))))))))) (q (q (q (q (q (q (q (q (w 0x2622003c0070fe9 0x193c0bc801306be 0x68e0d1881c82f3 0x20341afc0e91015) (w 0x22bc6f588c08c9f 0x109425a8d368e53 0x134426b854c896b 0x77c1da898e8ea7)) (q (w 0x2c14190831b0d1e 0x2bc441d476f965e 0x1f7a3cac82f106e 0x4e416d831b0562) (w 0x2c45486830946 0x202a3d0c0e71bd6 0x2c6f587a984de 0x16fc34947f5891e))) (q (q (w 0x2ec43598e050a02 0x1e8445986770cb6 0x179c5ac87f510be 0x2c6f58683091e) (w 0x3140a945bf8dae 0xb2e2e482ca8bcf 0x172654785e3128d 0x7d20abc65d02ad)) (q (w 0x30a435e45e38d86 0x1a2a32dc6690c32 0xc6615983190386 0x1e8648781eb12cd) (w 0x1fd626884d710b9 0x37fa03ac64300e9 0x1b3c50e48818d8a 0x249626c8e4a91cf)))) (q (q (q (w 0x12ba4abc6d118e1 0x140421e44af8a12 0x25ae26b8e5a887b 0x11724b8c48112e1) (w 0x11ec2f9445d8cfa 0xd0621a83408be7 0x156201dc14d0075 0x145c20f45598da6)) (q (w 0x26163328b6c883f 0xa422e0c6d90b81 0x16542dd42918c5a 0x26262cb8b868b77) (w 0x1f1a4d0c2ad15f9 0x6940fd47c785b2 0x2c0439741fb99d2 0xd765a7835c8e5f))) (q (q (w 0x1dba0eac14103a9 0x1654113476f9602 0xe6c27982fa844f 0x274a17dcbfb0f3a) (w 0x26ae15c8d790392 0x12261cd866b0911 0x1a3215ec2bd1af1 0x7d24dfc66d091a)) (q (w 0x280e28386c304ae 0x154a503cdeb1149 0x80c3ef4a15837e 0x217a50ec2db134a) (w 0xa0c12c489d913a 0x2c4534285850a 0x30cc4a74a279bd6 0x21ae1ed886a945f))))) (q (q (q (q (w 0x28f61ec83d712cd 0x15a222ac4551039 0x5d2523c1e303d6 0x163c40e41758a06) (w 0x295e20f853e9493 0x297640e88f918a1 0x3ac37e4a659162 0x12bc42b4a678736)) (q (w 0x121c3648a3894df 0x10c426887e29473 0x13bc2b0896c94eb 0x9253cc0e70226) (w 0x160440e4a7b8276 0x145435b4a8591da 0x34141094a8b8cfa 0xc82548c6f30dfa))) (q (q (w 0x1bbc0ea4a97826a 0x1d0408480610416 0x37dc37b86f915be 0x37c4d289a915c6) (w 0xa0415082b101c6 0x1416d8147122a 0x36542e541d5849a 0x86e09d821a8503)) (q (w 0x13a41cd8aab0c09 0x20ea158cdab09da 0x4544e04605898a 0x13bc25884990a56) (w 0x2a8627787a08933 0x287e5928a1f199d 0xa143cecd970f39 0x17244a38a8f0396)))) (q (q (q (w 0x2084515868d0d12 0x287c07c865b105e 0x3742f6883305fa 0x11dc2348363164a) (w 0xdc41e865d085e 0x14bc1eb8b1f1062 0x20f42f6851b0a56 0xa16498813b006e)) (q (w 0x30722f6c50f10a1 0x1074561465b8d9a 0x120426f87ad143f 0x227e39d889e9547) (w 0x17b2553c14715e9 0x25cc55545ed826a 0x185429b4aad8b4e 0x2abe181873c8c2b))) (q (q (w 0x5523c6c78d1af1 0x32b441141558dc2 0x2aee6f286bc9567 0x2afe29584bd1261) (w 0x62a563c9c91261 0x13bc67a4acd911a 0xdc215883b1056 0x386441c8ac71052)) (q (w 0x70c66c8dca95c3 0x2acc52582d705ba 0x19ac18688251066 0x27046bc84b9099a) (w 0x20ac70f8831056a 0x20a401b842b1076 0xb5e70c8839158e 0x197c07c851b1649)))))) (q (q (q (q (q (w 0x127415a876e95d3 0x26c41d8147104a 0x20ac27484ed061a 0x2b1c414883d15d2) (w 0x25dc3034aeb905a 0x17f437586b90b9e 0x2bac2908801013a 0x3864186809b1076)) (q (w 0x20b416b883d060e 0x20b404d883b19ea 0x25dc2738cf492ef 0x25de416809b1076) (w 0x131415a876f0a5d 0x30bc41284ed0edf 0x2bae04d883b028e 0x178e4c684d90bc5))) (q (q (w 0x4e45828b2f0fa1 0x93441984ad056a 0x25dc27385e31076 0x20a416b883d0cbe) (w 0x2b3a3e8c7c9158e 0x173c1a1844d0c52 0x20dc2a1894715e2 0x1f443f1865b105e)) (q (w 0x139c2f1883b0902 0xb5c41e865f12ee 0x20c43e48ac71052 0x265422747d19c3e) (w 0x2bc44d383430a72 0x196c41788370a86 0x20da4c6c4810fc6 0x77c35b88db0d9a)))) (q (q (q (w 0x2094190831b05a6 0x1a3c09c88db8cd2 0x263425682b50d1a 0xf6c0d7882b08be) (w 0x387c41887d106c6 0x25dc27385e31076 0x20a416b883d0cbe 0x20a22f1c7c9158e)) (q (w 0x1f264bb8ac7095e 0x159c2e7817d1575 0x187c3e8c65f0ac6 0x119c23080dd124e) (w 0x1cda230ce1f1062 0xe141c380b700ba 0x12043f18355192a 0x2cbc1ba8ab28e6f))) (q (q (w 0x2dc22784ad160a 0x17409c810909f6 0xc341268833070e 0xd8c39b882f0902) (w 0x20f42f1882b08c2 0x1f24215883b05ae 0x386441c8e1f1062 0x249e563882912ee)) (q (w 0x12b415a88db0d19 0x2d0c366865b0bda 0x150c240883b0f2a 0x269c41b45ed905e) (w 0x17b41a189270836 0x11841b183650e6e 0x20f432f8ac71052 0x20ac2f1897705ae))))) (q (q (q (q (w 0x20c43e4842b1076 0x143c70c88391c3e 0xb5e4bb82d7107a 0x34f4309805307e9) (w 0xd5c1a885370fb2 0x10cc4418387088e 0x2a8a029c4810862 0x1f641ab8387070a)) (q (w 0x10cc029883701ea 0xd8c240846309ce 0x10ac41d80dd08ca 0xb5c210842f1056) (w 0x2b1c4148e191072 0x14c02e87b280a7 0x9fc130405381ba 0x18cc1868ab305a6))) (q (q (w 0x10bc215883b0c7e 0x20e4563882905ae 0x118a029c0531c32 0x20ac21080dd15d6) (w 0x2b1c41482d7085e 0x20f2130c053105a 0x18fc1308ae1184e 0x664029882d05ae)) (q (w 0xed434440539002 0x2002130c4c10a52 0x14e029882304d2 0x10bc1f3857102c5) (w 0x46608c844484ff 0x30cc16bc02f069d 0x2dc44b8c44869f 0x10ec22c8477199e)))) (q (q (q (w 0x27542c08acc87cf 0x20ac416809b1076 0x12d21fac801006e 0xf64170898f022a) (w 0x5ec4b3890f0a52 0x2094419852b04c2 0x74425e89df0396 0xf6602988210cd6)) (q (w 0x1fec08cc3b90231 0x72c412883318ce 0x19ac0e884bd13be 0x13c427580531042) (w 0x286441741d187b2 0x26c41d85fd04e6 0x12f40e889751aea 0x26c41d83f51052))) (q (q (w 0x119a0e8c82d1002 0x208427680e70a92 0xf66416880100a6 0x9841cd8a7b0df9) (w 0x118c025861b0852 0x20cc62c8d4108ce 0x20b407383d9104a 0x10ac41d80531042)) (q (w 0xf6670c883908b2 0x20e422c842b0c09 0x25ec1fac82d1c32 0x1c2c1bd8062888f) (w 0x14945558107004a 0x13a41fa8d33088e 0x39c412883307b2 0x2740298821105a))))))) (q (q (q (q (q (q (w 0xfd60a0876e87b3 0xf6441581d11441 0x20ec09d8bac888f 0x20b41428829088e) (w 0x2afa230c3d91056 0x5842954465828e 0x208c0a384651052 0xf64415882d08c2)) (q (w 0x20bc39f8aac88c3 0x2cbc04e83e7022e 0x127404d883b160a 0x2094419882902c2) (w 0xf6441581d11042 0x20b4411814700a6 0x169c511872e82c3 0x2e5404e8147022e))) (q (q (w 0x1ee452180cb1ada 0x12f43fd8aa707ae 0xf640e888251066 0x20840b0814708c2) (w 0x24c4029882d1046 0x2bd41eb821a813b 0x20ec25e86b50ff6 0x27414284471052)) (q (w 0xf64415882d1066 0x19f419b409d88c2 0x27432e827e82c3 0x19344c841d1907a) (w 0x10ac41d843108a2 0xe141fb89d5106e 0x20e441580e91052 0x86e4c3809d1c32)))) (q (q (q (w 0x9fe1c289550139 0x248c05b84130435 0x2084415809d0286 0x86e13f882300a6) (w 0x27410d841d0f59 0x214449f89188437 0x9fe04e86d102a2 0x1782142c50f0139)) (q (w 0xf4c33685ad0272 0x12b40b1868d0d1e 0x208c14282b51546 0x2084412883304fe) (w 0x20ac074882900a6 0x20dc215883b013a 0x86c70c883913aa 0x10ac26f883a84ff))) (q (q (w 0x386441c89d5106e 0x208a13fc27f0f5a 0xa1604e827f12aa 0x58c285814f0a7d) (w 0x9fc41186d1050a 0x20ac07488290436 0x120470c8839013a 0x20e441580e91052)) (q (w 0x86e41e809d1c32 0x208a13fc41d0139 0x20f404e895509be 0x1eb44ea8837070a) (w 0x86c04e847b04fe 0xa161d385b684ff 0x302c04e847b0435 0xcde13f809d107a))))) (q (q (q (q (w 0x208c1c2c0c71889 0x27419b883d0da2 0x292c0fc8bec874f 0x25740b18a170102) (w 0x116429983a71052 0x1b44411814d0436 0x20f413f809d066e 0x534163821a8103)) (q (w 0x20613f8081013a 0x58e4ea88371012 0x20a406381370205 0x1eb40b1882303a2) (w 0x206498821b0102 0x20ec23789c91045 0x55c414809b08f6 0x20f410d808101ba))) (q (q (w 0x53c411409b813a 0x20a404d8ac7013a 0x86c04080dd02ae 0x2762040c09d107a) (w 0x26e303860d0386 0x55e0738d271a71 0xaf20b1c0c71865 0xdc4158cd90b5e)) (q (w 0xecc41288331052 0x25d417082df0cd6 0x2754446883712ce 0xde02988210102) (w 0x22e082808b0205 0x1cf43a183030412 0x16bc12a81830e6a 0x21ac67f87570ad2)))) (q (q (q (w 0xdc0748163129e 0xecc16f82e112ce 0x387c418888d12ea 0x14c41088251066) (w 0x275441b809d0a3e 0x24c43358e191072 0xad40db40378102 0x14c4108931006e)) (q (w 0xde4ea88370102 0x22da029c3810a71 0x379c5c740818b0a 0x10f45c7409d94ee) (w 0x12042a0856b0786 0x1d220b1c4d916f2 0x27c430587650762 0x1ae419785cf03f2))) (q (q (w 0x2b120e8c8791176 0xbf466081d10c4e 0x1114220861f084a 0x12b454a88b9018e) (w 0x331c28589571762 0x58c45087e107a6 0x8ec3138dc483a3 0x134c280855d050a)) (q (w 0x86c24888b88437 0x254c01b821d019a 0x22fc0e88b8f09a6 0x228420088470cee) (w 0x104c252416382c6 0x58e45a816309b6 0xa74443823107a1 0x1a620e8c401108e)))))) (q (q (q (q (q (w 0x85c19787e117ba 0x2ce210dc80d03a2 0x1bd40b6892d01c6 0x2041e980cd1176) (w 0x12b426984db0c06 0x100442388a10436 0x74410b832f05a6 0xbe42e04081901a)) (q (w 0xcbc040864909b2 0x1f840e8880d042e 0xdc137880c8103 0x86e1ed856283a3) (w 0x9fe26984db171d 0x27e215ec2c9006d 0x142c5c742f9876e 0x3545b543378a02))) (q (q (w 0xe9e06f8be88703 0xcc61a083310031 0x281a1e1c6d71359 0x163c40843d18016) (w 0x7f45c243d991be 0x308c63343e7931e 0x1de452c442b922e 0x1f9c623878e888f)) (q (w 0x163c40c44618ca2 0x299446144658b16 0x11be2b08d3a88cf 0x1dd2248c5110509) (w 0x334121449d819a 0x90e407880d1016 0x1c22252cca71205 0x29e469c44b58526)))) (q (q (q (w 0x109c312453389de 0x129610e84a48a93 0x17740c087d303d9 0x25a22b5c2e103ca) (w 0x1c1c4564585818a 0x16be47889010016 0x31542dbc4191551 0x1c345d945c18276)) (q (w 0x1b6c33d814f14ee 0x170439c45e388f6 0x22fc2f188cf054a 0x32840e282370b5e) (w 0x2244478856b0b0a 0x8de40c88e9043a 0x22b20f6cae303d9 0x12922c2c00b1bd6))) (q (q (w 0x8de2328905046e 0x12942c28ac9117d 0x8de2328901046e 0x8de11b85811031) (w 0x129646e85891031 0x16be32e85110dc5 0x1aea0f4c4d703d1 0x258401b45e381e2)) (q (w 0x38c6a64237846e 0x109c21280290762 0x284c081852f0212 0x12fc0638a111412) (w 0xf5c29745ed8276 0x182e5cd87508c0b 0xa6a309c5930ee1 0x6ee0dd82fd0cfe))))) (q (q (q (q (w 0x329c15d84c51461 0x19fe2778bf68537 0x240a35ac4771081 0x8dc71c45858b0a) (w 0x1c1e1318036846f 0xe1a386c2211a7d 0x7c2027c059009e 0x16623d841b0dc2)) (q (w 0x207c39bc2bb1af1 0x31401b47518b4a 0xd7c68388a08eeb 0x1de62c6864e86bf) (w 0x135c0aa478f80b2 0xdf23c7c78f0f2b 0x4c2688d090af6 0x1a84240800d0836))) (q (q (w 0x1bd2006c6e10902 0x3a445946a1819a 0x343bc47ad918a 0x3611b80590f1e) (w 0x9a4200835f08cd 0x15321afc263006e 0xbdc22e8c770b1a 0x27cc5cc445d8dc2)) (q (w 0x5445b984ad05ea 0xcf41c3858d00e2 0x2b9400e866b0676 0x10041d680191a9e) (w 0x120422e841b0dc2 0x12043708bfe80e3 0x1c61af8071029e 0xd7c03884d102a9)))) (q (q (q (w 0x1ffa038c00d046e 0x11ec0798a610fba 0x1aec00c41518cca 0x199423d80fb0682) (w 0xcf40a88980867b 0xcf62c687c482a3 0x3411b807102a2 0x30443a8861680e3)) (q (w 0x29841948323133e 0xe7c31780a5006e 0x25c4283844f051a 0x135c4d983511726) (w 0x106c370842f12d6 0x185a0a8c33d08f6 0xf1c1e485410652 0x267c0c6804f0bf6))) (q (q (w 0x256c1ce841b0dc2 0x11ec5c9863f01f6 0x8442e18e5c809f 0x636176870f05e6) (w 0x1b8407d895b009e 0x632027c39d0836 0x54440e40fb873a 0x1a042a286410ca6)) (q (w 0x10040cb81b30b06 0x3ec131899f0742 0x106c21b847b150e 0xe7c11680f30dc2) (w 0x199419e855d009e 0x1634466404f84d2 0x12040f4404f809e 0x22e407488a681e7)))))))) (q (q (q (q (q (q (w 0x13c3ca877881f7 0x8dc232800d00e2 0x13e6838036801b 0x902038cdb1131d) (w 0xae46bc81518392 0x7a6137881c831b 0x22e201ac0350749 0x23ec45a4211944e)) (q (w 0x98e0768104845b 0x182a176c6650d69 0x1eac0a282f3897e 0x64c40580cd1022) (w 0x147422c880f05da 0x1c1c006824d1732 0x160c36c82f504d2 0xb347064145846e))) (q (q (w 0x150c09d80c50f7a 0x203c40a88071026 0x2a540ed829d1022 0xf4445b42cd8af6) (w 0x51400682cc8647 0x8dc2c18707046e 0x8dc19e82370b1a 0x36cc1dc8474828b)) (q (w 0xa7c66d42cd966e 0x8ec05d89208653 0x1b4c23e867a8683 0xe7e159873e86bf) (w 0x2cfa1d6c6fd0561 0x26fc3b743b98d7e 0x8ac06a824a8793 0x11762748e2a87a3)))) (q (q (q (w 0x113223ac5a711fd 0x11f6322842f08f2 0xf9a274c2d51a8d 0x1a3c58285a70b5a) (w 0x290403843e78406 0x74046860280e3 0x136c26c80130032 0x2d944be89d6811b)) (q (w 0x1afc0fa457b8b4e 0x102c636807e8b87 0x4c540407f8826 0x185e15a881c8bf7) (w 0x18be40a812d1031 0x2182329c6171009 0x642ab4681856a 0x37ac4304557803a))) (q (q (w 0x2ae437946b590be 0x1d4631189c48e1f 0x20322fdc0190bf5 0x175c5ba476f88fe) (w 0x1e3e1d589c48ef3 0x155a179c13b05e5 0x1f523cac4d509ba 0x29c19d47b38a26)) (q (w 0x29e2268c470956 0xfc219dce0108c5 0x141c1628675083e 0xe741f58a6a87e3) (w 0x1ace1428cbf0d66 0x36e5b280db0475 0x36a3e4c6d305d5 0x2dea06dc5a70d62))))) (q (q (q (q (w 0xda46e146b185b6 0x1fe219807e86d3 0x362413984c11281 0x1f4e2e8866b0a86) (w 0x1f562d58169166d 0x1b242b98dbb0ea5 0x1eac26f88188ae7 0x15323ecc41d0836)) (q (w 0x150429d841309fe 0xa123fdc66308f6 0xf422848018cba 0x202633c84d50c92) (w 0xda410cdfd12dd 0x17f4232482395a2 0xaa61548a6c904b 0x1532414c9bb006d))) (q (q (w 0x73c0ba84a11cbe 0xd6c226482b861a 0x9c4027482d8ea6 0x20be2c38810809f) (w 0x14ec6a1804f1039 0x1b7c0a7848717fe 0x300440e404f9016 0x143c284881f08b6)) (q (w 0x15fc409804f09ce 0x1532027c8251032 0x2ffc02781751366 0x13e36f814f090e) (w 0x37e21f6c3ed1a11 0x140414243a18742 0x2072142c57f0caa 0x1b7e4f58deb14aa)))) (q (q (q (w 0x1dba418cac91039 0x4ec40746df8dbe 0x13ac2ce4833809e 0x12f42958cf909e2) (w 0x6c43348a2a8b3b 0x167440f85871022 0x90c24e82b9054e 0x9ac1388803006e)) (q (w 0x201c21d84bd1066 0x203c2bf8813102a 0x6c64128819009e 0x90e40c8a2b105d) (w 0x19a436584e70a55 0x2094027880f0486 0x39c4cc8a668487 0x2dc05d87cf101a))) (q (q (w 0x201c11c823b005a 0x8742bf8813102a 0x263c1fc86068473 0xae41538d7714e6) (w 0x205440382390d0e 0x12c4256857f1026 0x150c41742398982 0x90c11c857f1026)) (q (w 0x209440c804f101e 0x9c401b826b1006 0x203c09d81b11016 0x2ee44144239809e) (w 0x10bc02b80f100b6 0x139c51b810f0cae 0x19ac40784c50a56 0x13c11c8833103e)))))) (q (q (q (q (w 0x6c440588251032 0x8e641881b18dbe 0x2e8c23583af0ffd 0x2aa43808ccd09ce) (w 0x37407180df06ee 0x4ec066891f0212 0x33411c881f162e 0x20643e28815100e)) (q (w 0x200c10e804f101e 0x195c138803704d6 0x8e640888250dbe 0x1532121c4d50741) (w 0x10bc6658243177e 0x195c41282391016 0x207436a86430dbe 0x203a0d8c5870362))) (q (q (w 0x9ac401804f1c7a 0x6c44068271006e 0x24741f789ca809f 0x32d20d8c65d0a2e) (w 0x1134023851106b6 0x208449781f510f6 0x197421781b11bfa 0x19dc0058649101a)) (q (w 0x13c40d87c50d8a 0x8e628d881e808f 0x24b2135c29b006d 0x194435b803705a6) (w 0xa6c40e42718c52 0x114424f895e86b7 0xd6c01b8c1f1622 0x15c023851f04e2)))) (w 0x10bc32e846d01ba 0x4e3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1491011),(3,1966243),(5,139102516093015),(6,1013416031312355440),(7,125908847091925),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(18,2147663877),(25,33853833920188962826453008),(26,7637681711578803675270),(27,1474612),(28,40546241087151246336802813209816236200),(29,123709823836305),(30,2787925302296982284059550938786404027631575174),(35,9408979007059147628712),(38,999917878961578119),(39,16711688360),(40,4685972942114318180374),(41,8302034753247350677664),(42,105014636109975),(43,9076798002144061571207),(44,132506252402881),(45,80273342496881),(50,32040223829836485148057604),(56,170161456479584663999728471862468642512942),(57,1153045214564941969),(58,139104664338552),(60,572019281995808830),(63,8302016735000215036066),(64,5192923329040788661440606227841077),(65,15369306224),(68,68723168157716),(69,26939511439377),(70,76472860120873842840051777),(72,1035950524204638342),(74,1121517267790217412),(77,279807698249605411214385856528),(78,633901772974213054394031931478),(81,391843405895991315),(83,340322912878049595222113151707322227269766),(84,4990076945549871644891738849583251),(88,9076770979996205965462),(89,4362526773),(90,9039904516195934159002),(96,50583239565331),(108,292768064733552672),(109,4612194980716322717749),(112,563012082606710829),(114,152464114416257645017047235912217445679108),(116,8120885333),(117,56630687752199),(119,1144014372185055295),(121,123709353992340),(125,1035945576267456614),(128,75318694166548),(133,68725651243061),(135,1121518367436087446),(136,59380405968901),(137,572013783363928119),(139,508942495712141344),(140,4021804585968812400673),(142,32987496529925),(145,54981420392501),(150,122105677222655503660146720),(151,571992890830938144),(152,77078171666480789949259896),(153,5172633493308612027649046307143830),(162,1139516820878729328),(165,270245116848013317),(168,490925348289355796),(169,1342316552),(170,1085491220020109505),(171,572018181410316326),(172,38387564200831633959829549),(173,131957302001805),(174,21441953300487),(175,8389361717),(176,1148541614736203969),(177,5192928284428276664127804635086934),(181,486444291670253573),(183,1315079681447600132),(184,1315106069726666756),(185,508960089911697440),(186,9445746396066469290144),(188,76473007717344430653874309),(189,69825297080375),(194,633902377990552206066352316566),(195,1324114368627269638),(196,9408979025203170083004),(197,572025879535558743),(198,572025875709927444),(199,4685959439013628117054),(200,572024229798092847),(201,7181353014),(202,8855473099851636269140),(203,1035923583082487942),(205,14905541226988472623148),(207,901258736606720081170403000379),(209,1134999473262264405),(211,16643981412),(212,1806001728584532012),(214,6612337910546116370023561327919181),(215,9076811516241478590662),(216,77380661434343326463181007),(218,47832447229984),(219,4686036006802416959543),(220,609133602681357525397862727783),(221,631407757643117854173751951514),(230,1121514519011033236),(231,123706333732928),(232,117660696887348),(234,572015433302417463),(236,32038969482772916761436166),(242,30239925592079),(244,138551418593404),(246,38387453335714109019439118),(248,9445746394417134698689),(250,633902378470275654318923940002),(251,131957436235919),(253,18611342099260499994968268333807779889),(258,81923415244853),(262,1842008535035191302),(263,508963389520404559),(264,1139537163924217958),(265,123314603042287727302688800),(266,2576138397605750033286690582618134),(268,1148550409084174481),(269,495452590437032015),(275,864790092891242603),(278,1139533865389334624),(279,837769598330101906),(282,131949919002691),(283,16107708528),(284,122609976279166),(287,4612100382582011887636),(289,77380587606847829990662357),(290,999917878962077879),(292,56629077106735),(295,16912310364),(296,508967235126427693),(297,30830043577577798159638532),(299,1103503968993730758),(303,4362584124),(304,563017030140936269),(305,84023517546402781887266822),(309,12080619617),(310,1117016417612955768),(312,42540468429276906478907289038578524215),(313,572025879736918108),(314,136903560536150),(318,414377898989232148),(319,9335065932723589333078),(320,21103725760616362950399457159796867116),(322,9445881520549575532763),(323,1837537925454864445),(324,56631157776391),(326,8117540287063797563573),(327,864796144500637868),(328,9408979012007419863202),(329,15101255815),(330,7674714826158011170956),(331,1148557009912316094),(332,8302021240249244057760),(333,8389402677),(340,2576175538225075417860921794994220),(344,1010196855158174857030407831584),(350,139101174472756),(352,869298644079460514),(353,8302025743848468381841),(354,77078356133924276428005582),(355,1013430876867526816),(357,9445872497405053116589),(358,11953954086056383250441),(360,68725181480980),(363,1459221259950268437),(370,47833453936695),(371,14462814842529937571886),(372,4686036006805168758850),(373,9445872500154973249752),(374,1139528917520408738),(375,106115691282594),(377,477437092348731412),(380,68727664648261),(381,8275537588913694137928542201675842),(383,119860794556561),(384,1008912430745255990),(385,1824004582758588422),(386,68726725189692),(388,9335016377178527531072),(389,5704515606),(392,279806487847978711745428635654),(393,391843405627465735),(395,123154966773793),(396,563017027993190445),(398,3800484178484686872608),(401,1139536064412590180),(404,46733606740021),(408,74357239914028594649202823),(411,9408852910117939150934),(412,4685981960860659458085),(413,252566065176379990021716885508),(414,1974435),(415,950348591616016516),(416,30225580730828577084637190),(419,382851053470777349),(420,4685981960860659621933),(422,1459212463857246212),(423,97926681165491703145660485),(425,7969952820925654171781),(430,2576175533086661015109635825705014),(431,1139547610023682263),(432,262472003711300225787719057428),(436,172882219891467661308025227170367893020711),(437,1468220762757849094),(438,1468229558850871302),(442,38085074311363111413989420),(444,53332421566496),(445,47832446869511),(446,1035945575865442438),(447,66498779337645340180627590),(448,9298118379386046562428),(449,172882219972604732199567167914137847611424),(450,5704785942),(453,9002984002601856114836),(461,15053020595190753755202),(463,123617277219031559224901678),(465,67627347927078),(466,932334193106534532),(467,17614360195764928077450771906454282244),(468,14966300769),(469,32040297616812779986280454),(470,20771479608897131142536888386639151108),(473,563017031214809165),(476,1148557009912258743),(479,9445872495206566863053),(481,76473450434700799750308045),(482,8302034751047588905101),(484,309514329777703414546263670816),(485,68726725287996),(486,8523364153084907806882),(488,9002970478057132163219),(492,15301804132),(495,38387453479846891496267846),(497,968383332164452484),(499,20771479608895620095996896432808755249),(502,2854842514969544029909340881477890666855972997),(504,5192928284428276736202994618130623),(505,563000534513369133),(506,4612122917074501124161),(509,4685936913316762279958),(512,139103321989303),(516,1513271053555212304),(524,30240126795781),(527,9445881502405955821775),(533,21103786607842453527155179008228253740),(534,12080816263),(540,74357940935342691024519315),(542,1148557008301678808),(547,572019281996005446),(548,9335178524913699397813),(551,990910679573102740),(554,756672915240050772),(555,77380587588822435559547028),(557,139102583947432),(558,53332421566486),(560,544758907139085347818329653312),(562,2039920),(563,138552828133500),(565,999917878962077846),(567,38387490413872933589409831),(568,140202229817479),(570,563012082607030340),(574,1121517267924459716),(580,21104030014092484674631916113218715694),(583,139103724535895),(584,77380661402831324217827543),(588,572025878663094359),(592,72846082639509208333557920),(593,558512880086581315),(594,16107044964),(595,1031448024491663508),(596,9445881521099398504670),(599,123709488275639),(602,1080987620056645764),(611,2535563671855448907461402672087084),(623,68727060570129),(624,6308945939),(628,562985691509088288),(637,463926291318824992),(654,139102583586937),(665,572013784035156023),(666,572019281996005414),(674,15436906723),(676,549493036313624595),(677,4501496501875354517541),(678,119860593524904),(683,131956026753228),(684,9335174029560744943764),(685,1080987620258488526),(693,572013781216280623),(694,2150185511495946056326714382131204),(695,572010485164728385),(696,1108009217821393103),(697,631424684523265534922973315232),(698,572019281995980887),(701,65289853238766847614820412),(706,1080932088410931287),(713,563003284902903825),(719,56631426015279),(720,7969961821523610968084),(721,53332018733109),(727,1148538315999994006),(730,563017030409134125),(731,14647012062340917231639),(732,869294794445946934),(733,37480722248663321169739820),(734,14905478176593689370656),(735,76473450461724040405639223),(736,1787982382809669685),(737,631425893781221133864861925538),(739,77078356174456123116920994),(740,110621361578704934185582662),(741,2231327530823468051520077376634924),(742,954868682508107837),(752,2292174755704676234238833056997408),(753,123709488226451),(754,999917329072046103),(755,3556909064),(756,122106193731488467680346156),(758,477434892520013879),(760,16107003984),(761,1153045214430683343),(762,122105677222655503324528672),(763,127008023158967),(764,1080995317645164718),(765,981900731069595794),(769,9335034403677772824780),(770,436901396831920160),(773,32040260898990309553471508),(776,7674638247921580048519),(777,8032143720095996126456660919320593),(778,77380144862463816084717784),(779,138549739921469),(789,71939609662750368669941926),(791,122110362974873402783227936),(795,1148557009375371469),(807,117661972627577),(809,138551351377981),(812,16644874360),(813,9408924968812025708757),(817,1153045214095073440),(826,1148557009174143191),(829,9445872500154771898583),(831,69827377766487),(832,963875881762865213),(834,418872699906048006),(840,69825498636355),(842,436896996973273141),(844,1153060608667254972),(846,46733271146546),(848,50583239565348),(856,4686035980413466746912),(857,348491517981192895277601423239033053184212),(858,1139528367697559616),(860,1153061708313116862),(861,123709488226454),(881,9076798003793396162710),(883,1148557009173881015),(884,1144032512986611838),(886,1751936540138848260),(887,572019281593229374),(888,1769950938648330244),(889,1787965337157812228),(890,414377898519330836),(891,1751958533056086060),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,4612194980717128228932),(896,2435051291319650533380),(897,32038969451239472898416646),(898,62128917159968),(899,12953509940),(900,131951194325124),(901,3350793),(902,549493036447866899),(903,14647012066189341933572),(904,3318029),(905,495452590235639891),(906,3318031),(907,25994340335139282386731012),(908,139104663568468),(909,3350807),(911,3318043),(913,3219749),(914,3252517),(916,1139547059529613432),(918,8389058613),(919,14610384306913283522592),(921,16107003952),(922,1769972931565568044),(923,69827377856565),(924,1783483730447679532),(925,14352044320389790793794),(926,1819512527466643500),(927,1842030525603495980),(930,1148557008301646014),(931,3350833),(932,14499618272979467206722),(933,9187478468785342161058),(936,572002786771132454),(937,1013431426489106600),(938,3350847),(939,62128782958640),(940,5132063721736688662495436910100668),(941,1148554259388268664),(942,3252549),(943,3318085),(945,3187015),(947,3252551),(948,3318087),(950,14942340130748496445506),(951,136903761657942),(952,14610298737421724516418),(953,3318111),(954,1474581),(955,972894630655205523),(956,2576175538829833561149505236582446),(959,92368775725188),(960,12876304794493026664514),(962,77380144799408472895103136),(965,62126769553425),(966,4686035980413802225696),(967,21103644621062941758269227314788532230),(970,1139542661952872654),(971,508967237811183693),(972,2271904730338006202848682145497134),(973,1134987379439861884),(974,13540410107939457957927),(975,1143994578694602878),(976,69827377741871),(977,4021768548371941965830),(978,819735405523927094),(979,9445602264933595422880),(980,116561186037844),(982,1144031967324389497),(983,68727060791341),(984,5192923325414011220623765154676916),(985,8265145765950108827744),(988,32039928803546090067722260),(990,463926293533294599),(993,2679109),(995,292764215503224854),(996,9335174021314206458072),(997,1148557009912430780),(999,1121517267924459668),(1000,631416522429119541329473060934),(1001,2576175538829649066693219771400258),(1002,508963389520125997),(1003,68723839205393),(1004,1013424826398777409),(1005,77078356084376432981581986),(1006,9076811514592278274198),(1007,262463238002880242658658484246),(1009,1031448024491663570),(1011,990910679572979859),(1012,15053034108739421585474),(1013,29140346839060),(1014,9335065928322052685958),(1015,572025876515315744),(1016,140204712927415),(1017,1148557009912176828),(1018,9150598491986426708088),(1020,9335169512216416673912),(1021,9445746396616157626528),(1022,631425893449098665299034153170),(1023,981902929958592674),(1024,77380661375804228358594775),(1028,5131999341297973902823682334802054),(1035,6198754595839811264529),(1041,9408979020803176939572),(1043,307042076661112988414421516332),(1045,77380144799408472895004840),(1046,4949474987839121394242693149343912),(1050,6632662411320140293001569326694466),(1057,2150098844208105591415719610859524),(1070,1117012568181407864),(1077,69827377619015),(1083,35737685065760),(1087,633901773896676373164203933900),(1088,1148557007093506231),(1091,32989040254996),(1092,1139528367697477686),(1093,572025877991931983),(1095,508960088569397265),(1097,77380144799411771899838671),(1101,633902378470248625024578281678),(1102,963886881375723584),(1103,262470492258846274375257702404),(1109,572024227247915055),(1118,1157557610486235262),(1139,140203907473601),(1145,35735604437000),(1147,563009333827960868),(1149,1139533859148005463),(1158,463924093772251215),(1159,69827377741886),(1160,572019281996046430),(1161,572019281996062765),(1162,572010483352567863),(1163,69825297276990),(1164,77077323026176458423279776),(1165,46733271162933),(1167,46732801212438),(1168,247607957346947703477347958790),(1169,47832447057940),(1170,1139532216055480416),(1172,563012082741321796),(1173,562985691710398512),(1174,34088551882774),(1175,9445881522748330311893),(1177,9408839395470833500310),(1178,631425893006363295082123821237),(1179,9002984002601855647877),(1180,572019282331172911),(1181,77078356174462170967818414),(1182,563017031214440493),(1184,172882219972604732199567167914137377931330),(1185,495452590168531014),(1186,1134995625105686592),(1187,60480052568134),(1188,9408979022452780179644),(1189,1116981226327769152),(1190,1157494381789249600),(1191,262472306053458114634320543810),(1192,572017630178107414),(1193,1148557007965921461),(1194,1148541614803321025),(1195,1148541613930717359),(1196,1121518367436087494),(1201,12885737536),(1202,1040450275608510614),(1203,69827377872990),(1204,30240126828564),(1205,1153045214564884685),(1206,572017632124526614),(1208,1099002018432434381),(1209,68726725288027),(1210,69827377872958),(1212,122060287959175),(1215,15033368672),(1217,9408979022453115945148),(1218,968378385771675814),(1220,33854018585804027250196524),(1221,50583239294995),(1223,262470492037476332793191841836),(1225,571992890830938160),(1227,14227628085),(1229,9335169515514951745656),(1230,572019281996005438),(1231,7932955736241568268438),(1232,4649056922774018629678),(1233,1108004270019068039),(1234,571992890495336480),(1236,69825498669118),(1237,572025875844210733),(1239,46733808001044),(1240,1148557008301629628),(1241,9445746394417000456352),(1242,69826572509251),(1243,572019281996062790),(1244,4612122900578739322892),(1246,563012082607030332),(1248,69827377725500),(1249,68725651447868),(1251,8389304380),(1252,8389304385),(1253,9445881522749001547998),(1254,9076766447803705073727),(1255,32039670540121858879045636),(1256,572024230267854903),(1257,32989040255012),(1261,47832446959624),(1262,34088551882790),(1263,69827377856604),(1264,42041825443638678169279933591151755396),(1265,50583239802933),(1266,53332018872373),(1267,53332622934081),(1268,8855464076159572877366),(1270,571992890495352854),(1271,75263823593770421912248452),(1272,12027772588649064611918),(1274,68725181521973),(1275,10133700628),(1277,97311141642272),(1278,46732935602212),(1279,563009331411722260),(1280,563009333223923732),(1281,5172640920948294292569191284785314),(1282,463924641380319239),(1284,6510256196),(1285,46732801359908),(1286,572010484829003831),(1287,69825297104947),(1289,53332622876704),(1290,486444291670286381),(1293,1148553160883396798),(1294,314470926043897720038213550102),(1295,1013431976714764433),(1298,30240126844950),(1300,67103426741923787264245910),(1302,15369306214),(1303,2150173131189781296628164591108116),(1305,563000534983155732),(1306,74357129233564145680179283),(1307,1144031964371361887),(1308,140204444491921),(1309,4685981958111276572727),(1310,69827377635407),(1311,9076811516241478590614),(1312,563017031214342189),(1313,311992929939422362203222278210),(1314,32039153918684608174850087),(1315,56629546967087),(1316,16913473660),(1317,8389140528),(1318,69827377668156),(1319,68727664713781),(1320,88255274419400942658158596),(1321,68725315903541),(1322,8389320789),(1323,633902377437149884406499500192),(1324,572024230469492830),(1325,32038895686787773938122796),(1326,138546787311701),(1327,127008694296791),(1328,972895730301067411),(1329,9150553435095270719608),(1332,60480052568102),(1334,314470321470415540720478142508),(1335,9298172441277567565878),(1336,572019281996062758),(1337,495452590436704303),(1338,125909182669013),(1339,9445872500154570481824),(1342,563017031214735420),(1343,563012080190726176),(1345,9408852906269715513494),(1346,16912449638),(1347,9408852906269715611798),(1348,572019282331623472),(1349,1153061708849963198),(1350,9408965512753543241791),(1351,56631627399206),(1352,18777495616066588343973959022728495108),(1353,571992890495377430),(1354,1139516821281816738),(1355,88515048603696),(1356,1135007166018068534),(1357,633902378211998707192077582498),(1358,1135033556780195901),(1359,572024230469156911),(1360,572025878663061551),(1362,382843355748802580),(1363,563003285440168001),(1364,1787965339640979460),(1365,123314603042287727034376258),(1367,262468980437398880948345544710),(1368,14831755346),(1370,55531042119757),(1371,47832917008403),(1372,4161200147),(1374,69825498669088),(1376,68726255394893),(1377,8302034753247350751377),(1380,140204712845505),(1381,1139531666433941652),(1385,1148536666665402575),(1386,1139529467276443853),(1387,77078356169944826304176248),(1388,68723839320096),(1389,1117015317564457080),(1390,136348636741648),(1391,222655533981702),(1393,69822679752751),(1395,9408979023552426025150),(1396,140202162692279),(1399,123314344747336099095494722),(1400,563012082607079492),(1402,563003285440167968),(1403,16912310332),(1404,572025879736918076),(1405,4612194980717128228900),(1408,8389484636),(1410,68725651284027),(1411,8389361723),(1412,9408965508355497582782),(1413,508963389318815791),(1414,74961370777932934717407352),(1415,69827176046639),(1416,623995532539951399431013286036),(1419,454892702778163205),(1420,3689713644246086500356),(1421,508967236401504301),(1422,277330608654923736974124138512),(1423,127008492937429),(1426,1108007568553975958),(1433,56631425687559),(1435,59380540940324),(1437,436899746557763616),(1438,463924644199129120),(1441,59380540940356),(1442,55531578957860),(1444,787368252881775604444546121774),(1445,9002997515050206584980),(1447,8523702366),(1448,69825297129531),(1453,56631627014151),(1455,572024229395554336),(1457,572025876515348512),(1460,127008023158934),(1463,972895727079120967),(1466,309519165997544756919495245870),(1467,69826370846779),(1472,77078356138423477673042082),(1474,2271899778577775274351287710793772),(1477,571992890025566240),(1478,1148557009375109293),(1480,8194355953691415560143200380420102),(1484,9445818439365111021713),(1487,1153061706366836926),(1488,122408425186410819356295234),(1489,119688342092277903713206338),(1490,68726725025851),(1494,563003286044188704),(1495,382851049645481989),(1496,1148557008704381135),(1498,486444291670548557),(1500,118211795656837),(1502,62129655373895),(1503,1108004270019068111),(1505,1080995317645164735),(1507,53332488618049),(1509,572025879736934462),(1510,999917878961954951),(1515,8389304402),(1517,454899300049461268),(1519,1468220762757849127),(1520,12885819456),(1521,572004985794388021),(1522,463906499438460975),(1524,17614360195764928077450771906454241284),(1525,56631426162767),(1528,55531511914501),(1530,563017030878896181),(1531,8389402718),(1532,53332622876737),(1536,572025879736934494),(1537,4686036006804967432240),(1543,4612194980715181908021),(1545,9445746397716005200032),(1546,81304430810679363213336642),(1547,508960090381361169),(1548,9445881516149313994914),(1550,9445818456959444811989),(1551,959366237707739270),(1554,1008927827197329615),(1555,1148518522240155798),(1559,563003285842878496),(1560,9445818456959444770976),(1561,52232909922324),(1563,47834259308599),(1564,5839020087),(1565,5704802357),(1567,118761685901447),(1568,69825297096763),(1569,441397847553171511),(1570,4362256404),(1571,9003002018649834406021),(1574,7969952820925654245509),(1577,3557031958),(1578,6509994006),(1579,53330676203540),(1580,423386197419933718),(1581,572019282331312175),(1583,549493036112338997),(1585,2576128490155799620174094575067180),(1586,9445881516150320775343),(1587,2576128490155799620174094440783916),(1588,10847149439983603335174),(1594,9445818456959444811991),(1595,9445881516150522241214),(1599,69827377766453),(1600,30830043577577798159613956),(1601,391858251249369095),(1604,35737685082132),(1605,35737819324436),(1606,7248584771),(1607,9335169517714511872120),(1608,3136216737647807332357),(1609,46733606707253),(1612,563012082741321764),(1613,68723436593188),(1615,1153061708514320574),(1616,4026982453),(1618,132504036884544),(1619,8389042226),(1622,8389140542),(1625,1148557009912447198),(1627,1121518367436087431),(1628,62127776063527),(1633,4686035998007800373303),(1637,139102651064525),(1638,62128917299217),(1639,125908511531156),(1640,76473782561602588071436305),(1641,69826371084375),(1642,572017629976780822),(1643,33551602663466231138934790),(1644,2576128491667288936085707345477676),(1645,46733271195701),(1648,53332622811168),(1649,262463237744553761983627837444),(1655,32038674285319895036256262),(1656,572019280922140734),(1657,262474421489161483201370275844),(1658,68725987065921),(1659,495452587550883862),(1660,572013781216305199),(1661,999917878961954963),(1663,572024230469533775),(1664,105565801316527),(1665,100062404050998),(1667,8389304373),(1668,8117540287063663362181),(1669,47832917008437),(1673,572025878663061566),(1674,1157564208629153856),(1675,279807395833728110513388732462),(1678,46732801130504),(1679,1157565308946088000),(1681,60480052453383),(1686,1319609671501783044),(1689,62128917282833),(1692,51682885427238),(1693,572010484829044791),(1700,14905446628856175190060),(1701,1842018981268070406),(1707,20937491084451323974820405619779272726),(1708,277331515939669825596911108140),(1709,9408979024649319809120),(1711,62126769537041),(1712,1315079681447600149),(1713,55531914371117),(1715,15089914069593136472110),(1717,32038674276312695781498884),(1720,2150158270771006118243477641109550),(1721,262463237744594295481530769412),(1723,279808000370424893023302664236),(1724,69827377856572),(1726,4686036006804967137335),(1727,140200551743650),(1728,69826370822199),(1729,116004651442196),(1732,572024229798355023),(1733,8302025743299115614368),(1734,68725584339012),(1735,9150233644884560453692),(1737,46733808074805),(1738,69826370871355),(1742,16174612600),(1746,68726725271643),(1748,88255274473445787856699396),(1750,1842020080779714564),(1752,68726724976693),(1753,56631627382820),(1764,20605326116852563957543899932555493420),(1766,105014165512252),(1767,633902378470275652120437309614),(1771,1153045214430691535),(1772,633901773896676373164203933905),(1773,122106193763037305243082784),(1777,382843355815747604),(1781,16979255381),(1784,47830903455763),(1786,122106193731489567527501856),(1787,1819512527936528430),(1790,1139532216055480488),(1793,77078356151939224357576866),(1797,1819512527668027438),(1800,32989308690452),(1801,4685932413567103328260),(1802,459414994439020564),(1803,292763115857379348),(1806,9445872508401511735444),(1810,139103724798039),(1811,1148555358832615535),(1814,69825095983126),(1815,756683909819277361),(1817,55528894382085),(1819,1139531116745236676),(1822,53332152868917),(1823,53332152868884),(1824,53330676457494),(1826,1837514832556367876),(1832,1153060607929000143),(1836,98966181159044),(1841,140202699489448),(1843,66800826311576018872311944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfdc58f81f7012d 0x174699852f0f56 0xcac196813b020e 0xc9435e8819098a) (w 0x307c5888451093e 0x15c023881d0a3e 0x10bc32e846d01ba 0x207413582710d9e)) (q (w 0xaec4de426b808e 0x194432680371022 0x9c4367881904d6 0x11c40e84c50472) (w 0x16cc3b84239903e 0x33c64186f31242 0x1a3c30d866d017e 0xaec1f9868d110e))) (q (q (w 0x2dc71f40bf843a 0x30c1898700819f 0x4ec0838d330172 0x201c40c84c501ce) (w 0x2432135c047103a 0xaec05f868d0c36 0x36cc40840bf898a 0x92c0dd816502ee)) (q (w 0xd0c05f80370582 0x18d458884531696 0x319435b88130c66 0x201c13586cf0952) (w 0x207428f87c5102a 0x2c4205fc0b7008e 0x2dc05f86390cfa 0x38fc02382fd0a3e)))) (q (q (q (w 0x1b3c1358088817f 0x18a432886b7006e 0x207417e80bf0c4e 0x8e440683a9008e) (w 0x11e40f8047103a 0x22640a88070bd9 0x1c02023c0471016 0xdec27686f30c26)) (q (w 0x2fdc61780250172 0x39c09d8e3f020e 0x206c22a8815100e 0x11dc4068089009e) (w 0x11e02380891016 0x13c40d8ac90a39 0x596262881c817f 0x2fc40e829b0e0d))) (q (q (w 0x11e40f80471006 0x1b44283847b0a7d 0x2fe40f8047101e 0x11c407850f103d) (w 0x5dc240853e82ef 0x3a4405881f0da2 0x11c40780bf101a 0x1d4a05fc04f1036)) (q (w 0x5de29f85410a16 0xf0420f81610a99 0x203405f86d10a62 0x206c023880f01d2) (w 0x20343fd881f009e 0x1b44027881b01d2 0x58640f8047101e 0x202c0238481101d))))) (q (q (q (q (w 0x1d4c4aa41bb82c2 0x203c36882fd173e 0x202c0dd80bf008e 0xc340e7881f02c2) (w 0x14ea023c047101e 0x103c3a9854d0a02 0x2aba05fc78502ee 0x20aa0b0c1810306)) (q (w 0x2034074880b0902 0x164027881b0dc2 0x12fc59d87b882ef 0x60640a80c71412) (w 0x1c1c0cf816d1935 0xa2440182e30dfa 0x1e643a787930a66 0x201c3a4873b0736))) (q (q (w 0x243c270830d102a 0x62c277866b04c2 0x206c07484551542 0x115424c8047009e) (w 0x11c027881b01d2 0x5dc14d880e8307 0x11ac078877e833f 0x11dc5dc89790377)) (q (w 0x8e42f6880a8473 0xdc38388030473 0xdbc40a8807033e 0xf4c0c1880d0a32) (w 0x67e2fe8177101e 0xdbc40a88070471 0xf4c0c1880d0a32 0x5144018177101e)))) (q (q (q (w 0x13c40d819f103a 0x179440542398bfa 0x8e401b85ed18aa 0x67c40e81451006) (w 0x13c40d8815100e 0x60c406851906de 0x17f40bb880f07a6 0x67e2c188108307)) (q (w 0x8e638385ed1005 0x2260bb8089101d 0x1c1c0a28c7f1039 0x203c2fe80891006) (w 0x11c027881b02ee 0x984620898e8113 0x201c4068a371542 0x1a340e5869f102a))) (q (q (w 0x92e023866b0d12 0x9ae4878c6706b9 0x204c2a182a913e1 0x1d9413584e7163e) (w 0x20544038b850e92 0x11640e580470bfa 0x67a135c0891016 0x1a34125826b0b66)) (q (w 0x19ac0bb880f0d12 0x4fc204419f808e 0x31040f587350ef6 0x26a44b3852b0a52) (w 0x72c2fe881509d6 0x5dc40786890d1a 0x14a209fc0470cd6 0x4fc0cf8a3d09e2)))))) (q (q (q (q (q (w 0x13140238177101e 0x29a09fc177101e 0x153433c851312f2 0x10bc23b8ccb1596) (w 0x11546fe8649101a 0x29e40587c5103a 0x206c0c18089027e 0x168460f413f809e)) (q (w 0xd54667827b016e 0x4fc40c82731022 0x5de262804f008e 0x98422e804b19ad) (w 0x34e469d818b1802 0x20544068a3701ce 0x19ac09f88190d3e 0x11dc0bb4183808e))) (q (q (w 0x6e20bbc8030306 0x29642e884e705ea 0x206433285f71026 0x2fda0c1c047027e) (w 0x1a7c0c1819f946e 0x5de0bb80470cd6 0x1a7c0bb8477033d 0x15dc4084177808e)) (q (w 0x205440382e90307 0x67e09f8819008e 0x12043f1807f0a71 0xaec383407f94ea) (w 0x204403f84ad0d1a 0x204c52c84e705d2 0x205440381cf033e 0x4fc40c830d0f8a)))) (q (q (q (w 0x5dc40780470cd6 0x201c1748810833f 0x92e0238819102a 0x20b43bb8e590d75) (w 0x29d43268355199e 0x120409f877f0496 0x92e2178177101e 0x92c5dc872d006d)) (q (w 0x203a125c19f1006 0x5de12581770526 0x44c389821519ed 0x85607385d114b2) (w 0xecc27a82e10911 0x334c4b389751b02 0x144172424b8cd6 0x61c398876906da))) (q (q (w 0x92c2ec85d702ae 0x146073866b042a 0x12c70986a505c9 0x92c02881570002) (w 0x200c0bb880d042a 0x2054403866b033e 0x14609f8819008e 0x1b6c2f9867b0a99)) (q (w 0x2034665847709b2 0x10ec027881b08aa 0x29a0bbc051103a 0x13c40d843b00a2) (w 0x203423b8c3e830f 0x13c40d805108aa 0x17043b8419f8876 0x4ec4018705157a))))) (q (q (q (q (w 0x1dfc60f8a61006e 0x61c1e9836f033e 0x20544038c471596 0x1924023813f1032) (w 0x203423b842f103a 0x13c40d805108aa 0x61e0bb880f0876 0x6ea135c0f108d5)) (q (w 0x1eac2958c4d09ce 0x4ec29783f7080a 0x203c23b813f1032 0x37f41b784ad02ee) (w 0x13c40d8455101a 0x14440e81870876 0x20740c38dfd033e 0x1e340cd405180a2))) (q (q (w 0x61e06687b882ef 0xfd20cfc0e908a9 0xfe40a38c2f100e 0x60e2d381828377) (w 0x200c60f80b3006d 0x194c526427194c2 0x1a0c329427b8d06 0x1ae43a986148553)) (q (w 0xb062878307193e 0x201217ac4170785 0x2074405804f154e 0x104011870085fb) (w 0x4840818109013e 0x201c32980c71372 0x20140a3881d097a 0x162c40c82fd080a)))) (q (q (q (w 0x28ca17ec80b009e 0x2dc1a8847d095a 0x1914217838b0552 0x3ba189c04f08f2) (w 0x201418d82670a36 0xdc06b89ef009e 0xe2c15481470626 0xbf43228479085e)) (q (w 0x13c402881d0f8a 0x99c06788028627 0x2a6a192c037101a 0xb4c6a486c7037a) (w 0x200c329825f0c5e 0x13b432a876d04ce 0x30bc5fb84e7146e 0x1f1440a8807028e))) (q (q (w 0xdc406804f100a 0x6f640e83af0626 0xabc085c4c50215 0x20740de804f100a) (w 0x13c0a08804837b 0xcae2c588188627 0xcb605885130a99 0x28a21aac04f04f5)) (q (w 0x1f142d7854d0a2e 0x13c402814713ee 0xd6c1aa881e86b7 0xd5605b81bd103a) (w 0x10bc32b832d021d 0x200c3588036865b 0xcb407b80f9183e 0xcb60278805028e))))))) (q (q (q (q (q (q (w 0x12b460f8a33006d 0x1f1428d874b196e 0x207c02782a9016e 0xd5440581bd065a) (w 0x99c01b432d903a 0xaa4085832484cf 0x1dbc196410b809e 0x42e40e810b08b2)) (q (w 0xc9664f8a8b0a99 0x126c196c5190a99 0x1ffc057843886ab 0x43c65b89590efe) (w 0xd5432286570f8a 0x1f3c66783570a8a 0x6f42bf82fd039a 0x8ac01b410b8216))) (q (q (w 0x6f6258852a821f 0xc4c19581bb0a5d 0x2074085880d02ca 0x18320b2c04f100a) (w 0xd020ddc5d9161e 0x2904153821f15f2 0x2c45441cd8cd6 0x1dd4443422b91f2)) (q (w 0xb2614e82c9006e 0x2e6445982d307f5 0x39c09b87b50432 0x84210ccdeb0db2) (w 0xb2422c82190b7e 0xb263d480368433 0x14cc1168219036a 0x85210ccdeb08b2)))) (q (q (q (w 0x65466a896d0d46 0x229c0738219115a 0x15840ab41959bd6 0x44c0ca86b512a2) (w 0x37ac45380e708b2 0x72454441139c4a 0x4e40628e1682af 0x37c01186f8832b)) (q (w 0x40c084812701c6 0xdd2011c139025a 0x292c18d81fd0516 0x4e40908a7f0046) (w 0x132c0934023856a 0x856118822e824f 0xda06ac0d5006d 0x35c01b4219848e))) (q (q (w 0x8be325803681af 0xda123c651006d 0x99401b426f84de 0x8a6114803684cb) (w 0x9da145c231059d 0x8c413c42778462 0xb3e56b803684f3 0xda17ecb8d006d)) (q (w 0x112401b431392a6 0xd565dc80368683 0x34021adc37f006d 0x2e0401b435d8462) (w 0xdde49a803686db 0xa3a1bfc5c7006d 0x8c43d8428f8462 0xe86118848e8717))))) (q (q (q (q (w 0xda1d4c2311cb1 0xa3401b43f38fce 0x10263bb8036851b 0xda113c231044d) (w 0x8c401c417982f2 0x8c6118842c8073 0xda207c461006d 0xf4401b41e983d2)) (q (w 0xde1c0803687a3 0xe061a589af162d 0x9c22186231415 0x253c21544178052) (w 0x22fc2bb8323068a 0x147c5d887ad0102 0xf4c36d88791176 0x246c37a81c504fe))) (q (q (w 0x3442208425088a 0x222445084ad03a2 0x239c0b140818802 0x22e45f48cf90f5a) (w 0x21e445d851f0102 0x71410e827f0db6 0xa9422286f50062 0x34422084271236)) (q (w 0x100444484ad03a2 0x143429e40819142 0x1e9c40640d18816 0x1b6c3f082cb05de) (w 0x180c2818c1282c7 0x246c14e809d02c6 0x2224450808101a2 0x53c0e886db0802)))) (q (q (q (w 0x150c2e889f08103 0x2046838466813b 0xf844a740d19142 0x58e33586a9121e) (w 0x34640680d104dd 0x7460698c910481 0x35c213fc29d1941 0x18246d28283161e)) (q (w 0x259c4ba8d7919fe 0x116a165c66b0766 0xbbe52485590b1e 0x292417783f10e89) (w 0xbbe2bf86c9090e 0x17bc1b88c8f1405 0xd1633a865d08f6 0x1d14361847b07e1))) (q (q (w 0x11ec1a283f0883f 0x1b0c00387290e8a 0xbbc48386c31c3a 0xd162c3865885df) (w 0x120443782b50af5 0xbbc1a288df1202 0x73a098c4810262 0x163c40c87ab102e)) (q (w 0x142c240840b0a7e 0x1b2407982850aae 0x4c617781311472 0xe1a177c40b0ab5) (w 0x37407a837d0202 0x17e40f98985184e 0xe741e383070d72 0x14dc29f84e5026a)))))) (q (q (q (q (q (w 0x15fc34186b30c76 0x31414282ef0caa 0x143c364848704ce 0x4061578d5e81eb) (w 0x200206dc2af01b5 0x14fc61882ef14be 0x13bc29a41f38a0e 0xd16151839e850b)) (q (w 0x160431580550d79 0x11a431c846b0bde 0x326202ac3710cc2 0xf0442e437d82d2) (w 0x11dc569439d8936 0x2e46f8439f885e 0xfc6283865a878f 0x9e2205c5a70595))) (q (q (w 0x2542578d8b029e 0x104c1a8842f051a 0x2d4009409588f6 0x28fc1d48129188e) (w 0x254217847b0ae2 0x6c01e801c816b 0xea410286bb08d6 0x11ec3138631188e)) (q (w 0x14a01ec095085e 0xf40d78053816a 0x2d614984e708f6 0x1b5c20787ef006d) (w 0xfc460e81550f3e 0x7c38487a5026e 0xec05a835507e6 0x12bc217847b0526)))) (q (q (q (w 0xf437140b589ce 0x29435d801d09fe 0x25423d801507e6 0xb6c4878036802b) (w 0x55460e840f0dae 0x311c38487a50f3e 0x11ec313865d007a 0xa4c05a84af085e)) (q (w 0x2b6201ec0150a12 0x4dc374840f139a 0x7c01b83f102aa 0xd541ad89e10e12) (w 0xa4c04a847b048e 0x28fc21785710076 0x6bc0298509035e 0x11ec00a8509007a))) (q (q (w 0x1e94396879a802b 0x113c1ab8acb095e 0x11443138331048e 0x11ec04a842f002a) (w 0x1b8c05684aa803f 0x15c400f801d09fe 0x5422886270c52 0x56217847b012a)) (q (w 0x23bc46b827311d1 0x178c00e401f91da 0xde00a84d709a2 0x112c1c3804d0069) (w 0xf611b886c806b 0xd422983570969 0xbbc3ff850504ae 0x10bc23d80070aae))))) (q (q (q (q (w 0xdc00a84d709a2 0xd449b83a4809b 0xcf41b78257085e 0xdc20d85050526) (w 0xd6026847b002a 0x13401a858d0ea5 0x136c3ff4015802a 0x173412f403589a6)) (q (w 0x70c50a4037861a 0x2c1c0188d6a809b 0x14e2d388f708ea 0x1dc201bc2db006d) (w 0x32407e86f319c2 0x22242008308812b 0x29622c88fb0016 0x22c44698a6f1185))) (q (q (w 0x217c2578308815b 0x5442340b58802 0x2d605a80fd908a 0x22d445182ed1091) (w 0x2b605680b50fca 0x215c438826908a9 0x2972052c0ad014a 0x9a440e40ad9bd6)) (q (w 0x4a643880b590ae 0x6be40784011005 0x198c53b82eb0aad 0xcbc10b825788f6) (w 0x1f342dc8509152a 0xc0404084010db6 0x4a4056843b035e 0x6640cb4081814a)))) (q (q (q (w 0x11b41b8863f133e 0x3e423d829308d6 0x1ad443185090cca 0x10ec0948081107e) (w 0x76c16e82e1014a 0x141c52b408185a6 0x20342c688be814b 0x62632181888253)) (q (w 0x65e0f381eb13b9 0x66615282b71ae5 0x25a46d980bb0f45 0x8742a18a0b0aa6) (w 0x14ac27683c8835f 0x76e406880f0ca6 0x138a0f5c61d0d15 0x161c40d42178782))) (q (q (w 0xa4e26c822c84f3 0xbae21984310bf5 0x1842180c10f0c81 0x354384406780ce) (w 0xcbe2c18ccf06aa 0x13b42e983651285 0xa2401283ac8663 0xd6e277896c867b)) (q (w 0xe9627785d112d9 0x50440381db1039 0x16a0edc80f100a 0x19c04983d100d6) (w 0x1f2c1bf815b03a6 0x1eac14e82ad03f2 0x223c18d831f07d6 0x7dc1698bc31afe)))))))) (q (q (q (q (q (q (q (w 0x19243e28cb3052e 0x13c40281410afe 0x16e2fe800b1036 0x200c02d8a0d103d) (w 0x2c40d804f100a 0x1fcc145826680b7 0x24ec73181ab0366 0x37ac22a881b052e)) (q (w 0x1a7c02383070d06 0x13140ed4067901a 0x398a049c51f103a 0x15fc14b80670c6e) (w 0x37ac22d84551036 0x19e40683070d06 0x56e36684830581 0x99c0ad8a4f1015))) (q (q (w 0x1b3435b8669103a 0x24c407850f0cbe 0xc1c34f804700ce 0x3a44b5880a82b7) (w 0x1b34192815b1036 0x143c406865f060e 0x11c0338093101e 0x1fc408415b8d3e)) (q (w 0x2c1433784ad14fa 0x38bc0a6831b06ea 0x4e4190820303fa 0xad412687c5102a) (w 0x206434f8047100a 0x56c3f8881d0a1e 0x144402407f895e 0x5de0bb831a82b7)))) (q (q (q (w 0x20aa03fc07f1005 0x19b41f341ab8dc2 0x20143298a4b0d1a 0x6ce40e8807102a) (w 0x6cc4e088bd1031 0x14fc25680510ca6 0x10440a6850d0586 0x20340cf83d30016)) (q (w 0x1b3463b41b3802a 0x133425c8c6283a7 0xb4c0e9881f1382 0x1f5c18d88190402) (w 0x201432984df027a 0x1441e98807102a 0x54406819f0016 0x4720d9c1b30f56))) (q (q (w 0x8045b180e5021a 0xf1c0bb83210e3e 0x122c14c814d0f56 0x17f40cf8807102a) (w 0x54406800b0ca6 0xa32072c1ab100a 0x222c31184210476 0x1a340bb84b90eda)) (q (w 0x3cc1a880b70cd6 0x2054072854d075e 0x6cc3a9819f100e 0x54406800b0ca6) (w 0x39620d81ab100a 0x3940d581391009 0x476287865a81cb 0x6cc3a980e5103e))))) (q (q (q (q (w 0x1144607824681cb 0x129c17583431022 0x20143a980f3089e 0x248c03f41ab80a2) (w 0x20640d580b7026a 0x20340cf81b301ca 0x143c29c407f802a 0x1fe0d9875300fe)) (q (w 0x60c2738c011025 0x207c3728d790a6e 0x1d4c005866700fe 0x6cc07288190552) (w 0x54406819f00a2 0x67c02888050fb2 0xb8a03fc015101a 0x10a43aa846301ce))) (q (q (w 0x1fa05bc79905f6 0xc34049407f8902 0x203c005845902b6 0x13ac0de409380fe) (w 0x56e289832c81cb 0x14bc1fa83d719e9 0x13140c1c68d0cda 0x20140a38653033f)) (q (w 0x1fc407880700a2 0x75440141ab8d06 0x203c3e2881505da 0x207c028880500fe) (w 0x6ac40e8dfd073e 0x1dfa03fc093101a 0x29c4bc836f04e2 0x1fc5658c4702b6)))) (q (q (q (w 0x14423b8ad5100a 0x10bc0d5881d0c92 0x14621d8093101a 0x56c2ab880908d1) (w 0x162c56a8bbf1346 0x195c23c842f0f8a 0x203a03fc0511036 0x206c03f810b002a)) (q (w 0x2dd4345407f80a2 0x1aa42ba84f505ba 0x20144038a591b2a 0x19ac03f880d009e) (w 0x206c2bf88130ba2 0x1b7460e409380a2 0x3672053c0511036 0x194c049881900a2))) (q (q (w 0x1a0c028881b009e 0x13c40b88048127 0xcac3d580511036 0x42e028881b029a) (w 0x1b2408580bf0ae5 0x206c2418093103e 0xbbc29b409380a2 0x13643e480a7017f)) (q (w 0x120c0498a490da6 0x16a049c0511036 0x37f42f5881900ce 0x1afc3e2865503ea) (w 0x206c0b28cb30c8a 0x203c03f880d00a2 0x1db46ed405b8126 0x296430d890d04ce)))))) (q (q (q (q (q (w 0x20644f384c30966 0x205450688030b16 0x20342bf8813100e 0x13c402814100fe) (w 0x28dc053c0511036 0x207c049880f00fe 0x19542e1405b80b6 0x42e02882788127)) (q (w 0x56e40f80ef1339 0x156413b82190312 0x20142bf881309b2 0x17f402d84e7009e) (w 0x204a0c4c0511036 0x13c402857f1476 0x14440d805b09ce 0x12b460b41ab9006))) (q (q (w 0x41c01284570e02 0x39c07583c7019e 0x13c40288070282 0x12142fe807f101a) (w 0x203c401857f1026 0x6ac40f86bf0312 0x207a067c0511036 0x139c03f80a700ce)) (q (w 0xcfa033c0cf00b6 0x2b5404884331a12 0x1f146eb854d0462 0x1b4c02d807f0afe) (w 0x1364028881b090a 0x1564133824305de 0x33c033880f0da6 0x14440d86450216)))) (q (q (q (w 0x14440d832b0bfa 0x203c287805a80cf 0x19c028881b02ca 0x207c600832a80ff) (w 0x139c2bf881300fe 0x206c033881d00b6 0xa7448d405180a2 0x10041a086971006)) (q (w 0x16e028880b0db6 0x2ef41ff883506d5 0xaf2033c5d10c0e 0x19c2d2869b13ca) (w 0x186c025805b101e 0x14d452c84470cd2 0x1444058807102a 0x33bc0ac822880b7))) (q (q (w 0x3bc16d804b130a 0x5f40f1861d05a6 0x2d4452c86ad088e 0x174434f88150a6a) (w 0x16c402880d00cf 0x202c056881d0c8e 0x384202dcc0100a2 0x16c041407f853e)) (q (w 0x246044880480b7 0x20140288bf91015 0x7d2053c05b008e 0x191c361865d0a0e) (w 0x33e02887c508b6 0x1444058653138d 0x203c067810b903a 0x16c40f8047014e))))) (q (q (q (q (w 0x29e074827880b7 0x274a0acc5091019 0x16c516417d837e 0xb4c0dc80ee80b7) (w 0x6262e8869f00f2 0x17440dd8cb90745 0x36606c831a8357 0x6ce02884cb1015)) (q (w 0x200c30f89e30e0d 0xb74170859f100a 0x11020ddc0511016 0x15a42b1861f02c2) (w 0xbbc24584f707b6 0x201c0e782e3058e 0x17f4028880b08b2 0x205439a87870e9e))) (q (q (w 0x19940dc41bd901e 0xb4c27381bd01de 0x1cf45d0880f08f6 0xecc5e582830376) (w 0x1a7c40388150ba2 0x277c335868d0396 0x1e1c55384f68377 0x1cd41c4838d076a)) (q (w 0x2c1422c88151ab2 0x202c40c813f100a 0x4fc402819100a2 0x277c0e581bb1032) (w 0x151c33581b30d1a 0x6462bb881300b6 0x11ec23483630311 0x1a6c3ac86310c72)))) (q (q (q (w 0xe8a0c4c30d1032 0x1aa403c876517be 0xd2418783d70e6a 0x1694544860718b6) (w 0x139c40a8d950312 0x174414e866708b2 0x1d944f841899032 0x2ddc35487350c32)) (q (w 0x157c0248a248367 0xb8c4f8836b057e 0x6a43a787650e9a 0x6a60d982830e6a) (w 0x6ee58781dd0745 0xb8c04782550615 0x1cd43a1874f0412 0x6cc0d482830ad2))) (q (q (w 0x181c0e083d70376 0x202c22c88151512 0x462047c5d100a2 0x13c441381730976) (w 0x1a6436d880f09d6 0x201404785a50396 0xa742c188190312 0x202c02d8547100e)) (q (w 0x191c2bb881300a2 0x6b2047c191103a 0x1cfc2dd87650fd2 0x336c38341198e6a) (w 0x1444058d811006 0x6a60e782c68313 0x8241fb8405101e 0x4643a18a890c0e))))))) (q (q (q (q (q (q (w 0x201c40281890e6a 0x1164028880b0ba2 0xffc5d041ad902a 0x6e4303847b101e) (w 0x3bc0cd81190cca 0x6cc16981ad1b2a 0x11642738807102a 0x1744028880b0d3e)) (q (w 0x38bc0c4880481df 0x203c303803b0b76 0xe2427883d70eae 0x1d5a077c5d101de) (w 0x110208cc3d71636 0x1d7430f843f05ae 0x17442908ba31282 0xb1c54b81a88313))) (q (q (w 0x18341fb8189101e 0x201c40a85b10386 0x202c2e8811908b2 0xffc0c441ad80a2) (w 0xd241fb81a9101e 0x205408c81ad0c0e 0x1444058459100e 0x20435441198ba2)) (q (w 0xed44138189092a 0x6ac0dd83d71512 0x20542e8811901de 0x1444058459100e) (w 0x16c2a3808f0106 0x9e40c885771026 0x1834546831e8107 0x1eac717880f0292)))) (q (q (q (w 0x20641fb82ff05de 0x171401c8178811f 0x18f41b787ff0216 0x1f142c1808f06b2) (w 0x201431c84350c5a 0x20c40f865d008e 0x1eaa01cc05b09ce 0x37402e806b11e6)) (q (w 0x23c01c846b070e 0x16c27383590b06 0x11c402881f0cba 0xe604184350c72) (w 0x10dc01c8979067d 0xe602d84e70f8a 0x17604180470215 0x33c40780c718ad))) (q (q (w 0x202c06e880500ba 0xe4023893300a2 0x20c40f805b09ce 0x60425f86048073) (w 0x51c02ec0511016 0x203c0418047100a 0x193c02d803908f6 0x277201cc27900a2)) (q (w 0x284a02dc2e102fe 0x202c02ec14700ba 0x5cc3dc406b80a2 0xf5c06385831032) (w 0x202c25688151426 0x14bc0a080510072 0x20e01c84ad0282 0x201440388150471))))) (q (q (q (q (w 0x23e028880b0106 0x17446c4876313e1 0x15dc0b888130e42 0x714018861b0c3e) (w 0x1a84220844504fa 0x12b42a3808f019a 0x11c04488190072 0x20c40280511016)) (q (w 0x2014027881b01d2 0x20e028880b0106 0x23e02880a71015 0xc3436d81cf0cc5) (w 0x134c2a6808f101a 0xe4041880f09b6 0x202c30b89c2814f 0x68a067c68300a2))) (q (q (w 0x29c4a7881d0b5a 0x174452c856307b6 0x205404480471032 0x109430f861b100e) (w 0x23c2bb88130882 0x202c01c84ad0106 0x1aec2a6408980a2 0x207406e84db09a6)) (q (w 0x22440280cf188a 0x202c01c84ad018e 0x203c047880d00a2 0x1542c840398106) (w 0x17441c140558072 0x22606983808107 0x14440580e91b39 0x29e52a80ac811f)))) (q (q (q (w 0x206c02786530d1d 0x23c40c85a70c9e 0x11646f580ad0996 0x14440580391022) (w 0x9cc07a881e811f 0x202c01c88110996 0x562067c81900a2 0xd412240d3811e)) (q (w 0xd7c17780d30a6e 0x1f14067881d0da6 0x33e047880d08fe 0x27458587691bed) (w 0x14dc04683d3025e 0xbbc28481390a86 0x9ec40e86d306be 0xe44088815103e))) (q (q (w 0x15fc40980511016 0x23c406847f1032 0x33c401804f100a 0x194c26589bc813b) (w 0x202c04e841f103a 0x203401c881100a2 0x2064027857f011e 0x226c6128092813b)) (q (w 0x15fc35f84910c86 0x20343e2851b0cae 0x203c0288165011e 0x13c0ad88048127) (w 0x202a067c57f1026 0x20140a080510302 0x206406784f1009e 0x274049881f101e)))))) (q (q (q (q (q (w 0xee4041881e8127 0x23c4068807102a 0x20442bf88130a86 0x202c0b288190072) (w 0x274407814100a2 0x162c049804f100a 0x153428483c28107 0x37435d810b0cf6)) (q (w 0x202c06381390206 0x23c406847b00a2 0x24e09f88050836 0x244049806b101d) (w 0x202a049c0511016 0x207a048c0510122 0x1b3440e8617149a 0x24c028880b0dae))) (q (q (w 0x17440740938122 0x244028880b0126 0x17441ed828080bb 0x19c48984fb136e) (w 0xe440888150a86 0x17440c808f101a 0x10844b2881280cf 0x3114220806701ba)) (q (w 0x14440580c70272 0x2034035880f08f6 0x185c4de4091811e 0x206401c8811103a) (w 0x154406409380ba 0x15602e8083011e 0x154177808d0a6d 0x141c04986c3087a)))) (q (q (q (w 0x11ec40c8091103e 0x23c406806b101e 0x10f405f405580ba 0x20e23d85070d86) (w 0x297c09e80671025 0x207c20e82ef0f56 0x202c265881d0106 0x203c02a84ad00a2)) (q (w 0x23c406805d00d6 0x11ac06e8384811b 0x19c40983710123 0x207c23d8539026a) (w 0x202c265881d0106 0x203c02a84ad00a2 0x23c406805d00d6 0x23c4068509011a))) (q (q (w 0x7c202ac06b101e 0x11ec33d806785de 0x31c179880f0db6 0x201402382e9103a) (w 0x203402e881900aa 0x202c01c8811011e 0xe640a880700a2 0x142436d805904ad)) (q (w 0x13e2c7804e808f 0x16403340519212 0x15636d847b0cf6 0x37ac459800b00a1) (w 0x2462028c055118a 0x202c26c89b1064e 0x121c2fe843d05de 0xcfa02ec58f08ca))))) (q (q (q (q (w 0x8c4319843307da 0x21741df80f312e2 0x380c54a843d12ae 0x13644d884810626) (w 0x19dc36d87290fee 0x37ac13a406780ea 0x34202ec06700ba 0xc4a033c43b1bd6)) (q (w 0x34426c89b104fe 0x221c0f189a080d7 0xb24062892d144a 0x2c07386830456) (w 0x14402e806b00ce 0x44c068405d80aa 0x1ca202ec05500ba 0x13e02a805d009e))) (q (q (w 0x13a02ac26f0071 0xe2a02ec6db1ca2 0x1502033c48114ea 0x1b6c12182ef029e) (w 0x554240864909b2 0x136436d805d00ce 0x1a5a027c055009e 0x17633b8dcf06ba)) (q (w 0xa42d486fd1c89 0x3362033c5550aa6 0x30041d98d9505ba 0x19ac49e85d11796) (w 0x176c27a83de80d7 0x99401c4075947a 0x23e2be8038811b 0x1bb2049c4bd1401)))) (q (q (q (w 0x17a204ec0df01c6 0x211205fc2e11356 0x37ac46240cf897e 0x3a442340d39166) (w 0x163c01c40ef908a 0x13c200884681e7 0x3b4001806281eb 0x4662bc80388217)) (q (w 0x4f633b86c30d25 0x2e2a09fc58d0071 0xe6c0bb8345161e 0x5242c980e50eda) (w 0x162401c40e58cd6 0xc342c6803c8293 0x160401c41558072 0x56e15d83ca82b3))) (q (q (w 0x1eca0b2c58d0e11 0x20243ff41778a32 0x5e61b9842f1996 0x42406f80e30e01) (w 0xf844c4417f8206 0x187450789d10303 0x6460408a9e8313 0xc6c0ca81df1085)) (q (w 0x42408183210082 0x21c20d1c0c5055a 0x3a43da41a9988a 0x22220d6c7b70f7e) (w 0x155a0dcc8470016 0xe20dec5110a2e 0x2b4251416582ca 0x70e056822a837f))))))))) (q (q (q (q (q (q (q (q (w 0x5920e7c41b05dd 0x141c19b401b8036 0x76e1f4839c83a7 0x89a0bbc50902ed) (w 0x12044d941e38b36 0x7ce23d81f283e3 0x3562089c00b0225 0x2ac05441f58b2a)) (q (w 0x2ae199889e8153 0x1de20ddc1e10375 0x19ac45541e18bb2 0x1d61b280748403) (w 0x1ef2065c0cb082d 0x9a401c42198a86 0x1be0378038844f 0xe2034c0690071))) (q (q (w 0x31c179403980da 0x8a60cb8a7280db 0xca115c18d14b5 0x79c0c44033961e) (w 0x62612c825d0446 0x79e4b989df1485 0x86427d86f30e5d 0x5ec1ee80b68463)) (q (w 0x2a840c58d3b04c2 0x19ac2778cc31a26 0x27442da8188816f 0x8f20bdc66b05b6) (w 0x3260648105004e 0x10e5ad80431a39 0x68a0a9c0c702a5 0x52e06282ad0296)))) (q (q (q (w 0x226447c81898272 0x8e609c8c528347 0x8e47a80c70045 0x90e181898b0df1) (w 0x23aa122c0cd04f9 0x177c357425782b2 0x28241dd81871746 0x1be470582e10de6)) (q (w 0xe4c1c6818684b3 0x33412c811f021a 0x1102086c2a50e3a 0x2aa4066810d0c36) (w 0x38ca086c0df01c6 0x4341224187843a 0x31c0c381030276 0x132c011410d8276))) (q (q (w 0x157c5124023912a 0x61e30f80e7186e 0x91605d82210479 0x11602280490209) (w 0x2492024c13f119d 0x192468f89490362 0xaec15688d310c6 0x21220d8c42f053a)) (q (w 0x3140d8888715d2 0x26745b780788363 0xc4017896884b3 0x36c439a82e6805f) (w 0x3842070c5a701c2 0x17744ba4265854e 0x13bc144426785ba 0x4400b801a84d3))))) (q (q (q (q (w 0x6400e81648023 0x136c26980138026 0x662828892802f 0x211200dc4011099) (w 0x7642f804f0802 0xd423d812b1505 0x7cc3a280110106 0x251c3ce85c8806b)) (q (w 0x1434009412b951e 0x13440e7417582ea 0x9be240853f0a76 0x9bc28585010025) (w 0x5d429f427183e2 0xc1c09942758942 0x612099c65f0a36 0x61628d830701f2))) (q (q (w 0x251a13bc0df0de5 0x23442b427987b6 0x13142e6818284f7 0xd9c2b1418390ea) (w 0xa06046885284ff 0xb143a28dcd0149 0x2a6416840a58d86 0xa2e56488d28507)) (q (w 0x279214bcc9310c5 0x32c0208717084e 0x4d414cc91f0212 0x3e437586770266) (w 0x168c41f80cd030a 0xa7661d84590cce 0x19dc09981350295 0x21240c280f90dd6)))) (q (q (q (w 0x64c333829d10c6 0x4ce09f8c3b08b2 0x2bbc1f0827902e1 0x1bf46998ccd0e42) (w 0x10406f817f013a 0x1408481030832 0x27f40e280cd049a 0x21a42f6409d9236)) (q (w 0x61612680051926 0x93400285b70205 0x4cc0c2829684f3 0xd636180348267) (w 0x360a0c2c14911ad 0x20c2b884ad018e 0x68a041c65d058a 0xb1a041c08313ea))) (q (q (w 0x4fc0414297839e 0x341c43840838266 0x20c099813f006a 0x22a40a3814a806b) (w 0xd4451885f10ea 0x35dc13f8b748107 0x210c25c84cd0c42 0x57c653826513fe)) (q (w 0xc840ef8203018a 0x59401081390636 0x21d44548bcd19f6 0x2cc422402188f6) (w 0x141c05288b10042 0x229c04188ad08f6 0x217c156803510be 0x22da010c13f006a)))))) (q (q (q (q (q (w 0x168c45a40358292 0xd2041c02101d2 0x109c62f403581d2 0x359c5f48243050e) (w 0x246c5028b0b1722 0x2f6c3f880ef043a 0x150c23380cd0652 0x1a7c01a80db0112)) (q (w 0x22fc45d80fb1876 0x84041813f01d2 0x60a010c021113a 0x52a01ac85f0282) (w 0xdd2041c8751152 0x296132823b0492 0x8442f81390105 0x2fe41b08bc68043))) (q (q (w 0x3a40c980cf018e 0x21240a38173028e 0xa02041c021011a 0x20e0418021027e) (w 0x84041808d107d 0x4b4621873c8107 0x16ac0bf89cf0606 0x146d98b370696)) (q (w 0x86408b8543049a 0x424013817e819f 0x17b206dc24d000a 0x358207dc24d000a) (w 0xc0c393812d1ac6 0x2cf410c80cf01b6 0x1e2427e8bf8819f 0x165c2cc89f10ece)))) (q (q (q (w 0x17b407483950732 0x20c12680050d3e 0x100c0e585ba825b 0x2c242e7860d0c12) (w 0x81c08b82d305aa 0x4ce0a18d5f0f16 0xd8c2e98beb07c9 0x1324239876d09f2)) (q (w 0x1114210861f084a 0x38c014807b0886 0x5fc38a877301ba 0x45c2fa81090206) (w 0x1a7c0998139018e 0x934002865d01d2 0x232c28d88d30cee 0x1ce4030827680f7))) (q (q (w 0x358c15081530622 0x140a18d5f0432 0x4ce2a18b0b049a 0x5fc06d80291b65) (w 0x93400280c70212 0x232c03d81330272 0x17b203dc083025a 0x1ec464812d91ca)) (q (w 0x1ee041824d000a 0x1d744c7834f1b19 0x29fc297872f07ae 0x1408b81730a56) (w 0x2c14341824f049a 0x52e0a38133897a 0x2bc40188b0b0ad9 0x45c39741538a86))))) (q (q (q (q (w 0xacc0b781470e4a 0x169c34786ff0062 0x52e25e814b15f6 0x2e9459b81530609) (w 0x23240a488c70b4e 0x8403d814b1196 0x4fc481407b8106 0x208c47885ec8297)) (q (w 0x54e008824d000a 0x3ee0a988f901f5 0x23a20a9c13f0949 0x182c05e8231027e) (w 0x93c0a9814717e2 0x1407d8683097a 0x8403d8049049a 0x17b4431407b8106))) (q (q (w 0x1403d80bd90d2 0x23203dc083049a 0x150c06740838042 0x8bc6688149116e) (w 0x22ec0a381730cee 0x79a067c0e910f2 0x2eb409983f90b4e 0x33c23384bd154e)) (q (w 0x20c077814702e6 0x22ec45c889d0042 0x1ec07488b510f2 0x1ee074807b0252) (w 0x9ec04680c70505 0x1be42108bae8107 0x37407180df150e 0x45c0d481090bea)))) (q (q (q (w 0x9340028139018e 0x20c4e4847b11f2 0x8403d85fd083e 0x1ebc17c8d768107) (w 0x186c2128a35160e 0x31c5eb84cb088a 0x20c438885b10ce 0x141c32e85fd083e)) (q (w 0x107a041c07b08f6 0x33e00880211046 0x3ee43689c91205 0x108406389f708d9) (w 0x31d40f981351562 0x20c06780fb0d9a 0x1ec32e850708f6 0x111425680728107))) (q (q (w 0x1be40308029035a 0x143c2fa80e301be 0x31c08b8c450212 0x1b0c04680ef0272) (w 0x3a443c88bb0cce 0xa44e484668053 0x1ec041889d0252 0xb32014c02101d2)) (q (w 0x86456f810901b6 0x13ec2fa875f19a2 0x2344228149114a 0x22a40108677045e) (w 0x50445388ad10ea 0x1ce014885f1146 0x228c03980351161 0x286c27240358052))))))) (q (q (q (q (q (q (w 0x26404b83c503ee 0x141c32e814d0076 0xb4c037841d08f6 0x137c18d81f90f6a) (w 0x22c42e681391496 0x217c4568035019e 0xde201ac13f0052 0x133405540738282)) (q (w 0x20e046884480f7 0xc440ce82d90fbd 0x26609c80e701d6 0x217c01088ad0106) (w 0x228445388751152 0x8609f8029006a 0x2b2442b89e90125 0x17c2014c849019a))) (q (q (w 0x27420c817f080a 0x8411b813b019a 0xd6002812d000a 0xa401a8d070515) (w 0x22d2014c0210292 0x22ec2f6403581d2 0xa4077803501d2 0x27dc5434029800a)) (q (w 0x4d406386b30c72 0x107c283847b03e6 0x1b4407480d10cba 0x82014c0210052) (w 0x8402a8029044e 0x99415c80648053 0x56a01ac88712d2 0x2ae45f440838b4e)))) (q (q (q (w 0x8742d380e11b62 0x2b2471e88a08127 0x5a40b680931162 0x8745858a05035e) (w 0x21d4454830d0d3e 0x228c0a488a50a86 0xa44538021046e 0x2ae1138844813b)) (q (w 0x2760148021013a 0x2d0c0178b0b0125 0x21d4454869f06fa 0x22c42d388a70a86) (w 0x2294186809d003a 0x8411b80290292 0xa601080290156 0x152049c13b0e09))) (q (q (w 0x56409f80210052 0xfe4276852c8043 0x50403987050bc2 0x1ce11285488053) (w 0x1be418180df18ad 0x11a204ec24d000a 0x197466581bd02f2 0x2ae23b8007085e)) (q (w 0xf8c3848069070d 0xd541468409042e 0xd4423b8007085e 0x135400940078aae) (w 0x34615a819e819f 0x85206dc6c51135 0xfbc3208473015e 0x2b9c4e5854505e2))))) (q (q (q (q (w 0x19dc3ed86490d8a 0x2be008842f0cba 0x37423b8c550361 0x8400a865d164a) (w 0x19f42a2830081c3 0xd54003832f07c6 0x15c23480e1048e 0x5423b839f0156)) (q (w 0x44010842f0cba 0x15e0a080d0800f 0x4fc0108b1f000d 0x2ae5548a24800f) (w 0x1a057c0af01b5 0x27440c940078a36 0x1ab2068c59b0b2e 0x3b206dc2e1032e))) (q (q (w 0x5e458640e19666 0x11dc6658c4715b6 0x22bc38c8011085e 0x3ee25684bf01df) (w 0x1514054412d81e6 0x2c4665800f0026 0x2a621783a9040a 0x4b4099c4c5120d)) (q (w 0x144c009412d81e6 0x5a600a88ae82b7 0xbd433d80190025 0x132c0b440198dae) (w 0x142400c8169920e 0x12b4079812d11a2 0x3cc09688d108f6 0x12bc64588548033)))) (q (q (q (w 0x5346c74173818a 0x199407c87dd052e 0x314156888710aa 0x12b409688d102ff) (w 0x11ec07980191202 0x66079812d11a2 0x2a2096c1ff0c19 0x2b2c2268c47079a)) (q (w 0x1994324842f08ee 0x3ec46840a98022 0x2b2448440fb81e6 0x234407d81328307) (w 0x100442a40fb81e6 0x21bc0b48133809e 0x22ba00cc0fb0032 0x3cc00c40fb8996))) (q (q (w 0x79465c81ec8033 0x3c46f416985c2 0x6408681a6801f 0x4360c1889511ea) (w 0x89c42a40ef81de 0x3be46880ef0307 0x23d422c87d3001d 0x2ba4484400f912a)) (q (w 0x215447588af001e 0x3052007c9010e5a 0xac0908077092e 0x8fc1ff8405038e) (w 0x3c57a8127175a 0x56407789070576 0x240444a88f50032 0x3e06288d10276)))))) (q (q (q (q (q (w 0x172a015c517015d 0xadc15280af9616 0x174410e80c50476 0x242432c88df0a86) (w 0x23d422c824d0056 0xae1e9890111d6 0x298c0ed803906a5 0x11dc3ff80b108d2)) (q (w 0x137401588550cca 0x4421784d50f2a 0x22bc08681828057 0x56400788d10056) (w 0x196404188de801f 0x3c041c9070057 0x3e09f890111a2 0x3be00780b310dd))) (q (q (w 0x20e48087f90105 0x314041827d115d 0x3bc42a8019055a 0x4fc468800f10de) (w 0x5468388ae801f 0x3c4378133120e 0x20e00887ec8033 0x1ffa077c0111045)) (q (w 0x441b6410d8022 0x49e00882908243 0x30620cec01105d9 0x440bc419f8022) (w 0x1a740b988ae8023 0x87400c82ad001e 0x1aec647417390aa 0x3c23d817f01f2)))) (q (q (q (w 0x4fc0b989010032 0x6468389068033 0x3e0078015115e 0x87455c832917d1) (w 0x2324257884c8033 0x3e079800e81f3 0x230409d81b50305 0xedc2a84173801e)) (q (w 0x23420bfc3bd02f3 0x5ce483813302e6 0x21ba0d4c365136d 0x774601417382e6) (w 0x169c335807114e2 0x150c0bc88f5112a 0x6a42ba89090b4e 0x3c460814911be))) (q (q (w 0x24040b982571212 0x5ce3c084ce80e3 0x5cc0a082ad1be9 0x2b42ba817f0eda) (w 0x237c0d485430faa 0x241c1d088eb0cb2 0x3c46088f5112a 0x2be446f41739212)) (q (w 0x5cc48482af0cb2 0xe92038c90100e2 0x4cc468818301ce 0x3c460890710de) (w 0x230448383a111d6 0x5ce4848901001e 0x234426c8481143d 0x1efc4ce84e709de))))) (q (q (q (q (w 0x22543b6819b1abe 0x196446f87d511ea 0x3c46089090e52 0x196446f81a9055a) (w 0x5e600788c11212 0x1efc20e826d1585 0x234426c84811abe 0x196446f83af0f2e)) (q (w 0x17443948179055a 0x23041d088eb1212 0x5cc4808907001e 0x241c1d088eb0aea) (w 0x3c46089091202 0x5cc13981a682e7 0x1c6480890900e2 0x5ce073821d1aad))) (q (q (w 0x241c0998e3d11a1 0x5e600788c110de 0x148c1cd820d0205 0x130425880e709da) (w 0xa9c6bb417f81d6 0x149c30d86070d16 0x169c073810308c6 0xdf40bf84c10962)) (q (w 0x2ec342855082ff 0x150c2d380eb02fe 0x1b444a5827082ff 0x237c0bf818391a2) (w 0x240447a88950cb2 0x230412b817910de 0x22ba0bfc071001e 0x23040bc817f14a6)))) (q (q (q (w 0x2c5c031417f801e 0x23d40b9868e80c7 0x3c460837d0b4e 0x5e434f865911be) (w 0x5fc03882571202 0x101414a87be82e7 0x7bc2d283cf0c0e 0x376446885cf03ee)) (q (w 0x373c497865910fe 0x1c6433b81330dce 0x241c056894d0e52 0xbdc34f89011182) (w 0x1314099c65f10de 0x15740b98855095a 0x5e6007807104ae 0x5fe08180bb0679))) (q (q (w 0x1c443781790305 0x1574256813301f6 0x5cc42a800f04ae 0x22044cd40fb80e2) (w 0x4ce43789070266 0x1f42015c02b1201 0x139c2a180dd08be 0x2154015813282f3)) (q (w 0x1c412b855d02e6 0x53c138402b801e 0xac46881338da2 0x278a015c07110de) (w 0xac457842301f6 0x8e4015c00f1182 0x3c460885501ce 0xac34a885481f7)))))))) (q (q (q (q (q (q (w 0x5e20b9c00f1182 0x5b41204179860e 0x3141cd82ad1b5a 0x237c47a88950966) (w 0x230448083310cb2 0x60e0a3852b001e 0xffc3ad8e270c0d 0x5e40c183af0b52)) (q (w 0x230448386771c82 0x196446f8901001e 0x1adc3348bf482f3 0x169c32f84e7060e) (w 0x230447a889502fe 0xac20bfc147001e 0x1bac0b6817f1b5a 0x237c0bc86831932))) (q (q (w 0x240447a88950cb2 0x3c460851f061a 0x1c40b98257028e 0x3ec6ad81738056) (w 0x399c3fa40fb80e2 0x2b7420e814d0a72 0x4c424081010f7e 0xac03889010a1e)) (q (w 0x3ec483817311a2 0x2b44fa802a80e3 0x3c4608071115e 0xae3868be8801f) (w 0x9d2007c13f001d 0x1c6370841b0902 0x1ce40cd85dd0d59 0x17c03086f30df2)))) (q (q (q (w 0x406368827081f7 0x4a007c0f3001d 0x1a40b24131881a 0x11bc62c40398072) (w 0x238a034c4ef06b6 0xeac05541738b06 0x2ae12680050e72 0x1d5c49c85a9129d)) (q (w 0x64406d8ae3092a 0x93400282a50156 0x5a2055c1c5001e 0xce20b4c21d032e) (w 0xb405d8be90392 0x1410e89d30476 0x704128402d849a 0x8243a3876a8177))) (q (q (w 0x3146f18d9282f3 0x60e10888ec82ff 0x23e44e8804f10d1 0x166c2cb819311fa) (w 0x3d607a8860832f 0x253a0d3c3db145d 0x296c4b38b0f0eae 0x16b425c816303c2)) (q (w 0x31439b815f04ca 0x55c120415f8cd6 0x7445841578fd6 0x336c0328240803b) (w 0x158c522856480cb 0x3d607a88c282c7 0x55e2e880bb02ad 0x24ac0fe860102c5))))) (q (q (q (q (w 0x296a052c621014a 0x9945e5818d148e 0x6b609188668353 0x6b408c812310c9) (w 0xaec11d861d14fa 0x6b60f5823a8233 0x1874310819102c5 0x1c45c41af8ba2)) (q (w 0x1c42c41b191de 0x1c46141b5908e 0x60448741bd9216 0x6341328a5b12ea) (w 0x165c0c588ca8303 0x636348887c8317 0x71e439800710c1 0x72645a800711a9))) (q (q (w 0xe9a0e5c2271091 0x23f20edc21d17ca 0x234a0f0c8bb000e 0x6e442b41e591f6) (w 0x79e18488708373 0x54615c81510359 0x25a20f5c67109ed 0x264a0f6c887038a)) (q (w 0x33a0bec2ab02fa 0x100447040cf89ba 0x19c45a441ef918e 0x182410483fd131e) (w 0x1d3c3a185bb0c0e 0x5640c241f38e6a 0x1d5c1da894e830b 0x176457181690c12)))) (q (q (q (w 0x7de07680c882d3 0x31547198199110d 0x8ea0ccc21d018a 0x84a0fcc21f054a) (w 0x7e439f873d1742 0x7f6062813b0126 0x2ac071815d1449 0x3147198969110e)) (q (w 0x19c13140ab843a 0x2c5c0b680890c42 0x1bca033c0030002 0x17c629811f013e) (w 0x183c10485e7026e 0x3141db83bb0762 0x263c68b84f7031e 0x1cd43a1873f0f22))) (q (q (w 0x22606281f90e72 0x314c0c7c0410211 0x152c11e41ff818a 0x188411985548407) (w 0x1dc30781250406 0x183a03bc4070412 0x21404382210406 0x4dc02f811f0de6)) (q (w 0x125c1a680770bce 0x1aac6198493091a 0x19c044838d0ce2 0x1cfc3be87610e72) (w 0x1d0c39e86fb0e22 0x296c06281f90e6a 0x40a033c0c503f2 0x3d445a4077831e)))))) (q (q (w 0x2ac2eb8066810f 0x47a044c1fd030a 0x110c37984cf013e 0x153c02f808518a6) (w 0x82430385e7026e 0x1d5c1eb8e33047a 0x1aa4356861d0c36 0x1d0c52d83930712)) (w 0x1cfc39a87390f06 0x2fc06703f2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1491011),(3,17114521721),(5,139102516093015),(6,1013416031312355440),(7,983093),(8,9335052419175995318471),(9,14631420108),(10,15101255893),(11,139103322218702),(12,144296839109091883343244339028757599059972),(13,9335088452919339302966),(14,1013426472713093184),(15,76776087785532471915626588),(16,17114497145),(17,74958049958629515341766721),(18,2147663877),(20,34156065550753897650855991),(21,11145132064356276853437671543218280344612998840324),(22,2576145826152975159098152583602222),(23,37936842579973),(25,314473646348532921974772826128),(26,309517050045161398259471777796),(27,7821991513130640351287),(28,1196169),(29,123709823836305),(30,16107044928),(33,3800484189479333322759),(34,4764893191),(35,1139534415212847264),(36,15033303136),(38,55531914272813),(39,139103321989175),(40,1144053408674095230),(41,309519165886913839768780783660),(42,1581108),(43,68725986836545),(44,132506252402881),(45,571987392802971655),(46,348491518001465400756475900810715731574837),(47,778600532898904403342439274670285810539556203878173474836),(49,653662868075206117324170010630),(50,2150183031686821655809175540891652),(52,4685936918815998140438),(53,314474553079791145835634901057),(54,58280895062101),(55,1187977),(56,1085491219550183584),(57,549493036313665555),(58,572025879065714767),(59,2147647495),(60,572019281995808830),(61,309517049787064624259074138116),(63,35738087759892),(64,4686031507602916499503),(65,1139534415078260870),(67,963838496421363776),(68,1416266118938284405367457094339834747963162668),(69,26939511439377),(70,1499188),(71,1974503),(72,8191327264457341182017),(73,7584096333),(74,144295842370696156140246871918623695454214),(76,34156065577775495415078967),(77,279807698249605411214385856528),(78,122407318287173209737445380),(81,391843405895991315),(82,94295812869173341181522512172439132346908618984357908),(83,712789),(84,9335043411426850299957),(85,21104009731682881465786943722884620341),(86,8322211925),(87,18777576767992760172817794803836575788),(88,9076770979996205965462),(89,4362526773),(90,138551418126390),(91,2576175538527417607283763155845175),(93,62129789444141),(94,8265006082884008149047),(95,122106193817080500637327413),(96,50583239565331),(100,29140413759493),(101,46732801024005),(103,139103053717710),(104,69826169716801),(105,1144053407936053374),(106,117107988783156),(107,117107988668468),(108,35738289020960),(109,572008833413980207),(112,84024144933895957916082194),(114,314474552821496182661750202385),(116,8120885333),(117,56630687752199),(119,1148557009375387700),(121,249),(122,1013427572224737344),(124,8486470664931112648758),(125,172881056756101831427892342781067359559689),(126,1013409977488539702),(128,1148541614333370528),(133,688374454119849186072822095878),(134,119861197504711),(135,12013690932),(136,59380405968901),(137,1139480532833984567),(139,508942495712141344),(140,58033051536483466598588436),(142,1148550411231920341),(144,9408979020803647176756),(145,54981420392501),(147,1148557008301686995),(148,14362214486),(149,2555860940669245102572236379209772),(150,508967236401487889),(151,571992890830938144),(152,119860794851473),(153,140202833780929),(158,9408979022453854183644),(159,241),(162,1139516820878729328),(164,229),(165,16912449648),(168,68723033874452),(169,917604),(170,1581168),(171,4685981958108524945428),(172,231),(173,122609976590540),(174,21441953300487),(175,172884213875445636268268489089514780139564),(176,2150190459327278751542655389589525),(177,272378848977474111988048445484),(178,9798992004),(180,172882219891450332566027941927820127019055),(181,486444291670253573),(183,1315079681447600132),(184,1315106069726666756),(185,139654150996068),(186,77379554494590914934702240),(187,122609976574048),(188,12064458881523320717328),(189,314474553042879642188718202902),(190,571992890495377453),(191,46733808017441),(192,21104030011616605038719950842166099988),(193,1035945570361876582),(194,835684),(195,463925193283657781),(196,58278545989685),(197,1008876143908839511),(198,123153825849411),(200,38387970114800438842490927),(201,7181353014),(202,4362510381),(203,1144038008732606550),(204,32040260898976013889216558),(205,14905541226988472623148),(206,139102651064503),(207,1153061708514320556),(209,138546787131445),(211,2150173131189781296627064743936020),(212,21104030014092485154211226634772979732),(213,572019281995890735),(214,563009331076177940),(215,172884047884222774166489608268828190859308),(216,1035897191648772182),(217,2576138398512739563921089086472236),(218,819724409534857270),(219,4686036006802416959543),(220,963870384137904182),(221,69825900978223),(222,1134976383652405334),(223,68177841807427),(225,68177841971287),(227,864760405808562240),(228,1008875593884500054),(229,123158255108150),(230,38388006967725949421264902),(231,15101280465),(232,46733271146501),(233,1148541615004549206),(234,572015433302417463),(236,32038969482772916761436166),(237,17614360195767043808338083796194877444),(240,69277353599062),(241,105561505751093),(242,1008874494372872279),(243,7896071222853985009728),(244,138551418126388),(245,105785695243270312113651790),(246,30240126902292),(247,8412584592953274302560),(248,1153045213960839328),(249,11602052046342259695265780619876122724508476227628),(250,33853944789819433645621292),(251,688320655740280225601050165253),(252,3959857172),(253,18611342099260499994968268333807779889),(254,314470926044037332176283746348),(255,3557031943),(256,572025876515356719),(262,1842008535035191302),(263,508963389520404559),(268,56631627087879),(269,495452590437032015),(275,1581239),(276,463924641380343855),(277,21104029996748629407316374589932945428),(278,1139533865389334624),(282,131949919002691),(290,3557064723),(291,16443416628),(293,314474553079809161883411824695),(295,16912310364),(297,30830043577577798159638532),(299,16643981414),(300,65289927034751441219412030),(303,4362584124),(304,563017030140936269),(306,68723436593172),(307,572025879065534511),(308,572013784035155975),(309,999917878962077843),(311,1153045214564884640),(312,1153061707440627872),(316,1787959292192882708),(322,4685981958111478079526),(324,56631157776391),(327,864796144500572213),(329,9335047914476721348704),(332,240186362662729247654087491604),(333,8389402677),(355,1013430876867526816),(357,38388006967750141965844546),(359,77078356169944826303676468),(370,47833453936695),(372,4686036006805168758850),(380,68727664648261),(382,1148557009375043636),(388,9335016377178527531072),(392,279806487847978711745428635654),(395,123154966773793),(396,563017027993190445),(398,3800484178484686872608),(401,1139536064412590180),(404,46733606740021),(408,508963389251969103),(413,252566065176379990021716885508),(419,382851053470777349),(422,1459212463857246212),(426,118211795263540),(436,172882219891467661308025227170367893020711),(437,1468220762757849094),(442,38085074311363111413989420),(443,631425893006363295082123821108),(445,47832446869511),(461,15053020595190753755202),(466,4685981958111478079510),(469,32040297616812779986280454),(473,563017031214809165),(492,15301804132),(509,4685936913316762279958),(517,38388006967750141831585858),(524,30240126795781),(527,9408979020254428274903),(540,74357940935342691024519315),(542,1148557008301678808),(547,572019281996005446),(563,138552828133500),(565,999917878962077846),(568,140202229817479),(611,2535563671855448907461402672087084),(624,6308945939),(628,562985691509088288),(637,463926291318824992),(674,15436906723),(693,572013781216280623),(695,572010485164728385),(698,572019281995980887),(706,1080932088410931287),(719,56631426015279),(732,869294794445946934),(734,14905478176593689370656),(752,2292174755704676234238833056997408),(758,477434892520013879),(760,16107003984),(795,1148557009375371469),(831,69827377766487),(832,963875881762865213),(861,123709488226454),(887,572019281593229374),(888,1769950938648330244),(890,414377898519330836),(891,1751958533056086060),(892,1823994134176776196),(893,3318039),(896,2435051291319650533380),(897,32038969451239472898416646),(898,62128917159968),(901,3350793),(903,14647012066189341933572),(907,25994340335139282386731012),(909,3350807),(913,3219749),(914,3252517),(916,1139547059529613432),(918,8389058613),(921,16107003952),(922,1769972931565568044),(924,1783483730447679532),(926,1819512527466643500),(927,1842030525603495980),(936,572002786771132454),(943,3318085),(947,3252551),(948,3318087),(952,14610298737421724516418),(953,3318111),(965,62126769553425),(967,21103644621062941758269227314788532230),(971,508967237811183693),(976,69827377741871),(983,68727060791341),(993,2679109),(995,292764215503224854),(1007,262463238002880242658658484246),(1022,631425893449098665299034153170),(1043,307042076661112988414421516332),(1057,2150098844208105591415719610859524),(1077,69827377619015),(1083,35737685065760),(1091,32989040254996),(1159,69827377741886),(1160,572019281996046430),(1161,572019281996062765),(1162,572010483352567863),(1163,69825297276990),(1165,46733271162933),(1169,47832447057940),(1172,563012082741321796),(1180,572019282331172911),(1186,1134995625105686592),(1187,60480052568134),(1191,262472306053458114634320543810),(1192,572017630178107414),(1201,12885737536),(1204,30240126828564),(1208,1099002018432434381),(1210,69827377872958),(1212,122060287959175),(1215,15033368672),(1217,9408979022453115945148),(1223,262470492037476332793191841836),(1227,14227628085),(1230,572019281996005438),(1234,571992890495336480),(1236,69825498669118),(1237,572025875844210733),(1242,69826572509251),(1243,572019281996062790),(1248,69827377725500),(1252,8389304385),(1256,572024230267854903),(1261,47832446959624),(1263,69827377856604),(1268,8855464076159572877366),(1270,571992890495352854),(1272,12027772588649064611918),(1277,97311141642272),(1278,46732935602212),(1279,563009331411722260),(1280,563009333223923732),(1282,463924641380319239),(1284,6510256196),(1285,46732801359908),(1286,572010484829003831),(1294,314470926043897720038213550102),(1298,30240126844950),(1305,563000534983155732),(1312,563017031214342189),(1314,32039153918684608174850087),(1316,16913473660),(1317,8389140528),(1320,88255274419400942658158596),(1324,572024230469492830),(1332,60480052568102),(1334,314470321470415540720478142508),(1336,572019281996062758),(1346,16912449638),(1351,56631627399206),(1352,18777495616066588343973959022728495108),(1353,571992890495377430),(1356,1135007166018068534),(1358,1135033556780195901),(1359,572024230469156911),(1362,382843355748802580),(1364,1787965339640979460),(1365,123314603042287727034376258),(1370,55531042119757),(1371,47832917008403),(1372,4161200147),(1374,69825498669088),(1376,68726255394893),(1381,1139531666433941652),(1391,222655533981702),(1393,69822679752751),(1403,16912310332),(1408,8389484636),(1413,508963389318815791),(1416,623995532539951399431013286036),(1419,454892702778163205),(1420,3689713644246086500356),(1422,277330608654923736974124138512),(1423,127008492937429),(1433,56631425687559),(1435,59380540940324),(1438,463924644199129120),(1441,59380540940356),(1442,55531578957860),(1447,8523702366),(1455,572024229395554336),(1460,127008023158934),(1489,119688342092277903713206338),(1490,68726725025851),(1498,486444291670548557),(1509,572025879736934462),(1517,454899300049461268),(1520,12885819456),(1521,572004985794388021),(1524,17614360195764928077450771906454241284),(1525,56631426162767),(1528,55531511914501),(1532,53332622876737),(1536,572025879736934494),(1537,4686036006804967432240),(1560,9445818456959444770976),(1563,47834259308599),(1564,5839020087),(1565,5704802357),(1567,118761685901447),(1570,4362256404),(1577,3557031958),(1578,6509994006),(1588,10847149439983603335174),(1600,30830043577577798159613956),(1604,35737685082132),(1606,7248584771),(1618,132504036884544),(1622,8389140542),(1637,139102651064525),(1642,572017629976780822),(1644,2576128491667288936085707345477676),(1649,262463237744553761983627837444),(1655,32038674285319895036256262),(1656,572019280922140734),(1657,262474421489161483201370275844),(1660,572013781216305199),(1665,100062404050998),(1667,8389304373),(1669,47832917008437),(1674,1157564208629153856),(1675,279807395833728110513388732462),(1678,46732801130504),(1681,60480052453383),(1686,1319609671501783044),(1700,14905446628856175190060),(1701,1842018981268070406),(1712,1315079681447600149),(1724,69827377856572),(1726,4686036006804967137335),(1728,69826370822199),(1748,88255274473445787856699396),(1764,20605326116852563957543899932555493420),(1802,459414994439020564),(1803,292763115857379348),(1814,69825095983126),(1819,1139531116745236676),(1823,53332152868884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720664 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x17a033c01d1145 0x7f40558089018a 0x1c3c5d14085830a 0x36c170805b162e) (w 0x1014096405b843a 0x187438580628113 0x18e3778a9f0736 0x2aac385871b0215)) (q (w 0x7fc03181df0c1a 0x4ec62a8abd0212 0x17643cb805b0112 0x3e2031c0c500b7) (w 0x153c2218067163e 0x139c04383d70c0e 0x16a45da8606813f 0x8f404f894e8157))) (q (q (w 0x5a405580c5030a 0x186430d86710d5a 0x18c0c880810c3a 0x3c0c280850bb2) (w 0x2160ac81b080c7 0x14446a409f801e 0x1460de8087000e 0x2ae08484190e01)) (q (w 0x22da031c063013d 0x7da04fc8e3000e 0x62403140db8006 0x3040188b1880c7) (w 0x28240ff86f50a5e 0x33409d806d097e 0x219c02c88c881f3 0x47e09f803c8217)))) (q (q (q (w 0x1424618406380c6 0x18e0c48062824b 0x4b645f80071209 0x289468e80c904a5) (w 0x11cc45480dd00e6 0x108435384e7163e 0x8741b886610c4a 0x23940c988bb03c2)) (q (w 0x166c0d285970b32 0x2212031c00f00c6 0x13c00d416982b2 0x31409d82988037) (w 0x110c2648d2c830b 0x91405080c102e2 0x42402080cb0e2e 0x18a020c0cd0206))) (q (q (w 0x5640c1406382d2 0x3c03184590143 0x6740c288a680c7 0x5a4433801b1192) (w 0x65422c884d11da 0x18c0ac80c503da 0x4c200dc00f0142 0x2ec0fe4063882a)) (q (w 0x15ac2e88d81005a 0x1754044402d843a 0x37c20c87010e72 0x7e40f6810904f2) (w 0x31462a813b03fe 0x5e2044c24d000a 0x17c439989f1080a 0x6840d285970b32))))) (q (q (q (q (w 0x2862fe8089072a 0x38c06f841919c5 0x315409d81f903da 0x15ac1268005018a) (w 0x8a40cc40bb843a 0x1405d81730a86 0x1f0c4f840bb849a 0x2cdc5a1816d069a)) (q (w 0xe3c2cb859911b2 0x160c05d8595072a 0x3c00380a1007a 0x372449c40a18876) (w 0x7f40d581bb00b6 0x4ec3828abd02ae 0x2ee0c9805b818a 0x4c608f801b0142))) (q (q (w 0x1442d89b50289 0x4c6007801b0262 0x2a406e80b1019d 0x199423b842f18aa) (w 0x28409881b50153 0x2aa050c00f0036 0x281406684050a4a 0x2d3c45485f100e6)) (q (w 0x17f4016859b0b32 0x28408f821d132e 0x17b445940738036 0x265c003807303c2) (w 0x2ea039c00f0142 0x28408f801b132e 0x3e445940ab80e6 0x28403981930156)))) (q (q (q (w 0x4a2039c00f000e 0x211a044c8bb0112 0x218400d8089044e 0x89c0dc407380e6) (w 0xc2401080d30226 0x1cc22c80ad0016 0x70c0c94073801e 0xc6c14f81da8113)) (q (w 0x34416d8a9302fa 0x12050c24d000a 0x2cc04481890152 0x622054c00f00e6) (w 0x22405480ab932e 0x2a6039800f0166 0x51c50684190141 0x2c43c81888143))) (q (q (w 0x2a403980ab001e 0x6c00780a10112 0x70c45d408980e6 0x2ae00781890143) (w 0x2aa058c02101a5 0x224058800b10f2 0x1ce039800f0152 0x38dc031831718a5)) (q (w 0xe40b28357070e 0x25e423580dd01e2 0x332c23b81770022 0x3045f44011802a) (w 0x9e40bf811b005e 0x7e439c891b043a 0x8740f6856b019a 0x44033802f819a)))))) (q (q (q (q (q (w 0x2040d386ac8073 0x104534894719de 0x12dc26481c514da 0x88412280c10476) (w 0x1dc62981f90e2e 0x3c06681090196 0x20fc02388488083 0x7cc1d8809a808f)) (q (w 0x18e06685d102ae 0x51468a812510c5 0x209a023c047007a 0x18643388beb0762) (w 0x6ec0c881ab1272 0x3c066815700c6 0x153c0ee893880c7 0x282c0318a6900be))) (q (q (w 0x11c2e88157035e 0x10409a817f026e 0x3340fc803908b2 0xe6007801100ce) (w 0x3340228043151d 0x10e0cb88ca8083 0xe634f84590072 0x21c074800b0039)) (q (w 0x30ec0334047845a 0x3c02380110072 0xe602881c68023 0x3c02384590022) (w 0x3ec07080fe8023 0xcc0b186fb0d4a 0x8840d781bb0336 0x21dc18d861d0c42)))) (q (q (q (w 0x2cc0ca8c8903f2 0x34406282ad0272 0x186410d4033801e 0x3444e881b30d5a) (w 0x176c1b5405185b6 0x188402fc16318d2 0xc00080ed0192 0x1cac39e87690df6)) (q (w 0xe068807f0e6a 0x114599815d0acd 0x188411086f900c7 0x1bdc39080031b52) (w 0xe03f80d10e7a 0x18c38b87010209 0x904310822102ce 0x385c15581430476))) (q (q (w 0x1da402f40038006 0x17e39a872b0e7a 0x1cc00884590065 0x1d9c3c440338036) (w 0x158c1ed89f109ee 0x1aa435686190ce2 0x245a031c5dd05ba 0x1dcc221842509ee)) (q (w 0x14439e80310bb6 0xb6c0be89fd0032 0xca4066806301a2 0x1fc5ed805e8033) (w 0x62400840518a86 0x14202fc00f0142 0x6403180030082 0xcc02f4003819a))))) (q (q (q (q (w 0x21d200cc01b00e6 0x21f4019c879002a 0x10600781bf1876 0x22ca00cc0730032) (w 0x14600388d5002a 0x25c4319828f00b9 0x73c29b81d30c6e 0x260c21e86c303ae)) (q (w 0xa4c24088c5027a 0x2c4116800b0c92 0x62202ec00f00a2 0x3c05681e10082) (w 0x1574008830d00ba 0x4600d80730032 0x23e444c805b0295 0x66008801b08b2))) (q (q (w 0x19cc2cf81571489 0x26742238911012a 0xcc42ba802d14b2 0x226401e8285074a) (w 0x13bc270826911f2 0x4400c88c3027e 0x23e444c81890036 0x28c38040198022)) (q (w 0x3ac08a8137004e 0x25a4443892313b6 0x230c44c80b5018a 0xb643888d3002a) (w 0x120413781f102e9 0x22640c4802c8083 0x6400d88b111f2 0xbc05a402d8022)))) (q (q (q (w 0xc43888f91132 0xb405688f91132 0xe008801b0032 0x6f40628e3f0169) (w 0x440018871001e 0x9c200cc0110346 0x8443886d1128a 0x640c488d3001e)) (q (w 0xc48588f91132 0x14640ad40038022 0x6614d80028023 0x22ca00dc2650455) (w 0x1cb40af402d8042 0x16e0a78040805f 0xb445a81331189 0x5a4017405180a2))) (q (q (w 0xc007808502a2 0x42c45c402f8032 0x64017803d011e 0x1760ac88c8805f) (w 0xdaa017c0c5005d 0x1da412a856910d6 0xd405f80010192 0x5c201ac21d0ad6)) (q (w 0x8f4391871b01b6 0xdac31087650ed6 0x6c43580450b3e 0x2f2c0a880350352) (w 0x26d42e882cb0b4e 0x71c68380508037 0x6e08f800f0036 0x6a01ac1cb10c5))))))) (q (q (q (q (q (q (w 0xbc0018019018a 0x169c1138d028037 0x385408c82bb035a 0x21142dc826e805f) (w 0x3a4652800d0dc2 0x6043d084e7006a 0xbc01e800f1c2a 0x342dc8070808b)) (q (w 0x3a40168ca5001b 0xbc01e804500ba 0xc062800f1c2a 0xaa017c01b0032) (w 0x33e44d582df0192 0x30e468580e7030e 0x2942015c66b043a 0x167c22f86210192))) (q (q (w 0x1c94106873f0352 0x169c3b8839b039a 0x8d416583b31a46 0x15d42e88c011482) (w 0x1d433585fd1796 0x2192015c11f0056 0x5244f48045844e 0x17f415d81ad0b4e)) (q (w 0x47443940518e5a 0x28cc2568035001a 0x3c05382bb005a 0xac3968051007a) (w 0xc00d802f018a 0xfdc2f8400d8032 0x280425682c70037 0x5402c88a9019a)))) (q (q (q (w 0x21a40a785951176 0x139c00d85388057 0x1b845808b4f095a 0x1204080804111fa) (w 0x53c01580e91152 0x3c00688691196 0x462006c0190006 0x1aa00dc30d018a)) (q (w 0x17f418681e3046a 0x544052823a8057 0x78c15789ff00fe 0xac062802f861a) (w 0x224200dc0b30036 0x78c0c48885011e 0xc006801b061a 0x13cc14488428057))) (q (q (w 0x246344035872e 0x1cac01a898f19e6 0x7d4310822102da 0x54411d82410e6a) (w 0x99c18681e300fe 0x35e41de807517c6 0x6c06282af1382 0xcd41c8812a8013)) (q (w 0x1fc0a881890246 0xd618681e3018a 0xd2020c87d0311 0x3400d802b0012) (w 0x80403240098006 0x27fc55282410a9e 0x246c0e881510326 0x64c0c4401b855e))))) (q (q (q (q (w 0x6c01982af110e 0xc00680c50012 0x6c46580408037 0xba00dc00d0032) (w 0x22fc0ac81b1110e 0xc00682af027e 0x640e48015018a 0x26004801b001e)) (q (w 0x240108d071165 0xe00d8003001e 0x146461f826b02c9 0x13540678357021a) (w 0x10bc23b8acb08a6 0x56445c40098c92 0x3e09f8852801b 0x664ce845f00f1))) (q (q (w 0x2200dc0170075 0x226404c40099996 0x37412c402b91f2 0xbe2e882db12a2) (w 0x9340028069016d 0x1402b403381ce 0x2e41bd8a90806b 0x38fc0618107049e)) (q (w 0x1a0c09d84c50126 0x106073824d000a 0x93400285d10495 0x147c0c5803280a3) (w 0x16606885ec8067 0x35202ac00300a9 0xc06b405d8006 0x18e001810e80bf)))) (q (q (q (w 0x91a032c00302dd 0xc16740698006 0x1c600182fc80d7 0xd52039c00301dd) (w 0xc09040758006 0x1e600181e880ef 0x14a03fc00306ed 0xc04640538006)) (q (w 0xe0018d608103 0x1eea043c7510885 0x37410386bb0036 0x31c09c8103063e) (w 0xb6c01788ed114e 0x352c1a3401b88f6 0x13dc3c387910de2 0x19c42b183db129e))) (q (q (w 0x267407186190c36 0x174466a86a91572 0x23652489068113 0x23e23380f30e51) (w 0x2342016c02d115d 0xec3e040938392 0x1aec37c801700c2 0x37c07185bd0212)) (q (w 0x31c622813901ba 0x5e0f08039037a 0x23a01cc05510dd 0x59201dc4670162) (w 0x23e03a847712f2 0x23a04ac0d103a9 0x24665805d0022 0x82c03081088013)))))) (q (q (q (q (q (w 0x38c554874103b2 0xa843ef87390dee 0xc6c57180d10382 0x215a008c2db134a) (w 0x15e002800900ae 0x444224061812a 0x1860a3800500c2 0x51c0308011108d)) (q (w 0x234a030cbe1000a 0xc6c15a88a30012 0x22d4431813905b6 0x592030c0611092) (w 0x18202ec05d00be 0xbc54e405f8102 0x11dc0048b690636 0xbe02b814705b6))) (q (q (w 0x3dc078807502c9 0x2112017c05f005e 0xbe01788a903aa 0xbc42388bb03a9) (w 0x2465688d2805f 0x212445188b505b6 0xba4438402f805e 0x52443488650012)) (q (w 0x14017885f10c2 0x7ea017c08100be 0x14bc18f84f1156a 0x50448a82a117f2) (w 0x237416d89a9097e 0xbc0688005027e 0x3e024800f0292 0x1402c806d1095)))) (q (q (q (w 0x21a02bc14901a2 0xa8437c83ab0696 0xc6c46380c70b7a 0x364071814905b6) (w 0x4e416d8117143a 0x212416d8ab9000a 0x15c42482db0112 0x1401780d1001e)) (q (w 0x3c05e883e801f 0x154040802f000a 0xbe0ac884c801f 0x2b422c8a0d03cd) (w 0x166506886e80af 0x3c02c803300ad 0x15e04088548067 0x116402cc0810371))) (q (q (w 0xce007803300ae 0x14b407284b11639 0x6340c58b5f0ade 0x3c277814704c2) (w 0x3cc0198be10cd6 0x21bc00588708067 0x17e0dc885480af 0xca030c5851201)) (q (w 0x2834007403382aa 0xa2036c00f00ae 0x14036885f1152 0x3c0568033049a) (w 0x237c19188e08053 0x20402f40338292 0xa600784590052 0x3cc014867f001d))))) (q (q (q (q (w 0x7944bf402980aa 0x122007c029001e 0x21f417440498052 0x231c00780491196) (w 0x42007c1490052 0x5403340118272 0x17404140298a3e 0xf444880108093)) (q (w 0x2044294011827e 0x4609f801100cf 0x39c16d83fb02f5 0x15a036c1530022) (w 0x147c00e804700f2 0x19a00ec0e908b2 0x4fc008806100da 0x46079813f007a))) (q (q (w 0x4400a81590035 0x524425801b801e 0xd8c2848090807b 0x3f423d8011136e) (w 0xf400d802f001e 0x131c0ac801e8037 0x175c18c81b70546 0xdc4ba85970bb2)) (q (w 0x17f4007869f002a 0xb6c3358683000a 0x6c0a480111afa 0x64c174884a803f) (w 0x7c0a480050022 0x25a00dc0810036 0x12403e813913f6 0x3200fc14d083a)))) (q (q (q (w 0x1bc00f88a10112 0x147c461878b0f6e 0x22ec43c8011001e 0x422006c2db0036) (w 0x1940138003062a 0x2b045a287210c1e 0xa8c159898f0dee 0x35e424685d90bae)) (q (w 0x21e4487897513be 0x342d382db1176 0x52400d88b70022 0x361ea80ae8007) (w 0x20400d8003108d 0x7bc027884a8007 0x52428f88e110ca 0x1aa41ed81ea8037))) (q (q (w 0x1744007851f133a 0x584045401f8022 0x1cd43a182090052 0x9c006860c804f) (w 0x2c2c4db85d101ea 0x6c00889130a86 0x7c12a800f0006 0x2c2c6c0873d0ee6)) (q (w 0x147c02189130a86 0x6c53489b70d3e 0x442e8800f0006 0x6e02a883e801b) (w 0x360018005001a 0x19200fc00312c5 0x2a12013c6f70e42 0x3c006801f009e)))))))) (q (q (q (q (q (q (w 0x3604080030036 0x174443288690815 0xc02a81490022 0x235a00dc00d000a) (w 0x52400d801f82b2 0x4447282e88053 0x6c014800502b2 0xc022401b801a)) (q (w 0xba2001c1490036 0x3400185a7191a 0x6c12681930022 0x254416d80188007) (w 0x7400885d10006 0x1643338003001e 0x42006c00308b2 0x5aa00cc00319e2))) (q (q (w 0x88c1d58c811a2e 0x97402585d90c42 0xb94716895113da 0x340e181bf01ce) (w 0xcc0088019156e 0xb6c333800308b2 0x199c001800f003a 0x36001845900b2)) (q (w 0x9c31080010f1d 0x336417c8b450aa2 0xa8c15985970bb2 0x277c6bc8975121e) (w 0x35f433580030b4e 0x7c16d800d0022 0x52400680111afa 0x27a454c8d788003)))) (q (q (q (w 0x442fe80050002 0x2040a4800d0d06 0x2364028801e8003 0x52400680030022) (w 0x3200cc1491096 0x21a2006c01105d2 0x400c800d00aa 0xf64000c081000a)) (q (w 0x764081400d8292 0x3400285431616 0x4409c80e711ea 0xc42a8049007e) (w 0x23ac097800f0002 0x3cc42a813902b2 0x35f4008400f8002 0x215416d8cac8033))) (q (q (w 0x4007801b811a 0x6454e825e803b 0x66000808d05b6 0x300c4db83691795) (w 0x64427884d14e2 0x3c046801d0afe 0x3400080030022 0x1164394801a801b)) (q (w 0x3cc00680010006 0x20407980010072 0x4fc04c88dc8003 0x236446f884b013e) (w 0xe0008149000a 0x33c009851500ed 0x18dc3608071033e 0x4242ff8110801b))))) (q (q (q (q (w 0x2b7c37c852f13e2 0x16f406f84b30ed2 0x78418887050bc2 0x51c59e821909f6) (w 0x2314006812d0a86 0x6d40008009045a 0x1fa007c001000a 0x3c28784d90902)) (q (w 0x5240de8009118a 0xac0a540098002 0x2422c805f0016 0x17b404940098006) (w 0x447e8859000a 0x4fc00b89048017 0xec002800b0a3e 0x8442c802d015a))) (q (q (w 0x241a004c0010012 0x2448488c100d6 0x2fc404e400b8002 0x12fc2de8c4501c6) (w 0xb442a88f5018e 0x157420f8093028e 0xc00580731202 0x244608909120e)) (q (w 0x34484400b8002 0x3600084590e52 0x51c2de8adf1c7d 0x18447a800501d6) (w 0x2442a8907001a 0x49c3fe400f8016 0x3c46884d90902 0x11643948909001a)))) (q (q (q (w 0x52400489070016 0x2e01a80098002 0x14c1db80310699 0x4b42d38929166e) (w 0x1346a4875f027e 0x4e4525825f063a 0xc3421d80150d02 0x3600081e10a86)) (q (w 0x2400689c90059 0x2c0e481b50006 0x18c21c400b8002 0x1740b284511622) (w 0x1d4217847100d2 0x1974341801508ee 0x3600089091182 0xb409f80231201))) (q (q (w 0x242ae8545001a 0x2e0a480010016 0xc74274804d0e05 0x4e45258c4515ee) (w 0x3ac3418543056a 0x27a2006c00501ce 0x1341ba8ba5027e 0x4e45258cad063a)) (q (w 0x150c006884f1532 0x2c00180090d06 0xe04081490002 0x30da004c001010a) (w 0x320412d86230676 0x1f1c01280b906f6 0x39c09c8c45020e 0x24001802f000a)))))) (q (q (q (w 0x140018256800b 0x21ca001c0f30102 0x16000800300aa 0x2182004c003023d) (w 0x15c00180070082 0xb40018861107e 0x400280070012 0xc01c400b80aa)) (q (w 0x1ebc029400b8016 0x3425c807a801b 0x24a45858b370062 0x258c2d38543041e) (w 0x524001886910ca 0xc430883f00ae 0x140038009005a 0xb2003c0550002))) (q (w 0x2c46886d100b6 0x1c002800310de 0xe2000c0810002 0x14000843b0042) (w 0xf30006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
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
  intro h12 h14 h20 h28 h44 h58 h59 h64 h79 h92 h100 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4017 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1196,Z2026,Z2863⟩,⟨⟨(R u79 Z335 79),Z4087,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1447,(R u100 Z2260 100),Z3155⟩,⟨⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z4162,(R (R (R u12 Z587 12) u44 44) u140 140),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,(R u79 Z1595 79),Z2411,Z3351⟩,⟨Z954,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z2683 100) 116),Z3746⟩⟩,⟨⟨⟨Z35,Z4034,Z35,Z35⟩,(R u57 Z1245 57),Z2064,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z421 1),Z4114,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u14 Z1503 14),(R u101 Z2311 101),Z3226⟩,⟨(R (R u14 Z694 14) u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2437,Z3488⟩,⟨(R u21 Z1048 21),(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101),Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4051,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2945 121)⟩,⟨⟨Z469,Z4130,Z469,Z469⟩,Z1527,Z2343,Z3292⟩,⟨(R u14 Z793 14),(R u101 (R u65 Z1704 65) 101),Z2487,Z3545⟩,⟨(R u21 Z1078 21),(R u101 Z1933 101),Z2794,Z3917⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4069,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1393,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨⟨(R u12 Z516 12),Z4146,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1571,(R Z2377 u78 78),Z3310⟩,⟨(R u85 (R u65 Z873 65) 85),Z1758,Z2613,Z3641⟩,⟨(R u21 Z1133 21),(R u37 Z1972 37),Z2829,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4021 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1203 u20 20),(R Z2034 u36 36),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z369,Z4091,Z369,Z369⟩,(R u21 Z1458 21),(R Z2272 u76 76),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z4166,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,(R u79 Z1599 79),(R u79 Z2415 79),Z3357⟩,⟨Z971,(R u37 Z1873 37),(R u116 (R u100 Z2689 100) 116),Z3753⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4039,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1265 121),(R u57 Z2076 57),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u14 Z1510 14),(R u101 Z2322 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z751 79),(R u92 Z1649 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3496⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),Z2765,Z3899⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1331,Z2152,(R u121 Z2978 121)⟩,⟨⟨(R u12 Z473 12),Z4134,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1539,(R u14 Z2347 14),Z3296⟩,⟨Z797,Z1731,Z2547,Z3559⟩,⟨(R u21 Z1083 21),(R u101 Z1937 101),Z2799,Z3984⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4073,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u92 Z1425 92),Z2217,Z3105⟩,⟨⟨Z528,Z4150,Z528,Z528⟩,(R Z1578 u15 15),Z2383,Z3315⟩,⟨Z901,Z1785,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3649⟩,⟨(R u21 Z1143 21),(R u101 Z1986 101),Z2839,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4026 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1217,Z2046,(R u116 Z2886 116)⟩,⟨⟨Z401,Z4095,Z401,Z401⟩,(R u85 Z1478 85),(R u37 Z2284 37),Z3199⟩,⟨(R u79 Z660 79),Z1609,Z2420,Z3378⟩,⟨Z981,(R u37 Z1878 37),(R u116 Z2695 116),Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1288,(R u121 Z2096 121),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z449 65),Z4122,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u14 Z1514 14),Z2332,Z3245⟩,⟨(R u79 Z774 79),Z1659,Z2472,Z3505⟩,⟨(R u85 Z1065 85),(R u37 Z1906 37),Z2769,Z3904⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1353,Z2166,(R u121 Z2982 121)⟩,⟨⟨(R u14 Z478 14),Z4138,(R u14 Z478 14),(R u14 Z478 14)⟩,(R Z1550 u78 78),Z2356,Z3300⟩,⟨Z823,(R u100 Z1749 100),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3610⟩,⟨(R u85 Z1108 85),Z1957,Z2811,Z3988⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4077,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u92 Z1433 92),Z2221,(R u57 Z3117 57)⟩,⟨⟨(R u79 Z551 79),Z4154,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1583,Z2390,Z3319⟩,⟨(R Z906 u20 20),(R u100 Z1799 100),Z2639,Z3665⟩,⟨(R u85 Z1166 85),(R u101 Z1998 101),Z2850,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4030 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1228,Z2052,(R u57 Z2923 57)⟩,⟨⟨Z405,Z4099,Z405,Z405⟩,(R u85 Z1493 85),(R Z2299 u173 173),Z3208⟩,⟨(R u14 Z683 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2426 79),Z3428⟩,⟨(R u116 (R u92 Z1024 92) 116),(R u37 Z1885 37),(R u37 (R u21 Z2719 21) 37),Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4047,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4126,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,Z1518,(R u14 Z2339 14),Z3261⟩,⟨(R u14 (R u12 Z789 12) 14),(R u37 (R u1 Z1678 1) 37),Z2483,Z3521⟩,⟨(R u85 Z1073 85),(R u37 Z1911 37),Z2777,Z3909⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2170,(R u121 Z3029 121)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4142,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1558,Z2367,Z3305⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1754 100),(R u116 Z2579 116),Z3632⟩,⟨(R u85 Z1112 85),(R u37 Z1961 37),Z2815,Z3992⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4083,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u92 (R Z1443 u76 76) 92),Z2252,(R u121 Z3137 121)⟩,⟨⟨(R u79 Z557 79),Z4158,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u79 Z1587 79),(R Z2405 u15 15),Z3325⟩,⟨Z929,Z1810,(R u116 Z2677 116),Z3689⟩,⟨Z1182,Z2019,Z2855,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4018 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1197,Z2027,Z2869⟩,⟨⟨Z336,Z4088,Z336,Z336⟩,(R u21 Z1449 21),Z2261,Z3158⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z4163,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,(R u79 Z1596 79),(R u79 Z2412 79),Z3352⟩,⟨Z956,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z2685 100) 116),Z3749⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4035,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1248 57),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨(R Z429 u137 137),Z4115,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1504,(R u101 Z2316 101),Z3227⟩,⟨(R (R u14 Z695 14) u142 142),(R u92 Z1638 92),Z2439,Z3489⟩,⟨(R u21 Z1050 21),(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101),Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4052,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1317 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2973 121)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4131,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,Z1530,(R u14 Z2344 14),Z3293⟩,⟨(R u12 Z794 12),Z1712,(R u57 Z2490 57),Z3546⟩,⟨(R u21 Z1080 21),(R u101 Z1934 101),Z2795,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4070,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u92 Z1421 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨⟨(R u12 Z520 12),Z4147,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1574 u15 15),(R Z2379 u78 78),Z3311⟩,⟨(R u85 (R u65 Z875 65) 85),Z1765,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3642⟩,⟨(R u21 Z1140 21),(R u37 Z1974 37),Z2830,Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4023 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1205 u20 20),(R u100 Z2042 100),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z370,Z4092,Z370,Z370⟩,(R u21 Z1461 21),Z2276,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z618,Z4167,Z618,Z618⟩,Z1601,Z2416,Z3359⟩,⟨Z972,(R u37 Z1874 37),(R u116 (R u100 Z2690 100) 116),Z3754⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4040,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1271 121),(R u57 Z2080 57),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z441 65),Z4119,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1511,Z2325,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z756 79),(R u92 Z1650 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3500⟩,⟨(R u85 Z1060 85),(R u101 Z1901 101),Z2766,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4057,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1339,Z2161,(R u121 Z2979 121)⟩,⟨⟨(R u12 Z474 12),Z4135,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1541,(R u14 Z2348 14),Z3297⟩,⟨(R u79 Z811 79),Z1732,Z2548,Z3560⟩,⟨(R u21 Z1085 21),(R u101 Z1939 101),Z2802,Z3985⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4074,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u92 Z1427 92),Z2218,(R u57 Z3106 57)⟩,⟨⟨Z532,Z4151,Z532,Z532⟩,(R Z1579 u15 15),Z2385,Z3316⟩,⟨Z902,(R Z1787 u36 36),(R (R Z2620 u59 59) u179 179),Z3651⟩,⟨(R u21 Z1144 21),(R u101 Z1987 101),Z2840,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4027 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1222,(R u100 Z2048 100),(R u116 Z2890 116)⟩,⟨⟨Z402,Z4096,Z402,Z402⟩,(R u85 Z1481 85),(R u37 Z2287 37),Z3205⟩,⟨(R (R Z669 u69 69) u78 78),Z1614,(R u79 Z2421 79),Z3380⟩,⟨Z982,(R u37 Z1879 37),Z2700,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1293,(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z450 65),Z4123,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1515,(R u14 Z2333 14),Z3258⟩,⟨(R u79 Z775 79),(R u37 (R u1 Z1666 1) 37),Z2473,Z3506⟩,⟨(R u85 Z1066 85),(R u37 Z1907 37),Z2770,Z3905⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4061,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1355,Z2167,Z2998⟩,⟨⟨Z479,Z4139,Z479,Z479⟩,Z1553,Z2358,Z3302⟩,⟨Z830,(R u100 Z1751 100),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3611⟩,⟨(R u85 Z1109 85),Z1958,Z2812,Z3989⟩⟩,⟨⟨⟨Z247,Z4078,Z247,Z247⟩,(R u92 Z1435 92),Z2222,(R u57 Z3118 57)⟩,⟨⟨Z554,Z4155,Z554,Z554⟩,Z1584,Z2394,Z3321⟩,⟨Z923,(R u100 Z1800 100),Z2646,Z3666⟩,⟨(R u85 Z1168 85),(R u101 Z2000 101),Z2851,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4031 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1235,(R u100 Z2054 100),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z408 1),Z4100,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1496,(R u101 Z2304 101),Z3209⟩,⟨(R u14 Z687 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2427 79),Z3430⟩,⟨(R u116 (R u92 Z1033 92) 116),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4048,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2117,(R u121 Z2941 121)⟩,⟨⟨(R u12 Z462 12),Z4127,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u14 Z1519 14),Z2340,Z3262⟩,⟨(R u14 (R u12 Z790 12) 14),(R u101 (R u65 Z1692 65) 101),Z2484,Z3522⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1912 37),Z2778,Z3911⟩⟩,⟨⟨⟨Z139,Z4065,Z139,Z139⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2181,(R u121 Z3036 121)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4143,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1560,Z2369,Z3306⟩,⟨(R u21 (R u1 Z849 1) 21),Z1755,Z2592,Z3633⟩,⟨Z1129,(R u37 Z1969 37),Z2823,Z3995⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u15 15),Z4084,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u92 (R Z1444 u76 76) 92),(R u100 Z2254 100),(R u121 Z3138 121)⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,Z1588,(R Z2406 u15 15),Z3326⟩,⟨Z930,Z1811,(R u116 (R u100 Z2679 100) 116),Z3690⟩,⟨Z1190,Z2020,Z2858,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4019 u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1198,Z2031,Z2875⟩,⟨⟨Z365,Z4089,Z365,Z365⟩,(R u21 Z1452 21),(R u100 Z2263 100),Z3168⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4164,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,Z1597,Z2413,Z3353⟩,⟨(R Z957 u20 20),(R u116 (R u100 Z1861 100) 116),(R u116 Z2686 116),Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4036,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1251 57),(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z434 65),Z4116,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u14 Z1506 14),(R u101 Z2317 101),Z3231⟩,⟨(R (R u14 Z696 14) u142 142),(R u92 Z1639 92),Z2444,Z3491⟩,⟨(R u21 Z1052 21),(R u101 Z1894 101),Z2753,Z3872⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4054,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1325 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2975 121)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4132,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,Z1533,(R u14 Z2345 14),Z3294⟩,⟨(R u12 Z795 12),Z1729,Z2537,Z3547⟩,⟨(R u21 Z1081 21),(R u101 Z1935 101),Z2796,(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z173,Z4071,Z173,Z173⟩,(R u92 Z1422 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨⟨(R u12 Z521 12),Z4148,(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1576 u15 15),(R Z2380 u78 78),Z3312⟩,⟨Z883,Z1782,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3644⟩,⟨(R u21 Z1141 21),(R Z1983 u167 167),Z2837,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4024 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1214,(R u100 Z2044 100),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z372,Z4093,Z372,Z372⟩,(R u21 Z1462 21),(R u37 Z2278 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z644 u5 5) u15 15),Z1606,(R u79 Z2417 79),Z3372⟩,⟨Z979,(R u37 Z1875 37),(R u116 (R u100 Z2692 100) 116),Z3755⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4041,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1277 121),Z2086,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z443 65),Z4120,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u14 Z1512 14),Z2329,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z757 79),(R u92 Z1651 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3501⟩,⟨(R u85 Z1061 85),(R u101 (R Z1904 u69 69) 101),Z2767,Z3901⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4058,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1341,Z2164,(R u121 Z2980 121)⟩,⟨⟨(R u12 Z475 12),Z4136,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1544,(R u14 Z2349 14),Z3298⟩,⟨(R u79 Z812 79),(R Z1734 u36 36),Z2551,Z3602⟩,⟨(R u85 Z1105 85),(R u101 Z1940 101),Z2803,Z3986⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4075,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u92 Z1429 92),Z2219,(R u57 Z3111 57)⟩,⟨⟨(R Z538 u15 15),Z4152,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1580,Z2387,Z3317⟩,⟨Z903,(R Z1788 u36 36),(R u116 Z2626 116),Z3661⟩,⟨(R Z1154 u151 151),(R u101 Z1995 101),Z2841,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4028 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1223,(R u100 Z2050 100),(R u116 Z2891 116)⟩,⟨⟨Z403,Z4097,Z403,Z403⟩,(R u85 Z1487 85),(R u37 Z2290 37),Z3206⟩,⟨(R u14 Z674 14),Z1620,(R u79 Z2424 79),Z3388⟩,⟨Z983,(R u37 Z1880 37),(R u37 (R u21 Z2710 21) 37),Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1296,(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,(R u14 Z1516 14),Z2335,Z3259⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),Z2475,Z3517⟩,⟨(R u85 Z1068 85),(R u37 Z1908 37),Z2771,Z3907⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1358,Z2168,(R u121 Z3026 121)⟩,⟨⟨Z495,Z4140,Z495,Z495⟩,Z1554,Z2361,Z3303⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1752 100),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3612⟩,⟨(R u85 Z1110 85),(R u37 Z1959 37),Z2813,Z3990⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4081,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u92 Z1438 92),Z2250,Z3129⟩,⟨⟨(R u79 Z555 79),Z4156,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u79 Z1585 79),Z2399,Z3322⟩,⟨Z924,(R u100 Z1801 100),(R u116 Z2674 116),Z3668⟩,⟨(R u85 Z1170 85),Z2009,Z2852,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4032 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1239 57),(R u100 Z2055 100),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z414 1),Z4101,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1500,(R u101 Z2307 101),Z3210⟩,⟨(R (R u14 Z692 14) u142 142),(R (R Z1630 u64 64) u160 160),(R u79 Z2428 79),Z3445⟩,⟨(R u21 Z1044 21),(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101),Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4049,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2135,(R u121 Z2942 121)⟩,⟨⟨(R u12 Z463 12),Z4128,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u14 Z1520 14),Z2341,Z3263⟩,⟨(R u14 Z791 14),(R u101 (R u65 Z1698 65) 101),Z2485,Z3524⟩,⟨Z1076,(R u37 Z1913 37),Z2790,Z3913⟩⟩,⟨⟨⟨Z141,Z4066,Z141,Z141⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2185,(R u121 Z3037 121)⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,Z1562,Z2372,Z3307⟩,⟨(R u85 (R u65 Z862 65) 85),Z1756,Z2594,Z3635⟩,⟨(R u21 Z1130 21),(R u37 Z1970 37),Z2824,Z3996⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4085,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u92 (R Z1445 u76 76) 92),Z2255,(R u121 Z3143 121)⟩,⟨⟨(R u12 Z566 12),Z4160,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u79 Z1589 79),(R Z2408 u15 15),Z3327⟩,⟨Z936,Z1817,(R u116 Z2680 116),Z3696⟩,⟨Z1191,Z2021,Z2859,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4020 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1202,(R Z2033 u36 36),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z366,Z4090,Z366,Z366⟩,(R u21 Z1456 21),(R u100 Z2266 100),Z3178⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z4165,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,(R u79 Z1598 79),Z2414,Z3355⟩,⟨(R Z959 u20 20),(R u100 Z1866 100),(R u116 (R u100 Z2687 100) 116),Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4037,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1256,(R u57 Z2074 57),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z437 65),Z4117,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1507,(R u101 Z2320 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R u14 Z697 14) u142 142),(R u92 Z1644 92),Z2450,Z3495⟩,⟨(R u21 Z1057 21),(R u101 Z1895 101),Z2764,Z3898⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1326 92),Z2148,(R u121 Z2977 121)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4133,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,Z1537,Z2346,Z3295⟩,⟨(R u12 Z796 12),Z1730,Z2541,Z3551⟩,⟨(R u21 Z1082 21),(R u101 Z1936 101),Z2797,Z3983⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4072,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u92 Z1424 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3052⟩,⟨⟨(R u12 Z522 12),Z4149,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1577 u15 15),Z2382,Z3313⟩,⟨Z900,Z1784,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3645⟩,⟨(R u21 Z1142 21),(R u101 Z1985 101),Z2838,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4025 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1216,Z2045,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z373,Z4094,Z373,Z373⟩,(R u85 Z1475 85),(R u37 Z2281 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z657 79),Z1608,(R u79 Z2418 79),Z3375⟩,⟨Z980,(R u37 Z1876 37),(R u116 (R u100 Z2693 100) 116),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1282,(R u121 Z2093 121),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z446 65),Z4121,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1513,Z2330,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z773 79),Z1656,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3503⟩,⟨(R u85 Z1064 85),Z1905,Z2768,Z3902⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4059,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1352,Z2165,(R u121 Z2981 121)⟩,⟨⟨(R u14 Z476 14),Z4137,(R u14 Z476 14),(R u14 Z476 14)⟩,(R Z1547 u78 78),Z2350,Z3299⟩,⟨(R u79 Z813 79),(R Z1735 u36 36),Z2560,Z3608⟩,⟨(R u85 Z1106 85),(R u101 Z1941 101),Z2806,Z3987⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4076,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u92 Z1431 92),Z2220,(R u57 Z3112 57)⟩,⟨⟨(R u79 Z550 79),Z4153,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u79 Z1582 79),Z2388,Z3318⟩,⟨(R Z904 u20 20),(R u100 Z1796 100),Z2632,Z3663⟩,⟨(R u85 Z1159 85),(R u101 Z1996 101),Z2849,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4029 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1226,Z2051,Z2909⟩,⟨⟨Z404,Z4098,Z404,Z404⟩,(R u85 Z1490 85),(R u37 Z2291 37),Z3207⟩,⟨(R u14 Z681 14),(R (R Z1627 u28 28) u160 160),Z2425,Z3427⟩,⟨Z985,(R u37 Z1882 37),(R u37 (R u21 Z2716 21) 37),Z3817⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4046,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1305,(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R u14 Z1517 14),(R u14 Z2336 14),Z3260⟩,⟨(R u14 (R u12 Z788 12) 14),(R u37 (R u1 Z1677 1) 37),Z2482,Z3519⟩,⟨(R u85 Z1069 85),(R u37 Z1910 37),Z2776,Z3908⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2169,(R u121 Z3028 121)⟩,⟨⟨Z505,Z4141,Z505,Z505⟩,Z1557,Z2366,Z3304⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1753 100),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3613⟩,⟨(R u85 Z1111 85),(R u37 Z1960 37),Z2814,Z3991⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4082,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 (R Z1441 u76 76) 92),(R u100 Z2251 100),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z556 79),Z4157,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1586,(R Z2404 u15 15),Z3323⟩,⟨Z927,Z1809,(R u116 (R u100 Z2676 100) 116),Z3670⟩,⟨(R u85 Z1171 85),Z2011,Z2854,Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4033 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1242 57),(R u100 Z2056 100),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z417 1),Z4102,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1501,(R u101 Z2310 101),Z3211⟩,⟨(R (R u14 Z693 14) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2435,Z3447⟩,⟨(R u21 Z1046 21),(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101),Z3854⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,(R (R Z1313 u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨(R u14 Z465 14),Z4129,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1522,(R u14 Z2342 14),Z3291⟩,⟨(R u14 Z792 14),(R u101 (R u65 Z1703 65) 101),Z2486,Z3525⟩,⟨(R u21 Z1077 21),(R u101 Z1932 101),Z2793,Z3915⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4068,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1384,Z2188,(R u121 Z3038 121)⟩,⟨⟨(R u12 Z515 12),Z4145,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1566,Z2376,Z3309⟩,⟨(R u85 (R u65 Z868 65) 85),Z1757,Z2610,Z3639⟩,⟨(R u21 Z1131 21),(R u37 Z1971 37),Z2826,Z3997⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4086,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 (R Z1446 u76 76) 92),(R u100 Z2257 100),(R u121 Z3144 121)⟩,⟨⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z4161,(R (R (R u12 Z586 12) u28 28) u140 140),(R (R (R u12 Z586 12) u28 28) u140 140)⟩,Z1592,Z2409,Z3328⟩,⟨Z953,(R u100 Z1846 100),(R u116 (R u100 Z2681 100) 116),Z3703⟩,⟨Z1192,Z2025,Z2862,Z4016⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
