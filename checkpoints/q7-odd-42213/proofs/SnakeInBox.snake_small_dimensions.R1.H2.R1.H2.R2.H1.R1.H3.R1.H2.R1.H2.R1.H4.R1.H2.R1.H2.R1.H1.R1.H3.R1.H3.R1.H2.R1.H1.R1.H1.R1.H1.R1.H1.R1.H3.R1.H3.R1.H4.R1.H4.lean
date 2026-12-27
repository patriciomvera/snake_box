import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2596745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047224446) (lf 57349) (lf 57349)) (lf 1387141674136125460) (lf 136354475966664) (lf 141304358969569)) (node (lf 112710479093893) (lf 1564735) (lf 15906709669) (lf 3359031)) (node (lf 1368227) (lf 7896134315035445444742) (lf 16980484301) (lf 3285391)) (node (lf 1925307) (lf 16040845519) (lf 17114783975) (lf 16912711804))) (node (node (node (lf 2483101701) (lf 16912449603) (lf 2483101701) (lf 2483101701)) (lf 170428463464486) (lf 1567303803656110156) (lf 3350935)) (node (lf 12013707411) (lf 106115557171377) (lf 13208337187768711561254) (lf 3227975)) (node (lf 12148056197) (lf 8560226109437932765320) (lf 140203773255855) (lf 3473785)) (node (lf 15906218149) (lf 1728595) (lf 8389615675) (lf 1835171))) (node (node (node (lf 4764803079) (lf 14227955796) (lf 4764803079) (lf 4764803079)) (lf 8254890043) (lf 139103053717661) (lf 3473689)) (node (lf 117110136283283) (lf 1630403) (lf 66527500754985) (lf 3211601)) (node (lf 783718705347707014) (lf 6241755205) (lf 811059) (lf 3506559)) (node (lf 12819226791) (lf 51132995510293) (lf 1711436586065690716) (lf 117659019165736))) (node (node (node (lf 4899020805) (lf 16913268860) (lf 4899020805) (lf 4899020805)) (lf 106115557187765) (lf 140202833862863) (lf 3522857)) (node (lf 103914386137229) (lf 47834058006599) (lf 136904835670185) (lf 3277149)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 1859763) (lf 16912613500)) (node (lf 106114751766673) (lf 14430036119) (lf 1720444884832075870) (lf 12080472116)))) (node (node (node (node (lf 1106053) (lf 14228676692) (lf 1106053) (lf 1106053)) (lf 101716973740181) (lf 8255152219) (lf 141304224751809)) (node (lf 918828892453707908) (lf 516143) (lf 1099008067021586596) (lf 3506487)) (node (lf 29140078370853) (lf 40136939708425) (lf 1135037413930401964) (lf 3441009)) (node (lf 4094042157) (lf 5436465225) (lf 25233924200) (lf 12080930868))) (node (node (node (lf 4630814725) (lf 116561655005256) (lf 4630814725) (lf 4630814725)) (lf 170428463464486) (lf 123709890977949) (lf 3514795)) (node (lf 14161240211) (lf 869299194305118384) (lf 131407143297191) (lf 3424585)) (node (lf 56628003282983) (lf 1794253) (lf 7449976881) (lf 3219847)) (node (lf 3288719399) (lf 6107619411) (lf 17114833147) (lf 1925283))) (node (node (node (lf 11208302727) (lf 139652204838996) (lf 11208302727) (lf 11208302727)) (lf 12685107355) (lf 1826911) (lf 3227941)) (node (lf 117110136283269) (lf 46734412161093) (lf 7047028777) (lf 3391829)) (node (lf 57727112241189) (lf 14027432133) (lf 2056437) (lf 11275468840)) (node (lf 16040583343) (lf 1531274456545656852) (lf 139105067180253) (lf 15771959336))) (node (node (node (lf 92918464454791) (lf 136354877866086) (lf 92918464454791) (lf 92918464454791)) (lf 139100906021045) (lf 1144036915530088654) (lf 3260715)) (node (lf 990895282651873428) (lf 47833655336967) (lf 909419) (lf 3195235)) (node (lf 8560118009301034107016) (lf 7449731143) (lf 2040053) (lf 12080873524)) (node (lf 3959857203) (lf 16711868629) (lf 141304358887615) (lf 139650057355316)))) (node (node (node (node (lf 1204359) (lf 1835203) (lf 1204359) (lf 1204359)) (lf 134702591025301) (lf 14832853147) (lf 3162371)) (node (lf 792713258540826760) (lf 140200686117051) (lf 1099008067021340836) (lf 3277117)) (node (lf 10773132750418740527108) (lf 12101532526851584983048) (lf 7449927727) (lf 3359091)) (node (lf 7315365933) (lf 114912858284177) (lf 25233924200) (lf 1597603))) (node (node (node (lf 10000375941) (lf 13422649416) (lf 10000375941) (lf 10000375941)) (lf 136902151184553) (lf 123709890928845) (lf 3227913)) (node (lf 46732801122323) (lf 1153027620231119024) (lf 9076843046387410583718) (lf 3162443)) (node (lf 3154436103) (lf 1925327) (lf 1657385143260479536) (lf 3416479)) (node (lf 3154436111) (lf 14295916691) (lf 17114816699) (lf 17046683683))) (node (node (node (lf 13355835527) (lf 15772336214) (lf 13355835527) (lf 13355835527)) (lf 16845856923) (lf 69825364418639) (lf 3162407)) (node (lf 10134634630) (lf 11953868503918561476612) (lf 15638257865) (lf 3359063)) (node (lf 10920940892388331913224) (lf 14832738501) (lf 2056439) (lf 13422952520)) (node (lf 3288719401) (lf 1761367) (lf 9445872513900345131196) (lf 12886376500))) (node (node (node (lf 110510650499205) (lf 16644923512) (lf 110510650499205) (lf 110510650499205)) (lf 139101174472885) (lf 15101305041) (lf 3457327)) (node (lf 778267) (lf 98531217785703672605851654) (lf 1958123) (lf 3359079)) (node (lf 1433773) (lf 100949364644900102929432590) (lf 16980549845) (lf 13423050824)) (node (lf 12550840499) (lf 15101239497) (lf 9445881521099734106302) (lf 14228652116)))) (node (node (node (node (lf 1597587) (lf 1597547) (lf 1597587) (lf 1597587)) (lf 9002839869819446395028) (lf 9224371956933029675162) (lf 3252619)) (node (lf 936845489248239752) (lf 106115691421881) (lf 56631493189671) (lf 3178821)) (node (lf 12148088997) (lf 15638012103) (lf 110621361574202983892762670) (lf 3375481)) (node (lf 11879686285) (lf 123709085556881) (lf 9445854497302812360888) (lf 14228414548))) (node (node (node (lf 13221666949) (lf 139651399532616) (lf 13221666949) (lf 13221666949)) (lf 136352328261800) (lf 123709890863261) (lf 3522835)) (node (lf 46732801122309) (lf 581699) (lf 8121032807) (lf 3293515)) (node (lf 96218610196615) (lf 1679437) (lf 1007715) (lf 3383707)) (node (lf 91277957943850287122137102) (lf 8043744303020015894674) (lf 68727732019293) (lf 11274838056))) (node (node (node (lf 2751537159) (lf 15436873830) (lf 2751537159) (lf 2751537159)) (lf 68723570810925) (lf 123710025195735) (lf 3326247)) (node (lf 120407060603027) (lf 14295867589) (lf 128108608430249) (lf 3490135)) (node (lf 101716705222821) (lf 14832738445) (lf 2056419) (lf 15436218470)) (node (lf 97318524493969) (lf 188022327492678) (lf 9445872510601273245884) (lf 116560312827956))) (node (node (node (lf 147339658756109) (lf 17047576702) (lf 147339658756109) (lf 147339658756109)) (lf 103915996946589) (lf 1859683) (lf 3424565)) (node (lf 319523) (lf 127007083520135) (lf 8389501005) (lf 3539303)) (node (lf 1433763) (lf 14027448463) (lf 16443416757) (lf 15436316774)) (node (lf 1482805) (lf 123159665344712) (lf 9408965512754617893054) (lf 1572971))))) (node (node (node (node (node (lf 155653) (lf 13422362691) (lf 155653) (lf 155653)) (lf 1387137825643986964) (lf 1794139) (lf 141304358969537)) (node (lf 112711552966797) (lf 516155) (lf 15637979301) (lf 3408183)) (node (lf 1466531) (lf 8486430125394151096454) (lf 16980484269) (lf 3342703)) (node (lf 1053944579064430754) (lf 14966972559) (lf 17114783959) (lf 17046929534))) (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (lf 20804255794) (lf 1567320846287716428) (lf 3391749)) (node (lf 14161191059) (lf 141300197728441) (lf 13208364209916567142438) (lf 3342663)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 1076488969238724782) (lf 3506553)) (node (lf 15906349229) (lf 5839167571) (lf 8523833435) (lf 15435874339))) (node (node (node (lf 4765048839) (lf 15772319828) (lf 4765048839) (lf 4765048839)) (lf 4228341811) (lf 139103053652125) (lf 3490073)) (node (lf 99516339626117) (lf 1728707) (lf 57731273269289) (lf 3244369)) (node (lf 1384489) (lf 7315497029) (lf 679987) (lf 3539327)) (node (lf 11745419407) (lf 1531274456545771588) (lf 1711436586065690684) (lf 15033761832))) (node (node (node (lf 40134925950981) (lf 17047486590) (lf 40134925950981) (lf 40134925950981)) (lf 106115557187741) (lf 140202699612375) (lf 3162411)) (node (lf 121506572181645) (lf 56630151028807) (lf 1117020816129196200) (lf 3342685)) (node (lf 8560118009301034123428) (lf 6376005711) (lf 1728691) (lf 17046831230)) (node (lf 106114751733905) (lf 9076798001593970114710) (lf 1720444884832075838) (lf 15772057652)))) (node (node (node (node (lf 1204357) (lf 14362001475) (lf 1204357) (lf 1204357)) (lf 99517816152213) (lf 6376087635) (lf 141304224555201)) (node (lf 96216999387271) (lf 8523341871) (lf 1062977070576468132) (lf 3522871)) (node (lf 29139809902597) (lf 44535120453641) (lf 1957999) (lf 3457393)) (node (lf 7315267629) (lf 5436448841) (lf 25233924200) (lf 1572899))) (node (node (node (lf 78582687194285503361908741) (lf 117661166649416) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106115288703145) (lf 139103053766869) (lf 3547567)) (node (lf 1220629) (lf 9445602264933595545776) (lf 9076870068535266394310) (lf 3457353)) (node (lf 2751782919) (lf 1925325) (lf 7449747505) (lf 3342715)) (node (lf 4228259887) (lf 5839151123) (lf 16980599003) (lf 16643981347))) (node (node (node (lf 13355786375) (lf 15034138710) (lf 13355786375) (lf 13355786375)) (lf 12819325107) (lf 69825364451415) (lf 3260709)) (node (lf 810733704834072708) (lf 46734143692805) (lf 66527500509225) (lf 3424597)) (node (lf 10920940892388331929636) (lf 14832771277) (lf 2007267) (lf 12080775220)) (node (lf 16040452239) (lf 117112149942421) (lf 141304224653533) (lf 136350717116456))) (node (node (node (lf 110510650499207) (lf 138553901154406) (lf 110510650499207) (lf 110510650499207)) (lf 139100906021021) (lf 15101321437) (lf 3309867)) (node (lf 990895282651873420) (lf 56629748359175) (lf 876643) (lf 3228003)) (node (lf 385069) (lf 5302181903) (lf 16712114389) (lf 1573020)) (node (lf 3557187603) (lf 15101255881) (lf 141304358756543) (lf 1572931)))) (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 6936804533563976614036) (lf 14967070875) (lf 3187075)) (node (lf 936828446616682632) (lf 140200686117039) (lf 1892455) (lf 3309885)) (node (lf 99517413531813) (lf 12101532530700077023240) (lf 8523735119) (lf 3391859)) (node (lf 90673421238059478307602444) (lf 123709085573265) (lf 17249018101) (lf 13422362659))) (node (node (node (lf 11074117765) (lf 15772221512) (lf 11074117765) (lf 11074117765)) (lf 105565532881064) (lf 139103322218709) (lf 3326221)) (node (lf 3556941829) (lf 1153027620096901296) (lf 9076870068535266164902) (lf 3195211)) (node (lf 6912598055) (lf 1794243) (lf 13577299093589848621104) (lf 3441021)) (node (lf 7449468967) (lf 14698602707) (lf 16846119099) (lf 17046986878))) (node (node (node (lf 11208417415) (lf 136353804124246) (lf 11208417415) (lf 11208417415)) (lf 9224227824150620029082) (lf 6376054863) (lf 3211559)) (node (lf 172041) (lf 13758963909) (lf 15638257833) (lf 3408215)) (node (lf 97318121824421) (lf 15906480325) (lf 2023651) (lf 14228258900)) (node (lf 3288703017) (lf 52232641470535) (lf 9445872513900345000124) (lf 12080144436))) (node (node (node (lf 110512261111941) (lf 16912449643) (lf 110512261111941) (lf 110512261111941)) (lf 106115557073053) (lf 17248821469) (lf 3178801)) (node (lf 778303) (lf 98531217821735768159698950) (lf 1925347) (lf 3424615)) (node (lf 1417379) (lf 14027448519) (lf 16980549813) (lf 14228357204)) (node (lf 12148170899) (lf 16711950549) (lf 9445881521099733975230) (lf 14362869846)))) (node (node (node (node (lf 873787397950718084) (lf 1925315) (lf 873787397950718084) (lf 873787397950718084)) (lf 9002857884217955877012) (lf 1810525) (lf 3260675)) (node (lf 1204243) (lf 106115691421873) (lf 61029808136231) (lf 3227973)) (node (lf 11342749829) (lf 14027399365) (lf 140203773452495) (lf 3408249)) (node (lf 15906250925) (lf 123709085524113) (lf 2056315) (lf 14362001443))) (node (node (node (lf 13221798021) (lf 117661971955796) (lf 13221798021) (lf 13221798021)) (lf 1531963) (lf 139103322218653) (lf 3277077)) (node (lf 10182981059645083369476) (lf 680003) (lf 7047274569) (lf 3342667)) (node (lf 127005338443943) (lf 5436448837) (lf 1007699) (lf 3408255)) (node (lf 11879702695) (lf 1744981) (lf 68727732019261) (lf 13087604776))) (node (node (node (lf 4899020807) (lf 1835115) (lf 4899020807) (lf 4899020807)) (lf 1423171021246464044) (lf 140202833862875) (lf 3375401)) (node (lf 120409073885339) (lf 14295801989) (lf 16712016073) (lf 3539287)) (node (lf 128104984289445) (lf 15906480269) (lf 2056403) (lf 1179755)) (node (lf 106114751783057) (lf 188022797295686) (lf 2089087) (lf 117659824472116))) (node (node (node (lf 86321394720901) (lf 138555109113976) (lf 86321394720901) (lf 86321394720901)) (lf 139100905971885) (lf 13060772241828601151522) (lf 3473717)) (node (lf 417827) (lf 127008023109831) (lf 8389500973) (lf 3228009)) (node (lf 1532079) (lf 14966972615) (lf 17114800375) (lf 1278059)) (node (lf 33538661834789) (lf 136354475983060) (lf 141304359002361) (lf 1925312))))) (node (node (node (node (node (lf 155655) (lf 13423370312) (lf 155655) (lf 155655)) (lf 1387141674136010772) (lf 6376104027) (lf 141304358772929)) (node (lf 774704907479523460) (lf 8523341883) (lf 15906414757) (lf 3424567)) (node (lf 1859747) (lf 1646665) (lf 15906480301) (lf 3375473)) (node (lf 1417261) (lf 16040714383) (lf 16577781975) (lf 11275624488))) (node (node (node (lf 2483200005) (lf 17046683715) (lf 2483200005) (lf 2483200005)) (lf 20804157478) (lf 123709890978005) (lf 3449251)) (node (lf 10403111059) (lf 141300197728433) (lf 128108608413863) (lf 3375433)) (node (lf 1368103) (lf 1695949) (lf 1144045712696787118) (lf 3539321)) (node (lf 15906218125) (lf 6107603027) (lf 8523833403) (lf 15436374118))) (node (node (node (lf 9597689991) (lf 136353669906516) (lf 9597689991) (lf 9597689991)) (lf 4228341787) (lf 9298167940976811344076) (lf 3522841)) (node (lf 117108525670533) (lf 1859779) (lf 8121032777) (lf 3342673)) (node (lf 26940786663461) (lf 5167947789) (lf 1666398938913718322) (lf 1278096)) (node (lf 16040452263) (lf 1531274456545771540) (lf 1711436586065559612) (lf 126455112319016))) (node (node (node (lf 4899282953) (lf 15435915366) (lf 4899282953) (lf 4899282953)) (lf 139101174472891) (lf 140202699579599) (lf 3195179)) (node (lf 846763051944411276) (lf 43435608825863) (lf 1925227) (lf 3318163)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 9224480056518695862450) (lf 1335452)) (node (lf 1466419) (lf 15101255893) (lf 1720444884831944766) (lf 136351522422836)))) (node (node (node (node (lf 1335429) (lf 14362894422) (lf 1335429) (lf 1335429)) (lf 103916265447589) (lf 104576584825608357357961242) (lf 141303956119745)) (node (lf 113809185431687) (lf 1040447) (lf 1099005867595432100) (lf 3178813)) (node (lf 10773132750418941878306) (lf 44535120437257) (lf 8523735143) (lf 3482023)) (node (lf 4094009381) (lf 1513254010252525640) (lf 3080313) (lf 1573027))) (node (node (node (lf 10000343173) (lf 15034024008) (lf 10000343173) (lf 10000343173)) (lf 136902151184565) (lf 121510733455517) (lf 3383707)) (node (lf 3556941843) (lf 1153027620231151800) (lf 9076870068535266394278) (lf 3490121)) (node (lf 6912548903) (lf 1695939) (lf 7315529777) (lf 3375485)) (node (lf 7449485359) (lf 14430150867) (lf 16980598971) (lf 16644333688))) (node (node (node (lf 10134610055) (lf 126458199326806) (lf 10134610055) (lf 10134610055)) (lf 12819325083) (lf 6376087639) (lf 3309861)) (node (lf 954848892909928580) (lf 46734412128261) (lf 13282196222757367775272) (lf 3490133)) (node (lf 10920940888539839889416) (lf 15906513101) (lf 2007251) (lf 1573008)) (node (lf 8781505959783715618958) (lf 14295802005) (lf 141304224653501) (lf 138549740404776))) (node (node (node (lf 110512261111943) (lf 139653412798566) (lf 110512261111943) (lf 110512261111943)) (lf 106115557138605) (lf 15101321425) (lf 3326251)) (node (lf 990895282651824268) (lf 56630687948871) (lf 1007723) (lf 3309923)) (node (lf 483373) (lf 7449862223) (lf 16712114357) (lf 1278019)) (node (lf 483379) (lf 16711950551) (lf 140203773386943) (lf 1597632)))) (node (node (node (node (lf 1597575) (lf 15436636262) (lf 1597575) (lf 1597575)) (lf 9002857885867424759972) (lf 14698569883) (lf 3195139)) (node (lf 936845489248256140) (lf 105565935583406) (lf 57731273482279) (lf 3350935)) (node (lf 11611218085) (lf 12101532530700077006856) (lf 8523735087) (lf 3506547)) (node (lf 11879686309) (lf 123709085556937) (lf 17249018089) (lf 13423108168))) (node (node (node (lf 13221601413) (lf 136352864600136) (lf 13221601413) (lf 13221601413)) (lf 136352328261812) (lf 123709890928797) (lf 3358995)) (node (lf 5704425477) (lf 1597507) (lf 9076870067985174806694) (lf 3244363)) (node (lf 6912532487) (lf 1925339) (lf 1657385142991847472) (lf 3539325)) (node (lf 4228243471) (lf 14430134419) (lf 9372081034554964132026) (lf 98967321215016))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 1548349) (lf 8523604055) (lf 3227943)) (node (lf 18790645768) (lf 14295834821) (lf 136904835915977) (lf 3424599)) (node (lf 101716168335525) (lf 13758931085) (lf 2023635) (lf 14362476630)) (node (lf 1369121227842879528) (lf 1540282755446358086) (lf 9445872513899808129212) (lf 13087703092))) (node (node (node (lf 110512261177481) (lf 16913358972) (lf 110512261177481) (lf 110512261177481)) (lf 139101174472877) (lf 17248821457) (lf 3375413)) (node (lf 6375858203) (lf 127007486189767) (lf 2056427) (lf 3457383)) (node (lf 1532077) (lf 14966989007) (lf 2007253) (lf 14362574934)) (node (lf 12550824083) (lf 16711852233) (lf 9445881521099197104318) (lf 1835200)))) (node (node (node (node (lf 1089541) (lf 16643981379) (lf 1089541) (lf 1089541)) (lf 9002857885867424645268) (lf 68725718605909) (lf 3293443)) (node (lf 10109185075051814354963) (lf 106115691389105) (lf 13208364209916567371846) (lf 3342661)) (node (lf 12148121765) (lf 15638012101) (lf 140203773452463) (lf 3424633)) (node (lf 12684992677) (lf 1008921229322191048) (lf 8523849851) (lf 14362632278))) (node (node (node (lf 1105927) (lf 15034122324) (lf 1105927) (lf 1105927)) (lf 4228358203) (lf 139103053717709) (lf 3375385)) (node (lf 99516339626131) (lf 811075) (lf 7047274537) (lf 3359055)) (node (lf 127004935774343) (lf 6241787981) (lf 1007667) (lf 3441023)) (node (lf 12819243183) (lf 51132995625029) (lf 68727731888189) (lf 109962437656616))) (node (node (node (lf 40134925950983) (lf 1925344) (lf 40134925950983) (lf 40134925950983)) (lf 1423205656064114740) (lf 123710025162959) (lf 3408169)) (node (lf 119859250946194) (lf 7822338331541218279556) (lf 16712016041) (lf 3391835)) (node (lf 128105521160357) (lf 8707854109071898083468) (lf 2056371) (lf 1925264)) (node (lf 106114751766697) (lf 14430134471) (lf 69827243532351) (lf 15033860148))) (node (node (node (lf 95118293082253) (lf 139654620758136) (lf 95118293082253) (lf 95118293082253)) (lf 139100905971869) (lf 1892579) (lf 3506485)) (node (lf 811043) (lf 127007486173319) (lf 7315497005) (lf 3342701)) (node (lf 1925295) (lf 16040714439) (lf 16712130791) (lf 1925276)) (node (lf 33538661720085) (lf 136353804878024) (lf 141304359002337) (lf 16644571256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716973740197) (lf 6241869907) (lf 141304224751841)) (node (lf 918828891648401540) (lf 8523341883) (lf 1099008067021586628) (lf 3473719)) (node (lf 1351717) (lf 44535120453701) (lf 139104127393965) (lf 3408241)) (node (lf 3288703013) (lf 1712209) (lf 2039929) (lf 12080021539))) (node (node (node (lf 4630683653) (lf 17047249022) (lf 4630683653) (lf 4630683653)) (lf 20804255782) (lf 139103322218715) (lf 3482023)) (node (lf 12013756563) (lf 141300197695665) (lf 127008828350631) (lf 3408201)) (node (lf 3154452519) (lf 1679555) (lf 7449976913) (lf 3187075)) (node (lf 1433647) (lf 5704933395) (lf 114248139091603012690067514) (lf 1335403))) (node (node (node (lf 10134560903) (lf 138552693194836) (lf 10134560903) (lf 10134560903)) (lf 12819341499) (lf 8265136760400524181660) (lf 3178789)) (node (lf 117110136348821) (lf 1613893) (lf 8121032745) (lf 3375445)) (node (lf 22542605918217) (lf 7315628109) (lf 2023669) (lf 1335440)) (node (lf 12819226767) (lf 1531270608053633044) (lf 1711436585126035516) (lf 11275165736))) (node (node (node (lf 9740205152082650513412) (lf 15772467302) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 103916399665309) (lf 1144037465621479630) (lf 3244331)) (node (lf 990878240020267148) (lf 56630687899719) (lf 893035) (lf 3514795)) (node (lf 8560118005452542083208) (lf 6375989319) (lf 16980582645) (lf 11275567144)) (node (lf 434227) (lf 14430150857) (lf 14093884496544365527102) (lf 138550545711156)))) (node (node (node (node (lf 1597573) (lf 1835075) (lf 1597573) (lf 1597573)) (lf 101716973625493) (lf 14967087323) (lf 1157564759124213952)) (node (lf 113261375774854) (lf 8523341871) (lf 1099008066618687652) (lf 3244349)) (node (lf 10773096719422698307588) (lf 12101532530700077023300) (lf 7449927759) (lf 3506545)) (node (lf 7315234853) (lf 123709085573321) (lf 25233924200) (lf 1335363))) (node (node (node (lf 13221568645) (lf 126457259802696) (lf 13221568645) (lf 13221568645)) (lf 136901614280873) (lf 139103053766813) (lf 3178761)) (node (lf 5704425491) (lf 1153027620231151792) (lf 8781695141208057757862) (lf 3539273)) (node (lf 56627600613383) (lf 1794255) (lf 1657385143260479568) (lf 3391869)) (node (lf 4228243495) (lf 14698586323) (lf 17114816731) (lf 16912769148))) (node (node (node (lf 11208351879) (lf 14362173526) (lf 11208351879) (lf 11208351879)) (lf 12550824091) (lf 8523604059) (lf 3326245)) (node (lf 954862087049461892) (lf 11953832472922519257092) (lf 16712016103) (lf 3539285)) (node (lf 10920940892388331929608) (lf 14027432077) (lf 2007219) (lf 1597584)) (node (lf 1450033) (lf 9003002017000365523092) (lf 9445872513900345131228) (lf 139649252048936))) (node (node (node (lf 92918464454789) (lf 16643981419) (lf 92918464454789) (lf 92918464454789)) (lf 106115557138589) (lf 17248821471) (lf 3391789)) (node (lf 516123) (lf 56630687883271) (lf 1941739) (lf 3342691)) (node (lf 10994736881380318609442) (lf 7449731087) (lf 2072821) (lf 1597596)) (node (lf 417811) (lf 16711868617) (lf 9445881521099734106334) (lf 13423345736)))) (node (node (node (node (lf 1335443) (lf 1925187) (lf 1335443) (lf 1335443)) (lf 9002857885867424759956) (lf 16846119067) (lf 3227907)) (node (lf 936845489248256136) (lf 139650796044462) (lf 57731273252903) (lf 3547567)) (node (lf 99517145063557) (lf 13490512069) (lf 69826438291503) (lf 3252619)) (node (lf 12685025453) (lf 114912724066449) (lf 17249018041) (lf 14227767331))) (node (node (node (lf 11074183301) (lf 138551887888456) (lf 11074183301) (lf 11074183301)) (lf 136351858458792) (lf 139103322218701) (lf 3490067)) (node (lf 5704687637) (lf 565315) (lf 1908841) (lf 3260747)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 1657384043480219696) (lf 3359103)) (node (lf 7449600047) (lf 14698569875) (lf 2072701) (lf 12886278184))) (node (node (node (lf 1122313) (lf 139652339056726) (lf 1122313) (lf 1122313)) (lf 68723570860085) (lf 8523604047) (lf 3309863)) (node (lf 3959644179) (lf 13490495621) (lf 136904835915945) (lf 3473751)) (node (lf 128104984289447) (lf 15906611405) (lf 2023603) (lf 1835152)) (node (lf 106114751783081) (lf 188022797295698) (lf 9335178535360133824700) (lf 109963242962996))) (node (node (node (lf 900812293645844612) (lf 17046683755) (lf 900812293645844612) (lf 900812293645844612)) (lf 139101174472861) (lf 1153045214564942032) (lf 3391797)) (node (lf 303139) (lf 127008023060679) (lf 1941613) (lf 3506535)) (node (lf 1925293) (lf 16040730831) (lf 2007221) (lf 1835164)) (node (lf 837768498751226002) (lf 16711950537) (lf 9445881518900173848766) (lf 15436611686)))) (node (node (node (node (lf 1409359877) (lf 16644595832) (lf 1409359877) (lf 1409359877)) (lf 4228276263) (lf 68725718556749) (lf 3326211)) (node (lf 10134659219) (lf 141300197744817) (lf 13208364209916567371814) (lf 3211591)) (node (lf 11611185285) (lf 13490495625) (lf 131407143362735) (lf 3449251)) (node (lf 11611185293) (lf 941365585509941392) (lf 8389615707) (lf 1835043))) (node (node (node (lf 2617319431) (lf 126458065109076) (lf 2617319431) (lf 2617319431)) (lf 4094124083) (lf 121510330736797) (lf 3408153)) (node (lf 117108525670547) (lf 1614019) (lf 66527500755017) (lf 3178833)) (node (lf 127005338427527) (lf 7315529805) (lf 811091) (lf 3473791)) (node (lf 16040468655) (lf 51132995624981) (lf 68726792364093) (lf 116559507521576))) (node (node (node (lf 2751537157) (lf 16644833400) (lf 2751537157) (lf 2751537157)) (lf 1423205656064114732) (lf 140202833862871) (lf 3457321)) (node (lf 86322065875085) (lf 1630279) (lf 15638012073) (lf 3178845)) (node (lf 128105521225897) (lf 1695823) (lf 1859795) (lf 16644178040)) (node (lf 97318390276241) (lf 14967038151) (lf 69826438225983) (lf 126455917625396))) (node (node (node (lf 112710479126669) (lf 139654889193596) (lf 112710479126669) (lf 112710479126669)) (lf 139100905906333) (lf 15906709701) (lf 3522869)) (node (lf 1351843) (lf 127008023044231) (lf 13429788191944845393964) (lf 3211631)) (node (lf 1532067) (lf 13893165199) (lf 16712130775) (lf 16644276344)) (node (lf 1387141674136125476) (lf 136354475983048) (lf 141304359002305) (lf 16913006716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf522d3c4ed0b4d 0x153c10e488185ce 0x30c08b82138426 0x220e2ce85e4843b) (w 0xe8c1eb4885851a 0x170429d83c2910f 0xa4414981829113 0x222e29d85e48523)) (q (w 0x1752446c355010d 0x8022eac5d90a92 0x223e0f385d9816e 0x1a94448c7390da1) (w 0x12842a082249127 0x18a437a8689112b 0xf6c36b86d90c4e 0x189e17384c3025a))) (q (q (w 0x18f444bc7390d01 0x1cba44dc2231133 0x152c248472f8e62 0x49c110448b8916) (w 0x199c087816f0516 0x185c30986190c8e 0x178a248c0070c22 0x46410d489d8a1a)) (q (w 0x17ba1e5c5630796 0x37244fc5550ab6 0x92607380ed0492 0x88a450c8910c79) (w 0x1a24451c5e50a7a 0x1b6431286290e7a 0x150c1eb48a58daa 0x22a60f38222914f)))) (q (q (q (w 0x15c4455c5a90b9d 0x22be1d183c4915b 0xf62458c7390e6d 0x22941eb48b38746) (w 0x1c1a45ac3a308aa 0x1c1e29785c10e5e 0x22ae2b385fb1155 0x22de30486070fe9)) (q (w 0x22dc430860d0ffd 0x1cdc39c87189173 0x174a45dc58d0e6f 0x1b1a45ec5a90bfe) (w 0x1ffa45fc6d10e72 0x2002460c6030bf6 0x230e460887f0c12 0x22f2462c5a90ba5))) (q (q (w 0xf1a463c2710ae6 0x1c442a248c9917e 0x1c7c33c47118c5a 0x233625c85349197) (w 0x21ec43e85ff0ff9 0x1c3436b48cf9186 0x225c33a48d18dea 0x235639886c891a7)) (q (w 0x235e3db84dd0ff9 0x23663db84df0fdd 0x178246dc2f70961 0x237e1ea88dd8a76) (w 0x2312470c5a90ba1 0x7740c148e38bfa 0x6d40d8822091cb 0x6d60f382028363))))) (q (q (q (q (w 0x239e2bd857f10ad 0x23a62b385711089 0x23ae2b985710fb1 0x1ae2476c1190429) (w 0x5bc191866b0dca 0x15cc2b387e491df 0x3040f9821691e3 0xdac1b788de91e7)) (q (w 0xdbe13885d286d7 0x9542e948df8ae6 0x188433648f58836 0x1cc438d466d82de) (w 0x23e62c688f78cee 0x15cc2e948fb836a 0x16b40c148fd84fa 0x24060ca818291ff))) (q (q (w 0x6a481c7310ced 0x19f240fc7ad103e 0xf1c10186cd0dce 0x241e37386cc920b) (w 0x24262bd85fb0b31 0x1c72485c22f0b31 0x235438d490d8e3e 0x24462c683c7121f)) (q (w 0x1ce437849138746 0x245e2d58418922b 0x5ba48cc543078d 0x10cc471466b8cd6) (w 0x10ec47e491b8ae2 0xedc06c8418923b 0x247e44583d681b3 0x1cca465c8cb0e65)))) (q (q (q (w 0x232c2e249218e3e 0x24961a684869247 0x1cc432e49278692 0xd4c284465d8cee) (w 0x24ae16a848c9253 0x1b522d9c5b30ac9 0xf5436ac73d0e3e 0x24be38f86a8925b)) (q (w 0x1a12498c5a90bdd 0x185a342c73d0e3e 0x1c33389338e2e 0x24de1638486926b) (w 0x1ac4309869905a1 0x68428449398646 0x5a249dc487091a 0x24f6284819b0342))) (q (q (w 0xf3a49fc27b0305 0x9a449f49418836 0x1c49986b4927f 0x1a0411249338646) (w 0x79c0ff462d8c5a 0x1b2439886a69287 0x251628084868d93 0x8824a3c5010911)) (q (w 0x47410a494983ce 0x9ac13f81829297 0x9fe08c848884d7 0x187a0e1c1c3011d) (w 0x66c494461f8c42 0x4642448169091a 0x4040a04621845e 0x1b624a6c0551253)))))) (q (q (q (q (q (w 0x2546344894f8dce 0x254e3098699059d 0x17024aac3230d62 0x14fc1e349578b3a) (w 0x256e2d5856492b3 0x1b2c31287330b81 0x15a42cc46cb878a 0x257e1ef85f692bb)) (q (w 0x8924b0c5b10305 0x79c1ed896392a2 0x259e27d85c292cb 0x19124b4c6e70d59) (w 0x15b448546458c56 0x171429d83c49217 0x18a439986cd12d7 0x223c33c867d0c4a))) (q (q (w 0x186430b80068c4b 0x18662b484868c2f 0x18a610185430789 0x19e60e081bb055d) (w 0x17022d9c3b30b65 0x18ac33046cd8686 0x1cce315868a8cc3 0x6d24b6c13b0305)) (q (w 0x150c112496f816e 0x18ae315867e92e3 0x5ba33fc93502dd 0x150411046678cce) (w 0xf1429d85c0926b 0x25d6032831092e7 0x60a35ac6b50645 0x99c0c1497784c2)))) (q (q (q (w 0x1c34385497984f2 0x25ee28284888e17 0x16c40aa83370306 0x7042f781410b5e) (w 0xb042cc895f07be 0x5562b480550202 0xf7e33b87310c7d 0x80a33bc9190405)) (q (w 0x1c34355497d816e 0x25fe05b87688d57 0x86a053c0a703ed 0x2dc06a498183ca) (w 0x261603287489307 0xf1a4c3c5030911 0x17924c4c48d058e 0x235431f498b8a7a))) (q (q (w 0x184c3088006931b 0x263e14682268c27 0x26461ec88910ce9 0x184232fc70d0cbd) (w 0xf62308c00712a6 0x258c1ec48a19142 0x25824c9c1e712a7 0x16a42f8496189ea)) (q (w 0x265e1408226932b 0x8921efc3df0405 0x25c41ec499983ce 0x267616d848c9337) (w 0xf3a4cfc07d0129 0xe724d0c2010156 0xe7604b8091069e 0x1a044d1c7390cb5))))) (q (q (q (q (w 0x22d614688b48d03 0x2696128824f0ac9 0x269e27d82590b85 0x8a44a8c95107b1) (w 0x25de13689769353 0x1fd24d5c1210431 0x212c4b287dd045a 0x11241bd830107ee)) (q (w 0x5040e0895f0bee 0xb0416f8101024a 0xe8c4c9495f80aa 0x1fcc3f887d112cb) (w 0x49416f87f507e6 0x26b646982009327 0x257c48582311325 0x264e254857d094a))) (q (q (w 0x5524d7c45f0fe9 0xbec4d785ef09ea 0x15f44af82311326 0x257425484a7094a) (w 0x21220aac4a50afa 0xfb41f9885712ca 0x8b440044a785be 0x129c3f4856d0b32)) (q (w 0x12940aa812510c6 0xd4c24441558afa 0x2002253c48d094b 0x55443184a98c1a) (w 0x180430187f492bf 0xfe20aac15512be 0x53a4afc2fb05ea 0x264e264896580ca)))) (q (q (q (w 0x26be173845507b5 0xf644d8c53f0939 0xab40ed89769367 0x120410a49b58562) (w 0x140c14849b78ba2 0x16a413885d1055a 0xacc0f082909373 0x65410a49bb855a)) (q (w 0x26f60cd85d10aba 0x12c24dfc50d0bc1 0x27062be84cf08fa 0x60a4e1c07d01d9) (w 0x1b2418a49c58a3a 0xacc0ca8212938f 0x272e22f85f29393 0xf12368c9a30da1))) (q (q (w 0x1d424e6c887117e 0x21d44bb49cf80ca 0x133c2cc49d184e2 0x98c139818293a7) (w 0x275e163848e93ab 0x128c4ecc8d107b1 0x27762be89d293b7 0x1f924efc37d0a49)) (q (w 0x1c7c38449e18ad2 0xa2c22588ee8e13 0xd8c19f84fb050a 0x14d429885e30bc2) (w 0x1ce438f87050e7a 0x4b425186f10de6 0xf624f1c50d0b3a 0xe8c17388af117e))))))) (q (q (q (q (q (q (w 0x279622a8884917f 0x1a1c2f3853d0451 0x1bd438f870d0e7a 0x1bdc25049e78de6) (w 0x26a436c85410dce 0x1a2c11446d987b2 0x1d0c24f86970a82 0xa3422a89e513ce)) (q (w 0x1bd638686f48d17 0x1aa2378c9a30de1 0x157410b46a98e12 0x15f42b689d28e13) (w 0x26a630689dc9347 0x274e09282df0961 0x1c724d4c5691351 0x24862e2871d9242))) (q (q (w 0x27a62ce89e78b12 0xf6c4f5c8910e31 0x16224f6c2e70b12 0x27ac1eb47378e6e) (w 0x221a4f7c3a30b12 0x1cdc44146d58daa 0x162448783c493e3 0x27ce1d184c7121f)) (q (w 0x27d626584c1105d 0x5024fbc4f7091d 0x24720a0c1c100a6 0x6f448049f98c16) (w 0x115436a89e49203 0x27ee02584b08dab 0x1ab437387230b11 0x27f623e84b48d5b)))) (q (q (q (w 0x160425a85590be1 0x152c2b0821493ff 0x280e2c084b09403 0x27fa502c2c70629) (w 0x158410c4a078a3a 0x187c0034a098a96 0x282e14082ac8c3f 0x15dc4d54a0d84aa)) (q (w 0x1a2e286868a9357 0x128a36cc2e70db1 0x1c642c44a0f85ce 0x284e28685309423) (w 0x276e28682e713b5 0x60a379c71f0de5 0x174238fc27504ca 0x11f42554a158ade))) (q (q (w 0x27361d189cc942f 0x178a50cc8930625 0xa042f94a1b8b3a 0x14f42cd8a1d8446) (w 0x28862ac848e943f 0x17d62fa85510bed 0x22322fbc4551105 0x13c0e14035806a)) (q (w 0x5060808140809f 0x16d20e1c10303ed 0x13c429141f789ea 0xc0e16083028a47) (w 0xee2180c2c10601 0xafc16e43b98586 0x1496278852485bb 0x48a284c4ef0a11))))) (q (q (q (q (w 0x93c053412381fe 0x93e07f8900814f 0x13fa2dac4f113bd 0x3e409b44ff89ce) (w 0xb4615b82d0826f 0xbca167c2b7059d 0xae417842f38572 0x1466274851885e3)) (q (w 0x43a23dc4eb08f5 0x3dc088410f81ee 0x43607b810c8223 0x24aa446c56f128d) (w 0x15bc4c349018aea 0x251e2ba899c9257 0x24f213dc27b1379 0x11441b5493d89de))) (q (q (w 0x261e25d89da86d7 0x26e2310c56d0c41 0x12f44f1499d8ade 0x124607b84909373) (w 0x1a30ec61d000d 0x186c00346158c2a 0xae311802a800f 0x27230dc6350139)) (q (w 0x18e404e46238c6e 0x18d6331816e813b 0x5ba31bc66502dd 0x19bc0c9416f8cd2) (w 0x6e633881b88327 0xc8a31cc6b10645 0x1adc19146638d66 0x19a635c83228ccb)))) (q (q (q (w 0xdc2191c6bb0645 0x1b7420643718d7a 0x19be375847a881b 0x11ea338c6ef08f5) (w 0x1bb423d46b18dd2 0x1ace389854488f7 0x169a2a2c7150a89 0x1ce430d45a78e56)) (q (w 0xdc639c83708c37 0x64a015c7310055 0x1cc420641938e62 0x1ace39886b2881b) (w 0x190a0dcc70d0371 0x1b9c31146438dce 0x27634b809c8c47 0x18d2328c7270ca1))) (q (q (w 0x1c9c31c46358e4e 0x185639486148c73 0x198a31bc7290c6d 0x1ca435846638e52) (w 0x18c638b86308d2f 0x1952324c7170c91 0x1c5c34d46558e2e 0x1a8638b86a08d37)) (q (w 0x19ba358c7170df5 0x1c04325466f8e2e 0x1e38080068c97 0x19920b7c70102dd) (w 0x1b9430e46658e02 0x19a637286688c3b 0x1962327c6950c9d 0x1a5431946598d2a)))))) (q (q (q (q (q (w 0x1a5640d801a8c67 0x6a196c32d0035 0xafc00d42c38586 0x1ade40c801a857f) (w 0x6a15ac2b50035 0xb1400d42c18582 0xc9e193801a858b 0x6a199c3330035)) (q (w 0x201400d46b98f76 0x1af6404801a8d77 0x6a36ec7ed0035 0x209c00d46e59046) (w 0x1ba6406801a8dcf 0x6a375c8150035 0x1f5400d46ed9022 0x1bee3a7801a8ddf))) (q (q (w 0xcda00dc76f0035 0x1e4419b40198032 0x3e00783368e03 0x1c0200ac015066d) (w 0x1ea434a43378f52 0x29e08180a68d2b 0xad235bc7a70d6d 0x41416242b58f1e)) (q (w 0x19c607e8670858b 0x1a5a23dc0fd08f5 0x3f4337469781fa 0x1ae63c286b88cdf) (w 0x1af235dc7950d75 0x1e3436e46bd8f32 0x1b963d786e48dbb 0x1ba2373c7b30dcd)))) (q (q (q (w 0x1e9437546e98f3a 0x1bb63d086ec8dd7 0x1bea377c7890ddd 0x1d9400d46fb8e8e) (w 0x9ee2b9827a8037 0x27b21e5c54d0795 0x13743104701897e 0x1c362ff899c8c43)) (q (w 0x1c4e0f581e90cfd 0x3c00a8019103d 0x1ccc111471590e2 0x2794393c7430e2f) (w 0x52394c1e7051a 0x174a395c45b08c2 0xa3445447318346 0x162c47b82008e73))) (q (q (w 0x8623a7c1e70e8f 0x1f7a3b7c11903e6 0xa523c8c7d705ce 0x16a449885f30392) (w 0xeac1748616852b 0x19a23ddc3d707b6 0x1f7a3eac453089a 0x45c10c47ed8a1a)) (q (w 0x79c4d688a8822f 0x20260f28222900b 0x852406c3870131 0xe944994811806e) (w 0x24641004815874e 0x23fa40cc90311aa 0x206e2ea85d30336 0x19fe094812f0cfd))))) (q (q (q (q (w 0x14c2411c5a90be5 0x76c0c148278a16 0xa0415448ff83c2 0x2676096849e9267) (w 0x14c2451c28d1145 0x1d7a4d6c4e709d2 0x26f63d6887111fe 0x88a4edc5130645)) (q (w 0x197c39049df83de 0x27b62c1882293c7 0x88a511c0290791 0x16b42e94a258a86) (w 0x1e003863a944f 0x1b7231dc12d0941 0x28a600780150032 0x1b9a515c12b0449))) (q (q (w 0x28b643c800f002a 0x1792517c07d0121 0x2ac4a04a31850e 0x13b42e188729283) (w 0x1a3412d4a3389ce 0x9061208635146b 0x90251bc6391469 0x9062e385c109da)) (q (w 0x171251cc281055d 0x160c2fc4a3b8b42 0x6ac0d685e2947b 0x29062ff88e0947f) (w 0x260235fc6390d7d 0x71449f4981820e 0x89a521c10109e2 0x171a522c1ab0352)))) (q (q (q (w 0x1c05d4a478312 0x9c41378780800f 0x292632287248177 0x292e10d855d0ba5) (w 0x1642526c57304e2 0x15cc5254a4f9492 0x294617b84aa9497 0xc4a529c3ad079d)) (q (w 0xec15f4a5580ca 0x2966012814c94af 0x892523c18b148d 0x25a43914a5b828e) (w 0x9c43d789d094bb 0xeb406383ce93a3 0x295e07f8a5694bf 0x178a514c7fb1451))) (q (q (w 0x1bd43904a618b4a 0xcfc4444a638b1e 0x5041f14a658676 0x299e2cf85c48283) (w 0x6400780150dd1 0xe941e14a6990a2 0x29b6096814c94d7 0x1be2537c2810555)) (q (w 0x645164a718e66 0x14642984a2d90f2 0x13d42f7887894e7 0x40c07f821494eb) (w 0x29d62788a7494ef 0x24a253cc55d0431 0x24a625884ab038a 0x85a53dc2550b8d)))))))) (q (q (q (q (q (q (q (w 0x4b40a548119022 0x29fe0e4852294fb 0xb0a540c9ed1262 0x16742f04a83876a) (w 0x2a1e03f80ec950b 0x892544c05702c9 0x19ac30e8a8b826a 0xd941b0849c951b)) (q (w 0x2a4638d858c951f 0x14ec4f34a9391aa 0x12ac0aa84ac93cf 0x2a562bd85db02ab) (w 0x1c1e286859d0e0d 0xc41ac80e30111 0xc604980970332 0x2722044c3a3121d))) (q (q (w 0x38e302829104da 0x122a1acc4bf0b11 0x1244fd49c989ee 0x2a5e29d83d693f7) (w 0x16224cac5ff1329 0xb1c4fb4a99898a 0x143c171849c9537 0x2a7e504848c953b)) (q (w 0x2a862a385530919 0x1662551c3af079d 0x12141e74aa58afa 0x15742b185d7154f) (w 0x11f430c45d7842e 0x3244d54aa9899e 0x32406086b89357 0x2ab617383da9557)))) (q (q (q (w 0x2abe13b84411179 0x1ad2558c1cf0a61 0xdac1b84ab38f76 0x22c4448851305c2) (w 0xdc6468849c86d7 0x128255ac6490d69 0x1e401548d191a2 0x1e62bd88228057)) (q (w 0x26ca4a5c26d1295 0xc4a4d9c891122a 0x22441ec4ab78d4a 0x261e1d189869573) (w 0x2aee2ce88bb0bc5 0x2af6202840b0789 0xf6455fc9eb0b19 0x2442560c2bb0572))) (q (q (w 0x244615b82bb016e 0x93a549ca930785 0x93e15982ad049a 0x1c62561c5770435) (w 0x88c2c68ac5912e 0x2b2623e8564958f 0x79c1004acb8ad2 0x2b3e1f6880e959b)) (q (w 0x84c10b81f314ad 0x295e063826f079e 0x59a568c60d0fd5 0xae41ec4ad389ba) (w 0x1c642c64ad58576 0x1c6444888b295af 0x2b0440548b38b1a 0x174a56dc3e515b3))))) (q (q (q (q (w 0xbd42554add8ade 0x163217ac5810a36 0x2041244adf8e4a 0x2b862c28a508103) (w 0x17d252eca5d0621 0x15dc3b74ae388c2 0xae426583108edf 0x9dc2ea4ae5856e)) (q (w 0x2ba6262831095cf 0x18ee15e82b90c75 0x22f2575c2770ba5 0x93c1094aed8a8e) (w 0x4641158212849f 0x132c3568ae495df 0x134449446ad80ca 0x16a413a85d095cb))) (q (q (w 0xa041114af18ade 0x2bc62818af095e7 0x1b6a57ac649021d 0x14042ea47178e2e) (w 0x85a57cc43715ef 0x1ccc4544afb845a 0x1e62fd807895fb 0x17ca57fc50b0939)) (q (w 0x1aca128c251049a 0x253c2a24b0183ce 0x2c164ba87b89607 0x1faa583c7330e71) (w 0x18042bd8599045a 0x276431d4b098ada 0x137426787b91026 0xaec15c8b09096e)))) (q (q (q (w 0x9441d980dc8c77 0x276605b83c684a3 0x224e188889307b1 0x8bc3dc84c900ca) (w 0x2c2615b82bb0572 0x276615b82bb13b1 0x2c261fb8b091005 0x166425b84d71609)) (q (w 0xadc1fb88031612 0x1b5c355856d0afa 0x203c15c82bb07b2 0xfcc4074b059016) (w 0x1b4c46a89d9100e 0xae458287d307b2 0x203a582c80b0576 0x2b465678b0515a2))) (q (q (w 0x127431d850d1049 0x200c15e82b90976 0x1f4c36b86f507ee 0x2b5436988d513b2) (w 0x18ee40783f3100e 0x8924ecc59b0d65 0x2c2637c8b058e66 0x18ee405863b1025)) (q (w 0x29fe2f78a7f0be5 0x18ea57dc56d15f5 0x121a31dcad1159e 0x14f45634acf85aa) (w 0x2c2e265858e95a3 0x280a586c27115dd 0x280e17c847d027a 0x22ee14688bb1105)))))) (q (q (q (q (q (w 0xa34587c50d1575 0x2c4e1378aee9623 0x24441e387d30156 0x1ee438d880711aa) (w 0xaec356858d15b6 0x1ab640e8803056e 0x207435683eb15b1 0x18ec40787eb0eda)) (q (w 0x1ab613780e88c77 0x2212488c0ab1225 0x6942844ad99162 0x2c5623e848c95b7) (w 0xdba22cc459122d 0x15c4557436f8c16 0x116c2d78418922f 0xdd41bb85f4955f))) (q (q (w 0x2c5e088815086eb 0x2b2a58cc1a30a11 0xe41094acb8afa 0x122444682dd0b9a) (w 0x8bc08c83e9091a 0x263406a4b1b8ace 0x15b41168598963b 0x162c55c8718963f)) (q (w 0x2c8615d82b91573 0x2c8e224838708ed 0x2c9621985fd1159 0x1272593c45f0bdd) (w 0xf342464b29897e 0x2cb645382249657 0x5400780190d79 0x1fc0734b2f9086)))) (q (q (q (w 0x852598c43901cf 0x2392599c11903e2 0x160425548e583ae 0xd1c2028322966b) (w 0xa1414588ee966f 0x1dac47e87d09673 0xec0914b3b816e 0x2cfe13e876a967b)) (q (w 0xe2c2e08341061d 0x12ec54e4b4189f2 0x2c405c861e953b 0x109c1d984589687) (w 0x225c453822288b3 0x91c0c14b459122 0x91e2e985cf0346 0x28605082090385))) (q (q (w 0xb601b802d02c1 0xf5a104c7130401 0x43a389c3a3157e 0x199c30e86491456) (w 0x63c2e34abf8cd6 0x72c1c28522968f 0x9645a381fe9693 0xf625a3c72f1206)) (q (w 0x1ccc44882250086 0x122a5a5c7250e32 0xb9c2504b4d858e 0x45a07ec0fd01f2) (w 0xf5a08bc5790192 0x23741eb4b4f8892 0x2d4644b8a1091bb 0x163c582cb050e49))))) (q (q (q (q (w 0x3ec07c822496a7 0x2d5e316865a96ab 0x23b24b1c96307ad 0x47449548ed84e2) (w 0x1eae2c687aa96b3 0xc3a528c47d14a1 0x1a142f14b5b8686 0x2d7e1a982dc96bb)) (q (w 0x156c1f14b61805e 0xfb43cf4b638bf2 0x1e5c4c3879296cb 0xfcc1fb87b10f46) (w 0x3e42cc857b0afa 0x2c2407e47b18c1a 0x133c26d87a30f26 0x1ec425b80fb01f2))) (q (q (w 0x3f62b68b650f36 0x16623c9c6d307b1 0x1e2a3cdc57b0c02 0xfcc3cb40fd81fa) (w 0x3f4116878a8f2f 0x1e2e3018b1e81fb 0x17ca07ec0fd0f3d 0x3f43d547a38b02)) (q (w 0x16344f1814c81fb 0x3ec07c8b048f63 0x2c142c640f981fa 0x15dc1308b3281f7) (w 0xdf418040fd8456 0xf3a5b2c4ad160b 0x162a5b3c2d50aea 0x234c5aa4b69898e)))) (q (q (q (w 0x3e43c380f712de 0x3e621d85d281ef 0xf3a07bc0f70f2d 0x3dc3cf47878ab6) (w 0x2d5444b87190f56 0xf1c1638aa881ef 0x1e7e5a889488f2f 0xab201dc03b05b9)) (q (w 0x12e42c547ab84aa 0x11ee15e847a96ab 0x19c2337c2bd0cdd 0xaf434b4671857a) (w 0x1a5e1ad8ada857b 0x1e2a56dc5ff15e1 0x15e452f478b8af6 0xdbe2b9836e94bf))) (q (q (w 0x2cca578c4e7166d 0x160c5404b338aee 0x9462aa82509503 0xdaa52bc57914ad) (w 0x137458d436b88a2 0x12bc2a984b29637 0x9460548250895f 0xdaa259c41f14c9)) (q (w 0x1d43af436b8712 0x1b440f4a658f96 0x156c5534b378f96 0x2a9e2e985d51496) (w 0x2dae063827d0882 0x5325b6c6710e21 0x18425b7c12f00b2 0x17f4498461181ee))))))) (q (q (q (q (q (q (w 0x2dce21d876a96e3 0x23f62d5842f11f9 0x2dd644b88911659 0x3525bbc0c10edd) (w 0x194450c2e71142 0x2dee1d583d896f3 0xeac2f0861f13b5 0x276e07b853b0752)) (q (w 0x127249ac935093d 0x14fc4874b7d85ce 0x163c562822296ff 0x2e0e17383d89703) (w 0x2e162c183b307c5 0x1844191841d0785 0x8925c3c0f70c3e 0x1b341e14b8983de))) (q (q (w 0x1b3639788d5083e 0x4425c5c1b30a31 0xa3448f4b8d830e 0xa344f84b8f88aa) (w 0x12d427889c49723 0x6437d49c58b02 0x2e4e3ae8015001e 0x20525cac5fb1261)) (q (w 0x13e41e283c90596 0xf8a5cbc0f70b7e 0x14d25ccc58308be 0x11da5cdc1a90366) (w 0x16325cec38f08c2 0x112c2f049219242 0x115446e45a38b46 0x2e8622683d6973f)))) (q (q (q (w 0xbc25d1cad10bc5 0xb341e34ba58d46 0x1a7c3318615016a 0x89c4ef804305e2) (w 0x235444883d901e6 0x1c6c38c844d0e66 0xe8c2c789ef0e4a 0x114447742cd81ee)) (q (w 0x17625d3c0f70896 0x157c1e745d983d2 0x3dc4dc4ba98a96 0x19fe07b867e9373) (w 0x1852309c0f70c25 0x3dc40a461581ee 0x187e07b861e902b 0x187230bc0f70c2d))) (q (q (w 0x3dc335461d81ee 0x19b607b866c8cd7 0x18d2333c0f70ccd 0x3dc31b463581ee) (w 0x5be07b816e8c6f 0x9023ddc0f70f75 0x3dc477424181ee 0x1e07b800691df)) (q (w 0x2aca546c0f71519 0x3dc59c4ab381ee 0x82607b82089673 0x2afa5a1c0f71685) (w 0x195c09b40f781ee 0x134452846578c3a 0x2afe30e866a94a3 0x18ba5d5c2eb0941))))) (q (q (q (q (w 0x1932317c0670c26 0x21b25d6c10f0c3a 0x1bb25d7c57b0afa 0x217400c800f002a) (w 0x2ece30f83229763 0x127a5dac9d50565 0x2ede48a82250a82 0x4b439287190e66)) (q (w 0xa044544bb98b1e 0xa2c5ae89489777 0x27da28bc1330a2e 0x1dca2a7c5610a9e) (w 0x68c0764bbd816e 0x4044b64bbf834a 0x18e436f842092db 0x8040128bac9783))) (q (q (w 0x6cc4a44bad83fe 0x107459c88ef1576 0x2f0e12c8257083e 0x144c2f083630a5d) (w 0x1c8438587191162 0x4f417f84b0978b 0xb245d94bc78b0a 0xa7c14e89a29793)) (q (w 0xa0457e86ce9347 0x13bc05b87971797 0x21741f688510746 0x210c2b589dc8f2f) (w 0x1f8c14f829d0f2e 0x2354314456b9346 0x18a6392871b0c56 0x1e5e27784f51429)))) (q (q (q (w 0xcac243803b0911 0x2b3a01dc4f309de 0x13cc277857509a2 0x285657e87249347) (w 0x2f361408acf8b12 0x12ac0a983170915 0x13cc27784f1095a 0x54c18b84ae979f)) (q (w 0x2f3c2a38489090e 0x54e27984ef09e2 0x20cc0a984c70f91 0x21c20a9c4b7098a) (w 0x15ac4388153179a 0x2f4605581b4979f 0x1f225e9c8090429 0x354257806502b6))) (q (q (w 0x85c1ec80ab05be 0x89c0f28543024a 0x22445e984f10446 0x1c9438c87330c8a) (w 0xfc442888331532 0xa745d8857907ca 0xcd419583310502 0x21c414d8bcf0fc6)) (q (w 0x1542554bd38ad6 0x2f5627984f1095a 0x2da4524ca4901a9 0x15dc10a4bd780ca) (w 0x1c94330814b020e 0x4940ab87c90b1e 0x21c425b87e3039e 0xee42bb856497b3)))))) (q (q (q (q (q (w 0x2f545ec84b505fe 0xcd427884f50022 0x1a525ecc7e309e6 0x204410b85650146) (w 0x2f642bb84f309ea 0x1f8c2b5829b053a 0xbc2051cbd3179e 0xa5a34ac6b50d42)) (q (w 0x6040be80a30b02 0x204633786b48147 0x2b1a5c0c2811701 0x15ac43880a303ca) (w 0x15cc2e840a38502 0x53a2b5c4ef09ea 0x17424f1c58f13c6 0x4b44a44ac78ace))) (q (q (w 0x2f4e0968226979f 0x2e4a5ecc59d1139 0x2f4c3e48b9383c6 0xcd405188670502) (w 0x2d465a8832b0662 0x13bc16a8575090d 0x12e45a84bdb89e6 0x2b1a5a8c0a310ce)) (q (w 0x22a2563c4ef09ea 0x21e42ce850d16ba 0x166408c857b0fc6 0x13cc27784dd0912) (w 0x28c433829d0502 0xa7c14d8ac710ea 0xa6e5a888710ad2 0x41c41984db0911)))) (q (q (q (w 0x13cc277814b1326 0x225c5e9429f8ad2 0xa04096829f0cb6 0x21c414d87c9097a) (w 0x73c051886716a2 0xa6e08389d68147 0x19844b48151062a 0x13bc58587250e46)) (q (w 0x4b40a7429f89e6 0x1c943308a7c93af 0x2af43314a7d8b12 0x2e1c1c680b10d82) (w 0xd8c020830b0a7e 0x128c24f85e109f2 0x1434509859d0a6a 0xcac5d8860510f2))) (q (q (w 0x205c27283350662 0x2454458870b10ea 0x1c6c38c872111aa 0x52c0a7858b0216) (w 0x4b43f1884310e2 0x15dc2ba85690ade 0xc2e3e484bd039e 0x124c2c3831d09c5)) (q (w 0xc742ca8870863b 0x52c0838489091e 0x1f2425e84f309de 0x1afe35f838c863b) (w 0xc725a8c64501a9 0x1f240e7830b025a 0x21c43068bb08617 0xc2c32f87210b22))))) (q (q (q (q (w 0x12f419a83310656 0x9dc3be430b8f92 0x21e423585f4863b 0x13c420d85c50b3a) (w 0x2d7643a82ad04aa 0x160c224888710a1 0x13c427a85f10bea 0x14d459185e097bb)) (q (w 0x2f7443c850d0b3a 0x2244458870b16ba 0x1c6c38c87210e5e 0xab418e887516d2) (w 0x21c442184bd10ba 0x9c50789549647 0x168c5d383c30252 0x205c27283a313e6))) (q (q (w 0x14342ce85e1097a 0x1f8c0fe8b9693e7 0x264c2bb8151025e 0x20cc271803b00ca) (w 0x8f44f98a6907d6 0xd8c23b841b0b8a 0x13e427d83870892 0x2f6450985350bc2)) (q (w 0x2f7443c850d0b3a 0x139419a83310656 0x198425e8493102e 0x1c6c39788d50e4a) (w 0x1c6445889151122 0x1f245b487210e16 0x21d45d888711086 0x73c59182a10f2e)))) (q (q (q (w 0x28c19a83310656 0x138a150c30b0f92 0x13bc244848f05aa 0x29f24f9c57509e6) (w 0x27cc0838871097a 0x1f2424981cf0542 0x27ce27d88ee8543 0xfdc41982e71371)) (q (w 0x73c42e83ed10a2 0xa843e4881709ca 0x283e2a08b7c9373 0x21d43cbc31d0f2d) (w 0x17c24dcc30b1372 0xa844dc88790af6 0x28c27884f50616 0xc2e2a384888543))) (q (q (w 0x210c41984df17b5 0xa824dcc9ef0e02 0xcd4198832b1726 0xa8426788668543) (w 0xc041f6885c9427 0x13c450984ab17aa 0x219c2be84f30662 0xfdc42e4a138542)) (q (w 0x16042f84a139426 0x22444588b8e94fb 0x16345aec7191647 0x2e4e0f1875c971f) (w 0x1c945cbc733131d 0xc440838b4c97ab 0x78c3e4806502a2 0x1c8c33089690eba))))))))) (q (q (q (q (q (q (q (q (w 0x73c419858f0e4a 0xb7c509887109de 0x210c1f8885c969b 0x2d3457088511166) (w 0x54c27884f305be 0x284c43882a110ce 0x2f765ea858e969b 0x54c5a684af024a)) (q (w 0xa844338a7d10f2 0x21c427a84f10146 0x4944c741539426 0x1942688832969b) (w 0x2b414280f697bf 0x28160328a0497c3 0x5441c5802513b5 0x1f24032829f01aa))) (q (q (w 0xfc4419875d03c6 0x221c1eb80431086 0x13940e78b7507b6 0x1c943308645102e) (w 0x163c38c88b11122 0xa844338a7d10f2 0x12dc27a84f10146 0x11542a38a1310e2)) (q (w 0x1ccc2798b4d096a 0x29f443c858f0e4a 0x13c405182a110ce 0x21c40a984b709ea) (w 0x25943e449db9426 0x12d4419812502ae 0x276c534858507d6 0x1c9433084f3039e)))) (q (q (q (w 0x13c415088670b1e 0x284c4388153096e 0xcc61958331066a 0x55c3e48bdf029d) (w 0xa8443381cf024a 0x187c5d24157896e 0x161426883fe866b 0x13cc1988157096a)) (q (w 0x219c2c787250cc2 0x54c25b84f10542 0x223a0abca1310e2 0x1f8c11b88430f56) (w 0xb1c24785770aea 0x1940a88311020e 0x20cc3ae81e30f92 0x73c0ab82df0632))) (q (q (w 0x18ac33084f309de 0x163c39189690e4a 0x21c40a984b70146 0x134443340a39426) (w 0x19414f41538542 0x54414d831082af 0x13cc277883300ca 0x1afa14dc7c9096e)) (q (w 0xa7e40b84e5083a 0x123c198c03905b9 0x13bc19585770426 0x260c3f1432b89e6) (w 0xa9c15288430656 0x1940a881070c8a 0x1c9433081531066 0x284c43880a30b22))))) (q (q (q (q (w 0xcae25b87c9039e 0x79c084810b17c1 0x8543f188a901aa 0x12d44e2855710f2) (w 0xcac2ba829b05be 0x4940938151020e 0x54c419899300ca 0x13c40bb81cf0f92)) (q (w 0x13cc27281810f52 0x1ccc15382a5102e 0x25a439286610c8a 0xa8443385910e46) (w 0x284c43884b70146 0x28e150886709a6 0x494083830b0959 0x1f24032814f02a2))) (q (q (w 0x164439286611726 0x13bc27881cf098a 0x219c509887109e6 0x210a0a9c0a30542) (w 0x12ac16f88b317b6 0x13c42798ae110a2 0x16045918878854b 0x21445098871054a)) (q (w 0x28c0a9883315c2 0xa8443384f109e6 0x28e509887115ae 0x15aa0a9ca511065) (w 0xa8643a817d13a2 0xc2e2448b3d090d 0x2652195c5dd0d65 0x10d423b456b8b02)))) (q (q (q (w 0x13d42b885ce8d7f 0x13bc13f475d89de 0x28941ec427f89e6 0x224439287330f57) (w 0xfdc18049658e32 0x28c3fd499587da 0x13d422f85f88147 0x15dc13f49db89e2)) (q (w 0x13d42c18b2684ff 0x7ac33f4a1389e2 0x19243334ad783d2 0x167c20e85c0964f) (w 0x2e4e2248626967b 0x2e962a385570429 0x1c0a5edc06502a1 0x144447747038cda))) (q (q (w 0x2f862ce85c297bf 0x15a41f983f70075 0x221c421403b90ba 0x182418e8ac697c7) (w 0x29d65c98a74863b 0x29d44c3c12d130d 0xfcc1f6884310a2 0x219c26e87c910ba)) (q (w 0xec26d8833099e 0x2144096868a94eb 0x29d42bd857f10f2 0x1f2418e8875096e) (w 0xec267886709ba 0x23ba01dc03b0b2a 0x794110431d847a 0x1a2e45387268b2b)))))) (q (q (q (q (q (w 0x1fea393c92d137d 0xe2c29b403b8076 0x14fc3798b7c914f 0x14344df87270e7a) (w 0x1a145ec492d85ce 0x2b1e05b862494eb 0x123a028c0510605 0x20541e24b93820e)) (q (w 0x2f9e0f481fe97cb 0x3525f4c41d14d5 0x182c3cb4beb815e 0x55e0ab88328f2f) (w 0xec43889a30aea 0x544032829e97db 0x139420e88ef031a 0x1c6214fc33d102e))) (q (q (w 0x1fec3cb887515b2 0x21c4263885d0b22 0x54256cc7c90076 0x41c4898bef81a6) (w 0x121c2448851058e 0x13bc27884d115c2 0x2fc601d887109e6 0x1644392866102ae)) (q (w 0x2fb4421803b10e2 0x23bc12b85d882af 0x15dc3f180b7157a 0x1454289884302ae) (w 0x14d45f684fb09f2 0x18ac40b84e50a6e 0x1c2c38d88d50e4a 0x21c426385910e42)))) (q (q (q (w 0x3cc55d41578076 0x16742e1852717db 0x21743fd879710ea 0x131c2c8871b0e5e) (w 0x2c5a5f9c03b10e2 0x191c01380d3016e 0x23bc31a8a6b157a 0x2f9258bc81709ca)) (q (w 0x53c02f805901a6 0x13ec2df8b17035e 0x13942ef823d0a62 0x23543928661102e) (w 0x1644390870b0e36 0x2c5e01d8871098e 0x20cc5f2c06501a9 0x1f8c1df857717e2))) (q (q (w 0x8fc12b847b0d66 0x1704202829f0cd2 0x2c5c55d85150a4e 0x205c27284b317e6) (w 0x167439786610c8a 0x21d4433815706c6 0x1c6c46a87fb0f2e 0x131c42e85910e4a)) (q (w 0x1c4214fc03b10e2 0xc8c30f847b03de 0x112c1e980250cd2 0x12d42c2885101aa) (w 0x122414d82df0086 0xe2c0928151020e 0x15d4419899300ca 0xd8c14f88431346))))) (q (q (q (q (w 0x13c44338ad902ae 0x205c27984ef09ca 0x25a433086450e32 0x1e5c43a859d0e46) (w 0x21742c887250ff6 0x1f2401d8871098e 0x26fc0798bd882af 0x1c6445881570537)) (q (w 0x1fec3cb88750b3a 0x21c4263885d0b22 0xc720abc7c90076 0x17042e1841d083e) (w 0x27c42f085130a52 0xec438881709ca 0xa1c55d429f8b3a 0x170c202852911de))) (q (q (w 0x167440b84e513d2 0x1cbc38c88b1053e 0xec43885910e36 0x12ce11f8222863b) (w 0x14a42e0840511de 0x139418e80f31576 0xa7c2ce8733102e 0x1e5c43a81d103a6)) (q (w 0x22c442e87250ff6 0x164438d872f0e32 0xc7601d8871098e 0x214452a858502a5) (w 0x54e278845106ce 0xc7427c841f0b81 0x22c4397829f02a6 0x167439189690e32)))) (q (q (q (w 0x1c6c3fd879710ea 0x21c4263885d0b22 0x219c0e981d10076 0xf3c21a877c82a7) (w 0x12d42aa80d50156 0x123c083814d024a 0x295418a82df058e 0x268c2ba883300ca)) (q (w 0x13c443381531086 0x198432284f309de 0x1644392872312d2 0xec43884c710ba) (w 0x167438c88b10536 0x16443fd879710ea 0xec43884c710ba 0x17820a9c7c902ae))) (q (q (w 0x54c2958abb01e6 0x167438c88b102ae 0x16443fd879710ea 0xec43884c710ba) (w 0x7e411b41538f92 0xa6e032831482af 0x185a14fc1af029d 0x14a6333831d8256)) (q (w 0x1fea528c58514a1 0x18143fd47978f2e 0x2f4c4334ad99426 0x2c5e2f782810b02) (w 0x219a4edc58313b5 0x2cb4140812d14fa 0x224427884f5168a 0x112458b85f4965b))))))) (q (q (q (q (q (q (w 0x18145098851165a 0x1c9438c87330ff6 0x131c27884f50b22 0x54e0a988790f92) (w 0x13d62cf84050b81 0xec438815310b9 0x168412b85c282a7 0x1d7258bc8ef0f93)) (q (w 0x22445f1875d8866 0x1fec305858d0e32 0x21d442e803b10e2 0x284c1468878965b) (w 0x2f8e43a87fb0c16 0x17525f8c5150ccd 0xf14100841b04aa 0x2354458888b1316))) (q (q (w 0x1c9438d87190c56 0x1f8c42180b70b1a 0x284c150875d10f2 0x21445f187fb0c16) (w 0xec43884ef165a 0x1792150c87510ba 0x23ba3aec8b115a2 0x16744df488b8312)) (q (w 0x219c26984ae965b 0x4940a984f1137e 0x12e44dc44af8a76 0x12bc43c89c510ce) (w 0xf6c1eb812505be 0x1c6444888b116ea 0x6043d481770b1a 0xec438815309e6)))) (q (q (q (w 0x107427d8b3882ef 0x13944f485c3083e 0x167401d8871102e 0xe9427c8322895f) (w 0x9641e285c10cda 0x8ac3f180b71786 0x139425782550552 0xa040a980a3102e)) (q (w 0x1cbc46a87250e66 0xec438858d0e36 0x12be142828b0b3a 0xec43888bb0541) (w 0x217414089db10f2 0xa923d4c17710a2 0x15dc24742a589b2 0x2b6443c48bb8232))) (q (q (w 0x1c6445888831373 0x2144150885d0b1a 0x1ea401d887102ee 0x12e4570886682ef) (w 0x21c427984f1096e 0x14345cf42a18076 0x259e12a89668f53 0x276e19e83470a5d)) (q (w 0x19a4f4c2e90c2d 0x21d2033c6b50c62 0x210a318c85d0f2e 0xfc4cd479787ca) (w 0xe6c1fe48758082 0xb1c45d499b88ee 0x13cc277840514d6 0x1fea45dc17702a6))))) (q (q (q (q (w 0x54c055877d1626 0x8c184806694d7 0x22406a841f10ea 0xf641b38a6b1226) (w 0x54c0a1881709ca 0x1c94322873302ee 0x22ec1d187191122 0x18c42c8871b11aa)) (q (w 0x1f8c01d887110a2 0x22ee31b865280cf 0xa0459c89670551 0x1674051881709ca) (w 0x10c09b49678c62 0x2f6455d82270a2a 0xc8c32c896712ca 0x54c0a1881709ca))) (q (q (w 0x1ccc01d88710c62 0x22c438d872f0e4a 0x5dc22584510e32 0x85c14088088cb3) (w 0x31c3be48098552 0x13e42e182551012 0x18c4051859d0cb2 0x1c6c39787250e66)) (q (w 0x19660a9822b0af2 0xacc3bec26f0ef9 0x8ac32c88790c0a 0x21740a980a30ff6) (w 0x210c01d88710b22 0x19e42887e300ce 0x13e42e0833d0a5d 0x1c84385871b0e5e)))) (q (q (q (w 0x19644d38b388cb3 0x1674228844b0bbe 0x18c40bb881709ca 0x1ccc454871b0e5e) (w 0x18142fa48098e4a 0x22a4140880910f2 0x5dc22484f10ff6 0x1644392873310ba)) (q (w 0x19c01d887110a2 0x1df414b82a880cf 0x8ac051818102fa 0x28e3fd85db02a6) (w 0x28c43c86051425 0x28e033885d0ff6 0x191c2df8a23021d 0xa2c2578635178a))) (q (q (w 0x16740a9814309ca 0x5de38d88d50c62 0x88a0bec8bb026d 0x2dc12c825702ee) (w 0x18ac399888f12de 0x21c4318858b0e4a 0x1f8c3fd81e70076 0x19c42e87970146)) (q (w 0x19e42e80671372 0xa944898547126d 0x268c4288843016e 0x9fc41987e30542) (w 0x12dc25c84c510ce 0x54c27984ef00ce 0x1b3201dc03b10e2 0x22c44f240678746)))))) (q (q (q (q (q (w 0x194c09b40a38e32 0x182c21d8ae682a7 0x6065ae859082ef 0x26fc13fc539093d) (w 0x134425542978a1a 0xa960db85348543 0x127a257caf50ccd 0x14da272c1af036e)) (q (w 0x2e430b44ef8322 0x13ce02c80d489e3 0x18c60208043029d 0xd8c29a42f185e2) (w 0x17f4411477d86da 0x187c17783d88f2f 0x1fee20487108fc7 0x108a404c3691509))) (q (q (w 0xf62211c6650dc2 0x2482318c61f0c62 0x1b8620e86658b3e 0x27e240bc271167d) (w 0x10c0a648338b52 0x14ba421c05907b2 0x13a434d86c3071a 0x17c4aa82cf09ce)) (q (w 0xf6406a836700ca 0xf1c55e82b70682 0x1c9432283a3078a 0x1c64448871b11aa) (w 0x27bc2c787210e16 0x214621d87fe8d87 0x18c430f8b8d1085 0x9f447146318c9e)))) (q (q (q (w 0x1fd43ff88010aee 0x107c191464f8ed6 0x115420d87f90c9e 0x27bc1ec8367080a) (w 0x2d40578b210c62 0x198438c88910d86 0xe8c0fc858f0e4a 0x210c5c682f090bb)) (q (w 0x1a44309864b05de 0xbc631886a30d1a 0x1fd43b588510c9d 0x193e0c485368c97) (w 0x1a362e385a104b6 0xd0c178864b0d9a 0x1fe419182c90676 0xf64390870b0e5e))) (q (q (w 0x1c943308b210c62 0x1c6c46a83c303f2 0x163c38c88911742 0x2d442e84550746) (w 0xf641b386c3015e 0xe8c2c787191122 0x2604421464b93de 0x224439286611696)) (q (w 0x267419a46a38e32 0x1dec2bb826f0d46 0x1c6448a84e909d6 0x41c0e9814a9087) (w 0xa0c0f2866b0436 0x4b45e982250512 0x15dc35182cd0c3a 0x210c191841f0176))))) (q (q (q (q (w 0x2c8431883d90e66 0x2e840fc87250cc2 0xe8c2c787191122 0x214618283fc8d47) (w 0xf441dd85870d46 0x1a8e05780b50156 0x21760a68b8d029d 0x14dc0e88a470481)) (q (w 0x64c0838ac28483 0x9040e980bb04ba 0xa2414181e50cd6 0x4b45e9861d044a) (w 0xd0c1a282cd05de 0xb3c17888430676 0x1c84385872f0e66 0x2c84318869d07b2))) (q (q (w 0x1c9433087191122 0x1c6c46a83c303f2 0x1a8c42883a30b1e 0x2ac1e883bb0b0e) (w 0x2d405783d906ce 0xe8c2c787191122 0x64e4f786c30c96 0x97601183090c21)) (q (w 0xd9c011830912a9 0x2af4011c3d901aa 0xf141e38341110e 0x1f1c3dc82f18746) (w 0x1c6c46a87250c8a 0x64c2c787191122 0x11f42c08ae48613 0xbbc22587c50f9e)))) (q (q (q (w 0x1ef43088955007a 0xd9c16f87c70f72 0x192e0c987b6868b 0xba430f8ba10645) (w 0x2d43e387b9068a 0xe8c1ec8367015e 0x163c38c8891110e 0xb321a2c1930612)) (q (w 0xc8c30f87e305d2 0x1ee41a283c3080a 0x2d438d88d50f8e 0xe8c1ec8367015e) (w 0x163c38c8891110e 0x1f32166c1930612 0x16044fc87cf12ae 0x11f426889290aa2))) (q (q (w 0xb7c01e82ef0f8a 0x1f343468066868b 0x1a4c22a87cf1066 0xd0c3de83450c3a) (w 0x7e41e082c90676 0x1c2c38d872f0f72 0xf6405780b50e42 0x1c6444888870746)) (q (w 0x1d9c32587c30b1e 0xd1616681930612 0x4841fe839b010d 0x182c5268bbf08ee) (w 0x107c07687cd02ee 0xce41a283c30836 0xeec2c387c3059a 0x1c6c46a83a307a2)))))))) (q (q (q (q (q (q (q (w 0x224444384490156 0x192c137858f0e32 0x64e0c983090ece 0x5be12f816f0d21) (w 0xadc44887e10045 0x13ac0f587108047 0x354178825d09da 0x13cc448802307b2)) (q (w 0xf1c1a082b7157a 0x1c9432283a3078a 0x163c38c871b11aa 0x1f42011c9ef0326) (w 0x97e0118193016e 0xe3c1cd800f010d 0x69428085ab07fa 0x15bc2e9847701da))) (q (q (w 0x182c21d817704ee 0xd0c12041a58076 0xc8c20f83c30676 0x1f9c1ec83671742) (w 0x1f74318825f034a 0x25fc05787d30fc2 0xeec01180ab016e 0x1c9433083a307a2)) (q (w 0x224438d872f11aa 0x163c390870b0e32 0x27bc22485870326 0x2d402f80d48047) (w 0x1c9432280230483 0x191417840238b1e 0x1ee438c88910e4a 0x8c3da80b70f8e)))) (q (q (q (w 0x64c2c7871b11aa 0x97e0f6866a8327 0xb3616582e11765 0xc26138860b0565) (w 0x5421a2c01f14b1 0x1c420a8c01f004a 0x14ba318c4ed09d6 0xb3a1b4c36106d2)) (q (w 0xb3e30f869d059a 0x12422d2c5a51461 0x14ca248c1e70212 0x14ce0e8814f0366) (w 0x192e17082e71021 0x1a360e981d10ccd 0x1a4620f841d0d69 0x2f9a351cb730fe9))) (q (q (w 0x9dc15746c384ae 0x210e29e85c08fc7 0x214642d843b0ef5 0xb3616482e90599) (w 0x218a433c45513dd 0x17f43fa48718c16 0x21c440048798bfe 0x13dc558487190f2)) (q (w 0x4b42ee8b6c90f3 0x128a49bc2250446 0x17743884967825a 0x48a4c0c1ef13be) (w 0x13dc5c9499d8a06 0xa4601d82909347 0x18820c1c03b0305 0xec13546218076))))) (q (q (q (q (w 0x25e601d897884d7 0x25da49dc03b1275 0xec4ea49778076 0x1c3601d870c9373) (w 0x24fa38fc03b0e3d 0xec4da493f8076 0x3e01d800e936b 0x206a4ddc03b1375)) (q (w 0xec47f481b8076 0x5601d801491ff 0x1caa00cc03b0031 0xec071472b8076) (w 0x93e01d824e81c7 0x2392123c03b048d 0xec5da48e58076 0xee01d896c93ab))) (q (q (w 0x4424b6c1ed0e21 0x284e0a589e5831e 0x1bba4b6c5a112d9 0x50c0114a23801e) (w 0x28c631a8a348047 0x1baa523c28311dd 0x29660078019002a 0x1f44535c0b7121d)) (q (w 0x29ae53587e89587 0x2d0c56cc1e71695 0x2b96136829095c3 0xab257ac2b10566) (w 0x75c0ee89770522 0x153c2e34af595ea 0x4642bb82550432 0x2bba2a7c22b15de)))) (q (q (q (w 0x2c4c3bb4b3f8176 0x16845184b138156 0xf0c163854e96db 0x162438d88d50e5e) (w 0x2cfc05581930746 0x153e04481930156 0x69c2d0834313e5 0x9544dc85c50b8e)) (q (w 0x2cfe00a8a228687 0x27242984b738032 0x5660e7815f02b2 0x57e12a86e10685) (w 0xab415981dd0521 0xabc28581588687 0x113416741598bea 0x89c568804300ce))) (q (q (w 0x57c1a181590502 0xf0c1ec82c706ce 0x235439788910e16 0x1c6c38c87210e66) (w 0x1e242c786050e4a 0x2dc3e987e70fba 0x11244bf80b5015e 0xe8c2a78a6b0326)) (q (w 0x2d1c47741598112 0x134c5c187f682bf 0x86a167c7b711b2 0x122c2b084f714f6) (w 0xf0c16382cf091a 0x1c6446a872f1122 0x1ffc055858f0e36 0x15dc01187b70232)))))) (q (q (q (q (q (w 0x2240ac83a31586 0x1f740d2897e8113 0x56605b80ab0776 0xf4448780ab161a) (w 0x22422485870746 0x6435c42cf8326 0x2394158454f801e 0x9d413286e18522)) (q (w 0x239246cc5ff0686 0x1daa487c30901fa 0x29ae3fa89c9923a 0x16a41d18ac310e2) (w 0x22604482cf1002 0xa562ab81f10529 0x7fa167c3a315c1 0x137c54f4a7b8a7a))) (q (q (w 0x2b0e2698b14953f 0x1f72570c499026d 0x29ec2e24b0d816e 0x2e361c6853694f7) (w 0x2e4e08180ff0431 0x17d25cfc13902cd 0xe8c55c4bb38a16 0x2bd63028af49573)) (q (w 0x10c30b80b505e1 0x224407989df044e 0x1c64399864511aa 0x2ae42c787250e36) (w 0x18ec5dac4530d6a 0x2f0e0448405083e 0x224202841f1769 0x181412786ac976b)))) (q (q (q (w 0x2ac3ff822b0176 0x1c6c1a088d5078e 0x2ae41b3858f0846 0xe8c5e188610f02) (w 0x18ec04484050836 0x21c459d41938326 0x163c38d88d5078e 0x10141d184230682)) (q (w 0x106c46385a90b6e 0x18ec0c984530112 0x15dc08c8ac28327 0xff41cd874a849f) (w 0x1f9c3ee85fd08ee 0x161c1e883bb176a 0x1f4c044841b0892 0x9cc37041938326))) (q (q (w 0x1b86302834304c6 0x1d3c1448259148d 0x1c9439982cf1152 0x43a55cc3230b12) (w 0x114c55c4b3b8c8e 0x22420f863b080a 0x2b843884ab98326 0xb3c30a85a70ca6)) (q (w 0xd041e380b90162 0x8941ec82890506 0x2ae422988a90846 0x2b6404484050046) (w 0x1ccc31d81e70746 0x224438d88d50e4a 0x2260c9858b0e32 0x1e0c05583bb0349))))) (q (q (q (q (w 0x235444882f11002 0x1c9438d87190c8a 0x161c1e888630b1e 0x2f0c43f88250892) (w 0x6a044c9ef0112 0x64e0078019002a 0x2a7a167c19d0ba9 0x167c20645a78232)) (q (w 0x153e00a854e881b 0x4da4f7c5110a69 0x22441784a9f835e 0x1c6455cc64511aa) (w 0x237a570c7250e36 0x1c262b982710e12 0x5a25dac05702c1 0x46407e84df11ca))) (q (q (w 0x15cc53b890e9787 0x2f261658bc8921f 0x2f8e05780b50c3d 0x25525f3c9790435) (w 0x14542f14955856e 0x2fd619e831497e7 0x22258ac1191629 0x63c0ff40898302)) (q (w 0x195632a86b497ef 0xc3a5fcc18d021d 0x2c1c3924bfb867a 0x216a5ffc58b17fb) (w 0x1f1c3fc87a715ea 0x219c43b87e10046 0x8ac3fc48678112 0x8c3e387e110ce)))) (q (q (q (w 0x2c0438d40238112 0x13ac27683a30b12 0x12c2011c0230112 0x219e26b808996ca) (w 0x1e6a5b2c5b50959 0x28c2600c56909ba 0x17ec4624c038322 0x3e630380f8918b)) (q (w 0x24aa602c4d71549 0x10a438a4c07822a 0xe4c1cc87149813 0x234646883d89817) (w 0xbc2606c6d510f9 0x23543218c0f929e 0x54a608c6830d12 0xb8455b4153857a))) (q (q (w 0x2bd460642bd86d6 0x1ff442f80230f5a 0xdbc3fe4ab78046 0x10ec13e82150aba) (w 0x7040c14c138aee 0x17440668503005a 0x854155855d03e6 0x3f430588e50426)) (q (w 0xeec60987fd04e2 0x21ec08c85770f5a 0x140c0c1402d8046 0x8c016885e8383) (w 0x2cdc5cf402d956e 0x7cc01c82bf0306 0x280410a848d1256 0x1eb40a18b330426))))))) (q (q (q (q (q (q (w 0x142255bc4df0232 0x1224599c1a306a6 0x2d7c2444b37891a 0x304e0218334973f) (w 0x12225a8cb510db5 0x11f458a862116c2 0x2d8608c84dd0ada 0x15b45048b370425)) (q (w 0x2d7a59bc11909ba 0xe624684890072 0x59c5afc05701a9 0x191437a84a1024a) (w 0xb9c1ec86db0dae 0x2ac08c83a30fee 0x11e4485860d0fde 0x15b459b80390aa6))) (q (q (w 0xeec5b0811909ba 0x155c01c8218966f 0x181c59b4b618aa6 0x4645b0890b07f2) (w 0x15b41e883bb09ba 0x14f42f14b37805a 0x305e18f8620982b 0x30662888133093d)) (q (w 0x1d5a4f9c4f913e5 0x1e843fa8bc300ea 0xb60168b3707ee 0x2e4c2d3876f057d) (w 0x10a421c801880eb 0x300445a87e88b4f 0x2cde011802d0fca 0x1f42484c5671211)))) (q (q (q (w 0x1f725c9c76904ee 0x2c72016c02d166e 0x178a58ec3c70042 0xd942984b378366) (w 0x8bc3fe4c018a6e 0x306e011802d0456 0x24ea60ec3f70fad 0x7241234c1f85ba)) (q (w 0x308e02d8a189843 0x306c3f282310fa1 0x242a016c023005a 0x306e26e811916c2) (w 0x309628d858116e1 0x1c52604c4391811 0xe2613c45b08c2 0x306a614caef1402))) (q (q (w 0x2cfa60dc56d045e 0x2cfe21c84290b4e 0x1ccc37a8a0f0445 0x142c5c186db0dae) (w 0x15ec03c8b950502 0x109c21b8b72941f 0x30ae02d80d4972b 0xbc2616cc111151)) (q (w 0x2244617c643120e 0x223c618c6750cfa 0x2efc2844c33816e 0x20660148818986b) (w 0x221c11283671825 0x2b2a609c3a307b2 0x4941124c378772 0x1ff43028c0c9873))))) (q (q (q (q (w 0x2002606c02310be 0x180630686010daa 0x1fd430186d510c5 0x23ba300cc0d0c02) (w 0x17842d2828f0a26 0x1cbc3a089a70bee 0x1b4c4a7841f083a 0x2dc22a8887139a)) (q (w 0x23ba2f0c87d0b3a 0x2c72606c41f083a 0x18d4323810f0052 0x180445c887a963b) (w 0x14e41b846018046 0xdc649682e71102 0x1ff2440c4d3142d 0x9544474a178046))) (q (q (w 0x1d0414685e69877 0x179e22a8887129e 0x2bf22f0c81d0bc1 0xf144e686cf01e6) (w 0x1c5257ec0b70746 0x26423b807f08b6 0x1d7c53281e30736 0x2bf420d83fd173a)) (q (w 0x1dfc0a183d10776 0x8c300887b0bc2 0x8c42f802d142e 0x8940d78b1c8737) (w 0x95c12c896f1152 0x79c6198c311822 0x2dc0a183a30c76 0x25722f0c7ff005a)))) (q (q (q (w 0x15f4433495d89ba 0x285e2de83c490cf 0x304412a8a6f1151 0x88a537c0b71866) (w 0x79c6198c11141a 0x2dc118863b163b 0x30fe1fb8838987b 0x17843008c3d0059)) (q (w 0x4d455f439b8736 0x180645a88ce8bc3 0x8c1cd8abf8b6e 0x280e26f8a02987b) (w 0x21f2620c6a90a5d 0x1c5c4434c43916a 0x109c21b87148e2f 0x4d41778952988b))) (q (q (w 0x10ec13588e2988f 0x312e12a80ec9893 0x1d7a626c1d71035 0xf441dd899b9336) (w 0x2bf420d844910be 0x5be0c6816e989f 0x25bc0d78c51847a 0x1ccc3158225111e)) (q (w 0x313c44387170db6 0x30f41cd85b703ce 0x108a1cdc023005a 0x14341b844238716) (w 0x23d647a820086e3 0x49402b810715a5 0x18ac11280d512de 0xf5c36d87330c8a)))))) (q (q (q (q (q (w 0x2b4e0f380b70746 0x30ea484c4e11211 0x106c36d85d30c56 0x2dc1d189cd07ae) (w 0xb422a8ad29877 0xfe4484886298a7 0x20e43ca88d89213 0x9546264c5587ee)) (q (w 0x30cc20d87b314de 0xe8c62a88bf141e 0xb405b8c3d0ace 0x283c4004a6f8c76) (w 0x24241fb8a6f0fde 0xe8c1e883bb18a6 0x24260168ad30892 0x115420d88e310d9))) (q (q (w 0x2164619825515fa 0xb4569863b1212 0x24262b38c3d180a 0x23542ac81071311) (w 0x30c436985d312de 0x22fc5c1841b11ae 0x95405b85670746 0x50c1fb87ef1866)) (q (w 0x1fac61e87f50b0e 0x235e01689090462 0x2234433800905b9 0x89408381251586) (w 0x304423e898992de 0x235c3fb84d71862 0x159c1e883bb07ee 0x79c3f587f5016e)))) (q (q (q (w 0x235e01689090462 0x22fa248c10b0921 0x6f440d48f591ea 0x24264ee8858837b) (w 0x1c5a507c27701f1 0x19e42564a6f851a 0xdcc23b4ad38a3e 0x2b6c1484c3386f6)) (q (w 0x22f262ac5f318a7 0xe044114c5784ee 0x26da62cc5a90be2 0x9ec0c185ad03e2) (w 0x2c14494427b94ee 0x230e45a88c2936f 0x230a582c6170d19 0x2dc61648c38b6e))) (q (q (w 0x19140a380d498b7 0x30c44b186db12de 0x2dc1d181e7110e 0x2d465a8888698bb) (w 0x19b406a89370c79 0x8944b78109028e 0x304461882850516 0x2dc1d181e718b6)) (q (w 0xa2c0a98544926f 0x1c5c2cd894f007e 0x30ec4438b5112c6 0x54e0f380b70746) (w 0x2d422a2c93718b9 0xadc5e4471788aa 0x6fc0e482ae926f 0x140c0c18679095a))))) (q (q (q (q (w 0x9dc07c81770b5a 0x11f458f878912fe 0x3e63048567099e 0x1f5c38bc0650e2d) (w 0x2f242678b1e9793 0x9ea07cc60901f2 0x9ee138830903b6 0x2bea184c45514dd)) (q (w 0x15742d487e904e2 0x9dc138897e94df 0x10bc62c8b7295f7 0x1fa43c4897f0522) (w 0x2c7c24082129793 0xd5c2818bc9045a 0x18242b385d30ba2 0x29be57d80ab14de))) (q (q (w 0x18ec62d80f318b9 0x283e2b38a0e95f7 0x273c3a888a110d9 0x2c7c13d83f7099e) (w 0x159c43187e9045a 0x283c3b44bc98c12 0x1c3262ec5a90fba 0x3174116827114ee)) (q (w 0x159c1d18a6f1792 0x892386cafb116a 0x1e0a537c1e71822 0x15442bd8863141e) (w 0x1d9a386c8b50e1a 0x1f3c3e185a9141e 0x235c45a870d15f7 0x1941fb87ee8e1b)))) (q (q (q (w 0x3525a8cb511793 0xf1436786451792 0x1fba5e4c7f50836 0x1edc3fa83f70e2e) (w 0x1c5e38680b711ae 0x235c05b8b510f6d 0x308262fc70d0fea 0x11244118b711792)) (q (w 0x1edc2b383a318be 0x22dc46b80b70f1a 0x1c5c40085a90fea 0x1b441ec47178e1a) (w 0x12ac09282df029a 0x261c3fb851f095a 0x14043f78a2900ca 0x6840c183f70902))) (q (w 0x17542ac85ad020e 0x1fd4351891d1496 0x1e3446b87b70746 0x1dac47e88170156) (w 0x1a8e38687170fa2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25389877416323669033009156),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,85771705958532),(17,66527433515093),(21,8458428363555903058663504691134469),(22,761165517469425716),(24,8154397711225463095432),(26,108313439240333),(28,73753035303672658330419349),(29,1040433780048076967),(39,13825794191),(40,1035941177416278159),(51,15385147574503235821645),(58,604175494482918272843136417924),(60,1148557009912316094),(64,66498963782544987180384389),(68,609136625549358436973267959942),(78,15975249690491451768851),(80,102266997989525),(81,207266465685591),(83,12081062043),(93,106115557138556),(108,9224371956933029240979),(113,631417429234200764237563052180),(115,8117490716677812420753),(123,51509734935509093607023667549770498052),(124,2821383229730023746251955600676091292677472297),(125,8120582182),(126,106115422920873),(134,1315079681447624741),(135,1315075283132653572),(136,1315079681447600132),(139,7859141737249454235781),(145,810742502202318980),(155,10847144907794660253702),(160,609133602644441523650890629287),(168,10920940892388331790341),(169,42540427918900158135136600446797783080),(170,75264709141079201391853694),(171,136351858360373),(172,626472621470536771270039216149),(175,4649875532691232542928384145858649373337337902),(183,4575269945379467411493),(187,1139540463197888669),(190,262474118076930293647676858374),(192,69827109388375),(193,102266259734690),(201,119860593524892),(210,5132063715993626837453504102244500),(216,170427658133519),(218,169328347742228),(220,128452426897000134244352014),(222,633901773675207330947912835234),(224,1139541010336301218),(225,102266662445202),(251,1144052860663316666),(260,51177427936563469212387987540404125700),(265,846777897163456660),(270,6936804533563372576901),(288,153937332477957),(291,633901773896676362166604251298),(292,8117549263472565567628),(295,127006747828393),(296,9445881505704490721435),(302,22972210321121080456060934),(303,1819512526996881452),(309,1139514621251829917),(317,5192923329947778223596354974163089),(319,13208422760010325221414),(328,1148524020670759074),(330,77380661434346623454322867),(331,115465624213968196417077286),(333,12101532530700077006889),(335,89464347858003058472853512),(336,9076870067985174831302),(338,13577272056596169883695),(346,80273342496835),(350,38387232087388961232199688),(351,887298196832829572),(352,896305396087570564),(353,950348591616016516),(354,124804368744580),(358,2150158273491421285300415744196626),(359,9445872506202152607909),(360,1459212463857246212),(366,954875284611965060),(376,846853755896521462183161774100),(377,12027736550504854511622),(378,9408884439714182586569),(384,963883583378350214),(385,1035941177416278150),(388,69824827531314),(389,73753182904654541010337960),(398,14647012054643396198404),(401,15053020595190753755202),(403,923326993851793540),(405,126035202609224809477300274),(406,932334193106534532),(408,954875284611965077),(409,986377388634980484),(410,252563344724350999821138575364),(411,119860593524899),(417,77380661164111953577451682),(418,10920940888539839766533),(428,206716307038281),(436,1657384043480211527),(437,1860056470931497033),(439,9335178524913699397813),(440,38387232159454252388466761),(442,1153061706366836926),(461,9150346227178059522133),(462,67707446857794294348103816),(476,981902380739747986),(485,7859263343236157448361),(495,1265540635704983572),(518,126035128804232467466305562),(529,307041169708493862060008480834),(556,1139534415481462938),(573,27112816739),(581,129757942939812),(584,51510160965148391581751650419803832326),(594,9003056067342384013476),(595,1099005867595505828),(596,1157564758922895486),(599,32038674249289998237212676),(601,170428463554619),(626,13208337187768711503919),(631,13577272056596035665965),(632,119989023840511190087385094),(633,153934379515911),(634,1711436585126060123),(639,1639378441399271468),(644,138554371571884),(651,572024229797994543),(652,13503584176538181550126),(657,131407076245678),(658,139654017433774),(660,2150098843603384418182525842767876),(665,911213333409656503150812930056),(674,38387305874368003976896553),(679,981897982156013608),(693,9408979019154983493822),(714,170436315299878),(721,1720444884026613847),(722,210015244501051),(723,1013431426018943123),(729,74357940935341591244529842),(730,139654017376430),(746,1153060608667254972),(747,5132053810961823121390707389276308),(748,1387155418501308469),(752,2150190453584585906418744278794244),(755,572024230268035157),(762,1153061708313116862),(763,1720444885033214014),(768,1157493282008916053),(776,22972247214609227875139588),(777,1751936540138848260),(778,1769950938648330244),(779,1787965337157812228),(780,1121526065158439108),(781,15237379927543069704211),(782,1823994134176776196),(783,1842008532686258180),(784,9298280533713791295624),(785,15827675737901775355923),(786,4612100396326377136148),(787,463922444504735785),(788,13909259409475521249300),(789,3547445),(790,27716370470),(791,21763099903434936109023236),(792,227056332455986),(793,3350797),(794,1751958533056086060),(795,1769972931565568044),(796,14352044320389790793794),(797,67),(801,3514649),(802,3547417),(804,3252517),(805,262473212563341868572330221634),(807,13577290084189959856173),(808,3186983),(810,10884056434532395089986),(811,252559716987521837668862312452),(812,13909408048608015351885),(814,2531625),(815,3481897),(816,3547433),(817,14499618272979467206722),(818,563016480049553468),(819,1783483730447679532),(820,14942340130748496445506),(821,1819512527466643500),(822,1842030525603495980),(823,26643054691),(824,27381252195),(827,102770058244436240212721684),(828,1153027620096827559),(831,2150190453584585897409895756611588),(832,2548009),(834,3137847),(837,1725066680080195646),(838,1783483730447704105),(840,119688268305299409180672066),(842,2150187984958800258232302042628102),(843,16913375373),(845,3252549),(848,3252551),(849,42540427931315524993515194640725876757),(852,3023177),(853,3481929),(854,8117436686676624883860),(856,3252585),(857,1878068121400131634),(858,14610298737421724516418),(859,80273342496875),(860,756685010740740136),(861,900800198816596040),(862,954843394345042004),(863,9445746397715535364253),(865,1387177408666705956),(868,2793801),(869,37783433354950489835978772),(870,15385147574503101579341),(874,69827377684565),(876,31435871731117795167420454),(878,105562915258500),(880,77077322904561673680732317),(882,1134987379439861884),(883,1143994578694602878),(884,963850593599782998),(885,1035908187637710950),(886,123155101302916),(887,810728206269186100),(888,2941225),(889,3449191),(890,3481959),(893,80274013601924),(896,544992186069606473),(897,1652879341253935148),(899,38388006945228844958449744),(900,77380587498735597457416340),(901,3481969),(902,76473745438427011835682901),(904,1860053722890649650),(905,66526762426453),(906,1117012568181407864),(907,626472924586948952771126796341),(910,3121529),(911,1139516821281816738),(915,38387896242240905932324934),(916,69827377684533),(917,1148541615004549255),(919,3416445),(920,77380587633871627382128813),(921,3547447),(923,25703686248),(924,20804788277),(931,4464580473187864035348),(935,544992733543440404),(942,1860056473213321278),(951,828761848581095571),(958,1657381843852976176),(963,9261364524271848161428),(965,1148554809747972277),(968,8486403092793753395252),(969,228704257720390),(971,9408979023552627589310),(973,9408961008055076266168),(975,544992733677658150),(977,9445881521098727342270),(980,1720563082667548759),(981,1540401502702059582),(984,4464580462741496823816),(989,119998505593084561551015940),(996,1711436585125765173),(1002,14942340133497879494722),(1009,9445872482560639369373),(1014,1035926878865449012),(1021,15237452008780970213426),(1026,34088887427092),(1028,14093884498192559104071),(1030,792713258406576209),(1032,32040297801484556246286402),(1034,262468981064678267941168398340),(1035,16980091061),(1036,126033652911562739270451205),(1037,633901773675207329297907171490),(1039,1116972980930379896),(1041,9445881522749001416894),(1043,1657456061760471088),(1049,9408979012005607678109),(1057,1711436585126035507),(1064,16980353131),(1070,732948758678933967724783665156),(1075,616563963369094323334083297414),(1080,17249050750),(1082,1540401502701559815),(1084,1657454966879404136),(1088,1108016365720617129),(1089,1720444885033271358),(1090,210015244755038),(1091,188022797295701),(1092,114860497212369227316109380),(1093,2150158270771006118243477641109550),(1094,1139538264241840292),(1095,169330495422517),(1096,3383639),(1097,31435281412784490321313800),(1098,13209264929842041241638),(1099,3383607),(1100,2547993),(1101,18858098738),(1102,1720444884832018494),(1103,1153061708313116883),(1104,3800421137436624715784),(1105,210027525693534),(1106,188574767759422),(1107,13577290084189758627888),(1108,20804255797),(1109,1148557009912430812),(1110,9445881522748330311893),(1111,1531274456680013844),(1112,3383679),(1113,66526292648006),(1114,8523538517),(1115,17249050873),(1116,17249017980),(1117,1328620168083259436),(1118,9408979022452780179644),(1119,3800443658184346378260),(1120,141304358969468),(1121,1157564209165951061),(1122,9408979025203170083004),(1123,1148557007965921461),(1124,1544781406935744532),(1125,3121461),(1126,13577348634285194215472),(1127,141295700902008),(1128,31435871780660140451610662),(1129,2548021),(1130,3416405),(1131,76473745330340620778790997),(1132,9408978994412817555618),(1133,74357498236005668642955430),(1134,14094852773213029253207),(1135,9445872513898734166197),(1136,9445881522748867313852),(1137,9408979022453115945148),(1138,869296994543542434),(1139,136905774579798),(1140,139104663568468),(1141,139104663273524),(1142,76473560971029160861778089),(1143,262470492037476332793191841836),(1144,139104663568436),(1145,9002970478057333629075),(1146,3434663251759349578027836729011708678298288148),(1147,3088693),(1148,2531449),(1149,66524010545172),(1150,1153060607526084765),(1151,869296994543485073),(1152,1044959372659728548),(1153,3416373),(1154,25692699239112873404039188),(1155,3514709),(1156,9445854496201958162534),(1157,9445854497302006636713),(1158,3449209),(1159,76472859994756559123423401),(1160,671102870770851908),(1161,544983389372448788),(1162,3383655),(1163,1148557007496159389),(1164,1531270607113969684),(1165,1148557008301629628),(1166,9445872513899069612189),(1167,14094852773211955454014),(1168,563017031751532604),(1169,1391681012522254396),(1170,9003056067342652514500),(1171,1099005867595538637),(1172,74357498236005667501834374),(1173,1139538264241578148),(1174,38387896246749453831823433),(1175,3449161),(1176,9445881522749001547998),(1177,869298094524989503),(1178,108210298332288151586324518),(1179,262470492295739760873408970758),(1180,262470492258846274375257702404),(1181,9298258019017209512132),(1182,76171071437359852419358856),(1183,1139514621721690274),(1184,9002970490152766119957),(1185,169328817643556),(1186,9335151507164628623556),(1187,1044959372659425413),(1188,170428463489062),(1189,9002880403865561612461),(1190,109413085282471),(1191,3514711),(1192,170979897262150),(1193,391858252256002086),(1194,32039854985043498058162180),(1195,1711437685778645084),(1196,1531278304836354068),(1197,76473634987712128990462130),(1198,1153058410314793129),(1199,1040454673453670599),(1200,1148555905367113890),(1201,423386199231971366),(1202,207263780880446),(1203,13208364209916567142441),(1204,3514697),(1205,114860497212360430753120276),(1206,1860055372158091323),(1207,169330495365156),(1208,20804427814),(1209,114860497212369227316109332),(1210,12101532526851584983081),(1211,869298644079460514),(1212,851279847053607069),(1213,9003056067342383816868),(1214,1387155418031472676),(1215,98966516178965),(1216,124833028428547197332242451),(1217,153937332576264),(1218,92368641007625),(1220,1900524966748674133657201231136585956119830899739855331378),(1221,1720444882952634419),(1222,2793753),(1223,20804788262),(1224,169880385634374),(1225,1333105625097642022),(1226,1121520016099434630),(1227,20805312550),(1228,20804182054),(1229,633900261816965561004399951992),(1230,9335119953376042066052),(1231,7674638263315883761806),(1232,6247586339162665093793586960834610),(1233,1099002567046570021),(1234,9076897086833086128283),(1235,1711436586065240109),(1236,1121523315909337272),(1237,959367887847833733),(1238,202317321011248),(1239,1540300898461999177),(1240,13208364209916567248966),(1241,15237506058024617959494),(1242,77378373754333815486300305),(1243,4990064567963310287404148496597126),(1244,869298643609600157),(1245,77380661164111953577394321),(1246,1116998822943662200),(1247,1720444884832018526),(1248,136904701427878),(1249,8117414164280441471121),(1250,631419243840446821342454792354),(1251,12581147876616525348872),(1252,9445872513899069702325),(1253,77380661420849020926615742),(1254,423388948346871828),(1255,109960826789897),(1256,869298644079460476),(1257,9076843046387409543207),(1258,77378373727307819205804189),(1259,10920940922625371480072),(1260,1878139039900123186),(1261,1657385142991953997),(1262,1153058410180960440),(1263,20804255763),(1264,134702254981172),(1265,4464580466589988864008),(1266,1315111018065862660),(1267,4612231011163079073852),(1268,119989097659022580941733892),(1269,3088727),(1270,9445881522747390746814),(1271,13577272069241694453807),(1272,4686036011203080994878),(1273,309517956961044677848063229998),(1274,1035937873579024425),(1275,1099002567047020653),(1276,9335178524911887360157),(1277,9076843046387410083975),(1278,1108016365720617126),(1279,77380661366797577248817318),(1280,1022420481855627428),(1281,1148544912062750855),(1282,12101951378660031799337),(1283,77380661335254237378371750),(1284,1022418282630906004),(1285,1153027620096901183),(1286,1153027619827474493),(1287,9335178538108174475421),(1288,27649843304),(1289,6004316232610902849048475720794116),(1290,25300549685),(1291,102763306907251396152107028),(1292,12654934852911363571720),(1293,1720444885033402430),(1294,93701196901654860773703730),(1295,11438134387408771989627),(1296,1130537662727880868),(1297,65894058146388948185825332),(1298,20804427838),(1299,9445872510600199241915),(1300,119860593524928),(1301,170427658084359),(1302,1144034165945630846),(1303,6494033123002691993736),(1304,3910984495093021786156),(1305,208924121587772),(1306,1747430194417139756),(1307,2150158270771006118243477641134124),(1308,1153027620096835647),(1309,1711436584052031547),(1310,9408965508355497582782),(1311,1720444884831576111),(1312,9408979022453853921468),(1313,1139542110049312935),(1314,20804149295),(1315,262470492037476332793527386156),(1316,25300205576),(1318,77380587498735597255950484),(1319,18858582120),(1320,130857387614409),(1321,9003002018100078477460),(1322,12101532530700077023273),(1323,544758000333963606812479692934),(1324,1035947774888738918),(1325,1396143375027314697),(1326,13909313446075121041416),(1327,8117535783463230546077),(1328,1720444884026376251),(1329,24093073512),(1330,1117003217701371944),(1331,1711436584052285500),(1332,981902380337037398),(1333,1153060609606549685),(1334,10920940922624901677064),(1335,32039744336098754358984724),(1336,2941239),(1337,7464832944337719897384996473012270),(1338,1400689311490039870),(1339,1098981675520925859),(1340,9261364504478491115668),(1341,114859316620739711664037924),(1342,9445881521099197178046),(1343,77380661420849021262217422),(1344,77380661434351023514378446),(1345,968389929234120836),(1346,1720444885033402462),(1347,8117490733720443977873),(1348,8560081976655523119113),(1349,170431214927879),(1350,51509735027119074660946957828498800644),(1351,13208337187768711651407),(1352,3407993),(1353,544986138151632964),(1354,9408961004756541432034),(1355,188024743510103),(1356,25233924169),(1357,1099002564899086405),(1358,1612345298024783945),(1359,10847144917140509089798),(1360,135805256892580),(1361,9003002020299101733012),(1362,9445854496202495418552),(1363,633901773675207343042540773524),(1364,136905037242564),(1365,7859128219301800099880),(1366,1540287703718486089),(1367,9408852908469007302810),(1368,1657421977034260584),(1369,56826646987983072070380302455825514500),(1370,10810269458237556883522),(1371,5132063721735249600262912601301112),(1372,1072182119775322177433156206612),(1373,572025880273862718),(1374,1531276106215890964),(1375,1157564200508907605),(1376,8120885315),(1377,1099005315826131108),(1378,3088695),(1379,563000536660934709),(1380,9224480056519031406770),(1381,1126036811544150194),(1382,169328817643540),(1383,66527433310261),(1384,8255381566),(1385,5192905995160376986963620836901039),(1386,22951944259),(1387,2150190453584401461496005454520324),(1388,1697904893777846279),(1389,140204712665261),(1390,1153060609606779068),(1391,3539065),(1392,13909322460971963793428),(1393,9445881514501254799550),(1394,9408708777335999340706),(1395,9445872506202152771741),(1396,12101609088045250281480),(1397,77380587633871626241056925),(1398,9408979024102047621308),(1399,869298094323605652),(1400,15053034108739421585474),(1401,20805312562),(1402,77077322904561674486096034),(1403,1153060607593390268),(1404,1153060607928934588),(1405,9335174003718395772968),(1406,50583374045237),(1407,13208945174268498165830),(1408,1878068121400131637),(1409,1544801748974714930),(1410,262463237744567271133242507268),(1411,29059178549),(1412,24092491814),(1413,206716306792489),(1414,123157382602773),(1415,572025880273805374),(1416,69827377963111),(1417,1008912431551160341),(1418,9003056070090558972073),(1419,517249969098023311461261407400700556984364),(1420,138554371571901),(1421,636377653938272567027515695273),(1422,5192774759004490589193077107630100),(1423,9445854497302006735029),(1424,66527433515075),(1425,27717001303),(1426,1148557009039925461),(1427,1319612968828518444),(1428,108203325463027739284545606),(1429,9003056067342920614037),(1430,1720444885033345118),(1431,981901280825409620),(1432,8301958157414907936913),(1433,138554371514557),(1434,9408911461862038323398),(1435,14093884496541143916583),(1436,314468809833471633322033012780),(1437,1747420847360221188),(1438,1711436585126027349),(1439,8302030241948725649460),(1440,940933566386332923277360046150),(1441,15089819494550180372486),(1442,227055460081726),(1443,15385147558008279416877),(1444,16040902799),(1445,1697904893777821703),(1446,20805116031),(1447,188031454339154),(1448,616562148725445810294742130708),(1449,66527433211942),(1450,25233924199),(1451,19931742246),(1452,1139538264241643693),(1453,99135939067026007887781958),(1454,25301082199),(1455,18791604244),(1456,611616132442218471465571229860),(1457,631423777755100336306609701014),(1458,628947897455209185316324098214),(1459,990909030104375444),(1460,25233924137),(1461,9445872510599729422493),(1462,37783470239414393355223084),(1463,10920940922624901677063),(1464,9408979023553500029150),(1465,981897982156111924),(1466,227055460081702),(1467,959367887847760019),(1468,3800421137436624887828),(1469,188022327394323),(1470,108202919607636519910301769),(1471,4464580494630958309396),(1472,105011481477170),(1473,1540287703248683081),(1474,9408839397120100843670),(1475,3791296842547661555304992802129661419673665540),(1476,20804059155),(1477,13503584176538181550119),(1478,911225422667852648344994775088),(1479,8523817047),(1480,572025880273813598),(1481,139100905963572),(1482,9335065932723052249140),(1483,29059178534),(1484,9408852905719624155286),(1485,1657381842846081063),(1486,9445881507354093674697),(1487,604184865207686417045010022532),(1488,188022595969106),(1489,1720444884764966974),(1490,1112492474403037348),(1491,2576128491667288936085707345477676),(1492,1022438075987951764),(1493,108202698242201285311119367),(1494,6247145584145743035067464222392326),(1495,136905774579814),(1496,123159933731020),(1497,1153061707239112815),(1498,6789194545579406163977),(1499,15238406781248694181926),(1500,544996035031523369),(1501,20805312565),(1502,116558701961237),(1503,1067474069576982676),(1504,32039965719555534293139522),(1505,60755643707609416497119368),(1506,13909417055807135875151),(1507,8560329705974398263431),(1509,22885687349),(1510,105011481477173),(1511,1396172513494868009),(1512,169334790332452),(1513,170431215026217),(1514,25301082150),(1515,66525352763412),(1516,1720444885033345086),(1517,10920940906132697063460),(1518,69827109388326),(1519,2251609940426824538008949281472556),(1520,1711437685778645052),(1521,1842018981268070406),(1522,153936527171604),(1523,604169449632427742867517317268),(1524,1531292598890307652),(1525,153937332297736),(1526,572025880273862751),(1527,10920940892388331913237),(1528,14610393324560650289196),(1529,1720444884831682607),(1530,99135754550044025355272200),(1531,11363685274753373192237),(1532,1315084628981489668),(1533,99135754550044025355288644),(1534,25301082165),(1535,69827109388341),(1536,1657384043480211504),(1537,4021867623168180912174),(1538,9445854496202427924649),(1539,1139538264241578153),(1540,9150598491985956544632),(1541,9150598490336890331256),(1542,2535563671855448907461402672087084),(1543,1062255322732177630015609389076),(1544,11474352243242302980116),(1545,56830784619348350871534157729888354308),(1546,1720444884026376243),(1547,76171514132194375289446569),(1548,1612345848116297775),(1549,9445854478608161480873),(1550,1121520014353563700),(1551,623995532835135331207757758596),(1553,12654934852911363571719),(1554,9408979015306290381007),(1555,9408956494009484279928),(1556,40546159915415011380376429465863266468),(1557,153936526999559),(1558,32039744336098754963087380),(1559,129669912204044791282417684),(1560,11400565266947464773652),(1561,1153045214430617799),(1562,9298226487221271371924),(1563,619045283798338812550239895698),(1564,20805115954),(1565,633901773896676292890391650357),(1566,9482387620504831451221),(1567,1144051209650290760),(1568,1481744757793030224),(1569,1144050652847726677),(1570,9335169517714511872120),(1571,463918595878305799),(1572,77078356151935922735431837),(1573,990878239617548349),(1574,5192923329947298464132501201035426),(1575,77380402580881015044743221),(1576,4575269946479180365861),(1577,1148557006153965730),(1578,633902378470293669816944828578),(1579,9408979022452780179613),(1580,9445881522749001294014),(1581,3911101603527680049205),(1582,9408979025199747203124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596745,get4 s2596745 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596745 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb24166864b1301 0x235444883c707b2 0x19406a863f0c7a 0x112c1fb8c110fde) (w 0x1fac1d187f516a2 0x1c3446b87b70d46 0xc861c88320859b 0x16a438b8a6b0fa1)) (q (w 0x230c38682cd1002 0xe4605b8a6e859b 0x1fd41c889c90fa1 0x15f43fb812d116e) (w 0x1edc3f582cd0aa2 0x25ba166c8d70e1a 0x19d434180d514b6 0x79c31886b30c7a))) (q (q (w 0x13ac27682310f8e 0x2de4432444b816e 0x20c44ae84cf0f8e 0xe8c225859907ee) (w 0x192e05b86090ace 0x1a8e05588510e11 0x1f1c43289cf1141 0x1a8c60d84cf04f6)) (q (w 0x8b458f83f71062 0x18242b383a30776 0x192c3f0427b90b6 0xb343fc885b04f6) (w 0x15ec2f3887684f7 0xb3427684e904f6 0x54e2a2815284f7 0x1fba166c12d131d)))) (q (q (q (w 0xfdc07c45e78992 0x3e63ee87b50fbe 0x2c7c07c845502a5 0x22dc2cc863b0462) (w 0x3e613d84b70ace 0x15140a9cc1d0fb9 0x2c022a2c63b0986 0x894369859b092a)) (q (w 0x30446188b8311ea 0xfdc05b81e70f7a 0x3e42a287c30f6a 0x18ec1188b1f0746) (w 0x12dc2b388b70b32 0x5244b740f984f6 0x18ec05b83911862 0x166411880f915f6))) (q (q (w 0x9ec25b8567116e 0x52462e87e88293 0x9ec25b88b7163e 0x30c44c440f981f2) (w 0x159c1e883bb1822 0x1f440f380b708fa 0x1fac2f387b71216 0x22dc25b87f507ee)) (q (w 0x1fda0a4c0f904f6 0xfdc3f781490976 0x3e613d80f90fea 0x12f40a4c8b5175d) (w 0x125458087928a8b 0x22a411285dd092e 0x2dc0f38c3b1822 0x8c42a287cf0f6a))))) (q (q (q (q (w 0x15442b383a3045a 0x524304863b0af6 0x80450688a88bbb 0x18ec05b8b1c8bcf) (w 0x9ec07c86090bba 0x1ef41fb87c28c97 0x12ec0a946a38976 0x9ec2b386a311da)) (q (w 0x151432581538aae 0x3e413d81490bba 0x6760ce81228293 0x1fd22a2c4bb0fdd) (w 0x1fdc2a285dd87ee 0x9ec07c857d0292 0x52622587e081f3 0xe8c2be8aa5163e))) (q (q (w 0xe8c11681488897 0x89424b83d88293 0x79c58086830da6 0x12f40a945458746) (w 0x21940a485990a8a 0x13ac3fc86090896 0x9ec25b80f909da 0x103c38a40f98ace)) (q (w 0x1c7c47088bd06ae 0x208c2b58c590a3a 0x15bc3d68adb0522 0x79c18441498b02) (w 0x121c4ce848c82a7 0x52443e427b8ade 0xb5c090848c881f 0x2bbc08c80388897)))) (q (q (q (w 0x12dc26487cb08fa 0x131c3de4545860a 0x1a8e26387ce8c97 0x314c38f851d0ad5) (w 0x1b4628e84ac8ad7 0x301c472803b02c5 0x1c2623e80fd0232 0x2b0a386c4c70f89)) (q (w 0x1f8216bc2d70236 0x1f1a38bc6b303ce 0x22c414b4793898e 0x12e40114297922a) (w 0x235e5b284b09187 0x103a0abc14302ad 0x103e07c8869116a 0x103a476c22b156d))) (q (q (w 0x2382207c5b70c02 0x4b41c846018a02 0x3e440e886f0fca 0x221c5cb86da8723) (w 0x6943bf48e1825a 0x238247ac3bb0156 0x20cc1fd48e188aa 0xfee1e883bb0efe)) (q (w 0x11241e888f510bd 0x23841fd887c9067 0x174a1c8c0f90722 0x1b4c24a856f13b2) (w 0x273444389630836 0xe6c05b83a303ce 0xfee22a80f910de 0x125647888ed0fc9)))))) (q (q (q (q (q (w 0x3e41c887cb07f6 0x313c2b78c3a87f7 0x21f42d4849511c3 0x3e41c887cb07f6) (w 0x3e441a840f157e 0xfee13b877e8723 0x1c4a1c8c0f90722 0x314c411440f88aa)) (q (w 0x131c01144958b02 0x3c00a86ba91db 0x313415748f18032 0x25bc5fc888e91eb) (w 0x12dc384886c9303 0x191c4c049878456 0x13b427587169313 0x235444882f109db))) (q (q (w 0x1c9438d87190c8a 0xbc61d18ac10b1a 0x21da38bc22b14ed 0x22a224ac865092a) (w 0x17ca4cec7e901e6 0x2bf4140841b15da 0x1e8a4e4c5a91152 0x16a44e487df18a6)) (q (w 0x112424a8c11133a 0x30444e444958c76 0x56425c8494933b 0x1c4c224802307a2) (w 0x56607c8391081e 0x1ecc3c480b71339 0x11240ac878f0f4e 0x5661c8840f0e26)))) (q (q (q (w 0x12e462987a30e19 0x261a24ac7cf0b52 0x125411588d90972 0x1e1224ac4490046) (w 0x5642b984950e2e 0xe444768713081e 0x22443188c2e82b3 0x79c44786750cfa)) (q (w 0x12e43ef44958746 0x12543f4856b0e2f 0x9dc4bf80230c76 0x564207825504e2) (w 0x12543c4440f8722 0x9c44bf840f0f1e 0x5660ac825504ee 0x182c1c88b0d05e1))) (q (q (w 0x2c4c55c42f182b2 0x1c6c38c87c310b6 0x23b4560858d0e4a 0x564305839105e2) (w 0x8ac08c8c2882b3 0x151425d886885e3 0x16a447087e48723 0x22844198626881f)) (q (w 0x1941d1814910d2 0x1f2c1c8839a8293 0x103c2b982710292 0xeec43788cf10fa) (w 0x22d40ac80f90b6e 0x52426280228293 0x54c3e8414982b2 0xec36841538292))))) (q (q (q (q (w 0x25120acc5810306 0xedc514839185a6 0xbd40ac81f50aca 0x11f416b86dd180e) (w 0x1fdc2b78a030b02 0x54c40085a90972 0x131c3db84c50fde 0x1ff401184b70f1a)) (q (w 0x12b20a9c0f90292 0x28a40c1803b0a3e 0x1e342a885ab0b5a 0x174c20d8a9283eb) (w 0x7d42b98b15058e 0x11f408c888d1256 0x12e43db87f7102e 0x12dc1d18153098e))) (q (q (w 0x3e40a487fd0046 0x52447687fc83eb 0x79460942d781f2 0x2d439988910436) (w 0x1c9438c80ab015e 0xb1c2e6858d1226 0x46423e8b150912 0x1edc26284b90fee)) (q (w 0x7d40a9857305ae 0x1ff43f58023096e 0x2a9207cc0f90292 0x65424441498466) (w 0x10ec47141538616 0x7062d681c0832b 0x7d628084430b9d 0x17520a4c4cf0291)))) (q (q (q (w 0x70613585d30382 0x24119c2dd04f5 0x140c167892a84d7 0x9ee163827a859f) (w 0x2f7a0e0c43b0381 0x4240ff42d78a1e 0xede20980dc83ff 0x103e05484150771)) (q (w 0x2e1220ac05d029d 0x15dc5b5449588c6 0x112e2bb844a8a8b 0x20520fac56f03e9) (w 0xea45d045cd8576 0xade15b86108b9f 0xcd2308c4c113ad 0xae412e43358572))) (q (q (w 0x189e1158bc284bb 0x243a368c22b15e9 0x15bc0e047a38456 0x1a5615c86948383) (w 0x1d240ac54716c1 0x139c4f940758aee 0x1c2626987089067 0xb5a178c57705e1)) (q (w 0x12ec49642d789d2 0xdc625d83709143 0x2e1a15ec3890579 0x2b5460948cf8b9a) (w 0x15cc22085d691b3 0x175e13e80c70426 0x1e8a020c04104b9 0x8ac384425d84e2))))))) (q (q (q (q (q (q (w 0x1e8e24085d48e13 0x1282470c3930ea1 0x1c0c28c44a194e2 0x23442a089528a33) (w 0x133c28d8a9491a3 0xe4c23b490f88fa 0x4b426186d89257 0x9fe13f889c8db3)) (q (w 0x116c39580191445 0x131c3e1472b88c2 0x192e262864a913b 0x15cc49f8a270305) (w 0x15642a585d2925b 0x25fe25c882e928b 0x261e41483f31059 0xfdc41e499d906a))) (q (q (w 0x1f0a4ebc8451393 0x27663e587bf07e6 0x275a4f9c3f11069 0x110457349d787ea) (w 0x22f62b588bc9407 0x206e15781db1035 0x22b2506c3f110bd 0x1cc62b885a90e62)) (q (w 0x31603d80c501d9 0x288e2138437165d 0x289e23e84d11201 0x15c41f887951035) (w 0x14da525c60b0866 0xaca0c7c18f030e 0x30120dec2ad037a 0x1dca535c2310c12)))) (q (q (q (w 0x22ea538c4330876 0x16c0c681370ff2 0x354566823d035e 0x19143158223044a) (w 0x23ec2c687250e66 0x50c24987d103ce 0x59c26c87ee9177 0x89406a812500ae)) (q (w 0x163439287330c8a 0x1f440f388fb020e 0x8d62c382351176 0x194c1d586310c6d) (w 0x63411e81370cae 0x2b340d7802110ea 0x2244454822501aa 0x1c6439986450c56))) (q (q (w 0x79c47d858d0e4a 0x245c3b446378c76 0x18dc3ec8b8f0fd2 0x124c07c8143046a) (w 0x23ec52d8636846b 0x15ac4dd48bb83ce 0x1f445ae87e90bfe 0x35445d87890e96)) (q (w 0x163439287330c8a 0x124c2c38235046e 0x22ee1f987fc846b 0x296e07c87f1046a) (w 0x2a4e3fe83f30fe1 0x179252dca5b0fe9 0x22a422a87330e86 0x206c2e982810b36))))) (q (q (q (q (w 0x10cc3d6860b11d2 0x1d7c1fd80f9108a 0x2ade1188c0487f7 0x3e4474860b07f6) (w 0x2ae6591863c87f7 0x1dfa1fdc3fb10bd 0xfec43e8abf922e 0x23a452d8a6b108a)) (q (w 0x1f421fdc0f9046a 0x23a41fd87e514d6 0x27ca1fdc0f9046a 0x2114344864317ca) (w 0x20b24f9c7cb01f2 0x27cc39c4adb87ea 0x211421988bd10fa 0x217c3d680f911d2))) (q (q (w 0x27ce52d83fb046a 0x276607c8be513b1 0x288a573c4331179 0x1e6442488bd18b2) (w 0x22a41408ab907e6 0x8d4474863d112e 0x27cc304857d01f2 0x27644ce4a5b94b6)) (q (w 0xfec07c823514b6 0x9ea4cec9f307ee 0xc0426483110012 0x270425682df06fa) (w 0xc142be847d099e 0x225c3558225024a 0x2f94032863d0c82 0x79c1fd83d10f86)))) (q (q (q (w 0x20b213dc99d13e6 0x8d413d83fb93ae 0x9ee4ce89f301f2 0x3e44cec3f30fb1) (w 0x9ec3f289d78fba 0x2ff42c64235846a 0xdf400a830084f7 0xec16c84b1095a)) (q (w 0x156c2d685ab079e 0x134c23e85710aa2 0xafa01dc43307e2 0xb6419b80150032) (w 0xaec1ea42db85b6 0x140c01d49d98572 0x281201dc1770ba6 0xea435a83cf0716))) (q (q (w 0x27ce1eb87bb0742 0xdec1c082a107f9 0x3b4209835b165e 0x5dc0d2894501d2) (w 0x6963b9827714e2 0x1fba150c30507fd 0x1fd416383f115d2 0x2d2c02183a1079e)) (q (w 0x195c2b8844110ea 0x89414587f10ed6 0x1ccc44889691152 0x163439287190e46) (w 0x104e0f3863b01f2 0x124430b868d17dd 0xa143fc812b098e 0x1ccc33088a9044a)))))) (q (q (q (q (q (w 0x2ac209858d0e4a 0x2b405981e70c76 0x1a209c4930ffa 0x104c3e844918256) (w 0x42407b4413846a 0x9dc305803a81ef 0xf4442f803b8882 0x281607c884511d2)) (q (w 0x9dc52dc60b0379 0x2114220885f1573 0x8dc07c88e90f5a 0x2ac13d877f140a) (w 0x1f5a209c2350826 0x2e3c3f24a0587e2 0x29ac3fa44138826 0x1a944f94ae98ace))) (q (q (w 0x11541468b45114a 0x2ac03284c9057a 0x216c31d80b30ace 0x2ba43e187770882) (w 0x3e41fd82350826 0xaf620983f30b0e 0x159c2c38a6b1525 0x2b4c59743fb81f2)) (q (w 0x16ac26781c10a02 0x9dc5078177128a 0x181c53883fb0292 0x104c2be8567107a) (w 0xaf407c87730f32 0xaf6264829a8293 0x5260a489d70825 0x1e0c3b28ae70eed)))) (q (q (q (w 0x79c07b43fb8ae2 0x2eec53e40f78c76 0x3124392851d0e66 0x16a43fe878d1532) (w 0xffc2b888010bfa 0xc140a483d10ed6 0xec11b8ab88827 0x245c22088630f66)) (q (w 0x104c01dc57107f6 0x8d40a480ab07a2 0x104e1e8830507fa 0x275e3bb83f10ee1) (w 0x624f9c3f11071 0xfc43f74a9381b2 0xec20987f515a7 0x8d40a480ab07a2))) (q (q (w 0x17f40d287f08077 0xec424883d0b02 0x52405580f907a2 0xf44150403b846a) (w 0xfcc0a48862834b 0x245c3fa42358076 0xfcc11a82a18eee 0x283c3f842358076)) (q (w 0x1dcc41e85a901f2 0x52407c82351092 0x22f43e8403b8076 0x3e447587d90866) (w 0xec0a487e90f12 0x2fc20a4c03b0fba 0xe2c29b853509fa 0xf5a11ac6b50d1a))))) (q (q (q (q (w 0x76c15844138756 0x13f66298c5883b7 0x5f2475c12d16e9 0x4b45a94a0f8512) (w 0xf6a573c1e70982 0x14fc1ea4a199432 0x23ac17387bc87ab 0x852576c89107b6)) (q (w 0x159257ac22b0226 0x40c0828337075e 0x2bf6118895c95f7 0x5416180cb079d) (w 0xb6c19b8019001e 0x2baa065c5710a02 0x1282575c5710882 0x12864a982250a7e))) (q (q (w 0x1282589cc390961 0x2b8a250c8d10a86 0x8ac10a48d18526 0x2c5607f810304e2) (w 0x1dda58ec6570449 0xa844314b23922e 0x2d2e57387668543 0x176c5a583fb0ef1)) (q (w 0x4b42504b4b922e 0x22f43ef879116a3 0x15c45a587890f6a 0x10cc46383f10c96) (w 0x4b417384a09697 0x234629088d096a7 0x147c09f82fd0969 0x2d8613b878285fb)))) (q (q (q (w 0x1ccc45482371415 0x2d843f4858f0e4a 0x49454483109417 0x11fc24282e711ca) (w 0xfec3bc8225058e 0x25a41e789d70eca 0x1c9439180ab0e66 0x15c40f3858f0e8e)) (q (w 0x142c4d98a1087f7 0xa443ef87910bea 0x15c41fd8789117a 0x231c48b87310bb6) (w 0x1216262897e87f7 0x12142c08afb1179 0xebc22d83f107f6 0x95413285010196))) (q (q (w 0x2c944718917118e 0x32e21985710b52 0x237c08c855d0429 0x1c7a132c2710456) (w 0x238c48b88d10eca 0x208a1fdc4330ae2 0xf3c2aa83a1169e 0x22a456682810156)) (q (w 0x1c9431587330ae2 0x2eca38fc7191122 0x1c644b289b30502 0xf7e1ef8be48e63) (w 0x1d9626484bd105d 0x1d943de84bb0f89 0x25fe05580d49047 0x2d4a4ebc4611849)))))))) (q (q (q (q (q (q (q (w 0x11241ed4a118986 0x1cc638c87311122 0xa34452868b123d 0x229640b8b928d17) (w 0xdc6450853b06e1 0x1e2214bc12d052d 0x15c455348a194ee 0x2aac17e854e923f)) (q (w 0x247c49685510b56 0x11f43c285710ba6 0x2a26573885894ef 0xa841388bff0fb9) (w 0x1dda150c7f5113a 0x218c2d485d30882 0x1a2a150c2a10ae2 0x2ac5f2468b88aa))) (q (q (w 0xa8444e8180954f 0x22760e988ee8543 0x16962d287bb0469 0x265a555c4d1090d) (w 0x14342d14997824a 0x175e2eb876a8b47 0x12d2589c2df1625 0xb9c3984b4f8ab2)) (q (w 0x2cc056861e96cb 0x14fc1e9849c96d7 0x2e16036862696f3 0x20e25c3c4df1201) (w 0x12e43fb4b8f898a 0x7c41e585649727 0x16a42c0815904d2 0x9a625c877882b3)))) (q (q (q (w 0x1f5a1e5c4c50ee1 0x5225cbc7df097e 0x25d25d0ca270232 0x298c4b3497585ce) (w 0x298e22a837092cf 0x216441682a110e2 0x2f2648b87669787 0x2f245efc9af0f9d)) (q (w 0x1edc54c87191122 0x1ea25e4c7c50f7a 0x164438c88911162 0x192c2c38b4b1416) (w 0x2fbe5a987ee9417 0x1692505c64b1416 0x1942e780d50166 0x2244458870b08aa))) (q (q (w 0x1c64390836b0c8a 0x2d2c2c8886d0e4a 0x219441787f70fbe 0x2f0c3258a0b1026) (w 0x298c3f7436b9792 0xdac30588710fee 0x2f7c3de436b9786 0x3fc10781bc88ab)) (q (w 0x25144ba82c7091a 0xa0452541bd84e2 0x20e428685e30ea2 0x15c448f8455037a) (w 0x166c463858709c6 0x1c64458889104e2 0xdbc2c8872312d2 0x192c5e1836b0866))))) (q (q (q (q (w 0x20bc553891e837b 0x1c9432281bd0f8a 0x10cc32582710b22 0x1fda0dec36b1786) (w 0x192c0de87b717de 0x14341738966837b 0x21c43db87f70fde 0x2f0c32581bd0c16)) (q (w 0x22443d48870837b 0xa842c887191162 0xfc40de420f8972 0xfc442c420f841e) (w 0x6f60de820f06d7 0x1c7a107c7910e61 0x10cc2b888e304aa 0x28945c144558fea))) (q (q (w 0x1c7e10787e88b4b 0x992065c3fb0195 0xf4c19542658c16 0x14344d988dd0932) (w 0x79c1128b2310c6 0x1ccc38d87f51152 0x1c6445888910e4a 0x4945da432b8b1e)) (q (w 0xb9c32284a101aa 0x2e1c2c8882d0e4a 0x23945778a010156 0x46407e82710456) (w 0x1e843fa832b0fba 0x2d8447a432b8972 0x1cc414088010f66 0x163c39287331152)))) (q (q (q (w 0xcac219857110e2 0x1c6444882e7135e 0xb543f743d38b1e 0x27cc2c780cb08aa) (w 0xcac1e9818110e2 0x1c7c13288008303 0xb9c18285910e62 0x32c13287e887a7)) (q (w 0x1fba1fdc4330ae2 0x21c41fd83f107a6 0x60419584330ae2 0x177c1ed43d3837a) (w 0x1c644b288911366 0x99450243fb8b22 0x6041e98a6315a6 0x6f419584330ae2))) (q (q (w 0xf4e1f884848303 0x6060de832b0302 0x21b2195c0610621 0x99406587df17fe) (w 0x216421985710c16 0x6043fb81bd0302 0x32e0c0885907a6 0x32a0c0cb150f19)) (q (w 0x2d7454c41bd8292 0xa84416887107a7 0x1fd4384814888ab 0x5622efc7a10196) (w 0x177c22a41598ae2 0x182c11c85d688ab 0x10cc2c38817123e 0x1eda2ebc455037a)))))) (q (q (q (q (q (w 0x19145f245df97ae 0x140c2c88a770e4a 0x9c42ea864b0a02 0x175c05585df0c16) (w 0x32c22a81bd0866 0x23c417e892c8baf 0x32428085030d76 0x17542a885ab0182)) (q (w 0x182c138836f123e 0x6f42eb87950fde 0x115421980cb08fa 0x5641e988008baf) (w 0x9941278c070302 0x134c2b8847d0866 0x32c22a85d7037a 0x175c0de826515a6))) (q (q (w 0x5662b884550866 0x27ec5d882f90641 0x15541d883af0586 0x2d9c06387768303) (w 0xa842e587570302 0x121c1c88ba101fe 0x11f4268857105aa 0x56451381bd0242)) (q (w 0x32e0ac83f10196 0x148a0acc6350ce5 0x1364258418186fa 0x1c742c541bd85ee) (w 0xa8626784aa84cb 0xbe627584e91651 0xf52190c1270a51 0x8921c8ca8f06c6)))) (q (q (q (w 0x2b405983d38642 0x253425543d583ce 0x241c6074455895a 0x154c49d44eb8c86) (w 0x17f454045298a8e 0x175e2d58adc8b97 0x177e39c88d3111d 0x1c263f880cb0fe5)) (q (w 0x109c56e82770fe1 0x2bac384471f8b56 0x1c262d5871f07ca 0x32c3b9471f8eea) (w 0x1dca38fc7090e3e 0x1c26384871f07ca 0x1f6a13ac2750ba9 0x23a238fc7d901f2))) (q (q (w 0x1af23c8c85301f2 0x1ef23d4c0cb01f2 0x2fca40bc985139e 0x3e43cc48d3851e) (w 0x3e459748dd8f3a 0x160c5b848e994d2 0x247e00480d091eb 0x11162d785a90889)) (q (w 0x253628d82fb1669 0x12824b3c4fb1759 0x1e5a4bac13505de 0xa823cbc58308be) (w 0x7fa150c57d08fa 0x28244a341ff84b2 0x2db42e049858242 0x8c3f949af8b8e))))) (q (q (q (q (w 0x19b437e84fe939f 0x1bf6267848c89ff 0x20ca4f9c9b901d9 0xab2502c5a10b3e) (w 0xbc49e4a0b9372 0x3e4065883c927b 0x40408284b0944b 0x292e3ce858505ee)) (q (w 0x29de3ed80cb0e3d 0x23761f983ed11b9 0x1ccc37a874304fd 0x1cdc2f1427f8d0e) (w 0x4c04447378b3a 0x2fea044c1050202 0x117c47a4a818682 0x2a3e2d78afa91eb))) (q (q (w 0x292c0118a270d79 0x4c006801709a2 0xe145b14a2781fe 0x13c2525c58306fe) (w 0xbac30b44f18162 0x4d417584a295a7 0x2bbe1d383c495bb 0x13042c74afb8162)) (q (w 0x2c561b983028983 0x279a591c28d17b1 0x3fc2534b2984aa 0x129e2448509020a) (w 0xf6a59acb530d71 0x5cc2534b4b85c2 0x7520b9c10501fe 0x4b4112415982b2)))) (q (q (q (w 0x2d7606883e2894f 0x146c27b82db091d 0xca45474b618a5e 0x142c5b04a8f865e) (w 0x2d862ba810501fe 0x22225b1c28514c1 0x25ca5b3c2c909f2 0x163438d88d50e5e)) (q (w 0x136c2b4817292e7 0x3e41f786e896db 0x3400b89010f32 0x136c08280ff0026) (w 0x23743d0490196da 0x2db61f687a091bb 0x1ae45b68b530f39 0x12ec46e817309ba))) (q (q (w 0x240435d85690dd6 0x237600b8013001a 0x270404482fb1329 0x240446e857d099e) (w 0x23763d081010026 0x3400b80130035 0x15dc25b81729203 0x2db61f587a096a7)) (q (w 0x8ac0558be50d71 0x40c2bb88a10436 0x240413781f901fe 0x2db435d87250c8a) (w 0x237440f878d0b22 0x1e3600b8013001a 0xa343d986051395 0x1b72450c2230502))))))) (q (q (q (q (q (q (w 0x272e009800d002e 0x1e543c285850379 0x12e426284c70f4a 0x237440f81050202) (w 0x6f60098017001a 0x9bc36e478d8f1a 0x1af42bc80c70436 0x3fc0818b530046)) (q (w 0x207c3c6879d0f52 0x4c006801711ba 0x1ca43d7478d9202 0x3400b80130f52) (w 0x207c3c686ef0f66 0x3400b801311ba 0x12e45b2858e8e53 0x5c00988dd103e))) (q (q (w 0x272c3948605001a 0x30cc18049018f42 0x15d45478b6096a7 0x2a64390870b098a) (w 0x2d4c25a88dd103e 0x16041e88605086a 0xfc435d89010f4a 0x4c00687a11396)) (q (w 0x4040828729002e 0x2f0459480ea951f 0xcdc2e7807f07ae 0x1bec224845b076e) (w 0xe1c1c583890d7e 0x2d4c25a851b151e 0x1e9438c85811122 0x1aec48084c51532)))) (q (q (q (w 0x414080843507e2 0xf443d3878f02fe 0x237440f87a90f5e 0x18140098017001a) (w 0xeec3d089cb0e52 0x4c00b800d0036 0x131c05b86368203 0x4043cc80230972)) (q (w 0x1e3437788dd103e 0x40600b800d0026 0x6f446e8a27103d 0x5c00681010dd2) (w 0x1ccc45041058026 0x163c0b987250a92 0x5ce2c184d303ce 0x19140bfc0b717c9))) (q (q (w 0x1bee54c8725066f 0x41435d81730d72 0x1e3437788dd103e 0x3408086e9037a) (w 0x4163d08013002e 0xf8a0b9cbcd0f2d 0xa042ad85f50302 0x5e406882231142)) (q (w 0x5c302845f0b06 0x1ccc3d081e70026 0x1e34377858b0e4a 0x207c08086e9037a) (w 0x4c00b800d11ba 0x1ba40de8173020a 0x207c3c686ef0202 0x3400987a111ba))))) (q (q (q (q (w 0x343cc86dd002e 0x1e841f28013002e 0x5c00681010dd2 0x2ffc3d941058026) (w 0x6f43c686ef020a 0x237440f81010dd2 0x4060098017001a 0x13dc34b8c4b0b85)) (q (w 0x5ce2c286ea820b 0x10020bcc41d0b89 0x11245ae41818b0e 0x1b7625b893a837b) (w 0x1baa394c4f90b81 0xb1425b84b90962 0x2d9a3c6c1010582 0x2d430e478f883e))) (q (q (w 0x71429247a5815e 0xa5a0e2c4b10956 0x176c2334297897a 0x404199832d07da) (w 0x15fc16182c116ba 0x16c49b44678202 0x1b762bb86dc8f4f 0x2f64375858516b9)) (q (w 0x162422487191162 0xb1437286dd13e2 0xc9c16182c1057e 0x119c40f828d0202) (w 0x166c0de85e49143 0x40416182c10aa2 0x27e400d41bd851a 0x163c38c88b1037a)))) (q (q (q (w 0x28a41f586bb098a 0x4041938333065a 0x2ec44508467103e 0x404199832d064e) (w 0x179612786b8837b 0x12dc25c81c50dd5 0x40419682c1058a 0x207c2ed84b902e6)) (q (w 0x22a4377417388ce 0x162c3928733037a 0x5cc233881f051a 0xcb422f8bb082e7) (w 0x1b9c08083270666 0xb0c1608b5d02e6 0x5cc37385830202 0x6f6267892882e7))) (q (q (w 0x119e26d85691275 0xfc435e46bb8e2a 0x119c40f84c70046 0x5cc53482bf058a) (w 0x4041998327065a 0xfcc38a48a18b6e 0x228437287a911d2 0xc9c196817314d2)) (q (w 0x119a450c1010666 0x2ec246ec3f511d2 0xcb419988f11142 0x24ea450c101064e) (w 0xfd440f87a909be 0x29a415f82c50aea 0xcb419988f102e6 0x228435c8101064e)))))) (q (q (q (q (q (w 0x4940f380fa9203 0x14a440f839b0f1a 0xafc35b82c508ce 0x1af445086b911e2) (w 0x5cc48088e914d2 0x40419683270666 0x12dc270839a88cf 0x5cc53486b708ce)) (q (w 0xc9c196833311e2 0x1af445086b90202 0xb1446e439b9202 0xccc4788173057e) (w 0x119e0808327065a 0xb435e85791275 0xafc1cd86ef0dba 0x5cc53487a9058a))) (q (q (w 0xcb41998467103e 0x23c426f8101064e 0x4041998327065a 0x8c48086bc8737) (w 0xc9c196817314d2 0xb1435d81010666 0xcb419988f1057e 0x119e2db8101064e)) (q (w 0x1ea447483f50e29 0x5cc53484670dca 0xc9c196833311e2 0x15f449444678202) (w 0x131c25e87150dd6 0xe6c35c8467096e 0xcb41608333058a 0x1baa1cdc101064e)))) (q (q (q (w 0xafc25d84c90bca 0x2ec2233c39b0202 0xb435e84e187e6 0x5cc534846703f2) (w 0x4041998327065a 0x1bac2be81bc8a53 0x119c16082c5166a 0x5cc534839b0a52)) (q (w 0x4041998327065a 0x2e0c19b86da837b 0x137437586b90583 0xb142b4893b099e) (w 0x6f437783a3057e 0x5cc53480f90736 0x4041998327065a 0xcb419984e0837b))) (q (q (w 0x6f435e8101064e 0x119e21a801a837b 0x13863028b650c6d 0x14a610289a30b85) (w 0x207a2f2c50d16f9 0x5cc53481bd0c6e 0x4041998327065a 0x19640d78ba68d77)) (q (w 0x14344df84a317b2 0x14a412b86bb05ce 0x1384373859d134e 0x119c1e780ab1452) (w 0xafc15a86b7058a 0x131401186bd0586 0x1c6c39787250c56 0x2a6438c88b1122a))))) (q (q (q (q (w 0x5cc53487a90dca 0x4041998327065a 0x1bb41cd81bd103e 0x131417383fa856b) (w 0x29a40de881f0736 0xccc193832d02e6 0x93c37542c58202 0x40415f82c508cf)) (q (w 0xb8432a8136858b 0x40415f846689c3 0x181451444678d72 0x1b9c23382e70e62) (w 0x1ae415a86ef058a 0x5cc5348a99098a 0x4041998327065a 0x1bb41cd81bd103e))) (q (q (w 0x10d44bf83ce856b 0x8c35e82c3057e 0x2a643928645098a 0xc9c196817314d2) (w 0x6f440f81010666 0x1bb400d839b00ca 0x8c35e8575056a 0xcb40b98a69098a)) (q (w 0x207c0808333064e 0xf6200dc39b037a 0x1a2c43e41738a76 0xad62bc8aa2837b) (w 0x223a162c9251275 0x29ea193c3a31322 0x28b2199c9030e5e 0x218a1cdc3930732)))) (q (q (q (w 0x284441c446787e6 0x2124233887c8a53 0x129e0f384a688cf 0x2421efc1e707bd) (w 0x17021bcc09906f2 0x18ac4a1465582e6 0x1ae605686568d6f 0xaca35dc60d10c5)) (q (w 0x19453646bd839e 0x21241f288628dbb 0x27c05280e48dd7 0x1bb620880dc813f) (w 0xe8456c46ef81da 0x10fc0d783cf0cae 0x1ccc49d88a9044a 0x2cc392847d0f06))) (q (q (w 0xb5443680ab015a 0x2e3c25c88fb0b1a 0x41c41284b70aea 0x1fa40f381430196) (w 0x1ea607983da8f1b 0x2a3432b881f8086 0x2b4059825904ae 0x8940da8943035e)) (q (w 0x1ccc31588911152 0x1e342c787250e32 0x50c08c87e903ce 0x21fc083882510ee) (w 0x1bac42b88490196 0x95c190478d88ce 0x7fc05680b31143 0x18ac11281b51286))))))))) (q (q (q (q (q (q (q (q (w 0x1fa456f81e70e66 0x21fc083882510ee 0xad246ec7cf0196 0xd9c34a42b5884a) (w 0x1f545688658884b 0x142c11d866b01e6 0xb7c17e84b50306 0xec41eb83d90dce)) (q (w 0x1ecc1e785550742 0x32c43f882510ee 0x28b438c88910af2 0x10d43c1423b856a) (w 0x1fc3c1423b8476 0xb7c0e2848106ba 0xf3c2aa83a107b2 0xe6c11d83250862))) (q (q (w 0x1c644488579056a 0x8ee23e8121023a 0x2f041d484f507ad 0xd84296838b135e) (w 0x8ec163829b0622 0x7e4412887710c6 0x1c64448871b0e5e 0x21b43b1872312d2)) (q (w 0x2914065887f1422 0x2ac5ed81d30e66 0x534092864517ca 0x1634392866100ca) (w 0x1a8c08387cf11ba 0x119c37588570f1a 0x218a11dc8391092 0x8ee424823b07e2)))) (q (q (q (w 0xb4217ec4cb17b5 0xe24211433b8676 0x15a423e86fc8737 0x119e1388b188847) (w 0x61e0c481870409 0x55623e8baf02a9 0x22445ba89d307b5 0xe641c98b728d2b)) (q (w 0xca421c80808d47 0x72e0e5808e8103 0x342373c3ed0fb9 0x1bcc49a46eb80a6) (w 0xfcc38f46fd8e66 0x1f741f687dd0fce 0x1d8e1438c0c8e3f 0x122424683531279))) (q (q (w 0x27743ef478d8236 0xab41d182810db2 0xfcc3da87d70fb2 0x1e243ee86e107ee) (w 0x1d2a36cc7e50c06 0x1f9430182b111fe 0x1b644dc829304c6 0x98e3ed89e10f12)) (q (w 0x3b236cc9b9055d 0x6845b980390852 0x11da282c6970a0a 0x47c16e84390692) (w 0x17b428284891552 0x15a438f85b70522 0x11f4267890f07ee 0x14744dc860307e6))))) (q (q (q (q (w 0x103c4d2411f8f12 0x142421c80eb081f 0x54c34b819b0306 0x14744dc811f055e) (w 0x133c23e83f302aa 0xfdc3eb8a110fbe 0x1c7c2db87890ad2 0x1f6c301857b0bb6)) (q (w 0x1f9413182310f6a 0x7b4190411f8fba 0x1f94373811e82a7 0x98e37387e4823f) (w 0x28c208fc11f0ed1 0x1cf2142c2850516 0x14162f187430dfa 0x17b626481d30a6d))) (q (q (w 0x1c7a373c56913b9 0x1f9408f87e90daa 0x12b402a8b52823f 0xfdc267847d0542) (w 0x47c4ce40558afa 0x7da08fc7e50fba 0xa864d28565082e 0x105e5f2898d115d)) (q (w 0x47e131811f0fb5 0x72a131c4c50fad 0x16c30b41cb870a 0xe9c1e9438580c2) (w 0xa3439b43d38a86 0xbac17189368acb 0x142c52887ec8dfb 0x1f941f58a768f67)))) (q (q (q (w 0x13f2412c5b70e3e 0x160c62a44fd8b06 0x17fc27e48af8bfe 0x209641287dc91bb) (w 0xf1a2e5c45f0b95 0x9608882cb004a 0x2f1a088c2f30621 0xf0a478c47d09a6)) (q (w 0x2582480c0b50b9a 0x24dc1e141cd839a 0x24d61f287dc924b 0xcee189833b0621) (w 0x29fa49ec57514a5 0x724498498d8b5e 0x91e2d485f3048e 0xe424c8c1c7011d))) (q (q (w 0x4944fe436186c2 0xc4429582df029e 0xe4603284c90536 0xada40bc81701a9) (w 0xade1e383c50682 0x267641080cb100d 0x47424481a30435 0x251c15f49a38aee)) (q (w 0x48400d42bf891a 0x2c2a15fc577057e 0x269603284cb14ba 0x1c762c6871d12ad) (w 0x27124adc3b312b5 0x30c00d49af8b62 0x3e43e049cb817a 0xb6c24349d38f7e)))))) (q (q (q (q (q (w 0x1f2c264883493bb 0x15d44ee49e18c96 0x211407c885293bb 0xd6c1aa8aa893fb) (w 0x16d40bd81f686ab 0xe9420e840c944f 0x28b611e8c02881b 0x2244392873310e9)) (q (w 0x141c13a48758e32 0x556267815484eb 0x48410b81f30035 0xa42283c2130aee) (w 0x15d45644a518202 0x88c54f822494a7 0x15bc2fe824694bb 0x24041e44a6d8876))) (q (q (w 0x29ee11e82229203 0x149c24e854104b6 0x24543928733098a 0x1cbc59e84fb0e32) (w 0xc4a53fca990e36 0x171453f8a8f81a6 0x1c6c39784c50b3e 0x1a4c54c872312d2)) (q (w 0x2a3a53fc7d30f4a 0x1f8453f83230712 0x2d9c3918969098a 0x2a6438d872f11aa) (w 0x17e253fc7d317c6 0x2a3e2cd853915fe 0x2a044ab833f16b5 0x1c8c4b4871b0e5e)))) (q (q (q (w 0x2544113433f8b12 0x159c3c849518746 0x1c3625c870c8f23 0x288a535c56714d5) (w 0x18144684a238866 0x556249815491a3 0x2bd2479c57911e5 0x3244c24a9f84da)) (q (w 0xe0e1c18a4a930b 0x13fa525c43b1571 0x2c04044ff89ce 0x179625d85e48103) (w 0x28b24d7c559135d 0x130c36e4a2d89ce 0x1eee4ec87ba8dbb 0xf4a11ac4c90469))) (q (q (w 0x131c3e642bb8576 0x4045c2801a87a7 0x44115807493b3 0x4ec134407593b2) (w 0x2a7c472818302c6 0x2f42bb811901fa 0x12dc4ec81f300ea 0x1d611581010046)) (q (w 0x40403a80730c4d 0x35402088b280eb 0xf141a087250c8a 0xe8c2c6871b11aa) (w 0x2fcc33542699226 0x18ec57046278cd2 0xc1b3895493b3 0x22444598269110e))))) (q (q (q (q (w 0x1632001c58d0e32 0xe8c03a84ed13b2 0x9a6079822680eb 0xd9c4aac3350086) (w 0x2d4057871307b2 0x1ccc01184b90746 0x163438c88910e4a 0x1d6548830500ea)) (q (w 0x1ccc05a80af12a9 0x1c4c3928ae106ce 0x12e431d858d1166 0x1c4e18280230f26) (w 0x79446c407580ea 0x2ac05a80af1346 0x3e43ff47938a12 0x10743fc800292ab))) (q (q (w 0xe8c48983c50682 0x2dc2c6871b11aa 0xe03a8955060a 0x2b8424482d30f25) (w 0x1f442bb8119049e 0x8c25b849308fa 0x22443928733060a 0xc389858d0e32)) (q (w 0x3e403a88b30572 0x1d603a80231726 0x2b0c10d82c71221 0x46412a81e510ca) (w 0x28cc31884b90aee 0x1c4c00180750fc2 0x163438d87190e5e 0xe1d180f90046)))) (q (q (q (w 0x12b203ac2df1165 0x16042ac89610376 0xae626288368377 0x12b2389c60508ed) (w 0x1e4e2c085f5132e 0x2f9a488c00f0035 0x98c2bb81191396 0x161c4f081e503ce)) (q (w 0x49409e813b044a 0xf2c39980750962 0x11f42c0858d0e4a 0x161c08089e1090a) (w 0x1d60018023096e 0x8c07c86d50571 0x18c440886b28573 0x93c08c8b9e8c63))) (q (q (w 0x2e3a408c47d0aee 0xc03a80230572 0x20cc21089568007 0x171203ac6390dbe) (w 0x3b215cc59f080a 0x1da489c43b04fa 0x1fca03bc00b0022 0x25563fe87f10006)) (q (w 0x236a11fc23f14f5 0x236e2c2847d09a2 0x3aa3f1c60b0fc5 0x6bc52349d980fa) (w 0x22a411283d706ce 0x79c44b889107b2 0x1074096842494f7 0x8941ec83d7083e))))))) (q (q (q (q (q (q (w 0x225c44883c51456 0xe8c31f863d11aa 0x20ba548c0b703ce 0x49409682df1382) (w 0x225c448822507b2 0x2e224e0c1e70746 0x25bc15b81471822 0x17c4e086750d8e)) (q (w 0x2dc54884f301aa 0x20dc1d188031062 0x10941eb49c181f2 0x1834156442587b2) (w 0x26a2548c22d04de 0x4b441787ef045a 0x20d44e087d7044a 0x2a7e1e883bb07f2))) (q (q (w 0x2a7c2c389e10045 0x125c46c4a9f8286 0x22cc44880b5015e 0x8c2c6871915c2) (w 0x125e11288031062 0x1b863ca86e10ee1 0x8c437083091071 0x125c41a882d0fde)) (q (w 0x306a184ca9f0f7a 0xc41a83bb0c1a 0xc240f387d70fde 0x125e05588168613) (w 0x1b861c9839914b1 0x21b438c828d0eb9 0x13142e584490b1e 0xc943fb860b08ee)))) (q (q (q (w 0x21a41f5882f0876 0x1d7607c884d07da 0x117423b860b0fed 0x10ec370875d14b2) (w 0x1f7a370c0f9109a 0x1fdc39989f90e72 0x172c436858f0e4a 0x1b8419785ab098a)) (q (w 0xfac1f6882f10d2 0x20fa370c0f9109a 0x21a23aec6e107ca 0x1d7442680cb07e6) (w 0x1b863ac86e1107e 0x1ca23aec3671011 0xd8c54247298682 0x13e451b480986ca))) (q (q (w 0x17142e0823f0322 0x6bc0db84a29167 0x179e0f385e691b3 0x23261d188c91705) (w 0x27e64488b1307b1 0x2574550810712dd 0x2dc1e382c709ba 0x30f4016862b11aa)) (q (w 0x2e0c25d86db0da6 0xb641b83a310e6 0xb443588b91809 0x211c1fb85690f9a) (w 0xb61f683f310aa 0x1f3401682310ffd 0x28de120861e805b 0x20da54fc51d12c1))))) (q (q (q (q (w 0x14342824aa187ee 0x264c34082269547 0x28441f688548d03 0x27e2550caa1005a) (w 0x304431e84cf08fa 0x21cc0f380b702fe 0x20861d1857d1042 0x208438f822d0dcd)) (q (w 0xfb41f98855108e 0x2a8443583f7106e 0xb601687ff1172 0x2252160c3a30581) (w 0x1c9438c8733122a 0x3f447281628e3f 0x21ea410c22b0232 0x29ba44ac02d0006))) (q (q (w 0x2460f49f9825a 0x714494832514df 0x51c4b741c588fa 0x1b6c322862b01aa) (w 0xe8c05b888712c6 0x22544304aa183ce 0x15ec460895c912b 0x1e3440848c18462)) (q (w 0x152453c495d88fa 0xe941d3893694f3 0x297a55cc3c9078a 0x8dc4dd44418882) (w 0x1444094849e9587 0x2b6635f87688253 0x1eae44b88910f55 0x47e2c3811f0fa1)))) (q (q (q (w 0x17e21a6c34d0915 0x295256fc52312c2 0x6b42514ae18996 0x27ac5c14af58352) (w 0x73c17e49eb86b2 0x4ac02e885c95ff 0x2c2e3e986490c2e 0x1f6a2f6c4fb0bd9)) (q (w 0x1f74224845f168a 0x1f9447a8a769653 0x83a59ac7dd023e 0x1f7c08f87e5172e) (w 0x2d4e0308314841f 0x1f725adcc2b1571 0x11ac56c472b8e56 0x1f7400187d908e6))) (q (q (w 0x11ae08f87e50fb6 0x2b662e181890a61 0x27fc41988ef0a16 0xb7c170853b0752) (w 0xa041448283024a 0x2dd41ed83d70672 0x11dc224872b1652 0x11ac3e88605041e)) (q (w 0x98c3eb87d30fc2 0x1c64448871b0e5e 0xfc42c687210e16 0x1f743ed80030fb2) (w 0x1f9453b87e70fd2 0x1a8c3a5446b823e 0xa042f985af0e57 0x1c643ee8b451653)))))) (q (q (q (q (q (w 0x2d8608f87e50b1a 0x2ca62c08b290fb9 0x14dc5c581890e05 0x7b441985c30a5e) (w 0x2ca411382231736 0x1c6c39787d30fc2 0x287c1c387210e16 0x124c2c087250e66)) (q (w 0x11d4236858d041e 0x1f641f8826308d6 0x29dc3f387dd0006 0x1fa43ed811f0fca) (w 0x21d40308b1c8e07 0x2b841898a450a86 0xb843be83d916f6 0x1c6444887250e66))) (q (q (w 0x1c84385872312d2 0x1c0c201872a8efb 0x124c2c08b610efa 0xe1c23a846d041e) (w 0x16343eb826308d6 0x1f6c00187d907e2 0x1f7408f87e50fa6 0x8fc12d420f8fd2)) (q (w 0xf0458589210d1e 0x17b414d80d5015e 0x191439980650482 0x1c8c4b487250cc2) (w 0x1f942c587210e16 0xa443e8446b823e 0x122c2a481150be6 0x1f7422f8789090e)))) (q (q (q (w 0x1a3e3f4820f0b06 0x2c16f80d10929 0xd2416e830f16e6 0x14bc27b868f058e) (w 0x134c3c9894d0a16 0x1c8c4b4847d11e2 0x11ac3da87210e16 0x117c50f83e50fb2)) (q (w 0x1c9439987e90b06 0x47c3f282630b16 0x1f7410783eb0fae 0x1a3e3ee8475070e) (w 0x1d2c35183931319 0x1f7422f868f08ea 0x1a3e3f4820f0b06 0x29fa351c32f1319))) (q (q (w 0x2ae448080af0082 0x47c3f287e100b6 0x1e94349825a8083 0x29fa381c7d305d6) (w 0x1f942c5871f026a 0x10406a8703023e 0x1da421c8b7306be 0x24842e0823f09f6)) (q (w 0x1f5c3c784770836 0x1a3c1f283eb0fb2 0x1cbc46a86450fbe 0x1c943998a1f0e36) (w 0x47c3f287170b16 0x83c22f85830d46 0x502020c7e90fba 0x12d42fa889f09a6))))) (q (q (q (q (w 0x160c28d82fb0f26 0x2cfc3b4414188fa 0x1c9439984770282 0x83c3ee845f0b1a) (w 0x1a3c08f87e50fd2 0x18143e840418082 0x1063ee87e90082 0x2cd40e481c10ed1)) (q (w 0x1043f387970bfa 0x83c3f487dd0f12 0x14d40c581588083 0x21e43f141598a5e) (w 0x2e8c3e8828102ee 0x1c2c38c88b10fba 0x98c020858f0e42 0x83e08f87e5104a))) (q (q (w 0x251425a86790381 0x1e243e888a50c16 0x1fb42c2850b0876 0x1043b487dd041e) (w 0x47c3f287e714ee 0x149c1e089568383 0x1941c8846b01aa 0x19142c2850b0b3a)) (q (w 0x1c6c39787250cc2 0x1f942c5872312d2 0x10449a87d9023e 0x83c44087b4841f) (w 0x83e2c2850b0382 0x10410787b30fad 0x1f943d98262841f 0x83c1c8c041023e)))) (q (q (q (w 0x11ae1f887dc841f 0x162c10780a30fb5 0x47c3f281c10082 0x11ae23582628147) (w 0x1f6c00187d90146 0x28e08f87e5041e 0x83e08f846b0fc9 0x1f6400183eb0fb5)) (q (w 0x47c3f28263041e 0x70402085650fba 0x28e08f87e50146 0x28c3f687170ac9) (w 0x1040e0811f0fca 0x22c42fb87da8147 0x47c3f2858b0e32 0xf0406a41c18082))) (q (q (w 0x277c1c283111166 0x1f5c19f844f0d6a 0x70449a82f70fb2 0xb7c3e987e113e2) (w 0x1ccc289859d0146 0x1c6c39787250c8a 0x1042c5872312d2 0x104146811f0fca)) (q (w 0xc1f887d88383 0x98c1c8820f8fb6 0x1f7408f87e50382 0x98c17b820e8383) (w 0x28c3ee811f0fca 0x1040e08564841f 0x706107811f0fca 0xc3a131c28d0081)))))))) (q (q (q (q (q (q (w 0x11dc1c383130f4e 0x262c2898449089e 0x1f8430582231746 0x28c17d8b9505be) (w 0x25a438c88b10fba 0x1ccc13189df0e46 0x24d43ec858f0e4a 0x1f5c020820f14ee)) (q (w 0x1f940e087e7104a 0x178a0e0c7d1023e 0x127429c820f851a 0x164438c89151162) (w 0x1fb43ef80a305be 0x1f940e087170082 0xdfc0284041823e 0x28e4bb804080a3))) (q (q (w 0x47e5e98ac50981 0x7062b8878715d5 0x98e213843714d1 0x1dd2138c2710081) (w 0x29a219fc79d1372 0x17e21bfc45b08c2 0x29e4285887f0aae 0x11245bc83fb0432)) (q (w 0x1c0417380ab0502 0x21ac06a85a513d6 0x137c2698057106e 0x464115882102c2) (w 0x1ccc3d780fd11ca 0x245444887250c8a 0x1b921c8c58f0e32 0x45c4e880c10272)))) (q (q (q (w 0x8940f282150432 0x1c943998391024a 0x8ac06585790b1e 0x2ddc37241178232) (w 0x261441081690092 0x3f44728117096e 0x8ac06587af0232 0x45e063878081fb)) (q (w 0x45c2bc80bb042d 0x45c0f28b80822f 0x185c11a411787a6 0xaa447f8760846b) (w 0x31c10b81f10f5e 0x15e408b80bb0f02 0x1e1a28006822f 0x78613681e1055d))) (q (q (w 0x9b62c085af0be5 0x15e45008b2b0425 0xe4647c888e868b 0x220c2f1836d0c4d) (w 0xfee33981d487a7 0x211a0a9c1ef02a5 0x1a8a235c855112a 0x225c39c44c188c6)) (q (w 0x1a2c41d45278cea 0x159634588488aaf 0x177a2fbc10717a1 0x117c45745df84aa) (w 0x1a3e12b8acc8c4f 0x1a8e12b85a11241 0x1a1639c86851109 0x88c11f81af02dd))))) (q (q (q (q (w 0x2d3c2fc416f844a 0x8940d785e08dcb 0x94a2f0c1e71152 0x1c060c18a5112c2) (w 0x18a2132c26517c1 0xc4244629816e 0xc3b9470390ae 0xc41f47178eea)) (q (w 0x1bbc072472b909a 0x45a3a5c2730ddf 0x3f642a846b01fa 0xc0208bca251095) (w 0x1864494837d062e 0x5c40d0801108aa 0x15f401b8123019e 0x2c7a01bc4cf08fa))) (q (q (w 0x70c4ad43178c12 0x1224090830a8387 0xc9449d850905ba 0x12ac0b8813f0602) (w 0x186623e8455095a 0x11f41278c171021 0x1b241e44769899e 0x8040568bac8d93)) (q (w 0x1e1e01688608efb 0x9b23c4c37d1329 0x180c55b479388b6 0x1dcc07c87748f4f) (w 0x10e4214800e8f5f 0x20dc0a4882a8f67 0x1ed61fb88628293 0x1ed407c83bb12b9)))) (q (q (q (w 0x135c117856d10ae 0x183411885e68fa3 0x13ac344867d1002 0xfe443b863b016e) (w 0xeec3da87d10082 0x7bc19a47b590ae 0x9041ec83671626 0x1914448869509e6)) (q (w 0x30441e386cf0d8e 0xcd61d1863b0926 0x1f4608382c70845 0x8b42b686bb1549) (w 0x29ea35dc4cf1002 0x18f4084841f083a 0x18ec0bf83df082e 0x2dc07c88950746))) (q (q (w 0x21dc4318c3f082f 0x1f3c35d804110ae 0x29bc4db46bb8f6a 0x70e00581c28f6b) (w 0x1494494832504d5 0x1aea135c47d0b6a 0xbc31045b587da 0x242c408824f1636)) (q (w 0x1886267847d0afa 0x86a2dac5b510c5 0x212235dc1f30182 0x16d643185b507e6) (w 0x1da23e9cb4b1565 0x164c26b847d0f1a 0x164e17483da89af 0x2bf23b4c9a7162d)))))) (q (q (q (q (q (w 0x92c03c47d78c1a 0x1e62b3846312b6 0x18ec1118153044d 0x92e292845482a7) (w 0x3a3ecc51b15c5 0x22820e1c2330386 0x16d23edc63b04b2 0x2b944da47dd8d16)) (q (w 0x147c13547df9376 0x9ae267857d121e 0x1f6e05880b90fb5 0x2a52252c4a50845) (w 0x27123f0c57d136e 0x2d34256413f827e 0x1b543df47e38a16 0x1f9612081528dab))) (q (q (w 0x25e413c8267027d 0x54488413f8026 0x10e42d38429002b 0x5600c80148b4f) (w 0x6623e87b50c31 0x289c0fb817b08a9 0x307c0f983291596 0x15b40e2847d0036)) (q (w 0x11f425241f78afa 0x289c0e244a5899e 0x4741038acb153e 0x6419483b9094a) (w 0x26dc00880890ada 0x15f4267847d045e 0x10dc10685d48f6b 0x23a23f3c88d0a02)))) (q (q (q (w 0x24b42e9851f0b56 0x109c2e48c368fd3 0x2aa4103820d0fd2 0x2d643f382dd0846) (w 0x26dc00880090f6a 0x15f4044847d0ada 0x1fca044c22f099e 0x22430c87f101f2)) (q (w 0x133c11783f90b2e 0x2262be80410ada 0x2b2c10582490ed5 0x12940088a270772) (w 0x643c4832906aa 0x11cc26b81c50c32 0x224373879b0c0e 0x1042b6857d07f2))) (q (q (w 0x1fd2044c5dd099e 0x1fca044c08907da 0x24c2103c7f507da 0x1fd2105c51b08ca) (w 0x1f72044c08907e6 0x10404484cf0f16 0x122458c8212841b 0x7dc0908039094a)) (q (w 0x180c0e283dd05fe 0x11f426786210c12 0x212c1f483ef1212 0x15b42be8493041a) (w 0x7160208089045a 0x7120fbc2df13fd 0x104044822d1352 0x11ac1f788368113))))) (q (q (q (q (w 0x54c27d8842838b 0x144c419420d8446 0x1ef41f787c08773 0x2bc05a88ce87bb) (w 0x7141fa883688e7 0x135e1fb884a838b 0x7e401d85b70292 0xfbc41641498112)) (q (w 0x149c4b7456d87da 0x15b40a44597820e 0x91c280837e8293 0x181c3ce85671156) (w 0x17262ef85d28adb 0x20ec2b388e90b56 0xfe42b685b50c0e 0x7e401d8149060a))) (q (q (w 0x17222eec57d0112 0x7e401d883b0ace 0x147c02a45c98112 0x17742e485ad0306) (w 0x11f430382cf0f3a 0xfe42b685b5099e 0x7e401d8149060a 0x1fca02ac57d0112)) (q (w 0x154280830b14d6 0x133c23e8567059e 0x181c04481f90076 0x1560a4830507f2) (w 0x7e401d85971075 0x2c1c36742cf8112 0xb3c21182c70792 0x106c13189d70b6a)))) (q (q (q (w 0x20ec1fc80b700aa 0xc1404481f90076 0xfcc42540558292 0x7e401d805504c7) (w 0x235455c40558112 0x10bc2218014859f 0x10be1f68ae887f3 0x22ac125444380aa)) (q (w 0x2aa4185835102e2 0x15f422181c30a02 0xc142b3808903f2 0x11f402a83e90292) (w 0x1e400a41c3899e 0xc2c22a85010a4a 0x159c04481f90afa 0x5ec0ba84cf08fa))) (q (w 0x1e602a81c3085e 0x257c2558ae904d5 0x133c23e857d07da 0x7e41f48149060a) (w 0x15602a80790112 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(3,49183545422634542865778531451587936262),(7,119860593524869),(10,14631420108),(12,41875671944172213699557085001547317416),(13,9798992004),(17,66527433515093),(18,841887481435206282696890613797),(21,8458428363555903058663504691134469),(22,138555177050236),(24,8154397711225463095432),(26,108313439240333),(27,616563962926363447370615922837),(28,73753035303672658330419349),(29,1139537711398051893),(32,1474612),(39,13825794191),(40,126457260597391),(42,16980582631),(51,15385147574503235821645),(58,517250301749823220952529400501151098945582),(59,109962438271113),(64,1013422626637512837),(68,16711999540),(78,15975249690491451768851),(79,846763051743076492),(80,102266997989525),(81,869298643609600052),(83,12081062043),(93,106115557138556),(98,8117526762517462917253),(101,139102516093015),(108,9224371956933029240979),(113,631417429234200764237563052180),(115,8117490716677812420753),(123,6287809437951726278513988089298948),(124,16979255381),(125,8120582182),(126,76170222711481080994562169),(128,163),(130,940910600928272299739285790842),(134,1315079681447624741),(135,1315075283132653572),(136,54504960150234700186564868084101873670),(139,139103255052409),(143,66527366201385),(145,810742502202318980),(148,13208337187768711372841),(155,10847144907794660253702),(159,631419243840446822992326140039),(160,93701196901644413802569935),(168,10920940892388331790341),(169,11437458741348236861444),(170,136905171460222),(171,136351857418281),(172,911157118285257446600089124904),(175,4649875532691232542928384145858649373337337902),(183,11437539830331926265893),(185,188024743452742),(187,1139540463197888669),(188,14020088513048997437500),(190,262474118076930293647676858374),(191,1261054629807300649),(192,123159531028601),(193,102266259734690),(195,1387137825576951828),(199,1657381842846064677),(201,119860593524892),(202,9408979022453115682973),(206,851279296895164548),(210,136354474942537),(216,170427658133519),(218,169328347742228),(220,128452426897000134244352014),(221,631425288912419899384035377314),(222,139654620708951),(224,633901772789732092961577214100),(226,138555176222792),(229,16040190086),(230,5172635966768994041551097521520782),(237,9445602264933327036561),(240,9445602264933125693585),(250,1153060609606656157),(251,77380661366797576711749703),(255,11363757328498919055401),(259,16711680086),(260,51177427936563469212387987540404125700),(261,77380661434359820211380431),(262,940928126220072593253959278596),(263,210015244730478),(265,846777897163456660),(270,6936804533563372576901),(281,5132024102214232180264296217116804),(282,4103509997586127048937186982740211572628570116),(285,139649050722388),(287,20804247611),(288,153937332477957),(291,633902378470275654318923940002),(292,8117549263472565567628),(295,127006747828393),(296,9445881505704490721435),(302,1139534413736353961),(303,1819512526996881452),(305,136903560699990),(306,4686036011203349512252),(308,20804526118),(310,9445881510652762874046),(312,139101174472756),(314,9445872497405053116589),(317,8523817013),(319,93998668443485281087635494),(322,4685950410921437724716),(328,1148524020670759074),(330,77380661434346623454322867),(331,1860056472005361705),(333,12101532530700077006889),(335,89464347858003058472853512),(336,628949711360505988119847649435),(338,13577272056596169883695),(346,8302021238598835544212),(347,841824919413315696059228405764),(348,1711436584253612092),(349,767554864027475881299072589828),(350,1477224663142137897),(351,70126036425336046155350150),(352,3800421139085892427817),(353,950348591616016516),(354,9298258019017209553092),(358,170432825974825),(359,1032474032692810695355735900166),(360,1459212463857246212),(363,33551491928950896100589612),(365,119861063303365),(366,954875284611965060),(376,70125519857961785946972329),(377,12027736550504854511622),(378,9408884439714182586569),(380,13208413751161735684166),(382,10921017467326362361892),(384,963883583378350214),(385,1035941177416278150),(388,93700052955779770383769672),(395,9335174032859749425333),(398,14647012054643396198404),(400,262463237744544753136515039236),(401,15053020595190753755202),(403,391859901523525685),(405,12101532526851584983045),(406,932334193106534532),(408,954875284611965077),(409,15385147558008749203492),(410,334876401347877409989312020035731401809940),(411,1950105372794986537),(413,812186592599899355134134648836),(415,963876435814367318),(417,77380661164111953577451682),(418,8560248620288304390308),(422,1044950026273980580),(426,136904701485197),(428,206716307038281),(432,108211478896886720404004943),(436,1657384043480211527),(437,126458133028966),(439,9335178524913699397813),(440,572013783833829449),(442,1153061706366836926),(444,932341889620869256),(447,9408852910117939150934),(449,9408807865323961368719),(450,1787969188669833225),(456,66526158225461),(461,37480611536681379645956162),(462,67707446857794294348103816),(475,122608030015634),(476,314474553006017673191443873838),(485,109961632751721),(489,519972560685230347577418159904106148741164),(490,767554863326387013758646296597),(494,1121488671963938856),(495,328791912607940628),(508,139103053660317),(509,1747423596542001192),(518,15385147559110341468186),(519,74357940935338842264133787),(521,188022797295635),(522,89464347903039054343880711),(523,3911101603528149737513),(529,136904701411492),(530,6936846558568128991572802887286790),(544,9335020892328060952733),(546,9408970004258476425420),(549,1044959371854258309),(556,1139534415481462938),(563,1067465274826399925),(565,138552828133500),(569,56494725384528361937416611274120404998),(573,27112816739),(578,126457259958377),(581,129757942939812),(584,207993875794613580256837255172),(586,1148538315932745878),(587,1261117858102026384),(592,468430991934406694),(594,1121530463137669284),(595,170431214952489),(596,1157564758922895486),(599,32038674249289998237212676),(601,170428463554619),(608,9445881518899636953303),(619,136903560601686),(624,1182078345683406479799258878105598260983160838),(626,13208337187768711503919),(629,15827783844637757161492),(630,229260254863442),(631,13577272056596035665965),(632,14647097636781151133702),(633,153934379515911),(634,1711436585126060123),(638,77380661434342776170356898),(639,4575283464424686731308),(642,38387896273771601955635238),(643,846777897163325574),(644,138554371571884),(651,572024229797994543),(652,311994441502579288907440308268),(657,131407076245678),(659,20737679413),(660,9371846778646071795753),(665,911213333409656503150812930056),(674,1153060607123431581),(679,981897982156013608),(683,117661972291668),(690,139652204519508),(693,9408979015304142626978),(713,1540282755446284295),(714,170436315299878),(721,1720444883556851799),(722,12618969118932506058814),(723,123709890871453),(729,74357940935341591244529842),(730,139654688727166),(741,9408979014756534509774),(742,32039670540121858879045636),(743,22951977047),(746,1153060608667254972),(747,1153060607593504956),(748,1387155418501308469),(752,6287809451552621418574275821060100),(754,13208440770560141221961),(755,93703115367510785950916628),(758,13577366632189015728169),(762,1153061708313116862),(763,169335864860725),(768,9445881522748867059900),(776,10921017483819036778504),(777,1751936540138848260),(778,1769950938648330244),(779,1787965337157812228),(780,41875671944174027125256557386442277032),(781,15237379927543069704211),(782,1823994134176776196),(783,1842008532686258180),(785,15827675737901775355923),(786,4612100396326377136148),(787,77078356178957523251372194),(788,1697907642758242340),(789,3547445),(790,27716370470),(791,21763099903434936109023236),(792,69294386217543248529812264674453372978),(793,3350797),(794,1751958533056086060),(795,4464571480832016187412),(796,14352044320389790793794),(797,67),(801,3514649),(802,3547417),(804,3252517),(805,109962438058089),(807,13577290084189959856173),(808,3186983),(810,114860570999345522154332230),(811,252559716987521837668862312452),(812,13909408048608015351885),(814,2531625),(815,3481897),(816,3547433),(817,14499618272979467206722),(818,563016480049553468),(819,1783483730447679532),(820,14942340130748496445506),(821,1819512527466643500),(822,1842030525603495980),(823,26643054691),(824,27381252195),(827,102770058244436240212721684),(828,1153027620096827559),(831,2150190453584585897409895756611588),(832,328796860880068646),(834,69827377741877),(837,1040471),(838,1783483730447704105),(839,1387177408666705940),(840,119688268305299409180672066),(842,124830667718256849698144343),(843,16913375373),(845,3252549),(848,3252551),(849,563016480049291317),(852,3023177),(853,3481929),(854,8117436686676624883860),(856,3252585),(857,1878068121400131634),(858,14610298737421724516418),(859,238048294379556),(860,2068969203677620443952951140073476),(861,9002970478057132163219),(862,1153027620096901169),(863,9445746397715535364253),(865,1387177408666705956),(868,1481734860644581396),(869,37783433354950489835978772),(870,15385147574503101579341),(872,9408852893623049855138),(874,7822176161817625813032),(876,77378373754329416970027165),(878,1333122119449780260),(880,1139537164662710374),(882,631423777755140872551546732710),(884,963850593599782998),(885,11208417426),(886,121508518387858),(887,6936813527567078408332),(888,2941225),(889,3449191),(890,3481959),(893,544982289055391785),(894,262474421489152474352848510994),(896,631407757643117854173751951514),(897,1144031967324389497),(899,38388006945228844958449744),(900,9445872500154771120212),(901,3481969),(902,126455112474729),(904,1860053722890649650),(905,9408852909568586023105),(906,1117012568181407864),(907,117661972529273),(910,572025880273846364),(911,1697914241036107814),(915,38387896242240905932324934),(916,1711436586065436741),(917,1035945576267456614),(919,3416445),(920,113950704380119625503531078),(921,3547447),(923,4686036011203483729982),(924,20804788277),(931,4464580473187864035348),(933,58337533764410334763958412),(935,544992733543440404),(942,1720444885033148487),(945,21104029996757394931255398484958101548),(946,126457259827241),(948,517249969381982002508687944186045084901422),(951,828761848581095571),(958,762591013689665897835383816198),(963,16913473660),(966,76171329691788978980987013),(967,14021056788617746817097),(968,139104664338552),(969,9445881510652964200638),(971,1148557008301646014),(973,9408961008055076266168),(975,544992733677658150),(977,9445872504552885289125),(978,1824004582758588422),(979,9408961008055008895145),(980,188022327394367),(981,227054990180414),(983,139102583947420),(984,4464580462741496823816),(985,1013431426018943109),(989,14648255077280830267396),(996,1711436585125765173),(1000,136904700370981),(1001,6936846556150277352340245801615364),(1002,14942340133497879494722),(1003,1121531562246545577),(1004,9445881510652964102334),(1005,309517049491786097645614063637),(1006,139654688727127),(1007,77380661164109754352812177),(1008,5172631013196961028825171740655750),(1009,93700827863180148449730671),(1010,93702081674243332295196713),(1021,15237452008780970213426),(1026,34088887427092),(1028,1720444885033164879),(1030,792713258406576209),(1034,74659729605326637284892836),(1035,1261117858101985300),(1036,126033652911562739270451205),(1037,5192923329947298464133601450803345),(1039,1540278905544695815),(1041,126457260343401),(1043,1657456061760471088),(1049,37782953658532082238308398),(1064,16980353131),(1070,732948758678933967724783665156),(1075,616563963369094323334083297414),(1080,17249050750),(1082,207263780380679),(1089,1720444885033271358),(1090,210015244755038),(1091,188022797295701),(1092,114860497212369227316109380),(1093,2150158270771006118243477641109550),(1095,169330495422517),(1096,3383639),(1097,31435281412784490321313800),(1098,138546787311701),(1099,3383607),(1100,2547993),(1101,18858098738),(1102,2150158270771006118241827769663529),(1103,1153061708313116883),(1105,210027525693534),(1106,16980090932),(1107,13577290084189758627888),(1108,20804255797),(1110,9445881522748330311893),(1111,77078356178955873983930530),(1112,3383679),(1114,8523538517),(1115,17249050873),(1116,17249017980),(1117,123709353885816),(1118,77078356151939224357576866),(1119,3800443658184346378260),(1120,1148554807130529916),(1121,66527366406229),(1122,9408979025203170083004),(1123,1148557007965921461),(1124,3800421139085892550676),(1125,3121461),(1126,13577348634285194215472),(1127,462804790350056340991316879557594156417028),(1128,1148541613930717359),(1129,210015244730415),(1130,3416405),(1131,76775866388575340004229286),(1132,13208337187766832455727),(1133,127008023060646),(1134,9408979006508989161634),(1135,9445872513898734166197),(1136,1013424829016637512),(1137,9408979022453115945148),(1139,136905774579798),(1140,9335034403677772824780),(1141,1860043277261791273),(1142,66526292647977),(1143,262470492037476332793191841836),(1145,959370087072440467),(1146,1148557009174143191),(1147,3088693),(1148,2531449),(1149,66524010545172),(1150,1153060607526084765),(1151,869296994543485073),(1152,841831266642862133021472489478),(1153,3416373),(1154,25692699239112873404039188),(1155,3514709),(1158,3449209),(1161,9335065910729531097228),(1162,3383655),(1163,1148557007496159389),(1164,1531270607113969684),(1165,1148557008301629628),(1166,9445872513899069612189),(1167,10134634629),(1168,563017031751532604),(1169,1391681012522254396),(1170,56494339984085082871243868794341441542),(1171,1099005867595538637),(1172,74357498236005667501834374),(1173,9445746397716005118097),(1174,77380587498728999716487330),(1175,3449161),(1177,869298094524989503),(1179,262470492295739760873408970758),(1180,262470492258846274375257702404),(1181,9298258019017209512132),(1182,990910129817288852),(1183,1139514621721690274),(1184,9002970490152766119957),(1185,169328817643556),(1186,1153060608063275196),(1187,1044959372659425413),(1188,170428463489062),(1189,9002880403865561612461),(1190,9408884439714182652111),(1191,3514711),(1192,391859901523542054),(1193,391858252256002086),(1194,136353804878016),(1195,1711437685778645084),(1196,1531278304836354068),(1197,76473634987712128990503090),(1200,1148555905367113890),(1201,423386199231971366),(1202,207263780880446),(1203,51177813408810595619684113652467777542),(1204,3514697),(1205,114860497212360430753120276),(1206,1860055372158091323),(1207,169330495365156),(1208,20804427814),(1209,4612231013362102345748),(1210,57181517570055),(1212,851279847053607069),(1213,9003056067342383816868),(1214,1387155418031472676),(1215,18791702536),(1216,11364509447229077258244),(1217,153937332576264),(1218,1044952223887827077),(1219,136902620119112),(1220,14316060556616643444740),(1223,20804788262),(1224,113262516625542),(1225,1333105625097642022),(1227,20805312679),(1228,20804182054),(1229,633900261816965561004399951992),(1230,558512880086581315),(1231,7674638263315883761806),(1232,6247586339162665093793586960834610),(1233,8560307163234766790804),(1234,544975691784421417),(1235,1711436586065240109),(1237,959367887847833733),(1238,202317321011248),(1239,77078282306397989200248994),(1240,13208364209916567248966),(1241,15237506058024617959494),(1243,4990064567963310287404148496597126),(1244,869298643609600157),(1245,77380661164111953577394321),(1246,1116998822943662200),(1247,1720444884832018526),(1248,75263011360500051603791913),(1249,8117414164280441471121),(1250,631419243840446821342454792354),(1251,12581147876616525348872),(1252,136903426383956),(1253,99516339626118),(1254,423388948346871828),(1255,963875881494577237),(1257,1139528367697362984),(1258,77378373727307819205804189),(1259,1148557008704381135),(1260,8117414164280441520273),(1261,1657385142991953997),(1262,8707908162163903733966),(1263,20804255763),(1264,136352864993385),(1265,4464580466589988864008),(1266,1315111018065862660),(1267,4612231011163079073852),(1268,119989097659022580941733892),(1269,544992185599803465),(1270,9445881522747390746814),(1271,13577272069241694453807),(1272,4686036011203080994878),(1273,66498041305732462637383820),(1274,1035937873579024425),(1275,1099002567047020653),(1276,262474421378472006061092315156),(1277,9076843046387410083975),(1278,1139547059529613432),(1279,77380661366797577248817318),(1280,1022420481855627428),(1281,9445872506201683009693),(1282,4612240021110173220910),(1283,77380661335254237378371750),(1284,1022418282630906004),(1285,77378373754333815016538269),(1286,136353737678968),(1287,262474118261451777580300820486),(1288,56630687899689),(1289,6004316232610902849048475720794116),(1290,25300549685),(1291,102763306907251396152107028),(1292,31435539689723368883929096),(1293,1720444885033402430),(1294,93701196901654860773703730),(1295,11438134387408771989627),(1296,1130537662727880868),(1297,1139534415615606868),(1298,139103254290519),(1300,119860593524928),(1301,170427658084359),(1302,490926998093725742),(1303,6494033123002691993736),(1304,3910984495093021786156),(1305,208924121587772),(1306,1747430194417139756),(1307,123622995615119365424431110),(1308,1153027620096835647),(1309,1711436584052031547),(1310,9408965508355497582782),(1311,1720444884831576111),(1312,9408979022453853921468),(1313,1139542110049312935),(1314,20804149295),(1315,262470492037476332793527386156),(1316,25300205576),(1317,76473561115149296941154461),(1318,77380587498735597255950484),(1319,18858582120),(1320,140200686117036),(1321,9224480049370997866674),(1322,12101532530700077023273),(1323,544758000333963606812479692934),(1324,1035947774888738918),(1325,626471412655424642681423724706),(1326,11438305440068817715206),(1327,8117535783463230546077),(1328,1720444884026376251),(1329,69825901289545),(1330,1117003217701371944),(1331,1711436584052285500),(1332,981902380337037398),(1334,77078356160943125211398301),(1336,139103322218580),(1337,7464832944337719897384996473012270),(1338,1400689311490039870),(1342,9445881521099197178046),(1344,12101532537847171063878),(1345,968389929234120836),(1346,1720444885033402462),(1347,8117490733720443977873),(1348,1035951067718131753),(1349,170431214927879),(1350,51509735027119074660946957828498800644),(1351,7261734061884462672133291944763462),(1352,9187491964739139313821),(1353,75566055071188231870718099),(1355,188024743510103),(1356,25233924169),(1357,1099002564899086405),(1358,1612345298024783945),(1359,9408970012505484394658),(1360,423386199433322537),(1361,4686022491058282676262),(1363,153941627707433),(1365,9003074084491081883844),(1366,1540287703718486089),(1367,9408852908469007302810),(1368,1657421977034260584),(1370,10810269458237556883522),(1372,841831266642862133021270769670),(1373,572025880273862718),(1374,1531276106215890964),(1375,9408979024651333673080),(1376,8120885315),(1377,5192928282915385278565852869050513),(1379,563000536660934709),(1380,9224480056519031406770),(1382,169328817643540),(1383,66527433310261),(1384,8255381566),(1385,119989687954832939647385604),(1386,22951944259),(1387,2150190453584401461496005454520324),(1388,940945655644529072869722619949),(1389,136904231788616),(1390,13208364209916567166983),(1391,5172623584951930275257692554887330),(1392,12101609091893742321705),(1395,66527366127657),(1397,9445872513898264404125),(1398,15237911417175453450327),(1399,1531274456545263635),(1400,15053034108739421585474),(1401,20805312562),(1402,13208337187766832341039),(1403,1153060607593390268),(1404,1153060607928934588),(1405,1531274456545533971),(1406,1153058410314866857),(1407,10921269695295451897892),(1408,1878068121400131637),(1409,1544801748974714930),(1410,262463237744567271133242507268),(1412,24092491814),(1414,123157382602773),(1415,572025880273805374),(1416,69827377963111),(1417,93700827863180148449271858),(1418,1035942826683719814),(1420,138554371571901),(1424,66527433515075),(1425,210015244755047),(1426,1148557009039925461),(1427,1319612968828518444),(1430,1720444885033345118),(1431,981901280825409620),(1432,8301958157414907936913),(1433,138554371514557),(1435,14093884496541143916583),(1436,314468809833471633322033012780),(1437,1747420847360221188),(1438,1711436585126027349),(1440,940933566386332923277360046150),(1441,15089819494550180372486),(1442,227055460081726),(1443,15385147558008279416877),(1444,16040902799),(1448,468430991934406697),(1449,12101532530700077006853),(1450,25233924199),(1451,19931742246),(1452,1139538264241643693),(1453,841883855432555732500256202772),(1454,74357129229057803179671686),(1455,18791604244),(1457,210015244632123),(1460,25233924137),(1461,1842008535035191302),(1463,10920940922624901677063),(1466,227055460081702),(1470,108202919607636519910301769),(1471,4464580494630958309396),(1476,20804059155),(1478,911225422667852648344994775088),(1479,1144024264971591785),(1480,572025880273813598),(1484,9408852905719624155286),(1485,1657381842846081063),(1486,9445881507354093674697),(1489,1720444884764966974),(1490,1112492474403037348),(1491,2576128491667288936085707345477676),(1492,1022438075987951764),(1493,108202698242201285311119367),(1496,123159933731020),(1497,1153061707239112815),(1499,15238406781248694181926),(1500,544996035031523369),(1501,20805312565),(1502,116558701961237),(1503,1067474069576982676),(1504,32039965719555534293139522),(1506,13909417055807135875151),(1509,22885687349),(1511,1396172513494868009),(1512,169334790332452),(1513,170431215026217),(1514,25301082150),(1516,1720444885033345086),(1517,10920940906132697063460),(1518,69827109388326),(1520,1711437685778645052),(1521,1842018981268070406),(1522,153936527171604),(1524,1531292598890307652),(1525,153937332297736),(1526,572025880273862751),(1529,1720444884831682607),(1530,99135754550044025355272200),(1531,11363685274753373192237),(1534,25301082165),(1536,1657384043480211504),(1540,9150598491985956544632),(1541,9150598490336890331256),(1542,2535563671855448907461402672087084),(1544,11474352243242302980116),(1546,1720444884026376243),(1548,1612345848116297775),(1549,9445854478608161480873),(1551,623995532835135331207757758596),(1553,12654934852911363571719),(1555,9408956494009484279928),(1557,153936526999559),(1558,32039744336098754963087380),(1562,9298226487221271371924),(1566,9482387620504831451221),(1568,1481744757793030224),(1569,1144050652847726677),(1570,9335169517714511872120),(1571,463918595878305799),(1576,4575269946479180365861),(1579,9408979022452780179613),(1581,3911101603527680049205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596745 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6344864301a9 0x526215843d0029 0x22640bf417b917a 0x1ce2125c2250387) (w 0x225c58941c38386 0x79c193888f0cea 0xc2e1ca801484d7 0xe563df83270f81)) (q (w 0x24141e283410849 0xe8c5158abd10b6 0x225c05b81e71542 0x19f448386751122) (w 0xfd44e4442592de 0x1ac42668c3c8857 0x95c3fa866715fa 0x8940d7826b04b2))) (q (q (w 0x1f0c6088c2d08fa 0x161c21580b710b6 0x79c31d857d0926 0x1540e283f709aa) (w 0xfdc4258089060a 0xfbc26b41c587de 0x11f416383348857 0x1094083885b0846)) (q (w 0x2242be8493016e 0x71418283f709aa 0xfd41fb883d0856 0x180c1188342838b) (w 0x7141f6882c866b 0x41c29382028687 0x1e342da8c1f094a 0x7140f382310f4e)))) (q (q (q (w 0x22405b83bb00aa 0x108e267847d0ad2 0x1aac4b787d10621 0x22431f86411206) (w 0x19f4321817e884b 0x2241a184230f86 0x5fc26484248857 0x307c004892905be)) (q (w 0x10ac4b78107094a 0x1542be87c300ca 0x2241a183bb038a 0x108c267847d0ad2) (w 0xfa441e434387da 0xfb43fa834307da 0x240ce80ec8687 0x12941aa89b7006e))) (q (q (w 0x7e400c86190872 0x1dd40e280550112 0x11f42b483f30686 0x18342be8afd099e) (w 0xd0c42583430fe6 0x1fe419a87dc806f 0x186a0cec03704aa 0x3dc3dd83ab01ea)) (q (w 0x199c1ea83df0216 0x49c45488910c76 0x3d60f38897044a 0x2f0219ac3f31081) (w 0x25b419d83a905c2 0x1874309847b0d32 0x42c2e284f9015a 0x16842ec87c9159a))))) (q (q (q (q (w 0x28ac07a82570d86 0x1cbc44b86ab03fe 0x18fc31e86411206 0x132403281e70c76) (w 0x108e14188a88687 0x11ec5814425912e 0xea415c861d07ae 0x1b7c19d842105d2)) (q (w 0x53a215c5c50d32 0xba40958a550a5a 0x1f2427c842b0c26 0x1094396865b0d4a) (w 0x79c31d82570b42 0x2b40bf84c900ca 0x10961a18be50166 0x1a6c30b82e90675))) (q (q (w 0x196c352814f0d1a 0x19431d80f50642 0x19745ed433b8992 0x13240e9810903fe) (w 0x5fc056833a8857 0xd0c2128be50166 0xf7a19dc1e70856 0x210425280b7020e)) (q (w 0x133c42d83f30032 0x124c0a1833b0ad2 0xf440e280550afa 0xcd200cc089006e) (w 0xdc2be819d04d6 0x11f4267885b0112 0x219a0cec1010f8e 0xa24092817d007a)))) (q (q (q (w 0x30b4112825904ae 0x1fc405b8c1104d6 0x18ec2be849307e6 0xdc1e881c503ce) (w 0x11f43fa87b70112 0x1a2c01b426b899e 0x10e41aa89f2866b 0xfcc60f80cf0ece)) (q (w 0x14743e180110012 0x16d40aa87a70fc2 0x15404481f9066a 0xdc08083d1038a) (w 0x9ac267847d0ad2 0x11da008c019033a 0x27044c340198732 0x4401b81c50112))) (q (q (w 0x20b43eb87ee806f 0x71401b87bd0afa 0x4602a87870022 0xde12c8bf70b85) (w 0x1560f381ff01e9 0xb5a044c22f0081 0x3d62988537067a 0xfb441480f91055)) (q (w 0x3044184415587e6 0x200c60d8041016e 0x20a43f7860d1062 0x6761f983ed1056) (w 0x71639c828d14e9 0x102117c70d0e6d 0x18d44c4426b84de 0x13ac09982cb0cfa)))))) (q (q (q (q (q (w 0x95c12c89531192 0xe541d18895016e 0x1f1c3dc87bf13a6 0xc263e082e703ce) (w 0x1df219ac22d0081 0xfb4184433b84aa 0x443e2822d0082 0x38a116c7bd07e6)) (q (w 0x10454887df092e 0x1b6c32287670612 0x1f0417383a307b2 0x1e143de822d07da) (w 0x1efc30680110f8a 0x274a071c3f707e6 0x8b61f987cd07da 0x38c3e783f30da9))) (q (q (w 0x38e1f687c1045a 0x2602116c3710f79 0x23fa184c61d0c9a 0x38c3e143438b62) (w 0xd5630189ba81c7 0xdc60998b091831 0x95413783910081 0x1ef457684e0872b)) (q (w 0xa921efc7c70f72 0x2cc06a42a5948a 0x4cc113406180c2 0x1f140fc8a310512) (w 0x6444dd8141046e 0x24842e08749047e 0x1c6c399872f143e 0x16344dc85830e4a)))) (q (q (q (w 0xc3e688d10f82 0x1efc20d843b0b4e 0x1e143e386bf08ee 0x1f2c3e187cf0c0a) (w 0x164c1ef414181c6 0x2dd414485cf07b6 0x1c643de8b451122 0xc3df858d07e2)) (q (w 0x117c2a787c10672 0x504224845b08c2 0x38c3e587c30f9e 0xf7e23687c28283) (w 0xabc158826f046d 0xba45cd817c846f 0x89c2d2818503da 0xa04148822312ca))) (q (q (w 0x106406d88ff046e 0xe4c2a785af075e 0x224438587490732 0x1c9438c87210e66) (w 0x16343e087bd0c96 0x1f1c21a83e507e2 0x1f0c3e786050f0a 0xf7c1c380e30f96)) (q (w 0x84456442378282 0x1f40768ac303ca 0x23fc4dc89d50446 0x36c28e82810522) (w 0x106426085f30bde 0xe4c2a783b30b5e 0x1c9439987490732 0x11c41f5864b0b1e))))) (q (q (q (q (w 0x160c1ef86050f0a 0x1f2c3e180030f82 0x8dc3df87cf01c6 0x1efa0a0c7670282) (w 0x1a2c3e042118006 0xfac3e142378282 0x2440258b1484df 0xba6028807d133e)) (q (w 0x1f2a062c43f0189 0x8461fb83f10422 0x102063c0c70081 0x152451041f383e6) (w 0x109657b801487bf 0x10ae394838b0629 0x10be367873512d5 0x1020d8c1b10371))) (q (q (w 0x44c02041b984f2 0x85610a80408227 0x10210cc2190081 0x9840204217842e) (w 0x86e10d804084c3 0x102109c2130081 0x7e4067421d843a 0x9e62bb8040819f)) (q (w 0x102061c0c30081 0x30402040bd817a 0x32606480408183 0x10221ec5730081) (w 0x8ac02044438af2 0x7c60f880408457 0x102133c2670081 0x47402041198232)))) (q (q (q (w 0x4860908040823b 0x102091c1f90245 0x25e4020427d84fa 0x29e0fc80a688ab) (w 0x102230c93f0081 0x2824020446d9402 0x11ee3b7804088e3 0x10224bca5f0081)) (q (w 0x2ec02044a5918e 0x133652680408177 0x102267ca430081 0x1ab402044d5923a) (w 0x149646f804089c3 0x1021b7c36f0081 0x23f4020452794ae 0x15162a280408adb))) (q (q (w 0x2c322b9cba50081 0xa54020457783f2 0x93e1278040852b 0x1022bcc6d10081) (w 0x2054020425d84ba 0x164e5ac80408afb 0x102178c2f10081 0x7e401d444b8896)) (q (w 0x165e49680408077 0x1022dac9850081 0x119c02042b5856a 0x1726479804088cf) (w 0x13b215fc2bf0081 0x268c02044ed83f2 0x17764e580408bb3 0x102283c5070081))))))) (q (q (q (q (q (q (w 0x244c02045df9356 0x110622080408c0f 0x10207ec0fd0081 0xd1402041e183c2) (w 0x186635d8040868b 0x1020fcc1f90465 0x4fc02042338fbe 0xc5e18b8040827f)) (q (w 0x20fa020c94b0081 0x214a310c8450022 0x10ec38b464b9886 0x2e7439c87028cbb) (w 0x1a6e3058af68d33 0x95434d85d711d1 0x1ccc32e86990722 0x182c41d858d0e4a))) (q (q (w 0xa5c25a884c8d33 0x11dc224837b0702 0x23a42cb838f0cf2 0x1f043ce85010a06) (w 0x9c44a285d504ba 0x182c29285ab0aa2 0x1c6434c84a50e06 0xff214bc65d0b1a)) (q (w 0xf4a14bc2970b0e 0x78c3aa465d957a 0x1c0c3028af3055e 0x79c1c8825504f6) (w 0x20ec2c687250e66 0x1ba42ee847a8cf3 0x198c3298137007a 0xe5410e8bd9089e)))) (q (q (q (w 0xdb42a186cd0e2e 0x220c11182270366 0x1ccc405884f0bc6 0x1c64458871b0e4a) (w 0x8ac0a1883b0b1a 0x19e42bc87030b3a 0xa3414b846b0f3a 0x1e7433c85790e06)) (q (w 0x87650a858c826f 0x41c0e982fd1719 0x7b410d8c0d1066 0x1c6c318827903ca) (w 0x1c2c39286610e32 0x198c360858d0e42 0x1074405841f109e 0xefc055826b098e))) (q (q (w 0x13cc51b447b8f82 0x2f6410e847b13be 0x1c94322873317e6 0x167438b81370f82) (w 0xa3444184570646 0x107c2c687191162 0x11ac41d841d1016 0xc4a10ec84f052e)) (q (w 0x197223dc8090eba 0x16744a482570fb6 0x28c22bcc8830322 0x15e411f8191109e) (w 0x255c27c828d17e6 0x213c2ce821d0b8a 0x1ccc14b846b1016 0x1c6c39788d50e4a))))) (q (q (q (q (w 0x20ec2c687191162 0x8fa10ec1370f82 0x15e62c687250e66 0x213c09388a91461) (w 0x1f042c687250e66 0x89c0c88579026e 0x15e62c687250e66 0x11ac2bc8ad10b81)) (q (w 0x163438d872f052e 0xc8c2638c008af3 0x28c40c482410c3e 0x22a4111823f03de) (w 0x202c427812b024e 0x1c2c39286450e66 0x4dc3e0858d0e42 0x15e42df841f083a))) (q (q (w 0x89c41d829708d6 0x15e62c687250e66 0x170c12084fb02a5 0x11ac427857915a2) (w 0x1c943228733052e 0x20ec2c6871b0e5e 0xaea2bcc1370f82 0x191412087330506)) (q (w 0x186a318c58d0e4a 0x187c5f1866d048a 0x13ec31887110ce2 0x1c6c39787190b86) (w 0x163439286450482 0x16e44138a7c848b 0x213426382450b36 0x4ac09681af043e)))) (q (q (q (w 0x1c84385880b109e 0x87e0e782810b1a 0x184a122c4c71425 0x9140a7864700b2) (w 0x14f40f785c3098e 0x73c120821f044a 0x202c38b826b055e 0x1914399829708d6)) (q (w 0x1c6c39787250cc2 0x4dc3e0883b0b1a 0xa0410e87030c0a 0x13ec335421f8af2) (w 0xf1409581af0f4a 0x14f429d85a1044a 0x213c10f85c50b8e 0x1ccc14b846b1016))) (q (q (w 0x1c6c39788d50e4a 0x4dc3e0883b0b1a 0xefc359421f8af2 0x16845a189210ce2) (w 0x894190812b025a 0x2b3405c80b103fe 0x202c427821f03ce 0x1ccc38d829708d6)) (q (w 0x20ec2c687250c56 0x2c02058c1370f82 0x19bc08582bb142e 0x9643ed866711f6) (w 0x1c6c46a87250e66 0x6ea10fc12d0b1a 0x17c44ff882b0632 0x6140c6850b05fa)))))) (q (q (q (q (q (w 0x213c2df8a310a62 0x1c94330829708d6 0x8f42c687210e16 0x1e742638581039e) (w 0x95409b87c1055e 0x1c0c30285790502 0xd9446741bb843a 0x14dc29882fd015e)) (q (w 0x23540c8818d12e6 0x9040dd8a31098e 0x1e4c5348339043e 0x4b40d7884d0fb2) (w 0x202c42781250256 0x1984322829708d6 0x1c84385871b0e4a 0x4dc3e0883b0b1a))) (q (q (w 0x95415781cf047a 0x18142bc82810162 0x28d20ddc21d0e06 0x52c02c818d0c26) (w 0x7bc12084c7029e 0x73c0dd822503ce 0x2c412a823d055e 0x198432287331016)) (q (w 0x1f0441d858d0e4a 0x8743818605026e 0x23ea058c5790502 0x81209bc0b90216) (w 0x18ac38d80b91032 0x42410241bb8e4a 0x10b421f8014843b 0x79c3168674843f)))) (q (q (q (w 0x1e603c8224848b 0x92e09681e70495 0x20ec12584d71055 0x1f04008884d04c6) (w 0x239a125c3350462 0xa5e008884d038a 0x141218cc2770ee9 0x143425e812d0502)) (q (w 0xaaa1b2c011109a 0x174427b83651562 0x1c2c24f85390632 0x18244cc86870dea) (w 0x239c286829710aa 0x15a4096824b0aa2 0xa5e008884d097a 0x2152155c60d1095))) (q (q (w 0xacc140831917b2 0x1d0c4c981cf0562 0x266434387330cbe 0x20ac008884d025a) (w 0x92c155859909b6 0xcfa18cc569052e 0xcfe15882b30526 0xcfc0e78b571325)) (q (w 0x20ac18c885703ce 0xa5c155859909b6 0x44426812d0496 0x292c42542978ad2) (w 0x1e740e288550557 0x151c008884d0496 0x1dd218cc77511ce 0x1e443ce824b1496))))) (q (q (q (q (w 0x1f5c425433f8b0e 0xa5e18c82970f82 0x13d411e8a3f1115 0x1cbc1328bc50a62) (w 0x1cdc390870b0e36 0x196438c88b1150a 0x292a18cc59d0b16 0xe3c18543658f22)) (q (w 0x7c4133821a8617 0xc8420a861c885b 0x13ec59389e4882b 0x288c21e88e289af) (w 0x1a2c138884913ae 0x13d641d883f0076 0x160c2d784630bdd 0x151e07c88948a0b))) (q (q (w 0x15e600884c50ff9 0xe2c2e689370655 0xcae1d283a70712 0xb1c1658309049d) (w 0xcae1d3832b061e 0x2604323865114b9 0xb1c165824f03ce 0x1fac3db832b078e)) (q (w 0x18ac39984930ff2 0x1c8c4b4871b11aa 0x163c39286451856 0x2f9400887fd098a) (w 0x13142c787250c8a 0xcae3f780110ffa 0x229449b8a670ffd 0x2b84283838904aa)))) (q (q (q (w 0xf0412787b70472 0xbfc16f87f9058e 0x1c8c4b4871b0e5e 0x443fe84c50b1e) (w 0x2dc05582f70fde 0x1fc30345b9815e 0x1a4420187ff1452 0xe241c589010646)) (q (w 0x185c2dc830f0e9a 0xbec3fc87eb17c6 0x1c8c4b4871b11aa 0x2ac3f784c50b1e) (w 0x1dac05780b5016e 0xbdc00887fd0656 0x16e61f287f105be 0x6ac12181d3164d))) (q (q (w 0x89c11289e310ba 0xb1c12787b70256 0x2d42dc805b0622 0x19844b4832b016e) (w 0x163c39287230e66 0xb7c3fc83e50fe2 0x1fbc00887fd098a 0x1c5c3bf405b85ee)) (q (w 0x6ae531887c816b 0x5d43af89bd145d 0x93e0ba874a8487 0x2312195c46f07c5) (w 0x41c10c446f8ace 0x4b413f8bce8b73 0x6cc0db879e8ba3 0x6de0f889c48367)))))))) (q (q (q (q (q (q (q (w 0x822303c53d0b85 0x42408585410252 0x27ba084c2050402 0x2ac47d461383a2) (w 0x17c614885f08c37 0x80a316cab5021d 0x8da0a3c14715ae 0x86a11bc7b707ca)) (q (w 0x8dc3e14631823a 0x194e21f8a86846f 0xfb41fb822d0f81 0x24345aa87cb0f86) (w 0xe42116cb2d0e7a 0x182c1b785d304aa 0x8dc3df80e30f96 0x26fc2cd87c306df))) (q (q (w 0x12e42c587191162 0x15bc3db80e30f96 0x153a116c22d0f9a 0x303433243918a02) (w 0x5043db465d91de 0x1992116c22d0ccb 0xdbc3e646798bb6 0x197234cc59b0b3a)) (q (w 0x1f3a34dcbe109f6 0x1c9439986791146 0x1ef454c87191162 0x8b43e280110f96) (w 0x1ec06180ec8cf3 0x1ac600187c08d5b 0x1efc00887cb04de 0x8b43e28679046e)))) (q (q (q (w 0xf8c01e8a82845b 0x124c1e882df05e6 0x263c33242f38b0a 0x2a643928733024a) (w 0x443e5826f0f7a 0x1ace1c4852e8cf3 0x161423e86790959 0x1aee1468aba8cf3)) (q (w 0x15bc3e686790a16 0x1b0633280110f96 0x1f2c1168bed0cc9 0x1b0e33c850b0022) (w 0x7431c8b3b0c51 0xd8c1c5839b030e 0x1404297853103f2 0x1f343dc87c709ee))) (q (q (w 0x1c8438587250c56 0x1c6c46a80b7157a 0x8dc3df87bd0b1a 0xb1c0838676803b) (w 0x7405b84870912 0x1c6c46a87250c56 0x278411b87bf0b1a 0x9bc23e822d0d86)) (q (w 0x19e428580110f96 0x147c1c8401d8d82 0xdbc2cb85d50b56 0x164c3db82710c16) (w 0x19e43e1847d0f0a 0x1f2a00ec01d0d82 0x19e428580110d76 0x76332801d0f9a))))) (q (q (q (q (w 0x142c09283e10969 0x11f41468ba3044e 0x22c439287330b0a 0x7425b85910e32) (w 0x61e00887cb0cca 0xbcc06a83c10621 0x1d2434f83850d5a 0x2cf438e86630d6a)) (q (w 0x1e143e38a3109f6 0x25a439286450f72 0x1cbc46a878f0e46 0x22c42ce8bf30e36) (w 0x8dc3df85910e32 0x7b40f780110f96 0x1edc0c3844904d6 0x2aec1b681ed0d36))) (q (q (w 0x22c42ce8bf3045a 0x199446a878f0e32 0x12dc2c8871b0e5e 0x1f2c13787bd003a) (w 0x1ee411b87bf0022 0x88c0f387670f8e 0x12dc2c887250e66 0x61e00887cb003a)) (q (w 0x1f0c10d860b0f45 0x8dc3df8abd0156 0x7e6138856f045a 0x12042ea860b0801) (w 0x9c42b780110436 0xf1c615893685e7 0xdb40fc82f30156 0x14f42a181ef0bc6)))) (q (q (q (w 0x191411687c703ca 0x22c438d88d50e4a 0x7425b85910e32 0x8dc3df826f0f7a) (w 0x1edc00887cb0cca 0x1ccc11181870f9a 0x7425b85910e4a 0x1ccc45480110f96)) (q (w 0x7425b85910e4a 0x199414680110f96 0x1edc3058476803b 0x62c4668187870e) (w 0xd64390870b0a1a 0x7c1d38ad28317 0xf241e18315061e 0x13fc57882c90716))) (q (q (w 0x1f340c586670cda 0x11243dc87c71066 0x25a438d88d50976 0x8dc3df83590e46) (w 0x14bc0c387cc803f 0x1ee43e3801f0632 0x1f0c28684bb0892 0x113c1ac87210e16)) (q (w 0x743e287cb045a 0x1f0c1f6822d08ae 0xd641f687ca803f 0x1434530873d121a) (w 0x61e3e182870f8a 0x15bc2f186990f6d 0x8bc38c87cd1162 0x14341f687cb06b2)))))) (q (q (q (q (q (w 0x7c14787c30f8a 0x8b200fc01d030e 0x234c3b1418788ae 0xc645ec84fb030e) (w 0x22c43dc87c70a1a 0x8dc3df858b0e32 0x61e2ce801d0f8a 0x62e22784570645)) (q (w 0x2f6411e828f0cda 0x1ee43e3850d0cb2 0x17140c887191162 0x1c6c39789570b3a) (w 0x1f1411681870b16 0x1a641074187803a 0x15bc3e1850d0f6e 0x1c6445881870f9a))) (q (q (w 0x61e00e87c50b16 0x760c3801d0e19 0x7c00e83dd0f95 0x1efc358866507a2) (w 0x38c3db401d846e 0x2ad200ec01d0f96 0xa408783a50592 0x2dc31483c50792)) (q (w 0x28c200fc71b11aa 0x43e11f82270262 0x1e9434984b304b5 0x7c1428b5b021e) (w 0x24840c887b90f8e 0x7420d871d0b3a 0x235439286450e66 0x1efc0a0858d0e36)))) (q (q (q (w 0x1edc07187cb046e 0x10a43e6854f06be 0x743b3843b0872 0x84400ec7c30f7a) (w 0xfac3e040e38f86 0x7600e87c301c6 0x71c00a8393012d 0x165c2d58501053a)) (q (w 0x296c29285d51036 0x9c42b781010c16 0x2ae41af801481c7 0x43e20d8437084e) (w 0x4c62c788f70369 0x1d1c392873302dd 0x4c60f3858f0262 0x215c07c83f11091))) (q (q (w 0xfc44fe414187d6 0x3e4058418787ee 0x245c3ba41c78776 0x23dc56641f98162) (w 0x315c12a8bbd0b1a 0x29c2107c8e3094a 0x8461f58187038e 0x32c108856f041d)) (q (w 0xfac0a0818703f2 0x61e005891e8283 0xfac0a0868b0161 0x5041fb89fc8283) (w 0x1dfa0a0c3f107d6 0x1dfa107c7750196 0x1314098421187e6 0x32c415884f045b))))) (q (q (q (q (w 0x5042db8211045f 0x16dc117421187ca 0x214a117c3e50282 0x245c1178237837a) (w 0x8461f983e50422 0x8be41a8aad10a5 0x1c6411784850b1d 0x22a43448897129e)) (q (w 0x12ac40d86e10502 0x11241c0837b0202 0xd41c9847708fe 0x2efc2a8855901da) (w 0x7045018aeb04ee 0xfcc10880ab041e 0x10cc2b8814107ca 0x23042b240358c16))) (q (q (w 0xa5c07c8a11003a 0xd40a085b702aa 0x24aa0aac03513fa 0x7063bf875f0876) (w 0x182c0aa845d07da 0x441f6884c82ab 0x11740e0420f81f2 0x554310820f13fa)) (q (w 0x2a620aac0350c16 0x65442481c197fa 0xd42b7815504ee 0x6545de822c832b) (w 0xd442081550b6e 0x83e2628154832b 0x1d6c1c9885108ed 0x2dc22e820f0262)))) (q (q (q (w 0x182c2db8195038e 0x238423b413182aa 0x11743b8843b032b 0x5540988829038e) (w 0xd60a0860b006a 0x9ec41c85a90c4d 0x50407c882b0f2a 0x440ce88228263)) (q (w 0x554098883482ab 0xf9441541318282 0x55441a419d8196 0x4c44144155833a) (w 0x256a098c14102aa 0x4c20aac459014e 0x4452c419d898a 0x5dc3bf420f8e2a))) (q (q (w 0x11f40aa87150a02 0x67425d88690b0a 0xfb42b780350262 0xfcc1b287ae82ab) (w 0x50400888230462 0x8460808155033a 0x214c25d803b10d1 0x6740aa81310422)) (q (w 0x117c14889ec8263 0x1ce442441558c16 0x8463848b2e833b 0x7e42c58bfd10ad) (w 0x7e609880cb07ca 0x2c92116c3f310a5 0xfcc345887d0a02 0x1dfa116c1f9045a))))))) (q (q (q (q (q (q (w 0x542d58aeb03f2 0xfcc3058035045a 0x16ac00a41f987ca 0x9dc2b785010ba6) (w 0x182c622877f02ee 0x175a0bbc3ed006a 0xd43058015084e 0x1c94315888f04aa)) (q (w 0x2be40bb81310b1e 0x18ac44782550c16 0x5dc098858f0e4a 0x9d40aa819c845b) (w 0x1ccc1168a230422 0x182c0bb858f0e4a 0x7e40808131006a 0x71c19f885282ab))) (q (q (w 0x5de0aa80f981f2 0x5540fc82770f5d 0x1cc42c78844833b 0xb9c0ce856508de) (w 0x288c41d882909ea 0x182c0fc815502ee 0xd609880350282 0x13d4508825d0039)) (q (w 0x50441480351076 0x7425b82f08263 0x38a0aac8290996 0x2efc2d680dd00ee) (w 0x14942ea84e10ada 0x182c53887730ea6 0x19406a80ab04e2 0x293c12e8829003a)))) (q (q (q (w 0x4c41f6884502aa 0x1de0a0803504e2 0x1dd2071c5010029 0x4c601a860b0a8a) (w 0x4c406583f30379 0x1dc01a82711236 0x86a03bc07707ca 0xcb4066810301fe)) (q (w 0x40e01a825c81ff 0x1dfa098c3ed0ebd 0x11741c984770876 0x4c61f681310c16) (w 0x14942ea85ab01c5 0x9c43058131188a 0x3fa098c03507da 0x3600b800d0026))) (q (q (w 0x4e31d84150cd5 0x3427e828d0f05 0x10f403b83bb0876 0x5e01a860b04e2) (w 0x150c095844f1249 0x1ccc11182271146 0x22c438d88d50e4a 0x5c265858f0e32)) (q (w 0x4c4081801d0f06 0x3427e835f0836 0x10f403b83bb0876 0x36305803504e2) (w 0x3400280af1571 0x132c2c7871b11aa 0x106c1af8103003a 0x10ec3bd80770262))))) (q (q (q (q (w 0x1421d8770800b 0x10dc21381930282 0x9c421240058876 0xd400285250b56) (w 0x3b43bc400d8c16 0xdcc04384ab0dba 0x120423b839306ee 0x133408381a10242)) (q (w 0x9c44a285d50156 0xd400285250aa2 0x163c39286610c16 0x4c4081801d0996) (w 0x5e006845d064a 0x50423b8393102d 0x1c94322860b000a 0x40c00e84cb0b1e))) (q (q (w 0x5c006845d0262 0x5422e8194801b 0x17542d5800d0a02 0x50430580050a4a) (w 0x1da002c03504e2 0x2522002c00501f2 0xa2c44b88b1166e 0x5e2cf8178801b)) (q (w 0x42c084867f1755 0x8142a081e903d6 0x297201ac4c30402 0x19444cc8983007e) (w 0x214a01fc9810c8e 0x18ac01f4077916a 0x163439287330c8a 0x23543978888810f)))) (q (q (q (w 0x16e02d87f481f3 0x21a01fc1e7007d 0x46400e408783ce 0x159c3ce82aa81ff) (w 0x40e3f987750496 0x84a084c1690039 0xd5c520411984d6 0x4c621e8271094a)) (q (w 0x5062a58561042d 0xd720aac1f104a5 0x157410b416989ee 0x192c42241778a92) (w 0x281422983d682f3 0x64e2e285c713ce 0x742bd860315f9 0x6765318858832b))) (q (q (w 0x6f6306860310c5 0x720e3c4dd0039 0xd2c007416782ce 0x3941bc80990822) (w 0x1ec15182a701da 0x7a6008884c801f 0x84625d84c510d1 0x6e403e809f0ddd)) (q (w 0x1774076422d82ea 0x1d7c00187528497 0x119400a42538eaa 0x151c4ce425b88c6) (w 0x9be026899084bb 0xdfa13ac4430c31 0x160c260427788be 0x82e2c0820a850b)))))) (q (q (q (q (q (w 0x151a020c2790081 0x16a4457406780ce 0x4a625e8128850f 0x184a14bc4e90a31) (w 0x40415f429d897a 0xaae28a83b88547 0x3da15fc4e709ad 0x16dc08240f78216)) (q (w 0x42e0ee801c820b 0x720eec1df0039 0x75c00e41138226 0x77e0f1801c83af) (w 0x720f1c4d30039 0x136400e42c989be 0x8c6118801c85e3 0x72115c22b0039))) (q (q (w 0x56c00e41d983b2 0x1be037801c82b7 0x72034c0690039 0x57400e406d80da) (w 0x4e609c801c82bb 0x7209dc13b0039 0x45400e413d827a 0x46e08d801c822b)) (q (w 0x72039c0730039 0x58c00e40898112 0x5860b0801c82c7 0x48a00ec1650039) (w 0x50c11c41238286 0x50e0a184e282cb 0x123211cc4e707a5 0x48a179c27901fe)))) (q (q (q (w 0xc6624684870342 0x163c12a86b70e49 0xccc4a08204865b 0x106c29e89a08667) (w 0x123c27b85c70b86 0x1cbc2ba8333020e 0xcfe2ba848e8667 0x53a1a5c10709ee)) (q (w 0xd8e31d81510922 0x195a1b2c22b01f9 0xdbe02182e700c2 0x2cc06a80210405) (w 0xdee221821a86e7 0xdfe3d28aef0c39 0x160438984490d29 0x4121c0c485096e))) (q (q (w 0xe0411d859d0c36 0x1c643f7872f0ee2 0xbcc083858d0e36 0x11f4243848d124e) (w 0x12dc1dd84c7090a 0xf9441580cb106e 0xfc421882d90aea 0xec41244105898a)) (q (w 0xe461e7877f0703 0x140434b84310156 0xb642ba847d090e 0xfcc0828329096e) (w 0xf060ef80988773 0x190c06a80570ebe 0xf0e0f382030cfa 0x41c34b89270772))))) (q (q (q (q (w 0x20d4264848d01fe 0x11f4243850107e2 0xfcc16c8575096e 0x41441a8579020a) (w 0x20d410883f307e2 0x4161f983f1020a 0x2df443e850b0be1 0x2f421dcc7ad0bca)) (q (w 0x214c1dc86f90c56 0xf4e23c85590aa6 0x6ae43486050355 0x122c5d4811507a6) (w 0x414194832513ba 0xb641f2885310d2 0xd6c1f888350862 0x20c3bf43dd87e6))) (q (q (w 0x4145d483d30107 0x20d421882d907ca 0x11a21e9c3f307e2 0x45423b82b10522) (w 0xf4c19f815d02b6 0x21a43d68329064a 0xd3c21882d907ca 0x56e1ee83f306b6)) (q (w 0xfc441a8a6310d1 0x181443e83e510a6 0x8ba0adc3f302b6 0x1bdc4a784770892) (w 0x11e404181ab0772 0x41c24783df0aa6 0x4141ad834f02b6 0x15d41f2885310d2)))) (q (q (q (w 0xfc441a843105b2 0x2fc3bf408387e6 0x1a400d83b1079e 0x77c1cc809900de) (w 0xfcc21882d90aea 0x22c034809682b7 0x3040eb80850036 0x1042ef80a304d6)) (q (w 0x123c2b0846d08e2 0xd7404180ff0456 0x1eb42ba82d90862 0x302c3af408387e6) (w 0xfcc1948083010b 0x1a5c0ad875e8107 0x28441f980830a02 0xfc441a83e510a6))) (q (q (w 0x1aca041c3f310d2 0x20c45d415b8a1e 0x88c47f89328107 0x2520aec1e503e2) (w 0x17ca022c099008a 0x15204ac5f5153e 0x224a0d5c8970846 0x12c434e82df05a2)) (q (w 0xb0c01e813d0c3e 0xf3c2aa83a10762 0x2ac06980b3015a 0xf0c3fe42d18776) (w 0x207442987ad05a2 0x1a5c083811b106a 0x249c179848d0a02 0xce419281e313ba))))))))) (q (q (q (q (q (q (q (q (w 0x11f4194857505b2 0xc96194808485a3 0xd740cf80330245 0xe041e74033891e) (w 0x1a3c02a41238d2e 0x2f9431f863d1206 0xc9401981230156 0x21bc01d887b0efe)) (q (w 0xb44194847d10a6 0x15d41f281050106 0xfc441a843105b2 0x31c3bf403387e6) (w 0xca428086970722 0xb642ba83f30066 0x1fc3af40338862 0x10c4019835d07e6))) (q (q (w 0x2141f9877f05b2 0x215a019c3f30652 0x46201dc85504ca 0x102c3884083818e) (w 0x6bc1b3883303ce 0x2f644df849f093a 0x95c45889150a1a 0x12644cc41058b76)) (q (w 0x155a08cc53f07b2 0x5e405887030006 0x1e0a091c6050c1a 0x5e630284350d16) (w 0x88c06381e506f5 0x69c14489b91152 0x6240c682fc833f 0x69e0418a310456)))) (q (q (q (w 0x291c0ea8833114d 0x18d43dd867308a6 0x18402a82590cce 0x64c11f81a71152) (w 0xeec11d8783033e 0x1984322873310ee 0x1c6c39787250c56 0x22442e787210e16)) (q (w 0x229a0c9ca990e32 0x19cc21081d509f2 0x69e33686350dc6 0x1d1c0b980ad06dd) (w 0x1540d38259134e 0x1ccc0f384231332 0x1cbc392862b0c8a 0x173c390870b0e36))) (q (q (w 0x75654c87191122 0xa6c1c583891781 0x8ac06e82b5058e 0x20c13a84e1085a) (w 0x754063844304d6 0x1ccc1dd8101033e 0x173c39189690e4a 0x1e0c54c87191122)) (q (w 0x21fc41c88770326 0x18143058b8f0476 0x5e41dd863b0202 0x193c51840dd8d16) (w 0x20cc03a803b0716 0x1c2c39c822303da 0x145422787330e5e 0x1c9438d87210a26))))) (q (q (q (q (w 0x131454c8abb13e2 0x21544158857051a 0x181430580dd109e 0x8dc09183bb0c76) (w 0x20ca01dc60d0c0a 0x7ac101407588ae 0x236c42c40dd815a 0x1b400d4123825a)) (q (w 0x46c4a3407380e6 0x88a08dc1e308fa 0x1c6439988b1182a 0x5e62c5828d0e4a) (w 0x64e00881c510b1 0x67e0f980ff0431 0x60a0eac1c70b31 0x9c0da41eb83ae))) (q (q (w 0x95c07b40278052 0x18ac39988fb159a 0x14ba014c58d0e4a 0x291a07bc5ed052e) (w 0xe2c5e041b59682 0x18042318bb0846f 0x15ac105856f050e 0x2ec211dc1170f42)) (q (w 0x45c3d0813111ba 0x60c08981088263 0x22b2024c1390092 0xa1c0a4846301c6) (w 0x82c0bd40e391ba 0x109c00a41398ae2 0x143f84149886e 0x47e08f886a82f7)))) (q (q (q (w 0x60a020c22b0081 0xabc2d8851d0216 0x25ea132c5f30bea 0x5428e8183022a) (w 0x9b42fa85490b62 0x9b623e81010be6 0xf6a14dca1110d5 0x5215ac41306de)) (q (w 0x2e62168c7d90f26 0x1240b14325913e 0x140c08a84888093 0x68408441638ade) (w 0x273c3f841a18336 0xd6e0c484ee867f 0x841d2839b0629 0x9c47d83c9078e))) (q (q (w 0x1c94315863b0172 0x1c8c4b4871b11aa 0x3fc0b040218b1e 0x2e620387fa804f) (w 0x17f453681f504ed 0xddc23b41618b52 0x17f42e588f50876 0x160c0b041f588be)) (q (w 0x58600181010ed6 0x15044d38a9d0c59 0x5c10082050a7a 0x2454392862b0376) (w 0x23543c7863b0e32 0x2dfa0ddc71b0e5e 0x9de54e815b0b7e 0x2bd41838959093d)))))) (q (q (q (q (q (w 0xb5c07a852f0352 0x7c20e85bf181a 0x1a3c0dd825904ee 0x2dc0b087ff0f1e) (w 0x18ec3fc89550fee 0x235439789150e16 0x1c6c38c87210c56 0x6042c385910e4a)) (q (w 0x86a00fc7ef090a 0x43c05580ff052a 0x10f4471850b15ba 0x3d622f85fd11ea) (w 0x38404580690121 0x38608084550bba 0x25c03f808d0029 0xe4c00a408d808a))) (q (q (w 0x586046810f8732 0x25c03e808b0305 0x5841428475008a 0x2d72045c10100d2) (w 0x16bc1d983031526 0x25e2c1832f0652 0x294054832b08ed 0x20459883990036)) (q (w 0x552040c0150606 0x22c0b085b101b6 0x2a62ee806901c2 0x2d2429183770125) (w 0x25840aa8a3d01be 0x7740ec84550306 0x117c08080690152 0xe2429a40a98bba)))) (q (q (q (w 0x1c8438582d70cba 0x18ec00b85b71466 0x1c6c46a872f0f1e 0x118407a40e18b22) (w 0x4043cb88f50392 0xfec07040f58ff2 0x148404040e18c6a 0x106c0458a3d012e)) (q (w 0x170c2e381d90b36 0x3840c284fb0306 0xa243a680a9085a 0x117c3fc81010506) (w 0x9e407f872f0b06 0x245407a87ff0ed6 0xd6438d88d50e32 0x20614087f7090a))) (q (q (w 0x4cc2e184fb01c1 0x88c1138ad103da 0x1c6c39787250e66 0x3d43ff808106b2) (w 0x1c6c46a87f9090a 0x1fdc1ac8719122a 0x142c2ae8a3c8103 0x62405485310436)) (q (w 0x1d345188a2d0ed6 0x1c2c22f87f90512 0xd6413c80ff0e42 0xa0412a87f7090a) (w 0xf1a045c081047a 0x2ac4bf835b061a 0x150c099821b1462 0x88c11f822703ca))))) (q (q (q (q (w 0x235439286450e66 0xd64390870b0e36 0x3fc13c808b04aa 0x1fe44aa87f70102) (w 0x7c24281810b0e 0x91a00fc7f10fde 0x294415640818292 0x4d438f408b8216)) (q (w 0x22c15940a985d6 0x22e115860504d6 0x25bc44781e702dd 0x1c94315873301c3) (w 0x7aa07ac8730b12 0x17cc15785b10216 0x223c12a8bbb026b 0x1c9431587330c0a))) (q (q (w 0x8cc3a241498b12 0x160c0a4822b0116 0x1814242810108be 0xcea0a4c01f0302) (w 0xa0450f8135134e 0x18ac39988a90152 0x79c38d872f0e4a 0x181440387990b06)) (q (w 0x12fc2c4884708be 0x604414883f02f6 0x1d4a0b7c149003e 0x18140b7822b0466) (w 0x7c0a487990302 0x1214011884a8293 0x1cc20b7c83d0292 0x12fc0c4c2e70c0a)))) (q (q (q (w 0x162405880031052 0x1cac0018829097e 0x52400f816f0162 0x7c1f587f4803f) (w 0x5be1d38b008293 0x5243fb84b9067d 0xc7c0d085088293 0xb24179848905a6)) (q (w 0x13520d4c27901fe 0x77c00e41bb8b52 0xb2411281250eae 0x12e42c487250e66) (w 0x41c0a481e7003e 0x15dc5af857711f6 0x12e42c487250c8a 0x180400a41c990b2))) (q (q (w 0x17fc46e856f050a 0x230c42541d98202 0xfac05841dd90b2 0x7c0e481eb8006) (w 0x77c15441c98292 0x8fe00180b0847b 0x6a20ecc27103b1 0x3fc115826b08da)) (q (w 0x72400f81d90eee 0x72600f83eb0292 0x5240e4823f03ba 0x6360c685c68393) (w 0x18ac3998a8b0ef9 0x162c38d8b470e4a 0x72441e41d983ce 0xac40eb8a0a83bb))))))) (q (q (q (q (q (q (w 0x1a3c12c84ae848f 0x2f0213bc74f11f6 0x2a3205cc0b913b6 0x2e40ec8b4704ae) (w 0xbb424d8277015a 0x4641128373035e 0xfac41d88a90e62 0x191431588910e16)) (q (w 0x1c6c38c87210e66 0x21040f3858b0e4a 0x7c41f84b9100e 0x7740bd88470c0a) (w 0x1dca00fc1c90292 0x7c0ee808b8116 0x72a00fc1c90292 0x13c25684b105fe))) (q (q (w 0x19140f383728293 0x21c2c687250c56 0x111a0e4c01f0926 0x22f4300846307f2) (w 0x4042b5856f050e 0x33a0e5c5ff0416 0x3b403785af01b2 0xe6403e8091002a)) (q (w 0x21cc07040cf8b4e 0x1634392862b0e66 0x3860f8821481b3 0x3e627b82c701f1) (w 0xe41a984670425 0x3fc13c8489091a 0x766115847d03c6 0x77600f81c90fea)))) (q (q (q (w 0x1fd400f81cb10c1 0x16dc23e81a88417 0x1fd411581dd0416 0x1ca0d4c01f0392) (w 0x142402081a103e6 0x9e4244848d06a6 0xbc4115847d01fe 0x72400f811703b2)) (q (w 0x202020c1a90fea 0x202039c45f0bfa 0x16042fe843d13ae 0x49407d408188be) (w 0xbc10d801d03ca 0x14240cd81a305ba 0x1224246803906a6 0x11f40f180ff04f2))) (q (q (w 0x4041f58081003e 0x255402081c9003e 0xfac0ec40fb8b0e 0x72402080fb047e) (w 0x3ee41e8041803e 0x77c2fa851d0db1 0x40445487530502 0x3ec3028041003e)) (q (w 0x1ccc07d845f0fe2 0x1042c687250ee6 0x1f640f1826c8347 0xf6c22487f10c0a) (w 0x26640d786570086 0x18dc14080b3015a 0x22440d1883b1152 0x163439287190e66))))) (q (q (q (q (w 0x201c00f85810926 0x203200fc04101f6 0x68e298852f039e 0x10407d808b0fe1) (w 0x106544801f803e 0x179a045cae7003d 0x2dc0ab87f70c0a 0x164439287330c56)) (q (w 0x7c2c3808b098e 0x13c410440418082 0x17417283128117 0xbfc00d405d8712) (w 0x16bc00a8a93092a 0x21c411d40fb802a 0x25b20d4c7f50bb6 0x2d0c1df86670ce2))) (q (q (w 0x185a045cacd0116 0x16f4333866f02de 0x6c2045c08b04ae 0x49c0d981d10512) (w 0x164439287330e42 0x199a0b7c1e7098e 0x18ec57d86170d46 0x1c64515816f0116)) (q (w 0x1c6c46a863b0e66 0x1c9431581ff026e 0x22e0f384c70b22 0x216c24981a910c2) (w 0x1ca09bc041003e 0x160408089d70ade 0x131c07a81370082 0x5144be4073803e)))) (q (q (q (w 0x22c0f389ad044a 0x1c84399862b0e16 0x124c0398b690e4a 0x10600f84c70082) (w 0x4dc039c23f0fe5 0x106020801f11da 0x1fd443882850261 0x3a045c0410bb6)) (q (w 0x7bc15b400f80e2 0x17c02c80d3044a 0x198439986111326 0x164438d88d50e4a) (w 0x218202cc12d098e 0x72c3fa40718116 0x2aaa038c86100e2 0x2cf2045c47d04f2))) (q (q (w 0x1cbc46a8be91536 0x1660e9805881a7 0x2ee420686cd05ad 0x3cc14180ef0a7a) (w 0x1ccc38d8bd3044a 0x4b426385890e4a 0x166096897100b2 0x21642c487250e66)) (q (w 0x1c400f80f5898e 0x8b44e24131901e 0x7c411283e3024a 0x160c0f285610ac6) (w 0x4dc17b8400826f 0x4040f8815d0142 0x5a40d140a184d6 0x146c00a807f072e)))))) (q (q (q (q (q (w 0x265c25a415d8a16 0x157c2ad8583147a 0x106c163815c82d3 0x17741e283c700d6) (w 0x114161415d8156 0x57410b82a7001e 0x146c00a807f072e 0x15341d083b502d2)) (q (w 0x9ac2c183e3092a 0x14c46d400f85ee 0x28f2029c5dd008b 0x3a438084450a3a) (w 0x6c04f80a500fe 0x4041168a51008a 0x3c0c3805304d6 0x1c2c38d88d50202))) (q (q (w 0x1ccc05081810e42 0x1ddc3ab85870082 0x131c2c487250fea 0x2942007c131003e) (w 0x17cc0ae80e500fa 0x156c1d08251113e 0x9ac2c183e3092a 0xd0c157404585ee)) (q (w 0x14c1168a510be6 0x9ac0c0800f008a 0x10408087770eae 0x1c2c38d88d50b06) (w 0x4c43fa85890e42 0x3d2007c01f098e 0xafc0c64045901e 0x4e26382fd0026)))) (q (q (q (w 0xaec32480250299 0x4c0e9868d0642 0x106c10682830512 0x25fc06a80ed015e) (w 0x2354330873300ca 0x1914120871b0e5e 0x9626385910e4a 0x1ac049804f11b5)) (q (w 0x13e1cb807f0bba 0x3b41a883570115 0x1fc012882d009e 0x1fd43ab877704d6) (w 0x3c232825b008a 0x104038880f10b6 0x93451e400f803e 0x1ecc376851b0b62))) (q (q (w 0x2422f824b01ca 0x6e4318404580f6 0x2bfc157404f84f2 0x13c10d8a51020e) (w 0xc92027c27904d6 0x14e22f851b05f6 0x8b2035ca510129 0x11b401c407192fe)) (q (w 0x1ffc02c87f68117 0x162c39287330c76 0x2ecc5dc4093898e 0x25608f886b0502) (w 0x27e0f2855d1439 0x1914032897f009d 0x131c2c587250cc2 0x28402c882e8143))))) (q (q (q (q (w 0x24c3028095013e 0x18ec22f85830082 0x131c2c587250e66 0xfac00781f5003e) (w 0x1643bc4093801e 0x18ec3b580050f02 0x131c2c587250e66 0x166049800f003e)) (q (w 0x3ea049c5dd0a0d 0x117c02985a70032 0x14e4bf82128033 0x85c06f839906b9) (w 0x55406d85a7002a 0x17a4240848303e2 0x12c44e289af0a36 0x4740a68125096a))) (q (q (w 0x1942c18053020e 0x53204ac27908fa 0x177409281370b72 0x99c0dc813f138a) (w 0x16ca050c27908fa 0x27140b080af83e2 0x640e78125008e 0x47409082fd029a)) (q (w 0x14c0498095020e 0x11f413c874d0142 0x5943f7805b00ca 0x1914399845f0b06) (w 0x131c2c587250cc2 0x1040078059003e 0x112029c5870202 0x2462005c00b0186)))) (q (q (q (w 0x54c11180ab0596 0x6140058019045a 0x21cc3b081e10502 0x1c6c46a87250e66) (w 0x9ac30284c70b16 0x54c0cc8a38808b 0x1ccc31d80250482 0x131c2c587250c8a)) (q (w 0x963ad818504d6 0x9400580710031 0x1c943228065008a 0x9ac30284c70b16) (w 0x54c14081e08017 0x2c41882410ea2 0x14c302806b030a 0x1914399845f0b06))) (q (q (w 0x7c263858b0e4a 0x10400780590102 0x2e00783eb0202 0xa043f240198ed6) (w 0x18143bd874503c2 0x1c943228733030a 0x181403584c70b16 0x7c22f85830032)) (q (w 0x404020800f00b2 0x17f40dd400b8016 0x661358092801f 0x7c476800b1095) (w 0x7bc1d38710804b 0x1161c485ec8083 0x7c47680730049 0x9641e800b8016)))))))) (q (q (q (q (q (w 0xf52029c00b02f6 0x16645480d50506 0x7fc403884100ca 0xfac414405b83ce) (w 0x1914399802500b6 0x131c2c587250c56 0x2c0298847003e 0x2ac027877280b7)) (q (w 0xfac414806501aa 0x160c3f88605013e 0x1ccc02d802508be 0x2da439286610c8a) (w 0x3da02dc00b003e 0x14c42340718a66 0x54401440538016 0xce43ea84130c3a))) (q (q (w 0x19ac253883f05a2 0x2b3c0b784230502 0x1ccc5158661098e 0x79c0ff87f10c0a) (w 0x1c9438c88910c56 0x16c41d805316d2 0x2c00f8841100e 0x5141964029804a)) (q (w 0x2b3c1408999055e 0x1c9439984c7039e 0xa43f8860516d2 0xa6012800b003e) (w 0x1ce02f815101a9 0x2e244f188750c39 0x1604224806a8103 0x4b4190883f0826)))) (q (q (q (w 0x2da438c88910202 0x16c41d87f10c0a 0x2c00f8841100e 0x1d4c0f08081004a) (w 0x1ccc14482830cd6 0x201c3f886050052 0x191433080731082 0x20ec0128b690e4a)) (q (w 0x7c00584c700b6 0x4940fb406b8502 0x23ac5ba83db107e 0x14c428585f50892) (w 0x131c140806b09f6 0x1c8438587191122 0x14c3f8860516d2 0x2c00f805b1076))) (q (q (w 0x1bfc539406b804a 0x18540b584fb025a 0x54c11383670086 0x1ac4b28b4513be) (w 0x201c42085db00e6 0x19143998719098e 0x1c8438587250cc2 0x20ec00f805316d2)) (q (w 0x1dca021c00b00b6 0xa414082af04d6 0x1fc402181cf0c0a 0x1f52012c0250016) (w 0x4b414b866b0cb2 0x2b44113836703da 0x944b28b450446 0x176c02181d103a6))))) (q (q (q (q (w 0x1c6426388071082 0x14c5b487250e66 0x7c005805b1076 0x7e0f381fe8017) (w 0x9649081910b81 0x125a014c2571475 0x1bc00d4043858e 0xf943fa405380d2)) (q (w 0x40446e405b8016 0x75c5288ade80d3 0x1d5a035c1010216 0x144181804b073a) (w 0x134023839c8097 0x2fc05280e680a3 0x14404b80d1002a 0x12c1f1821f0eae))) (q (q (w 0x2c1d6805b00d6 0x2182025c7770b06 0x14602d804b00d2 0xba4034c1cd1479) (w 0x160c1f1838306fa 0x1f4034406b8202 0x11c046809106ee 0x11e080832f009a)) (q (w 0x2a3c026c49b0171 0x17845a380370a72 0x1ac02380d10136 0xa0c3ab812503be) (w 0x22a411280610502 0x160c42d88590eee 0x191439983ad0776 0x1c6448a871b0e5e)))) (q (q (w 0xd7c31d87210e16 0x16c025800b03ce 0x12142c887250c56 0x2c1f2882d00a2) (w 0x110c060819e806f 0x12e5288a3c808f 0x1c7c16f86eb07c5 0x11c0298027024a)) (q (w 0x2a6442c875703be 0xf9424283ad0b06 0x2c02d80370456 0xf9c00583e5105a) (w 0x278016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,16980385985),(3,49183545422634542865778531451587936262),(5,17114497145),(6,1860056473280094255),(7,1148557008301170740),(8,2040039),(9,284376797733352382657586476375432289272602133816033284),(10,14631420108),(11,1711436583985127484),(12,869295893689450548),(13,9798992004),(14,8560081975006121230376),(15,1387177408263987241),(16,307045703659995815429332705285),(17,66527433515093),(18,14020088513051010760749),(19,9408875427566386618408),(20,1711436584052023349),(21,8458428363555903058663504691134469),(22,138555177050236),(24,8154397711225463095432),(25,123709353992312),(26,487335526858812054641160536118980480671764),(28,73753035303672658330419349),(29,1157548813655277761),(31,767615921975682192056051367940),(32,1860053722890674195),(33,8117535783460612382772),(34,13577366631639259914281),(36,4705979597358883394684320961953832),(37,77078245444448236198174892),(38,37729114495017466838544623265916504351005879975975),(39,402936862902748605637900489007215950594089),(41,80274080735272),(42,8377397775155182643893644424552489),(44,767607453075315804821529108488),(45,140202162520185),(46,12101532530150320971783),(48,153936527269893),(51,1878068120661958733),(54,110510113611816),(56,33617838340423233957254582887945780969744034504712),(58,314474552932167646501822480430),(59,1117010363855863893),(60,27490340995080),(65,7859182271294428389428),(66,1117016417277452408),(67,4464571479732504559620),(68,136901613223976),(69,4949482411549683983873408609984564),(78,15975249690491451768851),(81,869298643609600052),(83,12013756469),(84,1697914241036132359),(87,74357940935341591244529716),(88,8301998720050741059670),(90,136353804877980),(92,562207616872523978897347964554285920305202),(93,106115556671540),(94,86321663205428),(96,117107988783156),(98,7859236316688510230661),(99,117108525670452),(100,117107988668468),(101,139102516093015),(103,190834208612368962037268487382812968073226729441108008),(105,126039519723836745852870741),(108,1134975283939156021),(110,169328347742227),(112,9002857887516893413428),(113,77380661434342776573010082),(124,15385652018895737552981),(125,42373828151974513280492233900371918980),(126,76170222711481077169332276),(127,11073388584),(128,163),(129,139104932773974),(130,68623971457933902588119140131383255093),(132,8560118009300698333224),(133,106114751766568),(134,1315079681447624741),(135,123709689569425),(136,54504960150234700186564868084101873670),(137,95118829191208),(138,11611185192),(139,139103255052409),(140,12618969118933311479861),(141,127007888285736),(142,11611185204),(145,8265109729453822779431),(148,1612345298024521769),(154,5192928282311992302438310472859688),(155,3456962632172467549766290800740111792404045876),(156,633902378470208084380990578850),(157,127005338427432),(158,127004801294376),(160,1022420481855356980),(161,1117020816129196073),(163,419245490406791950403391823703690264518660),(164,74357498236005668642996367),(169,11437458741348236861444),(171,136351857418281),(172,911157118285257446600089124904),(173,13577290084191503507529),(175,4649875532691232542928384145858649373337337902),(176,68010120926458884253614215),(177,1139538264241578024),(179,8560118003803140194344),(185,188024743452742),(187,1130506872912248884),(188,69827109437544),(189,139103322144852),(190,262474118076930293647676858374),(191,1261054629807300649),(193,102266259734690),(196,933483866944081244962725486665),(197,15053115179580162408514),(199,1657381842846064677),(201,1121519461041414197),(202,140204444229672),(206,1035951068121063497),(208,8744801627218558124072),(210,136354474942537),(211,4103507275327475672307270176574407796649721896),(213,1022631564349997881334673350697),(218,284379720736628405593133998510202135045502316409372716),(219,5172586445540940328912192267370548),(222,141303955857534),(224,69827109134389),(225,572003886819614761),(226,69827377815605),(227,16712015912),(234,9445854497302811967528),(235,106114751782952),(236,8523350635138930606120),(237,9445602264933327036561),(239,106114751537192),(240,9445602264932588593204),(241,15638257704),(244,136903559790678),(245,8301989706804172365909),(248,12550823988),(249,12013690932),(252,1139534415078629429),(255,11363757328498919055401),(259,16711680086),(262,940928126220072593253959278596),(263,981897982155620454),(264,136354877743177),(265,846777896022474804),(266,9002857885867223318580),(267,9002857885867223187508),(268,9002839868169239298100),(269,9002857882567748780084),(270,11363464594522804396052),(271,121510330744989),(277,106115287646248),(278,6383280597668063223860),(279,103372308125991633848950878),(280,136902151184424),(281,77380661164109753077604404),(282,4103509997586127048937186982740211572628570116),(283,262471399174598938578800681026),(284,519972560685230348484112524615078029770796),(286,7121298999747529547816),(288,153937332477957),(289,74960522038528517447155832),(290,20737073190),(291,77378373754333814211190824),(292,8117549263472565567628),(295,7121222421509018108044),(297,136353804877968),(302,68177841807427),(303,1819512526996881452),(304,106115557187636),(305,136903560699990),(306,42540468488702562094593440484603215912),(307,103916399468596),(308,20804526118),(309,106115556941876),(310,5192928282312361408474163898204200),(311,113262516691087),(312,139101174472756),(314,959370085729984564),(315,51177813438533247444042862829211123716),(316,2007092),(317,8523817013),(318,139100905775156),(319,93998668443485281087635494),(322,1153061707776221399),(328,1148524020670759074),(333,9298194909239469219881),(334,1657381293090267177),(335,89464347858003058472853512),(336,628949711360505988119847649435),(337,8560307180824805031988),(338,13578199811314688712751),(341,38388006958742391747002426),(346,56830176127253200250106468400076488743),(348,1711436584253612092),(350,1477224663142137897),(351,37782953514402599168942084),(352,3800421139085892427817),(354,9298258019017209553092),(356,15638011944),(358,170432825974825),(359,1032474032692810695355735900166),(360,9445881510652964077758),(365,119861063303365),(366,954875284611965060),(377,1044959371517657128),(378,9408884439714182586569),(380,13208413751161735684166),(382,10921017467326362361892),(384,963883583378350214),(388,762596756308669990709175042052),(389,123709689569481),(395,9335174032859749425204),(396,73753035303663857673084969),(398,14647012054643396198404),(400,262463237744544753136515039236),(401,15053020595190753755202),(403,391859901523525685),(408,954875284611965077),(409,8458527444099114428100972563103797),(410,136902151184436),(411,1950105372794986537),(418,8560248620288304250932),(421,1017930626928320549),(422,1044950026273980580),(426,77078208348279411769098385),(432,108211478896886720404004943),(433,6003850759598426694071767372283912),(434,76170222711448091618607144),(436,1657384043480211527),(437,126458133028966),(439,46524744602868279851132744125160677394),(440,468430992672440367),(441,1387262620415180805),(442,1153061706366836926),(444,932341889620869256),(445,7859159749997756579892),(447,122416283436329225825599492),(450,1787969188669833225),(458,869298642468413525),(475,122608030015634),(480,7674714809115245346856),(485,109961632751721),(519,74357940935338842264133787),(521,188022797295635),(523,3911101603528149737513),(529,20804231221),(533,940933566386332923277360046088),(534,9002853371271070253108),(535,15938549880221713530900),(544,9335020892328060756020),(545,16443416628),(549,1044959371853865012),(565,138552828133500),(566,1022420481855488052),(569,56494725384528361937416611274120404998),(573,945885326617274931470811078664),(578,126457259958377),(592,468430991934406694),(595,170431214952489),(596,1157564758922895486),(615,1139542110049198132),(624,8117436673482283974708),(626,13208337187768711503919),(629,15827783844637757161492),(630,229255355711541),(633,153934379515911),(642,1153061708313092311),(644,138554371571884),(651,572024229797994543),(657,131407076245678),(659,544758000333963606810868891700),(660,9371846778646071795753),(675,8322211925),(683,117661972291668),(697,1112492474402897972),(699,123151006998549),(702,74659729605326637284753460),(714,170436315299878),(721,1720444883556851799),(722,12618969118932506058814),(723,123709890871453),(730,1044952223887433780),(740,959370087072161844),(742,32039670540121858879045636),(743,22951977047),(744,38387453524891682654822441),(748,8560307161585163599924),(750,86321663098932),(752,6287809451552621418574275821060100),(762,1153061708313116862),(763,169335864860725),(771,1711436585125773363),(776,10921017483819036778504),(779,1787965337157812228),(782,1823994134176776196),(783,1842008532686258180),(784,116556286443604),(785,15827675737901775355923),(786,4612100396326377136148),(789,3547445),(791,21763099903434936109023236),(793,3350797),(794,1751958533056086060),(795,4464571480832016187412),(796,14352044320389790793794),(797,67),(801,3514649),(802,3547417),(804,3252517),(809,7859236316688510255249),(810,114860570999345522154332230),(811,252559716987521837668862312452),(812,13909408048608015351885),(815,3481897),(816,3547433),(819,1783483730447679532),(820,14942340130748496445506),(821,1819512527466643500),(822,1842030525603495980),(823,26643054691),(832,328796860880068646),(834,69827377741877),(837,1040471),(839,1387177408666705940),(840,119688268305299409180672066),(842,124830667718256849698144343),(843,16913375373),(848,3252551),(852,3023177),(853,3481929),(854,8117414155483543019572),(858,14610298737421724516418),(860,2068969203677620443952951140073476),(862,1153027620096901169),(863,9445746397715535364253),(868,1481734860644581396),(869,37783433354950489835978772),(870,15385147574503101579341),(876,77378373754329416970027165),(878,1333122119449780260),(882,631423777755140872551546732710),(888,2941225),(889,3449191),(893,544982289055391785),(894,262474421489152474352848510994),(897,1144031967324389497),(899,38388006945228844958449744),(901,3481969),(905,9408852909568586023105),(910,572025880273846364),(915,38387896242240905932324934),(916,1711436586065436741),(919,3416445),(920,113950704380119625503531078),(921,3547447),(923,4686036011203483729982),(924,20804788277),(946,126457259827241),(948,517249969381982002508687944186045084901422),(963,16913473660),(967,14021056788617746817097),(973,9408961008055076266168),(978,1824004582758588422),(980,188022327394367),(981,227054990180414),(983,139102583947420),(984,4464580462741496823816),(996,1711436585125765173),(1001,6936846556150277352340245801615364),(1002,14942340133497879494722),(1004,9445881510652964102334),(1009,93700827863180148449730671),(1026,34088887427092),(1039,1540278905544695815),(1049,37782953658532082238308398),(1070,732948758678933967724783665156),(1090,210015244755038),(1091,188022797295701),(1096,3383639),(1099,3383607),(1101,18858098738),(1102,2150158270771006118241827769663529),(1105,210027525693534),(1108,20804255797),(1112,3383679),(1114,8523538517),(1115,17249050873),(1116,17249017980),(1119,3800443658184346378260),(1121,66527366406229),(1125,3121461),(1127,462804790350056340991316879557594156417028),(1130,3416405),(1131,76775866388575340004229286),(1132,13208337187766832455727),(1139,136905774579798),(1143,262470492037476332793191841836),(1148,2531449),(1151,869296994543485073),(1153,3416373),(1155,3514709),(1162,3383655),(1169,1391681012522254396),(1175,3449161),(1179,262470492295739760873408970758),(1180,262470492258846274375257702404),(1181,9298258019017209512132),(1182,990910129817288852),(1185,169328817643556),(1190,9408884439714182652111),(1191,3514711),(1192,391859901523542054),(1193,391858252256002086),(1194,136353804878016),(1200,1148555905367113890),(1201,423386199231971366),(1203,51177813408810595619684113652467777542),(1204,3514697),(1210,57181517570055),(1215,18791702536),(1216,11364509447229077258244),(1223,20804788262),(1225,1333105625097642022),(1228,20804182054),(1229,633900261816965561004399951992),(1234,544975691784421417),(1235,1711436586065240109),(1239,77078282306397989200248994),(1240,13208364209916567248966),(1241,15237506058024617959494),(1244,869298643609600157),(1245,77380661164111953577394321),(1246,1116998822943662200),(1247,1720444884832018526),(1248,75263011360500051603791913),(1249,8117414164280441471121),(1251,12581147876616525348872),(1254,423388948346871828),(1258,77378373727307819205804189),(1260,8117414164280441520273),(1263,20804255763),(1268,119989097659022580941733892),(1269,544992185599803465),(1274,1035937873579024425),(1275,1099002567047020653),(1276,262474421378472006061092315156),(1277,9076843046387410083975),(1278,1139547059529613432),(1283,77380661335254237378371750),(1285,77378373754333815016538269),(1286,136353737678968),(1287,262474118261451777580300820486),(1288,56630687899689),(1292,31435539689723368883929096),(1293,1720444885033402430),(1298,139103254290519),(1301,170427658084359),(1305,208924121587772),(1315,262470492037476332793527386156),(1316,25300205576),(1320,140200686117036),(1321,9224480049370997866674),(1322,12101532530700077023273),(1329,69825901289545),(1330,1117003217701371944),(1344,12101532537847171063878),(1346,1720444885033402462),(1348,1035951067718131753),(1355,188024743510103),(1356,25233924169),(1357,1099002564899086405),(1358,1612345298024783945),(1360,423386199433322537),(1361,4686022491058282676262),(1363,153941627707433),(1367,9408852908469007302810),(1372,841831266642862133021270769670),(1375,9408979024651333673080),(1376,8120885315),(1379,563000536660934709),(1382,169328817643540),(1384,8255381566),(1386,22951944259),(1388,940945655644529072869722619949),(1389,136904231788616),(1390,13208364209916567166983),(1392,12101609091893742321705),(1395,66527366127657),(1401,20805312562),(1410,262463237744567271133242507268),(1415,572025880273805374),(1416,69827377963111),(1420,138554371571901),(1424,66527433515075),(1425,210015244755047),(1430,1720444885033345118),(1433,138554371514557),(1436,314468809833471633322033012780),(1440,940933566386332923277360046150),(1442,227055460081726),(1443,15385147558008279416877),(1444,16040902799),(1448,468430991934406697),(1449,12101532530700077006853),(1457,210015244632123),(1460,25233924137),(1461,1842008535035191302),(1463,10920940922624901677063),(1466,227055460081702),(1476,20804059155),(1480,572025880273813598),(1486,9445881507354093674697),(1491,2576128491667288936085707345477676),(1497,1153061707239112815),(1499,15238406781248694181926),(1502,116558701961237),(1503,1067474069576982676),(1504,32039965719555534293139522),(1506,13909417055807135875151),(1509,22885687349),(1513,170431215026217),(1514,25301082150),(1516,1720444885033345086),(1518,69827109388326),(1521,1842018981268070406),(1522,153936527171604),(1525,153937332297736),(1529,1720444884831682607),(1530,99135754550044025355272200),(1536,1657384043480211504),(1540,9150598491985956544632),(1541,9150598490336890331256),(1542,2535563671855448907461402672087084),(1544,11474352243242302980116),(1553,12654934852911363571719),(1555,9408956494009484279928),(1557,153936526999559),(1562,9298226487221271371924),(1568,1481744757793030224),(1571,463918595878305799),(1576,4575269946479180365861),(1581,3911101603527680049205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596745 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde08085ff0271 0xb6c49e85f70919 0x494372404783c6 0xbec45489990502) (w 0x57a028c5830a36 0x2ac61540699782 0x544d3865302fa 0xe2c03484030b3e)) (q (w 0x14740ac89b90712 0x1d5c14085f90a16 0x22a41448283044a 0x1ccc249800b0776) (w 0x1c2c38d872f0c8a 0x1ddc0f3885b0e42 0x160c08085910e4a 0xdc43083e7105a))) (q (q (w 0x1c9439980510016 0x11a034c0270b22 0x1a42a485590b5e 0x18ac0288777043e) (w 0x18ec2c887250e66 0x14600580270fea 0x1064034c0a714a5 0xeb42c180470b5e)) (q (w 0x11e23e800b0aea 0x2534023821f0795 0xf9c02884b708fa 0xf9447c800b004e) (w 0xbfc0db40478016 0x44c10b8141027a 0x9ac063821f0a4e 0x8ac22183ad0106)))) (q (q (q (w 0x146c02540518202 0x31c028811302ee 0x9c005808304d6 0x1fd43bb80470456) (w 0x2162013c00b07ca 0x162c3928733094e 0x162023c02713ea 0xf9c023401f803e)) (q (w 0xdc3fa40478016 0xde005804710c2 0x1ccc322862b003d 0x194023c725003f) (w 0xdc416885b0b22 0x2c31d83e7098e 0x2e240034037804e 0x1984399812d0152))) (q (q (w 0x87c02140078e4a 0x10e16f82fb134a 0x1ec409289af14a5 0x4dc116837b020e) (w 0x1c42c804307c6 0x203c1d683bb01aa 0x163439286450e66 0x1d5c063826b00ca)) (q (w 0x20b42c180270996 0x1fd4005803707ce 0x2c1f287770202 0x4042ff80e2800f) (w 0x117c005805b10c2 0xb6c49e4027800e 0x216c0558276806f 0xa2432280610c56))))) (q (q (q (q (w 0x163439287330446 0x87c01b84c503ce 0x118c22f800b0eee 0x9e013800708ca) (w 0x1ddc2f5826b0479 0x16c11587570466 0x404003845f004e 0x10fc5538036804f)) (q (w 0x118c00a800b0eee 0x1644392864508ca 0x1c22f80270996 0xde1f3882c804f) (w 0x2c003845f004e 0x9e03f83c0800f 0x10e1008c510405 0x752025c1e30911))) (q (q (w 0x1ec00d40518ad2 0x166029837902c2 0x16404c807f0029 0x91200ac0531816) (w 0xa2c0214059825a 0x10e0f380590ba2 0x20b202cc23103a9 0x16441e83ef0386)) (q (w 0x159c1f487f50c12 0x64c3c340598afe 0x1a3c12c88ee80b7 0x96410e406b959a) (w 0x16602c805a80df 0x14202dc06500f1 0x16c41640738c06 0x21640f3812d07de)))) (q (q (q (w 0x14202dc0b70022 0x20f402d807b8462 0x1643fa81bd07d2 0x9cc4ec40598afe) (w 0x16602c885e80b7 0x1aa040c6491301 0x1ccc481874317e6 0x1ce414684570d06)) (q (w 0x2074437859d0d0a 0x211420f841d016e 0x1443d887d07ca 0x2d4a035c0590ffa) (w 0xa14042408d8596 0xd241a640858c0a 0x4540a480cf073e 0x9b4148810b04e6))) (q (q (w 0x21423e81e3129a 0x160c30283eb08be 0x1dfc38983e50202 0x1ff420d806b08be) (w 0x232c347409180b2 0x74c29688ef0ed2 0x2752049c59d03a2 0x36c28e8157137a)) (q (w 0x302c1d98aaf0a0a 0x117c38986050ebe 0x1dfc38980850202 0x106c048806b08be) (w 0x1641f680590ffa 0x21240e2862080b3 0xe9c1d286fc80d7 0x2464918acc810b)))))) (q (q (q (q (q (w 0x25612b82590ccd 0x20204bc3e510bd 0x341e480950596 0x18fc31e890311aa) (w 0x2062ce80b70122 0x23616586c90119 0x19ac1e482cb06fd 0x19d433e800d120e)) (q (w 0xb3c341400d816e 0x30ac342873908ae 0x21ec05b886f0102 0x211442f87fd000a) (w 0x412040c059106a 0x1cbc1e285c10a7e 0x167431f863d11aa 0x26fa048c645085e))) (q (q (w 0x1cb445885e301e6 0x20443e409b8a1a 0x2407d4081812e 0x9bc604808f050a) (w 0x90c1bc8c0b0732 0x226c06a80570132 0xa4c085875f00fa 0x95409a82810522)) (q (w 0x117c30281e70c4a 0x211405b80810b06 0x1443d8059012e 0x40442f87fd0efe) (w 0x2a1414780748013 0x17041d282ab0472 0x1cbc45883c50f1e 0x95c31f863d11aa)))) (q (q (q (w 0x167405b862504b2 0x5fc02c881d106a 0x21ec04b8845106a 0x226a03ac85f000a) (w 0x79c156817f0502 0x1d443e860502ae 0x21ec02c862504aa 0x2dc41a885f000a)) (q (w 0x1ff40048097108a 0x1d608081828013 0x28a040c10112c1 0x4044dc408f8202) (w 0x27e08089ba8133 0x2752050c10111fd 0x4041aa40a38202 0x29e0808232814b))) (q (q (w 0x282a061c101048d 0x40413240cf8202 0x36e08086d881a3 0x217a024c1010091) (w 0x1ea004c00907d6 0xfb42bf87f5116e 0x30ac006407b8012 0x1712006c0b71302)) (q (w 0x25204dc59d0136 0x167400685170c92 0x23438384fb04ae 0x203c25d80b70122) (w 0x26c2006c09b10b6 0x1bcc1e483c5060e 0x2f6439d873d11aa 0x343ab823d0502))))) (q (q (q (q (w 0x1fd4118809b04aa 0x218405b850d0976 0x164416883d10b2 0x241f683e90022) (w 0x241f6886300f6 0x1ee4e383c8801b 0x143405b885b0085 0x16dc1f4883d10b2)) (q (w 0x10e1f680110eca 0x1aac1e2808514a9 0x1ec31f864111aa 0x1bc44c9407b80ca) (w 0x2ae4183812f0946 0x5fa042c3890792 0x216c416885900f6 0xe94049407b816e))) (q (q (w 0x143405b83c5010a 0x1b3a042c3890716 0x218403d8085066e 0x20b441e88590086) (w 0xfb41f4880f10b6 0x3443180110eca 0x3600483ed00b2 0x15fc021c23100e5)) (q (w 0x3400483d1040e 0x79c0968078801b 0x15dc008885900b3 0x34416883d00ca) (w 0x3600483e907da 0x2600683ef0011 0x21f4004868b10a5 0xcf46208a80801b)))) (q (q (q (w 0x1f2402a4073868e 0x1a9c352862b0e5e 0xd0419e82bd0d5e 0x2afc4fe4079868e) (w 0x243fe800d10f6 0x17d428e809880f7 0x160430280d1010b 0x2462298bc0811b)) (q (w 0x214c1dd886f103a 0x1f43af40938012 0x9cc05580ed0137 0x37e1408a51100a) (w 0x1e442f877f011a 0x20d443784490126 0x24429841b10d2 0x190c15282b48127))) (q (q (w 0x225c4488b750e16 0x201433a867b0cfa 0x308c5b540e3959a 0xe2437183db01c6) (w 0x20745e0842105c2 0x38e004885310de 0x123424482d91869 0x250c05581070efe)) (q (w 0x15d434a8675159a 0x214c07184b708fa 0x16042db8009106a 0x3961dd841b001a) (w 0x2f0417083891431 0x207407280650992 0xeec03d883510de 0x2a5a072c00910a6))))))) (q (q (q (q (q (q (w 0x1cb434485c3129e 0xb441408b451152 0xce41a3885f0c0a 0x1ff4006809301ca) (w 0x24429886900f6 0x14dc0d681a68127 0xf345df40e58a5e 0x15d408a82c50912)) (q (w 0x39e07284b708fa 0x294445486870e16 0x16dc43780d10502 0xe1c1dd841b0b02) (w 0x1ff442f86050d7e 0x242068c4490efe 0x21bc40e80d100f2 0x21a441a800d10a6))) (q (q (w 0x95c12a80090776 0x1ec04985bf04b2 0x253c1b987d28123 0x1a0c34489030c86) (w 0x22a4144863481a3 0x79c21080d10dbe 0x2d1438280e681a3 0x309c1408a510d7e)) (q (w 0xce419e807905a2 0x24442f860501a2 0x95c12c85bf0efe 0x214c437881d0126) (w 0x2441a87fd001a 0x106c434807b0b6e 0xcc16840798776 0x1ccc45482810067)))) (q (q (q (w 0x2442983d70db6 0x101c42f860510d2 0x343fe8079080a 0xca03cc00907fa) (w 0x1dfa019c77f01be 0x217c3028033086a 0xce43487fd001a 0x1ec0198ac71089)) (q (w 0xebc034403380f2 0x1d7c087805b0b5e 0x1c4c2c0808d14a2 0x240c02a405b886a) (w 0x16c5f2863f0c7a 0x156004885310de 0xd3c168809b14a1 0x1c4c02a80ab01da))) (q (q (w 0x55c0ef801480ab 0x1d7c04f8653017e 0x34302845b184e 0x217c302843500aa) (w 0x21a441a87fd001a 0xcc3bf825704aa 0x3cc4e6401580f6 0x5442280b718b6)) (q (w 0x24429886f103a 0x253c32a401580f2 0x37c5d980728067 0x21bc40e877f1782) (w 0x106c42f8605106a 0x2a0435480e480ab 0x9642df8bc1067a 0x1014229805504ae))))) (q (q (q (q (w 0xb9c3fe886f103a 0x214c41a8a110976 0x1ec00a84490012 0x20cc2e34055801a) (w 0x142c4d9872d0052 0x1dfc21a80df0bea 0x4cc40e844d08a6 0x2442982e70942)) (q (w 0x181422488350976 0x3403d801510be 0xa61dd80550ffa 0xdd415781df073d) (w 0x1a24396803280b7 0x16c14088a90f56 0x114c3ea88330672 0x1dfc33586bf089a))) (q (q (w 0xa412a825704b2 0x112442f860500aa 0x1ff4006886f103a 0x12840998a1100f6) (w 0x12ec004885305ce 0xa61dd8015106a 0x170c540840901c5 0x2b3405689670b8e)) (q (w 0x217c30282af04aa 0x22a43af828103be 0x1ccc315872f0d56 0x8bc36d86d30dae) (w 0x1ff4006881d0052 0x28440f382e700f6 0x12ec004885312ea 0xa61dd8835002a)))) (q (q (q (w 0x9642df815b1819 0xc9c45f870f04ae 0xa442280b709d6 0x21bc40e84a10266) (w 0x2442982e700f6 0x5641a80150976 0x18144cd402987e2 0x1ff40048029001a)) (q (w 0xf145e587d88067 0x1dfc019841b0b4e 0xa442280b70746 0x34302800910a6) (w 0x299401340298ffa 0x2114550877f0ebe 0x116c613830b07e2 0x3442f80290892))) (q (q (w 0x214c43480150ffa 0x283400a400d8012 0x18ac1b98308802b 0x3bc36d809d0c8a) (w 0x316c4fc80f3110e 0x311c05b886f103a 0x2442981e70746 0x360068015108a)) (q (w 0x5623e85750095 0x270a013c10b00e9 0x2942014ca510532 0xa6404240338216) (w 0x1c4c1cf834f01da 0x1422025c5a70c0a 0x15608484890216 0x10a02dc3f30019)))))) (q (q (q (q (q (w 0x20ca021c85711ce 0x168c5b185c308a2 0x18ac4588735165a 0x79c28b82010cea) (w 0x32034c59d0a1a 0x7e43d7407387ee 0x1c3c0ad88ee80f3 0x16fc12b82590266)) (q (w 0x254c275841f083a 0xe8c0f388bf064e 0x1dc403dc4bb05ce 0x1de43bd876d07ee) (w 0xfcc3b98bbd0022 0x243ba80790f02 0x1e63bb876b001a 0x2162042c10310a9))) (q (q (w 0x298c042408d8022 0x2460468863105a 0x3404881950fe9 0x20f400683f50012) (w 0x2400680850a8e 0x236046800c8123 0x240428a111059 0xfd4046800d0122)) (q (w 0x2142a3883d001a 0x2162048c009001a 0x24e56d80111422 0x26e00683f30121) (w 0x26c048817b0059 0x2400680850a8e 0x246004884a805b 0x2440468a631059)))) (q (q (q (w 0x262046c00d07ea 0x218a04cc2b10526 0x23404dc7f5032a 0x24c425408d801a) (w 0x236046800d0012 0x24e30682310185 0x23205fc52910d9 0xbb4393405b80b6)) (q (w 0xe8c20f8c0d174e 0x13e45d3408d8b3a 0x96404689cd0d96 0x1674034851704ae) (w 0x26405240698746 0x6f4431875703be 0x216c40780690462 0x27e400888590aee))) (q (q (w 0x216c41e87f50aee 0x440488859101e 0x16c0168079001a 0xa4c08580a280d3) (w 0x8c4049806b14a2 0x183402d802d00f2 0x20fa035c069001a 0x20a2046c0111422)) (q (w 0x1fc4035808d07ee 0x16c00680091076 0x714021405b80d2 0x44004884d0fe6) (w 0x316a021c02d001a 0x1fdc035c0930502 0x236008881310ca 0x18ec36984ed00f5))))) (q (q (q (q (w 0x2dc17383a307b2 0x3403c8069011a 0xb6016805b0086 0x20c4401806b0fdd) (w 0x1e40068043005a 0x341fb805b00d2 0x164426402d80d2 0x3400480650022)) (q (w 0x2dc01680091056 0x105c417400980b6 0xb2021c01110ca 0x10c4e0805b0582) (w 0x3402d802d0012 0x2403980688013 0x1ccc39c88628013 0x36004858d0e4a))) (q (q (w 0x2fca016c27b0011 0x1dd2021c1d1053e 0x1ea202cc7810196 0x2b44cc81af06de) (w 0x191439986371152 0x2a6438c88910e4a 0x212c407805b8012 0x1a6004800d000e)) (q (w 0x1ae170838915c1 0x1c94315885b0355 0x1a408b88610e32 0x34003884b1532) (w 0x269c0da40698012 0x5cc2728a9d0752 0x1314454811907b2 0x1c6c39787250e66)))) (q (q (q (w 0x25a438c89151122 0xb9c0048a990e46 0x212c08b886100e7 0x2442d880f000e) (w 0xf94006c00d00d2 0x24043817a80d3 0x24262817b0042 0x8406c88468043)) (q (w 0x860348009001a 0x2154034c0050fe5 0x86006802100f3 0x1ee43980050ff1) (w 0xf9400486fb02f5 0x1ec0108069001a 0xf9442a4069801a 0x21c0bf8846810f))) (q (q (w 0x1ec01087250c8a 0x1a4004800d1532 0x1a60e080088043 0xfa043c3e510ae) (w 0x1ccc034884900c2 0x21c392862b0c8a 0xfe0048a99001a 0x2431d80471531)) (q (w 0x86010803f00ca 0x8401fc73910ed 0x2454c87250e66 0x11e0bd88468043) (w 0x21e05b83e51091 0x1a443f80051001 0xa2413b4069801a 0x1ccc26288a900c2)))))))) (q (q (q (q (q (q (q (w 0x2a64392862b0c8a 0x215c04380618012 0x840068069038a 0x845738008810f) (w 0x1c94399803f010e 0x1e2010c0091532 0x283a01fc009000e 0x22a41128c2b04b2)) (q (w 0x191439981e7159a 0x18ac3478007109e 0x2f940048a990e4a 0x2454c87250c8a) (w 0x36c1808a06810f 0x195c3ec81df007a 0x2bcc3aa8289024a 0x18140f388a9044a))) (q (q (w 0x1c9439983050fe6 0x1c426880b1532 0x19400f403d8012 0x2b43ba803d003f) (w 0x3401f80870166 0x2a64392884f1016 0xf60048021000e 0xfc003884f00c1)) (q (w 0x55c04f40618012 0x9543aa87f30c0a 0xfc030806f006a 0x1c94315800d0b0e) (w 0x213c54c8719122a 0xf401080071016 0x167c11b40358012 0x269c5a3818f02b6)))) (q (q (q (w 0x254333894312ce 0x22a430b82890506 0x1ccc26281e70152 0x1c6c39787250c56) (w 0x2454c87210e16 0x1c405884f0776 0x7c004800b007e 0xd405980ad007e)) (q (w 0x1c427880b007a 0x2a64392800d0042 0x75c013401f8012 0x2f9431b80088043) (w 0x2454c87250c8a 0x224456a8072804f 0x1c6448a82e705f2 0x9c01ac0091532))) (q (q (w 0xc42013c01f00d2 0xf649c86b513d2 0x2426280230856 0x1865908008807f) (w 0x24037c4c500b6 0xe2c27c807080e7 0x198401f803d0b42 0x1c2c38d872f0e4a)) (q (w 0x19426280230e42 0x2a64391896900d6 0xf62e780238012 0x2a6438c803f9122) (w 0x21dc03080ad0166 0x1a2c0398009098a 0xd400f802700d2 0x1ffa013c01f00d2))))) (q (q (q (q (w 0x2400580cb0312 0x2412e805a80c3 0xa040ed80ce80b7 0x242c388a902ae) (w 0x1c9439980698c0a 0x16c3b08a9900b2 0x2c06583d1001a 0x1ffc004801f004e)) (q (w 0x9c005801f0196 0x2a6400680610012 0x2400f8027098a 0x186303820080b7) (w 0x1be004806f003d 0x1940048a491531 0x22443ad803c80e3 0x2a6431d85db0e32))) (q (q (w 0x1bc03880ad0166 0x9c00f800900b6 0xea415c83d6807b 0x27c12a8a330046) (w 0x1c6c397858702ae 0x176c54c87191122 0x2b405980090c76 0x1bc01e860500e2)) (q (w 0x9c00580cb00b6 0x36006801f0012 0x2b4059863b007d 0x2a6438c87f900e2) (w 0x176c037800d0012 0x3602d801f004e 0x3402d8035003d 0x21b4003884c801b)))) (q (q (q (w 0x21fc0038854803f 0x200400387f28047 0x212c0038862804f 0x213c0038876806b) (w 0xfe5128860807b 0x20f202dc0791095 0x14431406f808e 0x8e011805b000e)) (q (w 0x1c63f780051059 0x216a01fc3f1007d 0x32c023407380f6 0x11e08b805b0006) (w 0xb4011c023004d 0x16e004804707a2 0x218400483f10015 0x16c41b802d10fe))) (q (q (w 0x1c41c405b801a 0x1c3ba40799056 0x2c42440078f06 0x1e4043c3f100f7) (w 0x2360048035001a 0xd404683bb03d5 0x9c004800d00f2 0x18da046c02d0012)) (q (w 0x2460048ac10d72 0x24e00488c3010d 0x35407984130c5d 0x126c17680b88133) (w 0xec2f08731168e 0x24c41887ef1072 0x1c84385871b07a2 0x19140f383731582)))))) (q (q (q (q (q (w 0x1ccc08c84b90c56 0x163438c88910e4a 0xee05680091186 0x2d1c0b983690099) (w 0x216c2f089a709f6 0x230c04c80ad0076 0x207c04884b90232 0x108c11283730512)) (q (w 0x1ccc0f38ac11152 0x224438d872f0c56 0x1914390870b0e32 0x1a2c004858d0e4a) (w 0xee02d800d011a 0x269a026c0b10fe5 0x182048c1ff0a7a 0x21a030c2050696))) (q (q (w 0xb404680090006 0x1dc40348750810f 0x3404388390fde 0x1c94399802d0076) (w 0x218a034c0090b1a 0x922043c0090016 0xd5c19483b10156 0x24ec19980610d2e)) (q (w 0x16dc268847d090e 0x1862ba82d50e5e 0x14e41b086590719 0x24e094829d0a22) (w 0x1c6c31580611511 0x242c687250eee 0x24ec062831880c3 0x15d416a84d108fa)))) (q (q (q (w 0x374582814a8133 0x25204fc009098e 0x187c30b86c50126 0x1c2c38c89151122) (w 0x24e00484c70e42 0xeac20980f10139 0x51c04f81fb0126 0x198427980d500be)) (q (w 0x18ac04887191122 0x1c94322871b0e5e 0x242638b210b1a 0x2dbc049405f84ae) (w 0x17c05980ad03fa 0x18412a809910b2 0x3459087770eae 0x1c94330805b0b6e))) (q (q (w 0x23403480870b1a 0xec00484c7005a 0x1a4416806910b6 0x22c423d4009801a) (w 0x3639189690e32 0xb603a8009015d 0x6a01dc50d02f1 0x2c6402a85c913f6)) (q (w 0x5408d82f306a6 0x9e42c2847d03c6 0x156004822b01fe 0x16e42a83e510c1) (w 0xa4168403f807e 0x2ec02fc4350ca6 0x2184004860500b2 0x2ac3b0868b10fe))))) (q (q (q (q (w 0xfc41b829b17ca 0x131c2c887250c8a 0x16c1e8836501fa 0xda01fc0090ffe) (w 0x75c03a403787ca 0x16e01d885880b3 0x78c09e89fb02cd 0x84c064801b00b6)) (q (w 0x8ac13a846d0ae6 0x2407f87f504e2 0xdc01f84c507ca 0x16e01f80cb0046) (w 0x16c023c047007d 0x277c295836280b7 0xaf4146817901aa 0x1941dd8441058e))) (q (q (w 0x1c9433086450e66 0x132c2c8872312d2 0x1a63b580618012 0x18403480050eed) (w 0x16e02d8037007e 0x16c030c3e50069 0xfe023803f0196 0x1ff2023c3e9012e)) (q (w 0x141ff405b807e 0xfc43d8a0d00b6 0x16e3c3803f808e 0x674034c3f315b5) (w 0xfcc02380850022 0x2240284087807e 0x15ec2fd8a1100a3 0x21c03483f310c6)))) (q (q (q (w 0xfc023808500b6 0x2402840478012 0xfcc023885880a3 0x122201fc03f0022) (w 0x2ccc246404788da 0x16dc13c81e3002a 0x16e00480ff007e 0x29c063826b00bd)) (q (w 0x97a02fc0090c0a 0x21e1138223024e 0x21c14182890cd9 0x21e31d83230cd2) (w 0x2360f980c10431 0x1fdc041c22b0105 0x20a048c0090ef2 0x1fd43bb80838012))) (q (q (w 0x1fca049c00901fe 0xfa04ac3e50106 0x1543ba40999622 0xfc2db876b0ef2) (w 0x2407f80950132 0x2407f8095000e 0x1fbc041877080ab 0x291c5e08024812b)) (q (w 0x2d0446c83a90a1e 0x27ac17c89b302e6 0x1ccc31d82e70b4a 0x224438d872f0e4a) (w 0x1c8c4b48719122a 0x1d3204cc4c50b1a 0x7402480530456 0xa8c0ba819b027a))))))) (q (q (q (q (q (q (w 0xbcc1a982750a12 0x11f40f1801500b6 0x2407f803f0b6e 0xeec04c8090802b) (w 0xfc402a8095002a 0x2407f803f0126 0x14e004808c802b 0x543fe80830efd)) (q (w 0x212a00ac00901fe 0xde01b882b07e2 0x7b422784e91139 0x5e406a89df06c6) (w 0x18ec1468223110a 0x167402186450e66 0x22c43928661098e 0x10e0048b690e32))) (q (q (w 0x1674215800d0776 0x1c8c4b4871b0e5e 0x156263806516d2 0x36006842b0085) (w 0x5401b8055007d 0xaba02ac0610087 0x31c13584350052 0x16e0048605014e)) (q (w 0x18440e78035000e 0x215c0138065003e 0x198402a87550086 0x5401b8b690e4a) (w 0xd402f8006803f 0x15442b8755003e 0x2fd200fc043004e 0x7a013cbc10e52)))) (q (q (q (w 0xd5c07640378d16 0x1344243893b0d2e 0xfc2db827905aa 0x10e00480c708fa) (w 0x156096826916e9 0x10a030c36b105d 0x20b43fa877704d6 0x17c3a840438012)) (q (w 0xfc43f788390ee2 0x1c6402a80610086 0x7c2c687250e66 0x694021c015006e) (w 0x7c40504055803e 0x1d64302805b009e 0x243bc886d0fee 0x9c0128086809f))) (q (q (w 0x1c94399863b0856 0x1c8c4b4871b0e5e 0xf5a012c4c70b1a 0x9e29d8ad101e6) (w 0x1d6c3bd805f10ed 0x13c01380250ff2 0x224433083bb0b9e 0x25a40358a110e32)) (q (w 0x19145f280ab0e46 0xfc032858d0e4a 0x7c021803700aa 0xa34551401f802a) (w 0x7c04b8852804b 0x1d7a01bc68b004f 0x1ff401b887d00be 0x9c508886910be))))) (q (q (q (q (w 0x7c5068835002a 0x29a00ac01f0efe 0x5200fc0090c0a 0x75c024402787d2) (w 0x9201bc261011e 0x12f4012403f825a 0x9c1314025825a 0x225c5db4027802a)) (q (w 0x6c01b87f48087 0x14c1a285b507e6 0x9e407f8089038e 0x1a201bc009002a) (w 0xdc01380151422 0x9c1f98858804f 0x11a00ac0150022 0x42413c81970342))) (q (q (w 0x42402c800901fe 0x6410a806d03e2 0xb2407f827904d6 0x2ae200cc0090456) (w 0x3e4244402797c6 0xde0048279091a 0xdc10d86830b29 0x9e401c800904f2)) (q (w 0x38201bc009002a 0x84a023c00904ce 0x2400a82790116 0x2407f8089038e) (w 0x13e00480a68093 0x183a029c5470109 0x156004826b04fa 0xcd202cc0090429)))) (q (q (q (w 0x2410d405b8012 0x186004821280bf 0x9e2034c00903e5 0x240f8406b8012) (w 0x20e004810c80db 0x9c2042c0090239 0x2423640878012 0x23600484ce8117)) (q (w 0x2172047c00909c1 0x242be40918012 0x256004844a8127 0x78204bc0090bb1) (w 0x2405e40998012 0x27e0048316813b 0x1772050c00904d5 0x2435640a38012))) (q (q (w 0x29e004842c814b 0xbca054c009057d 0x2404440ad8012 0x2be00480fe8113) (w 0x762058c0090455 0x2400940b38012 0x26004800e8027 0x212a007c3b50541)) (q (w 0x19c23940b7916a 0xbbc3418c1111aa 0x2112033c951044e 0x284441a407780ee) (w 0x25406640b990a6 0x25600a80190592 0x216442f82110075 0x25441680b30092)))))) (q (q (q (q (q (w 0x22c030805900d2 0x2bc3fa80870162 0x48a04ac01500d6 0x2f542c640bb824a) (w 0x218404a80bb8176 0x15fc26d809e817b 0x1fd443080bd10be 0xdb40f68234813f)) (q (w 0x113c12089df0256 0x263c451822302f2 0x191439984c9051a 0x1c2c38c88b10e4a) (w 0x18ec05eca990e42 0x20b442d8015107a 0x3064308095013e 0x4b414686bd0d01))) (q (q (w 0x4445c805b10b2 0x27c41680c110be 0x218404a87f5010e 0x1fd400c8776810f) (w 0x2cc58888588033 0x6404380150fea 0x166402a8776812b 0x15fc02481c70112)) (q (w 0x1ac00c809510be 0x12605d80198bb6 0x18ec02480bd1059 0x6400a883d10b6) (w 0x4401288588093 0x167400c804910be 0x5441e80b7010e 0x21aa012c3eb0033)))) (q (q (q (w 0xea024c7f7000a 0x16201dc025090a 0x88c3bc81e50142 0x95404540558162) (w 0x1cbc035801701a6 0x1fdc1468054802f 0x164439287330076 0x94057806b090a)) (q (w 0x21ec00287fc8077 0x641f6803b00ab 0xc3c23c8a9a810f 0xe241718a9d02b6) (w 0x1cf4379892f00d6 0x21a045c73f0e16 0x641f688691646 0x20cc56c40958076))) (q (q (w 0x35c311409f981a 0xaa05bc3c7126e 0xe9c1de85cd070a 0x27c0b68083016e) (w 0x193435a82290266 0x9c5f186330cd2 0x2354397878f0646 0x28402c81e5051a)) (q (w 0x1bcc3858add0efe 0x1d040458733002e 0x1d0c39d873d0e7e 0x16743fe80b1012a) (w 0x20d42868211010e 0xec422886f10d2 0x18ec00a806b004a 0x5e00c83ed015e))))) (q (q (q (q (w 0x9603a806d00bd 0x1c9439987e302f1 0x16143f784c51532 0x641f580150166) (w 0x9e00b847d03c6 0xbec09d802d041d 0x161424984ab095a 0x23409d80248057)) (q (w 0x235c0df801c804b 0x21ec0b1802b004a 0xe42c283ed004e 0x12241a982dd005e) (w 0xfac00a806b015e 0x78c05680190bb6 0x88200ec01708fa 0x13143998bc51672))) (q (q (w 0x1fbc20f841d0e4a 0x1c742c687f90fe2 0x1ff42ce863b002a 0x25c46b81e5024a) (w 0x16dc2848171030a 0x2b427b8353003a 0x78c01c80b30912 0x5c23e858507d6)) (q (w 0x5403580af07da 0x12200bc0190bb6 0x16343928733059a 0x21a200ec019002e) (w 0xfb43fe402587da 0xae3c3887a804f 0x4b4146827f17a5 0xac0028026805b)))) (q (q (q (w 0x20da002c019003a 0x10418e401d80e2 0x9e3378ad1044e 0x5c31d80730179) (w 0xfac00e801500de 0x1400880550032 0xfac41a40058032 0x233a017c011003b)) (q (w 0x1b3405e80398482 0x88c095854303de 0x115c41f886517ba 0x541468b91161e) (w 0x1ccc263859d0c76 0x1c6c46a87250c8a 0xee00b800516d2 0x150c09586cd119d))) (q (q (w 0x263c4ef84570482 0x16741468b910446 0x54414883111aa 0x1c6c39287330c8a) (w 0x5c00284c716d2 0x10600c83eb0c76 0x131c2ce80650019 0x1c8c4b4871b0e5e)) (q (w 0x10400b800516d2 0x18c1658110801b 0x1ad435080270002 0x1cdc22b844f09d2) (w 0x343c7828d1722 0x25a401d84930082 0x1c8c39988d50e5e 0x2da4392871b0e32))))))))) (q (q (q (q (q (q (w 0x5c1e8863b098e 0xfb44224001800a 0x143425e802c801b 0xbc0124027802e) (w 0x9e0008019004e 0x167400c803f0049 0x9c2648001000a 0x3c00d4025802e)) (q (w 0x28405180a5011e 0xbec3af877f1812 0x49428584b505fe 0x88c4c78a1b03ca) (w 0x16dc2ed88971162 0x3e14680110b0a 0x8340a980450d21 0x62c44287430e66))) (q (q (w 0x6e1468be30c2e 0x41c32380d30c71 0x89c0a680910d06 0x10ac00d812b00ba) (w 0x1c145f580d50482 0x1cb431e865b0d4a 0x18ec035828d001e 0x11f426480050b3a)) (q (w 0x5400c800d10de 0x9400887fd00ca 0x601380170002 0x19ac34884fb0b81) (w 0x16022861d0c2e 0x132006c0150aad 0x6400a800d0006 0xfdc422400d8002)))) (q (q (q (w 0x27f2007c0151052 0x1da00bc46b00a6 0x6e00680150002 0x6a012c1e910a5) (w 0x20aa013c01907ee 0x340078027116a 0x81a006c0010032 0x24c028860d0d16)) (q (w 0x2bc00d81c70112 0x341828019002a 0x94286802c801f 0x6c34585870992) (w 0x60068001001e 0x217a006c07b1089 0x84154400f806a 0x1640f282230502))) (q (q (w 0x2bc0358395008e 0x1c00a80b1001a 0x163439287331002 0x6600080150016) (w 0x28406180330565 0x3c3fe86050162 0x1dfc000801910fa 0x7c129400f8032)) (q (w 0x217c43e89550162 0x3400783d10006 0x26c001c0150002 0x12a4028400f8002) (w 0x3c3cd83f70126 0x2bc00181c70112 0xe000801500d6 0x217a007c00b0e05))))) (q (q (q (q (w 0x1e200cc8630016 0x54000801907d6 0x400c801d07a2 0x49c002401b802a) (w 0x2b440a981ed0256 0x1cbc3998223044e 0x2fac390870b0e36 0x1c94322824100ca)) (q (w 0xc82002c4c90b16 0x132417e87b103a6 0x3004348401d80ca 0x28ac0a286170026) (w 0x2a402f81e5044a 0xa24141801d020e 0x1c05580a1000a 0x90406a88010046))) (q (q (w 0x1cbc3308733007a 0x2fac390870b0e36 0x13242c587250c8a 0x18ec035800b00ca) (w 0x541e88001001a 0xda002c0030036 0x41c02f841b0ac2 0xabc36e897f0052)) (q (w 0x197c321875f0566 0x1a043438689039e 0x1ff4050806b17a6 0x4b4182814300ca) (w 0x10c32d400790d2 0x17d40e7850b029e 0x4b40038281055e 0x1ff405084c910d2)))) (q (q (q (w 0x1f4025400780ca 0x17bc528851b049e 0x1842ae80690be6 0x2e050860500be) (w 0xe64297833113ed 0x146c2d38713070e 0x89c09284b50a16 0x19043af88970e16)) (q (w 0x28c4bf82ff0c7a 0x1324182806b0016 0x1943fe845f0b06 0x202005c47d002a) (w 0x29442fa85f30a3a 0xa0404c875e8027 0x1c00980850016 0x160c00680090056))) (q (q (w 0x6c3fe860508be 0x64002887d0006 0x143bf80150002 0x41c01880a6800b) (w 0x52c12989bd00ae 0x196c1c78b9d029e 0x73c0df80430a46 0x17d4157850b1692)) (q (w 0x2e4096801500d6 0x1e050860510d2 0x16843d283710cd5 0x614608853d0a72) (w 0xa045288bd300ce 0xbb44ba8a11025a 0xe2004c4bd16a2 0xce431e86c703de)))))) (q (q (q (w 0x11246138b7512c6 0x255400480b5000e 0x28445a8897505da 0x18ec434812d097a) (w 0x21f443780170006 0x6400788530746 0x54000800d000a 0x169c18d8712800f)) (q (w 0x1ac26882f5091a 0x1814009808508fa 0x2600a83fd0b02 0x3ac04e840f076d) (w 0x10e4129807f01da 0x25540508009184e 0x1ac003847d0b02 0x1400780b510fa))) (q (q (w 0x1600a80010032 0x180c02d804f0ead 0x1400088630fea 0x2600283ed000f) (w 0x442b83f7017d 0xc00480050022 0x7c3a84001800e 0x1d52005c7ef00b6)) (q (w 0x28443f9805b003e 0x7c3ac400b8016 0xfdc00587f700b6 0x2400380010022) (w 0x3000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  intro h12 h15 h16 h27 h28 h44 h56 h58 h59 h64 h91 h108 h114 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u14 := (R u16 (R u15 (R u12 Z778 12) 15) 16)
  have u8 := (R u16 (R u15 (R u12 Z782 12) 15) 16)
  have u32 := (R u16 (R u15 (R u12 Z783 12) 15) 16)
  have u48 := (R u16 (R u15 (R u12 Z784 12) 15) 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4078 u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1311 u28 28) u58 58),(R u108 (R Z2275 u76 76) 108),Z3296⟩,⟨Z291,Z1553,(R u114 Z2580 114),Z3572⟩,⟨(R u85 (R u65 Z868 65) 85),Z1813,(R u114 Z2796 114),Z3823⟩,⟨(R u85 Z1073 85),(R u101 Z1998 101),(R u121 Z3036 121),(R Z3959 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z2351 u14 14) u48 48),Z3328⟩,⟨(R u65 Z440 65),Z1643,(R Z2618 u59 59),Z3645⟩,⟨(R u114 Z929 114),Z1867,Z2852,Z3862⟩,⟨(R u85 Z1109 85),Z2064,(R u57 Z3112 57),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4118,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1456 21),Z2374,Z3436⟩,⟨Z495,(R u101 (R u65 Z1698 65) 101),Z2656,Z3690⟩,⟨(R Z983 u91 91),(R u37 Z1910 37),(R u57 Z2927 57),Z3885⟩,⟨(R u85 Z1166 85),Z2135,(R (R Z3179 u58 58) u64 64),Z4024⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4139 u48 48),(R u12 Z156 12),(R u12 Z156 12)⟩,Z1527,Z2416,Z3515⟩,⟨Z714,Z1770,Z2693,Z3746⟩,⟨Z1036,(R u37 Z1959 37),(R u121 Z2943 121),(R Z3916 u8 8)⟩,⟨Z1222,(R u108 Z2205 108),(R (R Z3232 u59 59) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1317,(R u37 Z2284 37),Z3303⟩,⟨(R Z298 u69 69),(R u27 (R u15 Z1570 15) 27),(R u114 Z2589 114),Z3578⟩,⟨Z894,Z1822,(R Z2803 u120 120),Z3828⟩,⟨(R u21 Z1078 21),(R u56 Z2017 56),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4103,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2359,Z3337⟩,⟨(R u65 Z450 65),(R Z1653 u80 80),Z2639,Z3654⟩,⟨Z943,(R u101 Z1891 101),(R u56 Z2863 56),Z3868⟩,⟨(R u21 Z1130 21),(R u57 Z2076 57),(R u121 Z3132 121),Z4008⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4123,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1481 85),Z2382,Z3491⟩,⟨Z505,Z1723,(R u56 Z2666 56),Z3708⟩,⟨Z993,(R u101 Z1932 101),(R u121 Z2931 121),(R Z3900 u8 8)⟩,⟨(R u85 Z1170 85),(R (R Z2143 u44 44) u58 58),Z3192,Z4029⟩⟩,⟨⟨⟨Z173,Z4151,Z173,Z173⟩,Z1533,(R Z2434 u79 79),Z3522⟩,⟨(R Z720 u80 80),Z1774,(R u37 (R u21 Z2716 21) 37),Z3767⟩,⟨Z1041,(R u37 Z1970 37),(R u121 (R u114 Z2974 114) 121),(R Z3944 u14 14)⟩,⟨(R u57 Z1242 57),(R u108 Z2252 108),Z3246,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4086 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1330,(R u101 Z2311 101),Z3317⟩,⟨(R Z400 u80 80),Z1583,(R u114 Z2593 114),Z3602⟩,⟨(R Z908 u50 50),(R Z1842 u44 44),(R u56 Z2813 56),Z3833⟩,⟨(R u21 Z1085 21),Z2044,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z3992⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4108,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1438,Z2366,Z3353⟩,⟨Z469,(R Z1657 u80 80),Z2644,Z3661⟩,⟨(R u27 Z953 27),(R u101 Z1896 101),(R (R u56 Z2881 56) u64 64),Z3875⟩,⟨(R u21 Z1141 21),(R u121 Z2100 121),(R u121 Z3144 121),Z4015⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4128,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1493 85),Z2399,Z3498⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R Z1737 u50 50),(R u114 Z2676 114),Z3716⟩,⟨(R Z1015 u28 28),(R u101 Z1936 101),(R u121 Z2935 121),(R Z3906 u8 8)⟩,⟨(R u56 Z1189 56),Z2170,Z3206,(R Z4035 u32 32)⟩⟩,⟨⟨⟨Z180,Z4157,Z180,Z180⟩,Z1539,(R u108 Z2472 108),Z3540⟩,⟨(R u16 (R u15 Z728 15) 16),Z1788,(R u101 (R u85 Z2742 85) 101),Z3784⟩,⟨(R u85 Z1060 85),Z1983,(R u121 Z2978 121),(R Z3949 u14 14)⟩,⟨(R u121 Z1268 121),(R u108 Z2260 108),Z3259,(R Z4068 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4093,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1338,Z2325,Z3322⟩,⟨(R Z405 u80 80),Z1633,Z2610,Z3632⟩,⟨(R u114 Z924 114),(R u108 Z1852 108),Z2832,Z3858⟩,⟨(R u85 Z1105 85),Z2052,Z3100,Z3996⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4113,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1445 u76 76) u91 91),Z2370,Z3410⟩,⟨Z479,(R u37 (R u1 Z1672 1) 37),(R u56 Z2652 56),Z3668⟩,⟨Z968,Z1905,(R u57 Z2923 57),Z3881⟩,⟨Z1154,Z2112,Z3166,Z4020⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4134 u48 48),(R u12 Z149 12),(R u12 Z149 12)⟩,Z1518,Z2409,Z3506⟩,⟨Z651,(R u114 Z1755 114),Z2683,Z3722⟩,⟨Z1026,(R u101 Z1940 101),(R u121 Z2939 121),(R Z3911 u8 8)⟩,⟨Z1214,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3210,Z4039⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u14 14),Z4161,(R (R (R Z271 u5 5) u8 8) u14 14),(R (R (R Z271 u5 5) u8 8) u14 14)⟩,Z1543,Z2488,Z3566⟩,⟨(R u21 (R u1 Z842 1) 21),Z1801,(R u56 Z2767 56),Z3792⟩,⟨(R u85 Z1065 85),(R u101 Z1988 101),(R u121 Z2982 121),(R Z3954 u14 14)⟩,⟨Z1288,(R u108 (R Z2271 u76 76) 108),Z3263,(R Z4073 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4079,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1312 u28 28) u58 58),Z2276,Z3297⟩,⟨Z293,(R u27 (R u15 Z1565 15) 27),(R u114 Z2583 114),Z3574⟩,⟨(R u85 (R u65 Z873 65) 85),Z1814,(R u114 Z2797 114),Z3825⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),(R u121 Z3037 121),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R (R Z2353 u14 14) u48 48),Z3330⟩,⟨(R u65 Z441 65),Z1645,(R Z2619 u59 59),Z3651⟩,⟨Z930,(R u37 (R Z1888 u5 5) 37),(R Z2855 u120 120),Z3863⟩,⟨(R u85 Z1111 85),(R u57 Z2067 57),(R u57 Z3117 57),Z4003⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1458 21),Z2375,Z3437⟩,⟨Z502,(R u101 (R u65 Z1703 65) 101),Z2657,Z3691⟩,⟨Z989,(R u37 Z1911 37),(R u57 Z2928 57),Z3886⟩,⟨(R u85 Z1167 85),(R (R Z2138 u44 44) u58 58),(R (R Z3180 u58 58) u64 64),(R Z4025 u48 48)⟩⟩,⟨⟨⟨Z157,(R Z4140 u48 48),Z157,Z157⟩,Z1529,Z2420,Z3517⟩,⟨Z715,Z1771,(R Z2698 u120 120),Z3749⟩,⟨Z1037,(R u37 Z1960 37),(R u121 Z2944 121),(R Z3917 u8 8)⟩,⟨Z1225,Z2222,(R (R Z3233 u59 59) u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4083,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1322,(R u37 Z2287 37),Z3306⟩,⟨Z332,(R u27 Z1571 27),(R u114 Z2590 114),Z3579⟩,⟨Z897,Z1825,Z2806,Z3829⟩,⟨(R u21 Z1080 21),(R u56 Z2023 56),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z3987 u32 32)⟩⟩,⟨⟨⟨Z61,Z4104,Z61,Z61⟩,Z1431,Z2361,Z3339⟩,⟨Z459,Z1654,Z2641,Z3656⟩,⟨(R u27 Z944 27),(R u101 Z1892 101),(R u56 Z2869 56),Z3872⟩,⟨(R u21 Z1131 21),(R u57 Z2080 57),(R u121 Z3137 121),Z4011⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4124 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1484 85),Z2394,Z3493⟩,⟨(R Z506 u76 76),Z1727,Z2667,Z3710⟩,⟨(R Z1011 u28 28),(R u101 Z1933 101),(R u121 Z2932 121),(R Z3901 u8 8)⟩,⟨(R u85 Z1171 85),Z2152,Z3198,Z4031⟩⟩,⟨⟨⟨Z174,Z4152,Z174,Z174⟩,Z1536,(R u108 Z2462 108),Z3524⟩,⟨(R Z721 u80 80),Z1775,(R u37 (R u21 Z2719 21) 37),Z3769⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),(R u121 Z2975 121),(R (R Z3946 u14 14) u32 32)⟩,⟨(R u57 Z1245 57),(R u108 Z2254 108),Z3247,(R Z4065 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4089,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1335,(R u101 Z2317 101),Z3318⟩,⟨(R Z401 u80 80),Z1588,Z2594,Z3603⟩,⟨Z920,(R Z1843 u44 44),(R u56 Z2814 56),Z3835⟩,⟨Z1102,Z2046,(R u108 Z3090 108),Z3993⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4109,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1441 u76 76) u91 91),Z2367,Z3380⟩,⟨(R u12 Z473 12),(R Z1658 u80 80),Z2645,Z3663⟩,⟨(R u27 Z954 27),(R u101 Z1898 101),(R u56 Z2882 56),Z3876⟩,⟨(R u21 Z1142 21),(R u121 Z2102 121),(R u121 Z3150 121),Z4016⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1496,(R u15 Z2400 15),Z3500⟩,⟨(R u16 (R u12 Z576 12) 16),(R u114 Z1750 114),(R u114 Z2677 114),Z3718⟩,⟨Z1016,(R u101 Z1937 101),(R u121 Z2936 121),(R Z3907 u8 8)⟩,⟨(R u56 Z1195 56),Z2181,Z3207,Z4036⟩⟩,⟨⟨⟨Z183,Z4158,Z183,Z183⟩,Z1540,(R u108 Z2473 108),Z3545⟩,⟨(R u16 (R u15 Z734 15) 16),Z1791,(R u101 (R u85 Z2745 85) 101),Z3787⟩,⟨(R u85 Z1061 85),(R u101 Z1985 101),(R u121 Z2979 121),(R Z3950 u14 14)⟩,⟨(R u121 Z1271 121),(R u108 Z2261 108),Z3260,(R Z4069 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4094,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1339,Z2329,Z3323⟩,⟨Z406,Z1634,Z2613,Z3635⟩,⟨(R u114 Z925 114),(R u108 Z1855 108),Z2849,Z3859⟩,⟨(R u85 Z1106 85),Z2055,Z3105,Z3997⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1447,Z2371,Z3417⟩,⟨(R Z484 u14 14),(R u37 (R u1 Z1677 1) 37),(R u56 Z2653 56),Z3670⟩,⟨Z969,(R u37 Z1906 37),(R u57 Z2924 57),Z3882⟩,⟨(R u85 Z1156 85),Z2117,Z3167,Z4021⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4135 u48 48),(R u12 Z150 12),(R u12 Z150 12)⟩,(R (R Z1521 u14 14) u32 32),Z2411,Z3508⟩,⟨Z654,(R u114 Z1758 114),(R u114 Z2687 114),Z3724⟩,⟨Z1028,(R u101 Z1941 101),(R u121 Z2940 121),(R Z3912 u8 8)⟩,⟨Z1216,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3211,Z4040⟩⟩,⟨⟨⟨Z284,Z4165,Z284,Z284⟩,Z1544,(R Z2511 u50 50),Z3568⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R u56 Z2768 56),Z3795⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u121 Z3026 121),(R Z3955 u14 14)⟩,⟨Z1293,(R u108 (R Z2272 u76 76) 108),Z3291,(R Z4074 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4080,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2278 37),Z3300⟩,⟨(R Z294 u69 69),(R u27 Z1566 27),(R u114 Z2586 114),Z3575⟩,⟨(R u85 (R u65 Z875 65) 85),Z1818,(R u114 Z2798 114),Z3826⟩,⟨Z1076,(R u101 Z2000 101),(R u121 Z3039 121),Z3982⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4101,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2356,Z3333⟩,⟨(R u65 Z443 65),Z1647,Z2630,Z3652⟩,⟨Z936,(R u101 Z1889 101),(R Z2856 u120 120),Z3864⟩,⟨(R u85 Z1112 85),(R u57 Z2070 57),(R u57 Z3118 57),Z4004⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4121,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1461 21),Z2376,Z3439⟩,⟨Z503,(R u101 (R u65 Z1704 65) 101),(R u56 Z2664 56),Z3696⟩,⟨Z990,(R u37 Z1912 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3896 u8 8) u14 14)⟩,⟨(R u85 Z1168 85),(R (R Z2140 u44 44) u58 58),(R (R Z3181 u58 58) u64 64),Z4027⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4148,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1530,Z2425,Z3519⟩,⟨(R Z718 u80 80),Z1772,Z2700,Z3756⟩,⟨Z1038,(R u37 Z1961 37),(R u121 Z2945 121),(R Z3942 u14 14)⟩,⟨Z1235,(R u108 Z2250 108),(R (R Z3234 u59 59) u64 64),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1325,Z2299,Z3309⟩,⟨Z333,(R u27 (R u15 Z1572 15) 27),(R u114 Z2591 114),Z3598⟩,⟨(R Z905 u50 50),Z1831,(R u56 Z2811 56),Z3830⟩,⟨(R u21 Z1081 21),(R (R Z2033 u8 8) u48 48),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3988 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4105 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1433,Z2362,Z3341⟩,⟨(R u12 Z462 12),(R Z1655 u80 80),Z2642,Z3658⟩,⟨(R u27 Z945 27),(R u101 Z1894 101),(R u56 Z2875 56),Z3873⟩,⟨(R u21 Z1133 21),(R u121 Z2093 121),(R u121 Z3138 121),Z4012⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4126,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1487 85),(R u15 Z2395 15),Z3495⟩,⟨(R Z507 u76 76),Z1730,(R Z2671 u50 50),Z3713⟩,⟨(R Z1013 u28 28),(R u101 Z1934 101),(R u121 Z2933 121),(R (R Z3903 u8 8) u32 32)⟩,⟨Z1180,(R u108 Z2158 108),Z3199,Z4032⟩⟩,⟨⟨⟨Z177,Z4153,Z177,Z177⟩,Z1537,(R u108 Z2466 108),Z3525⟩,⟨(R Z723 u80 80),Z1782,(R u37 (R u21 Z2720 21) 37),Z3773⟩,⟨(R u21 Z1046 21),(R u37 Z1972 37),(R u121 Z2976 121),(R Z3947 u14 14)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u108 Z2255 108),Z3257,(R Z4066 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1336,(R u101 Z2320 101),Z3319⟩,⟨(R Z403 u80 80),(R (R Z1600 u79 79) u91 91),Z2598,Z3613⟩,⟨(R u114 Z922 114),(R Z1844 u44 44),(R u56 Z2815 56),Z3840⟩,⟨(R u85 Z1103 85),Z2048,(R u108 Z3095 108),Z3994⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4111,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1443 u76 76) u91 91),Z2368,Z3401⟩,⟨(R u12 Z474 12),Z1659,Z2646,Z3665⟩,⟨(R u27 Z956 27),(R u101 Z1901 101),(R (R u56 Z2884 56) u64 64),Z3879⟩,⟨(R u21 Z1143 21),(R u121 Z2106 121),Z3155,Z4017⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1500,(R u15 Z2401 15),Z3501⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u114 Z1752 114),Z2681,Z3719⟩,⟨Z1017,(R u101 Z1938 101),(R u121 Z2937 121),(R Z3908 u8 8)⟩,⟨(R (R Z1203 u8 8) u32 32),(R (R Z2191 u44 44) u59 59),Z3208,Z4037⟩⟩,⟨⟨⟨Z186,Z4159,Z186,Z186⟩,Z1541,(R u108 Z2478 108),Z3563⟩,⟨(R u15 Z740 15),Z1797,(R u101 (R u85 Z2746 85) 101),Z3789⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),(R u121 (R u114 Z2980 114) 121),(R Z3951 u14 14)⟩,⟨(R u121 Z1280 121),(R u108 Z2263 108),Z3261,(R (R Z4070 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4097,Z35,Z35⟩,Z1340,Z2335,Z3325⟩,⟨(R Z429 u11 11),Z1637,(R Z2615 u59 59),Z3641⟩,⟨(R u114 Z927 114),(R u108 Z1858 108),Z2850,Z3860⟩,⟨(R u85 Z1107 85),(R Z2058 u120 120),(R u57 Z3106 57),Z3998⟩⟩,⟨⟨⟨Z88,(R Z4115 u48 48),Z88,Z88⟩,(R u21 Z1449 21),Z2372,Z3432⟩,⟨Z491,(R u37 (R u1 Z1678 1) 37),(R u56 Z2654 56),Z3680⟩,⟨Z972,(R u37 Z1907 37),(R u57 Z2925 57),Z3883⟩,⟨(R u85 Z1157 85),Z2122,Z3168,Z4022⟩⟩,⟨⟨⟨Z151,(R Z4136 u48 48),Z151,Z151⟩,(R (R Z1523 u14 14) u32 32),Z2413,Z3509⟩,⟨(R (R Z670 u69 69) u79 79),Z1760,(R u114 Z2688 114),Z3735⟩,⟨Z1030,Z1957,(R u121 Z2941 121),(R Z3913 u8 8)⟩,⟨Z1219,(R u108 Z2198 108),Z3227,(R Z4041 u48 48)⟩⟩,⟨⟨⟨Z287,Z4166,Z287,Z287⟩,Z1545,(R u121 (R u114 Z2516 114) 121),Z3569⟩,⟨(R u21 (R u1 Z849 1) 21),Z1810,(R u56 Z2769 56),Z3817⟩,⟨(R u85 Z1068 85),(R u101 Z1996 101),(R u121 Z3027 121),(R Z3956 u14 14)⟩,⟨Z1305,(R u108 (R Z2273 u76 76) 108),Z3293,(R Z4076 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4081,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1316,(R u37 Z2281 37),Z3302⟩,⟨(R Z296 u69 69),(R u15 Z1569 15),(R u114 Z2588 114),Z3577⟩,⟨Z883,Z1819,Z2799,Z3827⟩,⟨(R u21 Z1077 21),Z2011,Z3052,Z3983⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2358,Z3335⟩,⟨(R u65 Z449 65),Z1650,Z2636,Z3653⟩,⟨(R u27 Z941 27),(R u101 Z1890 101),(R u56 Z2862 56),Z3866⟩,⟨Z1129,(R u57 Z2074 57),Z3129,Z4007⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4122,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1475 85),Z2377,Z3488⟩,⟨Z504,Z1712,(R u56 Z2665 56),Z3707⟩,⟨Z992,(R u37 Z1913 37),(R u121 Z2930 121),(R Z3899 u8 8)⟩,⟨(R u85 Z1169 85),(R (R Z2141 u44 44) u58 58),(R (R Z3184 u58 58) u64 64),Z4028⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4149,(R Z164 u8 8),(R Z164 u8 8)⟩,Z1532,(R Z2432 u79 79),Z3521⟩,⟨(R Z719 u80 80),Z1773,(R u37 (R u21 Z2710 21) 37),Z3763⟩,⟨Z1039,(R u37 Z1969 37),(R u121 Z2973 121),(R Z3943 u14 14)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u108 Z2251 108),(R Z3237 u59 59),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4085 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1328,(R u101 Z2304 101),(R Z3314 u120 120)⟩,⟨(R (R Z352 u69 69) u79 79),(R u15 Z1573 15),(R u114 Z2592 114),Z3601⟩,⟨(R Z906 u50 50),(R Z1839 u44 44),(R u56 Z2812 56),Z3831⟩,⟨(R u21 Z1083 21),Z2042,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3991⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4107,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1435,Z2365,Z3351⟩,⟨(R u12 Z463 12),(R Z1656 u80 80),Z2643,Z3660⟩,⟨Z946,(R u101 Z1895 101),(R (R u56 Z2880 56) u64 64),Z3874⟩,⟨(R u21 Z1140 21),(R u121 Z2096 121),(R u121 Z3143 121),Z4014⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4127,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1490 85),(R u15 Z2398 15),Z3496⟩,⟨(R Z509 u76 76),(R Z1735 u50 50),(R u114 Z2675 114),Z3715⟩,⟨(R Z1014 u28 28),(R u101 Z1935 101),(R u121 Z2934 121),(R Z3905 u8 8)⟩,⟨Z1182,Z2168,Z3205,Z4033⟩⟩,⟨⟨⟨Z179,Z4156,Z179,Z179⟩,Z1538,(R u108 Z2467 108),Z3528⟩,⟨(R u16 (R u15 Z727 15) 16),Z1785,(R u101 (R u85 Z2736 85) 101),Z3774⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),(R u121 (R u114 Z2977 114) 121),(R Z3948 u14 14)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u108 Z2257 108),Z3258,(R Z4067 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4092,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1337,(R u101 Z2322 101),Z3321⟩,⟨(R Z404 u80 80),(R (R Z1605 u79 79) u91 91),Z2604,Z3620⟩,⟨Z923,(R u108 Z1846 108),Z2824,Z3854⟩,⟨(R u85 Z1104 85),Z2050,(R u108 Z3097 108),Z3995⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4112,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1444 u76 76) u91 91),Z2369,Z3408⟩,⟨(R u12 Z475 12),(R u37 (R u1 Z1666 1) 37),Z2647,Z3666⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),(R (R u56 Z2885 56) u64 64),Z3880⟩,⟨(R u21 Z1144 21),(R u121 Z2109 121),Z3158,(R Z4019 u32 32)⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,Z1507,(R u15 Z2402 15),Z3505⟩,⟨(R u15 Z630 15),(R u114 Z1754 114),Z2682,Z3721⟩,⟨Z1022,(R u101 Z1939 101),(R u121 Z2938 121),(R (R Z3909 u8 8) u48 48)⟩,⟨Z1213,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3209,Z4038⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4160,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1542,(R Z2485 u80 80),Z3564⟩,⟨(R u21 (R u1 Z836 1) 21),Z1799,Z2753,Z3791⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),(R u121 (R u114 Z2981 114) 121),(R (R Z3952 u14 14) u48 48)⟩,⟨(R Z1282 u91 91),(R u108 Z2266 108),Z3262,(R Z4072 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4098,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z1352 27),Z2346,Z3327⟩,⟨(R u65 Z434 65),Z1641,(R Z2616 u59 59),Z3644⟩,⟨(R u114 Z928 114),(R u108 Z1859 108),Z2851,Z3861⟩,⟨(R u85 Z1108 85),(R Z2060 u120 120),(R u57 Z3111 57),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4117,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1452 21),Z2373,Z3433⟩,⟨Z492,(R u101 (R u65 Z1692 65) 101),Z2655,Z3689⟩,⟨Z981,(R u37 Z1908 37),(R u57 Z2926 57),Z3884⟩,⟨(R u85 Z1159 85),Z2124,Z3178,Z4023⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4138 u48 48),(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1524 u14 14) u32 32),Z2414,Z3512⟩,⟨Z702,Z1765,(R u114 Z2689 114),Z3742⟩,⟨Z1033,Z1958,(R u121 Z2942 121),(R Z3915 u8 8)⟩,⟨Z1220,(R u108 Z2201 108),Z3231,Z4043⟩⟩,⟨⟨⟨Z288,Z4167,Z288,Z288⟩,Z1546,(R u114 Z2579 114),Z3570⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,(R Z2778 u50 50),Z3820⟩,⟨(R u85 Z1069 85),(R u101 Z1997 101),(R u121 Z3028 121),(R Z3958 u14 14)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u108 (R Z2274 u76 76) 108),Z3294,(R Z4077 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
