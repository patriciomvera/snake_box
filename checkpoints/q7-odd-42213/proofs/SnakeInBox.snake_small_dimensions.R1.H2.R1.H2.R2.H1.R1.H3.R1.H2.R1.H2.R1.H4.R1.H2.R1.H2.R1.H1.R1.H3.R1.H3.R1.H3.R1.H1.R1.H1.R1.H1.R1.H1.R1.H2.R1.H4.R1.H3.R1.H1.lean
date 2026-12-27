import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (lf 155655) (lf 12819316910) (lf 1843297) (lf 3178801)) (node (lf 12013707411) (lf 8560262142083443753096) (lf 136905372803303) (lf 117661971955796)) (node (lf 53328528777233) (lf 8855378520966094717072) (lf 132507192107217) (lf 53328528777233)) (node (lf 8781505959783715618958) (lf 68725987057755) (lf 68726792364093) (lf 8781505959783715618958))) (node (node (lf 13221666949) (lf 125907571875973) (lf 1859683) (lf 3342667)) (node (lf 29139004465157) (lf 14832738501) (lf 1941613) (lf 139653010145376)) (node (lf 1368103) (lf 1744981) (lf 679987) (lf 1368103)) (node (lf 1482805) (lf 105181121517887267174711324) (lf 69827176546398) (lf 1482805))) (node (node (lf 7305658333200028598407) (lf 12027736550504854511622) (lf 9003056068993060733092) (lf 123154966773776)) (node (lf 262164) (lf 13893165199) (lf 139104127590573) (lf 262164)) (node (lf 163831125229612) (lf 6308946002) (lf 9224480056518695862450) (lf 163831125229612)) (node (lf 8254890043) (lf 139103053652125) (lf 141304358969585) (lf 8254890043))) (node (node (lf 96216999387271) (lf 44535120437257) (lf 9076870068535266164902) (lf 131953475846196)) (node (lf 86322065875085) (lf 101553901283135817486237712) (lf 132507192058063) (lf 86322065875085)) (node (lf 15906349229) (lf 136903762043081) (lf 16577781975) (lf 15906349229)) (node (lf 139100906021045) (lf 69825364451415) (lf 3260675) (lf 139100906021045)))) (node (node (node (lf 1204359) (lf 55531042054213) (lf 436900847076114464) (lf 3350935)) (node (lf 14161240211) (lf 1794255) (lf 16712016103) (lf 136353669906516)) (node (lf 1351717) (lf 6107603027) (lf 132507057660081) (lf 1351717)) (node (lf 16174686383) (lf 68725718605853) (lf 68726725247036) (lf 16174686383))) (node (node (lf 4764803079) (lf 1026932878649892996) (lf 1876069) (lf 3318163)) (node (lf 99516339626131) (lf 15906480269) (lf 68727060930605) (lf 138553766936676)) (node (lf 11745419399) (lf 46734747664404) (lf 2007267) (lf 11745419399)) (node (lf 32988905898004) (lf 139103053766869) (lf 141304358985967) (lf 32988905898004))) (node (node (lf 4899020805) (lf 127008023060679) (lf 56631493189671) (lf 109961632350236)) (node (lf 1269787) (lf 1712209) (lf 1135037413527748780) (lf 1269787)) (node (lf 12483674284) (lf 135804653068439) (lf 16712114357) (lf 12483674284)) (node (lf 16845873339) (lf 9298154428528259072156) (lf 141304224751841) (lf 16845873339))) (node (node (lf 114910844559503) (lf 468418346611146760) (lf 57731273498697) (lf 1753174)) (node (lf 8117288054694580748428) (lf 114912858284177) (lf 132507191861423) (lf 8117288054694580748428)) (node (lf 7449485359) (lf 136904298930377) (lf 2056315) (lf 7449485359)) (node (lf 139100905971869) (lf 6376054863) (lf 3211529) (lf 139100905971869)))) (node (node (node (lf 4630585349) (lf 46734412128261) (lf 141302345490649) (lf 3211591)) (node (lf 5704425491) (lf 6241787981) (lf 16175145189) (lf 131955757547606)) (node (lf 1315106069726666756) (lf 6107586579) (lf 9445818464107209818288) (lf 1315106069726666756)) (node (lf 1466419) (lf 53332555702301) (lf 9445872513900345131228) (lf 1466419))) (node (node (lf 11208302727) (lf 56630151028807) (lf 486445941139456036) (lf 3285391)) (node (lf 117108525670533) (lf 7449747535) (lf 13429788193594314162220) (lf 139653412798566)) (node (lf 1368201) (lf 9003002018649834406084) (lf 2023635) (lf 1368201)) (node (lf 4161159206) (lf 139103322218709) (lf 9445881521099734106302) (lf 4161159206))) (node (node (lf 13490004103) (lf 127008023044231) (lf 468430992672604198) (lf 131951865233436)) (node (lf 120409073885339) (lf 62127843434513) (lf 62129856897071) (lf 120409073885339)) (node (lf 4094009381) (lf 9076770979996205891734) (lf 16443547861) (lf 4094009381)) (node (lf 68723570860085) (lf 69825498701915) (lf 1157564759124345056) (lf 68723570860085))) (node (node (lf 7674638256168252850316) (lf 119311039013063) (lf 66528037642341) (lf 1966192)) (node (lf 1318945) (lf 132505178579145) (lf 1144046262788341934) (lf 1318945)) (node (lf 11879702695) (lf 4501428942933745877018) (lf 8523833403) (lf 11879702695)) (node (lf 1135011022429847708) (lf 140202833862875) (lf 3227941) (lf 1135011022429847708)))) (node (node (node (lf 10000343173) (lf 117111747322053) (lf 9445746397716005191840) (lf 3195211)) (node (lf 5704491029) (lf 7315628109) (lf 136905372803273) (lf 125359358771296)) (node (lf 15369281669) (lf 14698602707) (lf 1007699) (lf 15369281669)) (node (lf 12550840499) (lf 68725718556701) (lf 9335178535360133824700) (lf 12550840499))) (node (node (lf 13355835527) (lf 56630687948871) (lf 130307497435301) (lf 3219847)) (node (lf 10134634630) (lf 14966989007) (lf 139104396091597) (lf 138555109113976)) (node (lf 1908901) (lf 9003002017000365523092) (lf 2056371) (lf 1908901)) (node (lf 2039989) (lf 139103322218653) (lf 9408965512754617893054) (lf 2039989))) (node (node (lf 95118293082253) (lf 1646665) (lf 9076870068535266394310) (lf 109963242962996)) (node (lf 51131384602653) (lf 53331750395921) (lf 69826438291503) (lf 51131384602653)) (node (lf 15906250925) (lf 119311441764553) (lf 16712130791) (lf 15906250925)) (node (lf 68723570810909) (lf 6510338135) (lf 3187075) (lf 68723570810909))) (node (node (lf 5570207763) (lf 7969930299079227113608) (lf 132506789404901) (lf 117661166649416)) (node (lf 794657) (lf 132506252353737) (lf 508967238281003088) (lf 794657)) (node (lf 16040452263) (lf 14698569883) (lf 17114816731) (lf 16040452263)) (node (lf 8523341883) (lf 140202699612375) (lf 3162411) (lf 8523341883))))) (node (node (node (node (lf 141838207991812) (lf 1613893) (lf 53332690051105) (lf 3211569)) (node (lf 10403111059) (lf 181425459019852) (lf 132506789404873) (lf 123159530176596)) (node (lf 6509830161) (lf 8855446076609906966672) (lf 141303419363537) (lf 6509830161)) (node (lf 1450033) (lf 53332555816989) (lf 68727664902236) (lf 1450033))) (node (node (lf 13221798021) (lf 125908377247941) (lf 6913040483) (lf 3178833)) (node (lf 46732801187861) (lf 15906480325) (lf 68727060930661) (lf 126459138850916)) (node (lf 6912598055) (lf 51132995510293) (lf 67076786634802) (lf 6912598055)) (node (lf 32988906012708) (lf 123709890978005) (lf 69827176546366) (lf 32988906012708))) (node (node (lf 1122313) (lf 118211393167559) (lf 9003074083391570215076) (lf 138548129792016)) (node (lf 163848) (lf 16040845519) (lf 139104127393965) (lf 163848)) (node (lf 1433773) (lf 5839142982) (lf 16980582645) (lf 1433773)) (node (lf 8254906427) (lf 8265136760400524181660) (lf 141304358969569) (lf 8254906427))) (node (node (lf 113809185431687) (lf 468418346611163204) (lf 1908841) (lf 136351522422836)) (node (lf 103914654638229) (lf 101553901350691461298487312) (lf 132507192058031) (lf 103914654638229)) (node (lf 15906218125) (lf 123709622493385) (lf 2039929) (lf 15906218125)) (node (lf 139100906021021) (lf 6376087639) (lf 3293443) (lf 139100906021021)))) (node (node (node (lf 9798992004) (lf 46734143692805) (lf 53332622835744) (lf 3178821)) (node (lf 1220629) (lf 14631420108) (lf 15638257865) (lf 138552693194836)) (node (lf 55528894341157) (lf 5704933395) (lf 9445818464107210014928) (lf 55528894341157)) (node (lf 11879686289) (lf 53332555767885) (lf 139105067180221) (lf 11879686289))) (node (node (lf 4765048839) (lf 1026937276964839556) (lf 55531981545509) (lf 3178861)) (node (lf 117108525670547) (lf 1695823) (lf 68726792429645) (lf 139653278580836)) (node (lf 15503581351) (lf 50583239688212) (lf 2007251) (lf 15503581351)) (node (lf 12148170901) (lf 121510733455517) (lf 141304358953199) (lf 12148170901))) (node (node (lf 4899086345) (lf 118210990497927) (lf 61029808136231) (lf 117658213859356)) (node (lf 6107144219) (lf 53331750412361) (lf 1957999) (lf 6107144219)) (node (lf 1417261) (lf 9076798002144061571270) (lf 16980549861) (lf 1417261)) (node (lf 12550824091) (lf 9298167940976408625308) (lf 141304224686305) (lf 12550824091))) (node (node (lf 6493974569610265067656) (lf 114912455614661) (lf 66528037642343) (lf 1835104)) (node (lf 8117414157133615890572) (lf 132506252353743) (lf 140203773452495) (lf 8117414157133615890572)) (node (lf 4228243495) (lf 1117015867454570708) (lf 8523849851) (lf 4228243495)) (node (lf 139100905906333) (lf 8523604055) (lf 3326217) (lf 139100905906333)))) (node (node (node (lf 2483200005) (lf 55531042021381) (lf 141302345441489) (lf 3293511)) (node (lf 29139004465171) (lf 7315529805) (lf 136904835899593) (lf 136353804124246)) (node (lf 12148121765) (lf 14430150867) (lf 9445818464106941382832) (lf 12148121765)) (node (lf 434227) (lf 68725987057693) (lf 9445872513900345131196) (lf 434227))) (node (node (lf 13355786375) (lf 56630687899719) (lf 468429893160960036) (lf 3342703)) (node (lf 117110136348821) (lf 6375989319) (lf 139104396091621) (lf 136355548954736)) (node (lf 1450149) (lf 8117540287063797563540) (lf 2023603) (lf 1450149)) (node (lf 507954) (lf 123709890928797) (lf 9445881521099733975230) (lf 507954))) (node (node (lf 9731907717) (lf 963883583378350214) (lf 495453140528185382) (lf 136349911810076)) (node (lf 102265051635858) (lf 53331750395977) (lf 69826572574799) (lf 102265051635858)) (node (lf 7315234853) (lf 9076798002144061472918) (lf 16443547829) (lf 7315234853)) (node (lf 68723570860061) (lf 6510338139) (lf 1157564758855909600) (lf 68723570860061))) (node (node (lf 7674638256168252850312) (lf 114912455614601) (lf 62129454227529) (lf 2031736)) (node (lf 270365) (lf 114912724066449) (lf 1080995317645164718) (lf 270365)) (node (lf 12819243183) (lf 14967087323) (lf 17114833147) (lf 12819243183)) (node (lf 1135011022027194524) (lf 123710025162959) (lf 3309861) (lf 1135011022027194524)))) (node (node (node (lf 13221568645) (lf 125907840344261) (lf 9445746397716005126304) (lf 3244363)) (node (lf 3556941829) (lf 14027432133) (lf 16712081641) (lf 131956428636256)) (node (lf 125906229502117) (lf 14430134419) (lf 1007667) (lf 125906229502117)) (node (lf 12148170899) (lf 68725718491165) (lf 9445872510601273245884) (lf 12148170899))) (node (node (lf 11208417415) (lf 56630687883271) (lf 9003074085041039229124) (lf 85771570872336)) (node (lf 14362534034) (lf 16040730831) (lf 139104396091565) (lf 139654620758136)) (node (lf 1450121) (lf 9003002018649834291348) (lf 1859795) (lf 1450121)) (node (lf 2031796) (lf 139103053717709) (lf 141304359002361) (lf 2031796))) (node (node (lf 112710479126669) (lf 44535120453701) (lf 9076870068535266394278) (lf 116560312827956)) (node (lf 51131384569877) (lf 62128917192777) (lf 13503521126143398363182) (lf 51131384569877)) (node (lf 12684992677) (lf 136903762043093) (lf 16712130775) (lf 12684992677)) (node (lf 68723570745373) (lf 69825498701903) (lf 3195139) (lf 68723570745373))) (node (node (lf 369322658980069395) (lf 8560226109437932765320) (lf 136904835916005) (lf 125357748158536)) (node (lf 6509830161) (lf 123709085524113) (lf 508967238281003056) (lf 6509830161)) (node (lf 12819226767) (lf 9224371956933029675162) (lf 17114816699) (lf 12819226767)) (node (lf 516143) (lf 140202699579599) (lf 3195179) (lf 516143))))) (node (node (node (node (lf 1106053) (lf 46734412161093) (lf 53332622934096) (lf 3178813)) (node (lf 12013723795) (lf 1695949) (lf 16175145191) (lf 125358553464916)) (node (lf 123705863938193) (lf 1728595) (lf 132507057856721) (lf 123705863938193)) (node (lf 1369121227842879504) (lf 68725718605909) (lf 68727664902204) (lf 1369121227842879504))) (node (node (lf 7231862348606289805445) (lf 125908377182341) (lf 15504023779) (lf 3178845)) (node (lf 46732801122309) (lf 13758931085) (lf 62129722662989) (lf 131956697071716)) (node (lf 6912532487) (lf 50583239802948) (lf 2023669) (lf 6912532487)) (node (lf 32988906012692) (lf 139103322218715) (lf 69827176415294) (lf 32988906012692))) (node (node (lf 1140924423) (lf 127007486189767) (lf 9003074085041038983332) (lf 98966515908636)) (node (lf 262152) (lf 16040714383) (lf 1080994217999302828) (lf 262152)) (node (lf 1532077) (lf 6308945990) (lf 16712114405) (lf 1532077)) (node (lf 12819341499) (lf 9298167940976811344028) (lf 141304358904033) (lf 12819341499))) (node (node (lf 95667176464518) (lf 468414498119122952) (lf 62129454243941) (lf 1638472)) (node (lf 103914386137229) (lf 123709085573321) (lf 140203907735759) (lf 103914386137229)) (node (lf 3288719399) (lf 136904298930389) (lf 16712130777) (lf 3288719399)) (node (lf 103915996946589) (lf 8523604059) (lf 3326211) (lf 103915996946589)))) (node (node (node (lf 1409359877) (lf 55530236715013) (lf 53332488618016) (lf 3227973)) (node (lf 1946329107) (lf 1679437) (lf 136905372803301) (lf 139652204838996)) (node (lf 55528894275589) (lf 6107619411) (lf 9445818464107210014896) (lf 55528894275589)) (node (lf 16174686381) (lf 68725987057749) (lf 141304224522429) (lf 16174686381))) (node (node (lf 9597689991) (lf 1630279) (lf 59930162274341) (lf 3211631)) (node (lf 117110136283283) (lf 5436465223) (lf 68726792429613) (lf 131956831289446)) (node (lf 15503515783) (lf 117112149942421) (lf 2056439) (lf 15503515783)) (node (lf 12148056213) (lf 139103053766813) (lf 141304358887647) (lf 12148056213))) (node (node (lf 9740205138888510980100) (lf 127007083520135) (lf 495453140528414790) (lf 123155772080156)) (node (lf 6107127827) (lf 62127843434569) (lf 69826572574823) (lf 6107127827)) (node (lf 4094042157) (lf 8191327264458147414166) (lf 16980549845) (lf 4094042157)) (node (lf 9224227824150620029082) (lf 1826911) (lf 141303956250849) (lf 9224227824150620029082))) (node (node (lf 7674566190327676371080) (lf 119310502125765) (lf 62129454243913) (lf 1867876)) (node (lf 6375858209) (lf 123709085573265) (lf 140203773452463) (lf 6375858209)) (node (lf 7449468967) (lf 6376104027) (lf 8389615707) (lf 7449468967)) (node (lf 851282596235411612) (lf 8523604047) (lf 3277077) (lf 851282596235411612)))) (node (node (node (lf 4630683653) (lf 11953940561512800755716) (lf 9445746397716005191888) (lf 3342663)) (node (lf 1946329093) (lf 6241755205) (lf 16712016101) (lf 138552827412566)) (node (lf 15369347237) (lf 14698586323) (lf 9445818463007429755056) (lf 15369347237)) (node (lf 483379) (lf 68725718556749) (lf 9445872513900345000124) (lf 483379))) (node (node (lf 10134610055) (lf 47833655336967) (lf 486445941139210276) (lf 3252619)) (node (lf 117110136283269) (lf 7449862223) (lf 132507057823949) (lf 138554572243056)) (node (lf 11879620745) (lf 9003002018649834406036) (lf 2056419) (lf 11879620745)) (node (lf 409638) (lf 139103322218701) (lf 9445881521099197104318) (lf 409638))) (node (node (lf 13490004101) (lf 1035941177416278150) (lf 128108608413863) (lf 139648446742556)) (node (lf 119859250946194) (lf 62127843418185) (lf 69826572574767) (lf 119859250946194)) (node (lf 7315365933) (lf 9076798001593970114710) (lf 16443416757) (lf 7315365933)) (node (lf 33538661785629) (lf 53332690001999) (lf 1157563659344281824) (lf 33538661785629))) (node (node (lf 7674638256168252833928) (lf 119311039013061) (lf 66527500738633) (lf 2064508)) (node (lf 6509830173) (lf 132506252353741) (lf 1144046262788145326) (lf 6509830173)) (node (lf 16040468655) (lf 16846135515) (lf 16980599003) (lf 16040468655)) (node (lf 1564735) (lf 140202833862871) (lf 3227943) (lf 1564735)))) (node (node (node (lf 13221601413) (lf 125908377215173) (lf 9445746397715736690848) (lf 3260747)) (node (lf 5704425477) (lf 14832771277) (lf 16175145161) (lf 136354475212896)) (node (lf 125906229436549) (lf 14698569875) (lf 811091) (lf 125906229436549)) (node (lf 12550824083) (lf 105180088500219139439820828) (lf 2089087) (lf 12550824083))) (node (node (lf 13355901063) (lf 12027664488512367419398) (lf 9003074085041039229092) (lf 1179664)) (node (lf 14362534022) (lf 14966972615) (lf 132507057627309) (lf 139654889193596)) (node (lf 1908873) (lf 1761367) (lf 1859763) (lf 1908873)) (node (lf 4228358203) (lf 121510330736797) (lf 141304359002353) (lf 4228358203))) (node (node (lf 112710479093893) (lf 40136939708425) (lf 8781695141208057757862) (lf 117659824472116)) (node (lf 88521223397525) (lf 62127843385361) (lf 13503584177088541343790) (lf 88521223397525)) (node (lf 11611185293) (lf 123709622509769) (lf 17114783975) (lf 11611185293)) (node (lf 11658617006051033448476) (lf 6510338127) (lf 3227907) (lf 11658617006051033448476))) (node (node (lf 10134659219) (lf 8560262138234951729288) (lf 128108608659657) (lf 126457259802696)) (node (lf 2214830097) (lf 132505178546321) (lf 508967238012370992) (lf 2214830097)) (node (lf 16040583343) (lf 1810525) (lf 16846119099) (lf 16040583343)) (node (lf 8523341871) (lf 1008928926708973774) (lf 3309867) (lf 8523341871))))) (node (node (node (node (lf 1204357) (lf 55530505183301) (lf 53332622934048) (lf 3244349)) (node (lf 12013756563) (lf 1794253) (lf 136904835915977) (lf 131955623329876)) (node (lf 10805805200) (lf 5839167571) (lf 141303419347153) (lf 10805805200)) (node (lf 11879702673) (lf 51133398294557) (lf 68727664771132) (lf 11879702673))) (node (node (lf 2617319431) (lf 954875284611965060) (lf 15436906723) (lf 3277149)) (node (lf 83418980840616371454885892) (lf 15906611405) (lf 68727060930637) (lf 136354743648356)) (node (lf 1324114368627269638) (lf 50583239802900) (lf 2056437) (lf 1324114368627269638)) (node (lf 29140413874196) (lf 123709890977949) (lf 69826371108926) (lf 29140413874196))) (node (node (lf 4899020807) (lf 113812943986823) (lf 1892455) (lf 1277980)) (node (lf 2147647496) (lf 8781650092566125265038) (lf 1135039063399170220) (lf 2147647496)) (node (lf 1532079) (lf 122610110881991) (lf 16712114389) (lf 1532079)) (node (lf 12685107355) (lf 9298167940976811278492) (lf 141304224751857) (lf 12685107355))) (node (node (lf 113261375774854) (lf 468418346611163144) (lf 66527500755045) (lf 1736788)) (node (lf 6936696433977169445004) (lf 132505178595529) (lf 140203907735727) (lf 6936696433977169445004)) (node (lf 4228259887) (lf 136903762026697) (lf 9445854497302812360920) (lf 4228259887)) (node (lf 139100905971885) (lf 69825364418639) (lf 3350935) (lf 139100905971885)))) (node (node (node (lf 2483101701) (lf 55531042086981) (lf 123710025212065) (lf 3342661)) (node (lf 3556941843) (lf 5436448837) (lf 132506789388489) (lf 123159664394326)) (node (lf 1315079681447600132) (lf 5839151123) (lf 8892402629997261095088) (lf 1315079681447600132)) (node (lf 16174686353) (lf 68725987057741) (lf 139104127525053) (lf 16174686353))) (node (node (lf 10134560903) (lf 47834058006599) (lf 486445941139456068) (lf 3244399)) (node (lf 99516339626117) (lf 6376005711) (lf 13429734148748914294828) (lf 138553901154406)) (node (lf 127005338427527) (lf 121510330671253) (lf 2023651) (lf 127005338427527)) (node (lf 9002857884217955877012) (lf 123709890928845) (lf 9445881521099734106334) (lf 9002857884217955877012))) (node (node (lf 9731907719) (lf 127008023109831) (lf 495453140528414758) (lf 125354795368476)) (node (lf 120407060603027) (lf 62128917192783) (lf 62129856897103) (lf 120407060603027)) (node (lf 7315267629) (lf 9076798002144061571222) (lf 16980549813) (lf 7315267629)) (node (lf 1548349) (lf 53332690034775) (lf 1157564759124410608) (lf 1548349))) (node (node (lf 7674638247921714299016) (lf 110514274869385) (lf 66527500755017) (lf 1884262)) (node (lf 51681207517210) (lf 123709085556937) (lf 140203773255855) (lf 51681207517210)) (node (lf 7449600047) (lf 6376087635) (lf 8389615675) (lf 7449600047)) (node (lf 1135011022429913244) (lf 123710025195735) (lf 3178789) (lf 1135011022429913244)))) (node (node (node (lf 4630814725) (lf 11953940565911115702276) (lf 8302034753247350751392) (lf 3162443)) (node (lf 3557007381) (lf 7315497029) (lf 15638241481) (lf 139652339056726)) (node (lf 15369412773) (lf 14295916691) (lf 1007715) (lf 15369412773)) (node (lf 417811) (lf 51132995575837) (lf 9445872513899808129212) (lf 417811))) (node (node (lf 11208351879) (lf 56629748359175) (lf 130307766132933) (lf 3187075)) (node (lf 810733704834072708) (lf 14027448519) (lf 132507057823917) (lf 139654083887216)) (node (lf 1351817) (lf 9002984002601856041108) (lf 2056403) (lf 1351817)) (node (lf 507942) (lf 123709890863261) (lf 9445881518900173848766) (lf 507942))) (node (node (lf 13490069641) (lf 1035945575865442438) (lf 131407143297191) (lf 1474612)) (node (lf 1286173) (lf 62128917192781) (lf 69826438291535) (lf 1286173)) (node (lf 12685025453) (lf 123709622509781) (lf 17114800375) (lf 12685025453)) (node (lf 68723570810925) (lf 69825498701911) (lf 3162371) (lf 68723570810925))) (node (node (lf 1204243) (lf 8560262142083443769540) (lf 66528037642313) (lf 2080894)) (node (lf 270353) (lf 123709085556881) (lf 1974385) (lf 270353)) (node (lf 11745419407) (lf 16846151899) (lf 16980598971) (lf 11745419407)) (node (lf 516155) (lf 140202833862863) (lf 3309863) (lf 516155)))) (node (node (node (lf 11074183301) (lf 117111478853765) (lf 9445746396616225063072) (lf 3293515)) (node (lf 5704687637) (lf 15906513101) (lf 16712016073) (lf 138553498501216)) (node (lf 1026919682631049348) (lf 981902380739747986) (lf 811059) (lf 1026919682631049348)) (node (lf 102266662445202) (lf 105181121531399715726917660) (lf 69826438225983) (lf 102266662445202))) (node (node (lf 13356032135) (lf 12027736546106405347334) (lf 8707908163813707907236) (lf 117657408552976)) (node (lf 2147647496) (lf 16040714439) (lf 139104127590605) (lf 2147647496)) (node (lf 1044931881714614408) (lf 51682885648454) (lf 1728691) (lf 1044931881714614408)) (node (lf 4094124083) (lf 139103053717661) (lf 141304359002337) (lf 4094124083))) (node (node (lf 918828892453707908) (lf 44535120453641) (lf 9076843046387410583718) (lf 123157382692916)) (node (lf 103914654638235) (lf 62128917192721) (lf 140203907735783) (lf 103914654638235)) (node (lf 15906218149) (lf 136904298930391) (lf 17114783959) (lf 15906218149)) (node (lf 103916399665309) (lf 8523620447) (lf 3252619) (lf 103916399665309))) (node (node (lf 10403094675) (lf 8560262142083443769480) (lf 15638257893) (lf 131954818023496)) (node (lf 6509830173) (lf 132506252353681) (lf 508966138500743216) (lf 6509830173)) (node (lf 16040452239) (lf 53332555817045) (lf 2072701) (lf 16040452239)) (node (lf 1040447) (lf 1144037465621479630) (lf 3326251) (lf 1040447))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x30235fc233067d 0x15ac2d246c1813e 0xd02362c1ff0d87 0x57407346c7860e) (w 0x1464192415b82b6 0x14642d2415d8b06 0x166c29385968d93 0x166e1ec83448b2f)) (q (w 0x1b2e2af83fb0695 0x1b36228851f0369 0x10fe21f85290889 0x1312222c4cd0b45) (w 0xa8c0d781170226 0x1ba196c53f065a 0x1b3e145805f00c6 0x1b4629885370b5d))) (q (q (w 0xcd425980210451 0x15342ba85910662 0x1fc06946d3862a 0x71c06a40dd81ba) (w 0x31206ac0e901d6 0x146c0d940eb8096 0xd0236bc5a50dab 0x2ac00546d98a42)) (q (w 0xcc419a80210db7 0x1b7e1f8828a8dbb 0x14ac19946e187ee 0x14dc19a43338676) (w 0x6ca19dc54d0b22 0x15cc2c846e38326 0xc9a373c54d0dcb 0x157c1a746e9860e)))) (q (q (q (w 0x1bb62b585868dd7 0xd02377c137035d 0xd4a378c30707d6 0x90c1a6c34d0a62) (w 0x87c19b435387e6 0x1b9237ac0b50de7 0x19aa372c5430b76 0x164237bc6750b92)) (q (w 0x108c22646f98a5a 0x19641b3865a8df7 0xd9c33346638cc6 0x19d237ec6730cca) (w 0x186237fc6770b76 0x15cc2ca47018c72 0x1c162a385668e07 0x19b2383c5bb0acd))) (q (q (w 0x19b2384c673092a 0x117a385c665092e 0x9241a8470d8492 0x1c462b585a08e1f) (w 0xcc2389c5190b41 0x15ac2d147158432 0x1c662b985928e2f 0x69a38dc5bf0e05)) (q (w 0x864199471d8326 0x1c8625985968e3f 0x1c8e2a1854d0d11 0xa0c2fe86290c3d) (w 0x2b400547258282 0x1ca6125800a8e4f 0x17fe0a085e70bfd 0x1652395c3130669))))) (q (q (q (q (w 0x522396c1e90a9e 0x13342d3472f8aee 0xefc2a683348e63 0x1cd61de828a8e67) (w 0xa6c13f47378756 0x2ac199473984fa 0xdea39dc219077a 0xed420a473d8aea)) (q (w 0xeb61d6828a8e7f 0x5023a0c5210651 0xee439645fd8bfa 0xc74067837a8e87) (w 0x1b263648340819f 0x161a3a2c1910369 0x1b723a3c39303b2 0x64c0d247498e6e))) (q (q (w 0x1c9a3a6c1d90e97 0xdd42a040b5816a 0x1d3e1de871e8e4f 0x1d4616480430501) (w 0x15023a9c21d0881 0x14840d2457d8afa 0x1d5e16d840a8eab 0x1c04316475987ae)) (q (w 0x6c2380c4db0506 0x15cc2d741b18326 0x1d7631a85dc8eb7 0x10ec220815f098d) (w 0x7840f381488ebf 0xc3ae861a8ec3 0x18d430d475d8506 0x1d9628b84308ec7)))) (q (q (q (w 0x10ea3b3c2090649 0x15dc2a04769897e 0x7ac0a4476b833a 0xf041d641eb83c6) (w 0x5de0bb8066875b 0x10ba2f2c5e70bc9 0x1db619285e78a3a 0x160a3b7c4a10b05)) (q (w 0x147419447718ad6 0x1dd62ba85408ee7 0x195a3bbc109034d 0x82433247798372) (w 0x824195477b8cda 0x1dfe2a285668efb 0xa2a3c0c2db0819 0x144c28682b7097a))) (q (q (w 0x144c0ac850a897b 0xd1c29385668f07 0x6d21a3c5b70b62 0xd6c2b347858326) (w 0x1e0c26447878a8e 0x15ec0a444c98a16 0x1e2e1eb83448f13 0xa3c6c76f0879)) (q (w 0x10ea2eec5df0bba 0x148419345df8a8a 0x128c2c1478f834e 0x1284101815c8f23) (w 0x161a3c9c43d0882 0xc1c1a14795839e 0x1e6618c857c8f2f 0xcaa3cdc2970b05)))))) (q (q (q (q (q (w 0x4ac0a4479d8116 0xc9c28c85828f3f 0x1e8e28b842e8f43 0x52230dc61b0505) (w 0x161a3d2c1e503be 0x27c19547a78a32 0x51410047a98412 0x1eb636086568f57)) (q (w 0x1eb2043c087033d 0x3e436047ad81f2 0x1eb60dc87ac8f5f 0x191a3d8c4c10879) (w 0x175c00147b381fe 0x7fc0db45d78bb2 0x1ed607f84068bb3 0x1ede1c6809f0dd1))) (q (q (w 0x3023dcc56b0f21 0x15cc2d847bb8116 0x1efe3c586688f7b 0x19da3e0c36704a5) (w 0x94c15e875b0f16 0x1bf23e1c33d045a 0xfc2b187c304b2 0x15642b387ad08ae)) (q (w 0x199a3e1c54308aa 0xd6c33447ad8f5a 0x15642b387c30f5a 0xcd23e1c54308aa) (w 0xa2a3e2c08b06fa 0x1f261dd87c78752 0x924334822d0689 0x1d5c33247cb87be)))) (q (q (q (w 0xf7c2e387b30ce2 0x1b7418986688f9b 0x1f2c01f87cd077e 0xf7c11683450a86) (w 0x1efa36ec7c30f5a 0x1eb411686dd06b6 0x1b763e1857f0dfe 0x1efe1a185210369)) (q (w 0x31a3e1c2250881 0x8b43df47cb8136 0x1d2432347cd8242 0x1f3e28d85868e93) (w 0x7640d247d1834a 0xc4c3a487d3812e 0x1f34334824f06b6 0x151c36e803f0cea))) (q (q (w 0x1f4a36ec1930f5a 0x89419947498326 0x159c3c387c08fab 0x1b7432b47c18a8e) (w 0x171c28946dd8372 0x1f66189834e8faf 0x1f6e25481d70b09 0x7be0f7814503e5)) (q (w 0x199a0f9c7bf0d1d 0x6da3eec6690f2e 0x94c15e85b703ea 0x159c11681f306d2) (w 0x7ce01f81210a4e 0xaf43e0822d0fb9 0x115436e81f30b5e 0x7ce01f84570ab2))))) (q (q (q (q (w 0x6da129c35f0cd5 0xd1c0fa87dd8242 0x115c22a855903e6 0xc4c19b41f38cee) (w 0x19dc2e1866a868f 0x1ba20f9c6dd03e6 0x113222ac0a30732 0x99a22bc3430a3a)) (q (w 0x13342d047df85ba 0x1f8e1cc83268fc3 0xd2a3f2c3f30695 0xca23f3c31907de) (w 0x136439247e98ef6 0x147422847eb89ae 0x1fbe1f586c48fdb 0x107a3f8c5170899))) (q (q (w 0xfcc20e47f385de 0xe9c20c47f585d6 0x128c2c247f787de 0x1fee25184348ff3) (w 0xd123f6c7ed0685 0xd5c3ec47fd8466 0x1ffe25985928fb3 0x117a400c03308bd)) (q (w 0xb7413448038aba 0x17962f2800285bb 0xd32402c3ef0699 0x51c0f8480787ea) (w 0x2026126827e83e3 0x1142405c3f50dd5 0x2405d480d8846 0xec419a40bb817a)))) (q (q (q (w 0x203e05187e2817b 0x1e22408c42508b1 0x204e2db85b309ce 0x15a40d981f50b65) (w 0x1d8c30648158a36 0x110a3b1c2150506 0x16da221c5910a6a 0x5da2dac5b50a5a)) (q (w 0xd741a94037806e 0xd4e2ad878682ef 0x1d4a043c1cb010d 0x152c3d841cb8aa2) (w 0x1d4e2a887c28b6f 0xa221c54b0885 0x176c00145e38bc6 0xe2f080028bb7))) (q (q (w 0x5022f0c5f90281 0x185c14141418bf6 0x17ee30c82828bf3 0xa0a30bc61d0505) (w 0x188414146198c3e 0x178631b85e08507 0x176a2fcc6370bf1 0x18e40a045db8c72)) (q (w 0x17ee31c85fa8283 0x17d22f8c6350be1 0x18d430645f58c6a 0xe31880028c1b) (w 0x184a30bc6310c2d 0x18a42f146138c52 0x186631486188bc7 0x1b4a2f5c6090bd5))))))) (q (q (q (q (q (q (w 0x14ac1964609850e 0x187600286ce865b 0x187e18b821f0015 0xbe4247821d0501) (w 0x12d417a850a8c43 0x13140b085948c53 0xccc15185370c63 0xec419d854d066a)) (q (w 0xbe424e827e8c6b 0x16cc0be82008c6f 0x177231cc5730eb6 0xd041a2830f046a) (w 0x11c423b867a8d9f 0x119c23886ac8da7 0x18c631885908f0f 0xfdc3d8c2eb0829))) (q (q (w 0xcc415186308f87 0x10c428b8582902f 0xc2c184875c9033 0x207604c832a9037) (w 0x69240fc2db04d1 0x56439747418e82 0x16ca397c5970b2a 0xb5c14148218ae6)) (q (w 0xf4c2034823859e 0x132c1e685ae904b 0x20a60ff86d6904f 0x101a415c1970365) (w 0x157c410482d87a2 0x20c61bf8824905f 0x6ca419c0910181 0x15dc2ca48358a42)))) (q (q (q (w 0xe00185ec906f 0x17a2f6c3831059 0xf7c2d342a5854a 0xa9c2ca45a783fe) (w 0x20e612186ca905b 0x178a41dc3bb0e29 0x1334226483d811a 0xb5c206483f8846)) (q (w 0x210e251842e9083 0x772422c38d0819 0x704302c5e10c0a 0x128c1c688188383) (w 0x16240e08582908f 0x74c2b785868383 0x212e2af85b89093 0x168a37ac5550de9))) (q (q (w 0x12c2426c16702d2 0x188a258c5f90c56 0xb8617086238bf2 0x213e2b082490695) (w 0x21461898359069d 0x6da429c5bd0eb5 0x1db20b3c16702ca 0x160a42ac4ab041e)) (q (w 0x215e255828f0f46 0x10c2001c003014d 0xad422640a78846 0x137c28948598566) (w 0x2176211842e90b7 0xe82258c2990961 0x17743138091011a 0x165242fc61b0c2e))))) (q (q (q (q (w 0x10ba430c1af0a72 0x153c43048638532 0x1a2e2aa868a90c3 0x1612432c24908b1) (w 0xd6438748678f46 0x153c34548698626 0xc4c05983388d17 0x15c62b885a290d7)) (q (w 0x21b619b82a1078d 0x572437c4e50eb5 0x136a438c28f0526 0x14d42dc44db8c66) (w 0x21ce18483248c67 0x213a43ac20d04c9 0x522427c3590626 0x15dc22f845902f2))) (q (q (w 0x165c2ca84bb0a6a 0xb9c178828a90ef 0xcdc150822890f3 0x138c230487b866a) (w 0xd2c01e80b890fb 0xf6c1e8861890ff 0xc4c1ad833487a3 0x220e2e083529103)) (q (w 0x101a442c0990181 0x128c3b64887871a 0x90c145476d871a 0x222e18986f49113) (w 0x9f2446c56d0b05 0xc0a447c7390456 0x9da181c27f0e72 0x9da448c27f0036)))) (q (q (q (w 0x2b419b48938456 0x225e0e78588912b 0x1d6c44cc17d09e5 0xbc13c482f905e) (w 0x11162b584449137 0x132244ec31b0015 0xeec37344c989ca 0x17042b343bb8972)) (q (w 0xaec27a489f8aae 0x98c159840a9143 0x2643f148a38596 0x81c255842e914b) (w 0x22a61518228914f 0x90613180470481 0x9a2455c23104c5 0x216420542418482))) (q (q (w 0x8f6015823c90b3 0x22b6255820f02b9 0x6d2457c56d0b0d 0x22c62fe85e3024a) (w 0xac615882ad0899 0xf74205485990b2 0x22d61fc834a9167 0xcaa45bc153021d)) (q (w 0x116a45cc213013a 0x155c2ce845903e6 0x22ee1d1828a83e7 0xa1c1e248bd875e) (w 0x146435f43c58796 0x1afe172841c8797 0xcca388c4cd0e21 0x12cc2c848bf8762)))))) (q (q (q (q (q (w 0x230e10482649183 0x101a018c0311001 0xb7c206480187b2 0x133c118844c85bf) (w 0x23161ec86c68463 0x8562eb860b0429 0x231e25b811b0879 0x1b7622c86dd08b5)) (q (w 0x177a464c3d90815 0xd422efc47b084a 0x82440e48cb8626 0x11ec21286dc903b) (w 0x17c430d48cd8ab2 0xd841248276919f 0x234e189833091a3 0xd8c46ac21d0661))) (q (q (w 0x1cae1ab872a91af 0x165a16ec04b05b9 0xbe428a48d98762 0x1f7e02587de91b7) (w 0x23761c083cf080d 0x237e1ae82f90839 0xdbe1b6836f064d 0x1514470c4250a81)) (q (w 0xcc4010833491c7 0x302473c54711cb 0x23ae04c88e981fe 0x302476c0970181) (w 0xd7420a48ef81e6 0x87c19948f185f2 0xbfc20d48f38162 0x23de122845891eb)))) (q (q (q (w 0x16ba47cc55d09d6 0x35247dc55d09be 0xb9420b405d80ba 0x158443240d587e6) (w 0x1c3e2b0870e91fb 0xcda47fc4390671 0x92413e4901843a 0x224e44888929207)) (q (w 0x1072482c54d0179 0xaf41a8490785da 0xd6c1a74909869e 0x126444f490b8ab6) (w 0x243e0ff86e2921b 0x121c488c5590acd 0x150c1b280bc9227 0xcd41508336817b))) (q (q (w 0x21b64368334922b 0x245e12484870e71 0x24662ac84810acd 0xd3a48dc47b1221) (w 0x131201ec34b007a 0xd6c01e491d8546 0x159a48fc55b0626 0x24862ad835f0b9a)) (q (w 0x159a491c4b30879 0xcec45f8531086e 0x16bc44c85b28677 0x144a45fc5571133) (w 0x15444804925831e 0x20ee2a6883a9203 0xa02493c31306b2 0x152c460492985ce))))) (q (q (q (q (w 0x109409688029183 0x14dc01e4803849a 0xbbc20b492b8a5a 0x24be18b8334925b) (w 0x2402288c1730a21 0x10942204931862e 0x1cf61f7873c9267 0xdea3ffc54b0ffd)) (q (w 0x164249ac3f10af2 0xa6c14f83310a6e 0x58426349378a9a 0x15cc0f487fe9273) (w 0x31c3a8840c9277 0x123c10e82768ea3 0x143249ec24305ce 0x1394289493f89d2))) (q (q (w 0x250e12a834a9283 0xd3a469c21d11a5 0x14ec21d49458632 0x252617c8280928f) (w 0x252e1d8854d0661 0x1b9e1d885bf0dcd 0x1322437c3f710dd 0x13262e2828505d6)) (q (w 0x22724a6c6d90369 0x15841a6834f04a2 0xedc02d80e8913b 0x253e0ba84f481d3) (w 0x7ac27181890a19 0x157422c49518b2e 0x21a62b0886892a7 0x255626f855d08c1)))) (q (q (q (w 0x195a382c3650e09 0x26404f86470e5a 0x25660f4864692af 0xb542c1829504c5) (w 0x11b4118495b894e 0xe9418c873c8463 0x2576177828a8e7b 0x11dc356495f85ca)) (q (w 0x1b640d9496188de 0x5840e281488db3 0x67a4b1c5950b22 0x23b20cfc0810356) (w 0x154446941ab81e6 0x157c18c88b491a7 0x1d1e2b58746916b 0x162238ac3af0e29))) (q (q (w 0xb14279496582a6 0x25940d1496782fe 0xd6444541a383ae 0x25961e683409117) (w 0x2402389c7130681 0x1ef24b4c31306b2 0x21924b5c4df0aba 0xa5c1314865884a)) (q (w 0x25b61518226852f 0x25be2b583d70b41 0x21f24b8c38d0dd1 0x3f4063487d8256) (w 0x154410e833881fb 0x200607c880092e7 0xa024bac08b034d 0xa7c21d4977853e)))))))) (q (q (q (q (q (q (q (w 0x25ee26f81f292f3 0x13124bec3690acd 0x2102154c2a902c6 0xae420f497f8716) (w 0xbe41b1841e9303 0x25ee240897a9307 0x14524c2c023044d 0x22024c3c4b905ea)) (q (w 0xc4c48548818a8e 0x25ae2de896a9217 0x1882469c35911a5 0x17143e1462186c6) (w 0x21ae2aa886a8f87 0x1b72406c4671019 0x154446b46dd8ab2 0x245e1b0891691af))) (q (q (w 0x35249bc29d126d 0x156447140d586ba 0x24ee2de893a91c7 0x24f2074c10501d1) (w 0x121443e493d86b2 0x18261d4860890fb 0x29a41fc465107d 0xe5445640a788ce)) (q (w 0x20be2af882e915b 0x2542421c4711085 0x14bc2304951890a 0xe5442a445d88ba) (w 0x2156148885688c3 0x20f242bc39510e1 0x14dc47f483d812a 0xefc2ca859710c2)))) (q (q (q (w 0xa2a438c0b303d2 0x4cc13a851309d2 0xa8c26282290272 0xcd419c81490046) (w 0x14dc2bb857502be 0x7a439688610b2e 0x8e2a683bf0166 0x149427583f70b5d)) (q (w 0x16fc3ad41338a4e 0x9d62e288f48273 0xd0a430c2a30b2d 0x113247ac233061e) (w 0x165a47fc4230466 0x10520f3c4bb03ce 0xc9a4c4c2f906c6 0x8cc1a1498b8a3a))) (q (q (w 0x81c252842e931b 0x9b419a498f8a3a 0xd52136c0b50672 0xc924c8c55f0632) (w 0x179410a8283070a 0x264e0cb81b4842b 0x26561ca879b0649 0x1a5a4cbc2290671)) (q (w 0x19fa34bc3df07b2 0x1b4e36986a508ea 0x16ae2d585a90a81 0x1b261f581ff0d91) (w 0x18ea3b2c7650ff1 0x106207ac0f501f6 0x5b427e40fb9302 0xcc1a6498182ca))))) (q (q (q (q (w 0x9243f34999805e 0xfac389499b8ac2 0x267e1f18340933b 0x8fa2d1c6d50b45) (w 0x2744d0c5e50c2a 0x20cc06280c10052 0x27410883289347 0x8fc30885fb0bb6)) (q (w 0x3b40db882b0056 0x1b1c1f183431346 0xf9c3924211860e 0x14ec19c43e187c2) (w 0xa4420343e78a52 0x87c13e49a38816 0x178c2fb8126934b 0x26a630b8626934f))) (q (q (w 0x17f2432c47d10c9 0xbc428549ab8bc6 0x147c22749ad8972 0x7f40d849af836a) (w 0xa8443041b18246 0x17e4312839c90c3 0x168415784f8873b 0x51c0f642af89a6)) (q (w 0x94422f45a18286 0x26c62b08625825a 0x26ce1ea83cf0c35 0x28e1cc80a30fa1) (w 0x9e24dac2050eb9 0x26de10f83330032 0x116a4dcc08b0e39 0x3dc06249bb88f2)))) (q (q (q (w 0x26fe0e8874a937b 0x16c24e0c1030819 0x8b422e49c38aba 0x116c3e68458938b) (w 0x8403f800a8f9b 0x20d641a834280ff 0x43a4e3c09f0e81 0x55421849c98026)) (q (w 0xc1c4c6443182a2 0x273601e89429397 0x1c923f6c23b0fd9 0x15ac2c249cf89a2) (w 0x274e08481a893a3 0xca24eac03904a9 0x7d437149d78412 0x22c604788b093b3))) (q (q (w 0x10be21988b7085d 0x1d0245bc08f0eb9 0x21ca4edc09f0412 0xb8a439c209070a) (w 0xbec20b42e38c46 0x15b41b685828c47 0x102c1c0882293bb 0x7442c249df880e)) (q (w 0x82442149e18ade 0x53c27c49e38846 0xe4c3da49e589fa 0xa6614c84f88f6b) (w 0x1efa4f3c38b0819 0x6ea4f4c029004e 0x2c43ea49eb8342 0x145e28b844e8fab)))))) (q (q (q (q (q (w 0x1fb24f6c16f09f9 0x55427f47ed824a 0x47e08f813e93df 0xd0a4f8c5bf1041) (w 0xc924f9c5e50476 0xe7a431c20f10c6 0x22ba1cfc6170c4e 0xedc1454617870a)) (q (w 0x100c0604627874e 0x1324fac307064e 0x27a414185eb01ee 0xdbc14a82090426) (w 0xc9c19480c10186 0x1b1c18383430566 0x112622485228427 0xacc008825d0ec5))) (q (q (w 0x1b1c1b783430186 0xc1c1938329052a 0x120c17c827686df 0x82c117875c8bd7) (w 0x137c212895293ef 0xe1430d49f988f2 0xee432749fb872a 0x123c21f464f8d32)) (q (w 0x70c29149fd8966 0x73c4e984428387 0x27da221c4b30e42 0x19aa11ac205046a) (w 0x16fc33545238b96 0x137c4dd49d38cee 0x10ea4ddc55d084a 0x13b409c49f78a6a)))) (q (q (q (w 0x10ea4ffc7610aba 0x27fc3374a0188f2 0x26824ffc54f0e36 0x2802501c015046a) (w 0x7dc3924a01884a 0x83c4f98282940b 0x22e419383250122 0x1d9c108820f860e)) (q (w 0x8461f183e9060e 0x22e632b809f064d 0x124408a84b70879 0x11fc4c6866e93e7) (w 0x6ba503c66d0e16 0x10fc29e84a1112e 0xc941018a070882 0x154c08b86750116))) (q (q (w 0x84433683071172 0x83c38542118dd2 0x10c4f4827d1406 0x8d4332822d0406) (w 0x24418383250686 0x1c2c107866e912f 0x18f402b827d0916 0x199444b80c50206)) (q (w 0xd0c101822d046a 0xdac3748091064a 0xc8420083d5079e 0x83e1838563067a) (w 0x1d0c3238099064d 0x22e410789d30cd6 0x84433b8573060e 0x14cc0cc8638841f))))) (q (q (q (q (w 0x8d623f89328423 0x16d21b5c4230865 0x127446d46e98996 0x3144f4885e8e87) (w 0x100c1c6836d013a 0x27d410783d50716 0x2744f485e48717 0x100e06080c51066)) (q (w 0x177404e821306dd 0x3b441581b70056 0xa0c30d87970806 0xdb41ca83e90427) (w 0x23ba201c675041e 0x274c4ab47978132 0xc1c1cf82950652 0x15cc2bf838b06da))) (q (q (w 0xe2e1f4820f06fa 0xfa41c583970425 0x83e107836d0806 0x84e2a981170469) (w 0x5221c5c0450189 0x19da201c189031a 0xafc2d7420f841e 0x14540ba8760912f)) (q (w 0x12e417889ad0b26 0x15b41b848b98a9e 0xbe424e851286e3 0x83e10786c691b7) (w 0x20ac093c16b024d 0x1f400549339326 0x1b1c1f5820e92af 0x82e10589b4841f)))) (q (q (q (w 0x26b6048809d0bc9 0xdbe194820906dd 0x13ea4dac5cb0ce9 0x152c4fb49f589aa) (w 0x27de46084910966 0x1812501c29104c5 0x16ec3814a0782aa 0x45608a85b68e07)) (q (w 0x23022dbc4e308b5 0x13343f84a098b96 0x12cc248843c8fe3 0x130626081489417) (w 0x116a506c7a30f21 0x21344fa4a0f8996 0x28464d6828293eb 0x110421e802112d9))) (q (q (w 0xf5411c83448043 0x1344091844e92db 0x284e07880c089a3 0x269a50ac6f10d75) (w 0x170c2b34a17804e 0x5f40f54a198aae 0x13ac2ae81389437 0x12d410d843e943b)) (q (w 0x28860258266943f 0x288e0a4879f0b6d 0xe94512c3b50515 0x8243d187f8944f) (w 0x11c06147a38946 0xa0415b82569453 0x132c22e4a2b84fa 0x20fe119883e945b))))))) (q (q (q (q (q (q (w 0x1d02517c5f30221 0x4840da4741802e 0xe541c287249463 0xb7e08182de9467) (w 0x2fa51ac2f5083d 0x8e43ae40bf8096 0x4944d54a378476 0xe7e431839e9357)) (q (w 0x200a431c22d1459 0x7ac38d4803892e 0x14d45054a2d8772 0x21da505c54b1412) (w 0x165243bc87d03d6 0x27642d9487d83d6 0x15cc2ab86c7079a 0x16c416188209473))) (q (q (w 0x3e40604a3b8ae6 0x18c42ba828a947b 0x25f6249897c947f 0x1de2520c4e108b9) (w 0x1bc437f86771472 0x47422046ff8afe 0x152c4914a398442 0x290e276845a9247)) (q (w 0x88611081190469 0x8d6352846b0d45 0x290a520c2451481 0x1e7e2ae81490f3e) (w 0x19ca3b4c21b0ed1 0x52237fc6ff041e 0x138447b44bb8976 0x13a6274850a91ef)))) (q (q (q (w 0x39a431c12110c5 0x13cc3de40e782c6 0x13062bb84c08f7b 0xf0625f83c10b21) (w 0x165a25fc29f0c61 0x13060f585950982 0x7b23deca3b0f79 0x12fc2c841ed838a)) (q (w 0x28ee1dc84c0897f 0xc7a4e7c4cf139d 0xa9218fc08906f2 0xd744cd42a5803a) (w 0x26461fc899086f3 0x287a432c56110c9 0x120c520499b891e 0x246e2a2891a943f))) (q (q (w 0x263a437c5bf10dd 0x154c438498f88e6 0x261e2e5898690e3 0x28e24bec54512f9) (w 0x120c47b4a398aa6 0xf062a583c08907 0x130247bc30d133d 0x152c51d44c18a96)) (q (w 0x9b62aa826c933f 0x15c2000c0011265 0x121443b41f983f2 0x85640d82148ae3) (w 0x23fa011c8710045 0x764051487188d2 0x21de509841e8147 0x16542cb85770975))))) (q (q (q (q (w 0x20b438c44bb83d6 0x1afe1fb86be905b 0xf0c0b983730b69 0x12cc24788b90a1a) (w 0x1d84273893b1182 0xf0e2de85730ffe 0x16843de81c50401 0x14362e389188403)) (q (w 0x1c1e2a185570e0d 0xbe43b084e70a15 0x15cc2de83c30ffe 0x12f43cf43c38966) (w 0x20dc0a444bd8806 0x19f241bc54f0ec2 0x1a8a45cc47508ce 0x19ee45c867b08de))) (q (q (w 0x19f211ac7870469 0x159a33ec67f08d6 0x97c205478786ce 0x23fe2e487049173) (w 0x24ee05583170e65 0x8943a9801f0665 0x109423e81ca844b 0x5ce0b981489477)) (q (w 0x47e4a78143023d 0x253e2ac848911fd 0x290621281190ea5 0x1b3c186898f0c35) (w 0x271441a46cf8682 0x1f763ee85a30996 0x6ea4c7c2fb0501 0xc3c4d349c58ac6)))) (q (q (q (w 0x25344318712934f 0x253c33348638f16 0x7f44d3494f8ce6 0x7f636c894d0682) (w 0x19aa36cc6ff129d 0x1b664e286d9147a 0x1e1a431c3d710c5 0x21f24a7c559090e)) (q (w 0xd0243ec54d077e 0x88c14549a7860a 0x182e30582168447 0x1e2a147c28f04c9) (w 0xf5c4a681fd0056 0x8a400287c083fb 0x12cc3eb83e7056e 0x16de0c485b70972))) (q (q (w 0x17241b2891b0c69 0x1f5e18b800a8f83 0xa0419a824d0c3d 0x187e243836704fe) (w 0x14ec18b80310015 0x187c19a83330036 0x187e2ac848706ce 0x22c0dd87c10cd5)) (q (w 0x111c0fe49c58db2 0x7f636c89c50136 0x25442b8812b0b6d 0x14341b384810ab2) (w 0x171c1df84bb09c6 0x7f432384bb8a86 0x1b6404b81bb0116 0x1f020fec6ff0cce)))))) (q (q (q (q (q (w 0x14362a183650a1a 0x1b742b8c2bb0515 0x187c29d83150432 0x19643998333090e) (w 0x197c2a185630cc6 0x16de32d83bf0a1a 0x19142db80f90eb1 0x1bfc32d850d0cbe)) (q (w 0x121c43145b78116 0x16dc07f87590cb2 0x1bfc32d850d0cbe 0x120443145b78116) (w 0x143432f85b70cc2 0x22c0dd86ff0cb6 0xa2a0fec1fd0db2 0xab442f4481819e))) (q (q (w 0x31420589a30052 0x3e42cd88f71002 0x15fc350833d0d2e 0x6ec286809b03fa) (w 0x19420fec6d90116 0xf6407c86490eae 0x16dc4ec896a8b6f 0xa1c1fe45b78c9a)) (q (w 0x13b443e43fd850a 0x13b62b985bb119a 0xff427684bb0c61 0x16540f186390cd6) (w 0x16ec4a785b7077e 0xcf428681fd0ae6 0x150c36c80970116 0x199a0ddc1bb0ab2)))) (q (q (q (w 0x195c0ddc1bb0dfe 0x7f6186834083c7 0x19da187c30f0681 0xa6c2b843bf8d92) (w 0x12ee2ff84da87fb 0x240226dc2291295 0x12cc10e848f128e 0xc5419844ed8a9a)) (q (w 0x1ba286c54d0752 0x50c3d5405f80be 0x239c45483308ae3 0x1e1a2dbc54d0b22) (w 0x14d43ff45ff8932 0x14c42b285b68c3f 0x15d411145658a5a 0xcc22dbc8c113ee))) (q (q (w 0xfc447d46458a6e 0x194607887ba8c93 0xec41b18983120a 0xa96152806e8cb3) (w 0x454201893f0291 0x124425985350aee 0x1c05689968aef 0xa2c18a893501a6)) (q (w 0x51c011854d0776 0x19dc1d881e7106e 0x236c2738676828f 0x79c41b8189028e) (w 0x8cc41a41478762 0x16d433781f503cf 0x21bc27283f70aba 0x41a2dac6770cca))))) (q (q (q (q (w 0x6240c7872f03d6 0x260c4c482c311b6 0x6261d8854d0b6a 0xec42a688e509b5) (w 0x136e2bb85b683d7 0x20822bbc9610cf9 0xce4298830512ca 0x1b8c3a581f50116)) (q (w 0xf344ff45b58a9a 0xc143328341131a 0xa8c31a833906c6 0x15342b983b10c62) (w 0x22c47743398dce 0x8c32383390b6f 0x115c0fa86e88673 0xb9420a465b906a))) (q (q (w 0x1f405b465f86c6 0xd8c17784148cc3 0x7ae29b81ea8cc7 0x7aa33ec5371295) (w 0xec42a684bf126e 0x1b6629688fe8d2f 0xec42a6833b0179 0x10dc33e40bd86ca)) (q (w 0xec42a688d90b2a 0xec42a685950db2 0x11b4337433b86ca 0x30a33ec6710cca) (w 0xfdc50e46d98116 0x196c1e683448dd3 0x1cbe101842e8cb7 0xb4c1c8c3910819)))) (q (q (q (w 0x1d664ac86568e67 0x16521e5c3cb0fc1 0x1c4a322c54d0c8a 0xb5c1c847ab899a) (w 0xe864d483a085af 0x8e626782390df5 0x19c2367c22f0d9d 0x4410b47c18eae)) (q (w 0x196a008c26704c6 0xc341d042178466 0x101c4d18341055a 0x6ac1ec83450816) (w 0x17920d5c6ff0afe 0x6aa1d0c09b011e 0x97c1a241ab81f2 0x97e39989b30816))) (q (q (w 0xd14156838310bd 0xe0e20584071346 0xe0c4d982d90721 0x176c2f4825f009a) (w 0x136006808d0bba 0x13400183d9061d 0x304062800d13d2 0x6ac07c86ff0afe)) (q (w 0x6ae30985f6809b 0x97e24b821d04f5 0xb6602880550015 0x19da1c1c4970395) (w 0x19921c8c6e303fe 0x11ac33845db843a 0x11c433845e98cde 0xcb42a046138cda))))))))) (q (q (q (q (q (q (q (q (w 0x15743cf81e10332 0x119c33641e18ae6 0x11d4332432d8cde 0x11bc33247ff8cda) (w 0x269c32c48218cde 0x19661d88989079a 0x20de140803304ed 0x19da43ec04d0cd5)) (q (w 0x20d432d87fd0b3e 0x148c33288710466 0x21c6336832d009a 0x21c402685230cb1) (w 0x73c2da452390fa 0x19ac1d8854d0e36 0xce432b45b5809a 0x1b9c31882a30b6a))) (q (q (w 0x19ac1d8854d0ae6 0x198c51f4339809a 0x20fc1e686650cbe 0x153419c86770f56) (w 0x13433583b10ce2 0x13344ce46598cda 0x148c338865913a6 0x6240a34523809a)) (q (w 0x12443a41478b96 0x188e08286228313 0x136e1d884db1411 0x136a32cc3eb0795) (w 0x14ec1c144db8b96 0x196c33b465f91ae 0x198e02689d30cb7 0x1b8c3fe859f08ad)))) (q (q (q (w 0x198e11986630466 0x274c33b85db0b69 0x16d633186c9009a 0x197c33282330cb5) (w 0x1344e98657022e 0x148c2da887d0762 0x115c2cf83448bb7 0x1964338459f906a)) (q (w 0x197a32dc87d09b6 0x196c32b8665022e 0x21f41d885b50bb6 0x21f426d85e90a46) (w 0x4dc14045238a46 0x148e291866e8b6b 0xd122edc0f30189 0x78c291465b8d9e))) (q (q (w 0x197e151859883c7 0x1b2443e814703c5 0x51c19c8676828f 0x136364804d13a6) (w 0x7820a3c1ad027d 0x45426d83bf0a9a 0x109408b843d0426 0x21f40f1847f0a9a)) (q (w 0x19c2026c523009a 0xf5c33786650796 0x7862b28566835b 0x78e1fa835d0695) (w 0x117a109c1050835 0x286219cc2490916 0xd5c1a544db86be 0x138440845238626))))) (q (q (q (q (w 0x1596295834a89c3 0xc9a331c0ed0181 0x121c22c46cf8eaa 0x10261ee84088dcf) (w 0x20ba1b7c30706dd 0x37c06947558b7e 0x923d5c083038e 0x5140b1815f01ba)) (q (w 0x131413582730016 0x14942a5834b007a 0x20c3d585950b2e 0xa243048300804b) (w 0x235c25f415f850e 0xe942ba815f05f2 0x11a442e415f862a 0x15340af41638412))) (q (q (w 0x11a637f866882bf 0x105417d81070831 0x94292834e8c13 0x1cf430480df0b2a) (w 0x15d414384690632 0xe9420a82f90832 0xd340048254804b 0xd360e387ab01a6)) (q (w 0x2732408c03d04a9 0xd361a685950a4a 0x1974025809f018d 0x251231fc63f0cf2) (w 0x37c2ca852510fe 0x33c20c83190e7a 0x18fa06fc3a50aea 0x41c39680df0dfe)))) (q (q (q (w 0x15d4012841901e2 0x18fe1d2841505fe 0x197637f88850c95 0x165c0a2854b0989) (w 0x20c3d580d30b2a 0x1cf41a68561128a 0xc04082865d0632 0xa1c14480250c7e)) (q (w 0x106407884150aea 0xbfc0834025874a 0x165c0a2854b098a 0x20c3d580d30b2a) (w 0xa241a68561128a 0x105420c8575050e 0x37c39e8319074a 0xd36026866881bf))) (q (q (w 0x9406f863f8cce 0xdec0e380dc8cbb 0xe942ba8315120a 0x141424a84be81bb) (w 0x12fe2c884150ace 0x3240ff83eb01dd 0x14c42ab837b0d1a 0x3743408689097e)) (q (w 0x37c32e87230b2a 0xe9420c80f10aea 0x57c33340c9804a 0xe9420a80c905f6) (w 0x3dc31e4025804a 0xd74121834a8193 0x157c09c40dd87e6 0x3be15b828a81bf)))))) (q (q (q (q (q (w 0x1be20afc3f3120d 0xfbc01243eb8a4a 0x12fe2928564804b 0x1c3a0f1c55f03c5) (w 0x1405c45058172 0x87424b843e8acb 0x13ac12789528acf 0x31400680c08cbb)) (q (w 0x49411d87be8df3 0x19943e0866a8477 0x157c1fa89f08e1f 0x16642b985d28e47) (w 0x11ec22c472d8b2e 0x26ea39ec559084a 0x11423d5c9f9007e 0x1efe06280270052))) (q (q (w 0x1cae2aa80b30e55 0x1f06299853f0695 0x18fc417c20f0cd1 0x20fe23d84408c7f) (w 0x209e22b88270689 0x21c637f804d0d05 0x21d61fd83f90515 0x280a43ec5cd1231)) (q (w 0xfd406f487f852a 0xccc1be858881bf 0x22aa216c203085a 0xedc49642b18562) (w 0x49411b84529153 0x233612a85229157 0x1fca46cc2b704a9 0x7fc22247f3875e)))) (q (q (q (w 0x5043018184888b 0x180e05c83548283 0x57610284a702b9 0x8f6227823d0899) (w 0x1f62446c3811119 0xfbc46648db87ea 0x1e9c3f148cd8512 0x158419c47a78732)) (q (w 0x1cae1d9872a8673 0x168a3ddc7bb0665 0xe540ae47e3899a 0x24404e85e282bb) (w 0x11640bc84f48123 0x1554198417988be 0x151c1d9833091cf 0x17bc26885e091ff))) (q (q (w 0x241600b8431021e 0x1d7a483c3670661 0x27d4392492d892a 0xe6c1c481d303b6) (w 0xc344ee833e83a7 0xe6e1f9803c867f 0x254a49bc3ef0079 0x14d42bc857b097a)) (q (w 0x171447d84df090a 0x24fe28c8342897b 0x9dc3afc9790ebd 0x14d4150865e928f) (w 0x74c3fc465f8a52 0x128c2b58771055e 0x107c1f8895c83a7 0xda42e1841901f6))))) (q (q (q (q (w 0xd9405e8634855f 0x1fe61c7840c817b 0x93c270494b85a6 0xdcc15e822289c3) (w 0x1584189889d06a2 0x1164161834a857b 0x11c06244598ac2 0x158412787e4913b)) (q (w 0x22562aa88948fcb 0x6a24a7c3af1469 0x22524a8c09703b2 0x12a42c44895862e) (w 0xfbc4a2495383b6 0xbac2e6841492b3 0x1514212883e92bb 0x17ae12485ea907f))) (q (q (w 0xcd24b2c5070501 0x2b419a496b8756 0x216a4bcc555062e 0x215c206485b8b8a) (w 0xa241e3440d871a 0xbb41454857850a 0xedc02e42ed85ee 0x5fc033405d850e)) (q (w 0x260e0be814882ff 0x21ea4cbc005016d 0xbd4145499d8cc2 0x24424d4c2eb134f) (w 0xfbc4d449118912 0x25ea4d4c419083e 0x226248cc9190a52 0x12fc29382430492)))) (q (q (q (w 0xd742e183f509b6 0x5844c149b38ab6 0x260e0e285150a26 0x26a43fa894f1175) (w 0x119442e47f586ae 0x151c2ff494f8946 0xd3c1bb85408bff 0x15021a7c07d0102)) (q (w 0xcdc1ba82bd010a 0x1544189834f066a 0x1382042c4250ac2 0x12d450042bd8ac2) (w 0x7fc1ef86d6869f 0x5fe162817e86eb 0xb1602480470bb9 0x26f208cc1190705))) (q (q (w 0x7fc38b404b8096 0xe0e36886ca86ef 0xd2a15bc2bb056e 0xf7e2ad835b0626) (w 0x210a270c60d0021 0x21c2a0460d8846 0xd2c116844c810f 0x1d52182c3050a3a)) (q (w 0x157c429444d87ea 0x1b461e688288d97 0x1b2e27283fb0d95 0x26c215ec4790579) (w 0xc9236bc42508fe 0x1d723aac09d1036 0x91c12f43d387a6 0x2c436d425f80a2))))))) (q (q (q (q (q (q (w 0x247c4ab890a9037 0x10d60a8843490a7 0xa0c37c889d0bc9 0x247e00489969217) (w 0x1fe198807f06f5 0x255e1f783f30515 0x3aa3f1c1ff0fc5 0x15e444c40eb8206)) (q (w 0x241e2a38906932f 0x1d6a1ddc5bd0775 0x15cc2d9896302fa 0x105e08284168eb7) (w 0x186c4b1c2cb1165 0x16f43ad49a98bba 0x5ec03349b18a9a 0x128c2f389d682f7))) (q (q (w 0x9bc41f45e78412 0x124c098813708be 0x100a137c559084a 0x124e28985af0af6) (w 0x55e0e2815702e5 0xd2c403831b0171 0x1c720b9c55f07ea 0x1f2c007c09b001e)) (q (w 0x1f2e0908a0e838b 0x1c9a41fc0970c95 0xc742be4727863a 0x231e2a988c68afb) (w 0x2a3a9c7530015 0x1dd208ec753023a 0x32406047538632 0x2a4057800a8eeb)))) (q (q (q (w 0xcc41d5891e8153 0xa024dec315066e 0x273610c89c585e2 0x49a4e9c1bd140d) (w 0x3f20d5c23f0356 0x12f433840fd812e 0xbfc109423f8cd6 0x9d608282748427)) (q (w 0x236a17fc55111c1 0x49c0da48db8abe 0xc2c4eb41278366 0x17bc2f985d70122) (w 0x1d6a048c0470092 0x23861dc854b0b7e 0xa5a3aac7550655 0xa4e43f87710526))) (q (q (w 0x246214bc47f1481 0x152c3b4487f8b82 0x1e1e2a387868ed3 0x1c5219dc5c90675) (w 0x1564373471586c6 0x246618c89368dcf 0x2f247fc36511fd 0xd742f540bd8b92)) (q (w 0xade1fd82b68bd7 0x172461c4751185 0x93c22c405d800e 0x55e0ab898288b3) (w 0x6aa1c1c3fb0705 0x123c1e141ab8056 0x232607c88c88787 0x7ba0e9c47103a5))))) (q (q (q (q (w 0x119c3df41ef8402 0x1efe110800a8403 0x1bfc33a48039006 0xd3e10d834e926f) (w 0x19262e285790c91 0x14d43c4817108b5 0x86c14541718aba 0xaf62f582bd06f2)) (q (w 0x279a0f8c14303e1 0x26b406042d385a6 0x199a2f5c0c5008e 0x275e3398983905e) (w 0x6fe0df81bd0365 0x1584212847d0e19 0x157c1fa803c88fb 0x24be055892e8e1b))) (q (q (w 0x952246c48d1241 0x1054495834b05de 0x24ae29b852d050a 0x5be0b5816f08a5) (w 0x12fa4f3c13104fd 0x126c49048119022 0x9dc150889293e3 0x27de1d988f293eb)) (q (w 0x65403c81c31055 0x10bc2f785e10bae 0xdac42e801302a6 0x22a444441538846) (w 0xc541d188d68387 0x117401c81809153 0x82a01cc479025e 0xcac19383090616)))) (q (q (q (w 0x60641e80c0825f 0x2172185c24704fd 0x7fc0d9483d88ce 0xe141ca82e291af) (w 0xa0c41187f893f3 0x1fe64ef83d5079e 0x12b6256843113a1 0x17ec162828f04cd)) (q (w 0xa3e26e862d0c5e 0x2622317c2550fcd 0x121c46848238b8a 0xcfe19f875c91a3) (w 0x2156103885504d1 0xa9c4a4813b0e85 0x1514246413b8542 0xa9e29588108543))) (q (q (w 0x9dc09b829f087d 0x2e209bc21b0e72 0x214c43d429f800e 0xc7c043448d8626) (w 0xb2e165840a810f 0x242a18fc0450bb9 0x20c416989631066 0x5940b4845285a7)) (q (w 0xc3c37c8a3682d3 0x114e1ec80f90b36 0x265a169c0f905a5 0xd740e147398512) (w 0x13f40a781408387 0xb044ea414189f2 0xb060fb88b0829f 0xa2a14ac2950f35)))))) (q (q (q (q (q (w 0x231a1cdc9190736 0x1cfa3a1c42508f2 0x7ec50b473f8b96 0x1fc63f887e08f37) (w 0x2a0c2c6010309 0x18062aa897911ca 0x1ce23c5c44b0f15 0x2c4379481187f2)) (q (w 0x1bce3e9864a8163 0x15e41fc80cf0e51 0x6d40b589aa9163 0x2512463c1930dc6) (w 0x1c7a485c55f07f2 0xe4c3e7471f875e 0x26823e7c7d303b2 0x268c156802908a6))) (q (q (w 0xf6446e859b0816 0x114e07c86f9018a 0xb1e12183f3058d 0x1e3a46ec1d913a1) (w 0xfbc478478f813e 0x1c7e1b1871e9293 0x1c924c4c4a111b9 0x64005499793c2)) (q (w 0x1a3e438868e9343 0x56c21e816101cd 0x56e2be828a81cf 0x15f62bc831d11c5) (w 0x2a438c3611205 0xe0a471c8f3125e 0x107a127c4eb049e 0x17943fc490385ee)))) (q (q (q (w 0x1d9625187648ff3 0x25ec26f85351385 0x9fc281845c9357 0x19a24e1c051025a) (w 0x23924b8c09f12e2 0x1edc33a49d58e6e 0x2b40d749df8dfe 0xf3c0fe49e18336)) (q (w 0xf3e05c890883fb 0xcc2484c4a31419 0x27fe2a3831306b6 0x19c42e084df1249) (w 0x102c24482c905b6 0x199433b863d07b2 0x3ae33280eb01f2 0x3ac12c88c50df9))) (q (q (w 0x28c422e40eb8ac6 0xa2c12284eb0817 0x2322275c3ab077a 0x934028827f0592) (w 0x23b2275c4eb11c6 0x232237ec6470f66 0x13ac338866505b6 0x1edc33385470dfa)) (q (w 0x6e432b81930cea 0x3ac43f84890e0e 0xff413f40eb8cee 0x4b41fec27d08ba) (w 0x13ae471824d00a2 0x135426987db132d 0x10141c0838f12de 0x128c1eb856b05b6))))) (q (q (q (q (w 0x134e0038564880b 0x15961d88697083d 0x1d9234bc31512d5 0x10b62518867085a) (w 0x1d6a3b2c0311011 0x257c44847b78b76 0x934018827c9013 0xbc01d83fc8063)) (q (w 0xff6128845c8077 0x240a448c3f50919 0x57c14548c5820a 0x57e08288c50fee) (w 0x199a20bc2f7082d 0xd7c334446988d2 0x4b41fe47f78cd6 0x19a21fec4890016))) (q (q (w 0x23263bc81a10376 0x199a476c90f0ef1 0xd6c3d647af8f5e 0x23241af866b1192) (w 0x23263d7866a8f5b 0x1eb63d685431221 0x1de43d685bb0721 0x240e47686768f5b)) (q (w 0xa2a488c50d0515 0x140c15d88a1116a 0x4dc137812b04fe 0x121c124886508fa) (w 0x3ac34041379236 0x39c07886c10d06 0x6741bd879f078a 0x15f418e80870102)))) (q (q (q (w 0x1564496828b043a 0x23e42ce81370f5a 0x10940f985ad0b52 0x246c2a28803090e) (w 0x177a043c7790342 0x9bc043821b12ee 0x246c3d685d1090e 0x121c4b285de810f)) (q (w 0x1cf2073c26f1236 0x56a135c26b0a06 0x2c511815b833a 0x27cc073826b0eca) (w 0x21c1a784830442 0x15642a284251236 0x218c3344087890e 0x39e43f86770cd6))) (q (q (w 0x39a0cec7b30181 0x9fa110c4870492 0x1b9c22f81310a06 0x121c2ac89130442) (w 0x9ae07586688443 0x167445a826f8cd6 0x884243855902f2 0xf16379869482f3)) (q (w 0x19d42bec7d30c99 0x1a5c2d4c3c501d6 0x16740f985ab0102 0x1eb43bc81930ba2) (w 0x2ac34b4081863a 0x5e4124808083e7 0x121c043822b0442 0x20614580071226)))))))) (q (q (q (q (q (q (q (w 0x241c19b819f0e4d 0x199a0bcc31d0ab2 0x1de43d6867512e2 0x8862ce826a833f) (w 0x121c19c813110e1 0x67e0cf866a84d7 0x56c040817904d6 0x22d2040c5590516)) (q (w 0x224a0adc19f0492 0x5e624386e70a06 0x5e4135c249033d 0x1eb4145815b0ba2) (w 0x19aa0adc913010e 0x17441e2859d01d6 0x1eb43bc81930a06 0x5e436e866a82f3))) (q (q (w 0x87c14083150162 0x93400580550516 0x121c04089130492 0x269400540b182b6) (w 0x2c422f812d0262 0x121c2ac808102b6 0x120c47c85d08103 0x1eb42ac89130102)) (q (w 0x8ac0184081890e 0x4c422f40b1800a 0x5e6243855902b7 0x223c0038505033d) (w 0x151c058852b02f2 0x156424380870102 0x206040854704d6 0x2c614588b50721)))) (q (q (q (w 0xd2c44982b90ef2 0x121c2ac819f0492 0x21e040853b010e 0x1de40c982c30815) (w 0x1564124834b090e 0x1de412480b102f3 0xeac2d440b18a76 0x9ae3d687790326)) (q (w 0x42413589750669 0x1041818069027e 0x21fc096805104fe 0x121c29d81930b3a) (w 0xa2c043824d0162 0x10604085290ef2 0x10412689c30ba1 0x14a448984870f5a))) (q (q (w 0x3ac2be40418102 0x2ec0204069878a 0x1a2020c0810162 0x7cc3d687790326) (w 0x1a613588e50016 0x174205dc6fd0cd5 0x1a42ce87ad01ce 0x14ec243828b0082)) (q (w 0x21c05885291226 0x167413740418102 0x2c448987ad0ba2 0x1a627b80810a52) (w 0x91450f82e713cd 0x1a402084870ce2 0x19d2020c7ad0cea 0x4c448b40698f5a))))) (q (q (q (q (w 0x151c0cf80818672 0xa7446840878a52 0x102058c21913fe 0x2ac0ce4087810e) (w 0x2c18b89150116 0x864018808700aa 0x121c0208081033e 0x8842e840318ab2)) (q (w 0x864018828105e2 0x121c3d68081033e 0xc604389130082 0x241c04583bd0339) (w 0x21c0208219122a 0x11742d683fe8103 0x92448b834b0262 0x156429d8081033e))) (q (q (w 0x1041438285090e 0x19ac01880871226 0x19d43f786768063 0x284c15740418f5a) (w 0x28642e181330c4e 0x191c04f84870082 0xc433a8307101e 0x19a43bc86670f5a)) (q (w 0x117408f84f48083 0x4b402882891152 0x27dc47184eb049a 0x1f4c32340818766) (w 0x68443e81930102 0x121c2a38a190ef2 0x1043d680310cea 0xc4c0bc828a8083)))) (q (q (q (w 0x20601883790162 0x1de4043ca190721 0x56a058c4870062 0x20444780b10a52) (w 0x92409b83791012 0xc424385590082 0xacc0d581b28063 0x64c22383430682)) (q (w 0x19a2020c77904b2 0x6d2040c03106c2 0x1de40c980810082 0x2c636480ea8083) (w 0x10404083070d06 0xc6018836706d2 0x64c3d687d30ce9 0x2ac1fe40418ef2))) (q (q (w 0xd6c2a3803110f6 0xf3c4ea40818626 0x151c2ac8007000a 0x28f2073c31306b6) (w 0x3e4422411f8116 0x4c6018866505b6 0x19dc2b587770f19 0x11ec098867112f6)) (q (w 0x27c0c98545084a 0x1992098c779071a 0xe3404f80310efa 0x1a4098866d0ef2) (w 0x2042d6835280d3 0x123448786770912 0xc407385470ef2 0x1cd4497408186b6)))))) (q (q (q (q (q (w 0x116436b800b010a 0x39c040842508f6 0x191c2a3835b0626 0x1a602080690cce) (w 0x57c332804b0c79 0x19dc2e1824f0c4e 0x191c1af803111da 0x2161fa83908103)) (q (w 0x19aa073c12112a9 0x19a402080690102 0x1a601886648083 0x182a040c0b10081) (w 0x1b2402040b18bf2 0x4ce04f836e8263 0x19dc2e187050d0a 0x156434c84890262))) (q (q (w 0x4de04080410ef2 0x170c38281330ccd 0x1de402085590cee 0x1040adc66b0d92) (w 0x4de040813708f6 0x1043bc840501d5 0x3ae09b804102b6 0x1b7a09bc1d90b09)) (q (w 0x56e462841901f6 0x19d4034848901d5 0x4c433b40698f5a 0x17044ec89aa81d7) (w 0x1a1a098c0eb0ef2 0x1a6c2e187050266 0x156424480810262 0x3ac3bc80690082)))) (q (q (q (w 0x199a018c0310cca 0x1062e185570e0a 0xbe4264862710ed 0x191c034c36912fa) (w 0x19d4183880f0cca 0x195c020809f0dfe 0x1062e185570372 0x1c02b818f00bd)) (q (w 0x2e4083857100ce 0x16cc386880b0c4e 0x14ac264813b09ce 0x237c20a84930a4e) (w 0xfd426d82a105f2 0x100433486650fee 0x19e2003c5c30aae 0x150c383892106d2))) (q (q (w 0x189a003c041000e 0xda42e182af0d7e 0x203c32380419426 0x19a4333809f060e) (w 0x155c0dc86570e0a 0x19d42e180071366 0x1e33283690e0e 0x149c25f8897054d)) (q (w 0x1992033c3f500bf 0x273a003c007093e 0x20627d84ff0522 0x24ba003c0071205) (w 0x128c33640eb8766 0x4c63388647026e 0x4ce145895f0615 0xbc410d85b51335))))) (q (q (q (q (w 0x4ee2ad87e6826f 0xcd20afc55f0e71 0x15d41d4854d00fe 0x67e111833082f3) (w 0x6ae2ad831301b9 0xc42ab83f10e71 0x20e41fa88988373 0x18c20f9c52b0a4e)) (q (w 0xc7c30d422191aa 0x20c441983dd05c2 0x3e4443884505a6 0x3e4062840d0df2) (w 0x59e0b389ec848b 0x30a126c30f08a5 0x93204dc0490136 0x1cac32b40c387b2))) (q (q (w 0x2ce0598656849b 0x17aa127c2f50e7d 0x16c2135c28301e2 0x1f42137c4e70a22) (w 0x129c2c4429186fa 0x66e0cd8656854f 0xabe26a884d09f9 0xace119846f0b3d)) (q (w 0x195a0f2c1e50cad 0x6bc32b41138226 0x2de0d080b6835f 0x195a057c0af0cad) (w 0x152432b40ad815a 0xb0e2a786568573 0x195a17ac5550cad 0x1bbc32b43038aa6)))) (q (q (q (w 0x6660cc86568617 0x195a0efc1df0cad 0x46c32b4117822e 0x7a60f486568237) (w 0x195a187c7a50cad 0x1a2c32b431d8ec2 0xce64358656863f 0x195a1a1c6f50cad)) (q (w 0x9b432b436f9116 0x8e011865684db 0x168205ac0b50cad 0x84432b43c58342) (w 0xf3e51c86568423 0x6ea0f7c1a103dd 0xf0c32b41bb8342 0x7b60d081ec8787))) (q (q (w 0x195a1eec1a10cc1 0x239c32b43fd92f2 0x101644a865687ff 0x195a205c1a11339) (w 0x6844de411d823a 0x2a60548656881b 0x195a0d0c1a1123d 0x278432b44538c02)) (q (w 0x11763a1865688b3 0x1a4a0a3c1470cad 0x1864517447b942a 0x108c266823c8907) (w 0x2943a081a8847b 0x145414d843e814b 0x150c0f0429b896a 0x1c640f7831c83c3))))))) (q (q (q (q (q (q (w 0x4cc13c822b086e 0xfd40b980051332 0xafc1728285004a 0xd740f98a2d089a) (w 0x37c0be85bf0abe 0x6642a040058e46 0x77c0d741738af6 0xde40af41df8332)) (q (w 0xfd420e88df12be 0xc4c2a8819e82bf 0x14ec480419f86ae 0xa0401980b5023a) (w 0x9d20f7c40504ee 0x20e20f9c3f1074e 0x208a21bc31306b2 0x23cc36d448787ea))) (q (q (w 0x26dc3f3895e8913 0xde4337448d86ba 0xd743f2866e8927 0x124c14544d58626) (w 0xbc005449389aa 0x924246807d04f2 0x1c54292866f10d2 0x124c17782190e3e)) (q (w 0x232a246c31306ba 0x2e2249c24b1136 0x124c38f84d580fa 0x86418987150a4a) (w 0x195226dc35d05de 0x139e3f886bd0e9a 0x13ae35c87110d75 0x111c275823509cd)))) (q (q (q (w 0x1adc36286b489cf 0xd441e6822d09ce 0x122426d88db0fb2 0x241c493848d11a6) (w 0x124c38f808b07fe 0x86418987150a4a 0x195226dc35d05de 0x139e48786bd0e92)) (q (w 0x149424984890e3d 0xbbc10c83130e2a 0x249c27342ef86ba 0xc4c26d848707fe) (w 0xbbe177835d0432 0xf740bb807f0515 0xd74292852d11ca 0x18da03fc2ef0626))) (q (q (w 0x121e1ae824b1332 0x8f2244c94f0d71 0x20f425285fb0c22 0x1af211ec3ed07ca) (w 0x22241a844938c1a 0xd741cd80b912b2 0x5dc402828a8737 0x1822252c24b06ba)) (q (w 0x71c48e85990b9e 0x41a069c0d3028a 0x13c40a181750c3a 0xa2c4af80d5058e) (w 0xd424380d306f6 0x2c2528349005e 0x156c2af88e50662 0xd741cd85250a5a))))) (q (q (q (q (w 0x123422388d30626 0x1fc4a240d385de 0x1f40bb828b07de 0xbbc1ae800907fa) (w 0x156c4f5407f81a6 0x2ac1cd807f049a 0x1fe177831300fe 0xe6c24083ef0515)) (q (w 0xcd4292852701ba 0xd7403f82ef0626 0x20c1bd40d381a6 0x34c14583ef128a) (w 0xcd4292852701ba 0xc4c1ae82ef00fe 0x1d2c0e888c680ff 0x64c0d3810b021a))) (q (q (w 0x25c487865481a7 0x243c35e40d381a6 0x243c35540d381a6 0xddc4da40d381a6) (w 0x19416384cb0cee 0xc2c08381f1083a 0x1f04004863700ae 0xb941f984bf01a6)) (q (w 0xecc03b8889086e 0x5dc03e896906ba 0xec41d783a30516 0x4241b5400980fe) (w 0x19ba032c20308b2 0xa2c1ae87e50012 0xc4c03f83af0746 0x1a8c3dc86ac8013)))) (q (q (q (w 0x192069c6af0d62 0x15ac2c381cf0262 0x19422286a480cb 0x7fc11e873080cb) (w 0x19435480d58d6a 0x124c35b40658406 0x80c032810b8d56 0x12243594065846a)) (q (w 0x2406980650d4e 0x12fc4b483370406 0x5dc1f987e500fa 0xa2c44481ab086e) (w 0xc4c1ae8259067a 0xebc1d183b106fa 0x251a004c07f0766 0x1ee4353821d092e))) (q (q (w 0x10dc35986bb0d72 0x26644d04065897e 0x874480810d84f2 0xcbc08641318626) (w 0x50e1bb86a8821b 0x35441e84a30ce1 0x19411a810b0286 0x4c421b8259067a)) (q (w 0xc4c25f83370406 0xd416384cb01a6 0x43419b821f0016 0x37425f852f0262) (w 0x10dc0bb83f30fca 0xa2c4af88890356 0xec41be831306ba 0x2403f83af0746)))))) (q (q (q (q (q (w 0x2e4017863680cb 0x90c0bb80650012 0xe8c1d7828b06ba 0xed4444400980fe) (w 0x624257402f874a 0x17f44ee862b0bc6 0x65414987eb0bc2 0x6dc0d9844b024a)) (q (w 0x1b0c415871709b2 0x1b24340406588de 0x15e41fc85ae80ff 0x66c1cd40d38abe) (w 0xa2a06ac5330a7e 0x12c49a863d082e 0xecc14f800b0106 0x1c8c33a87490c8e))) (q (q (w 0xf43f286e303ea 0x15843ec83570626 0x3761c880090cca 0x93419a85b70c8d) (w 0xa2c1d7808505ea 0xc4c1ab87e507de 0x22f406e8452810b 0xd5c3f28085007a)) (q (w 0x19da042c5610626 0xd5206ec3f50da2 0x10ea085c3510822 0x43610d84b5091e) (w 0x10fa098c5430e05 0x51624b8143822e 0x5d624788790501 0x1aea0bbc29d078d)))) (q (q (q (w 0x1a7432986b90e8e 0x69e4e0863a8313 0x19020d5c0fd0c85 0x6aa07ec64d01fa) (w 0x3f40d380430f9e 0xbf4173828b0752 0x10c164829d05f2 0x123c10e827d04ee)) (q (w 0x26e448040fd86fa 0xd3c08483c7062a 0x13442b82571476 0x100407e8551067a) (w 0x8744938910834f 0x3fc3a841ab927a 0x25a40458647038f 0x7c61be848f043a))) (q (q (w 0x7c441f81c70c95 0xdf4247821d034e 0x71e1d8868e834f 0x28ec0f8c10912a1) (w 0x1a7c326885704ae 0x71e0d381c701fa 0x10c02b80c9018d 0x188400589310116)) (q (w 0x71c3108055038e 0x1a844c4843a838f 0x154442886eb0a5e 0x87e0048313043a) (w 0xdcc1e381f11335 0x123c02a83dd043e 0x19340d5869f12d2 0x7c60d381c70012))))) (q (q (q (q (w 0x1f64b4807d043d 0x141c06988dd0d41 0x7c21f84a10a02 0x5dc1b9807d0016) (w 0x1a7c32681f10502 0x71c4b480090356 0x1f6247821d034e 0x141c1a980d30311)) (q (w 0x5d4140843f0a02 0x123c10e8019003e 0x62200cc00912d2 0x641ee88530dd6) (w 0x66189800912d2 0xdcc1e3848f026d 0x1f400481ab0032 0x4244a886528033))) (q (q (w 0x143a00fc07d0d72 0x21e415f8a2b026a 0x143425987c90376 0x3f4247821d003e) (w 0x7e00c807d0d26 0x1ae40ec80970521 0x874329801f13fa 0x964003401f80fa)) (q (w 0x12cc2e3850a800f 0x9cc15f800710ae 0x7c0188a2b04ae 0x123c10e80fd0032) (w 0x43431083c6800f 0x2404276853b00a2 0x154400381a1081a 0x89405b4007843a)))) (q (q (q (w 0xcc4199853b062e 0x123c10e8551000e 0x144494828a800f 0xc54005810d0033) (w 0xcc43ea892f0a76 0x1c247821d0aa2 0x2c173825e803f 0x240203ec3170516)) (q (w 0xeac00c807d0db6 0x123c003801f077a 0x1540ba4097843a 0x1c00f83ab012e) (w 0xf3c0054007843a 0x240434b853b0032 0x123c2a880b30e9e 0x7e10e8007080a))) (q (q (w 0x87400384050015 0x64178883680ab 0xf3c29d83428033 0x87400c8054812f) (w 0x662478007012e 0xfc0a28509028d 0x25c00588370066 0x6418a8901080a)) (q (w 0xce10e848f000e 0x31c07b80f50c81 0x7c019827d0086 0xc54480808b1152) (w 0x64005883705fa 0x123c0038405012e 0x30c3344007843a 0x1c1b1866a8033)))))))))) (q (q (q (q (q (q (w 0xce2978632803f 0x1e00383590cd1 0x304045837d07cd 0xf6410e80f9080e) (w 0x200201fc01f000e 0xc5403e405586fa 0x22c02a897280fb 0x1f4084801f0e3a)) (q (w 0x46424781cb022e 0x1c2a8803f021a 0x1634274831c800f 0xfe0558930803f) (w 0x25a41b780ad0015 0x1f637c87f880ab 0x1c4a04bc3d91345 0xa42f240ab87ae))) (q (q (w 0x2de08d81ae815b 0x1eda061c18300dd 0x28cc45740c78aae 0xb3427c40f58e4a) (w 0x4ec48c825481ef 0x145a07ec55b06be 0x43626682af1302 0xd2c20a892b01dd)) (q (w 0x11ac22840ef8a6e 0xa4022802705c2 0x1d8c19280c50a3a 0xa0c060809d135a) (w 0xc414480fc8053 0xc2410288ce813b 0xc9c19580170222 0x6ba07ec09f0f1e)))) (q (q (q (w 0x13941c141118f3a 0x286c2cb41199112 0xee42df80df0e46 0x4d60aa84348237) (w 0x4de13482ad1185 0x289209dc5810655 0x18e43ad84270f32 0x37c161821109be)) (q (w 0x5161fa855f10de 0xe9409782ab0515 0x15920a3c37d076a 0x78424d86350ca2) (w 0x19cc1d883650b92 0x230a0bac25908d2 0x5d2013c0270056 0x21840f5402b8c7e))) (q (q (w 0x15341d886450b2a 0x1ef41e2859482eb 0xb8c27041898ae6 0x15444f941a18c36) (w 0x1f142c341a7884a 0x6ee1fa84bc8357 0x9a4131800d0159 0x2b61c687a0801b)) (q (w 0x71e33583f5047d 0x7320f0c24903c5 0x11ec34441cd8332 0x7ae40b859083c7) (w 0x6ba0d5c1ab0e95 0x8b407340af815e 0x7d441a81b701cf 0x157426f87cd0066))))) (q (q (q (q (w 0x249c0bc88888067 0x1e9a0bcc24b0626 0xd8c07541f18132 0x8162b9882c81d7) (w 0x116201ac03502f5 0x170c0dc417b85ea 0x87e23282388373 0x1fca112c55f1021)) (q (w 0xd740af423586c6 0x31e2a180c682bf 0xf0a11cc031117d 0x24466423d800e) (w 0xe62718038847f 0x1e8a0adc10502b5 0x149402f424388e6 0x19e2af806680bf))) (q (q (w 0x25a12bc38d13f1 0x163c00f409781f2 0x4de23a8136803f 0x7aa0a2c5bf0289) (w 0x11d442a41eb8a9a 0x9a6004889084bf 0x802077c52d01dd 0xe0441242018846)) (q (w 0xc0c08b844084e7 0x58c09d89da84ef 0x6ba09dc09f0412 0xb3c204420985ea) (w 0x3de26780f68523 0x186c30782cd0021 0x12402382c50bca 0x1d401680708023)))) (q (q (q (w 0x109423f843c805b 0x21433740718aa2 0xa7e39b88f280eb 0xa7c45a83ab1161) (w 0x14413e42ad886e 0x60e0c1813e855f 0x2712163c1ff0b45 0x1c7210dc21b091e)) (q (w 0x9ba00ac017002a 0x8142c8831d053a 0x5e16185730972 0x81648582711321) (w 0x9be27282b70a25 0x10ec49189871309 0x23040e485350806 0x12442a584b30e42))) (q (q (w 0x9c61f987b08393 0x110c0e78203138d 0x12c214ec09f0e42 0xcac18482b1026a) (w 0x1fa421189db02c6 0x27c14e866d0ef6 0x199423784f70afe 0x75440e80fc853b)) (q (w 0x248a0eac0990d9e 0x63428a42e18c3e 0x50a0c6c491096e 0x1c344a141438922) (w 0x3f2171c55f07ea 0x4ec32386270556 0x27c36781d903ae 0x8dc406413b86fa)))))) (q (q (q (w 0x11841588755004e 0x11bc3bd866d0846 0x12d40a140278cca 0x11e431441438446) (w 0x216c3c181708563 0x245445d417189be 0x18ba172c0b5066a 0xe8c4af42e79232)) (q (w 0x1b841b1841d0832 0xb4c3324235846a 0x27ba177c66705a7 0xbbc33542f1829a) (w 0xbf6122867485df 0x16fc47083c10dc1 0x58c336430b8ae6 0x157c08d830b0942))) (q (q (w 0xe1c135841a8237 0x191c0ea837d072e 0x37c15582bb0236 0x19bc1fa85bf089a) (w 0x1f6c11884828237 0x6940d4851b0a3e 0x2960ae80a50c2e 0x8c407b85811315)) (q (w 0x96c3b9844e81ef 0x20427c816502d2 0xe142c08a33139e 0x2940eb80f701fa) (w 0x19d44f1815d137e 0x19bc338809f0236 0x15dc177856313ae 0x818cca))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19730841619),(1,25389360799403214108672004),(2,631425893449107672498221777097),(3,132506520821961),(4,123709488275657),(6,123616502338691271628070930),(7,3556843525),(8,18777455058675928265903067468606357513),(10,4630945797),(11,77380661434359820882386996),(12,117656133574728),(15,626470506219318860588716105780),(16,604184865318429938479321612437),(17,1153060607123234868),(18,9445872500154771898583),(19,68916150978679827566657621),(20,164713781428648715644499751534326417260576),(21,1139536065151549513),(22,7674638256168252833927),(23,9335065932723656401095),(24,2040039),(25,9408924972660920402007),(26,113262516691087),(27,13825794191),(28,72846304058972241673969799),(29,574474001738252496559116836999),(30,9076798002144061571207),(31,8449581680389965193363),(32,9408960997607634870292),(37,598033),(38,139102516093015),(42,8449577176790337634356),(46,8301958159064376705157),(47,633902378175055679450502586568),(50,314474553374966072611812393004),(51,633902378175055681099770028232),(52,348491517981190419397559754973828519010324),(56,1062976521022120100),(58,123709488275558),(62,37783101264014814826610694),(63,117661972291668),(64,631421964071177964935715659829),(66,127008694264021),(67,9187577554574885191733),(72,1319610221861609481),(75,6510272589),(77,4899381253),(78,1121520016971981000),(81,68725181423645),(83,544994935452770340),(84,86321663098932),(85,69826371133527),(86,563009333559468052),(87,73751411773994998611091508),(88,30226466282644251840389124),(89,117108525670452),(90,117107988676660),(91,73752924452052736723288116),(93,15033663541),(94,9335174029560744943764),(95,40134322061329),(97,7674498634683864121393),(99,1148557009912316124),(100,1179681),(103,9224371956933029240979),(105,1153061708313092311),(106,8302003219252859265076),(110,15101321431),(111,1148557009174143191),(115,9408924972660919164967),(116,8301958157414907936913),(117,9003024534997898076307),(119,5192918373956085552022920720220375),(122,309510702373046261654355296300),(123,2535581006341209021044480258056212),(125,9445746396616225054880),(133,77682560721752317327098006),(134,4685981958661636489263),(136,604171565252566992884712636468),(137,11611185204),(138,1139538264443338925),(139,15369281588),(140,5192928280800687557563970928345289),(142,70126147164364874680680500),(143,1220705),(147,161635054796806),(151,3394583758416736583686),(152,1148557009912299708),(153,574472188349523076264823423111),(154,468429891147636781),(155,36573732668494825799581704),(156,9408979023553500029150),(157,68010231377210054674030645),(160,34156213156227835891138576),(161,72846230222468997331918900),(162,77078356138426776543748148),(163,76472860120800716390563846),(167,126457260597391),(169,257522661737762750134646644742),(171,9445818460806795747517),(173,77380661308244735986737297),(174,563012081533165641),(175,9445881507353758081184),(177,486445391383535689),(179,508963937866735663),(183,468430990793498671),(184,633902378396466153429483135184),(185,77078097897519442973646900),(186,633901773084934052332917293244),(187,9298167940976811319452),(188,76472749417889753648931015),(189,959370085729984564),(191,16040190086),(192,222653252345862),(193,1044926384022028337),(194,1747423596542001168),(196,348491518001465400756475900810715597078581),(198,1153054011127627949),(204,12550823988),(205,12013690932),(206,10469777428),(207,69219305198682468769243342),(208,152463782373004307594579754684818475499536),(209,563000534513369133),(211,1085494519158972589),(213,604180029024783564175888056373),(214,8855473093254566387799),(215,9002857882567748780084),(216,69825901010991),(220,1148554810285105371),(221,1148550411634614487),(223,499771),(224,37782916774036839080493084),(225,557140121105158536195325821085),(226,3557031941),(227,1148544913001807968),(228,633901773564567417596147302600),(229,8560320698775009566884),(230,9224227824150619832372),(233,4686036011203685031965),(239,9002853371271070253108),(240,9408879932815282159817),(241,1144050659156983928),(242,103915459944500),(243,56630687899710),(244,139100905775156),(245,5192923331761425220960975106777298),(246,860291444220592181),(247,574473397201542205999301558324),(248,68725181480989),(249,9408924968811823866001),(252,8523726907),(254,6510305367),(256,544992186538917895),(258,9408825884121792848022),(260,7859159749997756579892),(261,27203967239142594794635270),(263,8120885333),(264,9445881522747390451764),(265,77380144799411771899355281),(266,2535548814156867580247910194921476),(267,9445881440825787473993),(269,8892362086603686486152),(271,508963389520404559),(272,348491185633614272746731769634189888553161),(273,1031444175731146949),(274,9445881515601102069975),(282,9445881507353623863456),(284,77380661420850671200747726),(285,6912925703),(286,9408979020804116783156),(287,74357424422003927749927046),(288,807168341448901064183173947460),(289,4612194980716322824252),(290,68726993723477),(294,1013428127953821748),(295,9335137992517187469517),(297,136903762042976),(299,37783064352511172675223568),(303,4612231009512804917256),(308,5172631016823627802702117898723460),(310,66498779337646440899985460),(311,633902378027490730761478856880),(312,77380144799410672119767247),(313,68725987041312),(314,77077913344508114605678737),(315,1044961022799544372),(321,224306412503116),(327,20937612838342158098752098853233999890),(328,508960090381475872),(329,4686036001855420047430),(330,68727664648261),(331,127008962683013),(332,4169459613798215843917),(333,77380144830940816575168676),(334,5192923329040604130909888105324597),(335,7969952819826344042629),(336,1121528813736173783),(338,515042602433362833698198765704),(339,563012082002927676),(340,131957302001805),(342,77077101647232625978974365),(343,8560262138234951729287),(344,77380144857963515462033613),(345,572023680042459209),(347,9445881502405955821775),(348,16712114228),(350,8892371100951109099721),(352,255034690630027344125022609412),(353,16980549684),(354,218257957208073),(355,1040494),(357,436900846203641888),(361,13422567509),(363,508960089374457885),(364,13490077833),(366,508963937397014545),(367,62128917282833),(368,77380587593332633128894628),(369,631418941572179510276503748808),(370,604182749218571719067552497716),(371,609136020865056176677292982472),(374,123709689569425),(375,15034122440),(376,508963937866719277),(378,16443416628),(382,138545982087253),(383,75566940564456010818404530),(385,16443547700),(386,609133602681357481412095959123),(391,103915527053364),(398,139100905914420),(399,134698496589876),(406,126459139006569),(409,990910679573102740),(412,8117535783463230349364),(413,9335174023513430991036),(415,2535568621801959056138523656634372),(419,9002984003701568995476),(422,139102583955577),(439,968391031362986036),(440,4612109407376003186714),(442,1040481),(444,1040455223679312073),(453,2147622919),(456,2080821),(462,29017651170518961356374044),(463,168797336005496717018351372650004666236956),(464,224853684822022),(470,139103053660317),(477,1148557009375371469),(479,2080855),(480,9445872513899338244253),(485,4685981958111276752969),(488,1824027674583752780),(489,29319956358351315886194692),(495,1121518367436087494),(496,38386900045993434027507756),(499,1022438075987951764),(501,1153060609405583580),(510,990910679572701236),(511,8117540287063797563444),(513,16174760113),(514,972894630654926900),(517,40546078795684046724134849727345754165),(534,534854477731978015660810477628),(535,88255422209552704338296836),(536,468429893160902701),(539,1148536116775346377),(543,1062977070777794724),(546,69827377897575),(548,4501469469831491633191),(554,562997787881807901),(555,495453140528324678),(558,1085494519158644788),(574,1040457422434017446),(576,75566055071188231870718099),(598,4686036001857030864941),(605,33854018585804027250196524),(608,9445872502353861918877),(612,77078319244940828349309135),(616,508963939410526255),(617,1237125),(618,10134659206),(657,9076811516241478590662),(690,5192923328738667936553635033972896),(691,1062975420436652196),(696,1564845),(699,1080990367828877417),(717,6510272582),(721,8523726910),(723,8523726945),(747,213856219611140),(748,1040422),(749,237576),(750,218254266122244),(752,213858904293420),(753,222652312633348),(755,37783101295547712356818964),(756,131956831363177),(758,572010485097168925),(760,3252517),(762,3252519),(764,213861052039244),(765,216060075294796),(766,222105241501740),(767,9445854497302610878665),(769,74357129229057803179671686),(770,2250764014361342476316),(777,131956697145449),(779,68725584339004),(780,222657145061452),(781,217709342736460),(785,68010268698602296885616785),(786,9076843046387410722951),(804,1148550411634614491),(807,9335079443514820132892),(812,572019281995948105),(813,4169419075903608659972),(814,9408884439714182652111),(815,1139535514053419196),(817,6375858196),(829,1035953272043544681),(830,131956832010345),(843,9002997515050206601364),(866,8523849822),(867,6308946005),(868,1040471),(869,1148557009375387855),(870,57181517430822),(873,1080989268317249641),(874,1007678),(876,1220616),(881,507957),(882,1148557009912430812),(884,1148557008704381135),(886,69827377725500),(888,8523538517),(891,141303955292256),(892,262149),(893,495453140528439366),(895,16979255381),(896,33854018585810625662386222),(899,1148557009912398040),(900,15637348452),(901,15637184584),(902,9408852906269715611783),(903,1080987069293772832),(907,69827377872958),(909,9408979022453115945148),(911,1013427027905683604),(913,1148557008301646014),(914,3320765255823988736044),(915,74357940935342691024519315),(916,968384434159108228),(918,626472622282310627746025013436),(919,88258853317462864477716484),(921,436891499951816733),(923,121510330744989),(925,7969952819276588228755),(930,1466406),(932,8389042205),(933,4026966036),(935,7969952819276588228756),(937,76473634987712128990503090),(939,508960090515644448),(940,139100904914972),(941,77380661434359821083853020),(942,3320765255821304053764),(943,623995533130310267332200112324),(947,454914145604223049),(948,9335097462319832735945),(949,76473634987712128386293907),(950,37783101295547713162223684),(951,130300517498972),(952,69827377856604),(954,1179668),(956,2039860),(957,125357748035653),(959,9445854497302007029976),(960,508960090381426720),(962,434214),(963,9445854497302006898889),(964,140204578291884),(965,4685972950912223338535),(968,563017031214735452),(969,604184865318429912086008791125),(970,103912238432348),(971,696349),(973,3763419539254957645828),(980,454914145604149301),(981,1148550411634647175),(983,14227873845),(985,10469777441),(986,68725987065885),(989,990910679573102624),(991,9003051565391755231366),(993,9408924968811891458255),(995,1139532216055480524),(997,9076843046387409870887),(999,68725986730013),(1001,68723033915421),(1003,117112149426308),(1005,563017031214342189),(1006,1044962115666501694),(1007,508963937397030929),(1008,572024230469492830),(1009,8523751527),(1010,8523409190731657134287),(1014,57181517570055),(1018,9445818456958974992544),(1019,136903761068118),(1021,4612194982366663966756),(1022,56631157776457),(1023,125357748330601),(1027,9408852906269715513494),(1028,70125999554385140944257157),(1029,9408852906269715611798),(1033,77380661402831873436532908),(1034,1153061708849987707),(1036,4612172464368527310884),(1037,117108525670534),(1039,4169432588350818648072),(1040,126457259958377),(1041,77077913344508114606137545),(1043,633902378359595112902865641542),(1044,1040478),(1045,507923),(1047,14362288213),(1048,53332421550112),(1049,5704515603),(1052,9408812373322977894601),(1053,9335025395928628043977),(1054,544994935452770372),(1056,508960090381459488),(1057,4612231016111485501508),(1058,563003285440167968),(1059,37783101295547713162223652),(1060,68725651234845),(1061,9408965508355497582782),(1063,1040453574143418569),(1068,3837386691975785865248),(1070,486445941273698372),(1071,307037240588845604124800106500),(1075,4612172464368527114300),(1078,5111771402567281864138860839272596),(1081,563005484866117705),(1082,140202699579596),(1085,604183655912936430039030988932),(1088,1121517267924459668),(1089,9408961006405808742613),(1090,5704515613),(1092,981902929958609095),(1094,68726725288027),(1102,4899209223),(1103,9408961008055680303320),(1105,3837359659931050475552),(1106,68725181661213),(1107,4612154448320548937801),(1108,1031448024424554697),(1109,495453140528209927),(1110,68726255427661),(1113,53331683303456),(1115,27203708975707365268570116),(1116,3579091728801565245449),(1118,123709890928846),(1123,3800290517102566195204),(1124,15034122293),(1131,1040434),(1132,1035942826683719814),(1133,1148541614467752086),(1137,73752592536779442850340998),(1140,6509797396),(1141,6510256157),(1143,237588),(1144,77380144799411771899830473),(1146,56630687899667),(1147,745559),(1148,9408884439714182586569),(1149,9445881521099398504670),(1150,8781695141208057897161),(1151,9187491975735597891741),(1154,18777455066106893564096591616832602149),(1155,9187469457737461080260),(1156,4612194982366664163396),(1157,1148538315999994006),(1158,9408961008055680172233),(1159,1040437),(1164,9076811514592278274183),(1171,1139528917520589001),(1177,161635054542854),(1179,8322211925),(1180,1135039063399170237),(1181,1139529467276009619),(1183,8255103046),(1184,77380661380308926557970608),(1188,77380144799410672321093833),(1189,563003284903239712),(1190,6308945958),(1191,563012082741321796),(1193,563012082002665501),(1195,123710025162956),(1197,37783433377475084505653318),(1198,75264524615086170844102863),(1199,123709689569481),(1200,1080990362527146057),(1201,53331616145440),(1203,131957436235919),(1206,56631359103055),(1215,508960089911697440),(1217,14363033721),(1222,56630687973449),(1223,70125999545369695016329352),(1225,311315),(1226,563017029335531597),(1229,1085493418036633764),(1231,9445872502354197463197),(1235,1085491219885859022),(1236,240187571256538982056904933380),(1239,60480119693350),(1240,77078356160951921304895701),(1241,77078208559972786263220425),(1242,141303419248764),(1245,1148550411634647206),(1252,1315079681447600149),(1253,56630687998025),(1254,72846340893926240267346056),(1255,34156250045217882449068076),(1256,69827377856572),(1257,4021673968383801278492),(1259,16644751572),(1263,53332153114677),(1265,37783396483986388941447241),(1266,508967238012370989),(1268,5838544903),(1269,2031669),(1272,1121530463808921815),(1274,574473095154568256077478568134),(1277,1783494178157273166),(1282,3320765255824324280364),(1285,9335137994716412084388),(1288,3320796782122099712006),(1292,9408961008055076266200),(1296,468418346611163153),(1299,139103322218702),(1300,4899110919),(1301,574473699433001609407595872390),(1304,1368114),(1309,1040457422299799716),(1310,794644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x193c08b8211035d 0x51c0b1808b0132 0x132c2c988ab0942 0x15cc06f82c30e36) (w 0x2961fa84010b7e 0x394030804f00d5 0xa2a035c30f0152 0xb4039805b00c6)) (q (w 0x1840a4405b85da 0x104c016807300b2 0x16c144822505ce 0x180a016c55f009e) (w 0x15e418c82550902 0x1662af8289050e 0x20c044810b0835 0x17407482f70016))) (q (q (w 0x73202ec28b04aa 0xb402d857b01a2 0x2a4027810500d6 0x13cc15d806c80b7) (w 0x73442580e112ce 0x61c18781490f12 0x414027805b0316 0x13f202dc0a907ea)) (q (w 0x185c4e780f5059a 0xc74052406182ba 0x18e39180df02fa 0x1862f0818500c1) (w 0x212c02c84ef00b9 0x61c2b4837d005a 0x12a40a485850b12 0x16c0ef80610296)))) (q (q (q (w 0x7dc0fd863d020a 0x45c2af83f50096 0x19b40f886470606 0x15dc031867513c6) (w 0xb60fa86710cde 0x48c2c284a900c1 0x6cc0db86d5032a 0x18c33a802d0096)) (q (w 0xb633786710aee 0x6bc26585391095 0x191c0a6805b09f6 0x18f43cb860513a6) (w 0x45c1fa804b03f6 0x19d44f1866d0606 0x19c4337857700c6 0xb40de81f5039e))) (q (q (w 0x28a407b812e80b3 0xca202dc3990132 0x22c36c82f104c2 0x148409181af0c0a) (w 0x6cc0df81b70322 0xc0c02d8059039e 0x19d44f1866d022e 0x19bc338802d00c6)) (q (w 0x15dc177856313ae 0xb633386650102 0x72202cc4b90515 0x17140a286cb144e) (w 0xa2c175894080b7 0x171424881170536 0x186513875a80bb 0x1b2c02d8a270539))))) (q (q (q (q (w 0x199c2b189d70b8a 0x18f406480be80b7 0x27c09d86470426 0x18e1fa85c50146) (w 0x9d402e837d004d 0x1e5c0c7864703e6 0x18c332804b0c7a 0x19941fa805b0cea)) (q (w 0xb433389d70cde 0x1b32013c56305de 0x207a016c237024a 0xf4a007c015001e) (w 0x1d5c4b1894b011e 0x3c07c8a3d005a 0x132c4f2401588de 0x18e16788b280b7))) (q (q (w 0x1dd2035c56313d5 0x1b61fa835d0c46 0x1d4a039c38b0bb9 0x109c14583f90422) (w 0x1b2c2de823d002e 0x210a040c55f0586 0x1d12041c423120a 0x186c2ee81af024a)) (q (w 0x18c41986f90116 0xb0c4bf8a3d1062 0x45c33588eb0eb2 0x2842044c66b01f2) (w 0x80442c8a3d1062 0x19b4211866b12fe 0x19bc33a80f90112 0x20c401440898cd6)))) (q (q (q (w 0x3e4148897f108a 0xa61c6866f04b2 0x1e442c4856f0105 0xe3401488470946) (w 0xa6335866f0112 0xa4338808105f9 0x260c03580270cd6 0x1600280268053)) (q (w 0x41413f83a70385 0xd7417d80570c46 0x80c29e81108107 0x226181843f087a) (w 0x4840c140a38942 0x133c16889af09fa 0x185c153861a814b 0x3540d740a993f6))) (q (q (w 0x2a410a81cf051a 0x10c02285dd014a 0x20cc37c80c50116 0x20c31e80c90182) (w 0x125c214867504b2 0x273a022c303022e 0xc144248953052a 0xe6419585190612)) (q (w 0x1b204cc099114a 0x702036c37d0646 0x1344036858902a2 0x128c211894f014e) (w 0x26432380450cda 0x13dc00286750cde 0xd741fa855f00d6 0x12022c0270052)))))) (q (q (q (q (q (w 0x1603580270102 0xedc1d381190515 0xfd42e288f106ba 0x1b4442864680db) (w 0x19c42e2815f01e2 0x260c0148027008a 0xa427b85e88053 0x20417e866a808b)) (q (w 0x1ac01380450bd2 0x13540d740458052 0xf240ab89191216 0x6344cd881301aa) (w 0xd742af81170606 0x1714478806d05f2 0x1419685e907ea 0x118c0358027008a))) (q (q (w 0x16333882f0052 0x186a013c1cf0145 0xa6081806300e6 0x64c0d982c11479) (w 0x1ce07f82d6808b 0x116c22f825102fd 0x1dac3df4037806e 0x45414581490632)) (q (w 0x109424587690a96 0x20623e812b025a 0x202418d803b0015 0xde412481e1100e) (w 0x19744d3403b86ba 0xfd447d853502e2 0xea04cc6490b8a 0x23e4040403b8916)))) (q (q (q (w 0x206245855d084a 0x13ec01b82c90185 0x1cb425082a909f2 0x23f447c84cb075a) (w 0xb0c245855d0ac6 0xde040805703d2 0x109408b83030f25 0x5c069828a8147)) (q (w 0x19aa00bc6cb0b7a 0x4b409f40a585a6 0x13140ac80b90226 0x1cb41fc8205019e) (w 0xba417983ad0516 0x7a416185730916 0x42405740a780ae 0x80c32f84330456))) (q (q (w 0x14f421080a704f6 0x122c2b18057006e 0x29404082c30492 0xde03581e9000a) (w 0xdfc41986f90051 0x18f408182df12fe 0x184c4758647006e 0x29404086710cda)) (q (w 0xa633a866b000a 0x181a01bc47f0145 0x10c44e481dd0be2 0x10ac2c480ad0ade) (w 0x211c3b684a30f22 0x23ac01b866d0c26 0x1ac002838d0ce2 0x19d2014c66b0052))))) (q (q (q (q (w 0x9142ae84df002e 0x1401484f700d6 0x18200bc9830cd6 0x15742df82c30dd2) (w 0x5c33a802987ea 0x17e201bc00500d6 0x43c2f78091026e 0x64451840138026)) (q (w 0x89c00d81af027e 0xa8c263815902c2 0xc0c21e84410042 0x14212847f022e) (w 0x1fec09a80128037 0x57412188730bce 0x10040e3866d0ef6 0xec332803b0da6))) (q (q (w 0xec01480370036 0x260c00b806b000a 0x121404c89828027 0x1600b80050026) (w 0x62fa80010bb9 0x1be4062808f0f35 0x3e451e86e3036a 0x1433340138326)) (q (w 0x5e1518938800b 0x2da00dc1730291 0x2102010c30303ca 0x5542c14029871e) (w 0xac414540378b0e 0xee26f85c50c92 0x7d4022805b0b71 0x15cc2af86e302ce)))) (q (q (q (w 0xb6c2bb800f0cde 0x3e33586650ce2 0x3c1e680f90e1d 0x132c14c400f8cd6) (w 0x7d433185b910be 0xf341b685730afe 0x20ac3998002808b 0x258c060804510be)) (q (w 0x1e041b682db0afe 0x1d5c06280470092 0x142af8321008b 0x19942b185d5001e) (w 0x3e42bb866b0ce2 0x14c005405b8cd6 0x5433a404f809e 0x19ac338866f001e))) (q (q (w 0x65c224400f8cca 0x2054162899300f2 0x228c131861b0182 0xe4c32383390406) (w 0xbd43ad86751296 0xdb41be80c5001e 0x157c3ab8781079a 0xb6c337805b000a)) (q (w 0x15dc33586650ce2 0xd2a007c66b01f2 0x157c493887502f2 0x9e200ac3590626) (w 0x5dc394800b00a2 0xdbc1ff84050e6e 0xa2c10c83590626 0x191c08f874e80a3))))))) (q (q (q (q (q (q (w 0x14433a866b0f9e 0x542ea82250516 0x158c0078359086e 0x1f1c4d8400f800a) (w 0x562af83bb0d96 0x14608b8491027d 0x23c18880cd00f5 0x74433788c70e4a)) (q (w 0x15a44ad87db0356 0x7d40b5884b0a4e 0x26c0c986e30f0a 0x15dc33a822d0556) (w 0x157c29182bf0272 0x3c1ab831305c6 0x14e3328671000a 0x44104856d0f29))) (q (q (w 0x21ec03b819b022e 0x19d448484d30172 0xc84131826505aa 0xcd41be83470406) (w 0x15dc17a831306ae 0x14c05a86710cca 0x148c11682bf0272 0x236c1ab82e30e1a)) (q (w 0x14189855f001e 0x258c4a5875c80a7 0x3e404d808f04e6 0x3a02dc02d147a) (w 0x3e02980050012 0x1419080f90089 0x157c33286710cd6 0x14035800f109e)))) (q (q (q (w 0x17d449982c4808b 0xa4062889d0c36 0x19d407c806304e6 0x11433286710cd6) (w 0x14007884f088e 0x1c343f282e48053 0x11617a831306ae 0xbfc0cd86250015)) (q (w 0x197422082230af2 0x1b4c14b8117084a 0xbd4022802908c6 0x157c007884f00d6) (w 0x19d2007c0050626 0x54332866f00b6 0xa63358005001e 0xab4394873b1111))) (q (q (w 0x11621b8359053e 0x24c0d18849118d 0x19bc0c9874b0142 0x19ac32381d90726) (w 0xd641a580450cea 0x54189855f0052 0x4a014c005001e 0x4e014866b088e)) (q (w 0x1400780150ce9 0x54c12e86fa8053 0x48426e80510cda 0x18b4415899303f6) (w 0x10c30d85fb0bba 0x9cc4a58963031e 0x28f431e86f9018a 0x1994016804b01f2))))) (q (q (q (q (w 0x3c27b859d0cde 0x21b2014c0290026 0x114136819b0e4e 0xd2c2138729016a) (w 0xd64003836f007a 0xbd400a83130abe 0xf4014866a807b 0xa6002800f0026)) (q (w 0x186c0cb85f5024d 0x22744b1894b0006 0x1be41398a3d0cca 0x22744d4400381f2) (w 0xc3328733011a 0x3e451e82730df2 0x19d422383210007 0x4c014884f002a))) (q (q (w 0x4e3358005001e 0x1c19640159042 0x14009800f002a 0x1174095801a802b) (w 0x1ffc00dc9bb084a 0x157c002831305ea 0x54427806b0053 0x4e002800f0026)) (q (w 0x9bc24884d30815 0x16bc1d9857b0806 0xb8c02f84e50f86 0xd5c46d80090626) (w 0x560dd85c50abe 0x4f4114801d00dd 0xd1c083805d04de 0x542bd80b50806)))) (q (q (q (w 0x13943e185af0766 0x17c0a788d9050a 0x1fd40dd82e3047e 0x241ab870d0a46) (w 0x157c00780130b8a 0x602007c0050626 0x3e43ab4013913a 0x19ac00ec671002b)) (q (w 0xa2c1fa83cd0776 0x1400783fb07f2 0x227445b403d8cea 0x71413989630182) (w 0xa341fa866b01f2 0x3c1fd83f90516 0xf3400e4043807a 0x17c4397401d801e))) (q (q (w 0x186c19c84230df2 0xdf4323866d0006 0x1ed44b18273080e 0x96414683cd0642) (w 0x10c00e8143007a 0x3c1fd83f90516 0x19ea001c0f9000a 0xfe414581430052)) (q (w 0xc002800f07f6 0x19ac021801d04b2 0xe332800f07ea 0xf34203837d0f75) (w 0xfe4145821906b2 0xc002800f07f6 0x3c1fa866b01f2 0x3e26685a68007)))))) (q (q (q (q (q (w 0x1b9406383f900b1 0x130c0f6401d8d96 0x4c42dd88750312 0x156c01886e5018e) (w 0x1742014c01d0a86 0x127c3c3821910ea 0xf0443a403d8ab6 0x7ac2b980c70b76)) (q (w 0xd6c18985730b76 0x17344a4809c8087 0x3bc11c4051934e 0x6e41fa8415056e) (w 0x14e1af80310b86 0x14c20a895d00a1 0x1461af85c307ea 0x93c01282710515))) (q (q (w 0xe3433a40258b96 0x16633380538cd6 0x19da00ac0150cc9 0x10c3d7401d803a) (w 0xdf400e86770052 0x16408f8880803b 0x19ac487801d06fa 0xa0c1d080c0803b)) (q (w 0x7600e86728053 0x10e1f783f3033d 0x19cc1be80510721 0x1463c0801d803a) (w 0xd5c1d880430049 0xbe01789f48087 0x199407c80510ce1 0x1664f5825300a3)))) (q (q (q (w 0x19ba02dc4950efd 0x134c134405d8062 0x19ac46d8a19092a 0x1441c889eb0a8e) (w 0x2864335405f80b2 0x19b2030c4950a8a 0xe4403086670f52 0x1644f5801d00be)) (q (w 0x263a00ec66500a2 0xf4198405180ae 0x191c022873707be 0xc4c2a386750fa6) (w 0xe4438389b3086e 0x27ac00e8361093e 0x127c4d988c90326 0x764f5801d0722))) (q (q (w 0x126c01ec8830f5d 0x19ac033889e808b 0xe442e080450fee 0x27ac018833d0936) (w 0x126401e4045803a 0x27ac00e80450722 0x63c1528050807b 0x41c01a857100ae)) (q (w 0xfd40af880b0b66 0x17042ad806d05f2 0x14ac41c85270932 0x19aa01ac361121a) (w 0x1141c88035007a 0xa200ec9eb003a 0xdc2014c0f912da 0x19da01ac3e30196))))) (q (q (q (q (w 0x155c413403d835a 0x11b411985730b76 0x14600e8668808b 0x14b4298883b0441) (w 0xefa02cc5430f0e 0x1994015805b0aae 0x199c1b2801d0dee 0x100433a8051126e)) (q (w 0xae3a486730176 0xec402cc49f00b1 0x19a437f83690cce 0x19cc33a85c9003a) (w 0x191c3a4802b0176 0xc401e866a8057 0x11433a403d8cd2 0x19a402e803d0cca))) (q (q (w 0x19da01ec01d0ce6 0x19ac33a8707001e 0xf424f836700ba 0x19a449b86670ce6) (w 0x4fa007c671003a 0xf624a84c1030e 0xa04483853b0ebd 0x1161b38547043a)) (q (w 0x17e0ba80e30ac9 0xc0421c804f0079 0x3ec20f83c111fe 0x4a4296853107d6) (w 0xcec4cf805b01c6 0x17241dc805900be 0x2f440d83651276 0x3c33986750056)))) (q (q (q (w 0x7433489370cce 0x541ec8050801f 0x28ac1238736802b 0xfc16c804504fa) (w 0xd9c24f8031043a 0x8ec04b8028807b 0xf433684a3111a 0x1742bf801d002a)) (q (w 0x144339802b001e 0x288200ac6710cd6 0x56c20a863d0592 0x8cc32c86770b86) (w 0x19a433786650cfa 0x19cc1b28031003a 0xa601580150766 0xf2c3848a190ced))) (q (q (w 0x14402e83650a8e 0xf343328673002a 0x1f7c31e40298052 0x8cc33b85c302b6) (w 0xa423286650cb2 0xecc339836500ba 0xa6028802b002a 0xd942a3849f010d)) (q (w 0x19c433980150052 0x19ac4ef8666802b 0x1f82014c051002a 0xf62b5839507c2) (w 0x1b1c2c184a707c1 0x6c40e881d7007a 0x199a01ec56b0e96 0x272c02e4015802a)))))))) (q (q (q (q (q (q (q (w 0x199400a80510ce6 0xf40208676807f 0xc4337800f0056 0xa401f8669013e) (w 0x19c400a801d0ce6 0x2ac3c5894c801f 0x8cc2cd401587ae 0x144018866b0cde)) (q (w 0x155c2ff401d8ce6 0x7433286670cee 0x760078673121e 0x19ac33780150ced) (w 0x19cc018801d0b82 0x21a00ac051001e 0x54333854706ca 0x56339800f0936))) (q (q (w 0xc1c37f8053064d 0x54028801d813e 0x272c03486648053 0x191c37886770aae) (w 0x1bfc007849b08aa 0x19bc028809f126e 0xa400a86730062 0xa42e6801c8053)) (q (w 0x1440078673002a 0x3430a400f80d6 0xf54147400d8482 0x8bc1668266802b) (w 0x11dc107825f073a 0x19dc0018668803b 0x3e445c80c48053 0xb82015c59b07b2)))) (q (q (q (w 0xec401240318922 0xb2c30c402586ae 0xf639985ed07a2 0xd2c13f831b05b1) (w 0xd741bc895f01ba 0xfe124848b0ac2 0x10633f80090d0d 0x2172022c0050d19)) (q (w 0x19a2028c2950956 0x22f201fc66f007e 0x127400388230992 0x20c10d895680a7) (w 0x15e1ae849d00ae 0xbac1fb817111f5 0x1c0201dc5c50076 0x40401e405982da))) (q (q (w 0xa5c3eb801a807b 0x3c3d5855d0606 0x125c12582ae8037 0x3c10e805506b2) (w 0x17f401e814080ab 0x133408681f913ca 0x154332403d85b6 0x5ec2c582fe80ab)) (q (w 0xdd4335405b8336 0x134014804300bb 0x16e007805a8087 0x1c402d86250239) (w 0x118c4b08561084a 0x16e0078313022e 0x2341ed80b10019 0xf42f68757012a))))) (q (q (q (q (w 0x191c3d9807311d2 0x19c42e982db0046 0x100402685630642 0x16c0018429001e) (w 0x1d43f18670801b 0x19d4021800d0cd6 0x19d4026802900aa 0x1de2006c675069a)) (q (w 0x343394023801e 0x8c339400d8046 0x3c08b8a0a807b 0xd8c4af81ee8087) (w 0x3c10e84971152 0x1c400b844080ab 0x342bf830308fe 0xd200bc00f022e))) (q (q (w 0xa201ac30d0712 0x1c332405b80ba 0x5202fc671000f 0x79c3fe845702de) (w 0x2084337823311ea 0x7f433b86710036 0x16c02f86c904b2 0xef426340158cd6)) (q (w 0x15fc059802107ce 0x6e007853d001a 0x191c0ce808d00f9 0x19bc3f6801b0f66) (w 0x159c51d81cb0bd2 0x10a4332870b043a 0x3c00684f7022e 0x19ac00a805b0056)))) (q (q (q (w 0x1c0208690802b 0xa4c0d0401b8642 0x12c1f683e50896 0x208436282c70bb2) (w 0xa4334808500ea 0x96420083210852 0x6e00680150036 0x1e00380550cfd)) (q (w 0x8620180390291 0x2cc06080d90c8d 0x840cc82090116 0x27440e7817b0016) (w 0x1f7425081f50ee2 0x19bc0388297034e 0x124408b800d0566 0x85c337400b801e))) (q (q (w 0x19dc01d85c51042 0x1c12c84910016 0x1e00a801b0ce2 0x19a2005c4450019) (w 0xa4005801b80ea 0x28141ce80368017 0x256c0b7830d099e 0x79c4c68457127e)) (q (w 0x18f2010c4770466 0x564096813f009e 0x80c263811d05ba 0x5c13b82a302f6) (w 0x15fc212847f00e2 0x3c27b8117001a 0xc84010866e802f 0xc3400885da8073)))))) (q (q (q (q (q (w 0x23d44c6893f12b6 0xe433784770466 0x2c3328477002e 0x54200800700aa) (w 0x19cc00683210852 0x1b540768340800f 0x8c003400b8a32 0x1bb40138770800f)) (q (w 0x1c333400d801e 0x141ba86768023 0x1dbc0444015800e 0x19ca00bc1cf001e) (w 0x2ca00ac023002a 0x3c0ee4027801e 0xee007810e8073 0xbd2020c00f0571))) (q (q (w 0x3c18f404f801e 0x16e007824c80ab 0x10ba02fc00f07f9 0x3c00f4061801e) (w 0x3e0078116803f 0x7a00ac0150cd5 0x10c0188a2705d6 0x7e248800f0b96)) (q (w 0x15c10a80c90df1 0x1e5c2908647132a 0x15ac12c84290366 0x199c415801f0cea) (w 0xc619e8029000e 0x135c01881250bb1 0xa400f86750e2e 0xa433781ff067a)))) (q (q (q (w 0x98a018c33d057a 0x82c225803704ae 0xf942ec802d00ca 0x111c33288210096) (w 0x135c415856b0b4a 0xb60ff80110e2e 0x5e1c280170c2d 0x7c018802d0ce9)) (q (w 0x1642ec402d802a 0x15ac2d28717056a 0xe5401681ff0063 0x3c2b58017001a) (w 0x7c33a80110922 0x19cc19e8029002a 0x275a006c0150542 0x19c400680070046))) (q (q (w 0x3e01186b2801b 0x3633787e30019 0x158416387cb0bb1 0x36006842508fe) (w 0x34417800700fd 0x342ce81e28023 0x360118011000e 0x19da008c0450d11)) (q (w 0x19cc0068007000a 0x229c30d40078046 0x11c42338030801b 0x147c4568725095a) (w 0xf941f681b3032a 0x7fc2d1816d1052 0x13433a40158bb2 0xbc47840178ce6))))) (q (q (q (q (w 0x172c1ae82f9093a 0x19b200fc007004a 0x1044f84025800e 0x1c9423380508053) (w 0xf3400f8674805b 0x199a00fc05d1052 0x7c00a805d0012 0x80c0304009804a)) (q (w 0x22c2f183470be6 0x30437c882b0a3e 0x1741ab81ff11ae 0x1543fa80f1113a) (w 0x7e02e89b50cce 0xfb41f2839f0ecd 0x20a43cb851f0a42 0xbe02e840111ae))) (q (q (w 0x240128665003e 0x12b401684ba8013 0xf940b6851f032a 0x1b142ec88d707da) (w 0x7e2b58025058e 0xb6333805b0c8d 0x2200dc01b0ccd 0xfc3324009803e)) (q (w 0x174004846708ea 0x263388669004a 0x19ca00fc0230d25 0x7c02e80290012) (w 0x24007401f8012 0x1f8c004c6c9003e 0x6c0178664801f 0x940048471007e)))) (q (q (q (w 0x8c339800f00ba 0x74c00a802c801f 0x3c004805d0cda 0x1b24334803d000e) (w 0xb6409988e28013 0x3ac1d986970e3e 0x3e1b1804f004e 0xf344a680e70689)) (q (w 0x19da00ac4850066 0xc00c401b8012 0xc0088669002e 0x6633980090036) (w 0x6c001802b0cd1 0x273200cc0190ce6 0x103c145805f05b2 0x127411a83f707e2))) (q (q (w 0x19942e2836300a6 0x13400c86710cd6 0x4400d80030cd2 0x54337401f8012) (w 0x1c12c87ff042e 0x19a433586710b8a 0x6400f801b0006 0x20f433740158ce6)) (q (w 0x3c199848b0406 0xd8c33680270766 0xec40c400f800e 0x175c0ed80db0bde) (w 0x22c04689e9085a 0x128c06080c50df2 0x13dc309866d01e6 0x191c003866506c6))))))) (q (q (q (w 0x5c33284a3001e 0x4433586690cda 0x6c00180150032 0xe2007c009000e) (w 0x81c4338135037e 0x41f486070c36 0x11dc02480470cb6 0x1e42000c8f70946)) (q (w 0x4062801d0016 0x19b406b802111ee 0x600380030cd2 0x8cc453820d067d) (w 0x87c47a883d0476 0x2e25184770846 0x49c1f4851f0019 0x23416285f70cb6))) (q (q (w 0x176c44e80130df2 0x11dc07988ef006a 0x19a400086470016 0x5c003866d0006) (w 0xc00c80110cd2 0x2400a800f0036 0x1433940018ce6 0x8c00d80010642)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h32 h44 h58 h59 h64 h79 h92 h96 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u84 := (R (R (R Z4019 u20 20) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2435,Z3545⟩,⟨(R u65 Z440 65),Z1870,Z2678,Z4114⟩,⟨Z792,Z2060,Z2888,Z792⟩,⟨Z1180,Z2332,Z3178,Z1180⟩⟩,⟨⟨(R u65 Z70 65),Z1754,Z2488,Z3670⟩,⟨Z476,(R u101 Z1936 101),Z2753,Z4140⟩,⟨Z936,Z2117,(R u57 Z2928 57),Z936⟩,⟨Z1288,Z2354,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1288⟩⟩,⟨⟨Z139,(R Z1791 u33 33),Z2591,Z3909⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44) u140 140),(R u101 Z1997 101),Z2797,(R (R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44) u140 140)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R u121 Z2945 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u21 Z1456 21),Z2375,Z3295,(R u21 Z1456 21)⟩⟩,⟨⟨Z332,Z1831,Z2645,Z4046⟩,⟨Z702,Z2034,Z2838,Z702⟩,⟨(R u85 Z1111 85),Z2257,(R u121 Z3039 121),(R u85 Z1111 85)⟩,⟨Z1533,Z2394,Z3323,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1726,(R (R Z2459 u64 64) u176 176),Z3613⟩,⟨(R u65 Z450 65),(R u101 Z1895 101),(R u84 Z2682 84),Z4121⟩,⟨Z883,(R u57 Z2070 57),Z2901,Z883⟩,⟨(R u84 Z1215 84),Z2339,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u84 Z1215 84)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1761 u97 97),Z2541,Z3756⟩,⟨Z491,(R u101 Z1941 101),Z2768,Z4146⟩,⟨(R u84 Z968 84),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2932 121),(R u84 Z968 84)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2361,Z3239,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z156 12),Z1799,Z2610,Z3949⟩,⟨Z618,Z2011,(R Z2804 u117 117),Z618⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2215,(R u121 Z2976 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1482 85),Z2380,Z3302,(R u85 Z1482 85)⟩⟩,⟨⟨Z389,(R (R Z1844 u44 44) u164 164),Z2650,(R (R Z4069 u32 32) u96 96)⟩,⟨Z719,Z2044,Z2842,Z719⟩,⟨(R u21 Z1133 21),Z2266,Z3105,(R u21 Z1133 21)⟩,⟨Z1545,(R u15 Z2400 15),Z3352,Z1545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1730,Z2467,Z3644⟩,⟨(R u12 Z463 12),(R u37 Z1907 37),(R u84 Z2686 84),Z4129⟩,⟨(R (R Z906 u17 17) u20 20),(R u57 Z2083 57),Z2909,(R (R Z906 u17 17) u20 20)⟩,⟨Z1235,Z2344,Z3205,Z1235⟩⟩,⟨⟨(R u65 Z117 65),Z1771,(R (R Z2563 u58 58) u178 178),Z3823⟩,⟨Z503,(R u37 Z1961 37),(R Z2777 u53 53),Z4153⟩,⟨(R u92 (R u84 Z1023 84) 92),Z2164,(R u121 Z2937 121),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2367,Z3259,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u84 Z177 84),Z1811,(R (R Z2618 u59 59) u179 179),Z3957⟩,⟨Z654,Z2021,Z2813,Z654⟩,⟨(R u21 Z1081 21),Z2220,(R u121 Z2980 121),(R u21 Z1081 21)⟩,⟨Z1507,Z2385,(R Z3314 u96 96),Z1507⟩⟩,⟨⟨Z403,Z1849,Z2658,(R (R Z4075 u32 32) u96 96)⟩,⟨Z777,Z2049,(R Z2854 u117 117),Z777⟩,⟨(R u85 Z1156 85),(R Z2299 u173 173),(R u57 Z3118 57),(R u85 Z1156 85)⟩,⟨(R Z1550 u96 96),Z2411,Z3491,(R Z1550 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1749,Z2484,Z3663⟩,⟨(R u12 Z472 12),(R u37 Z1913 37),Z2690,Z4133⟩,⟨(R u84 Z925 84),(R u121 Z2102 121),(R u57 Z2924 57),(R u84 Z925 84)⟩,⟨(R u121 Z1268 121),Z2348,Z3209,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z127 65),Z1782,Z2586,Z3868⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u101 Z1986 101),Z2793,Z4165⟩,⟨(R u92 (R u84 Z1030 84) 92),Z2168,(R u121 Z2941 121),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z2371,Z3263,(R u92 (R u84 Z1435 84) 92)⟩⟩,⟨⟨Z287,Z1818,Z2641,Z4038⟩,⟨Z687,Z2026,Z2824,Z687⟩,⟨(R u85 Z1106 85),Z2251,(R u121 Z3027 121),(R u85 Z1106 85)⟩,⟨Z1519,(R u15 Z2389 15),Z3318,Z1519⟩⟩,⟨⟨(R u1 Z415 1),Z1866,Z2674,Z4104⟩,⟨(R u15 (R u12 Z784 12) 15),Z2054,(R (R Z2880 u64 64) u184 184),(R u15 (R u12 Z784 12) 15)⟩,⟨(R u85 Z1168 85),(R u101 Z2320 101),(R u121 Z3143 121),(R u85 Z1168 85)⟩,⟨(R u27 Z1566 27),Z2420,Z3517,(R u27 Z1566 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1712,Z2439,Z3546⟩,⟨(R u65 Z443 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2679,Z4115⟩,⟨(R u12 Z795 12),Z2061,Z2893,(R u12 Z795 12)⟩,⟨Z1182,Z2333,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1182⟩⟩,⟨⟨(R u65 Z71 65),Z1755,(R u57 Z2490 57),Z3689⟩,⟨Z478,(R u101 Z1937 101),Z2764,Z4141⟩,⟨(R u27 Z954 27),Z2135,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u27 Z954 27)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2356,(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z141,Z1796,Z2592,Z3916⟩,⟨(R (R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44) u140 140),(R u101 Z1998 101),Z2799,(R (R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R u121 Z2973 121),(R u85 Z1060 85)⟩,⟨(R u21 Z1462 21),Z2377,Z3296,(R u21 Z1462 21)⟩⟩,⟨⟨Z333,(R (R Z1839 u44 44) u164 164),Z2647,Z4047⟩,⟨Z709,Z2035,Z2839,Z709⟩,⟨(R u85 Z1112 85),Z2260,Z3052,(R u85 Z1112 85)⟩,⟨Z1536,(R u15 Z2395 15),Z3325,Z1536⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1727,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩,⟨Z459,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u84 Z2683 84),Z4122⟩,⟨Z901,(R u57 Z2074 57),Z2906,Z901⟩,⟨(R u84 Z1220 84),Z2340,Z3193,(R u84 Z1220 84)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1763 u97 97),Z2551,Z3810⟩,⟨Z492,Z1958,Z2770,Z4147⟩,⟨(R u84 Z969 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2933 121),(R u84 Z969 84)⟩,⟨(R u92 Z1317 92),Z2362,Z3242,(R u92 Z1317 92)⟩⟩,⟨⟨(R u12 Z159 12),Z1800,Z2613,Z3951⟩,⟨(R u15 Z622 15),Z2016,Z2806,(R u15 Z622 15)⟩,⟨Z1076,Z2217,(R u121 Z2977 121),Z1076⟩,⟨(R u85 Z1490 85),Z2381,Z3304,(R u85 Z1490 85)⟩⟩,⟨⟨Z400,Z1845,Z2652,(R (R Z4070 u32 32) u96 96)⟩,⟨Z723,Z2045,Z2849,Z723⟩,⟨(R u21 Z1140 21),(R Z2272 u76 76),(R u57 Z3106 57),(R u21 Z1140 21)⟩,⟨Z1546,(R u15 Z2401 15),Z3359,Z1546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1732,Z2478,Z3649⟩,⟨Z465,(R u37 Z1908 37),Z2687,Z4130⟩,⟨(R u84 Z920 84),(R u121 Z2093 121),Z2910,(R u84 Z920 84)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2345,Z3206,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u65 Z118 65),Z1773,(R (R Z2565 u58 58) u178 178),Z3825⟩,⟨Z504,(R u37 Z1969 37),Z2790,Z4162⟩,⟨(R u92 (R u84 Z1026 84) 92),Z2165,(R u121 Z2938 121),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),Z2368,Z3260,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u84 Z179 84),(R Z1813 u97 97),(R (R Z2619 u59 59) u179 179),Z3958⟩,⟨(R (R Z665 u69 69) u79 79),Z2022,Z2814,(R (R Z665 u69 69) u79 79)⟩,⟨(R u21 Z1083 21),Z2221,(R u121 Z2981 121),(R u21 Z1083 21)⟩,⟨Z1510,(R u15 Z2386 15),(R Z3315 u96 96),Z1510⟩⟩,⟨⟨Z404,Z1851,Z2659,(R (R Z4076 u32 32) u96 96)⟩,⟨(R u15 (R u12 Z778 12) 15),Z2050,(R Z2855 u117 117),(R u15 (R u12 Z778 12) 15)⟩,⟨(R u85 Z1157 85),(R u101 Z2304 101),(R u121 Z3132 121),(R u85 Z1157 85)⟩,⟨(R Z1552 u96 96),Z2413,Z3495,(R Z1552 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1750,Z2485,Z3665⟩,⟨(R u12 Z473 12),(R u101 Z1932 101),(R u84 Z2691 84),Z4137⟩,⟨Z927,(R u121 Z2106 121),(R u57 Z2925 57),Z927⟩,⟨(R u121 Z1271 121),Z2349,Z3210,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1785,Z2588,Z3896⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R u101 Z1987 101),Z2794,Z4166⟩,⟨(R u92 (R u84 Z1032 84) 92),Z2169,(R u121 Z2942 121),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),Z2372,Z3291,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96)⟩⟩,⟨⟨Z288,Z1819,Z2642,Z4039⟩,⟨Z690,Z2028,(R Z2829 u53 53),Z690⟩,⟨(R u85 Z1107 85),Z2252,(R u121 Z3028 121),(R u85 Z1107 85)⟩,⟨Z1520,Z2390,Z3319,Z1520⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z1867,Z2675,Z4106⟩,⟨(R u15 Z786 15),Z2055,(R (R Z2881 u64 64) u184 184),(R u15 Z786 15)⟩,⟨(R u85 Z1169 85),Z2325,(R u121 Z3144 121),(R u85 Z1169 85)⟩,⟨(R u27 (R u15 Z1570 15) 27),Z2425,Z3519,(R u27 (R u15 Z1570 15) 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1723,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3598⟩,⟨(R u65 Z446 65),(R u101 Z1889 101),(R u84 Z2680 84),Z4116⟩,⟨Z818,Z2064,Z2897,Z818⟩,⟨(R (R Z1203 u20 20) u32 32),Z2335,(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨Z87,Z1758,(R u121 Z2516 121),Z3742⟩,⟨Z479,(R u101 Z1938 101),Z2765,Z4144⟩,⟨(R u27 Z956 27),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2930 121),(R u27 Z956 27)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2358,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z146 12),Z1797,Z2593,Z3944⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44) u140 140),(R u101 Z2000 101),(R Z2802 u117 117),(R (R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1062 85),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R u121 Z2974 121),(R u85 Z1062 85)⟩,⟨(R u85 Z1475 85),Z2378,Z3298,(R u85 Z1475 85)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R (R Z1842 u44 44) u164 164),Z2648,(R (R Z4067 u32 32) u96 96)⟩,⟨Z714,Z2042,Z2840,Z714⟩,⟨(R u21 Z1130 21),Z2261,(R u92 Z3088 92),(R u21 Z1130 21)⟩,⟨Z1543,(R u15 Z2398 15),Z3327,Z1543⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1728,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u12 Z460 12),Z1905,Z2684,Z4123⟩,⟨Z903,(R u57 Z2076 57),Z2907,Z903⟩,⟨(R u84 Z1221 84),Z2341,Z3200,(R u84 Z1221 84)⟩⟩,⟨⟨(R u65 Z115 65),Z1765,Z2560,Z3820⟩,⟨Z495,(R u37 Z1959 37),Z2771,Z4150⟩,⟨(R u84 Z972 84),Z2152,(R u121 Z2935 121),(R u84 Z972 84)⟩,⟨(R u92 Z1328 92),Z2365,Z3245,(R u92 Z1328 92)⟩⟩,⟨⟨(R Z164 u20 20),Z1801,(R (R Z2615 u59 59) u179 179),Z3952⟩,⟨(R u15 Z631 15),Z2017,Z2811,(R u15 Z631 15)⟩,⟨(R u21 Z1078 21),Z2218,(R u121 Z2978 121),(R u21 Z1078 21)⟩,⟨Z1496,Z2382,Z3307,Z1496⟩⟩,⟨⟨Z401,Z1846,Z2653,(R (R Z4071 u32 32) u96 96)⟩,⟨(R u15 Z734 15),Z2046,Z2850,(R u15 Z734 15)⟩,⟨(R u21 Z1142 21),(R u37 Z2278 37),(R u57 Z3111 57),(R u21 Z1142 21)⟩,⟨(R Z1547 u96 96),(R u15 Z2402 15),Z3417,(R Z1547 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1735 u33 33),Z2482,Z3651⟩,⟨(R u12 Z470 12),(R u37 Z1910 37),(R u84 Z2688 84),Z4131⟩,⟨(R u84 Z922 84),(R u121 Z2096 121),Z2911,(R u84 Z922 84)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2346,Z3207,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z125 65),Z1774,(R (R Z2567 u58 58) u178 178),Z3854⟩,⟨Z505,(R u37 Z1972 37),Z2791,Z4163⟩,⟨(R u84 Z1027 84),Z2166,(R u121 Z2939 121),(R u84 Z1027 84)⟩,⟨(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),Z2369,Z3261,(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u84 Z183 84),(R Z1814 u97 97),Z2630,Z3960⟩,⟨(R (R Z670 u69 69) u79 79),Z2023,Z2815,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1085 21),Z2222,(R u121 Z2982 121),(R u21 Z1085 21)⟩,⟨Z1517,Z2387,(R Z3316 u96 96),Z1517⟩⟩,⟨⟨Z405,Z1855,Z2661,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u15 Z781 15),Z2051,(R Z2856 u117 117),(R u15 Z781 15)⟩,⟨(R u85 Z1159 85),(R u101 Z2310 101),(R u121 Z3137 121),(R u85 Z1159 85)⟩,⟨Z1553,Z2414,Z3501,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1752,Z2486,Z3666⟩,⟨(R u12 Z474 12),(R u101 Z1933 101),(R u84 Z2692 84),Z4138⟩,⟨Z929,(R u121 Z2109 121),(R u57 Z2926 57),Z929⟩,⟨(R u121 Z1280 121),Z2351,Z3211,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1787 u33 33),Z2589,(R (R Z3903 u32 32) u96 96)⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R u101 Z1995 101),Z2795,Z4167⟩,⟨(R u92 (R u84 Z1035 84) 92),Z2170,(R u121 Z2943 121),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u21 Z1449 21),Z2373,Z3292,(R u21 Z1449 21)⟩⟩,⟨⟨Z291,Z1822,Z2643,Z4040⟩,⟨Z698,Z2030,(R Z2830 u53 53),Z698⟩,⟨(R u85 Z1108 85),Z2254,(R u121 Z3036 121),(R u85 Z1108 85)⟩,⟨(R Z1521 u32 32),(R u15 Z2391 15),Z3321,(R Z1521 u32 32)⟩⟩,⟨⟨(R u65 Z434 65),Z1868,Z2676,Z4107⟩,⟨(R u12 Z788 12),Z2056,(R (R Z2884 u64 64) u184 184),(R u12 Z788 12)⟩,⟨(R u85 Z1170 85),Z2329,(R u121 Z3150 121),(R u85 Z1170 85)⟩,⟨(R u27 Z1571 27),(R Z2430 u79 79),Z3524,(R u27 Z1571 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1724,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3601⟩,⟨(R u65 Z449 65),(R u101 Z1891 101),Z2681,Z4120⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u57 Z2067 57),Z2899,(R (R (R Z824 u76 76) u79 79) u96 96)⟩,⟨(R u84 Z1214 84),Z2336,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u84 Z1214 84)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1760 u97 97),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3746⟩,⟨Z484,(R u101 Z1939 101),Z2767,Z4145⟩,⟨(R (R Z959 u17 17) u20 20),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2931 121),(R (R Z959 u17 17) u20 20)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2359,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z150 12),Z1798,Z2594,(R (R Z3946 u32 32) u96 96)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2009,(R Z2803 u117 117),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1066 85),Z2201,(R u121 Z2975 121),(R u85 Z1066 85)⟩,⟨(R u85 Z1481 85),Z2379,Z3301,(R u85 Z1481 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z1843 u44 44) u164 164),Z2649,(R (R Z4068 u32 32) u96 96)⟩,⟨Z718,Z2043,Z2841,Z718⟩,⟨(R u21 Z1131 21),Z2263,Z3099,(R u21 Z1131 21)⟩,⟨Z1544,Z2399,Z3328,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1729,Z2465,Z3641⟩,⟨(R u12 Z462 12),(R u37 Z1906 37),Z2685,Z4124⟩,⟨(R (R Z904 u17 17) u20 20),(R u57 Z2080 57),Z2908,(R (R Z904 u17 17) u20 20)⟩,⟨(R u84 Z1227 84),Z2343,Z3204,(R u84 Z1227 84)⟩⟩,⟨⟨(R u65 Z116 65),Z1770,(R (R Z2562 u58 58) u178 178),Z3821⟩,⟨Z502,(R u37 Z1960 37),(R Z2776 u53 53),Z4152⟩,⟨Z981,Z2161,(R u121 Z2936 121),Z981⟩,⟨Z1339,Z2366,Z3258,Z1339⟩⟩,⟨⟨(R u84 Z173 84),Z1808,(R (R Z2616 u59 59) u179 179),Z3953⟩,⟨Z651,Z2019,Z2812,Z651⟩,⟨(R u21 Z1080 21),Z2219,(R u121 Z2979 121),(R u21 Z1080 21)⟩,⟨Z1500,Z2383,(R Z3312 u96 96),Z1500⟩⟩,⟨⟨Z402,Z1848,Z2655,(R (R Z4072 u32 32) u96 96)⟩,⟨(R (R u15 (R Z747 u11 11) 15) u143 143),Z2048,Z2852,(R (R u15 (R Z747 u11 11) 15) u143 143)⟩,⟨(R u21 Z1144 21),(R u37 Z2287 37),(R u57 Z3112 57),(R u21 Z1144 21)⟩,⟨(R Z1549 u96 96),Z2409,Z3488,(R Z1549 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1737 u33 33),Z2483,Z3661⟩,⟨(R u12 Z471 12),(R u37 Z1911 37),(R u84 Z2689 84),Z4132⟩,⟨(R u84 Z924 84),(R u121 Z2100 121),(R u57 Z2923 57),(R u84 Z924 84)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2347,Z3208,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z126 65),Z1775,Z2579,Z3866⟩,⟨(R Z506 u76 76),(R u101 Z1985 101),Z2792,Z4164⟩,⟨(R u92 (R u84 Z1029 84) 92),Z2167,(R u121 Z2940 121),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),Z2370,Z3262,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1817 u97 97),Z2639,(R (R Z4035 u32 32) u96 96)⟩,⟨Z671,Z2025,Z2823,Z671⟩,⟨(R u85 Z1104 85),Z2250,(R u121 Z3026 121),(R u85 Z1104 85)⟩,⟨Z1518,Z2388,Z3317,Z1518⟩⟩,⟨⟨Z406,Z1865,Z2664,(R (R Z4078 u32 32) u96 96)⟩,⟨(R u15 (R u12 Z782 12) 15),Z2052,Z2859,(R u15 (R u12 Z782 12) 15)⟩,⟨(R u85 Z1167 85),(R u101 Z2316 101),(R u121 Z3138 121),(R u85 Z1167 85)⟩,⟨(R u27 (R u15 Z1565 15) 27),Z2416,Z3505,(R u27 (R u15 Z1565 15) 27)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1753,Z2487,Z3668⟩,⟨(R u12 Z475 12),(R u101 Z1934 101),(R u84 Z2693 84),Z4139⟩,⟨(R Z934 u81 81),(R Z2112 u97 97),(R u57 Z2927 57),(R Z934 u81 81)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2353,Z3231,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1788 u33 33),Z2590,Z3908⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u44 44) u140 140),(R u101 Z1996 101),Z2796,(R (R (R u12 (R Z587 u11 11) 12) u44 44) u140 140)⟩,⟨(R u84 Z1038 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2944 121),(R u84 Z1038 84)⟩,⟨(R u21 Z1452 21),Z2374,Z3293,(R u21 Z1452 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1825,Z2644,Z4041⟩,⟨Z700,Z2031,Z2837,Z700⟩,⟨(R u85 Z1109 85),Z2255,(R u121 Z3037 121),(R u85 Z1109 85)⟩,⟨Z1532,(R u15 Z2392 15),Z3322,Z1532⟩⟩,⟨⟨(R u65 Z437 65),Z1869,(R u84 Z2677 84),Z4110⟩,⟨(R u12 Z790 12),Z2057,(R (R Z2885 u64 64) u184 184),(R u12 Z790 12)⟩,⟨(R u85 Z1171 85),Z2330,Z3158,(R u85 Z1171 85)⟩,⟨(R u27 (R u15 Z1572 15) 27),(R Z2432 u79 79),Z3525,(R u27 (R u15 Z1572 15) 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
