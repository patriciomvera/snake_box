import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 7315234829) (lf 2031851) (lf 7315234829) (lf 7315234829)) (lf 8707854109071898083468) (lf 139104127393965)) (node (node (lf 112710479093893) (lf 3391859) (lf 112710479093893) (lf 112710479093893)) (lf 1482805) (lf 121510330671253) (lf 1859795)) (node (node (lf 12282159251) (lf 1925283) (lf 12282159251) (lf 12282159251)) (lf 95507501207548606221221916) (lf 105181121531399715726983244) (lf 17114816751)) (node (node (lf 29140078338053) (lf 138551351017536) (lf 29140078338053) (lf 29140078338053)) (lf 55531042021381) (lf 9003074085041039229124) (lf 3277089))) (node (node (node (lf 4630683653) (lf 3178845) (lf 4630683653) (lf 4630683653)) (lf 3154436111) (lf 16040714439) (lf 140203907735783)) (node (node (lf 114908697059465) (lf 3383707) (lf 114908697059465) (lf 114908697059465)) (lf 34638307680295) (lf 119311441649815) (lf 16712130775)) (node (node (lf 10537361555) (lf 15302197348) (lf 10537361555) (lf 10537361555)) (lf 9298023808193998979228) (lf 121510330736797) (lf 17114603713)) (node (node (lf 6641602578041397330052) (lf 2031811) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 56630687883271) (lf 13208364209366475784230) (lf 3522863))) (node (node (node (lf 4764803079) (lf 3228003) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 132505178595473) (lf 62129856716849)) (node (node (lf 12013723795) (lf 98966515908636) (lf 12013723795) (lf 12013723795)) (lf 16711688375) (lf 136354476007638) (lf 8389615675)) (node (node (lf 990878240020267148) (lf 126455917625396) (lf 990878240020267148) (lf 990878240020267148)) (lf 140200551866551) (lf 15101321435) (lf 3187075)) (node (node (lf 127005875298439) (lf 125358687682646) (lf 127005875298439) (lf 127005875298439)) (lf 1477237857751449608) (lf 128108608659625) (lf 3506487))) (node (node (node (lf 73735) (lf 3244397) (lf 73735) (lf 73735)) (lf 132503030800529) (lf 14698602707) (lf 811091)) (node (node (lf 117108525670547) (lf 12080021539) (lf 117108525670547) (lf 117108525670547)) (lf 12819325083) (lf 14698569883) (lf 1711436586065559612)) (node (node (lf 532509) (lf 15772074038) (lf 532509) (lf 532509)) (lf 565315) (lf 15101321437) (lf 3244301)) (node (node (lf 1433773) (lf 126459138850916) (lf 1433773) (lf 1433773)) (lf 7315529805) (lf 68727060930661) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 12684992677) (lf 17047576702) (lf 12684992677) (lf 12684992677)) (lf 7449747535) (lf 9298240007368015970476)) (node (node (lf 9731956871) (lf 3252619) (lf 9731956871) (lf 9731956871)) (lf 1387141674136125476) (lf 9002984002601856041108) (lf 16980582645)) (node (node (lf 14429642887) (lf 16912449571) (lf 14429642887) (lf 14429642887)) (lf 139100906021045) (lf 105181121531399715324264476) (lf 17114718399)) (node (node (lf 10773348927599370608674) (lf 14362894422) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 125907840311429) (lf 9003074083391570215076) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3211615) (lf 10000343173) (lf 10000343173)) (lf 91277957943850287122137102) (lf 8781650092566125265038) (lf 140203773452495)) (node (node (lf 7674638247921714299016) (lf 3506559) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396149973036711958) (lf 9076798002144061571270) (lf 17114783927)) (node (node (lf 120409073885339) (lf 16107503728) (lf 120409073885339) (lf 120409073885339)) (lf 35738356211759) (lf 9298167940976811278492) (lf 16980517089)) (node (node (lf 30239724199943) (lf 17047249022) (lf 30239724199943) (lf 30239724199943)) (lf 127008023044231) (lf 9076870068535266394310) (lf 3309873))) (node (node (node (lf 10134560903) (lf 3424613) (lf 10134560903) (lf 10134560903)) (lf 11215908654132681342992) (lf 132506252353681) (lf 13577312605488510795824)) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (lf 16711590057) (lf 6241869907) (lf 16980599003)) (node (node (lf 10403111055) (lf 16644472884) (lf 10403111055) (lf 10403111055)) (lf 17114325175) (lf 15101321423) (lf 3293443)) (node (node (lf 11879653543) (lf 131955757547606) (lf 11879653543) (lf 11879653543)) (lf 12175328519692063703106) (lf 132506789388457) (lf 3440955))) (node (node (node (lf 92918464454789) (lf 3211631) (lf 92918464454789) (lf 92918464454789)) (lf 3691421747) (lf 1744981) (lf 2023669)) (node (node (lf 117110136348821) (lf 12885426211) (lf 117110136348821) (lf 117110136348821)) (lf 9224227824150620029082) (lf 53332555817045) (lf 16980599005)) (node (node (lf 794641) (lf 139650191573046) (lf 794641) (lf 794641)) (lf 1614019) (lf 15101272273) (lf 3375385)) (node (node (lf 1532079) (lf 16644866148) (lf 1532079) (lf 1532079)) (lf 7315496973) (lf 68727060930605) (lf 3424585)))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1597575) (lf 1597575)) (node (lf 15906349229) (lf 16913465468) (lf 15906349229) (lf 15906349229)) (lf 7449862223) (lf 62129856897103)) (node (node (lf 113811198713999) (lf 3375485) (lf 113811198713999) (lf 113811198713999)) (lf 1387141674136010772) (lf 52232641470535) (lf 16980549861)) (node (node (lf 188437) (lf 12080971828) (lf 188437) (lf 188437)) (lf 106115557073053) (lf 121510733455517) (lf 17114833137)) (node (node (lf 95119098552453) (lf 15435874371) (lf 95119098552453) (lf 95119098552453)) (lf 1630279) (lf 61029942616103) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 62128917192783) (lf 9372026984762366017710)) (node (node (lf 1543675923) (lf 100065222246416) (lf 1543675923) (lf 1543675923)) (lf 12282388647) (lf 9076798002144061472918) (lf 2040055)) (node (node (lf 103914386186389) (lf 100067638165556) (lf 103914386186389) (lf 103914386186389)) (lf 69823216672815) (lf 53332690001999) (lf 16712081601)) (node (node (lf 10847144907794593103878) (lf 126458065109076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5436399685) (lf 9076870068535266164902) (lf 3424565))) (node (node (node (lf 11208351879) (lf 3359079) (lf 11208351879) (lf 11208351879)) (lf 106114751783057) (lf 5839167571) (lf 16175194321)) (node (node (lf 3557007381) (lf 126454307012636) (lf 3557007381) (lf 3557007381)) (lf 136352328220840) (lf 6376087579) (lf 16846119099)) (node (node (lf 14966841487) (lf 12214362166) (lf 14966841487) (lf 14966841487)) (lf 35738356260913) (lf 14967038159) (lf 3416479)) (node (node (lf 15637749925) (lf 125359358771296) (lf 15637749925) (lf 15637749925)) (lf 1925325) (lf 909419) (lf 3277119))) (node (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (lf 3691405331) (lf 1531274456545771540) (lf 2007219)) (node (node (lf 1237015) (lf 1597603) (lf 1237015) (lf 1237015)) (lf 68723570860085) (lf 53332555767885) (lf 9335178535360133824700)) (node (node (lf 319523) (lf 117660629778496) (lf 319523) (lf 319523)) (lf 1613893) (lf 106993846205060452603936802) (lf 3522841)) (node (node (lf 3288703013) (lf 15772467302) (lf 3288703013) (lf 3288703013)) (lf 15906513101) (lf 110016824868412175078228012) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 14966989007) (lf 62129856700463)) (node (node (lf 927837190414786694) (lf 3473789) (lf 927837190414786694) (lf 927837190414786694)) (lf 12685058213) (lf 1540278906820018198) (lf 16443547829)) (node (node (lf 1270046982634954770) (lf 1597608) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 139100905971869) (lf 123709890928797) (lf 17114800353)) (node (node (lf 125905424130181) (lf 1597547) (lf 125905424130181) (lf 125905424130181)) (lf 5839052807) (lf 13208364209916567371846) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 7583965201) (lf 1974385)) (node (node (lf 10403094675) (lf 138548129792016) (lf 10403094675) (lf 10403094675)) (lf 9076653868811560468630) (lf 136904298930391) (lf 16712016089)) (node (node (lf 121506572181645) (lf 116560312827956) (lf 121506572181645) (lf 121506572181645)) (lf 140200686117047) (lf 69825364418639) (lf 1144052860462170304)) (node (node (lf 127005875314855) (lf 16644735060) (lf 127005875314855) (lf 127005875314855)) (lf 5436383241) (lf 7584161895) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3506535) (lf 13356032135) (lf 13356032135)) (lf 106114751766673) (lf 5839151123) (lf 8892402629997261095088)) (node (node (lf 5704687637) (lf 138548935098396) (lf 5704687637) (lf 5704687637)) (lf 12819341499) (lf 16846135515) (lf 68727732019261)) (node (node (lf 122058542629006) (lf 123157516910646) (lf 122058542629006) (lf 122058542629006)) (lf 1441187619047702576) (lf 1843297) (lf 3514795)) (node (node (lf 8560081976655523119240) (lf 131956428636256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1053962173398220994) (lf 1958123) (lf 3473729))) (node (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (lf 12550856883) (lf 121510330785989) (lf 2023603)) (node (node (lf 5838659591) (lf 15033720928) (lf 5838659591) (lf 5838659591)) (lf 68723839311917) (lf 68725987057693) (lf 1720444884832075870)) (node (node (lf 1368227) (lf 12885778496) (lf 1368227) (lf 1368227)) (lf 6778691653) (lf 13134568226422340206660) (lf 3277083)) (node (node (lf 4094009381) (lf 139653412798566) (lf 4094009381) (lf 4094009381)) (lf 13758931085) (lf 132507057627309) (lf 3342667))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12685025453) (lf 16912449643) (lf 12685025453) (lf 12685025453)) (lf 1695823) (lf 9298240007368016167116)) (node (node (lf 112711552966797) (lf 3473779) (lf 112711552966797) (lf 112711552966797)) (lf 33538661834789) (lf 9003002018649834406084) (lf 1859763)) (node (node (lf 14429642899) (lf 16107462768) (lf 14429642899) (lf 14429642899)) (lf 95509714830349899919622172) (lf 105180088500219139439820828) (lf 17114816735)) (node (node (lf 55528894341157) (lf 139650862661696) (lf 55528894341157) (lf 55528894341157)) (lf 97926681115943859833552900) (lf 9003074085041039229092) (lf 3293473))) (node (node (node (lf 4630814725) (lf 3277149) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 13893165199) (lf 132507192058063)) (node (node (lf 114910844559503) (lf 3408255) (lf 114910844559503) (lf 114910844559503)) (lf 30239992635415) (lf 122609976631495) (lf 16712130743)) (node (node (lf 12550643867) (lf 15436415078) (lf 12550643867) (lf 12550643867)) (lf 1564735) (lf 139103053717661) (lf 16980582641)) (node (node (lf 8412490009117514285188) (lf 16912449603) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 127008023109831) (lf 128108608413863) (lf 3178801))) (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (lf 62126769446959) (lf 132506252353741) (lf 62129722695729)) (node (node (lf 12013756563) (lf 100066027552796) (lf 12013756563) (lf 12013756563)) (lf 16711606441) (lf 136354476007636) (lf 8523833435)) (node (node (lf 990895282651873428) (lf 12080472116) (lf 990895282651873428) (lf 990895282651873428)) (lf 17114325179) (lf 123710025162959) (lf 3195139)) (node (node (lf 6715398561535624495238) (lf 126458199326806) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1477237857751433224) (lf 136905372803303) (lf 3522871))) (node (node (node (lf 73733) (lf 3309933) (lf 73733) (lf 73733)) (lf 132504104607889) (lf 14430134419) (lf 811059)) (node (node (lf 117110136283283) (lf 12080930868) (lf 117110136283283) (lf 117110136283283)) (lf 16845889723) (lf 16846119067) (lf 14020088513050138345532)) (node (node (lf 794653) (lf 131953610063926) (lf 794653) (lf 794653)) (lf 581699) (lf 15101321433) (lf 3293453)) (node (node (lf 1532077) (lf 15301697636) (lf 1532077) (lf 1532077)) (lf 6241755205) (lf 62129722662989) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 11611185293) (lf 16644964464) (lf 11611185293) (lf 11611185293)) (lf 6375989319) (lf 9298226494919463764140)) (node (node (lf 113809185431687) (lf 3449251) (lf 113809185431687) (lf 113809185431687)) (lf 1387141674136125460) (lf 9003002017000365523092) (lf 16712114405)) (node (node (lf 14429905047) (lf 16912769148) (lf 14429905047) (lf 14429905047)) (lf 139100906021021) (lf 123709890978005) (lf 140204578824383)) (node (node (lf 10773348923200854310916) (lf 15033172035) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125908377182341) (lf 9003074085041038983332) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3244383) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 1712209) (lf 140203773452463)) (node (node (lf 936845489248256140) (lf 3539327) (lf 936845489248256140) (lf 936845489248256140)) (lf 1396146124410372118) (lf 8191327264458147414166) (lf 16577781975)) (node (node (lf 1286173) (lf 2031784) (lf 1286173) (lf 1286173)) (lf 69823350956087) (lf 1826911) (lf 16980517057)) (node (node (lf 56628540203047) (lf 117661971955796) (lf 56628540203047) (lf 56628540203047)) (lf 963883583311200390) (lf 9076870068535266394278) (lf 3326257))) (node (node (node (lf 11208302727) (lf 3457381) (lf 11208302727) (lf 11208302727)) (lf 11216124826914795126800) (lf 1080987069898670284) (lf 13577312605488242360368)) (node (node (lf 3556941843) (lf 117658213859356) (lf 3556941843) (lf 3556941843)) (lf 16711688361) (lf 6241869851) (lf 16980598971)) (node (node (lf 12819062927) (lf 138550545711156) (lf 12819062927) (lf 12819062927)) (lf 17114325167) (lf 17114603743) (lf 3326211)) (node (node (lf 11342766217) (lf 16644751446) (lf 11342766217) (lf 11342766217)) (lf 1695949) (lf 136904835899561) (lf 3178813))) (node (node (node (lf 92368171745412) (lf 3244399) (lf 92368171745412) (lf 92368171745412)) (lf 3959857203) (lf 51132995624981) (lf 2056437)) (node (node (lf 117110136283269) (lf 12886237248) (lf 117110136283269) (lf 117110136283269)) (lf 1548349) (lf 68725987057755) (lf 139105067180221)) (node (node (lf 794689) (lf 12885450816) (lf 794689) (lf 794689)) (lf 1630403) (lf 1013431976714764496) (lf 3408153)) (node (node (lf 1925295) (lf 138553766936676) (lf 1925295) (lf 1925295)) (lf 100344827939109294114897932) (lf 68726792429645) (lf 3457353)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 15906218125) (lf 17047683198) (lf 15906218125) (lf 15906218125)) (lf 7449731087) (lf 62129856897071)) (node (node (lf 11745222791) (lf 3391869) (lf 11745222791) (lf 11745222791)) (lf 12685058227) (lf 52232641372183) (lf 16980549845)) (node (node (lf 188425) (lf 12215189558) (lf 188425) (lf 188425)) (lf 139101174472861) (lf 139103053766813) (lf 17114833121)) (node (node (lf 125905692598437) (lf 15436636262) (lf 125905692598437) (lf 125905692598437)) (lf 5839118407) (lf 57731273252903) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3342687) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 7583965261) (lf 8855513644349823500462)) (node (node (lf 1812127763) (lf 105562780467216) (lf 1812127763) (lf 1812127763)) (lf 12282388631) (lf 9076798001593970114710) (lf 2040053)) (node (node (lf 103914386186381) (lf 105565196386356) (lf 103914386186381) (lf 103914386186381)) (lf 11732417495893935570990) (lf 69825498701911) (lf 16711950529)) (node (node (lf 10847144912192639614982) (lf 14227955796) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 7047012421) (lf 1908841) (lf 3473717))) (node (node (node (lf 13355835527) (lf 3408231) (lf 13355835527) (lf 13355835527)) (lf 132503030849681) (lf 6107603027) (lf 16175177937)) (node (node (lf 5704491029) (lf 10469859356) (lf 5704491029) (lf 5704491029)) (lf 4228358203) (lf 104576584825608357357961242) (lf 9372081034554964132026)) (node (node (lf 104463940632718) (lf 13087719478) (lf 104463940632718) (lf 104463940632718)) (lf 4362592317) (lf 17114587351) (lf 3449251)) (node (node (lf 128104447385737) (lf 126458870415456) (lf 128104447385737) (lf 128104447385737)) (lf 1695939) (lf 876643) (lf 3350935))) (node (node (node (lf 9887797121270329483268) (lf 3408241) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282405043) (lf 1531270608053633044) (lf 2056439)) (node (node (lf 3691175955) (lf 14228414548) (lf 3691175955) (lf 3691175955)) (lf 35738221977645) (lf 68725987057749) (lf 2089087)) (node (node (lf 417827) (lf 123158187999296) (lf 417827) (lf 417827)) (lf 5704884293) (lf 15504023779) (lf 3162395)) (node (node (lf 4094042157) (lf 131956831289446) (lf 4094042157) (lf 4094042157)) (lf 14027432077) (lf 139104396091621) (lf 3244363)))) (node (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 16040730831) (lf 69826438291535)) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (lf 12148056213) (lf 1540282755446259734) (lf 16443416757)) (node (node (lf 1270064574820999186) (lf 14228455508) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 139100905906333) (lf 123709890863261) (lf 17114800321)) (node (node (lf 125906229502117) (lf 16107044931) (lf 125906229502117) (lf 125906229502117)) (lf 6912794631) (lf 13208364209916567371814) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 101553901350691461298487312) (lf 62129856946257)) (node (node (lf 12013707411) (lf 139647641436176) (lf 12013707411) (lf 12013707411)) (lf 12282405033) (lf 136904298930389) (lf 2056315)) (node (node (lf 121508719730837) (lf 117659824472116) (lf 121508719730837) (lf 121508719730837)) (lf 12953575599) (lf 12913153249393756520526) (lf 1144052859925168320)) (node (node (lf 127004935774343) (lf 138552693194836) (lf 127004935774343) (lf 127004935774343)) (lf 1477237857751449668) (lf 7584161893) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3539303) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833297) (lf 14430150867) (lf 1007715)) (node (node (lf 46732801187861) (lf 139648446742556) (lf 46732801187861) (lf 46732801187861)) (lf 12685107355) (lf 14832853147) (lf 68726792364093)) (node (node (lf 122058542596238) (lf 125356540198966) (lf 122058542596238) (lf 122058542596238)) (lf 1581247) (lf 6510338141) (lf 3522821)) (node (node (lf 385069) (lf 16644833376) (lf 385069) (lf 385069)) (lf 1679437) (lf 1925347) (lf 3506497))) (node (node (node (lf 95118293082253) (lf 3506545) (lf 95118293082253) (lf 95118293082253)) (lf 12282388627) (lf 117112149942421) (lf 2056419)) (node (node (lf 5838921751) (lf 15302156388) (lf 5838921751) (lf 5838921751)) (lf 68723839311901) (lf 68725718556749) (lf 1720444884832075838)) (node (node (lf 1466531) (lf 15772155968) (lf 1466531) (lf 1466531)) (lf 5704818693) (lf 13134568226422340206628) (lf 3326235)) (node (node (lf 3020201997) (lf 16107044971) (lf 3020201997) (lf 3020201997)) (lf 15906611405) (lf 139104127590605) (lf 3457357))))) (node (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 11879686285) (lf 16913358972) (lf 11879686285) (lf 11879686285)) (lf 5436465223) (lf 9298240007368016167084)) (node (node (lf 918828891648401540) (lf 3506547) (lf 918828891648401540) (lf 918828891648401540)) (lf 29140480991253) (lf 8117540287063797563540) (lf 1728691)) (node (node (lf 118209782145171) (lf 2031651) (lf 118209782145171) (lf 118209782145171)) (lf 106115557187741) (lf 105181121531399715726983196) (lf 17114783983)) (node (node (lf 55528894275589) (lf 14227767363) (lf 55528894275589) (lf 55528894275589)) (lf 125908377247941) (lf 8707908163813707907236) (lf 3326241))) (node (node (node (lf 78582687194285503361908741) (lf 3293533) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228243471) (lf 16040845519) (lf 132507192058031)) (node (node (lf 792713258540826760) (lf 3441023) (lf 792713258540826760) (lf 792713258540826760)) (lf 34638307581975) (lf 118211661586583) (lf 17114783975)) (node (node (lf 14698127515) (lf 1376363) (lf 14698127515) (lf 14698127515)) (lf 35738356244535) (lf 139103053652125) (lf 16980582625)) (node (node (lf 8412526040113556504708) (lf 16913031292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 118211393151111) (lf 127008828350631) (lf 3211569))) (node (node (node (lf 4764917767) (lf 3375461) (lf 4764917767) (lf 4764917767)) (lf 62126769446957) (lf 123709085556881) (lf 13577312605488510992464)) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (lf 12953493673) (lf 1794139) (lf 8523833403)) (node (node (lf 990895282651873420) (lf 15772057652) (lf 990895282651873420) (lf 990895282651873420)) (lf 12819292335) (lf 140202833862871) (lf 3227907)) (node (node (lf 8486322024707295297670) (lf 14362173526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 647245) (lf 132506789404841) (lf 3359035))) (node (node (node (lf 139273) (lf 3342701) (lf 139273) (lf 139273)) (lf 8855301943827497320616) (lf 14698569875) (lf 679987)) (node (node (lf 99516339626117) (lf 12214255651) (lf 99516339626117) (lf 99516339626117)) (lf 12550824091) (lf 9224371956933029675162) (lf 1711436585126035516)) (node (node (lf 4362313745) (lf 16644489270) (lf 4362313745) (lf 4362313745)) (lf 680003) (lf 15101321425) (lf 3358995)) (node (node (lf 1925293) (lf 15772450916) (lf 1925293) (lf 1925293)) (lf 7315497029) (lf 62129722662957) (lf 3375433)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 15906218149) (lf 138554572243056) (lf 15906218149) (lf 15906218149)) (lf 7449731143) (lf 1957999)) (node (node (lf 11745239183) (lf 3187075) (lf 11745239183) (lf 11745239183)) (lf 1387137825643986964) (lf 9003002018649834291348) (lf 16712114389)) (node (node (lf 118209782145159) (lf 17046683683) (lf 118209782145159) (lf 118209782145159)) (lf 106115557138589) (lf 123709890977949) (lf 9408965512754617893054)) (node (node (lf 88255274414894044026257412) (lf 15033983072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 954875284410613892) (lf 1892455) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3277151) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 6510223439) (lf 131407143362735)) (node (node (lf 936845489248256136) (lf 11275468816) (lf 936845489248256136) (lf 936845489248256136)) (lf 1396149973036613654) (lf 9076798002144061571222) (lf 16577781943)) (node (node (lf 6241361947) (lf 16912810108) (lf 6241361947) (lf 6241361947)) (lf 69823350956079) (lf 53332690034775) (lf 16980385985)) (node (node (lf 56628540137479) (lf 123159530176596) (lf 56628540137479) (lf 56628540137479)) (lf 1035941177349128326) (lf 8781695141208057757862) (lf 3375413))) (node (node (node (lf 13355786375) (lf 3506533) (lf 13355786375) (lf 13355786375)) (lf 97318524493969) (lf 1080978823360118928) (lf 13577312604388730732592)) (node (node (lf 5704425491) (lf 123155772080156) (lf 5704425491) (lf 5704425491)) (lf 105565331554472) (lf 6376087635) (lf 17114816731)) (node (node (lf 14966546575) (lf 139650057355316) (lf 14966546575) (lf 14966546575)) (lf 9371810785588751548590) (lf 14967070935) (lf 3350935)) (node (node (lf 11879653541) (lf 138552827412566) (lf 11879653541) (lf 11879653541)) (lf 1679555) (lf 136905372803241) (lf 3277117))) (node (node (node (lf 92368641532038) (lf 3285391) (lf 92368641532038) (lf 92368641532038)) (lf 3557187603) (lf 51132995510293) (lf 2007267)) (node (node (lf 810733704834072708) (lf 548899) (lf 810733704834072708) (lf 810733704834072708)) (lf 35738222026805) (lf 68725718605909) (lf 16980484317)) (node (node (lf 1297089473536032784) (lf 13087801408) (lf 1297089473536032784) (lf 1297089473536032784)) (lf 1728707) (lf 1859683) (lf 3473689)) (node (node (lf 1925307) (lf 139653278580836) (lf 1925307) (lf 1925307)) (lf 14027432133) (lf 68726792429613) (lf 3490121)))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 139654889193596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 100949364644900102929432590) (lf 69826572574799)) (node (node (lf 13892706439) (lf 3416479) (lf 13892706439) (lf 13892706439)) (lf 12148170917) (lf 1540282755446358086) (lf 16980549813)) (node (node (lf 172041) (lf 12886278208) (lf 172041) (lf 172041)) (lf 103915996946589) (lf 123709890928845) (lf 17114833089)) (node (node (lf 99517145063557) (lf 876611) (lf 99517145063557) (lf 99517145063557)) (lf 6912860231) (lf 61029808365607) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 62128917192781) (lf 9372026984762365821102)) (node (node (lf 82814444134824463330082835) (lf 123154966773776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819292327) (lf 123709622509781) (lf 2040041)) (node (node (lf 121506572230797) (lf 12080144436) (lf 121506572230797) (lf 121506572230797)) (lf 11732696719620923932718) (lf 69825498701903) (lf 16175079617)) (node (node (lf 100617059377319) (lf 15772319828) (lf 100617059377319) (lf 100617059377319)) (lf 4765294601) (lf 62129454243941) (lf 3506485))) (node (node (node (lf 11208417415) (lf 3424615) (lf 11208417415) (lf 11208417415)) (lf 97318390276241) (lf 5704933395) (lf 16175145169)) (node (node (lf 3556941829) (lf 131951865233436) (lf 3556941829) (lf 3556941829)) (lf 4228341787) (lf 14967087323) (lf 2072701)) (node (node (lf 122056126677134) (lf 116560447045686) (lf 122056126677134) (lf 122056126677134)) (lf 4362592305) (lf 17114587343) (lf 3482023)) (node (node (lf 15637815465) (lf 15033262176) (lf 15637815465) (lf 15637815465)) (lf 1794255) (lf 1007723) (lf 3375425))) (node (node (node (lf 9887797121271134814221) (lf 3441009) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12550840499) (lf 12544200348022960848916) (lf 2023651)) (node (node (lf 5838659603) (lf 14362632278) (lf 5838659603) (lf 5838659603)) (lf 35738221977629) (lf 53332555767837) (lf 69827243663455)) (node (node (lf 811043) (lf 125357211287616) (lf 811043) (lf 811043)) (lf 6778626117) (lf 1876069) (lf 3195163)) (node (node (lf 3288702989) (lf 16644882534) (lf 3288702989) (lf 3288702989)) (lf 14832738501) (lf 132507057823949) (lf 3260747)))) (node (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 14027448463) (lf 69826438291503)) (node (node (lf 26939175854089) (lf 3539325) (lf 26939175854089) (lf 26939175854089)) (lf 9002857884217955877012) (lf 122610110881991) (lf 17114800375)) (node (node (lf 1270064576834273307) (lf 14362673238) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 9298023808194401697964) (lf 139103322218653) (lf 17114734817)) (node (node (lf 125905692565637) (lf 16107724912) (lf 125905692565637) (lf 125905692565637)) (lf 56630687948871) (lf 13208337187768711561254) (lf 3326251))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 132506252353743) (lf 62129856946225)) (node (node (lf 14161191059) (lf 10940022812) (lf 14161191059) (lf 14161191059)) (lf 16711606453) (lf 123159866687700) (lf 8523849851)) (node (node (lf 121508719730829) (lf 123157382692916) (lf 121508719730829) (lf 121508719730829)) (lf 17114341567) (lf 12913288357932669026382) (lf 1144050660901912768)) (node (node (lf 127005875364007) (lf 139652204838996) (lf 127005875364007) (lf 127005875364007)) (lf 1477224662940811272) (lf 132506789404901) (lf 3424567))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (lf 106114751733905) (lf 14698586323) (lf 1007699)) (node (node (lf 46732801122309) (lf 1376291) (lf 46732801122309) (lf 46732801122309)) (lf 16845873339) (lf 16846151899) (lf 1711436586065690716)) (node (node (lf 999903581216882830) (lf 126456051843126) (lf 999903581216882830) (lf 999903581216882830)) (lf 1581245) (lf 6510338129) (lf 3547567)) (node (node (lf 483375) (lf 138553498501216) (lf 483375) (lf 483375)) (lf 5436448837) (lf 2056427) (lf 3522881))) (node (node (node (lf 112710479126669) (lf 3539313) (lf 112710479126669) (lf 112710479126669)) (lf 12550824083) (lf 121510599237829) (lf 2056403)) (node (node (lf 47832446984211) (lf 15436374118) (lf 47832446984211) (lf 47832446984211)) (lf 68723570810925) (lf 68725718556701) (lf 1720444884831944766)) (node (node (lf 1859747) (lf 131954281152576) (lf 1859747) (lf 1859747)) (lf 6778560517) (lf 13134550210374361710628) (lf 3490077)) (node (node (lf 7315234853) (lf 16108052592) (lf 7315234853) (lf 7315234853)) (lf 14832738445) (lf 139104127590573) (lf 3490125))))) (node (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 15906250925) (lf 17046683755) (lf 15906250925) (lf 15906250925)) (lf 6376005711) (lf 8855504637150434525356)) (node (node (lf 918828892453707908) (lf 3539315) (lf 918828892453707908) (lf 918828892453707908)) (lf 33538661720085) (lf 9003002018649834406036) (lf 9224480056518695862450)) (node (node (lf 12282159239) (lf 2031779) (lf 12282159239) (lf 12282159239)) (lf 103916399665309) (lf 105181121531399715726917660) (lf 17114718431)) (node (node (lf 10773132750418740527108) (lf 14228676692) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 117111747289221) (lf 9003056068993060733092) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3342685) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 16040714383) (lf 140203907735759)) (node (node (lf 936828446616682632) (lf 3473791) (lf 936828446616682632) (lf 936828446616682632)) (lf 1396149973036711974) (lf 122609976533143) (lf 17114783959)) (node (node (lf 120407060603027) (lf 1925288) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956091) (lf 9298167940976811344076) (lf 16980582593)) (node (node (lf 1368103) (lf 17046683715) (lf 1368103) (lf 1368103)) (lf 127007486173319) (lf 131407143297191) (lf 3244337))) (node (node (node (lf 4765048839) (lf 3391845) (lf 4765048839) (lf 4765048839)) (lf 62126769446929) (lf 132505178579089) (lf 13577312605488510992432)) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711688373) (lf 6376104027) (lf 17114833147)) (node (node (lf 990895282651824268) (lf 131953475846196) (lf 990895282651824268) (lf 990895282651824268)) (lf 140200551833775) (lf 15101321431) (lf 3252619)) (node (node (lf 11342766245) (lf 15772336214) (lf 11342766245) (lf 11342766245)) (lf 745549) (lf 136904835915945) (lf 3391803))) (node (node (node (lf 92918464454791) (lf 3162479) (lf 92918464454791) (lf 92918464454791)) (lf 1466419) (lf 8043744303020015894674) (lf 1666398938913718322)) (node (node (lf 117108525670533) (lf 12215148598) (lf 117108525670533) (lf 117108525670533)) (lf 16845856923) (lf 1810525) (lf 16980599021)) (node (node (lf 532497) (lf 138550679928886) (lf 532497) (lf 532497)) (lf 811075) (lf 15101305041) (lf 3391763)) (node (node (lf 1433763) (lf 131956697071716) (lf 1433763) (lf 1433763)) (lf 7315628109) (lf 68727060930637) (lf 3408201)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 12684992653) (lf 139654083887216) (lf 12684992653) (lf 12684992653)) (lf 5302181903) (lf 69826572574823)) (node (node (lf 13892722831) (lf 3219847) (lf 13892722831) (lf 13892722831)) (lf 11363464594523139899412) (lf 1761367) (lf 16712114357)) (node (node (lf 963870385950048390) (lf 17046986878) (lf 963870385950048390) (lf 963870385950048390)) (lf 139101174472885) (lf 139103053766869) (lf 17114833145)) (node (node (lf 99517413531813) (lf 15302418532) (lf 99517413531813) (lf 99517413531813)) (lf 1026932878448541828) (lf 61029942616135) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3293535) (lf 10000375941) (lf 10000375941)) (lf 11879702671) (lf 7583965263) (lf 140203773255855)) (node (node (lf 936845489248239752) (lf 98965710602256) (lf 936845489248239752) (lf 936845489248239752)) (lf 11437260579116744491030) (lf 9076770979996205891734) (lf 16577650871)) (node (node (lf 85837127663780156267462668) (lf 17047027838) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 69823216705591) (lf 69825498701915) (lf 16712081633)) (node (node (lf 10846928735012479320070) (lf 125358553464916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1035945575395639430) (lf 9076843046387410583718) (lf 3391797))) (node (node (node (lf 10134610055) (lf 3539301) (lf 10134610055) (lf 10134610055)) (lf 132503030849705) (lf 1728595) (lf 16175194349)) (node (node (lf 46732801122323) (lf 125354795368476) (lf 46732801122323) (lf 46732801122323)) (lf 136352328237236) (lf 8255168603) (lf 17114816699)) (node (node (lf 12819030159) (lf 105565330604086) (lf 12819030159) (lf 12819030159)) (lf 1581121) (lf 17114587355) (lf 3375365)) (node (node (lf 11342749833) (lf 139652339056726) (lf 11342749833) (lf 11342749833)) (lf 1794253) (lf 893035) (lf 3211583))) (node (node (node (lf 92368641532036) (lf 3342703) (lf 92368641532036) (lf 92368641532036)) (lf 3959873587) (lf 1531274456545771588) (lf 2007251)) (node (node (lf 954862087049461892) (lf 1335363) (lf 954862087049461892) (lf 954862087049461892)) (lf 68723839311931) (lf 68725718605853) (lf 16980484285)) (node (node (lf 303139) (lf 116561118134336) (lf 303139) (lf 303139)) (lf 1859779) (lf 6913040483) (lf 3490073)) (node (node (lf 1053944579064430754) (lf 15435915366) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 14832771277) (lf 110016382146554406048989228) (lf 3162443)))) (node (node (node (node (lf 873787397950718084) (lf 3424599) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 14027448519) (lf 69826572574767)) (node (node (lf 13892968591) (lf 3441021) (lf 13892968591) (lf 13892968591)) (lf 12148170901) (lf 1540282755446358038) (lf 16443547861)) (node (node (lf 153933104447496) (lf 1376323) (lf 153933104447496) (lf 153933104447496)) (lf 139100905971885) (lf 139103322218709) (lf 17114800369)) (node (node (lf 125906229469349) (lf 1925187) (lf 125906229469349) (lf 125906229469349)) (lf 6912925767) (lf 61029808136231) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 7584096337) (lf 9372022478413690945710)) (node (node (lf 10134659219) (lf 16644177936) (lf 10134659219) (lf 10134659219)) (lf 12282290327) (lf 136903762043093) (lf 2040025)) (node (node (lf 103914386137229) (lf 13087703092) (lf 103914386137229) (lf 103914386137229)) (lf 12953575611) (lf 69825364451415) (lf 1144052860462170336)) (node (node (lf 127005338443943) (lf 131955623329876) (lf 127005338443943) (lf 127005338443943)) (lf 7047012361) (lf 7047274597) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3457383) (lf 13355901063) (lf 13355901063)) (lf 132503030833321) (lf 6107619411) (lf 16174948529)) (node (node (lf 5704425477) (lf 16644276252) (lf 5704425477) (lf 5704425477)) (lf 94905178124558541550665754) (lf 14832853203) (lf 68727732019293)) (node (node (lf 122058542629014) (lf 117659958689846) (lf 122058542629014) (lf 122058542629014)) (lf 4362575921) (lf 9371954918371161194702) (lf 3490053)) (node (node (lf 15637749897) (lf 15772418144) (lf 15637749897) (lf 15637749897)) (lf 1794243) (lf 1941739) (lf 3408193))) (node (node (node (lf 86321394720901) (lf 3457393) (lf 86321394720901) (lf 86321394720901)) (lf 12148170899) (lf 1531274456545656852) (lf 2023635)) (node (node (lf 3691175943) (lf 15033172003) (lf 3691175943) (lf 3691175943)) (lf 68723839311925) (lf 68725987057741) (lf 69826438225983)) (node (node (lf 1351843) (lf 126456722931776) (lf 1351843) (lf 1351843)) (lf 5167947781) (lf 59930430971941) (lf 3244315)) (node (node (lf 7315267629) (lf 138553901154406) (lf 7315267629) (lf 7315267629)) (lf 15906480325) (lf 132507057823917) (lf 3293515)))) (node (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 14966972615) (lf 110620845065368920025317422)) (node (node (lf 114908697059469) (lf 3359103) (lf 114908697059469) (lf 114908697059469)) (lf 1499191) (lf 122610110881943) (lf 16712130791)) (node (node (lf 1270064576834265106) (lf 15033761888) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 9298023808194401697948) (lf 139103053717709) (lf 17114734785)) (node (node (lf 125906229436549) (lf 2031683) (lf 125906229436549) (lf 125906229436549)) (lf 47834057990151) (lf 13208364209916567142438) (lf 3457327))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 123709085573265) (lf 62129856913457)) (node (node (lf 10403111059) (lf 11275567132) (lf 10403111059) (lf 10403111059)) (lf 12953510057) (lf 136354006221012) (lf 8389615707)) (node (node (lf 846763051944411276) (lf 125356405981236) (lf 846763051944411276) (lf 846763051944411276)) (lf 12819325111) (lf 123710025195735) (lf 3162371)) (node (node (lf 127005338427527) (lf 123159664394326) (lf 127005338427527) (lf 127005338427527)) (lf 1477237857080344584) (lf 136904835916005) (lf 3473719))) (node (node (node (lf 1140924423) (lf 3195245) (lf 1140924423) (lf 1140924423)) (lf 132504104607913) (lf 14295916691) (lf 1007667)) (node (node (lf 99516339626131) (lf 1376419) (lf 99516339626131) (lf 99516339626131)) (lf 12819325107) (lf 14967070875) (lf 1711436586065690684)) (node (node (lf 237585) (lf 12214689846) (lf 237585) (lf 237585)) (lf 1581233) (lf 1585320401457348688) (lf 3383707)) (node (node (lf 10994736881380318609442) (lf 139653010145376) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 6241787981) (lf 1941613) (lf 3547567))) (node (node (node (lf 95118293049477) (lf 3359091) (lf 95118293049477) (lf 95118293049477)) (lf 6863008549520194945170) (lf 119311307415701) (lf 2056371)) (node (node (lf 47832446984199) (lf 1335403) (lf 47832446984199) (lf 47832446984199)) (lf 68723570810909) (lf 68725718491165) (lf 1720444884026638398)) (node (node (lf 1351717) (lf 16644571200) (lf 1351717) (lf 1351717)) (lf 55531042086981) (lf 13134568226422339960868) (lf 3211553)) (node (node (lf 7315365933) (lf 2031723) (lf 7315365933) (lf 7315365933)) (lf 15906480269) (lf 130307497500845) (lf 3359055))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bf250bc3970929 0x114424b4a198d7a 0x824105813e9437 0x1b7432e846e943b) (w 0x1d5444b880d143f 0x15fc424884b0ea6 0x28862f083790b76 0x10a2511c65d0df9)) (q (w 0x8c42a4815b00ae 0x22544234a25845a 0x212514c873144f 0x3641454a2b87f2) (w 0x204a517c269145b 0x28ce3f28a319142 0x22843dc4a358936 0x28e644a8892946f))) (q (q (w 0x162a51dc6dd106e 0x62a2c2c5850cda 0xc39f87410f0e 0x28f611e80988b17) (w 0xaa251fc60f0df5 0x1f0437e8a418cbe 0x206c3a98759114a 0x15041ec4a43902e)) (q (w 0x199424b4a458a92 0xdc0708016948f 0x1212524c483090e 0x121a242c48d0cde) (w 0x9a4154448d8cfa 0x293622884709497 0x12ac25686ab0759 0x2946450889e949f)))) (q (q (q (w 0x19dc2584a539122 0x28e443944ab8956 0x295632286dd0963 0x284252bc0d10515) (w 0x25ca52cc68f0d2a 0x260252dc7270e4a 0x297652d89dd0e66 0x297e19b833b03dd)) (q (w 0x201a530c56f0b31 0x29964098a639142 0x21fe3af887f0ccd 0x2602533c8950fad) (w 0x260a534c71b0e1e 0x29ae5348a150e4e 0x20d2536c88f0fe1 0x11ca537c89f1142))) (q (q (w 0x222c3d84a7194ca 0x284c38a897e94e7 0x206253aca6b1422 0x1eb253bc85710f2) (w 0x22544044a79946e 0x25d253ec83714f7 0x29fe48a897f0b96 0x20ea540c75f0f59)) (q (w 0x299c3d7483b907a 0x2a1635e86f89507 0xa32543c88b1015 0x2a2640787590f6a) (w 0x1be2545c5470959 0x2a3e24a8a8d8cba 0x1bea3e5c88d0f95 0xcac37e4a918d7a))))) (q (q (q (q (w 0x1f5254ac6bd1527 0x223c3ba4a979142 0x89411082a68eeb 0x896134828c8443) (w 0x1df254cc8a110e1 0x1a4c4dc477d8eb2 0x22544394a9b8d12 0x2a7e514864c953b)) (q (w 0xf243cd88310fed 0x104c5474aa183be 0x1d343ce4413881e 0x116c243479d83be) (w 0x2a8e30786fe951f 0x2a962918693090d 0x2a9e288852107b1 0x5a554c8950f5d))) (q (q (w 0x1ed24d0c9071342 0x11ca555c80f107a 0x2ab61348a899512 0x2abe42588791019) (w 0x5a558c57d08e6 0x4840634ab38242 0x2ade070827b156b 0x227a1a0c34103dd)) (q (w 0x20f44074a97952e 0x214645088509573 0xf6255dc6c909c9 0x19942394abd8a26) (w 0x1e6e3cd81de957f 0x55254cca99113d 0xfd41ec4ac1824a 0x49c2724ac389aa)))) (q (q (q (w 0x183437f412788ca 0x2b16511849688cb 0xb1c0e181e904fd 0x225a563c1790596) (w 0x2b261458a7394e6 0x34427c82ff0dc2 0x2a9e5538a489597 0x1b82566c88b112d)) (q (w 0x1dc0524acf94e6 0x1224561848695a3 0x137438186d29587 0x2242381c1eb03d2) (w 0x1b841538ad3946e 0xa9a56ac6bd0656 0x2b0c5274ad78656 0x299e53388929587))) (q (q (w 0x54c20f84df0aad 0x1ba424344df82b6 0x1b4434345578d0e 0x2b6e3ae889c95b3) (w 0x12b401b80b7002d 0x136426e8483090e 0x2ec5614add88b6 0xac41668ac70182)) (q (w 0x1b4a561c45b0d1a 0xb340e1871b03d2 0x29b44344ac782f2 0x2a9a434c61f0792) (w 0x5e41b583ab08b6 0x222c40b4adf80b2 0x1254571c8a515c3 0x2b9e44587e895cb)))))) (q (q (q (q (q (w 0x2b6e3e18adb0dbd 0x1ef6452888b0f79 0x1e5c574c8890e89 0x8343044aeb8006) (w 0x7ba576c5810b0e 0x1fca18bc309062e 0x2ba61e4800315d2 0x1b7a51dca3b0abd)) (q (w 0xe2c5764aef9122 0x2bce134828895e3 0x1fca57ac8930dbd 0x196c2bd4af79112) (w 0x2bee299849495f3 0x2bf640488950fcd 0x144c2724aff8776 0x17ec2c14b01824a))) (q (q (w 0x9f436586869607 0xe240c9801703de 0x2c162fd85810b06 0xa9a583c663054d) (w 0xc6c0f74b0984d2 0x149455e430b8616 0x180401b8400957b 0x2e41ec81ef002e)) (q (w 0x51c0a281250246 0x49a300cabd0616 0x1dc1ec80170d92 0x180655e860100fa) (w 0x7bc00b80350429 0x51c0a286cb0172 0xfc41f980a30de2 0x26418586010896)))) (q (q (q (w 0x28e55e8179046a 0x56c0aa82e10699 0xd3651b87e485c3 0x31a300c74d0e95) (w 0x1b34343474b84ee 0xb2c0f1873b04fe 0x11841c680070c12 0x1d3616483d915da)) (q (w 0x1d341fb81c70b0d 0x2af60bc855906d6 0x11bc585c6610af1 0x211e3a88809108e) (w 0x157a586c2790d0d 0x2242587c8a91076 0x20f440d4b119462 0x43a58ac7c11627))) (q (q (w 0xd4c50c4b17817e 0x1d4c44888a50dc2 0x125440988170ebe 0x2c6627986bd08a2) (w 0x1a1a58dc32b1611 0x1af43704b1d8d92 0x2c860bf828c963f 0xeaa591c37912e9)) (q (w 0xb2c4894b2586d6 0x2472594c94f164f 0x17844b14b2b8596 0x114424a4b2d92b6) (w 0x2cc60b5897c965f 0x253a599c16b1265 0xbdc4ba4b3582d6 0x177c2f08581127e))))) (q (q (q (q (w 0x293259bc6dd0dc2 0x5ac4b74b3981b2 0x2cf60b589709677 0x2cfe11581c90385) (w 0xaaa5a0c6cf03dd 0x9a424d8b43962a 0x2d1e2998b4581f6 0x24525a4c5e90dbd)) (q (w 0x1d4457a4b4b82d6 0x20f43f64af58bbe 0x2d3e31e86de969b 0x2d464a78b451265) (w 0x5ac4c14b5382d6 0x2d5e1658b3a96ab 0x246a3b8c75d0ee1 0xde423b4b5996ae))) (q (q (w 0x2d761bc846e96b7 0x11dc5afca87112d 0x161c2ef83710dba 0x19742384b618b06) (w 0x225c4078b638dc2 0x1ec43da87530eb2 0x2d9e5ad895a96cb 0xa5b4c2cb12e9)) (q (w 0x2d823a2c7470e8a 0x202c23847478d16 0xa2c44b86650ea6 0x16025b5cb650dc2) (w 0x2bf41de4b6d8d16 0x299457d4b6f88ee 0x25d25b8c45108e2 0x2d2a5b9c93f058e)))) (q (q (q (w 0x48c0ab4b75858e 0x2de617586e096ef 0x24fa56cc46115b1 0xbdc5b54b7b86f2) (w 0xde44ad4b7d81b2 0xf961f286dc96ff 0x1f0a5c0c0c908ed 0x2e0e15387c38eba)) (q (w 0x251a5c2c1b703dd 0x24fc49985e10e62 0x2e263988914970f 0x8925c5c1230289) (w 0x1d743db422581b2 0x1d4c44b86dc8ebb 0x2d9c398880b165a 0x2bac0ef4b67929e))) (q (q (w 0x2e363f383ba95d7 0x224c2dd84370ea2 0x2dec39886dd128e 0x2e1e2798933170e) (w 0x8942bb8113077d 0x225c3da82ab0dba 0x1d4c3ac87b90fce 0x202c407875f0ea2)) (q (w 0x69c23b88071012 0x2e1c13480d909e6 0x13cc5b383790d7a 0xe4435e8b8701b2) (w 0x202616089148aef 0x24822bbc5770372 0x15dc405c9750596 0x1ec4112457782d6))))))) (q (q (q (q (q (q (w 0x51c44b88c30ea6 0x2bb42ef83fb0dba 0xe401a803116da 0x70c0f081eb0342) (w 0x1b540bc87310582 0x24540e3817f0d66 0x1d1c17582ff038e 0x1d1e35e80d916d6)) (q (w 0x24cc5b3c2cb1221 0x168c02c85770e8e 0x15de0b584f30b4a 0x70a3a3c5df0db9) (w 0x1b4c0f48b87857a 0x118c13b83cf0d0e 0x160c01c8017071a 0x1640bc836b16da))) (q (q (w 0x40c0ae4b8f8d16 0x8cc38186d309c6 0x5e40e181e9046a 0x1a1c15e86f30daa) (w 0x67c00b846304ee 0x1a2c0bc869f0b0e 0x7845c4860889c7 0x138c1fb82bd0386)) (q (w 0x5e41b585d70592 0x1b542d285a300b2 0x2e3a271c57702d6 0xe40cb838d07a2) (w 0x15dc2718b6d0b06 0x168c34f836b0de6 0x1a2c36a84690b4a 0x2e3c38d8b4a89c7)))) (q (q (q (w 0xe40cb838d07a2 0x1a2c1b58b6d0b06 0x2e3e0b488b287a3 0x8ac5c8c0a902d6) (w 0x7bc1ff83f1046a 0x1c6c38b86cf0c12 0x1a1c49785d702f2 0x5c035846304ee)) (q (w 0x5e41b5819b033e 0x8ae34586d500b2 0x7843048717125d 0x161c1fb82bd0386) (w 0xf442eb82c90456 0x1a2c36a805902f2 0xf465b2828a8457 0xbdc06c8b938cbe))) (q (q (w 0x24544888b7d96fa 0x2e5e497871b172b 0x2af42c14b9989e6 0x1a1a55ec68b08d2) (w 0x7bc23186cf04fa 0x2e6e0cc8193002e 0x15641b5873b157a 0x25ec345805902f2)) (q (w 0x2e7638b8982957b 0x13cc36a8b7d157a 0x6dc1658b991666 0x138c1158b990372) (w 0x11a42d285a30d3e 0x2bfc23b422b8746 0x27b42dd843706f2 0x10dc1dd44e3941e))))) (q (q (q (q (w 0x1d543f585bb157b 0x2c8c4be8477101a 0x138e271871b12ea 0x138e27187311739) (w 0xa0406c8b7d0aee 0x1d5611584f30722 0x11c23cbc79703bd 0x2e6636e8aff96be)) (q (w 0x138a5cec65b0af1 0x138e279839102d6 0x1cc45cfc2c91229 0x1fce3f983c89743) (w 0x2e845d1c2c70e75 0x138c379816b0aee 0x138e11586d50ab2 0xeec36e8a390fcd))) (q (q (w 0x16ec21b85e106f2 0x233e27988cf11aa 0x1bcc36a85591745 0xc5418381ee9747) (w 0x15dc5d08ba2974b 0x5e45c3457782d6 0xc3448a4b8780b2 0x34c1c88b89119e)) (q (w 0x128c1498686861b 0xc32149c68f0e1a 0x24bc14986bb02d6 0x21da149cb870466) (w 0x8cc386430d90f2 0xaf414e81c30cfe 0x25f4510855302fe 0x13cc0bc816b12ea)))) (q (q (q (w 0x1a7c38d87170d1e 0x1a7c1648293125e 0x3242d285a700b2 0x253438d8b328527) (w 0x1d5427185770526 0x16ec1dd422b8456 0x5ac535429386f2 0x138e0b589808947)) (q (w 0x25342bbc2c9125d 0x21de09284e48eab 0x2532467c6cd0a9e 0xfdc3a64a218592) (w 0x1d3634585830b0e 0x2e1e3d788950ed5 0xa325c4ca270fcd 0x2d341dd4ba1957e))) (q (q (w 0x1c9c0e38b4a9747 0xae015806a974f 0x25f25d4c0d90519 0x2eae165816b0e46) (w 0x25ec46280a305c1 0x28e2ac816b02c6 0x1db43f5c8790fd5 0x30e061827e8edb)) (q (w 0x139434382e503dd 0xf6437686e70bfa 0x160c2eb8b050b06 0xa4c1a682aa960b) (w 0x24cc4ba843704d2 0x3c4582816b129e 0x2c161c8836b149e 0x16437986390145)))))) (q (q (q (q (q (w 0x5e458284a506d6 0x16942d18059034e 0x28e0db81b90746 0x1f40a2814d0149) (w 0x5a446288b30616 0x157c27384f502d6 0x2c6c49f4b058a56 0x1ee43f4829312ea)) (q (w 0x20d441c875f0ea6 0xdac1ec8437160a 0x15340b5897b0722 0xe8c0d38179166a) (w 0x175c2a683d89073 0x28c41c85831606 0x7240e582c90d6e 0x1a241d185a506d6))) (q (q (w 0xb2c0db81b9174e 0x128c5d5869f0b46 0x48c17440a38456 0x1c9c0518b4a8393) (w 0x20e62fe85828147 0x2c160b581631189 0xa5d3c2c90385 0x24b239fc7410e7e)) (q (w 0x5ac3a0c9810596 0x2eb609081569757 0x28e11580a31755 0x1262115ca310f59) (w 0x3ec1348baf9686 0x2c662998b189763 0x2dc44a7871b12d1 0x13cc06c8b7d1762)))) (q (q (q (w 0x17745a04bb388a2 0x2ed615e894c9683 0x2ed438d82bd1265 0x17845b68b72976b) (w 0xdc432f86dd0bbe 0x22443e0846f0556 0x206c3af8759100e 0x25f407d84991026)) (q (w 0x114438d8717129e 0x260c163894c8eb3 0x69c0b58bb50eb2 0xe4427985a50b46) (w 0xc043e588668eb3 0x89c204863b0c3e 0x1be40ff82d30b9e 0x157c37086dd1432))) (q (q (w 0x1d4c41a8891114a 0x34c40988170ebe 0x14cc5b88b1915f6 0x16341c887590d7a) (w 0x2e5a180c45109e6 0x3645d98b710372 0x69c1c883010502 0x2cac4b8430189e6)) (q (w 0xc042798b7d0c77 0xb2449d47538146 0x28c5d583010ea6 0x28c5d58301123a) (w 0x1640bc8ba68603 0x1d7c40984988ea7 0x24523acc471100e 0x6dc48a47cb8372))))) (q (q (q (q (w 0x14cc0d38b510ea6 0x25c436a8a6b0722 0x1f2c18087270146 0xf62051c3010e4e) (w 0x4840874301824a 0x28e0b580a28ea7 0x1be23e5c179167d 0x12dc48e48178cbe)) (q (w 0x28c3938b3a90cf 0x2cfe2998b3c9633 0x2d4606484e7090d 0x7b613f81ed07b1) (w 0x121c1fa80c10a1e 0x1a1a2abc4890aae 0x1ba428f850f03da 0x2dc00b80370906))) (q (q (w 0x12dc22d84ad0aae 0x5e434f836b0746 0x2cfc34485a500b2 0x293a0f6c52b0e4e) (w 0xadc48e83a308b6 0x219c0dc805906d6 0x14ac29981ed0372 0x6e43938b4a83db)) (q (w 0x1ba63938b048aaf 0x148c524845b1679 0x1640bc836b0dd2 0xe445a986890e4e) (w 0x155c58c81ed034e 0x2d1c4b841ed8e4e 0x1ba60b5894f1266 0xe442ab81ed096e)))) (q (q (q (w 0x128c58c8727034e 0xaf448941ed8daa 0x219e1648b4a8aaf 0xaaa0f6c72703da) (w 0x2dd2524c4990cca 0xe2c2c34b198592 0x1ee44098a48967f 0x2d4e34585828f73)) (q (w 0x2312051c0a316b1 0x22fa5b8c97b154e 0xb2c0e181eb154e 0x1640bc836b16e2) (w 0x2b2c3a041eb8d1a 0x2b1a0f5c26903d6 0xb2c561868715ba 0xdac0f58961129e))) (q (q (w 0x12dc346805902f2 0x2c120f5c16b08b6 0x28145618aa70596 0x7ac35d86bd0d0e) (w 0xdac1d184b708b6 0x169402c81790d3e 0x28c3468b1903da 0x27345a3896683d7)) (q (w 0x2b0e02c8b24954f 0x18ea563c1210285 0x7ac5a38add82d6 0x2b25a3c391034e) (w 0x19448988b104ba 0xdc421b83bd00ba 0xf2c211841715da 0x1f9431c89610722)))))))) (q (q (q (q (q (q (q (w 0x168c02c836b0756 0x28c34681ed0b4a 0x137c21183aa96e3 0x126c50c80f10646) (w 0xe441b58813113e 0x255c29986f30ab2 0x90402e80ac96e7 0x5a432683c11162)) (q (w 0x108c20b84370b76 0x2dc44ad8b2d1586 0x2dcc3af87e510e2 0x1642ac86390e76) (w 0x69c0f68aa70de6 0x2a9e0f58b470722 0x2a9c4b187310dd1 0x69c1c881eb168e))) (q (q (w 0x1ec05541eb9632 0xa2c32f86e08dd3 0x1d443d78893154f 0x1dce44687728ea3) (w 0x2cb656184b715bd 0x7ac4b4871b1669 0x2cb63468b2c968f 0x2aca5b8c5e11241)) (q (w 0x11f40a3814300ee 0x2c842c14ab388fe 0x17841de8975022a 0x2cdc36e83710bbe) (w 0x1f9444884370ab6 0x19743dc875f0f5a 0xe445d88b4501f6 0x2c642d285a3034e)))) (q (q (q (w 0x260413480a30d1a 0x2cb45824b2183da 0x25f459089710746 0x5ac4c1897b0e2e) (w 0x2c865a381eb0146 0x5fc1de81150519 0x27b4576858306e2 0x224436e85df0bc2)) (q (w 0x1ee43af87ad0fca 0x3ec21b865d0ab6 0xe8c4e78bb1168a 0x58c46d8b2d0796) (w 0x1cc45358a09141e 0x9a4590834f0e36 0x69c1c881eb168e 0x1a340f685a50b46))) (q (q (w 0x7b616081eb8146 0x245212dc25b0155 0x7b60f581b903da 0x7b23afc38b0909) (w 0x161c4f64b2182d6 0x2474299892e966f 0x117c13d8686968f 0x2ad60708ab496e7)) (q (w 0x244255bc45f156d 0x7b658c816b03da 0xc8c0ac8b1702b5 0x2534299849b1486) (w 0x24ec49880fb0e36 0x2dd61a1870c962f 0x6e40f58b171665 0x2c6402c839103da))))) (q (q (q (q (w 0x7ae1d18423083e 0x23020f6c2c31221 0x2c844a28b2d02c6 0x28e05181eb1632) (w 0x7ae44d87b5154d 0x2b405283f30895 0x2c5e23083d8954f 0xf42590c1250285)) (q (w 0x5521e8c2ff01b6 0x178436e4b978172 0x2ece22d84ac974f 0xb9e17382e50d0d) (w 0x2ed62f482fd0dbd 0x29b61e48a6d1051 0x2dd216dc2db0639 0x8d404c46cf8d9e))) (q (q (w 0x2dd617f88c4846b 0xabc5dbcb150931 0xc7c0f18320855f 0x1be454c8646863f) (w 0x17842c189d08643 0x228444886df0bbe 0x25cc07d82f70f72 0x2ee64ac89bf127a)) (q (w 0xa2a5ddc4511761 0x2eec4de4bbd94f2 0x2eee25c84bb139e 0x56c0ab84230601) (w 0x27b2180c36b148a 0x2efe2ef85e10b06 0xe8c2278bb1139d 0x236c28c8b2d090e)))) (q (q (q (w 0x28bc06480d1137a 0x28241c881a70516 0x2854399898305ee 0x9a405189df0e4a) (w 0x2f0649781b912d2 0x29141d18b17149d 0xaac07880fb139e 0x2f043d788950f76)) (q (w 0x282402c836b034e 0x25a413480a313be 0x11ca522c92f0372 0x203c527c6df0cba) (w 0x1ed4445883d112e 0x36451783790f62 0x1a344f689bd0bc2 0xde459b4b178d16))) (q (q (w 0x26f406c847306e2 0x3c42a384ad08b6 0x203c36f865d0556 0x222c41e87bb112e) (w 0x1ed41d58bbf112a 0xf2c0e387af0f62 0x2eec58b8a451782 0x24bc0dc896904d2)) (q (w 0xdac1c8869f034e 0x283c2d285a300b2 0x1ccc4c182f70e5e 0x28c4ef8725142a) (w 0x1ebe1fb85828757 0xdc42424a458b0e 0x2cde28c88da962f 0x1d525ddc4170ad5)))))) (q (q (q (q (q (w 0x2d7c23743ab8756 0x160a5dfc3790dca 0x2cb44d64bc18bbe 0x275c06880d9119a) (w 0x116c2444b2d8146 0xf4627e83d09787 0xa2432e817f1771 0x24f417b82691762)) (q (w 0x1ee445087ad12e6 0xb244ac89bf01f6 0x16942d18391034e 0x277438b89d90e36) (w 0x1c6448f81b90e1e 0x247a3dcc0a30756 0x28c1d587190592 0x17841bc8a4e9773))) (q (q (w 0x27445cd874c949f 0x1c5c4ec89ad149e 0x1c6438789dd13ae 0x293e0b088cc8e9b) (w 0x5e43a684b715be 0x25cc4eb805906d6 0x225c40787190e36 0x1ec43da888b107a)) (q (w 0xbdc1348b2d0516 0x168c34f8bb9127a 0x25cc38789dd0b4a 0x6e44ac81b70e36) (w 0x1c643dc83a3123e 0x21121d5c0a30756 0x1acc1d545a39142 0xbfc27e8b6a8757)))) (q (q (q (w 0x1d36331857a8b4b 0x222c3db8849051a 0x1ec644e88970fbe 0x13f45268b5f0dc1) (w 0x12f23dbc2ff01b6 0x19842cc47b98746 0x13f4526480f8932 0x10e41e04adf81a6)) (q (w 0x2e6e04680ac965b 0x11c25dcc60f0df1 0x168c44f4bc589fa 0x2f2654c864a978f) (w 0x222c4524bcb8df2 0x16fc2b985ae979b 0x1ec0a34bcf8d3e 0x2f4e57e83c297a3))) (q (q (w 0x1b7c566cacd1091 0x150c2544bd58afe 0x118429f84a897af 0x2f6e23184ae97b3) (w 0x2f7650d8a6508e1 0xc16182831103dd 0x11ca5efc3710b11 0x2bfc3704be19646)) (q (w 0x34c35e84fd15ff 0x2f96210863497c7 0x2a825c4cb89077d 0x16725f3c61b0c3a) (w 0x28cc1df4be98cc2 0x2fb62b985aa97d7 0x191c5f7c88b10e9 0x1d625f8c59b10aa))))) (q (q (q (q (w 0x191a3acc451072e 0x21642ce4bf39452 0x206e40d8663107a 0xaba5fac65b0b31) (w 0x1b8a157c4991036 0x17ac23ac47516be 0x222c424481b86fe 0x2fde55785789093)) (q (w 0x2152540ca81113d 0x298c44f4bcd979a 0x298e35e8bca913f 0x11ca42bc87910ad) (w 0x1b7a5e5c45116f6 0x17845ea4bf98bc2 0x21e44254bd586f2 0x1fa65f787e89097))) (q (q (w 0x2fbe0d383910b5d 0x12625fdc44f0931 0x12d45d94be997d2 0x2ff609181429767) (w 0x204a5ffc3971391 0xde424c857d0b46 0x16ba2d1c56f072e 0x14ac0ad4813809a)) (q (w 0x20f43f683c09803 0x1b74258864c8fdb 0x30161b883c29807 0xa603c4390785) (w 0x1a942d546018c02 0x300e35e8c029813 0x56a605c5450955 0xd1c1a04c0d811a)))) (q (q (q (w 0xd1e27e86e08683 0x183c32587e90781 0x15bc2cd4c0f8872 0x224c54e86469823) (w 0xb7616e86869127 0x19323eec7df0fb9 0x11240574a9d8872 0x305604784289827)) (q (w 0x1bfa60bc45117c5 0x222c42a4c19979a 0x222e06d8bc490ab 0x2f7260dc5730b51) (w 0x81c2c14bdd88a2 0x307e35e8bd4983b 0x2bde1e48af70fc1 0x27aa610c67b0b11))) (q (q (w 0x109c51e49eb86f2 0x28ae0198a2a947b 0x9fa028c0510469 0x1774369423582f6) (w 0x17762ec863684ff 0x18c2319c5d90c65 0xdac1d646318bb2 0x119e1b68466875b)) (q (w 0xe3a1c6c3690719 0x5e40e1438f86d2 0x7160bc81c48387 0x18d21d7c36b075d) (w 0x175c30146358bb2 0x181e2eb86068c07 0x1812304c5d70c11 0x175c30546058bae))))))) (q (q (q (q (q (q (w 0x68e0bb81a28c17 0x6920d0c1770341 0xb9406141a582ee 0xb962ec8be48187) (w 0x17ba2f8c5cf0be1 0x5c40d945ef8b9e 0x6be0b881ae8367 0xe0a0d8c1710361)) (q (w 0x5bc0c3438386c2 0x187e2e8861e830f 0x62a2b8c5d30ae1 0x5bc0c6418b82de) (w 0x6260b78188831b 0x20e231bc6911605 0x1a5c59f46d38d22 0x169606d85a49073))) (q (q (w 0x206a581c5bb183d 0x14e4209481b89f6 0x2bc634b8af08827 0x2f9a59fc5bb17a9) (w 0x8bc5124bd58ba2 0x2ace1b48ab2944b 0x162a5f2c5b9181d 0x1d24001458b82de)) (q (w 0xe3a180028e93 0x923a1c7570049 0x1d6c012474f8e9e 0x1d5e3b280b4804b) (w 0x77a05ac7670169 0x1e540ef475b8f26 0x77e3cc81de8ecb 0x8a23b3c79f0451)))) (q (q (q (w 0x1f1416b42298f42 0x1e563e382d68f27 0xf2216bc7c905ad 0x1fc41e447998fde) (w 0x1e863fa83c88f3f 0xf223e2c7f70791 0x1ff41f543c98ff2 0xfae3fd83ea8f8f)) (q (w 0x10523e4c7ff0829 0x207c26944159002 0x1fbe420857089a7 0x199a2b8c8430ae1) (w 0x221c33347f19102 0x1fde44286668feb 0x1d5a333c8830ccd 0x22843c947579142))) (q (q (w 0x1f2645087c88f27 0x2d2269c8a109a5 0x22543ca40b5912a 0x1fc644a87f08f2b) (w 0xfaa3b3c8790ecd 0x21e420a43eb90f2 0x1dbe41e876e882b 0x1f1a3a1c83d0e85)) (q (w 0x1f7c01247c7907a 0x8a63ef8228804b 0x1e623adc88d0eb5 0x223c42f4799911a) (w 0xe44780028fbf 0x1e7a3b2c88f0ec9 0x22243c4479f911e 0x1e3e444878e8f13))))) (q (q (q (q (w 0x1fba3f0c8890fc1 0x21b40ef47ef9112 0x1e8643687a083bf 0x1e0a3b1c8310ec5) (w 0x20c441247839062 0x1fee418882e8ff3 0x1f123a4c8310e91 0x1f4c3bd47c59062)) (q (w 0x1e163e987848ef7 0x5a3d5c7d30f55 0xdb400b43d387a6 0xda61b4801686db) (w 0x5a3e9c999002d 0xdbc00b436b86d6 0xf361e6801686df 0x5a1ebc3d7002d))) (q (q (w 0x263c00b47fd9232 0x20064c380168fff 0x5a40fc96d002d 0x26a400b4825934a) (w 0x20c64ce8016905f 0x5a41ec989002d 0x264c00b484192a6 0x217e4c680169087)) (q (w 0x5a436c937002d 0x541ec4017918e 0x21e647883d8802b 0xf62005c00b07b1) (w 0x240443c40118022 0x30e0bd80c287b3 0xdba0bdc8ff0fa5 0x5d42b8436f82fa)))) (q (q (q (w 0x5d60ba87ee8ae3 0x1ffa3e9c8df0ff9 0x23cc40047ef91f6 0x1ffe475881e8ffb) (w 0x20ba400c90b1049 0x240c418481f921e 0x20be47a883c904b 0x210a418c8e71081)) (q (w 0x23e442f483d91fa 0x210e471886c9083 0x168a00bc8bd002d 0x177c2c445a38b6e) (w 0x9b41358aea90bf 0x4400a89a090db 0x16ba43cca010016 0x220e0dc88818d5a))) (q (q (w 0x22ac442c7c30551 0x91c2f08a9c910f 0x22361cb89409113 0x126c22c83990e89) (w 0x183c4a0488f892e 0xbec4604895928e 0x290c50d48a185ee 0x231e0dc85aa917b)) (q (w 0xdc424548f18c42 0x23d613382a891e7 0x23ee11682390149 0x28e42bd865b0db9) (w 0x114c57448fd944e 0x10dc1e148ff88aa 0x29ec55f828a9203 0x2e4c5b549199552)))))) (q (q (q (q (q (w 0x96412881ee926f 0x25b6079874492a7 0x10c621884350791 0x12ba059c0b30235) (w 0x9d40e444358cfa 0x26261378aea930f 0x26362e785d10c8d 0x1b242a684611601)) (q (w 0x118c08180c68d93 0x31e06f812104ee 0x241c5008953116d 0x44447a829c931f) (w 0x9c415448f58192 0xaa24ccc0f31327 0x154c254499d8cca 0x26a60748486934b))) (q (q (w 0xf0a54ec6950a46 0x3ac2434abf8fd2 0x15442a6887895d7 0x15bc30785989603) (w 0x4400a87fe96d7 0x197c1534b938016 0x2c008881e97cf 0x1ec0524c0f9412)) (q (w 0x25b2611c089183f 0x17842bc496d81ee 0x175436f8a02984b 0x1af45fc4c278b9e) (w 0x26be4dd89af1853 0xb4c19a81df0fa1 0xfe4019838e9857 0x3a40a3848b185b)))) (q (q (q (w 0x1b043704c2f8d36 0x40c08489a09863 0x86c10e86fa9867 0x86c10c8be7186b) (w 0x30de3ad87a297cf 0xc5a401c7991005 0x30e60bc85d9046e 0x30ee10d82190559)) (q (w 0x260a61ec2ef1861 0x1142ce4c3f8aa6 0x87410c8c10808b 0x102c20885989883) (w 0x10e02180449887 0x15e2022c7450f4d 0xf9c2bc47a78ade 0x311e22d848a988b))) (q (q (w 0x31262f681f30dbd 0xf02625cb9d0dbd 0xe41b44c4d885a 0x17b457c8c48989f) (w 0x313e0bb8c4e9893 0x12aa628c10b0571 0x25ec5c94c538a56 0x314e1c88c529727)) (q (w 0x15e2435c86b0c3d 0x1bea62ac5cf0ba6 0x4d40554c578d8a 0x23c22080aa98b3) (w 0x188c1d1842898b7 0x31762a8808f0882 0x218e3e288630bdd 0x16aa62fc86f0c3d))))) (q (q (q (q (w 0x20ba630c625037a 0x271c00a800b0022 0x318e1758b1e938f 0x12ca632c67b0e19) (w 0x114c2374c6788b6 0x1494289887898d3 0x31b636586f098d7 0x31be6198b010955)) (q (w 0x15e2638c37d077d 0xfd41c74acd959a 0x38c639c4870912 0x2c1c74c75800e) (w 0x121c24483f518ef 0x31ee3e1885a98f3 0x31f629a852f0f89 0x303e5048015181d))) (q (q (w 0x31fe22d84b7090d 0x2e4a232ca5108c9 0x1c32640c54d0aa2 0x105c2254c838842) (w 0x321e1c884b2990b 0x322625986810b5d 0x211e27985e1108d 0x322e3ea8a370551)) (q (w 0xa72646c6bf0db9 0x8dc0e14c8f84ea 0x11da648c5af0b52 0x118c1b64c9394fa) (w 0x325e03e8146992b 0x29264cc08d0155 0x9dc14e4c9b8112 0x327e20d8634993b)))) (q (q (q (w 0x32861ba85eb0af1 0x328e1b183610775 0xa9a61bcc370495 0xaaa652c3290356) (w 0x1e5c3a4896d035a 0x1dc3ff4ca78f36 0x32a605680af0112 0x9e05680270155)) (q (w 0x23c2655c1fd030d 0xeac2d548f18b8a 0x1a7437985a9195b 0x32c617b86de995f) (w 0x142c05b800b06d5 0x15c24184890a2a 0x32d621b855e9967 0x32de30786bd14a9))) (q (q (w 0x55c0aa82390131 0x8e63f888a28133 0xc8630786bd0641 0xbc1fe8139010d) (w 0x4e605380ad040a 0x1912102c68d0911 0x222265cc819061a 0x312a444c439157e)) (q (w 0x198423a4abf8bc2 0x22a437d44758cb6 0xe5c5f24cbb9626 0x32f62ef858497cb) (w 0x125a025c04b1025 0x204e2af88351462 0x1b9255fc2f7157d 0x32fe17b85e1159a))))))))) (q (q (q (q (q (q (q (q (w 0xeb2660c08d02a5 0x1662661c4ad083e 0x1f4a662c611072a 0x66c2c14cc78092) (w 0x28c2d54cc98bee 0x15cc2c14ccb8b52 0x16fc2b98b6c999b 0x40408387d2999f)) (q (w 0x334e22d84ae99a3 0x1f4a66ac0df0fa5 0x2f3a66bc0eb01c6 0xe5c24d4cd98382) (w 0x3376120864699b7 0x1a7c2df85731995 0x338630a86f899bf 0x223c07a80f90c01))) (q (q (w 0x1f22671c7f30792 0x28c430a83930826 0x29dc2cc441394a2 0x3092672c49b0f93) (w 0x29dc2ce4c258ade 0x339e54c864494ef 0x2f92674c60f1772 0x12d45474be580ca)) (q (w 0x33ae0328c06951f 0x203e5188851101d 0x203c676c7e50781 0x33c65e686fa99df) (w 0x11ca679cbf708e5 0x16d42bd4cf59616 0x39466a4cf78ade 0x26640d5898899ab)))) (q (q (q (w 0x11c24c4c2ad0552 0x126267cc4c7099a 0x15cc3434cfb81f6 0xa2a67fc68b19fb) (w 0xdc2434d0184d2 0x34163468d038906 0x341e49a82c9122d 0x290a684c16b12d5)) (q (w 0x1bea685c5330656 0x228c4488359169e 0xbdc3f8887f0fae 0x1af41b3836504d2) (w 0x2a1c2374b4f8656 0x2aae555828a9a1b 0xa72687c23d02b5 0x150c5dd4d1196f2))) (q (q (w 0x344e06d828a9777 0x68268ac6ab095d 0x148c3784d17841a 0x1e240c54d198d26) (w 0x3476442881c9a37 0x12ba68fc75d109d 0x12b2690c4ad083e 0xa2a691c6a1096e)) (q (w 0x2a2a692c87f0f5a 0xfd42444a8b8972 0x16e42cc4d27890e 0x21645a68ca29a53) (w 0x139c2b54ca38b32 0x14542424d2b8856 0x34be3ae828c9a5b 0x34c625480570959))))) (q (q (q (q (w 0x34261658d091315 0x1a8422d84b71a61 0x34d617b8a2e9a67 0x16a40df84250c69) (w 0x4242594d378b5e 0x12ac3978d369a73 0x16bc02a84b91816 0x161a605c6a10752)) (q (w 0x28a43224d3b871a 0x17fc0d04a298af2 0x34fe33d8cae9a7b 0x34c26a0ca250159) (w 0x1fc26a1c6730cfa 0x14642434d4584d2 0x35263d682889a8f 0x18226a5c45f090d))) (q (q (w 0x15cc2c34d4d8426 0x354655584729a9f 0x268c4cd8b4f12d5 0x1c943978733134e) (w 0x1f40a2499b8e32 0x2d2617c8b48934f 0xaa26a9c51b0ad5 0x355e1348d558656)) (q (w 0x10e43254d5981f6 0x8443044d5b848e 0x25444cd8d069abb 0x16e46514951933e) (w 0x266e307836706c6 0x254648b89511a11 0xa22324c30d0c91 0x1f40574ca385ee)))) (q (q (q (w 0x30da684c4471a0f 0x12a2476c99511da 0x25444cf4995875a 0x11842a684ac92a3) (w 0x357e23084ac986f 0xae26b0c6ed0a51 0xa143f84d638d5e 0x145c34984829acb)) (q (w 0x35a6295856a9acf 0xae2105c20b0341 0x253a6b5c6a90692 0x291c1554d6d81f6) (w 0x2c00a87fc9adf 0x261a4dac9b50022 0xea464a49878686 0x325635584ab095a))) (q (q (w 0x35c628d807d0281 0x16a26b9c2310c69 0x1aac5924d758d4a 0xf226bbc5ab0b5a) (w 0x2c326bcc3e7098e 0xcc45504b0d8d5a 0xe40d04d7b865e 0x167411181ae9afb)) (q (w 0x15cc4414d7f8b32 0x33162dc8cc49b03 0x31b60f7830b18d9 0x360e06780dd0c01) (w 0xaa25cbc0b7172d 0x28c451b80fb148e 0x2ec14b82349b0b 0x361e3e18810852f)))))) (q (q (q (q (q (w 0x762436c86d0515 0x3626034819104aa 0x1e5a6c0c5c11b01 0x7f43724d1b9a36) (w 0x8f421386329b17 0xbf46c582888c67 0x2b126c5ca391552 0xb2446e4d8d8a66)) (q (w 0x5bc0b98ca29b1f 0x5ce22885a282df 0x2fb22d1c3710b09 0x2a3424b4bed837a) (w 0x328e0cf838c951b 0x1b4a5a1cb43092d 0x1f0c56b4d918336 0x306660c859a9b27))) (q (q (w 0xcac6cac7bd0df5 0x36661fb838c9b2f 0x2ee26cdc67d0959 0x14cc37c4d9d8a56) (w 0x13cc5264d9f8d7a 0x368e2f786de9b43 0x2c926c7cd8f1209 0x369e2d58da58842)) (q (w 0x5be6c7816f11c1 0x5ba6d4cda71105 0xfc42c0416f9552 0x36b622784869b57) (w 0x181a6d7c621195d 0x122a6d8c3ff0426 0xe4457d4db38cfa 0x36d61268b9a95f7)))) (q (q (q (w 0x7225f6c6ad17d9 0xdc46674db784f2 0x36be2e18dae9b73 0x81247bc16b11ed) (w 0x23da6ddc3710192 0x237416588e90e32 0x242439288f69b7b 0x243458d87bb02de)) (q (w 0xb2c47288e91b7a 0x363c47081710586 0x13cc49b416f91ba 0x5be0b7890482e3) (w 0x30b246ec0390719 0x121c0a384850d2e 0x49413f868691c3 0x5d2472c2e70186))) (q (q (w 0xd9c2b8417586ce 0x15c61ff8d4c86cf 0x348a474c68d18fd 0x1a7c66548f788b6) (w 0x23c635288f0920b 0x33fa484c6a11515 0x1a6c575490d8d3e 0x2bae2e78d789517)) (q (w 0x31d25b5c5b516d5 0x7c46244c2d8d36 0x22262dd88889893 0x1ba209c5390825) (w 0x16c2036c06d000a 0x30b2037c5ad0cea 0x10bc20945ad88be 0x16c605b8bda8827))))) (q (q (q (q (w 0x2f6e1fa83f90289 0x30b627484f10791 0x51a63acd6508e5 0x6141464c7f9b62) (w 0x2f4e5e9846e9997 0x33fe51b8a311add 0xe5c22c80f50931 0xa3468f857c9a47)) (q (w 0x353607d87589a3f 0x19943708b5f1789 0x23b40224bc58cbe 0x166a022c16f0496) (w 0x87410d88ed960e 0x2c1e1cb85988437 0x1aa43434d6f8ade 0x3d424b4d798d8e))) (q (q (w 0x3d41ce8ae89b1f 0x2ba60b78a1b092a 0x36f63cf88290a79 0x33ea6dfc3970931) (w 0x178c2bc4dc19466 0xaaa6e1c66106ea 0x11ba138c0fd04e2 0x28e453d84fb07ca)) (q (w 0x1c1438086869b8b 0x371e315870c8e0b 0x12ca6e4c51d0de1 0x192a6e5c6a70a8a) (w 0x33826e6c2190446 0x12d46b34ce18cba 0x373e17c86e09acf 0xcac1348c8b06b1)))) (q (q (q (w 0x151c0818c949917 0x1bfa6e8c013000e 0x14dc37c4bc99792 0x14e45504dd38d86) (w 0xd626eac16f0a6e 0x28b26ebc89d0fba 0x10fc0054a2d84d6 0x1a042454dd9888a)) (q (w 0x5bc5ea4ddb8cda 0x1cfe0b7873e97ab 0x23fa001c16f0005 0x5bc30048ff82de) (w 0x1d160b787448c03 0x1e6a3a4c16f0e91 0x5bc3ce479b82de 0x1e5e0b787968f3b))) (q (q (w 0x1d923adc16f0eb5 0x5bc0ef476582de 0x223e0b7888e83bf 0x30aa550c16f1541) (w 0x5bc4b64c2b82de 0x329e0b78ca692db 0x338a4c4c16f1311 0x5bc6bd4ce382de)) (q (w 0x21b60b7886c9af7 0x346a6c1c16f1b05 0x3843e9416f82de 0x1d243c881b09a37) (w 0x377e3d088229bbb 0x16aa6f0c7870315 0x378e2b981b90b82 0x6be3cb878f035d))))))) (q (q (q (q (q (q (w 0x2f226f2c5390dfd 0x1a7c4fc4de7886e 0x444204de98d3a 0x37ae4eb80150016) (w 0x2c226f6c6010791 0x6ac30e83311b2a 0x37be2f58aa09b2b 0x37c61098211028d)) (q (w 0x15e25c2c1791709 0x20842814b899712 0xeb42554df38f32 0x7c2c54df5992a) (w 0x16126fbc2890516 0x360c1b3419d833a 0x16ba6fcc3970732 0x37ee35581bb0752))) (q (q (w 0x37f6298852d0fe5 0x344a6ffc21d0c3d 0xdcc6f64d1385ea 0x380e07d82a89c03) (w 0x23742c14e0584d2 0x381e3568de291bb 0x231a704c04d1649 0x16f42d548c78d5a)) (q (w 0x16ac02c85a89c17 0x34e61d48d389c1b 0x28fa707c66f0965 0x116c4ca4e118d7a) (w 0x2a82709c6a11a66 0x198c5834e158bd2 0x249c1658a009c2f 0x205e40b828a9c33)))) (q (q (q (w 0x33fa70dc3970775 0x3ec24d4e1d81f6 0x388601b838c9c3f 0x35f62c18d7d0b01) (w 0x7962ed85d703ca 0x1fc2711c4590fe1 0x3f424b4e2582ea 0x38a607888849c4f)) (q (w 0x38ae2998d0b0935 0x231e2ed85d9118d 0x2c924cec99d19f5 0x116c6b34e2d8972) (w 0x38be32d8b069acf 0x25ea718c32d147d 0x386670c8e3382d6 0x386670c871913ad))) (q (q (w 0xbe0a2802f0285 0x2df2541ca8306b1 0x1a5c2c14e3589e6 0xe8407f8be89c6f) (w 0x1afc27686dc97d3 0x38ee13382889c73 0x2d4a71ec6131541 0x249a2ebc5db0bae)) (q (w 0x38ce7198b538596 0x3641bc845119e5 0x390621b8a549c7f 0x390e3928e3313ad) (w 0x37da722c2c9124d 0x9a414582a90162 0x2c6c5a48bf9035a 0x1d743e186bd05ee))))) (q (q (q (q (w 0x38444518a391156 0x69c58d40b18656 0x176446385ab12c2 0x2c44f848c78bb6) (w 0x1f0c4b088c713e3 0x2fe4493889d0586 0x265c722894505ee 0x1af43588b5312f6)) (q (w 0x390c5028e191412 0x38cc4eb872f13fa 0x25842d589f0918f 0x25140f282c3038e) (w 0x231c4f285d71c8a 0x38cc4eb872f13fa 0x1ac43598e191412 0x2d4c4bd8e43140a))) (q (q (w 0x7964cb85db0bb2 0x157a2ebc17f0521 0x28fa2ecc4370a66 0x229c5fc864706a2) (w 0x214442b8a3910e2 0x1af430785e110a6 0x231e06c89188bb7 0x2a82153c267054d)) (q (w 0x221a493c5e50bc6 0x2a54443ca43148e 0x2d724a2c32b01f6 0x25ee36e896196be) (w 0x2c1a4cbcae51771 0x265c452866110aa 0x275e1cb860f1772 0x7924f2c0d9126d)))) (q (q (q (w 0x375c5fc41e58d6a 0x384454b835893e3 0x281602983ac93fb 0x364504c37908e5) (w 0x2a5e1918e04948f 0x15e2572c5331c3d 0x1be25a9c57d1956 0x2462655c5350c36)) (q (w 0x15aa6ebc0d906f2 0x146470cc547096a 0xde42768c689c3f 0x115c29b849498d3) (w 0x1d6c42e4e33872e 0x200e401843a9c87 0x117c13d81011569 0x39161938c56956b))) (q (q (w 0x391e2028ce10929 0x1802724c4fb0db9 0x1b7a725c0f501f2 0x2c92726c6c105e2) (w 0x1af45dc4e4f80ae 0xbe412283589ca3 0x192c0fb86449ca7 0x395e2608aa49cab)) (q (w 0x193272cc7650f19 0x102c1dd4e5b87be 0x42c5d94e5d880e 0x396672c81b09cbf) (w 0x1e6a72fc6af1cbd 0x28fa730c32d064e 0x39963078e6397ea 0x1d7a733c4511b89)))))) (q (q (q (q (q (w 0x88c6ea475f81ce 0x69c2cf4e698df6 0x39b601981469cd7 0x2ee4737c65b0b35) (w 0x89c3254e718c1e 0x2fa60d68be89ce7 0x39d610f82270b35 0x55273bc02d0719)) (q (w 0x3743a24e7980a6 0x7960f28a009cf7 0x280620884070c95 0x11ba73ece611bc9) (w 0x2a12622c37f188a 0x39fe29c8495081a 0x3a063d088230a0d 0x2822741c7ab0495))) (q (q (w 0x31a41e44e8588a2 0x17b436f4c698c02 0x3a1e1cc8c688bdb 0x368a19ac7cf0669) (w 0x1b7a6d1c85d0d82 0x19144fd4e898d82 0x3a3619586fa9d17 0x3a3e24c83b5022d)) (q (w 0x11ca748c12302a5 0x1802747c4511d1e 0x3a561e48e938732 0x1f3274bc19f0fa5) (w 0x3a6618187cd83be 0x14e435e8e670791 0x60c1484e9b8a6e 0x11445234e9d85e6)))) (q (q (q (w 0x17b617c85ec9d3f 0x37b2750c2ef1d11 0x16ba751c37b0726 0x174c43f4ea58382) (w 0x10343224ea78baa 0x1b0c1e44405880a 0x180463483669d53 0x16e044805a98d3)) (q (w 0x3aae36282d30df9 0x141c41083930f31 0xf9c2f8482187c6 0x13ec27687f29d5b) (w 0xdcc1cc8ea29d5f 0x3a041f38e5a9d47 0x82e018820a9cb7 0x396e50084c71cb5))) (q (q (w 0x382a141c28310fd 0x382e35285730c42 0x264a758c5bd0b01 0x382c4a3499381fa) (w 0x382e49f894d1282 0x3ac2759c5fd0341 0x7940f74eb18ae6 0x297e0f28a5e83df)) (q (w 0xc2a578c1e515e1 0x7945d2430b83ca 0x2bb60f28aec974b 0xc02182c1e50609) (w 0x7941a0430183ca 0xc5e0f283168683 0x254a005c1e50015 0x794008495383ca))))) (q (q (q (q (w 0x560f280148023 0x31da63cc1e518f1 0x7946594c7783ca 0x31b60f28c6c9967) (w 0x2e126ecc1e51bb1 0x2c42141e583ca 0x3ad66bd8dbc970b 0x20c275bcdf10c0d)) (q (w 0x200275cc00b002a 0x77c4164ebb802a 0x54008883c905b 0xe4424c4ebd8016) (w 0x3b065328dbe9d7f 0x33408a8ea30781 0x445c24ec386c2 0x17dc2c14b85802a))) (q (q (w 0xf02762c5c90326 0x543e9405f80be 0xd2c0f74ec78016 0x3b2e06c89309d93) (w 0xea021c0431afd 0xbdc3724d7f80ee 0x10602084989d9b 0xd9a767c65f0511)) (q (w 0x17046a74ed18f3a 0x2c0088eba9a9f 0x37dc0f883589d77 0xbcc3cd4df78512) (w 0xbec45f4ed385da 0x3b5e06c893c9dab 0x3b6607f83990931 0x24fa76dc56f0af9)))) (q (q (q (w 0xd2c6e34edd81b2 0x17842bf4dc78d4a 0x1a640cb8d4e9dbf 0x13cc27d8dbc9dc3) (w 0x9340524ee3898e 0x5040a381490616 0x2340524ee580ee 0x3ba61ab8e5a9dcf)) (q (w 0x1ec775c12303dd 0x3bb618581470286 0xcfe1a2833f03dd 0x3bbe2398ea30929) (w 0x2e4a0e4c6710391 0x1bc2778c54f0aaa 0x4400b4ef39be2 0x2c2277ac00b002a))) (q (q (w 0x17042d44ef78362 0x3b1e0088ec69df3 0x162a75cc0111d71 0x37b277dc02305e6) (w 0x2ff40f74ded8702 0x87c0d84bfd8616 0x9c613889931dfb 0x33406b8ed90c01)) (q (w 0x3c0605b88429dff 0x3a4e06680d71d25 0x7ba781ca7b1411 0xdec7004f0585d2) (w 0x33406b86009c03 0x11ca784c4731e0f 0xd847004f0b9c02 0x3c3e1ef83ba9e1b)))))))) (q (q (q (q (q (q (q (w 0x378a788c6170df5 0x378e3568d8105ca 0xd62789c1fd0511 0x2ed473086fb0c7a) (w 0x3c5635e82f70dbe 0x3c5e19f8b7703dd 0x191a78ccc3506b1 0xc2c7794f1b8c2e)) (q (w 0x1a0c15c8345067e 0x343a779c67b0cda 0x220c2d582e5068a 0x3c763a28eae9a1f) (w 0x11cc23780cf01ba 0x1d943e783329e3f 0x3c8e0fc818a9e43 0x2682792c5391c01))) (q (q (w 0x16ba793c1070202 0x3ca62e38da79b4e 0xefa795c2e50b55 0x34c46b4f2d8fce) (w 0x3cbe07c874881a7 0x2222798c3e31d01 0x562444c37900ca 0x64c3694f338c66)) (q (w 0xb0c15d89489e6b 0x12c62588bf89e6f 0x11ca79cc065116d 0x29ec74d8b131dfe) (w 0x3bfe22887bb0f82 0x21e279dc6250b55 0x111443c4f3d8a1a 0x15ac0928f3f887e)))) (q (q (q (w 0xd2c04684e702b2 0x241c1758ba5177e 0x152c38e8a0b0bc2 0x7bc5a089869e83) (w 0x104465c8cfa930f 0x32e66de840b080e 0x235a53bca7719f5 0x152443c4f4382c2)) (q (w 0x3d1e3948a109e8b 0x286a7a4c37f1d01 0x2d727a5c5331a16 0x22da760c4511d82) (w 0x2c4c7474f4d82d2 0x1f0453d876f1e9f 0x19c6114f518f76 0x104c1c98cec9847))) (q (q (w 0x2fd63078bf499db 0xe327a9c22d02b5 0x3d0c4bf4f5587ea 0xc3e18783191eaf) (w 0x2e9a4b0c9610dc1 0x2e944c34b9d973a 0x212c44d8b9c930f 0x2d742f0880d1572)) (q (w 0x28c407d8dbe9eb3 0x11441cb83bb0fca 0x161c6cc85829eb7 0x1bec30685aa9ebb) (w 0x30441508e109ebf 0x3c2678483c88543 0xf227b0cc351e35 0x37340d84f639e0e))))) (q (q (q (q (w 0x204433188849ecb 0x3d9e3dd82a8910b 0x3da66df8ae3147d 0x1bec03186171bb9) (w 0x28c452881171db2 0x3ec40888070ee2 0x10bc0308f629ed7 0xeec1df84fb09da)) (q (w 0x6b44c44f6d88de 0x262607d82af1ca6 0xaa4156865f1ed5 0x1f0c07d832b1332) (w 0xdc6cc4f6b9022 0xaba6ccc5870b06 0x315a157c3a1035a 0x8e6362826f0472))) (q (q (w 0x3dbe420803d0e91 0x33ea611c2551845 0x6ac2cd4f718722 0x179c70a46138c26) (w 0x251477f82ac9c2b 0x36fa7b9c0fb0656 0x3dd64a0888d17d6 0x3dde286851b0029)) (q (w 0x18c40a86011d35 0x25047ba8dbf055e 0x3bfc4c980fb08a2 0x266274dc32b128a) (w 0xabc40e8e010f86 0x3dd607d84511b7e 0x24ca5fbcbf708dd 0x3de649880fb1e96)))) (q (q (q (w 0xde47608d2b1eb5 0x3ec2478469097e 0x3ec45e852b1a57 0x2594162897f0656) (w 0x39e27adc2c91e6e 0x1bc0928b2500ae 0x10f4328844310f2 0x3dee11186fa9cf3)) (q (w 0xbe42f58a511cd1 0x2d744b08bf7100e 0x9bc73c856b09ce 0x3bfc0d382a90cc6) (w 0x1ca450886bd1ee6 0x12fc1bc816111ae 0x14ac228848f08d2 0x39a607d832b117a))) (q (q (w 0x373c11185eb1ba9 0xab437d86dd187a 0x2ae43e18a511136 0x1af41958811100e) (w 0x27d42e28e689b9f 0xb144bf89511eb6 0x39a61648f3712ca 0x372277fc6d50e71)) (q (w 0x3ade14e867f1d6e 0x3d6e2288f6b08e5 0x63c43c843f0109 0x51c75b81250062) (w 0x15ac7ad80c90286 0x235c74083db1a56 0x11a425f837902c2 0x282c29b853912a2)))))) (q (q (q (q (q (w 0x3bfc508830f14b2 0x22f42958e6909ce 0x1bcc4bf832b091e 0x3ec16289e913b6) (w 0xc61648f3712ca 0x22f42288dcf16b9 0x3772042c0fb0656 0xab476c830f9b9a)) (q (w 0x35c3e18a31061a 0x201c406842b019a 0x2d742b58f5b1022 0x11a425f8d2b06f2) (w 0x3ec45e852b091e 0x284428e832b08a2 0x282c0188f43010a 0xb144bf89511cd2))) (q (q (w 0x276c4f48f3712ca 0x1c744ed40318592 0x21e2042c2c91426 0xfcc21f8a59824a) (w 0x3d042b58143028e 0x3245384d2b8a96 0x22dc65c8d2b1436 0x11a425f83791112)) (q (w 0x276c07d8451091e 0x139c2f08f431426 0x3d62695c4ed09f6 0x2544695845106f2) (w 0xb144bf8f3712ca 0x10243234d2b8592 0x1c4c50844098c9a 0x284c0428a0b1a56)))) (q (q (q (w 0xb244f489db0062 0x2d745328ed88063 0x22142be408588a2 0x5ac018457d88de) (w 0xc616482c512fe 0x15ac1578e7913e9 0x3dcc75781a70e8a 0x3d0c07d84510a72)) (q (w 0x35c066852b09ce 0x11a424784bf08da 0x221638e8a12855f 0xb144bf85c9055e) (w 0x1bcc39c42af8592 0x370472e4a658daa 0x37066de8d2b8726 0x13b427d845114ca))) (q (q (w 0x276c162846d055e 0x39dc0ec42af8592 0x194c32b84430b0a 0x195e25f85c90ad6) (w 0x65c6e7c48f08d2 0x11446e04e6989ce 0x27d42e085849b83 0x1f7465c89890bbe)) (q (w 0xdec7518cfb103a 0x11445328dc106e2 0x282c27684fb12fe 0xab44cc81a71cd2) (w 0x3ec4a882af1ea2 0x276c4b282c5032e 0x2802157c52b0592 0x282c40c830d06aa))))) (q (q (q (q (w 0x36f4205871d19f6 0x1144157832b1426 0x2594162897f12a2 0x13b427d82c913b6) (w 0x28060b388b6855f 0xe5c1cc82171bb9 0x11b414e8f6d174a 0x39a622880c901ae)) (q (w 0xee401f8989061d 0x45c2398063076a 0x266415482671cd2 0x39a607d8451055a) (w 0x3db41cc83931e39 0x114406680d708da 0x162434088ce9cef 0x10fc22285df10f2))) (q (q (w 0xd541b888b70c9a 0x10ac73b847302ce 0x12fc734854b0ad6 0x241c228848f08d2) (w 0x284c2738f430d32 0x1dc43e187dd128a 0x1fac40a8a7b103a 0x3ec50d8819061a)) (q (w 0x2514509871d1416 0x25fc0cb8951055e 0xb244ed8965058a 0x194c2d18f72855f) (w 0x195c2b58a13034e 0x11a424784bf0e3a 0x32744d045a38b92 0x2ac0138067027a)))) (q (q (q (w 0x2804130808f015a 0x15cc4fa413d8192 0x21e409e8b610eb2 0x159c286851b0d7a) (w 0x172438e85a31426 0x3d0c0cb869901f6 0x1a0442f413d8a56 0x21e426288cf1972)) (q (w 0x10fc222837106e6 0x59c08a88b717a6 0x10ac50989db08a2 0x14ac4ed85a38ad6) (w 0x65c34c897f14ca 0x133c5bc46579416 0x1f0c44d8dbd11ea 0x2f4c4088ab90866))) (q (q (w 0x2b242fc11508de 0xa720eac1d703aa 0x16143418609062a 0x217c1b881d50b0e) (w 0x59c45b843f011e 0x65c34c82c512fe 0x100c0648a0b0daa 0x21e453282c913b6)) (q (w 0x114432b850d0a36 0x195e16489db058a 0x197c2e0857316c1 0x3d443ac82a913ea) (w 0x1a6407d813d0cae 0xb144bf8f43032e 0xb2424784bf13b6 0x168c505413d88d2))))))) (q (q (q (q (q (q (w 0x276c2958a130e3a 0x43c03380a68b47 0x56c0ac80bf026a 0x146c43c843f011e) (w 0x59c45b85a30a1a 0x12fc4ed852b12a2 0x25947a18469091e 0x15cc5e086e48b47)) (q (w 0xd4c4fa889b0b82 0x168c23887591572 0x114409e83230656 0x3ec162897f12a2) (w 0x65c34c82c912ca 0x197c688413d855e 0x10bc70a45a384ce 0x1b8437286bf1d86))) (q (q (w 0x168c154832906a6 0x1c742378c3d1416 0x1f0c53d8a390fd6 0x205440c8a130192) (w 0x286c4a28bdd103a 0x3ec4a88451027a 0xb144bf81970d32 0xabc16489db12ca)) (q (w 0xb24162897f02d6 0x27d43068ef8827b 0xabe6df86450722 0xc34589842b0776) (w 0x1f042ef856b0fd6 0xaa46e4852b0f7e 0x99c33f8683117a 0x1c4c14e8a130cf2)))) (q (q (q (w 0x11b439483191416 0x3ec22880c901a6 0x123c25f81970d32 0x3d6a2d1c4e708d2) (w 0x14e47b48e8107c6 0x11440b087131426 0x131c4ed8a1101f6 0x69c32f8dcf1416)) (q (w 0x3ec7a882ad0552 0x65c29584e713b6 0x217e3898a128caf 0x3ec2d18657117a) (w 0x33ea2d1c9db1422 0xc34589842b055e 0x1efc3e085df0ad6 0x22f41548dc90a56))) (q (q (w 0x19e4133867f0d06 0x282c389829d1426 0x34c39483190a3a 0x1a6407d84510192) (w 0x11a424784bf032e 0x15cc6cc829c855f 0xc644fa82670b82 0x3d447a187590552)) (q (w 0x65c34c80fb08d2 0x276c50885a3055e 0xabc195885e855f 0xabe0b589db1422) (w 0xaba2d1c62f0e19 0x25fc4b28031027a 0x3cdc4a882c50592 0x3b641cc8bea8063))))) (q (q (q (q (w 0xabe5f58cfa827b 0x4f478383c90726 0x13b427d811508a2 0xfc6ee413d88da) (w 0x24c44a8813c807f 0x3c72236c0311e6e 0x45c76c8d2b00c6 0x1dc45188d851332)) (q (w 0x2f2c40888070f86 0x24fc07d845106f2 0x3cdc498895108da 0x76c0c3446d8062) (w 0x1e44156857d0362 0x1d243e1884b0f16 0x2d740428811101a 0x21622883791d82))) (q (q (w 0x3ec4a880cd01ae 0x61e0188f371262 0x266408b80630109 0x11c440887c30ee2) (w 0x2544228846d030e 0x24fc79b893101f6 0x1c944a540858062 0xc44a4893d030f)) (q (w 0x1c644a64085810a 0x214236c32b03b7 0xb2c4998f371262 0x216018893d1292) (w 0x15f65e78a311ee1 0x37042398e9b100e 0x382a317c94908a2 0x380429c8c43061e)))) (q (q (q (w 0xc3408b80610772 0x207440c877110ae 0x18bc1bd8ea319f6 0x69c2ba80fb08a2) (w 0x1e444c48f64861f 0xee438e8749128e 0x11cc0318061076a 0x1da44038871022e)) (q (w 0x25146c2894d0faa 0xab41548663061e 0x114409e8f511332 0x13b427d893d01f6) (w 0xc3e1c68aec827b 0x252449e846d0279 0x3cdc4988951030e 0x21449e82cb1266))) (q (q (w 0x15f209ec0311292 0x3dcc74d8807034e 0xed64a4845108de 0x2e64794803d1e0d) (w 0x161c2ef81c70d3e 0xf244a08573199e 0xed41b883731eea 0x24cc4a884510d7a)) (q (w 0x21434585cb0596 0x14dc29c813d1292 0x3cdc49880fb117a 0x24f40c3848f0062) (w 0x2522042c0311292 0xc449e808503b6 0x3cdc498893d08da 0xc44a482cb1266)))))) (q (q (q (q (q (w 0x2524165893302d6 0x146c79e40318062 0x4f61bc8bf6810b 0x61e0f781e51e75) (w 0x1f0c42b8e170551 0xed66df881d1032 0x5cc40a8a7b18e9 0x15bc1bc84511b7e)) (q (w 0x14ac73c856a82e7 0x3c7a1dcc8151436 0x14e453d8b131db2 0xaa445e87bb0f82) (w 0x2cba236c2690656 0x14e41c98a9515c6 0x11b6228846c8afb 0x6e425f8dd70771))) (q (q (w 0x27d42e2846d12ca 0x267c247846902e6 0x139c3db88d706f2 0x284c35e82f712c2) (w 0x3c621dcc4510e3a 0x614436862f865a 0x20443ae82911d3a 0x375c23987d71146)) (q (w 0xee406c80f90cf3 0xbdc4cf845106f2 0xc438e8a130d7a 0x33c63443b993d2) (w 0x11cc2bc84050732 0x2a1c424830d0932 0x224444b88991462 0x2cfc5fc8173030a)))) (q (q (q (w 0x17845df84fb06f2 0x1014743417388a2 0x28c455c88730932 0x374422884d144e) (w 0x196c6798579019e 0xde45df84fb02e6 0xbdc0b9c5e108a2 0x286c2028ee28eb3)) (q (w 0x1ecc518830d0932 0x36f23dbc28b0f5a 0xc3424c8a1b080a 0x114444888991462) (w 0x32c432f87b691eb 0x36417b845111ea 0xc45be84ed09f6 0xf2430c86468f6f))) (q (q (w 0x60c4368e4b0486 0x1ec43ae830d030a 0x186607c889d1132 0x1d1412282430f2d) (w 0x18341c0830d0c8e 0xa2c3868cf30f66 0x3a2432f86bb0cb6 0xd242a586191962)) (q (w 0x13b43db80f501f2 0x3645be86a909f6 0xd3c1408451059e 0xc417b899f0ab2) (w 0x282c39c86f30bc2 0xd3c50889e90772 0x18661218f1a8773 0x3754550839f0929))))) (q (q (q (q (w 0xa2c135861910da 0x1ede0308116873f 0x19e43b588f581f2 0x258622883791bae) (w 0xcac5178a791c09 0xc24c4ca0f12c6 0x6141cf4a6581b2 0x206c3d88e9d09da)) (q (w 0x28c41868a65126e 0x227444888990eba 0xbdc22886bd17f2 0xe7e2f089510062) (w 0xe7c4b480fb0eb1 0xbdc16189511312 0xe7e39787190062 0x2daa3acc60d00dd))) (q (q (w 0xa0c40347b1872e 0x3392141c4731562 0xf2240dc539073a 0x3ba42384a659c96) (w 0x2aa453d830d145e 0x22f43dd87bf02c2 0xcac07d80d91c0a 0x285450682c312ce)) (q (w 0xc4228839f1346 0xee439787190ab2 0x28e470a8cb0873f 0x205419683270a72) (w 0x1af46df8f6913ae 0x2ac631e8cb094f3 0x2cbe07d8f511c09 0x256c76e8b3f8656)))) (q (q (q (w 0xa041cf89ed0586 0xe7e1dc87190062 0x231c65883711979 0x1d742eb82f71472) (w 0x36417b881d102a 0x10ac4638b8c8773 0x14ac29c856b1c02 0x36fc691849501f2)) (q (w 0x9b46628e008baf 0x45c14580610cc6 0x1dc43ae88c710ae 0x36fc40e88151032) (w 0x3644cf845113ea 0x2e363148b2496f3 0x2de46c08e0700ae 0x1c325bcc48f01e2))) (q (q (w 0x175a5dfc15b0c66 0x12522ebc451072e 0x381c1c886511ad2 0xee42eb89f51b02) (w 0x284c39c86bd0b92 0x267c1cf834f08a2 0x2df427684e705ee 0x123c25f8a110062)) (q (w 0x1446b543b988d2 0x21e438684450cfe 0x15ac0928633083a 0xd242a5815702b6) (w 0x30740ec45d78d52 0x19c413c81ef0326 0x18a431582b91c12 0x17040dc8e070e12)))))))))) (q (q (q (q (w 0x2de42eb8d810ae6 0xee438e86a91416 0xe7c2478469097e 0x13b427382f7120e) (w 0xc45be84fd11ae 0x36fc0ba43b99422 0x14dc3f88b130fe6 0x1eec3e083730a72)) (q (w 0x1144154846d117a 0x11b619586bd04d2 0x175e3ee875d1bed 0x3c7c58f84ed1c01) (w 0x15f42eb8811113a 0xcac23680ff01fa 0x3f613482f708a2 0xd3c236c281059d))) (q (q (w 0x2ae474746518062 0x1eb43da8a310ede 0x19425bcca2f0e13 0x2d7c65843b98772) (w 0x160c1b885df08e6 0x1dac08b46518b0e 0x5fc2b986509783 0x1c2453c829112ba)) (q (w 0x1af44a882f708a2 0x3cb253ccb7d09da 0x38043a288c700c6 0xe5c4eb85391d5e) (w 0x2df427686bd05ee 0x104c55c8f0a9797 0x5fc14887ad0f6a 0x2f2c4ae85730ca2)))) (q (q (w 0x13b453c80f501f2 0x114407e8ecb16fa 0xc417b85750502 0x172c4c486bd12a2) (w 0x3f601882f70d16 0x364328c0fb16f1 0xb0c07e89691313 0x1c641cf803105ee)) (q (w 0x6ba07ec3b90e5e 0x2cfc4b3439f865a 0x3f450a80d90586 0x3f601883b90e32) (w 0xee633486750b0d 0xc45088e3513b5 0xa7981fa 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,130868728892618215167950853),(19,936845489248256133),(21,92370050818182),(23,990895282651873413),(24,6235476935654773530676),(31,30830043577577798159638532),(32,12617964804666367746055),(33,886453928013460644046087569431),(34,2271773491464582780496249394085892),(37,9076843046387410083975),(40,113260906021007),(45,7305658333200229924999),(47,12101532530699875262471),(54,11275468937),(55,1071984270166769830),(66,1117016417478754461),(76,8191282194922742087814),(81,1121523314164293729),(88,314474553079777614694311190581),(89,1270064574820999191),(90,126033542186047456325828627),(97,100067639189659),(99,118209647976595),(105,136349911523349),(126,623989788112661917095009361985),(147,9224371956933029240979),(156,8154397711225463095432),(158,32644834507279763912695890),(183,32040223829836485148057604),(184,4612122914324513988628),(185,170159960956102633712227555606666580238358),(186,218259904036963),(189,80273342496875),(195,4990069519723467428909853051265186),(196,1315106070263595045),(197,1315106069726666756),(198,10773348927599370608644),(206,8707908163811694452869),(208,810742502202318980),(209,1026915284316102788),(210,1026919682631049348),(215,32038674285319895036256262),(216,1324114368627269638),(217,1324114369164140550),(225,819750800968704134),(226,1035927981531652230),(228,9224475523229704216733),(234,1049453073729200270),(237,1121520014354006068),(239,1806001728584532012),(242,1040433780048076967),(245,15790975927630359339028),(246,136901480054836),(247,102266259734690),(258,9187451443338951557268),(261,98967322140813),(269,886458763716739078921877053478),(272,1396146124410445839),(274,1387155418165714980),(276,130870278536229392593764366),(277,2810165),(282,837769598330101906),(284,38387453497858540018556983),(301,8892267487367984693388),(312,93702598165064096694820870),(319,1144052860663316666),(321,20272836556412256590050347215369969684),(329,12101573074642400837702),(331,102266796662933),(336,520010942184180885987145490672198227517491),(339,1396214294936739878),(343,31435281412782840919547912),(363,126941712344346214680379418),(365,9298023808193998979227),(366,74357940935336641697374386),(368,76774980764688875326193806),(370,1144046262788087982),(371,9076897086833086128283),(384,8301953676907440742550),(386,869298643609600157),(389,1139514621251829917),(390,3481969),(391,5111771407403501709985383521550468),(395,1139514621721690274),(399,1135012671898681500),(400,314474553079800153585719427120),(410,14462814842529937571886),(415,105015642783906),(416,1148522920622260386),(419,14020088513048594579485),(422,2695479),(435,224307217989731),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(449,11953940565911115702276),(454,116561924366468),(455,125358017388676),(463,2576128482599459764189059174686726),(469,1121523314164293758),(470,126457663250566),(471,126458200121478),(474,272378244514514778272236494870),(476,1112516666678870180),(484,15053020595190753755202),(486,923326993851793540),(488,562996686222671901),(489,932334193106534532),(491,986377388634980484),(492,119860593524899),(498,14020088513049064480837),(501,128452353245149422426816524),(514,13577312604388730724423),(516,13577312604388730724400),(521,1860056472676393039),(522,128452427041132916653998094),(536,123314603042287727034376258),(538,9261373529272213880982),(562,1860118046267129918),(563,981902380739747986),(566,136352328237109),(570,309517654471344368206515503124),(578,990910679573102740),(582,9261364524272049627284),(593,136897654390881),(597,999917878962077846),(600,13614260143428863828028),(617,124826092304153396034289690),(623,76775054650753708889129102),(625,138551351017569),(683,136901345738806),(696,138554573168781),(699,139654688317566),(702,38388006850642805812371511),(706,1062977070777794724),(709,30225580658762184805892100),(721,77078245480477032680243375),(722,563017029335293981),(726,1026939476591943827),(728,9076770979995400183955),(747,71946493676246669305866396131615981574),(748,12987079847173117673559),(749,888879336213870784220666568769),(750,1144045712428351662),(758,14020088513049668362285),(759,13429734148748914294828),(760,13429788191944442740780),(768,1842008532686258180),(769,1135039063399366860),(770,1135039063399366828),(771,1080994217999302828),(772,1135039063399170220),(773,1135037413527748780),(777,108203030288100962167349295),(780,111225861386506744799698991),(783,13503521126143398363182),(791,115464222261428487545389103),(792,1144046262788341934),(793,131957436235919),(794,1144046262788145326),(795,9335097462319832735908),(797,136903559659584),(804,15680241429891399680048),(808,3210116307782828728340),(811,12455173744378326018208703344502408389493180878626616498380820),(819,1909593318791725106),(828,11602029736067659083385934140875356967766721724422),(868,139102919516317),(871,1148553160883421371),(873,9335097462319832473764),(884,7674638263315883761806),(897,138555311251631),(898,9408938487307757568178),(900,1391660119317725204),(927,1751936540138848260),(928,138555176222784),(929,129659803073003585993244677),(930,1787965337157812228),(931,1711498158918287452),(932,1823994134176776196),(933,7748447747163028619411),(934,13134568226422339821604),(935,124521868339641412000743429),(936,15385147558008749203476),(937,7896026205001935413382),(938,139654687866932),(939,124824616366432827151122451),(940,1044962120431878255),(941,1751958533056086060),(942,3547445),(943,8449599696438547423365),(945,3318029),(946,1769972931565568044),(947,128452426897000134244352014),(950,2695449),(951,3514649),(952,3547417),(953,3186971),(954,3219739),(957,3350811),(958,3514653),(961,3318049),(962,3350817),(964,3252517),(967,3252519),(969,124826092160020613624643610),(970,126035017979635242799349786),(971,1783483730447679532),(972,14352044320389790793794),(973,1819512527466643500),(974,1842030525603495980),(975,14499618272979467206722),(976,14794766178158820032578),(979,13134568226422474448964),(981,3350833),(983,73753035317191154129739940),(984,13208440776058035019863),(987,153933104447495),(988,8523404687681584226503),(990,3137847),(993,3547447),(994,14942340130748496445506),(995,129661279064764051601522700),(996,12654961887705280823366),(997,100067437764742),(998,1427699359885410348),(1001,92368775725188),(1006,3547457),(1007,3219821),(1008,3252549),(1012,3023177),(1013,3481929),(1014,1932101420115869704),(1015,1026900988382969956),(1016,1878068121400131634),(1017,14610298737421724516418),(1018,1945622115810689074),(1019,1927607717301207090),(1020,3318109),(1021,3318111),(1022,954843394345042004),(1023,864771401797632064),(1024,1134987379439861884),(1025,2271892347914856037619194541916176),(1028,136901479956544),(1029,136904499298368),(1031,124825649627337670324174870),(1033,29319919527919614859804694),(1035,945879281988109298831693619220),(1037,314470019275912684101796749334),(1039,1143994578694602878),(1040,20605184107796781495978786224519790620),(1042,1080944183911415920),(1046,1580821747216007212),(1047,963850593599782998),(1048,819735405523927094),(1052,8560320698775009263749),(1053,3514721),(1054,1035908187637710950),(1056,1008886589873487968),(1057,810728206269186100),(1059,1032479775865302696979031826500),(1060,3449189),(1061,3481957),(1064,3383655),(1066,3449191),(1067,3481959),(1071,139104865755262),(1073,2271899778577775274351287710793772),(1075,136902084042849),(1076,2271904730338006202848682145497134),(1077,14610325770565971460142),(1078,51177427936563469212387987540404125700),(1083,9224371956933029675165),(1084,136354073264332),(1087,1860053722890649650),(1088,8560329705973257527462),(1089,8560329705973257527465),(1090,136355616923774),(1091,115759333124481663594061846),(1092,4612194980716322758673),(1093,12544348966810663952413),(1094,1035926876180766772),(1095,119998505593084561080893444),(1097,14056927951404959334448),(1098,8855473082259450224692),(1103,3137877),(1104,810733703222796349),(1118,38386863152510234679238678),(1123,1878047778421571637),(1127,1148538865957093533),(1134,604186074354943536047022768325),(1136,66498890031626629103722644),(1138,42208100642531451327920473807355355291),(1140,1121517267924459668),(1142,886458763938104537795170590758),(1144,9408924972110828724393),(1145,9003002017000365129797),(1146,153937466523655),(1147,1121518367436087446),(1149,860283745827127432),(1150,126035128867289459990429732),(1151,262468981064678267941168398340),(1152,12101573076292473487368),(1154,9187550532977523703905),(1156,1121520016703504534),(1158,9224493560170953719986),(1164,15384967400829514850324),(1171,2292182188181463838263381710028846),(1179,4612100396326377136148),(1186,4686035996358532931639),(1192,1491011),(1193,869296994543485073),(1200,172883715272957967578741615770974521040916),(1206,1787965339640979460),(1213,37783433354955438108090450),(1219,9408654724793481052317),(1220,391859900852396085),(1222,1657386792460812336),(1223,1116998822943662096),(1225,1396163717401862163),(1226,609136020754362200886062203014),(1227,314473646385412919117069566022),(1228,170428463505427),(1229,572019281995890755),(1230,103374594950228149008785430),(1232,136349240836228),(1234,9408947481861890392262),(1235,8117490733720444027025),(1236,73752592536779443454517405),(1239,940910600596194861120471334972),(1242,981901280825409620),(1251,981902380337037398),(1259,38387896287282400838008919),(1266,563000536660934709),(1269,1135032458745126981),(1272,309521886228262374873621823536),(1278,314474553079777614144354091056),(1280,16644177985),(1282,126457663250575),(1284,1531279404348096532),(1291,1540287703718486098),(1292,1720444885033271358),(1293,1540282755446382614),(1294,779213455781740692),(1295,114860497212369227316109380),(1296,1144051205892194356),(1297,1720444882952806462),(1298,8301971695703124467847),(1299,3416421),(1300,279807698323500494243930701892),(1301,108313439240333),(1302,1387155418501308469),(1303,1387155418501275701),(1304,3383639),(1305,2810185),(1306,1481735960290443286),(1307,3383607),(1308,3416445),(1309,37783433354953239219109968),(1310,131401304367238),(1311,14093884496544566927422),(1312,1396183508611162134),(1313,12655038443398636167190),(1314,9003056068993060806820),(1315,1531279404348096565),(1316,103374594950228148538884118),(1317,1396149973036736534),(1318,1531274456680013844),(1319,123155772080193),(1320,3383679),(1321,3137917),(1322,309521886228302930912586989648),(1323,1387141674136125469),(1324,1117005970977038491),(1325,139104931807296),(1326,136897519943744),(1327,106115691282594),(1328,13208364209916567396422),(1329,314474553079809160784370073648),(1330,262470492369526738817313333252),(1331,3121473),(1332,140204443664448),(1333,136897654390848),(1334,12950091770787864870978),(1335,3137889),(1336,1544781406935744532),(1337,3121461),(1338,8456732736),(1339,257522661627167870579594682406),(1340,623996739436124701212763922497),(1341,3416405),(1342,2892117),(1343,128105990357056),(1344,3137845),(1345,1391648023146627120),(1346,1720444885033402462),(1347,3449173),(1348,25692699239112873404039188),(1349,8117540287063797440645),(1350,115465033918161135642271766),(1351,9003024538847128756372),(1352,1720444885033402430),(1353,14093884496543291547703),(1354,14093884498192558989367),(1355,1396220893684228149),(1356,3137905),(1357,16980549716),(1358,9335025395928627847325),(1359,13171484234767120597040),(1360,262470492037476332793191841836),(1361,14093884491596093440062),(1362,9335025395928627650708),(1363,72543814246061062355009672),(1364,3416373),(1365,1535760461839351828),(1366,25692699239113973116993556),(1367,2924885),(1368,940872213290266487855325290545),(1369,537330359618613449152261136518),(1370,117110270566547),(1371,959367336481177747),(1372,3514709),(1373,9335052421375286984858),(1374,12101573076292473503812),(1375,7708197100478707247403394881036341),(1376,999919524336812174),(1377,117661570228391),(1378,115465033918152339079282710),(1379,990895282651824275),(1380,1715904446934171668),(1381,4612235510911798231069),(1382,14056905430107817787460),(1383,1391681012522254396),(1384,6493961058811382923397),(1385,3121463),(1386,314474552304843223513463930918),(1387,11437553318590417354790),(1388,74357940935341591244529842),(1389,1400688211777126460),(1390,136903559749718),(1391,1531292598621872157),(1392,3449175),(1393,3137879),(1394,12618144956902162350135),(1395,3449161),(1396,3813571725788028250200155760373684982306095108),(1397,15053034108739421585474),(1398,623995533130310267332200071364),(1399,1855551774141546556),(1400,623994323909329235074650570885),(1401,1387141674270367780),(1402,1878131345130995772),(1403,11990861078954968186946),(1404,13134635782615975370788),(1405,12618469232568678670418),(1406,2793801),(1407,37783433282889047305846804),(1408,136354408882380),(1409,38388006967745192619638820),(1410,12886179937),(1411,13208364209916567371863),(1412,1396149973036736550),(1413,13134568226422340083780),(1414,75566866777478066511241399),(1415,1724931989905834064),(1416,3121495),(1417,3514711),(1418,2810167),(1419,990910679572709445),(1420,16711589985),(1421,11437553318590417379366),(1422,76473634987712128990462130),(1423,1711437685778513980),(1424,990912327162503316),(1425,1026926273861558336),(1426,117661570228358),(1427,136902151159862),(1428,136901411995702),(1429,136903560536150),(1430,12101573076290661130248),(1431,3210116308882340356116),(1432,131954281152609),(1433,105565196656692),(1434,105565330874422),(1435,9371959420870940672028),(1436,1531274456680013877),(1437,116561118240852),(1438,117660629868630),(1440,1148555905367113890),(1441,28412966863738020437475350),(1442,3468379737511575330854),(1443,1144031964371361887),(1444,14020088513050473668653),(1445,12886278241),(1446,3514697),(1447,38388006967726499579748405),(1448,9002984002601855197205),(1449,881501563393400308432514744324),(1450,139650862661729),(1451,1121512866789990484),(1452,136903425531988),(1453,1531279404817883156),(1454,1531279404817883218),(1455,3121493),(1456,40546159957512829663711936759556907028),(1457,114860497212360430753120276),(1458,11400650838089163833364),(1459,136902151143476),(1460,1121521662883037248),(1461,13208440776058035019846),(1462,9187541525778134745284),(1463,27808430157955459302195208),(1464,1026913082406740077),(1465,75566940623001156706558099),(1466,7084252354570109820981),(1467,999903583431532694),(1469,1026919676791791668),(1470,563000536660975669),(1471,1026920776303419446),(1472,1531305793096949828),(1473,1950092727203282982),(1474,981897982156111924),(1475,2531609),(1476,32644834507279762436161544),(1477,990895284665163916),(1478,9408915964910768808070),(1479,105562780737600),(1480,62871226962396630691676257),(1481,981897982156210240),(1482,7084360464604760604757),(1483,122055791108238),(1484,37783433354950489835978772),(1485,936845491261546632),(1486,7708197100478707265419444872773700),(1487,136902084042816),(1488,102770058244436240212721684),(1489,1932101420115869764),(1490,851279847053607069),(1491,14020088513050473963612),(1492,1387155418031472676),(1493,138555176222817),(1494,999903581418209427),(1495,26297162157928486757777430),(1496,3210102802481504755750),(1497,9076811516241478590614),(1498,14020088513050473570349),(1499,1400667318371532822),(1500,14093884496544566927454),(1501,8302025743849005637831),(1502,1400652473018236948),(1503,631424986976148929156377723030),(1504,228699895136264),(1505,9002984003701568995476),(1506,37782326446705681365180436),(1507,3137893),(1508,314470926191642825358326612016),(1510,3137895),(1511,1121523316177813670),(1512,8117414164280441471121),(1514,314470321470415540720478142508),(1515,74357239914028594649227462),(1516,9076811514592278274246),(1517,923346238124040346),(1518,3468402264857574031380),(1519,9003074083391569952837),(1520,102767107247278954608328724),(1521,4686035991410395021341),(1522,4685981958110806671377),(1523,14094708658021262041135),(1524,108211478896886720403791879),(1526,8781695141208258961583),(1527,9076843046387409543207),(1528,279807698323500495343442067494),(1529,13171484235866900856880),(1530,108203546882508916916019270),(1532,14020088513050473963580),(1533,1540347076876484630),(1534,76472675441738631538253972),(1535,1080981565830127687),(1536,104463672131679),(1537,314474553079800153584981114928),(1538,1477288986652835848),(1539,12101573076290526912520),(1540,9408911461862038323366),(1541,75264192600716641195188359),(1542,999903582626168977),(1543,1144034165945630846),(1544,13208364209916567396390),(1545,8892344050210917417096),(1546,8781650092566125265041),(1547,4686035992510107975709),(1548,314470019275912684102266372134),(1549,9076870068535266418886),(1551,6494033123002691993736),(1552,9261364533069014925476),(1553,779215654804922503),(1554,107599010140684363347304516),(1555,208924121587772),(1556,14020097521898996146236),(1557,38085074315869460290191404),(1558,123314344747336099095494722),(1559,68916889244808477129744541),(1560,1711436584052031547),(1561,136353871487108),(1562,1720444884831576111),(1563,1108005919353659542),(1564,1139542110049312935),(1565,1396146124343336982),(1566,1711436584052072507),(1567,1004420927289540672),(1568,13208337187768912715823),(1570,881516070503235683983752314957),(1571,9003002018100078477460),(1572,114861087508177387602190381),(1573,940942028867007175288410374204),(1574,12101532540046328512520),(1575,108312969494662),(1576,9076766462650871070886),(1577,972895727079120967),(1578,1603340298196131908),(1579,1720444884026376251),(1580,66800826171962781559038094),(1581,1085481321462112396),(1582,1085494518219399313),(1583,15053047628335000698926),(1584,74357830281905344559374511),(1585,1711471770773463132),(1586,9408947493957323702462),(1587,9076798001594171441302),(1589,1139547059999326365),(1590,626471413061253001856599474333),(1591,9150557956290641444996),(1592,12101532542244747280389),(1593,73752887684684622807072900),(1595,1026940575633998021),(1596,604183655986736918782690312340),(1597,2941239),(1598,122408425186410819356295234),(1599,72544293960510362747117716),(1600,1004420928095387712),(1601,77078245480477032680317118),(1602,1080987069898653895),(1603,9076798001593969721415),(1604,609136625549340423124380074134),(1605,38385793119740276307787798),(1606,1711436585126035547),(1607,9002857887516692086932),(1608,609136625549358428175966994566),(1609,1589821251701473300),(1610,69823657410009289765077124),(1611,8117490733720443977873),(1612,936845491261546636),(1613,792713258406576263),(1615,1144046262788169902),(1616,13134644787616005505101),(1617,8449563661043385147557),(1618,11437445232199360462895),(1619,421967749342159459622661963987299036446724),(1620,515041091276020755919761637440),(1621,14093884496543895789647),(1622,616568497283720817802066059390),(1623,9408961004756541432034),(1624,14020088513050138124341),(1625,40546017948455235769150623125876261015),(1626,1585329197751713884),(1627,314474553079800153585719410768),(1629,1544804499364626494),(1631,2535581006341135292622127065735221),(1632,855780146803818641),(1633,609136020532996765652402487430),(1634,1612350795918622799),(1635,756687760325156996),(1636,73753367372096930460377261),(1637,11363649242107861958661),(1638,9003074085041173471396),(1639,1121526065091354820),(1640,100616589467780),(1641,9076770979996407218326),(1642,815243902068105350),(1643,959366237707739270),(1644,9187519006128649724039),(1645,1540287703718486038),(1646,13577600837514064396392),(1647,1121527164602982497),(1648,14093884491595489370191),(1649,6936846556150277352341345514569732),(1651,14130714927699797540944),(1652,314473646385435442613838397520),(1653,1477242807164370961),(1654,38387564205347330027282440),(1655,272378244514514777173261467656),(1656,1616862093402554430),(1658,881516070650823149021578166292),(1659,13134590746619634556964),(1660,1531276106215890964),(1661,1540278906820018231),(1662,75566940623003906559590578),(1663,15237433991081509568534),(1664,1387141674270367764),(1665,9003002018649834406021),(1666,9187469459386929922181),(1667,7674768869354344947848),(1668,8892253978219175354504),(1669,103670074941846170930438166),(1670,1896066026362781764),(1671,345767763420896643920314722378559115280534),(1673,11363577191111095369757),(1674,8523368657784919343254),(1675,1067452079008948356),(1676,9335178530960543547549),(1677,7859069666459330330756),(1678,1544768760739938326),(1679,257522057164172478927826354196),(1680,9076770979996205965462),(1681,188023401275411),(1682,36875853429412795251048468),(1683,9002984002601856114836),(1684,13208377724013984366662),(1686,8302007727800557535380),(1687,1950087779065298964),(1688,9076798002144061571207),(1689,1121518367436087431),(1690,11363757346092111814709),(1691,5152341178370962201361577613508743),(1692,9076838537839242788999),(1693,604184865318429938479590047876),(1694,71637304344289428509073540),(1695,9408970018003512787175),(1696,557135889458781340596358414471),(1697,1130525566757953671),(1698,15385134050509878386741),(1699,73752777004220180549836948),(1700,1855516035382657060),(1701,9003002018649833898131),(1702,3800443658184346230804),(1703,9003051565391419875492),(1704,25692699239116721896177684),(1705,8302034751047790600349),(1706,11437553318590417354774),(1707,11437553318590417379350),(1708,11437553330685716389941),(1709,13577312605488242237457),(1710,1135039063399170237),(1711,9076798003793396162710),(1712,8744765618765524730012),(1713,7932955736241568268438),(1714,126035018141776923609833493),(1715,1139534415213011140),(1717,1148518522240155798),(1718,864791189852258327),(1719,13208364209916567396439),(1720,8301958157414907936913),(1721,1144046262788145329),(1722,9408911461862038323398),(1723,71939646596776409689276550),(1724,77078356151936474907336882),(1725,2576128490155799620174094440783916),(1726,604186074354943536044875022504),(1727,59243416400319521383055493),(1728,1040457421293019305),(1729,15089819494550180372486),(1730,1860038328989499447),(1731,2793783),(1732,8560068465856640852101),(1733,15385147558008279416877),(1734,115465033918153988346724374),(1735,1540282755446358035),(1736,9335097462319832539309),(1737,15975452360722967052326),(1738,4686022490505305563183),(1739,11474446838077608960055),(1740,73753035317191154599231637),(1741,9261373532570816012438),(1742,14094316844858177626215),(1743,14093884498193632993367),(1744,12544348973408069525524),(1745,7870515798429769397531877688434732),(1746,131406002446470),(1747,74357498236005668575559814),(1748,4990047236500344315675665480597638),(1749,73753035317191154398240964),(1750,9003002018649833898067),(1751,1148554810352263394),(1752,131957302001805),(1753,9261364524271848161428),(1754,936844941103079560),(1755,9224227824150620070045),(1756,1121526065091354693),(1757,9187451443338950516757),(1758,311992929976338370547801489474),(1759,1540287703248683030),(1761,13134590744420476936269),(1762,15385147574503101579341),(1763,1148555359436914863),(1764,76473782561670216627486877),(1765,9408852905719624155286),(1766,13577312602188096593959),(1768,1040455223477985427),(1769,1720444884026613847),(1770,2576128491667288936085707345477676),(1771,1878056575655444533),(1772,1013429776952729733),(1773,1022438075987951764),(1774,30830043577577798159613956),(1775,12876304794493026664514),(1776,1747451633954234372),(1777,76775645023141753464930473),(1778,14093884489945752133694),(1779,314470926191642827008533577776),(1780,136905774579814),(1781,1008926177124515936),(1782,17614319690375003757757909580850020358),(1783,20771398479259925572409333558976823340),(1784,1067474069576982676),(1785,2150173130585465956269840052797468),(1786,549710667369995814319500083332),(1787,435612606965043340591911241923478046261254),(1788,247617931981227830882779701269),(1789,8560329705974398263431),(1790,119687567288493311217205314),(1791,13503521126143398363185),(1792,262470492295739758674184388614),(1793,1396163717401862194),(1794,1396163717401862197),(1795,1071983720276615337),(1796,117661570228361),(1798,9076870068535266394247),(1799,9076901588234025877654),(1800,14093884498193834369086),(1801,75264118773202451481403598),(1802,2535581007852476998544656895000622),(1803,13208364209916567281715),(1804,1013430876867567824),(1805,12101532543345400348740),(1806,1860038328989442086),(1807,1013428127954239645),(1808,116561924366485),(1809,15385134050510213890067),(1810,126045163959114853190877234),(1811,12617996332616565317651),(1812,1950141655940522034),(1813,38386973832966430800666646),(1814,9187491977934352736390),(1815,13208422760010325221463),(1816,115457101795693092269465647),(1817,1540300898462031959),(1818,563003285440045109),(1819,8707908163813708046500),(1820,1711436585126027349),(1821,1387207095547764772),(1822,18777597050402363529304283675741339692),(1823,32644834507279763577151541),(1824,309521886228302930912587030620),(1825,1643872141999194156),(1826,1720444884026400827),(1827,945889557857589533980372901967),(1828,14020088513050138288205),(1829,1842020080779714564),(1830,1711436585125765173),(1831,117661570228375),(1832,14093884498193834369118),(1833,11806479219254303899693),(1834,13577312605488242360365),(1835,626472621544323758562007556244),(1836,32040297616812779986280454),(1837,500916249433730844350698202408922258997276),(1838,1477237858758156356),(1839,1013431976379195575),(1840,14905541226988472623148),(1841,7748766872050630666602952947974206),(1842,945894393560867997995703517246),(1843,15385147574503235821645),(1845,13208620918393929523270),(1846,8117454704923425013893),(1847,13208422760010325221414),(1848,945894393560867997995703713830),(1849,111225344837124888371527727),(1850,13208337187768711503919),(1853,119989023840511190087385094),(1854,8195039304452742415694799407947820),(1855,115465033918169381509677135),(1856,2515281263158786803703400460992540),(1857,15089941082393800966160),(1858,1531279404482338836),(1861,111230030337156604477898832),(1862,14093884496544365289527),(1863,103375702624076647056457748),(1864,855786744074911886),(1865,15089828512196003905557),(1866,2150158273491163044394182490865668),(1867,8449424029661579591814),(1868,307041168638452088749129302044),(1870,11363649248705133256724),(1871,1531279404482338869),(1872,1711436585125814331),(1873,262470492369558261266127536146),(1874,74357498236005667501957255),(1875,227056332455986),(1876,123315119627687931564097602),(1877,1720444882952626235),(1878,13429788191944442880044),(1879,119688268305299409180672066),(1880,9003096605238333579460),(1881,76473302878739515617616004),(1882,17614218290707897049534109230584750124),(1884,981897982156128310),(1885,1135026966690889852),(1886,1035947774888738918),(1887,1540340479806816278),(1888,3800484193329906098198),(1890,9003096601389706879145),(1891,119860593524904),(1892,1148522920823586978),(1893,819754093932625941),(1894,14020088505352482988085),(1895,1387176309222187044),(1896,32040297805993102333558828),(1897,14905446628856040955950),(1898,756690507694350397),(1899,1008905279020638229),(1900,1540278906819895303),(1901,13134550211474074664996),(1903,107599010140684363212816420),(1904,1040457421158785193),(1905,311998672742916423160309596226),(1906,42041297915283468415186856136252915845),(1907,792729751416569992),(1909,783720904035377307),(1910,76472675441733133644497041),(1911,465562772287832854860998648845845125038098),(1912,1148540514217754688),(1913,42041825401551738299404656300812058772),(1914,981897982155915292),(1915,767611684168092490135570333702),(1917,2028411816040262799992341643018246),(1918,1324114369768120326),(1919,1144050660901650557),(1920,6641507992001781465140),(1921,1878056575655624724),(1922,619027450555899340452879679642),(1923,1842018981268070406),(1924,56494339979131811446129349467662991366),(1926,32039855016569794759639046),(1927,12101532537847171039300),(1928,14093884496544566591535),(1929,11363685274753373192237),(1930,67133762608537995128238390456628027445),(1931,67102135280663800927461526),(1934,2535563671855448907461399987404804),(1936,32038895686787773938122796),(1937,1315106070867517444),(1938,21103644603739338064692769609220243462),(1939,136351724003460),(1940,616568497025439369822693802118),(1941,5152341178370962201361576002699430),(1943,14942254549157745410052),(1944,2515281263158786803703399991230492),(1945,8855513642150263242906),(1946,9335097462319832473769),(1947,12282306612),(1948,16644177929),(1949,74357830281905344559308966),(1951,1117016417277452433),(1953,16644276289),(1954,1117016417613070540),(1955,136355616923772),(1956,168797668312490710580357389383408701423644),(1957,38386973832974677137874966),(1958,16644178017),(1959,129669839200694831606317076),(1960,1400667318572466196),(1961,999896435800588430),(1962,121510263562372),(1963,16644571292),(1966,73753035317191154599231620),(1967,7748489605220487460358430080843838),(1968,945897415875457571913424764975),(1969,262470492295739762522475110406),(1971,1873531533537984534),(1973,56660919466156982541667532699672698900),(1975,1002799137054100239357063610372),(1979,1013431426018943123),(1980,475423987851778368208980582452),(1981,14093884496541143916583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x304259fc7e70525 0xb0c53c4b7999e2 0xcac2058ee294f3 0x28c47028a1b19f6) (w 0x3ec51787ad146e 0x262c5be8a7912b2 0xc417b80fd08a2 0x277253cc0311c6a)) (q (w 0x3f453c8bcb82d6 0x29e6384828a81fb 0x22aa5e9c2070c11 0x69c15545d78bae) (w 0x2ed46bd86fa97d7 0x14dc4488e671152 0x203c40a8b130a72 0x183c6df89d7072e))) (q (q (w 0x33ba5fbc6bd08a2 0x3ba60ec60f072e 0x310e05b810f000a 0x1f0c2098d7b1c09) (w 0x204440384fb09da 0x2f845cc8c6985fa 0x11442ba85e102e6 0x31d635e80d912d6)) (q (w 0x2a8264ec571028d 0x11ca65cc4fb09da 0xde40b98b9918d2 0x1af406c84510bc2) (w 0x1743f88bc082e7 0x5fc3ce81d906ce 0xcbc19881a705fa 0x38141558a2f044a)))) (q (q (q (w 0x27a47a887090b82 0x11445fb89f502e6 0x9a435e899f01b2 0x284c4b281738062) (w 0x1c841af82bf1416 0x2f06078897f0e6a 0x69c7948057179d 0x25d47a885730556)) (q (w 0x123c5fb8c7512ee 0x9a44b580d901e2 0x25f44c1894f0062 0x1c6439782c30d62) (w 0x2f0607e8bc10e66 0x31a64b982cb13b5 0x5ca5e0c0fd1782 0xafc4b280fb06be))) (q (q (w 0x1c8450987351416 0x32f617f8be282e7 0xc020b9c17312fd 0x161c2c18bcf07ee) (w 0x15cc19181a702fe 0x25dc70282ab044a 0x2fdc4ba8f510e12 0x32f446280d918ea)) (q (w 0x3ec134896b08a2 0xb0c4a786b50d66 0x1c64397897d1306 0x3f401881730e66) (w 0x2fde165897282e7 0x3f45e0817318d1 0x5cc52e8a1082e7 0x3645ee417381fa))))) (q (q (q (q (w 0x2f0650884f30a66 0xaac634c21f1855 0x259265ece0518eb 0x2f04672c0fb057e) (w 0x30aa5e0c97f1426 0xaac2ae82fd1b9a 0x33be1348e05145e 0xaac615855d1b99)) (q (w 0x9a407d8e0517ba 0xafc49b896505fa 0x2f04379871f1416 0x204440687c3061a) (w 0xc422880d908e2 0x284427980fd12fe 0x390c2f7455d82e6 0x30ae161894e9783))) (q (q (w 0x14cc06c8bdd01f6 0x13cc2ae80311306 0x33c60b980fd1302 0x1572677ccef129d) (w 0x33bc50d4cf38586 0xc34679894f01f6 0x20343e1875d1462 0x3642388811100e)) (q (w 0x33c4379871712fa 0xc4228898109e6 0xb2c2ae817301fa 0x1e0c3cd40fd8aba) (w 0x285c32d87c882e7 0x14cc2aec9d7072e 0xd0c5bb47c98c1e 0x378c1a282b896ef)))) (q (q (q (w 0xd244b24cef8372 0x11c453e855e99e3 0x194617b865094fb 0x2582679c1250281) (w 0x3642288d510cbe 0x344617e8c6892c3 0x2a8a695c69f1e51 0xe443ac4bcd979a)) (q (w 0x162c00d83be8eb3 0x354440682f30fd6 0x162e1348aad08e6 0x2ab66c184330791) (w 0x3ab41ef86f50c89 0xf2423782f30fe2 0x3a8c6fb8df910ca 0x1f5476c84991b06))) (q (q (w 0x1f0451b830d1626 0x1b5422882a90f7e 0x14e4195826901fa 0x33c53d8aa90a6e) (w 0x1fa43224d698062 0x1bd46e7c3bb1b83 0x11bc3f883e707be 0x360c70083670792)) (q (w 0x11446b480ff0926 0x29ec29b853904d2 0x373a37ac031019e 0xf2423783e707be) (w 0xed407f8d831c02 0x33c37a83970c1e 0x14e4195803108a2 0x3a0237aca7b0a6e)))))) (q (q (q (q (q (w 0x1fc6239847106e6 0x1b542288a7b0dea 0x1bd629b853901fa 0x38041dd8aad0b15) (w 0xaa44c98ed90926 0x1bd43dd87e7102a 0x9a422885390a6e 0x11c22c5c32b0062)) (q (w 0x29ec68984731e92 0xdfc6f646f59552 0x11c4410849886ff 0x29ec5898d1308e6) (w 0xaa43dd87c11552 0x7ba410c26908a2 0x9340f74993811a 0x347450d4aad84aa))) (q (q (w 0x1cb429989da9a27 0x347636a897f14ea 0x19343258617124d 0x14742b5842b06ae) (w 0xbb440688d7061a 0xde44b0847305ea 0x11442478469097e 0x347429580d9133e)) (q (w 0x14e43948a0b0062 0x3f43898a130a6e 0x197c141867892c3 0x9b41bf82838cc6) (w 0x1e5c2f186188cf3 0x332c30087450792 0x204417982ed0eba 0xdfe1bf84731aa2)))) (q (q (q (w 0x1dac40a8041022d 0x25844ed404181f2 0xe446c089f492c3 0x1fc26b4c4991b7e) (w 0x25946b4881514f6 0x267c36a84510b16 0x282c0188d1d01b2 0x284c29b85390e52)) (q (w 0x27a407e89db0e26 0x4ac7a1458b92c2 0x162e07e8d1d0b16 0x2ea24b0c7491cc1) (w 0x2ea606c828b1df6 0xefc219806314c9 0x11cc40687eb0776 0x299607a84511c02))) (q (q (w 0x2992677c6ad19dd 0x3644cf858b0926 0x14e43948a0b0062 0x276c3898a130a6e) (w 0x584798458b81fa 0x10453d847308e2 0x284c29c85370b16 0x1b5422889db0e26)) (q (w 0x3f468e80d9133e 0x5ac68e40418062 0x39f2020c0fd0082 0x3cc428386150ff2) (w 0x286c78188148b17 0x299601880d908a2 0x19e437a887306fd 0x209c0b0850686ff))))) (q (q (q (q (w 0x11cc23883811c96 0x192a283c0d908a2 0xa2c7238de506a2 0x1d745188a51061a) (w 0x141c4088807101a 0x3e41bf8615078a 0x1b5406c8a6501ea 0xd46228803101fa)) (q (w 0x103c0d982430451 0x1254574879b1cc2 0x1d74570878d1d3a 0x22ac45280030e92) (w 0x9ac14186f90702 0xf1430a83510cbe 0x3f436a845106fe 0x3d407d803101b2))) (q (q (w 0x1bf20d9ca6501f2 0x294474e8ccb12c2 0x3a7c40888070eba 0x1b0c07c80f501b2) (w 0x8a41bc82828453 0x114453280f90366 0x205a0d9c03101b2 0x3cc42c5861505e6)) (q (w 0x29ec454847307c6 0x1c2440a8b1302c2 0x3642288a1b17ba 0x2a8c1cf8e708453) (w 0x12541c88d8113ea 0x201c518885114a2 0xa2c23982f305da 0xc406c84511752)))) (q (q (q (w 0x1ca450581b313d2 0x1c4c509872d12fe 0x267c02080fd13b6 0x3ec4b280f901ea) (w 0x28c455c8eee8507 0x267c22887ad0f6a 0x275c4fa435181b2 0x99c32f8cef06ff)) (q (w 0x3d44b283510506 0x1b5411480f101f6 0x282c0d989e90062 0x284c396897f0e52) (w 0x10407e89db0e26 0x381c4b24229933e 0x2ee4549860d13ea 0xdfa141c6c31ba6))) (q (q (w 0x3ec1c889651b02 0x29ec5708e8f092a 0x22ac45188a50ee2 0x27a411486c30506) (w 0x284c4bf8a0b0366 0x276c389872d0e52 0x3644cf80fd08a2 0x1f320d9c0410062)) (q (w 0x3aac0fc83030662 0x25944c48a43044a 0x2c4c3ae88a9057e 0x25fc53a8a1b103a) (w 0x8a60b186d502d6 0x25940b582bf12fd 0x1040d9822901f6 0x2eba020c0fd0062))))))) (q (q (q (q (q (q (w 0x276a0d9c1ad0742 0xcac41042838e26 0x1d7451743038a6e 0x286c6898353103a) (w 0x3a621a8c0fb04d2 0xb4e169835383f2 0xc0a1bfc2c30081 0xdfc4ac80d901f6)) (q (w 0x262c36a8a5d0062 0x3f4392870f13be 0xd4452e439f8082 0xe7c1bf89590daa) (w 0x3f402087250062 0x1b5429984a286ff 0xe7e1bf804101fa 0x19121e2c1210289))) (q (q (w 0x5ac1bf440f90e2 0x5fc1b88d4e8947 0x29ec112847317c2 0x286c40e88150eba) (w 0x25dc1618d6d129e 0x25f406c84510f92 0xe7c36a8a750e46 0x1c9c018868906fe)) (q (w 0x3f602084a301fa 0x15721bfc7c31aad 0x18041b3439f8c1e 0x3544692837b06f2) (w 0x6ce07f81b286cf 0x2eba251ca5f02ad 0x16ac2d481a70722 0x109421382e08a0f)))) (q (q (q (w 0x137c5e7455d8c5a 0x18d411b823b047a 0x369464844df8aba 0x162e16089128abb) (w 0x11ba33cc1211439 0x11be27386ed1b72 0x4940f7862d1725 0x50c03e807b0246)) (q (w 0x23ac66f846f028e 0x1c9c48a446f94b6 0xb2c49246f581fa 0x25da37ac6f512f2) (w 0x16ec37a47c98b72 0x310c23747cd92fa 0x205426f88b314f6 0x262450d816905d6))) (q (q (w 0x123c234894f01f6 0x337c14086f30ab2 0x58c46287cd12ea 0xb0c39184510a66) (w 0x11be3938977122a 0x25f226fcc2b1229 0x1bd423787230b72 0x2e7c499446f8e4e)) (q (w 0x1b54535872708de 0x1bd65c3811688df 0x682237c46f14b5 0x24c0f747cd8412) (w 0x160475985868127 0x16ec50548178d22 0x1542d7482193d2 0x258631585aa904f))))) (q (q (q (q (w 0x27a24c4c8370abd 0x3cac2d74a1b8b0a 0x8947918a2e94cb 0x2ba66a2894294d7) (w 0x276c4958ce50451 0x11bc4ff89491a3a 0x11bc49582c50e5a 0x7bc0f289608453)) (q (w 0x8a44bf49618d4a 0x188c607422988de 0x94c5cd446f8c42 0x2e1e6db81ee84a7) (w 0x1d625cfc0050341 0xd0c7644be1834e 0x30ae5288a928687 0x19ec3658c6103dd))) (q (q (w 0x125407c8f249887 0x339675184510932 0x22fa677c33f02b5 0x16f46664d1382c2) (w 0x3476109813e999b 0x9925f9cbf319ed 0x8be05780a7045e 0x1bc42fe833f170d)) (q (w 0x34963e28e60970f 0x3d613680f514f1 0x205a53cc0050ab9 0x35a60028817871a) (w 0x16ac2d481c11649 0x37640134d6d8c6a 0x36de0b5891e9b07 0x8a23a7c37b0e9d)))) (q (q (q (w 0x1c9448f8db982d6 0x378e3158bec9b9f 0x24aa6f2c6111c79 0x13842334ded9b9e) (w 0x2c3417480c5818a 0x2a0c14542e984f2 0x370a270c2690656 0x1ab46304a838b76)) (q (w 0x23fe1b288fe98c3 0x384a2edc5b50bb5 0x1aac6444dc3896e 0x2f1627e8bc49913) (w 0x249a6fbc5cf1c29 0x17446f249278b9e 0x86e0d5821a9bcb 0x9c24ebc5b913ad))) (q (q (w 0x16e41cf40018002 0xe7e2178cec84e3 0x2fca11cc32f0471 0x1a445c34bf38b6a) (w 0x26364c68e5a970f 0x3b92676c6751de5 0x16dc6b74df98012 0x2e1e1858b869adf)) (q (w 0x247a676c17d19d9 0x198c5c14e018e4a 0x183c5518c191156 0x306620b85a89707) (w 0x1c3c705c16b13bd 0x3cd40f74e138452 0x2e1e5c3867b0d96 0x1fd270ac38d0b09)))))) (q (q (q (q (q (w 0xc0c3e185d50ba6 0x114413483511c0a 0x3d2c14f89510656 0x584460430381f6) (w 0x1fd63928e1286a3 0x36e4709c72512b1 0x1c9449e4db98586 0x36e414f83031ef2)) (q (w 0x1fd4114834f0daa 0x1fd66e782c91b9e 0x284a6dcc719125d 0x23c6478888315f6) (w 0x2bee0dc86ad1a1d 0x343e339867f0571 0x29626e7c5411e89 0x373c0ad8157012e))) (q (q (w 0xd146878dc90bf6 0x235c28e8b87036a 0x25e48382eb05ea 0x8a40dac16b13b5) (w 0x282a52cc7f505eb 0x1042dd8b878e52 0x339271ec7f513fe 0x354414586c30456)) (q (w 0xae407a826706ce 0xcfc01e8107012e 0x15cc2108f35164a 0x1ab40dc8d811c0e) (w 0x267c228848f0b1a 0x8a402085b3120e 0x27a43898a1313fe 0x16e45c340978fea)))) (q (q (q (w 0x296471e809713ea 0x27fc6f680411292 0xa0c50940978fea 0x1b54181816b01eb) (w 0x2592181c2290fea 0x1fd44a48303012e 0x23c471e89da812f 0x201c4fa8a0b1462)) (q (w 0x27a450485b70b76 0x259404b866d0d22 0x37b402085b30606 0x1fd44a489ff08a2) (w 0xc0e33d86f0812f 0x259449582bb012d 0x1b547a343678fea 0x29663fa892a91e3))) (q (q (w 0x27fc2dd80311255 0x303478b4b878502 0xcac45e4ce5867e 0xd9c1148a1301f6) (w 0x284c2998d518fea 0x23c271ec7f513b6 0x1fd45058e3d0fea 0x167663d859c91e3)) (q (w 0x354432b8f6b08ed 0x16e44fa8ee106e2 0x2e1c4f4892b0082 0x27fc22886d511e2) (w 0xd9c1958097133e 0x15643fa8a130452 0x1c4450543679c7a 0x323a32bc7f506ce))))) (q (q (q (q (w 0x1b4c6cc89610612 0x27a44fa81970ae6 0x1042d985bb0b72 0x27fc234865714b2) (w 0x25c34a87f5120e 0x1b0c550404186ce 0x29dc3318bae812f 0xd2c2d1436781f6)) (q (w 0x18a465745a38aaa 0xb8232bc5730b7e 0x10fc43c46959ea6 0x253406c8f788da7) (w 0x37b4161870f01b2 0x10476b8229069e 0x1c466f682c90e4a 0x1c4402080d91291))) (q (q (w 0xbd638882f48feb 0x15ac45b83f30da5 0x51c09284bf02ce 0xcac45e852b0286) (w 0x147407d87131426 0xaec06989650632 0x1040648469091e 0xbd411487111bda)) (q (w 0xcac48940418fea 0x243c3108c0881a7 0xdba114c17902fa 0xbd600880150016) (w 0x276a369c0f11aad 0x61443647118e52 0x24aa3face9d0522 0x15aa436c16b1c02)))) (q (q (q (w 0x117c55248bd887e 0x202448948f181c2 0xd4242486d90da 0x29de1c5883914b3) (w 0x51a436c86d1255 0x29a552c07701ce 0x2e1e09281491bb2 0x1524604c08f02b5)) (q (w 0x56c20c80ac991f 0x5ac4bf4d51811e 0x284a71ec2c31bdb 0x38f44364d8d9b1a) (w 0x8b611681ee9c7b 0x21b471e82c313b5 0x38f459a89589c7b 0x7542228dce9c7b))) (q (q (w 0xc2c18d808d19ca 0x6e43568da89c87 0x391e21986449b53 0x140738ced1b51) (w 0x36d46b64ced8372 0xae464785650d06 0x308c033833f19ca 0x1ab455b8ced1342)) (q (w 0x1c4c28b89070372 0x26e42478f430e52 0x1041618167116e 0x35b6592806e99db) (w 0x15a41e58db50c6a 0x15cc3788d030c0e 0x3624034867b0d02 0x33b40838f271b52)))))))) (q (q (q (q (q (q (q (w 0x6e42478167116e 0x1ca438989b90a2e 0x36260208a9b0586 0x33b61618ced12fd) (w 0x15a46da830b1e85 0x36a403486811a06 0x22dc67681071e4e 0x241c2478d8902ce)) (q (w 0xb0c4bf89b90a2e 0x752676c0411536 0x308c0448ce50aca 0x1fc19f8d0e83ab) (w 0x39c63f81470de2 0x1fc0ea89a080ff 0xb0c48381b9156e 0x3d0c2e087290a2e))) (q (q (w 0xb0c4dc8167116e 0x36ca03fc0411536 0x31fc0a386f10066 0x3d0c0eac51701ce) (w 0x1ca44dc807f1e4e 0x10454d82c30b82 0x3d0c4838e4280ff 0x25fc03f8167116e)) (q (w 0x39c6fc407f8586 0x3c9c034816111ae 0x33b40b388b700fe 0xb0c4bf89b90a2e) (w 0x1c944b2407f8082 0x1fe4368e3d00fe 0x1fc15f82cb12c9 0x66441c407f90da)))) (q (q (q (w 0x1474464486d8ae6 0xdac4414ab78a2e 0x1dc5c3488386de 0xdd421987c6970f) (w 0x178c72347c78bc6 0x1fca676cdd30792 0x125c44784571506 0x36261f6838e9a1f)) (q (w 0xae26fcc7750239 0xa2a71ec34104f2 0x11646ee426b84d6 0x391e5f08a8c9c87) (w 0x210a72dcae519fe 0x269c3034e6981c2 0x9340f78c6d0246 0x384563460784aa))) (q (q (w 0xa7c39282ce934f 0x1c944bf4ac780fe 0x15cc7958bce9ce3 0x1a7c0ec824d0c0e) (w 0x6ec0ec82610b8e 0x2a944d388410c0f 0xa2c14682eb02fe 0x2aa429185c711f2)) (q (w 0x1eec4ed88b5119a 0x2a6c6ab816b02c2 0x17437982690082 0x1ffa73bc0fb022e) (w 0x5fc55289a70c0e 0x23ac145828d05d6 0x390a303c5230b8e 0x361467f84970662))))) (q (q (q (q (w 0x3ec14f89511462 0x390c3d686069c87 0x25cc4598533160a 0x2a6c2c68e7712fe) (w 0x17437982690082 0x26b2303c0fb022e 0x18c03286071676 0x3ec020811700c2)) (q (w 0x2b943ac8a8c8c0f 0x25fc4b985c70a66 0x29441558d57034e 0x181c3b48a371462) (w 0x1fc13480fb158e 0x1d66392885e8c0f 0x276c563c70f13bd 0xa7c1674e7782d6))) (q (q (w 0x181c3ac8e76859f 0x181e36a860714ea 0x3ec5188a511cb5 0x22ac37e47598a66) (w 0x3bac0ac4a758f86 0x112c20d8419047e 0x294056807d0e56 0x6ec611808914be)) (q (w 0x2a944d3825d1342 0x235c45b83130a46 0x45c02e816302d2 0x1044dc890701f6) (w 0x390a72dc72d13b6 0x170402389e91996 0x28c43ac8cff15ca 0x396c3b587691552)))) (q (q (q (w 0x3ec2c689db0a66 0x276a72dc72d04d2 0x1c545094e7782c6 0x181c1658e5b1cf3) (w 0x5ac49e460780fe 0x252416587251266 0xa7c16646078c0e 0x24aa03fc60700fe)) (q (w 0x1c9c03f46078c0e 0x58c45f407f8c0e 0xbcc12284e08c0f 0x396e023849a85e7) (w 0x19cc33d86bb1ebd 0x36a402b8afa9cfb 0x2bee2e085731b02 0xf64008801506d1))) (q (q (w 0x122a740c38b070a 0x2c63b801506da 0x121a743c3d90022 0xdc46ed4e898982) (w 0xf041ba8e949d1f 0xe3c6d94e958786 0x31fc0a380831b92 0x1a4c1858bfd03aa)) (q (w 0xd8c1b284948107 0x223c206886a83ab 0x25d21b1c49b151a 0x4946c143659a1e) (w 0x93467281591e4e 0xd140f08907011a 0x2ac1fc8484868b 0xd142b285631b9e)))))) (q (q (q (q (q (w 0x20c500808d049a 0x241c0208ab70192 0x1212041c0d111ae 0xe9c2b185411d02) (w 0x17046c08afb1b52 0x1bcc24780830ae6 0x3240688041156e 0x1cf403f896512fe)) (q (w 0x3a52041c2d10de6 0x1044dc4345822a 0x1bc2041c7110106 0x16ac185840d8c9e) (w 0x395c33e86811e76 0x6e448388d70a46 0x17142ac848f0d5a 0x34406489650d26))) (q (q (w 0x26e437985590e7a 0x1fc04182d10082 0xafe15f892a8107 0x2524041871192ca) (w 0x125c1138a228107 0x20a1b1c363151a 0x11c57242cf859e 0x3ec5188cff1c86)) (q (w 0x22ac6c6473d8a66 0x1bcc7028a430f86 0x3d32435c53301f6 0x377401e89a1154a) (w 0x2d0c2278e889487 0x21ac19889a71486 0xa7c4a880fb091e 0x1cb44ed853304d2)))) (q (q (q (w 0x148c1898a9b0b1a 0x32446b80411372 0x3540688083059e 0x390a041c07f0196) (w 0x28c407d8cff1cb6 0x20e0418948859f 0x21ae39282c312b1 0xb2c43582c31669)) (q (w 0x3804041486b8106 0x21ac5a54a4390d6 0x21ac041858b1486 0x27441c88bce90d7) (w 0x290e4ea8e950782 0x1bec5e7865d1d7d 0x2a6e2dd863f13a2 0x10cc3208c571541))) (q (q (w 0x27541228a9b1486 0x3dba320c5390a6e 0xbac7698aa5134e 0x4543204a4393aa) (w 0x85c0db8a431916 0x3240b388b51dda 0xa7c4a880cb01aa 0x344466852311f2)) (q (w 0x22ac56287bf0fd6 0x355c3e08b130f86 0x3ec16589730656 0x1fc041886b123e) (w 0x1906041872513b2 0xe441c98bcf06c9 0xa7c4a880fb15ca 0xef21b2c9790a66))))) (q (q (q (q (w 0xf41cc8d2b1d1e 0x20743e182ab1bba 0x3bb410b81b706ca 0x2c140b588eb1166) (w 0x10dc2ec84e7022a 0x254407d80c9091e 0x21143f282cb053e 0x163439e883502d2)) (q (w 0x9a406580d51662 0x1ef456243658596 0xcac6ab8d0b0e7b 0x3ec48a8a438a66) (w 0xd8a1b2c72706ca 0x19021b1ca3114a2 0x21ac03f808306ca 0x26b203fc0830e46))) (q (q (w 0x10404183658e4a 0xb2c48d464180fe 0x290c55bc96f1537 0x21ac07d80830c82) (w 0x24ca03fc04100fe 0x1c9449e816b0e4e 0x1fe03f80830c83 0x49c00a408381ea)) (q (w 0x49e03f8a1281eb 0x49c04187151bd9 0x49e70589828107 0x24bc392886b8596) (w 0x24ba03fc07f0106 0x1c3c03f4ac58596 0xb4053407f8106 0x2bee1c780838066)))) (q (q (q (w 0x125a02fc43900bd 0x389a685c53708ae 0x91c4564d8388b2 0x36a604480a69b1b) (w 0x36ce1f6841b0021 0x317a479c0c911e5 0x177c5ef4c5f8f3a 0x389e3488ccc97bf)) (q (w 0x120a721c45d090d 0x11743434e5788ba 0xdb4076848a9cb7 0xf6400a800b0022) (w 0x3a2634985fb1d02 0x2ebc15586610b39 0x2fae5f585ae8b3b 0xd9e1b386650b39))) (q (q (w 0xd9a747c7c3152d 0x2dc076436781f6 0x2ef65de8e049d37 0x248a74ec3d906d9) (w 0x25f274fc9290b72 0x32408b47c98f92 0x3aae3328dbe9d47 0x992759c05302b5)) (q (w 0x19741384eb78406 0x31fc68c427193ae 0x89c30f49d78a46 0x183c6e9461f8df2) (w 0x343e1c98d0e98ff 0x34662e785d11d15 0xf041dd801d0705 0xe442498bea9d17))))))) (q (q (q (q (q (q (w 0x354065860097d7 0x198424885989d7f 0xfc41f685808923 0x9c2764c44b1d87) (w 0x11744674ed38a56 0x3b8608382b89dbb 0x363a638c06318e1 0xe844074d8f88b2)) (q (w 0xa942cf4ee381f2 0x38bc37d42a5901e 0xa9642882a49c5f 0x183c4288a511c5d) (w 0xddc03183be9c5f 0x14f46de88290006 0x126c22b85d10822 0x2fa467d8951101e))) (q (q (w 0xe5c428829f01f6 0x16aa1bbca311a46 0x126a561c5a91586 0x7047704be99a1e) (w 0x3b8611881d89a1f 0x3b96391872b12fd 0x14cc4bb827112f9 0x24a4138892e9dd3)) (q (w 0x3bbe392892a9dd7 0x247a715c0fb1c55 0x31ec1544b199632 0x247a248c6650922) (w 0x34c4974c7b960a 0x1b1419786fc81a7 0x16ec1bc88469de7 0x27ec21b8d18908f)))) (q (q (q (w 0x3be616189249a33 0x16e47204efb92be 0x1c5c50189fb09e6 0x17442ea85cf0e1e) (w 0x116c25a84a89c83 0x250c65889789e17 0x3be677c89fe9e33 0x306a62ac37918a9)) (q (w 0x19bc2544c1b8c46 0x3c7e1d684b29e37 0x283277ccef912bd 0x2ac437d4f238e5e) (w 0x1eb43ae8a51113a 0x1af4134828b09c2 0x1504285856a9563 0x22f62a488bc9e4b))) (q (q (w 0x1ca794ca390dc9 0x6ac5bc407387d2 0x19ac0e443e98662 0x16a402c81c28393) (w 0x29cc3714b798b56 0xbfc06d84fd0516 0x1dbc55c8f4e8dc7 0x36c555888a9e57)) (q (w 0x2aae15b85aa9117 0x3cb65bd8cf5127d 0xafa798c0590571 0x289c3d342bf8582) (w 0x3d061bc87a69e7b 0x3d1648d80411239 0x161c1dc86810951 0x441d643b98d22))))) (q (q (q (q (w 0x11147634f49882e 0xf641b48d669e97 0x37644da8011002a 0x19a478d43d9888a) (w 0x10d633984348cd3 0x26d629a86150dfd 0x386a6b3c5111db9 0xe8c6ba4e1b8b72)) (q (w 0xe841b34d758c52 0xbbc6ea43a1835a 0xb40ec4edd85f2 0x16a278dc1990b0e) (w 0x3d3e34f85730b7e 0x3d4e74085150905 0x349e33886851a4d 0x2a3e34d80e9151d))) (q (q (w 0x3d661b5836d0951 0x27c27adc2cb0fa5 0x25524f8c32b0d7a 0x17c27afc9570082) (w 0x9c22f8c79d10ca 0x16fc2c34f658a66 0x1b0435f8df69ed3 0x21645a68c709ed7)) (q (w 0x2ef61348bbc9edb 0x3dbe0bc817d0b5d 0x1f4a7b8c5c70fa5 0x3f43e94f738b96) (w 0x389e2f98e269eeb 0x369a6a9c4451aa5 0x369e0be8179001e 0x37ca787c3e31e1d)))) (q (q (q (w 0x29b429d4f7987ce 0x3df6222856a94db 0x38de0be81771c6d 0x11c2067c0cf1cf5) (w 0x105c1d64e7b88aa 0x5f40bb8a449eff 0x3e061618830948b 0x4c7c1c2c90fa5)) (q (w 0x126a7c2c00f0012 0xb2c46f4f878726 0x241c0b588eb1f13 0x13cc42389889f17) (w 0x4546028c469313 0x1e941244c058192 0x10dc4c44f8d8eca 0x324e649855e9313))) (q (q (w 0x315a7c7c0ed0409 0xcc46fb4f91865e 0xdcc2f38a1e9f27 0x32362758c8c9f2b) (w 0x2aa4513874d1995 0x8ac67d474d830a 0x3e5e38c82e48457 0x1a7c2df8bcf0b56)) (q (w 0x16ac7cb85ae9f33 0x79c0be81790c72 0x3dc47c588f90d3e 0x5f600780090026) (w 0x183c35e84b10c8d 0x3d020f3c5e10b6a 0x3e02258c8971092 0x5f441e88ef0162)))))) (q (q (q (q (q (w 0x4c7c487ff11be 0x243a0bec00f0012 0x3e14421817d0e32 0x4c4858f8b11f2) (w 0x23e20bec00f0012 0x5f60be8f8b0e4a 0x1f4a41ec10b1ad5 0x146454742bb8576)) (q (w 0x3c0be89a091df 0x3b7a0bec0130012 0x42c6724a8f850e 0x1a8425c84a89ee3) (w 0xdac2a389a11f03 0x37aa7c2c17d06da 0xf4c1eb8f8502d6 0x1b827c2c17d079a))) (q (q (w 0x3dcc5764f8989da 0xdb41b589a49ee7 0xec42bc49a58d4e 0x3e5627d8f949f17) (w 0x1d227cbccc51541 0x18d206bc0cd01ae 0x3e6e2d785a9046e 0x2e4a7cec4b70409)) (q (w 0xf4c43c8f851eb6 0x3d6e0be83cd07ae 0x120a7c2c2cb1725 0x19745d34f9f896a) (w 0x3e8e03d813e9f43 0x3e9634685190905 0x2ed417e81831d9d 0x3e9e2e58aec9d9f)))) (q (q (q (w 0xdbc31c868b1ee5 0x3d6c4e3804106d2 0x5f41eb83cd07a6 0x10dc4238b3e86df) (w 0x15fc1438c4a908f 0x29ec5138a391412 0x5ec7ba457f86f2 0xf341e98f5b138e)) (q (w 0x1fbc2dd817d07ae 0x3e947c7417b86de 0x5ac7c2436f8976 0x5ec3fe836f1bd6) (w 0xf4c1b4836d1f06 0x1f4c0be83d7079a 0xdbe3078b0682f7 0x26823f7cf611541))) (q (q (w 0x14fc698417b82f6 0x2c1e32e8498938f 0x2bb259fc6cd1cb5 0x196c09e4dab9b56) (w 0x396e36e813d8cba 0x28ba7adc0cb0005 0x2bfa115c4510456 0x2d94147865f0cca)) (q (w 0x10fc2228c0e851f 0x222e17f888a95ff 0x1d1407d8dfd092d 0x28865108a1296cb) (w 0x24ba607c3a31835 0xe452c4a219442 0x2bc20e80a494b3 0x306e2fa8580883b))))) (q (q (q (q (w 0x260a7b9cb070db9 0x3e0e0b58f758596 0x308c40f80e10cf1 0x3e167ba892e8cf3) (w 0x16e41bb4f8f9426 0x15c222830086ef 0x2f3c7cc8d2b1b6a 0x277c1bb89f90ae6)) (q (w 0x273c0a8848f141e 0x146470c80ad0ad6 0x273a0a8c9df0976 0x2244e38159152e) (w 0x49424380e1103e 0x5442b28aff08ba 0x71c0e781cd0d62 0x1eb43d98a370fd6))) (q (q (w 0xb0c0d2896915e6 0x296450a867905ee 0x12ec28c872f0e4a 0x59c4ef88db1176) (w 0x1a340bf816b02c2 0x197c5fc41518502 0x212c3ae88990512 0xc062f08cf7109e)) (q (w 0x3e721bbc45b1f39 0x19e622d8039006a 0x24bc50981511f1d 0x18d20a8c9bd1442) (w 0x107c74046b183c2 0x116c64a84af09aa 0x10942544a218d56 0x12aa52cc6ab0b52)))) (q (q (q (w 0x324254bc421084a 0x14440054827904e 0xe8c5eb4cf78a42 0x2a445d4bd78d56) (w 0x34417f82909f1f 0x50416d81469f3b 0x3ea663a82a885b7 0x357a1eec3dd0705)) (q (w 0x15cc7b44fab8a7e 0x15347404f698d16 0x117c07184869f5b 0x7c41484faf8d36) (w 0x32b47a741f383e6 0x37d2656c5731bd2 0xf542944de98a8e 0xfec6b045298796))) (q (q (w 0x333c070856109aa 0x116c34683770906 0x13747404d61896e 0x2dc05d8d21121a) (w 0x3ec625b845b0d3e 0x28845c284a714b1 0xe147d8848709aa 0x12dc6fd88431ac2)) (q (w 0x15cc34688e308b6 0x1c1c65644a790da 0x24c44998945129a 0x250429582c30596) (w 0x129c49d807f1296 0x16e449f89111282 0x126a253c5b30b76 0x3ec5188e1d17de))))))))) (q (q (q (q (q (q (q (q (w 0x2fbe1c28d2c89ab 0x2e124fec32b13f9 0x10fc5c24d2d8a16 0x11d45664d61888a) (w 0x4f609e897a88eb 0x395a7d8c6151971 0x176c5b54e578d1a 0x3ece314806e8bb7)) (q (w 0x253419582c31261 0x4240818f589f6b 0x140764c95992a 0x1f0c42a88ec9f6f) (w 0x3ee61238be491db 0x2982320c6411295 0x225c42888491f16 0x2ee27c5c56f1122))) (q (q (w 0x2f727ddc83514a2 0x16d43d34bdd8a66 0x2d9c4a447a78bc2 0x22ac47688a496cf) (w 0x12c472d48ed8df6 0x221e4438a188963 0x2b9272dc12502b1 0x3ec4434fbd8726)) (q (w 0x19845664fbf8a66 0x17842dd8b5d174e 0x2a12566c93f16f6 0x1643e54b5d8c1a) (w 0x2e125bdc5a90b56 0x1a1a7a9c6971ea6 0x2dc05d84ad09ba 0x2884060868689bb)))) (q (q (q (w 0x1374243848909b2 0x15cc355869708b6 0x13763558c0e89b3 0x288674085f51d61) (w 0x271c2438d031e01 0x2f5c7a9850b1f56 0x12d4355869708b6 0x18c0308744981f)) (q (w 0x1aac0cc8c949d63 0x3cce799870c9e03 0x12a27e0c5671279 0x3f0e35084b708b6) (w 0x32141ea85278a4e 0x149a7e2c3ef0896 0x149e1f783d5082e 0x3f04599cb671665))) (q (q (w 0xf542ac844a9f83 0x370a7e3c639079e 0x34927e4c3d50a7e 0x1f944a68e2f0826) (w 0x24ec1b883bb0e32 0x252425d8fc91cae 0x13142158943126a 0x16e42f385e90b1a)) (q (w 0x24e47e08fc7127a 0x14fc7e189489a4b 0x34941c8888d1276 0x163449c8fc7127a) (w 0x191430781da9a4b 0x22341dd8b4d10f6 0x16342158fc91276 0x3f0425d8e5706e2))))) (q (q (q (q (w 0x34944a4844b0b72 0x18e449c83cf07aa 0x21445288e629a4b 0x19044a44e2f8c1e) (w 0x2a944504d259a4a 0xe442cc48a185d6 0x398e22786610952 0x1002520ca411d19)) (q (w 0x7c23940818102 0x13720c6c18d06f6 0x187c37e44dd8b7a 0x14d4216855e8c3f) (w 0x21e1078086885b 0x14d62b985c11bf5 0x1bf632c871f0bb9 0x21ca68ac3a91a29))) (q (q (w 0x2ccc49e4f3d9e7a 0x2d9c2a3873a9f83 0x3f1e32086f30daa 0x23a41c780b70799) (w 0x34b27e4c45b1a0a 0x23dc6598fc907ea 0x2f5c7e38f811a66 0x1a3422d88e3181e)) (q (w 0x190436a8b670e76 0x198c6944c0f8de6 0x22943e188550552 0x24c41958e8d1156) (w 0x24441c880f10586 0x1af422d8f8111ee 0x2d9c39d89471266 0x225437986410daa)))) (q (q (q (w 0x3092694cc0f1282 0x129c49f8371144e 0x39447a984831146 0x14ac29f85430ac2) (w 0x1cec60789411a52 0x1a34379845b128e 0x129e32086d516ce 0x129e253872f1f81)) (q (w 0xdaa2b0c0e71cd1 0x3f0c69988f7016e 0x30960848d14981f 0x3eda43bc51110ed) (w 0x129c4a44d29801a 0x5260a480a4894f 0x2aa679c51119e5 0xc145c54d2d8112))) (q (q (w 0x2522128c25112a6 0x311a253c4a7096e 0x23a25c5c6970716 0x116c25b8d05181e) (w 0x289c51c8c4a9cd3 0x16ec32288731ea7 0x8ec31a4f818bc2 0x16d479e86469f6f)) (q (w 0x170479a4f3d8c1e 0xfe41c64fc78ae6 0x17847964fc98066 0x3cb65138a7b127e) (w 0x29ec1bc85e119e9 0x2fc0a04cf5944e 0x16c623185b1095e 0x16ac0ec864f17a5)))))) (q (q (q (q (q (w 0x39841f387c497a7 0x1bec36f86e10a72 0x294444e8dd3150a 0x374e35e87ad0eba) (w 0x8b27adc0d51eb5 0x3a42116c2d90406 0x314219bc953066e 0x12ac34283911cd6)) (q (w 0x10a735c10b095a 0x28c424d84950cc2 0x107c641404390a2 0x198468f441f964a) (w 0x14241e38504892b 0x142615b874a8a0b 0x6f45f6823b0571 0x3694440474b8d5a))) (q (q (w 0x320e231800d0ae6 0x15cc17482991eb9 0x117c33e80070d32 0x320c2d542e988c6) (w 0x15cc35682e9056a 0x10840828b2485d3 0x3444085ab0572 0x9cc174868705c6)) (q (w 0x320e34c86ad0ae6 0x1424071829b1b31 0x1ab417482e71906 0x3662174c6990ae6) (w 0x160c108829d01c6 0x15cc0de81ef0336 0xba4009869904e6 0x160c2fb8fb68a13)))) (q (q (q (w 0x1a1c0f7829b0e16 0x2dc05e874b0572 0xba4009869904e6 0x14242d588810842) (w 0xa72284c6ad0ae6 0x1a640cd85830422 0x7bc080874a9907 0x4c17485091906)) (q (w 0xb72174c2730ae6 0xf5414e81ef08ce 0x160c5928d990bee 0xb7634c8005033e) (w 0x310c2068f550b01 0x1d2c31a83170be6 0x22042d58057074e 0x1a6413986ad0382))) (q (q (w 0x20ba206c5731b22 0xba420687fd0082 0x5f47138902881b 0x6d44bf450982ee) (w 0x18b459288808be7 0xa7418b81bd17da 0x1034002819f1b32 0x103634c82730ae6)) (q (w 0xa74304830903dd 0x160c6cc83891906 0xdac0cf82dd0b0e 0x16a45f681790382) (w 0x9cc2b986ad0b56 0x3c120bcc2e90d32 0x18ac1a080c5062e 0x36442068d790d8e))))) (q (q (q (q (w 0x5e434c82730ae6 0x2bb46518582818b 0x1a1c23383cf0c12 0x9cc2b986ad1682) (w 0x188406282e90d32 0x366464142dd82f2 0x1a6413985730336 0xe343278580862f)) (q (w 0xb8c3438467079e 0x220402b82e50572 0x9cc2b986ad0382 0x10360bc82e90d32) (w 0xba420688830fa5 0xb7618b82dd03de 0x160c1c4864f0c11 0x15cc16e819f0b0e))) (q (q (w 0xc5c06281790d32 0x1d2c7278880818b 0x15cc06281bd0c5a 0x241a062c17904e6) (w 0x3322062c0c5057a 0x306c00841798d32 0xb8c343845d1d02 0x169c59280570572)) (q (w 0x5e40f7869904e6 0x3146d3857318c2 0xda216ec6230d5a 0x1f4a171c5871072) (w 0x704171819f1b02 0x1a6417482dd0b5e 0x1ab40628da70ae6 0xdac0cf82e285bb)))) (q (q (q (w 0x15cc2d585a90382 0x3146d382e90d32 0x5ec412440d8d5a 0x1a64171819f0b4f) (w 0x320c23d85868bef 0x1c2c1a086870336 0x15c3a582b905ca 0x15cc2fb81c11102)) (q (w 0x369c174869904e6 0xb7420686ad018a 0x65c74b40c5881a 0x1a642b982e905c6) (w 0xb7400482ba85bb 0xea475242bb85d2 0x188c30442dd8d5a 0xa742c1800b0612))) (q (q (w 0xda401b8c4f0712 0x161a171c6990ae6 0x7bc56c82e31d2e 0x16a47b781bd062e) (w 0x9cc35685af1b02 0xb7415d82e90d32 0x1822171c573018a 0x1a1c0de8f3b0dd6)) (q (w 0x2c56c846103de 0x160c6cc8389053a 0xc5c1b5819f0b0e 0xba434c82730d5a) (w 0xe8c2b982dd0576 0x34ea139c0c505c6 0x9cc0048177148a 0x15cc06282dd0576))))))) (q (q (q (q (q (q (w 0x5f448140c58d32 0x5f62308b1c82ef 0x9ce2e085bf1255 0x39401d40c5818a) (w 0x4942a081548577 0x9fc1ea863485c7 0xc263568d0e85d3 0xc5e3148b3f0021)) (q (w 0x103606f80e50b4d 0x11ee047843f0151 0x1886343870b0571 0x1b1e5e78d811255) (w 0x2f12375c5a70382 0x160206dc3d101b6 0x38f40f7470b9d02 0x17046a78de30326))) (q (q (w 0x3a04168874b8d5a 0x1c8406284bf0d2e 0x1c640e083a900ae 0x1ff62d386eb02ee) (w 0x20967b48d17199d 0x130425e82c31d02 0x1bac1d480c50ffa 0x1a5c38544bd8b4e)) (q (w 0x26e402089ca8dd7 0x31441282d08e17 0x244406c8a888ffb 0x26fa412c91b08a2) (w 0x24ec4e689711c6a 0x99c0bf88251356 0x1c6438787050b06 0xb4434585bf195e)))) (q (q (q (w 0xdc406284670ae6 0x1fc48e482587ee 0x4441287fc9103 0x24aa3fec5a70752) (w 0x34a23fec7fd0582 0x1a1469384830a42 0xb442ff8cce904b 0x209415c83390682)) (q (w 0x1ab43fe86971d02 0x440e08177018a 0xae62d38057097a 0xb4634b8e810e95) (w 0x9e42c1819312c1 0x1ab43a5862107ee 0x9e670385c10ae6 0x119c13c86711ad5))) (q (q (w 0xea402b82b905a2 0x169c00881c102ee 0x1bac69e8f6884f3 0xae62df85731d02) (w 0xb461ff83f9199d 0xce617281e904fd 0x22a41ac8f111db9 0x205458987dd1cce)) (q (w 0xc225ec6bd103a 0x29446ab8e8d0c7e 0x2fe444e88910f86 0x3b1a310c6bd13e2) (w 0x32b231fc50b0a2a 0x1a5c67e474b8b7e 0xaa477e82aa8ffb 0x35c22a8a08904b))))) (q (q (q (q (w 0x18c3c3878b0e7e 0x3eac6ec473f80c2 0xd640fb86de8f0f 0x89c542488385f2) (w 0x299c58f42279432 0x240e19582fb06b2 0x114407d8bb70559 0x299e091815893e3)) (q (w 0x21b2114c22902ed 0x80403945c18b82 0x8062c6874a80e7 0x15823a5c5471cbd) (w 0x11844e3456181d2 0x271e25d8fa490db 0x21da58ec6af18a1 0x2d3c058487788ba))) (q (q (w 0xf6621f83d88163 0x29622f8c5cf0be1 0x1aac64a4a598746 0xdbe2dc836e967f) (w 0x36a20cc4190a4d 0x174462f40db85fe 0x206e30d881a8a4f 0x223a5a7c5731f31)) (q (w 0x16e460e488f83aa 0x2f162db8f8a976f 0x2fa21b0c3611751 0x16ec67641d583aa) (w 0x174c574895e9753 0x3644a545d38baa 0xb6c104814695d3 0x37c416d420b8416)))) (q (q (q (w 0x173c78c4be98ae2 0x2f5476e8da297db 0x1e6630e85d10f32 0x2c9400880531581) (w 0x2f5600585a69583 0x187a60dc1250242 0x3aa443783c90a6e 0x1afc26386e0983b)) (q (w 0x19340f8857a9887 0x226418688971092 0x41478f41f18cc2 0x2e9a628c6af001a) (w 0xbfc52b4c5f8d7a 0x318603d814494af 0x325619d8a5f060a 0x328e35385451a61))) (q (q (w 0x3ad2656c0e11a95 0x33ec70284970816 0x332607d8a371462 0x164c2c88cbb19f5) (w 0x253c2ed895a8b27 0x191265dc96712d2 0x33e453645f18be2 0x10a411d863099db)) (q (w 0xe9608483a502b6 0x15aa318c12102a9 0x27d267cc43f0a86 0x7a41324cfd8e4a) (w 0xf741df426583c6 0x151c73443dd8782 0x35642a389cc9a1f 0x2c4c295873c9a2f)))))) (q (q (q (q (q (w 0x345c07d832b0f82 0x1db408b473d9296 0x345e0328ceb0edb 0x29c62288a711b7d) (w 0xed2693c2cb1301 0x2902248c32b0922 0x216c42b87c3114e 0xe445308a418656)) (q (w 0x291c5a94d3b81e2 0x10bc030873f11fe 0x31c414983bf0bc6 0x29ec5138b4d1e82) (w 0x15bc530885310b2 0x3d0426789268e7f 0x212c3098e8d1546 0x201c406885114a2))) (q (q (w 0x15bc30782391412 0x38a445544cf8656 0x19742278e8d095e 0xe54267832b0cca) (w 0x27ac574873f0722 0x16e430789a31406 0x34ec7e144cf8aea 0x1a8426789bb11ee)) (q (w 0x2362267c5b90c1e 0x242c734851902c2 0x24b416589810a8e 0x2a8c1ab898c8c27) (w 0xc344558a2f08e2 0x1f0c0b08aa914f6 0xaa473187bb0f7e 0x183c19582691482)))) (q (q (q (w 0x201c1b084728e7f 0x113c1c88e2f0f5a 0x3cc07b84ad0956 0x16e4267873f01e2) (w 0xcac35082691346 0x2ba267c94b15d2 0x18d475d8b7b07fa 0x1a041d1856b1b6a)) (q (w 0x3eac25684ab1bb2 0xff64858b3f00d2 0x139c6a789eb08ed 0xbac09f8145006e) (w 0x28bc5c3807702fe 0x2aa453d88d9044a 0x3c415487bb02c2 0x171c59f806907fa))) (q (q (w 0x26ec57484cf13ee 0x156448586390c26 0x12e435082690d66 0xcac164894b0a8e) (w 0xb2c4c08719142a 0xff649682c312ce 0x28341fe81671171 0x24b416589810e5e)) (q (w 0x27dc0f28e7c87fb 0x1b444008e1b1846 0x395c43b8d0506e2 0x111421f8ebb08ba) (w 0x15ac65686b50856 0x1fac35984bb0a32 0x23643e188ab0f7e 0x35640b388b902c2))))) (q (q (q (q (w 0x2734164873d1296 0xb0c4b3832b07fa 0x133e49682cb1302 0x133c4dd8ae91ea1) (w 0x252c16589811ab2 0xff44e680fb0592 0xff649682c312ce 0x3c8c1fe87191429)) (q (w 0x302c3408d1487fb 0x184e5928f9a899f 0x1cf6092850d09c9 0xc3a39fc3fd1421) (w 0x3e6c64883cb000a 0x49479948018ae6 0x64c16d48b98d9a 0x2fa466785831f92))) (q (q (w 0x2f2a485c5730d16 0x24b45088d270e7e 0x114c22a8f0c8e7f 0x2cfa493c47708e2) (w 0xf9c47f494b8a8e 0x268e1bc84771412 0x27ae27684fb1005 0x84e10983ff0c15)) (q (w 0x2f62305c533044d 0x291e5c28a03875a 0x3282530cdd51509 0x2a7e2f08433153e) (w 0x25ee2f584fb12f5 0x2512574c3931899 0x28c44ce4b538a66 0x384472c499d946e)))) (q (q (q (w 0x28dc52882ad1e22 0x2f3c1c74b858d7a 0x395c02b80551282 0x11146b082e31a4a) (w 0x11a425d85190ad6 0x2240028b671266 0x6ec5e7893e9797 0x22361c8888d0b76)) (q (w 0xc422884bd0932 0x25142958bcb1272 0x24c407d89351286 0x2ccc49e86411222) (w 0x5844608167115e 0x1262626cb671266 0x3ec2288945097a 0x32b445088428933))) (q (q (w 0x190434684bb0a32 0x45a25ecb671266 0x3e541db83c91d26 0x12f449c80310932) (w 0x31344a285390a6e 0x24c407d89351286 0x2ccc49e86411222 0x5844608167115e)) (q (w 0x22445b3893306ae 0x3b6224cc8070ed2 0x28c45c2893908a2 0x25346268499097a) (w 0xbbc17c83570e32 0x190449880fb1286 0x59c4578b33127a 0x2d9c49981611182)))))))) (q (q (q (q (q (q (q (w 0xe647338f628933 0xab44f887bb1ea2 0x25042b98d2b034e 0xc424789350b72) (w 0x1264310893f0d7a 0x14e4488894301f6 0x24cc32089450a6e 0x2bba25ec93116ce)) (q (w 0x31344468643133a 0x24c407d86bd097a 0x250c48880310932 0x2ccc49e81db0c82) (w 0x15847218d6083b7 0x12ec3468bcb0ad6 0x14ac4a244998a32 0x1c644a68499097b))) (q (q (w 0x22bc46081db1272 0x2ccc49e816702c2 0x2d9c49986411262 0x12661c3848483b7) (w 0x3ed20edc1ed03b5 0x7b65b389330e32 0x251a0edc91103b6 0x3a320edc1db0e5e)) (q (w 0x27c43e1858f1156 0x3ec2288593055a 0x113c68645618656 0x4fc36e88e5112e) (w 0xe242ef8d5d09ce 0x160c48583711f92 0x2cfc0cc8d991ed2 0x172c16186a10daa)))) (q (q (q (w 0x164e2b9868b0972 0x92310c4fd1205 0x3ac40c6837b00ea 0x1e243a2876301ae) (w 0x1e6c4cc8f951cc6 0x29ec51c88550f2e 0x59c0d581ad0f86 0xbe445588a3114a)) (q (w 0x27f470888ed05de 0x164c4a088950b72 0x238c31085471182 0x251c35089351286) (w 0x24e432086bd0e5e 0x24cc0f68575094e 0x2444161893116ce 0x25340ed893b0972))) (q (q (w 0x21b452340258e32 0x6366b08445087e 0x11c4310c0d70f35 0x6342b584e7187a) (w 0x29ec51c88551cc6 0x23b445188a5035a 0x250444a85b91c22 0x250c47185470b26)) (q (w 0x190435e86a1126a 0x1c644a684a71272 0x2444161893103da 0x90c0ed893b0972) (w 0x9412388af048a 0x1cbc4a38b671266 0x965b3893306a2 0x1af45668b5f18bd))))) (q (q (q (q (w 0x32479641ed927e 0x1dc14981410fce 0x2f640928b3f0722 0x15ac2158d61031a) (w 0x24fc2dd88e30a8e 0x7b427384fd1182 0x9449f8889115e 0x12e43508b671266)) (q (w 0x24e4320872f128e 0x24ec38c894d094e 0xfc42c2402583b6 0x960128fc0831b) (w 0x76e22d8c0f18e5 0x21941e485ef1c71 0x96e03d825a83db 0xa4e0f78b411619))) (q (q (w 0x1e621a8c6710de1 0x1af450c88830a6e 0xf8436e44a78c36 0x1d6a1f0c4f70abe) (w 0x18c1e146418652 0x1b4476281868c87 0x1eda338c5730cd6 0x14642b5479981ee)) (q (w 0x219612080269087 0x191432581f71f19 0x20ce78388329113 0x2812012c0251291) (w 0xb1401244238846 0xf961f183e4858b 0x5e62b985bd02f1 0x1b14137832f0f29)))) (q (q (q (w 0x289c51881d48b7b 0x225627a89ba911b 0x228618282511dcd 0x2c82457c43f1a81) (w 0x15540ac48c18a22 0x3ec52148e38686 0x4cc660830491cb 0x104431e88628267)) (q (w 0x286437d83591962 0x1d7452887d7113a 0xc12431c7ad1552 0x33846bd49038676) (w 0x297c53349119446 0x2ee2498c95304b2 0x145424c493397ea 0x24e62cb8ae4926b))) (q (q (w 0x169a49dc4f308e1 0x5c249ec0e701c2 0x3a9c634417181b2 0x381417e8bdd0556) (w 0x13cc1348d0101f6 0x20443ae87c308a2 0x24fe06c8da1100e 0x1d9a39ec5410e79)) (q (w 0x88430e81ab0436 0x2f9c3b3421b8662 0xcc4110861d0356 0x9b61368e228443) (w 0x43608681050b4d 0x311a3b3ce4d1541 0x13e446449418d2e 0x3644d8494389e6)))))) (q (q (q (q (q (w 0x25261658b34928f 0x83414d80350342 0x11fc4ac8ccf1ed2 0x34695494d8976) (w 0x366401a81c701de 0x25342df85730d16 0x342ae8b7892a7 0xd40d080ef03c2)) (q (w 0x36642df85730d3e 0x16fc2b9868b12a6 0xb244894953929a 0x2ca24a9c48f12a6) (w 0x256414d80251c6a 0x254c4ab84b91b32 0x15cc345894d12aa 0x1c6c31a494d8b7e))) (q (q (w 0x2fa446149538e62 0x39a44aa8d990b4a 0x3e6c2b28567164a 0x59c458847b015e) (w 0x1af45a781bb0396 0x239c34f89690e76 0x81c762857103c2 0x259c34581930b06)) (q (w 0x942df85731e6a 0x11ee165894f0592 0x1c642b2c16b12b1 0xb2c4a7847b0b4b) (w 0x160c1c2860888f7 0x16fc2b9868b1ed2 0xb2c2d2894e93fb 0x2d246e989568b4b)))) (q (q (q (w 0x1d74381889d1cd2 0x32414b82910ffa 0x1a2c285845d090e 0x258c4af88e712a2) (w 0xb940f4860d02fe 0x15cc34f85bf0b56 0xbdc39d81c7179e 0xb2c4a782c9004a)) (q (w 0x16944b489670d7a 0x32c45398290852f 0x1bac5f785df0192 0xbdc35e82971d72) (w 0xb2401289670e76 0x16944b482cb129e 0x16ac5e7842102fe 0x15cc34f85bf038e))) (q (q (w 0x1bac1fd8e88852f 0x5ec26c88f11d72 0xa5c03f89571bf6 0x71c5e785ab0842) (w 0x239c2df85730d3e 0xa5e2e089630592 0x23a40bd80bb0d0d 0x1fc4ab8dfb08b6)) (q (w 0x160c4fe86e70dda 0x1a2c34f85c1052e 0x11ec16485bf0ae6 0x51c461429792c6) (w 0xe3401b803302c6 0x1c9437786ed12b2 0x3da42c183f70c12 0x11ec2df85730d16))))) (q (q (q (q (w 0x1c942b247fd852e 0x255a2b2c2cb129e 0x22745a48dd31296 0xbdc35e82910eba) (w 0x18342b289670e76 0x5fc0cc81c70b56 0xa5c4aa8ecb0ffa 0x1a7c4b185a512d2)) (q (w 0x239c4a885bf0ae6 0x253c164802512be 0x367c4ab42978596 0x20c43d683a914a2) (w 0x1a1c133827d0512 0x71c338845d179e 0x160c37585c102fe 0x1834327862312aa))) (q (q (w 0x256417b89051c6a 0x1cbc0c3896912ce 0x11ec14b87170e46 0xb241658025129e) (w 0x16fc2b9868b0d3e 0x6844fe418791ce 0x160c1088d1c852f 0x209c68a447b943a)) (q (w 0x61c48945658752 0x169611a817c830f 0x3d7a338c7271669 0x19c44ac84bb0972) (w 0x67c6be4671830e 0x2bb4304838d0b06 0x7840df8b250796 0x15cc5bc85ab0b52)))) (q (q (q (w 0x1ff602b815a837f 0x36c273890b1185 0x3b2c4a782f7126e 0xb24165894d004a) (w 0x255433889670b7e 0x244c0c389590976 0x61e4a489590e5e 0x254a338cafd08ed)) (q (w 0xe40f0838d0796 0x20c63458b6d1afa 0x28b20c3c1871225 0xfec66748e785da) (w 0x15cc53b8af10716 0x2dcc2d3894b8b7e 0x25362b9868b0d3e 0x26da502c6091af9))) (q (q (w 0x112a506ca0d1c6a 0x378c1494a1d8836 0x291e15b8a96945b 0x313c13d84631219) (w 0x29de2df857305ba 0xb040b582c31229 0x143094acd830e 0x2bb410681a10796)) (q (w 0x1a2c34f8ccf1ed2 0x247a309c5bf0ae6 0x29cc36f4aef8972 0xbdc06c86bd0522) (w 0xff448a891b125e 0x177c01282c10e76 0x8340d0867902fe 0x19e67b480c5199e))))))) (q (q (w 0xeac34284a51ac5 0x1bcc6f182930682 0x15cc3458e010cf2 0x3da410681770b7e) (w 0xadc2554293999e 0x16a42d786b70e0e 0xd062b985bf0d3e 0xd047cd8aef148d)) (q (w 0x1a7c14985af0b52 0x2812149c5bf0ae6 0x1c140be82e503c2 0x2f3c1d184a50016) (w 0x1a2c34f82b3056e 0x43406285bf0ae6 0x1a7c08683891556 0xace14985bf0ae6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11438305440071300866067),(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,1474612),(19,936845489248256133),(21,92370050818182),(23,990895282651873413),(24,6235476935654773530676),(31,30830043577577798159638532),(32,16979255381),(33,1022627332334852472087108960310),(34,2271773491464582780496249394085892),(37,9076843046387410083975),(40,113260906021007),(45,7305658333200229924999),(47,12101573076290661130247),(54,11275468937),(55,1071984270166769830),(57,1207024624592855044),(63,139103724535895),(64,71334740861516989099909253),(65,936857034120347781),(66,1117016417478754461),(67,918838238302544004),(73,837764099563708551),(75,2576170584952838601561957374214188),(76,8191282194922742087814),(81,1121523314164293729),(88,38388006967746290789048373),(89,1270064574820999191),(90,126033542186047456325828627),(97,100067639189659),(98,127008962437301),(99,118209647976595),(103,14647097636781151133702),(105,1144014372185055295),(107,1824004582758588422),(109,68725181423645),(122,75566055071188231870718099),(126,761166618121920597),(134,1080982120351064196),(147,139653010686078),(153,477902286114187410320435323021),(156,8154397711225463095432),(158,37782916828106975731163218),(164,6493952054910864425096),(168,139649050722388),(183,32040223829836485148057604),(184,563003285440004149),(185,1301598570319036460),(186,218259904036963),(187,1966243),(188,1085494519158710445),(189,80273342496881),(190,76473634987712128990503090),(195,1121523316177682486),(196,1315106070263595045),(197,1315106069726666756),(198,8560320689428623818916),(206,8707908163811694452869),(208,810742502202318980),(209,1026915284316102788),(210,1026919682631049348),(215,32038674285319895036256262),(216,1324114368627269638),(217,3800421137435417001991),(218,16644833345),(223,2810228773410230958355943908241132463102279848),(225,819750800968704134),(226,1035927981531652230),(228,1103486374928408733),(234,7221384604042931439805398318759940),(237,5050924174965400246435337649537156),(239,1806001728584532012),(242,1040433780048076967),(243,38388006967746293205008432),(245,15790975927630359339028),(246,555403963680349886941672969790262272868396),(247,102266259734690),(248,943344466074829032560735682605),(249,1387137825576951828),(256,1121527164602982526),(258,9187451443338951557268),(261,623988277804270927761212940436),(265,138554371768461),(269,8620910540316525224013882622099503),(272,1052364497245899770231578312751),(274,1387155418165714980),(275,1720444885033271343),(276,127558852305022),(277,3210116313280722427957),(278,105016045478050),(279,594274090083926928477748560008),(282,837769598330101906),(284,4685968444562810036279),(296,66498041319243261519470732),(297,1085481871150817416),(301,8892267487368790024334),(306,1080969476235993256),(309,1387141674538803220),(310,15385134050510213914643),(312,572019281996005463),(313,15638257893),(316,42374010715946587046437488984683856004),(319,1144052860663316666),(321,140204713115744),(327,37782326446705681499455508),(329,5050914272352038578007095270244448),(331,41875732781497202035038913498015137924),(336,520010942184180885987145490672198227517491),(338,1022571721747150195295640870967),(339,1396214294936739878),(343,31435281412782840919547912),(345,5050914272352038577999947437891680),(348,41376907172466382389112919395623305348),(349,59244043621148172366184581),(351,1581239),(354,12953395252),(359,124826276807624029391740932),(360,1121523316177870989),(361,307041168638461097597651427356),(363,126941712344346214680379418),(365,623988277804270929959699251340),(366,8560329705974398378119),(368,76774980764688875326193806),(369,1013430323218923662),(370,1144046262788087982),(371,9076897086833086128283),(372,76776087835077566113726638),(377,38387564029689350561570836),(378,124809201172684),(384,37783101291044111051563044),(385,9335151509363719110844),(386,869298643609600157),(388,1040435979809603719),(389,1139514621251829917),(390,3481969),(391,5111771407403501709985383521550468),(395,42374132442593672772134381995492262023),(399,1135012671898681500),(400,314474553079800153585719427120),(410,14462814842529937571886),(411,58337201673477412225163406),(412,76776087835077566113988807),(415,105015642783906),(417,140200551743650),(418,3657466509564609364549745593785629328875339780),(419,14020088513048594579485),(422,2695479),(424,9335178530961013309619),(425,307041168638452088749129244700),(432,6247229771624791176886891294375942),(433,8376949636931804880066890956980228),(434,1139547609150259284),(435,3837386685926659776550),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,13208440776058034995287),(443,1121514519011033236),(447,15975452360722967076886),(449,11953940565911115702276),(454,116561924366468),(455,125358017388676),(463,4685981958660562739208),(464,468430991934283783),(466,5152326320067807220812740979441799),(470,126457663250566),(471,126458200121478),(474,272378244514514778272236494870),(476,5132024103121295533908185363021988),(482,990895282651816076),(484,15053020595190753755202),(486,923326993851793540),(488,562996686222671901),(489,932334193106534532),(491,986377388634980484),(492,76472860107361394892087380),(494,812186592599971418775486529540),(496,114860939934234693262360653),(498,1711436586065436741),(500,314473646274736963223181254703),(501,128452353245149422426816524),(510,138555177050236),(514,13577312604388730724423),(516,13577312604388730724400),(518,1080963426908545158),(519,15200626083974951534672),(521,1860056472676393039),(522,128452427041132916653998094),(524,76171514123198172359172303),(526,932341889620869256),(527,77078245480472634096861318),(529,15436669071),(534,1585336894333091919),(536,123314603042287727034376258),(538,1130522268155822230),(562,1860118046267129918),(563,981902380739747986),(566,136352328237109),(567,8892407130847169839230),(570,63307018867883559189455605177870942228),(573,604184865318429917035959107732),(578,990910679573102740),(582,9261364524272049627284),(584,2576138397908276694651119149178902),(586,257522056610770156716539805716),(588,8117540287063461625989),(593,8191223658023996309654),(595,285881050467906041277011710090654579922050751333408830),(597,999917878962077846),(600,37782916828108075846828117),(606,8227819882752451813431),(615,616564265785066216123553464455),(617,124826092304153396034289690),(618,1022612829947960112727198457911),(620,4685803661178187157829537433280644),(622,1085494519158989007),(623,136902083084342),(624,38385793119740276307787796),(625,138551351017569),(642,12839492374438441811996),(643,40878588658345834222172338505426288662),(644,139103724937379),(659,33854018585804027250196524),(660,1135030266232430748),(666,1040457422433755271),(683,136901345738806),(686,4990064567963310287404147288637574),(688,314473646090265010089291685943),(690,40878466961410820707946165641032302727),(696,138554573168781),(699,139654688317566),(702,38388006850642805812371511),(703,1032479775680835256241130979381),(706,1062977070777794724),(709,136902151045174),(713,104502044847922068818077128898729559434732903114810598144443629653),(718,257522661221262924919569956886),(721,1148555360443424943),(722,42041825443643514352223270475790712978),(723,131951194325124),(726,1026939476591943827),(728,609132998218447722479577358476),(734,15385156547615750807578),(736,1040457422299537541),(745,1878101112252096594),(747,63638818702590945100217602004863827974),(748,12987079847173117673559),(749,38388006967746293205090369),(750,1144045712428351662),(758,14020088513049668362285),(759,13429734148748914294828),(760,500916249433740747871159991840370332123180),(761,16644833472),(763,4868352778273971378819967776604294),(768,1842008532686258180),(769,1135039063399366860),(770,1135039063399366828),(771,11275567201),(772,1135039063399170220),(773,14093884498192760496175),(777,42208100649957882822366167550850924712),(780,111225861386506744799698991),(783,945896811412547764048678862926),(784,262468980437398880948345544710),(791,115464222261428487545389103),(792,999885439006564494),(793,131957436235919),(794,1144046262788145326),(795,9335097462319832735908),(797,136903559659584),(799,1013431426489106600),(800,117571946960034927953240108),(801,1477237857751433221),(804,15680241429891399680048),(808,37782141979267693317365780),(811,1148554809681158351),(819,1909593318791725106),(820,1103503968993730758),(824,1481734860644581396),(842,76774980764688875527520398),(856,1144046262788145325),(867,1040457421293019302),(868,139102919516317),(871,1148553160883421371),(873,11437661439067005837365),(881,37783433354946639397535773),(884,7674638263315883761806),(885,71335183677961896652873934),(890,169876023050248),(894,4888645092304779248445423617441966),(897,138555311251631),(898,9408938487307757568178),(900,1391660119317725204),(901,139104865665236),(904,16644579382),(926,1126023616599310493),(927,2064508),(928,138555176222784),(929,129659803073003585993244677),(930,1787965337157812228),(931,1711498158918287452),(932,1823994134176776196),(933,123709488275639),(934,126034501659974902866935813),(935,124522495528939918125498373),(936,15385147558008749203476),(937,7896026205001935413382),(938,139654687866932),(939,124824616366432827151122451),(940,124830151204862002941583415),(941,1751958533056086060),(942,3547445),(943,8449599696438547423365),(945,3318029),(946,1769972931565568044),(947,517249969098023311461261407400700556984364),(950,180871139328008),(951,3514649),(952,3547417),(953,3186971),(954,3219739),(957,3350811),(958,3514653),(961,3318049),(962,3350817),(963,609134509375722246812889915525),(964,3252517),(967,3252519),(969,124826092160020613624643610),(970,126035017979635242799349786),(971,1783483730447679532),(972,153935319040007),(973,1819512527466643500),(974,1842030525603495980),(975,14499618272979467206722),(976,14794766178158820032578),(979,13134644792563942072388),(981,3350833),(983,73753035317191154129739940),(984,13208440776058035019863),(987,153933104447495),(988,8523404687681584226503),(990,3137847),(993,3547447),(994,14942340130748496445506),(995,15827815377532200001548),(996,1080990367291875392),(997,100067437764742),(998,851279296895164548),(1001,92368775725188),(1006,3547457),(1007,3219821),(1008,3252549),(1012,3023177),(1013,3481929),(1014,1932101420115869704),(1015,285879952189649323800356369704677015495351146732011564),(1016,462804624196584106184806590227570263031828),(1017,14610298737421724516418),(1018,51177428023221085793878941840464576518),(1019,1927607717301207090),(1020,3318109),(1021,3318111),(1022,999908531435061383),(1023,864771401797632064),(1024,2832537685717955817557006479553526740265910440),(1025,2271892347914856037619194541916176),(1028,136901479956544),(1029,136904499298368),(1031,124825649627337670324174870),(1033,29319919527919614859804694),(1035,5132024103121443089840328007811204),(1037,38387232159456451411697686),(1039,1143994578694602878),(1040,136355549839465),(1042,93702598165046504173256710),(1043,609136625549358428175966994583),(1046,1580821747216007212),(1047,963850593599782998),(1048,338960952926851923830588802865144435900581),(1049,1580810202880581638),(1052,8560320698775009263749),(1053,3514721),(1054,1148536114761842854),(1056,1008886589873487968),(1057,8302034751048126169245),(1059,4612194980717128228934),(1060,3449189),(1061,3481957),(1064,3383655),(1066,3449191),(1067,3481959),(1071,139104865755262),(1073,231232853102056453242602584041569488541095096066940972),(1074,936828446616625201),(1075,136902084042849),(1076,2271904730338006202848682145497134),(1077,1144051209583534206),(1078,9076811514592278274183),(1083,1126021967331893405),(1084,136354073264332),(1087,1860053722890649650),(1088,1139537713680515240),(1089,114859759342613973703311405),(1090,136355616923774),(1091,38388006882169101574660118),(1092,61146779990770191806619569453269368848),(1093,4612068869479248314397),(1094,8458787377351261859665216322846724),(1095,14648255077280829849604),(1097,14056927951404959334448),(1098,9298113844446847803421),(1103,3137877),(1104,544751954929962656136533475464),(1111,68009715093579065745014919),(1116,631423777828923345248166854813),(1118,1013430876934627473),(1120,986405429000249492),(1123,1878047778421571637),(1127,1148538865957093533),(1134,604186074354943536047022768325),(1136,66498890031626629103722644),(1137,9408771817283609903246),(1138,4685909891719199383605),(1139,1387155418836852789),(1140,1121517267924459668),(1142,314473646274736963220564008998),(1143,1013428127954018461),(1144,1139529467276009619),(1145,9003002017000364482581),(1146,153937466523655),(1147,1121518367436087446),(1149,860283745827127432),(1150,126035128867289459990429732),(1151,32039670540121858879045636),(1152,12101573076292473487368),(1153,869299744127860893),(1154,9187550532977523703905),(1156,1121520016703504534),(1157,23021427557448562566071506277631170999506194112660),(1158,9224493560170953719986),(1160,519972560441801814625563555334750055358508),(1164,15384967400829514850324),(1171,102762605791365006471888902),(1176,67102504229050576106823822),(1177,945894393560867997995703713862),(1178,8302007727800557142149),(1179,4612100396326377136148),(1180,846789374361613980964590379047),(1181,12544348973407935283220),(1182,1080981019094589574),(1183,37782510923167362483413045),(1184,8449599695888791928980),(1185,954848891298914397),(1186,4686035996358532931639),(1187,1035944469373296661),(1188,1121496374115573814),(1189,623997044287580282018370068613),(1190,41875753086192446550799368991930769542),(1192,1491011),(1193,1121527712680779950),(1200,631419546256495266526410383522),(1206,1787965339640979460),(1213,4612235513112969232461),(1219,9408654724793481052317),(1220,4612194980717128302677),(1222,61147003104702867452716371966354128924),(1223,1116998822943662096),(1225,837764099563724943),(1226,609136020754362200886062203014),(1227,314473646385412919117069566022),(1228,170428463505427),(1229,572019281995890755),(1230,15237402456538739040278),(1232,136349240836228),(1233,6896289168210393001981406527668228),(1234,77076990962235442539315332),(1235,990909028627619987),(1236,73752592536779443454517405),(1239,940910600596194861120471334972),(1242,14093884491595690663998),(1251,9187491975735597891741),(1259,626473226597592426628607352980),(1266,563000536660934709),(1269,20771459326487225480858085001590751248),(1272,3210116313280856645670),(1278,623997044287580282018168406180),(1280,16644177985),(1281,609136020865056176677292982406),(1282,41875631369449486008200257408884637864),(1284,1531279404348096532),(1286,76171182027701718755057717),(1291,1540287703718486098),(1292,1720444885033271358),(1293,9150648037628500541540),(1294,1080995317242536140),(1295,114860497212369227316109380),(1296,604187585475324561788092661965),(1297,1720444882952806462),(1298,8301971695703124467847),(1299,3416421),(1300,279807698323500494243930701892),(1301,108313439240333),(1302,42374091848061486600518200299546312866),(1303,1387155418501275701),(1304,3383639),(1305,2810185),(1306,1481735960290443286),(1307,3383607),(1308,3416445),(1309,37783433354953239219109968),(1310,131401304367238),(1311,14093884496544566927422),(1312,13245334262553636167702),(1313,38386973832963681350492182),(1314,1099005867796832419),(1316,103374594950228148538884118),(1317,1396149973036736534),(1318,1531274456680013844),(1319,123155772080193),(1320,3383679),(1321,3137917),(1322,309521886228302930912586989648),(1323,1387177408264028189),(1324,70126220951342823417462991),(1325,139104931807296),(1326,136897519943744),(1327,106115691282594),(1328,519972560685200637016364630313066043916332),(1329,314474553079809160784370073648),(1330,628947897750361596845895303334),(1331,999903583431532686),(1332,140204443664448),(1333,93098061459272188503171076),(1334,262472306053458114634320543810),(1335,3137889),(1336,3800421139085556629524),(1337,3121461),(1338,1400689311288639550),(1339,619045283798388352694890193061),(1340,4990064567963310287404147288637573),(1341,3416405),(1342,29319919527918515348176916),(1343,128105990357056),(1344,3137845),(1345,1603343596529541197),(1346,1720444885033402462),(1347,3449173),(1348,25692699239112873404039188),(1349,8117540287063797440645),(1350,115465033918161135642271766),(1351,7220847338065807797775501864902677),(1352,1720444885033402430),(1353,14093884496543291547703),(1354,14093884498192558989367),(1355,1076479072627450006),(1356,3137905),(1357,136903426318420),(1358,9335025395928627847325),(1359,37783101295547713229266992),(1360,262470492037476332793191841836),(1361,14093884491596093440062),(1362,8117526762517462917253),(1363,72543814246061062355009672),(1364,3416373),(1366,837766848812695697),(1367,2924885),(1368,2576175538828136249009048058765332),(1369,537330359618613449152261136518),(1370,117110270566547),(1371,136903425425472),(1372,3514709),(1373,9335052421375286984858),(1374,12101573076292473503812),(1375,7708197100478707247403394881036341),(1376,67103279122929153664589974),(1377,74357719601440902302318798),(1378,139654688415870),(1379,1139547609955811424),(1380,1715904446934171668),(1381,4612235510911798231069),(1382,1121523316176986166),(1383,1391681012522254396),(1384,6493961058811382923397),(1385,3121463),(1386,314474552304843223513463930918),(1387,11437553318590417354790),(1388,74357940935341591244529842),(1389,1400688211777126460),(1390,136903559749718),(1391,1531292598621872157),(1392,3449175),(1393,3137879),(1394,12618144956902162350135),(1395,3449161),(1396,12101532540046865457160),(1397,15053034108739421585474),(1398,623995533130310267332200071364),(1399,1121515618656649312),(1401,1387141674270367780),(1402,1878131345130995772),(1403,11990861078954968186946),(1404,13134635782615975370788),(1405,8412652158497456267406),(1407,9371959419221404950654),(1408,136354408882380),(1409,38388006967745192619638820),(1410,12886179937),(1411,1540298698364862486),(1412,1396149973036736550),(1413,13134568226422340083780),(1415,1724931989905834064),(1416,3121495),(1417,3514711),(1418,2810167),(1419,990910679572709445),(1420,136904231526568),(1421,11437553318590417379366),(1422,968378385771675814),(1423,1711437685778513980),(1425,1026926273861558336),(1426,117661570228358),(1427,136902151159862),(1428,136901411995702),(1429,136903560536150),(1430,12101573076290661130248),(1431,3210116308882340356116),(1432,131954281152609),(1434,105565330874422),(1435,9371959420870940672028),(1436,1531274456680013877),(1437,116561118240852),(1438,117660629868630),(1439,8523395679932774629508),(1440,1148555905367113890),(1441,28412966863738020437475350),(1442,3468379737511575330854),(1443,1144031964371361887),(1444,14020088513050473668653),(1445,12886278241),(1446,3514697),(1447,75264487748623469815120038),(1448,9002984002601855197205),(1449,4686035998007800373303),(1450,139650862661729),(1451,1121512866789990484),(1452,136903425531988),(1453,1531279404817883156),(1454,1720506457818898526),(1456,40546159957512829663711936759556907028),(1457,114860497212360430753120276),(1458,465523892186397126060043630167838567743492),(1460,1121521662883037248),(1461,13208440776058035019846),(1463,27808430157955459302195208),(1464,1026913082406740077),(1466,7084252354570109820981),(1467,1148539963320803478),(1468,609138438975003871658447847592),(1469,74357719601440902302056625),(1470,563000536660975669),(1471,1026920776303419446),(1472,1531305793096949828),(1473,314470925970277392872976605222),(1475,68007870329103000978653317),(1476,32644834507279762436161544),(1477,8449599695888791535749),(1478,9408915964910768808070),(1479,105562780737600),(1480,62871226962396630691676257),(1481,981897982156210240),(1482,7084360464604760604757),(1483,122055791108238),(1484,37783433354950489835978772),(1485,936845491261546632),(1486,7708197100478707265419444872773700),(1487,810742502202318983),(1488,102770058244436240212721684),(1489,1932101420115869764),(1490,851279847053607069),(1491,14020088513050473963612),(1492,555404300916011507175164883964768922746946),(1493,138555176222817),(1494,999903581418209427),(1495,26297162157928486757777430),(1496,3210102802481504755750),(1497,9076811516241478590614),(1498,14020088513050473570349),(1499,38387564200843730399445000),(1500,14093884496544566927454),(1501,8302025743849005637831),(1502,3210012724991399206932),(1503,631424986976148929156377723030),(1504,277331515939669825596911108140),(1505,9002984003701568995476),(1506,14056914439506230026321),(1507,3137893),(1508,314470926191642825358326612016),(1510,13245334264205454065726),(1511,1121523316177813670),(1512,8117414164280441471121),(1513,343045504424681907401652633174773140324488),(1514,8855419053362740609158),(1515,8523409190731657134287),(1516,9076811514592278274246),(1517,923346238124040346),(1519,9003042556540749717573),(1520,1044962114592628775),(1521,4686035991410395021341),(1522,4685981958110806671377),(1523,14094708658021262041135),(1524,623994324093756124721187102868),(1525,51512574883901990418802218112551149618),(1526,14020390286112150470763),(1528,279807698323500495343442067494),(1529,34156213174254881670037540),(1531,1121519463859748928),(1532,14020088513050473963580),(1533,1540347076876484630),(1534,76472675441738631538253972),(1535,1080981565830127687),(1536,104463672131679),(1537,314474553079800153584981114928),(1538,812162418363741736170538270741),(1539,12101573076290526912520),(1540,999912929481638033),(1541,75264192600716641195188359),(1542,999903582626168977),(1543,75263823593770421912248452),(1544,13208364209916567396390),(1545,8892344050210917417096),(1546,8781650092566125265041),(1547,4686035992510107975709),(1548,74357719601440902302277839),(1549,8855365009064546492550),(1550,67798375979969928268801065987965812802),(1551,6494033123002691993736),(1552,9261364533069014925476),(1553,779215654804922503),(1554,1040450275608510599),(1555,208924121587772),(1556,14020097521898996146236),(1557,15237582629113283747895),(1558,123314344747336099095494722),(1559,68916889244808477129744541),(1560,1711436584052031547),(1561,136353871487108),(1562,1720444884831576111),(1563,1108005919353659542),(1564,1139542110049312935),(1565,1396146124343336982),(1566,1711436584052072507),(1567,1004420927289540672),(1568,13208337187768912715823),(1569,1711436584253612092),(1570,881516070503235683983752314957),(1571,9003002018100078477460),(1572,114861087508177387602190381),(1573,940942028867007175288410374204),(1576,69521425950599287018021011),(1577,972895727079120967),(1578,1603340298196131925),(1579,1720444884026376251),(1580,66800826171962781559038094),(1581,1085481321462112396),(1582,1085494518219399313),(1583,14020097521898996146268),(1584,8117414164280441520273),(1585,1711471770773463132),(1586,9408947493957323702462),(1587,9076798001594171441302),(1589,1139547059999326365),(1590,626471413061253001856599474333),(1591,9150557956290641444996),(1593,73752887684684622807072900),(1594,51510140682738183651674896389533696022),(1595,1026940575633998021),(1596,604183655986736918782690312340),(1597,123158188589212),(1598,122408425186410819356295234),(1599,14093884491596093415511),(1600,1004420928095387712),(1601,70126147164347284642439316),(1602,1080987069898653895),(1603,9076798001593969721415),(1604,70126220933327874010955926),(1605,38385793119740276307787798),(1606,1711436585126076507),(1607,1013423728363749521),(1608,609136625549358428175966994566),(1609,29319919527918515213860884),(1610,66498041382293656302731409),(1611,8117490733720443977873),(1612,936845491261546636),(1613,792713258406576263),(1614,76171182140351089174880404),(1615,1144046262788169902),(1616,13134644787616005505101),(1617,9408852906269715611783),(1618,11437445232199360462895),(1619,421967749342159459622661963987299036446724),(1620,515041091276020755919761637440),(1621,14093884496543895789647),(1622,9003002018649833971859),(1623,9408961004756541432034),(1624,14020088513050138124341),(1625,40546017948455235769150623125876261015),(1626,1585329197751713884),(1627,314474553079800153585719410768),(1628,2535563671855448907461402672087084),(1629,5152356030023180206816579912515638),(1630,421971072473048146018559333621012361478166),(1631,2535581006341135292622127065735221),(1633,609136020532996765652402487430),(1634,1612350795918622799),(1635,756687760325156996),(1636,562164084371668669231604741025379937329196),(1637,11363649242107861958661),(1638,9003096605238333579428),(1639,1121526065091354820),(1640,100616589467780),(1641,9076770979996407218326),(1642,815243902068105350),(1643,959366237707739270),(1644,9187519006128649724039),(1645,1540287703718486038),(1646,13577600837514064396392),(1647,1121527164602982497),(1649,6936846556150277352341345514569732),(1650,67102135271651103778979985),(1651,14130714927699797540944),(1652,314473646385435442613838397520),(1653,1477242807164370961),(1654,56494339993990114379708428226505752596),(1655,8191178622027722571918),(1656,140204377104438),(1657,986405426919800972),(1658,126035128889807458127224852),(1659,995412629462950021),(1660,8302025743849005637777),(1661,1540278906820018231),(1662,139103657795686),(1663,15237433991081509568534),(1664,1387141674270367764),(1665,9003002018649834406021),(1666,9187469459386929922181),(1667,7674768869354344947848),(1668,8892253978219175354504),(1669,1540300897656692758),(1671,9187491979584224272546),(1672,311998672742776795077575876647),(1673,11275567169),(1675,4169432572404477100049),(1676,1657456611449176161),(1677,7859069666459330330756),(1679,257522057164172478927826354196),(1680,9076770979996205965462),(1681,188023401275411),(1683,1135044006637436992),(1684,98966516703367),(1685,75264155684703894810968198),(1686,936845489248239751),(1687,1950087779065298964),(1688,9076798002144061571207),(1689,1121518367436087431),(1690,11363757346092111814709),(1691,5152341178370962201361577613508743),(1692,9076838537839242788999),(1695,9408970018003512787175),(1697,1130525566757953671),(1698,15385134050509878386741),(1699,73752777004220180549836948),(1700,1855516035382657060),(1702,3800443658184346230804),(1704,7637807827212045525128),(1705,8302034751047588880529),(1706,11437553318590417354774),(1707,11437553318590417379350),(1708,11437553330685716389941),(1709,13577312605488242237457),(1710,1135039063399170237),(1711,9076798003793396162710),(1714,126035018141776923609833493),(1715,140202431127709),(1716,5132024103121443089840328007811207),(1718,71939646596769812619509894),(1719,1612349146651205719),(1720,8301958157414907936913),(1721,1144046262788145329),(1722,9408884439714182652111),(1723,71939646596776409689276550),(1725,2576128490155799620174094440783916),(1726,604186074354943536044875022504),(1727,59243416400319521383055493),(1729,1540282755446136851),(1730,1860038328989499447),(1731,2793783),(1732,125358352932996),(1733,15385147558008279416877),(1734,756683909819277361),(1735,188022797295635),(1736,9335097462319832539309),(1737,15975452360722967052326),(1738,4686022490505305563183),(1739,11474446838077608960055),(1740,73753035317191154599231637),(1741,9261373532570816012438),(1742,14094316844858177626215),(1743,14093884498193632993367),(1748,936828446482432135),(1749,623995533130310267332200112324),(1750,9003002018649833898067),(1751,1148554810352263394),(1752,131957302001805),(1753,1076480171736342663),(1754,936844941103079560),(1755,15033761857),(1756,136904298528894),(1757,9187451443338950516757),(1758,311992929976338370547801489474),(1759,1540287703248683030),(1760,12138466567739165966416),(1761,9187514498681872752846),(1762,15385147574503101579341),(1763,1148555359436914863),(1764,76473782561670216627486877),(1765,9408852905719624155286),(1766,13577312602188096593959),(1767,136354543165644),(1768,1040455223477985427),(1769,51344007512730298545539453113579569196),(1770,2576128491667288936085707345477676),(1771,1878056575655444533),(1773,1022438075987951764),(1774,30830043577577798159613956),(1775,12876304794493026664514),(1776,1747451633954234372),(1778,279808000370424893023302664236),(1779,314470926191642827008533577776),(1780,557138307605708095968894828676),(1781,1008926177124515936),(1782,16644571233),(1783,20771398479259925572409333558976823340),(1784,1067474069576982676),(1785,2150173130585465956269840052797468),(1786,549710667369995814319500083332),(1787,309519165997544756919495245870),(1788,1769964135472398363),(1790,119687567288493311217205314),(1791,13503521126143398363185),(1792,139104932397152),(1793,1396163717401862194),(1794,1396163717401862197),(1796,117661570228361),(1797,139653010145345),(1798,9076870068535266394247),(1799,9076901588234025877654),(1800,14093884498193834369086),(1801,1139547607136993334),(1802,71335183677954199131553924),(1803,13208364209916567281715),(1804,1013430876867567824),(1805,12101573075742046683204),(1806,1860038328989442086),(1807,1013428127954239645),(1808,116561924366485),(1810,126045163959114853190877234),(1813,4685909891719535009847),(1814,9187491977934352736390),(1815,124826276857169123924820030),(1816,115457101795693092269465647),(1817,1540300898462031959),(1818,563003285440045109),(1819,1062977070777933987),(1821,1387207095547764772),(1823,32644834507279763577151541),(1824,9408960932729871671381),(1826,1720444884026400827),(1827,63477573957288180182837350397078986774),(1828,14020088513050138288205),(1829,1842020080779714564),(1830,1711436585125765173),(1832,14093884498193834369118),(1833,11806479219254303899693),(1834,13577312605488242360365),(1836,32040297616812779986280454),(1837,999919526551462030),(1838,1477237858758156356),(1840,14905541226988472623148),(1841,7261711771709979369254528056352851),(1842,945894393560867997995703517246),(1843,15385147574503235821645),(1844,9187478468785342161058),(1845,59487942833848150993293425239011426407),(1846,8117454704923425013893),(1847,13208422760010325221414),(1848,139103321980992),(1849,111225344837124888371527727),(1850,13208337187768711503919),(1851,16644833309),(1852,139104865493118),(1853,1531274456545263635),(1855,115465033918169381509677135),(1856,1031444175731146949),(1857,15089941082393800966160),(1858,1531279404482338836),(1859,604183656060532902276514807956),(1861,812186592599971418776158175302),(1862,14093884496544365289527),(1863,1950163647850799157),(1866,3657466509564609364549745593785629328673931268),(1868,307041168638452088749129302044),(1869,810733704968315012),(1870,65894242622850078675615876),(1871,131956831748201),(1872,1711436585125814331),(1873,153941627289608),(1875,227056332455986),(1877,1540287703248429078),(1878,13429788191944442880044),(1879,119688268305299409180672066),(1880,218257487446025),(1881,999908531435126919),(1883,8855301950424768430248),(1884,981897982156128310),(1886,1035947774888738918),(1887,1842008535035191302),(1888,3800484193329906098198),(1889,9003056068993060839629),(1891,119860593524904),(1892,604187283280763150677002821838),(1893,819754093932625941),(1894,14020088505352482988085),(1895,114859316620751259287593005),(1896,32040297805993102333558828),(1897,1004372543476129879),(1898,756690507694350397),(1899,1008905279020638229),(1900,1540278906819895303),(1901,13134550211474074664996),(1902,21104029996757999467943174895263260718),(1903,107599010140684363212816420),(1904,72241877799447149084442760),(1905,15237506058024617959431),(1906,16980516928),(1907,792729751416569992),(1908,72544035543912610829885504),(1909,9372026945720910856279),(1910,76472675441733133644497041),(1911,16980385960),(1912,1148540514217754688),(1913,1720444882952609847),(1914,981897982155915292),(1915,767611684168092490135570333702),(1916,876598),(1917,16710983734),(1918,1324114369768120326),(1919,1144050660901650557),(1920,571997517344345888979043000482),(1921,1878056575655624724),(1923,1842018981268070406),(1924,56494339979131811446129349467662991366),(1925,9076811516241478590662),(1927,1477237858623922246),(1928,14093884496544566591535),(1929,11363685274753373192237),(1930,67133762608537995128238390456628027445),(1931,67102135280663800927461526),(1933,604184865318429918686031954053),(1934,2535563671855448907461399987404804),(1936,32038895686787773938122796),(1938,1013430327178862800),(1939,136351724003460),(1940,1878069771338743868),(1941,1932092074602184724),(1943,14942254549157745410052),(1944,74356280566225577106915463),(1947,12282306612),(1948,16644177929),(1949,74357830281905344559308966),(1950,38387564223370526038982704),(1951,1117016417277452433),(1952,13134568226422474448981),(1953,16644276289),(1954,139102583947432),(1955,136355616923772),(1956,1035947775090065607),(1957,8302016732800855900305),(1958,16644178017),(1959,1121527164602982598),(1960,1400667318572466196),(1961,126035128867289459990233148),(1963,16644571292),(1964,609133602681357510002217107588),(1965,1769950940997263366),(1968,945897415875457571913424764975),(1970,572019281996030039),(1971,1873531533537984534),(1972,1121523316177797284),(1973,37783470270965980770877486),(1974,1616849447609221125),(1976,67103315912816914985099409),(1977,940937797626638517488289628182),(1978,1144051205892194368),(1979,1013431426018943123),(1980,2211045119104011747347490360803356),(1981,14093884496541143916583),(1982,8302034753247350726801),(1983,126457864577158),(1984,37783101322569309785456700),(1985,1144051205892194401),(1986,139654687866944),(1987,1540282755446333462),(1988,14020088513048997437500),(1990,32038895664264827462058000),(1991,628936410593486642433630388240),(1992,1720444884026351671),(1993,21104030014093391368996621587340279863),(1994,14021056788619625930829),(1995,487303126926414804873430394193598350737452),(1997,628947897750361596845895565510),(1998,1387177408263913501),(1999,73752777022235678772707524),(2000,14020088508101866258515),(2001,6936754980772325261457),(2003,5111783788013115531307940503388329),(2004,6287858970060813425031847625457686),(2005,9076811514592278274198),(2006,8449613206687674122437),(2007,990910679572979859),(2008,172884213875458018691234231915361341915180),(2009,9408884439712907444390),(2011,1144046262788145343),(2012,4685981958110806810641),(2013,13023973340269412933726),(2014,12618144956902162423863),(2015,4686035998007800348727),(2017,1121518367436087494),(2018,623997044287548752973023338705),(2019,1139537714687090857),(2020,14228693133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xade0be8fab0e75 0x9fa1a0c3890015 0x1a1c6be81e31c02 0x169c1c6846307ee) (w 0xac415b8e810682 0x314160868b05ba 0x32bc2d582b30526 0x16fc34f85a90746)) (q (w 0xb9215bcaef0ae6 0x29dc0f084350e02 0x15cc34585831afa 0xb9216ec0c50b7e) (w 0x1c645028f9b03c2 0xb741fb891f0e4a 0xacc15b8aef152e 0x15cc345869f0526))) (q (q (w 0x61c56680c50b7e 0x119c003830e8527 0xf54159c94d0d0e 0x18d41748cd90562) (w 0x7840f182e5169e 0x1a2c34f8725140a 0xade06285bf0ae6 0xb764df807f0e75)) (q (w 0xc3a15bc3f7056d 0xba466c83cb129a 0x7840f182e50c6a 0xadc2c18d7d0072) (w 0x15cc34582dd0e4a 0xade06282c10b7e 0x247a16ec65f1961 0xade15b83898e32)))) (q (q (q (w 0xf3c2338a2d0c25 0x15cc3458aed1296 0x68400381770b7e 0x3da40628ccf041a) (w 0x1fc39289be8343 0x78c13f82b2841b 0x2c941e583d5140a 0x16a465781c10562)) (q (w 0x8340d082b70b56 0x16fc2b9868b0d3e 0xac434341a1818a 0x1c0f1846704fe) (w 0xf2c1ea838d140a 0x1a2c25d8e2d0c26 0x16ac0e085a9018a 0x247c2b9869f0b7e))) (q (q (w 0xff44ee41c18342 0x119c158890c8567 0xc3c0f1800705d2 0x6f41e583d5140a) (w 0x1a2c34f85af1f36 0x12ec06285bf0ae6 0x35f41fb8a04837b 0x184c0de82e503c2)) (q (w 0x3142df85730d16 0xe240d081c1123e 0x22040c38acd0526 0x3160c380c50526) (w 0x24320d0ca731961 0x247a0dec6d109ae 0xb0c56680c50e5e 0x269c0bd40c5830e))))) (q (q (q (q (w 0x25244ac4187954a 0x16ec09e41c18586 0x1f9c480413d8bc2 0x18c1be80d50e9a) (w 0x16ec07e42938b76 0x12ec25c895512ae 0x3144ad895f0382 0x12a207ec2c312c6)) (q (w 0x4f41c8852b089e 0xac627988471312 0xade7658b7f08e5 0x210a174c8f50fe9) (w 0xdc429583c30856 0x454088848503aa 0x255c17480c901aa 0xadc4aa845b0a32))) (q (q (w 0x257c4a885bb0c32 0x230c012844f12b6 0x2b9c424830d02c2 0x1dc43ae8a31150e) (w 0x227444888971132 0x1af42f082f71962 0x1c944b4802512ce 0x3144ad87190592)) (q (w 0xb2c4a780fd12c6 0xada0eac1c10586 0xeae4ad8b7f1616 0x295c0648d471185) (w 0x2f5c75c44358516 0xba428a850b12ae 0x15ec1b882850906 0x255421a86630af2)))) (q (q (q (w 0x212418686190756 0x22643b8875d150e 0xbdc658889d112e 0x25a44b386bd0bc2) (w 0x9435987190e4a 0x7040ea85bb0592 0x258c07e82cb129e 0xb0c4a8895f12b6)) (q (w 0xfcc50e40fd818a 0x12ac34088268383 0x7561d1854317ae 0x367a142c4f30279) (w 0x3f448943ab99ce 0x212c44d8c4a886b 0x1e72233c80d1572 0x68414542f985f2))) (q (q (w 0x68617b86650cba 0x16ec1bc84671411 0xb7414544678bc2 0x2ae43ae889b05bb) (w 0x119a26bc2f71022 0x178417b80d90342 0x16ec30c82e88af7 0x245c49285e105ee)) (q (w 0xc343a5891d1b72 0x227444c87710eba 0xba46148db885d3 0x111463b42e985ee) (w 0x3cbc7304613887e 0x15ac2958a19092e 0x16ec76f81830c26 0x28c41b88917124a)))))) (q (q (q (q (q (w 0x225c424889114a2 0xbdc6148167115a 0x113c22e8719125e 0x23a42438485123a) (w 0xba406480d50196 0x246c34684bb0a32 0x1e1c2b542e98af6 0x248224bc5470216)) (q (w 0x3f421a880905d2 0xaf401240c5818a 0x31621a80c505d3 0x22fc16081611229) (w 0x31606280fd086a 0x314309c72507f9 0x3a52062c0fd1252 0x3f45a5461995d2))) (q (q (w 0x23a221ac4350582 0x10d448f46798a46 0x247a062c0fd018a 0x31207ec9590586) (w 0x51a062c0fd0e5e 0x2c9c59a4435974a 0x1ace1618687818a 0x1a1c160c2c11695)) (q (w 0x340a062c0c50d66 0x384639468799ee 0x207a359c6870ffe 0x38d449f47018096) (w 0x1d36020873f0e0f 0x1ed451782f71ee9 0x1cfc07d80d91e56 0x31416480250082)))) (q (q (q (w 0x16923c3c92f139e 0xf2c6b445a5800e 0x15cc17286351922 0x36642a38f008feb) (w 0x236c34585731216 0x2df41e889ed09ce 0x260c39283fd0af6 0x11a448784b90596)) (q (w 0x31413482810f0e 0xf4631c892f0b8e 0x24bc50a8e351ee9 0x1e1e0b388ba87fb) (w 0x21aa404c1671f1d 0x24ba1e8c92f07a2 0x1cbc4ef481f9f06 0xf44507881f903e))) (q (q (w 0xb2401243d18eaa 0x9dc071829c908f 0x1c06016870081c7 0x1d5c3c68c431bf1) (w 0x37740d884591b06 0xca4192806300c2 0x2ef408b82ab02c2 0x227468789cf01f6)) (q (w 0x1d7451b8a310ede 0xbdc14587ad0f6a 0x16340648725142a 0x26f4487829f12a2) (w 0x94134812707a2 0x6c606289830aee 0x15ac6da85490c69 0x141c3c3875795fe))))) (q (q (q (q (w 0x1a7c2e3870101f6 0x23a44e780c504d2 0x117422f8681089e 0x6c42bb8025090e) (w 0x49c25d872f1306 0x24bc1e889bd0d1a 0x2f5c63c4127958a 0x15447e141b18a16)) (q (w 0x143c63c85078746 0x1a3456281b10e76 0x49c23e84790902 0x1b920d8c3d1137a) (w 0x285417b85e11592 0x9403f898304d2 0x139c06282c90596 0x28e45ce4479824e))) (q (q (w 0x24ba23ec5e1144e 0x27b40d889cf08f2 0x20244c141b1941e 0x109c49782cb0396) (w 0x327c1728635179e 0x15c430481e1040e 0x16fc10085830dda 0x1a340a881b10ae6)) (q (w 0x49c1fa83d1137a 0x34446d4151903e 0x1b5439d85190363 0x285429181b08403) (w 0xf444de81270402 0x2b143aa881f02a2 0x116c25b8482824f 0xb1c01241518d1a)))) (q (q (q (w 0x271c0b088da8363 0x49c4de87331306 0x5844c1420187a2 0x1d5c2d542e58e66) (w 0x22ec03381bb0b8e 0x39c0b3836d125e 0xb9446d8519090a 0x804340845f08ba)) (q (w 0x1a7c399872f1306 0xf4409389bd121e 0x49e35b8f851c16 0x1834100cd3f0e19) (w 0x157c32283230a56 0x1eec41b88731c0a 0x1862172c0c50d3e 0x47405a8eb10eda))) (q (q (w 0x14c46fe83c90ef6 0xdd432e881302c6 0x32345d386e5050e 0x28e447e847d1c9a) (w 0x17842dd829305ca 0x3ec14f8951086e 0x103a143c0c504d2 0x1a7c48284d50c1a)) (q (w 0x223443842e5818a 0x3e1c67143d190e6 0x31247268f8c87eb 0xfd440a8a271472) (w 0xf443268645043a 0xa4e2f085bb0526 0x15c47b481cd015d 0x195c76486eb1d02))))))) (q (q (q (q (q (q (w 0xa1c02e89750ae6 0x171c0b481171166 0x1a344bc80fb0ab2 0x25bc582897d1ace) (w 0x7364c080c5127e 0x362c51b8cbd03d5 0x7343b587690ede 0x9a44c0897901f6)) (q (w 0x31438782c9004a 0xa2a0e6c1270e2e 0x1ed470282ab1a22 0x7ae13480fb0f82) (w 0x45c2ad806307e9 0x13dc0f5876f1626 0xa7c4a881cd09d6 0x944c0897901f6))) (q (q (w 0x49c062870f0592 0x113c76c8b64839b 0x254427384f7090e 0x2fa21e8c0c9053e) (w 0x359c3758b930a42 0xa1c4ba85730cae 0x25f44bc8b1307a2 0x2c1449f896f0d1a)) (q (w 0x31438787171302 0x9406a80cb0192 0x107c7d986b287a3 0x34ac33d86810ae6) (w 0x69c10f8ddd007a 0x1f0470282ab0646 0x73406580d507a2 0x24fc4b7868d160a)))) (q (q (q (w 0xb244c0802504d2 0x1a7c2c686b70e1e 0x123c2e3829f12a2 0x73609380c501f6) (w 0x12621e8c68718e5 0x802207c00b19ee 0x80634f86290aaa 0x340220fc08f183d)) (q (w 0x5ac0e6447985ee 0xfe10f803e839b 0x126a0e6c2cb0399 0x5ea07fc0ff0732) (w 0x309433c88f101ce 0x12662a98b3e8903 0x29442d5860d1d19 0x2c7c56a8891034e))) (q (q (w 0x2ed43b345778d7a 0x21fc0f889108c33 0x15b430c889114a2 0x183430b8615120a) (w 0x28ec27584f70756 0xa7c4a884370b76 0x14cc35e80c504d2 0xcac55841f18bc2)) (q (w 0x1bfc3de8d568d67 0x12a4257852b01e2 0x294474644af8656 0x28a4322865b10e2) (w 0x1b2c13e890c8ddb 0x1c06003838c84fb 0x7940f78ee10b55 0x33d4235857e8eab))))) (q (q (q (q (w 0x11f62dd85e108fa 0x7842bfc63516f1 0x17841bc8f528eaf 0x1db66c683588ecf) (w 0x149c43484d10f25 0x198409e44d18822 0x149e44b88490af2 0xae618b83cf0571)) (q (w 0x1a7c32b862d0fe9 0xc5e2df80c5053e 0xf423c3c1e1052d 0x1a0c3428caf0c52) (w 0x1e4e3d78f6887a3 0xa7c34f855d195d 0x2be465847af818a 0x35f439186b08feb))) (q (q (w 0xde448d46b18d16 0x2341a581589013 0x261c5d28fa29027 0x37e06f81211026) (w 0x305a40fc12102b9 0x8f405542fb85f6 0x3a72424cd730c6a 0x38ac114486b8016)) (q (w 0xdac3ff8841105e 0x3b5449642298722 0x22360908b049103 0x2c6247acb4b123d) (w 0x12c6d448fd8592 0x121414d8f689203 0x121c14d89fc921f 0x3a045a7845d03c2)))) (q (q (q (w 0x15cc2fb83a700b2 0x1a3c39781771f5e 0xa6e2df8725121e 0x15aa487c16112e1) (w 0x3e6c7a78d370836 0x16fc2fb87190536 0x5dc7d7869f0ae6 0x24a214dc8fd0e5e)) (q (w 0xcac45587dd0eda 0xbac48a85f79d1a 0x78405481a3053a 0x16ac532860d1ae6) (w 0x12c7cd805300b2 0x1a3c062869f0d6a 0xfe40028127058e 0x1a041c783cb07da))) (q (q (w 0x3a463984850d0a 0x1af414d868f0e5e 0xb2439282b3024e 0x16600288fd0ab2) (w 0x164054cd131229 0x16601282c9058e 0x105c20d86b50b51 0x12f42b541a38d3e)) (q (w 0x24742ac82b3018a 0x68c48a81270592 0x117422d893510d6 0x169c54580eb0d02) (w 0x1c943978faf00b2 0x9447e82c9058e 0x16438c88fc80b3 0x220448a4059804a)))))) (q (q (q (q (q (w 0x68e16480a881d7 0x445ea429b8a32 0xa6e163829a897b 0x1db616482c718f6) (w 0x1bac0f782950379 0x18943278e37199a 0x5e42b985c30d1e 0x943b68058837b)) (q (w 0x38340138228852b 0x12243408b7b0b52 0x110462e808f15f6 0x25cc14f8167116a) (w 0x16b44338deb0c46 0x170c06282c70536 0x6f2114c68f0d3e 0x8a448f8cdf0c46))) (q (q (w 0x3a020dec29b0592 0x16fc576873b0cae 0x168c5d242298ae6 0x31cc1028039053a) (w 0x18a4657867b0d02 0x1a3c34f873b07a2 0x12f435a817701d2 0x6f434782290b5a)) (q (w 0x148c07485110a42 0x16414a829b058e 0xac44944039804a 0x16648d8921125a) (w 0x12f20dec2c911e9 0x8a628d8f770a1a 0x317a14ac0150979 0x199a14dc5e10a4e)))) (q (q (q (w 0xeea1e8c5791096 0x21cc3f3842f080a 0x1f9c0668344880b 0x2c0c3b38467003e) (w 0x10ac37686171dba 0x4f44bd84e70ad6 0xa7c4a885bb0bc2 0x14ac2be86bd08a2)) (q (w 0xc3a00fc9450a6e 0x6fe2b981bf14f2 0x6fc4908379003d 0x14ac45f88ad1aa6) (w 0x49c4a282fb02ce 0x249414f869f0e32 0x246c48e892d1252 0x24546db8f45018a))) (q (q (w 0x1a3c35a82c90072 0xd047b4401f804a 0x1c6447a41bf833e 0xce45bc42fb8592) (w 0x9dc231890d0e06 0x3eac0df85a71bea 0x31414f81d502ee 0x15cc605869f0592)) (q (w 0x9fc0f48b78868b 0x9dc1e7890d0672 0x20042b985a7061e 0x1a7c062829f0d1e) (w 0xf3c3ab860884ef 0x9dc0cf81bf0b06 0x7546058345094a 0x15cc17d873b1002))))) (q (q (q (q (w 0xb24062829f0d3e 0x1dc226419f8d1e 0x6fe0028c1b0282 0x1b40a382990575) (w 0x6fc7be83ed07e6 0x68c114840d0ad6 0x31414f81d50a8e 0x1b6002869f0592)) (q (w 0x42403685471eb1 0x16448f81771ba2 0x68e34f82c9033e 0x9de49485bb1241) (w 0xe435a81a3003d 0x1b46f441a3804a 0x5dc39d81d5099e 0xb2434f80c5053e))) (q (q (w 0x67c02c81a30712 0x1ad416480390d3e 0x6f200fc01f004a 0x7e00f80250e4a) (w 0xe61d18827152d 0x7e01282c7003d 0xb24163872f11e9 0x1e4a00fc025003e)) (q (w 0x7a02cc5bf0ae6 0x33478e401f8d6e 0x33638c812680db 0x67e4b984b912e1) (w 0x68e1bc85bb0535 0x1afc51d41bd89e6 0x2ba20eac52d09d6 0x9fe2988393146a)))) (q (q (q (w 0x37da14cc01110d5 0x3e4c37d429b8c2a 0x254444d88a90dba 0x2ae47c886bd053e) (w 0x205a15dc80714a2 0x1fc59542c78b4a 0x1fc59e801f0502 0xa04106801f0502)) (q (w 0x237466742c9803e 0x70a17dc5bf0ae6 0x18b45e781c7173e 0xa04062829f0842) (w 0x12740ae41c3803e 0x18d47db8f9b047a 0x30c11a80c10e1e 0x7c140829f0d3e))) (q (q (w 0x16fc2b982c9018a 0x22340ae40c399be 0x8f4250849d0b4e 0x3edc7cd82cb0a6a) (w 0x1c3c35883410c6a 0x5f414a85fb199e 0x7c140869f0186 0x16fc2b9868919be)) (q (w 0x149414a40c38592 0x207c466417d8a26 0x128424e81610b4e 0x3edc7cd823d1e36) (w 0x25cc0f78d771ae6 0x3f1c29a896103ca 0x15cc344869f0596 0x1c8c06185090b7e)))))))) (q (q (q (q (q (q (q (w 0xa52061c2c90972 0x1c3c2bf41e5858e 0x17ec6be81e1058f 0xa7c34f80c303ca) (w 0x1a2400f8281018a 0x16fc2b982c9096e 0x1a7c16340c38e46 0x16fc2b980c5053e)) (q (w 0x5f452741e583d2 0x127466f84e512e6 0x1c3c1738f9b0c6a 0x12e4344869f08c2) (w 0x1b2c0f485bf0ae6 0x1c8c06181e50596 0x118c13e417d8592 0x164667819906d2))) (q (q (w 0x14d40be82950bf6 0xb2434480c303ca 0x11ca061c7230a12 0x36458d817d9b0e) (w 0x2e420f2c9ad12e6 0x3f2401681e50f96 0x169c0cc8f6906e2 0x31414f844f08c6)) (q (w 0x2f3c0d38657024e 0x14d416584270836 0x12e43dc85a9062e 0x1c8c2df85730d3e) (w 0x30c00f8281096e 0xb7c0ac41e58592 0x1b2c0f282e7121a 0x8dc212842703de)))) (q (q (q (w 0xbec5e785a90bfa 0x142406183cb0f72 0x1a2434f85730b7e 0x30e16484b70972) (w 0x12e425b8b571359 0xb2425b891b0592 0x115478187ba83cb 0x1e3c4b68745104a)) (q (w 0x2a2211bc29f12a2 0x1dac3db427d892a 0x1e5c6eb896d046e 0x2544197833106a6) (w 0x60c06c8269053e 0x292c1a683c2858f 0x23fa16fc0f700c2 0x22ac50489b51506))) (q (q (w 0x1eec3e18a7b144e 0xf0c3f48dcc85cf 0xaa458481131bba 0xb1c16f82e71332) (w 0x10dc0b1829f12a2 0x9a406c85bb04fa 0x16ec163c27d030a 0x25e44ba8b2312fa)) (q (w 0xb7e0b580d904d2 0x24a44908809058d 0xd3c06c8269124a 0xb7c165827705be) (w 0x30c0f28723058f 0x7c36a82c9096e 0x3c4216fc58d018a 0x11dc32e898d1532))))) (q (q (q (q (w 0xb9e2dd83791412 0x25b436184330fe5 0x355c7888e5d1b9a 0x29443f5830d15ae) (w 0x2044403880d0f86 0x61414f895105ce 0x3642dd837904fa 0xb9e195816104d2)) (q (w 0xc5e3e0876f022d 0x25b411b8d5700c2 0x364134829f12a2 0x29ec2298a08846f) (w 0x10cc21788a30fe6 0x185c1738bc90dfe 0x254417683570f2e 0x9f40c1832b053e))) (q (q (w 0xde42dd826901b2 0xce607b8ddc85cf 0x90c56b8d571332 0xb9c6eb84e10f76) (w 0x6144b9832b046e 0x16ec48f827d0596 0x27444ea89d906f2 0x79406c872305be)) (q (w 0x9a414f89510b1a 0x12e436a80c5003e 0x2c22061c0c30592 0x282422a82a90672) (w 0x28bc3dd87b51572 0x254417683251bae 0x79606c8269053e 0x30e061870f024d)))) (q (q (q (w 0x25c44be845b0901 0x1fc5ac872702d6 0x30c391801f0502 0x2c1416588be8593) (w 0x147c14a42df82c6 0xb2416f42ed8a1e 0xce60b0896e8593 0x23321a2c2c906c9)) (q (w 0x276422d81610902 0xd143928a5d041a 0x1b5400f82810592 0x5f2164c0c30e46) (w 0x3da40d382ab06e2 0x70c5e7844f01e2 0x9a41d18a59152e 0x16fc2b982c901b2))) (q (q (w 0xa7c39382cd1f8e 0x30c00f8281018a 0x1be42ad847682fb 0x1eb43da8a511572) (w 0x5fc54482250cba 0x9a41b8870100b2 0x49c30680d908d2 0x1a246b98f1b0b4e)) (q (w 0x337c0be8f9b0146 0x16fc34f870f0592 0x1c9c16685350ae6 0x7c14080c5053e) (w 0x30461b43458e46 0x17ec3738295121a 0x169c2318345199e 0x3e6c6b980a31e36)))))) (q (q (q (q (q (w 0x1a2434f853502fa 0x1c3c66f85730e46 0xa7c39382cd0b7e 0x30c00f8281018a) (w 0x396410b8a648147 0x2cf2060c58d034e 0xa0403f87270146 0x197461540a3803e)) (q (w 0x2cfc54487ad0a56 0x9a400c81851996 0x7c2c682c6868b 0x11a439186d5018a) (w 0x1c3c09380a30592 0xb1e392891f0147 0x16ac3d6852b08c9 0x6640e38225167e))) (q (q (w 0x3d3a1a6c57302fe 0x1646f583a302fa 0x1c8c0bb869f069a 0x2334140820d0d92) (w 0x1c3c093832b02c2 0x7c36a8a5d0592 0x171c39280a3018a 0x5f60618689058e)) (q (w 0x228c5f381e50f2d 0xb9c6eb84e10f76 0x27441bc8345046e 0x27544ec82f302fa) (w 0x49c392820d14ba 0x314140858d0e1e 0x30c39181770daa 0x28c00f82c901b2)))) (q (q (q (w 0x30e71a89aa8147 0x355a0bec54d1bd5 0x1352106c6bd1b2e 0x28bc3d68a3717d6) (w 0x26b211bc2690456 0x3bda163c96f0e66 0x4bc08f81dd05aa 0x1d843bb878d00e6)) (q (w 0x1b8c1bd896d0006 0x222c23b865d08a6 0x3dc0b082c709fa 0x16340af811701e6) (w 0xbfc068829f12a2 0x1df43b787ad146e 0xacc52b87b51572 0x7c13480a302c6))) (q (q (w 0xfc5254073818a 0x115400e81130556 0x163427e888b08ee 0x28dc068829f12a2) (w 0x295c3da8ab90f5a 0x76062801f04d2 0x7448d82cb0671 0x28c0b182b300e6)) (q (w 0x14547408c76803b 0x2ecc7348cb30a16 0x1cbc0bb869f1e16 0x151c22d8bd70d1a) (w 0xfc399890e807f 0x139c0a84073803a 0x16ec3728c4b06e2 0x1ecc42582ff0bc2))))) (q (q (q (q (w 0xacc52b875d113a 0x31400f82690146 0x27444a584988227 0x28c38b89d90226) (w 0x1534375411f91f2 0x16fc4a585df167e 0x44c4e886df0ae6 0x1d7444e82ff0c72)) (q (w 0x49c28386bd11f2 0x28c1598a57023e 0x44e00f80c504d2 0x2764398816112e5) (w 0x7403989bf0226 0x12ec25b89be80e7 0x760b1801d00e6 0x12dc34685070d0d))) (q (q (w 0x28c271407388b6 0x47e0518baa8227 0x44e49682cb0225 0xb41038ca9171d) (w 0xc3c17d8609000e 0x15cc34580a31f4e 0x40c5bb412f8b7e 0x6640c985a703de)) (q (w 0x11a429a812f00b2 0x3b2466f862b11d6 0x16fc2b9868b0cae 0x7c71a8c3f0ab2) (w 0x3b24424412f8de6 0x64c18781c305a2 0x49c35e8b610332 0x24540b4812f1166)))) (q (q (q (w 0x36423485590146 0x15cc2df868b09e6 0x7c71a863919be 0x13341b98d7a825f) (w 0x1bec49d8477085a 0x294455c883b150a 0x5fc14687ad0f6a 0x36bc09386bd16c2)) (q (w 0x5c417e812f12fa 0x15cc2df8cdf0c1a 0x9a414f89510d16 0x25e427980d9018a) (w 0x37ba097c01f1c6a 0x1bec36e852f0662 0x49c35e842d150a 0x25444828daf0c1a))) (q (q (w 0x292a0afc0c5053e 0x114c3f98d7b12da 0x10b436e87f70bd6 0x1f0c14f89510d7a) (w 0x2ae444d8a7b106e 0x8940c182691996 0x3645ad88110eba 0x1c5c09341c389e6)) (q (w 0x25e40af856d0386 0x29ec41b880714a2 0x8940c18ab91136 0x20443ae8a2f05e2) (w 0x13cc06c8e3516b6 0x7762e3801f018a 0x7744be8fa10509 0x24545ad8ab91136))))))) (q (q (q (q (q (q (w 0x38d4462812f12ea 0x47c00f80d909e6 0x38461287fe825f 0x1cc22d868d18e6) (w 0x14845c941dd896e 0x14d43ff84d9195a 0x15cc2df8a59059a 0x12dc22d807303ba)) (q (w 0x25bc46288eb0d1a 0x7c14080c5053e 0x148400a412f825e 0x11ba0eec4d9195a) (w 0xdac1e683d7095e 0x116c30681dd0b4e 0x5dc3278e3683bb 0x1bac1fd8150850b))) (q (q (w 0x5c26c8e811dea 0x170452c828503ba 0x31434f84b708b6 0x16fc2b9868b003e) (w 0x22743fa40178a6a 0xa243d9875d1096 0x1cc24c428585ee 0x740b5812e8513)) (q (w 0x169c07088be825f 0x12dc3468c73184a 0x1cc45f42c788b6 0xb1e1658731058e) (w 0x252c01c878712a5 0x1a7c2b985bf19be 0x7c14080c5053e 0x12dc16587310146)))) (q (q (q (w 0x1cc44944039858e 0x1a7c490891b0562 0xb1e1658039023e 0x246c49481bd1241) (w 0x226c2b6815e837b 0x2ae40e18a51106e 0x2d6c492880714f6 0xbc417e84f301b2)) (q (w 0x248400f80c502e2 0xb2c35c81bd1236 0xb1c01c811f024e 0x20c42c1415f8e36) (w 0x15cc345801f0502 0x34bc44e41bd8b7e 0x177c5b086dd02fe 0x9a409381bd0d7a))) (q (q (w 0x16fc2b9868b018a 0x13cc00f80d919be 0xe408f871b0596 0x4bc01c8a9b02be) (w 0x1ccc48f4039803a 0xb2c48f411f8596 0x17b42688e8c825f 0x57e54a84fb0c5e)) (q (w 0x1e7c675877f02d9 0x1f9c27d84ed037b 0x178423e81a3080a 0x25bc4be8b230b76) (w 0xa7c4a8897912ea 0x3dc0f28044858f 0x26645f385ed068a 0x294444e83791aae))))) (q (q (q (q (w 0x1d740b389e7146e 0x28bc2708ab10f5a 0x5dc35e858d01b2 0xdfa022c32b05ee) (w 0x26bc0f2c89d0222 0xcac02289b71562 0x31439782c705ee 0x47c00f80a30566)) (q (w 0x1aca022c0cd0972 0xfc02242c785ee 0x28c39d403f8972 0x2a4c5408d00808b) (w 0x76c639852b0192 0x1a3425b845b00e6 0x1af400f82f7018a 0x228c44e815e83b7))) (q (q (w 0x1eb43ae89370fae 0x26b406c8a2f1bae 0xcac022863903b6 0x25442c681270d7a) (w 0x23e40628269053e 0x25cc17b89d113aa 0x11605182b3003e 0x15ec0afc71713b1)) (q (w 0x28c159801f13a2 0x26b425b828883b7 0x23344b9804503b6 0xfe08f803f11f2) (w 0x1cc00b856503b9 0xa7c34f84b708b6 0x15cc345801f018a 0x6646cc40178b7e)))) (q (q (q (w 0x28c00f82811216 0x1162df85730d16 0x169c05e80bb0e09 0x247c29a890b008a) (w 0x26b406c893709ce 0x195c6d78caf002e 0x16fc2b9868b0502 0xbdc46688f9007e)) (q (w 0xacc00f811f12e6 0x227444140178146 0x2aa43ae88630fae 0x254451784fb09da) (w 0xcac35e82f7053e 0xb3429a8368808b 0x12dc0398151195a 0x15dc2738045135a))) (q (q (w 0x25cc17b8017024e 0x1a7c47c89d5119a 0x3141348281053e 0x47c00f80a30566) (w 0x16fc2b9868b0aea 0x32b42d34017807e 0x37442d340738b82 0x12e42b98c0b0e5e)) (q (w 0x364c44e40bb8b7e 0x177c5e986df034e 0x3da402c8583005a 0x1a7c17b80bb0332) (w 0x7c05180c504d2 0x1c6409386bd0ae6 0x164a02cc68b0b7e 0xb3439781770a8e)))))) (q (q (q (q (q (w 0x7c14080c5053e 0x25bc38c81270d7a 0x2ec28c80728177 0x302c1668059118a) (w 0x16fc00b84b90e5e 0x47c01f868b0ae6 0x31414f80390566 0x74051801f0502)) (q (w 0x33201ccb2b002f 0x27344e28b7d008a 0x15d400f80c50146 0x5c01c89711356) (w 0x15ec39789c8807f 0x25c44d5803f1382 0x5c4e6801f0072 0x794558403f8146))) (q (q (w 0x1c64093832b1852 0x272400f82f7018a 0x25c405189cd0e5e 0x175a02cc0170072) (w 0x183455886fb0196 0xf470686bd0656 0x1d7c38c882f024e 0x1644e085730b7e)) (q (w 0x12ec656872f1392 0xbdc01f868d0a32 0x254434f803912e2 0x232c0628269053e) (w 0x28c00b89cd003a 0x29cc680401d803e 0x339c78840398dbe 0x26fa01fc3310c2e)))) (q (q (q (w 0x5e00b801d15ba 0x174449283ab0399 0xb2c4bc401d802e 0x1ce00f82f700b3) (w 0xb3205dc6bf1991 0x31414f811f8e66 0xae20edc01f0502 0x1a2c5e78a650842)) (q (w 0xa5c0f1823503c2 0x7c14080a3000a 0x123c2df855d001a 0xa7c34f8573002e) (w 0x146446241dd818a 0x79625d82cb090e 0x36b211ac2f717ed 0x3a9c46984bb0a32))) (q (q (w 0x224406480d11366 0x1cc6138039046e 0x5c05182690d3e 0x17542e7801f018a) (w 0x27540b580588513 0x1a2c2b985bf0512 0x3ef202cc9e3124a 0x2ed42758aa115c2)) (q (w 0x157c1f0832f114a 0xcc46cf8891106a 0x1af43ac85331f7e 0xa5e21b829f12a2) (w 0x3b2402a83370159 0x22b40ee804b0112 0x195c45f891b122a 0xa5c09381cd0f5e))))) (q (q (q (q (w 0x15cc2df8cdf0c1a 0x5dc247869f0d16 0x58c2ac863900b2 0x5c062801f0e0e) (w 0x5ac405816902d6 0x83431e8ada80ab 0x3ec17b8c8b1ab2 0x7c5b481dd8d7a)) (q (w 0x27440668017018a 0x34aa14bc0551242 0x3cac0f542b9807a 0xcc476842c981b2) (w 0x2cbc3fb82fd05e2 0x3642288f2b046e 0x1af407d82690b1a 0x8ec6008b4485a3))) (q (q (w 0x29941c8805700a6 0x6ec70680c1179e 0x146465687ff007a 0xbfc17e82f1118a) (w 0x5c00f80c50d3e 0x17042df85730d16 0x1eea173c4bb122a 0x71c155858315ea)) (q (w 0x13546a442fb834e 0x56c4fe852b02fe 0x15c02981e10476 0x2f3c53285ab1a56) (w 0xb444b782e705f6 0x245406686f30d7a 0x28c134869f12e6 0x7c06280fb091e)))) (q (q (q (w 0x16fc2b9868b002e 0xb9e0ed891e85a3 0x1c6c09342fb8596 0x3844808840866f) (w 0x15c42ff852105b6 0x17046b386eb052a 0x26b476488cd116a 0x49c32b82e70e32)) (q (w 0x5840b381dd046e 0x16fc17d82d105ee 0x15414b868b0ae6 0xa04062869f00b2) (w 0x5c31c80a3003e 0xe405d87ac80ab 0xa7c4a881a11a02 0xe1c034803a80b3))) (q (q (w 0x50461181211082 0x1f402c80c905b6 0x18a414a83db0a42 0x22d40938d67195e) (w 0x774466817f0306 0xd3c0b0828502ce 0x31400f82690502 0x178400b86390146)) (q (w 0x2fdc4ea80550b76 0x73205dc01f046a 0x7c21b801d03e2 0x762dd85e1002e) (w 0x2ec4d6857b17ed 0x332205dc055003e 0x201c27d84ed05fa 0x1144504813d046e))))))))) (q (q (q (q (q (q (q (q (w 0x4f614f895101b2 0x8d64b781dd0199 0x31434f82cb027a 0x2ec02a801f002e) (w 0x1cc11b89b2827b 0x7c062869f027a 0x2fac5fd4073802e 0x1f0c51884d503ca)) (q (w 0x227444880c901a2 0x9a434f8c290072 0x1af402a85e101f6 0x1a3438c812703ba) (w 0x4f6062801f002e 0x1a7c0d382b90181 0x1d52060c017091e 0x18b47048005034a))) (q (q (w 0x16ac69581e103d2 0xa0434f8a650b5e 0x5dc00b848f003e 0x39c58b8cea834b) (w 0x6ec0c387ff1166 0xaac3df87eb034a 0x231428c8cad0182 0xbac17f82fd05e2)) (q (w 0x1c6409381dd027a 0x1a3425d82890596 0x9a400e80bb00e6 0x18e406280fb003e) (w 0x1542dd8575002e 0x2d1a05dc1db00e7 0x10dc172855b050e 0x1cc49280bb123e)))) (q (q (q (w 0x178400b848f003e 0xa4a039c0550b76 0xcdc48a40bb89ee 0x5c00f816b03e2) (w 0x247a060c92500aa 0xa0414f80c1023e 0x3c3a060c01f018a 0xcc472c8aa10732)) (q (w 0xaac7678e4d18be 0x104c5a688991c0a 0x212c22b87c30eba 0xf444278845109a) (w 0x9a414f89510af2 0x1af42dd85e101f6 0x4f617f8038823f 0x271c10288c50192))) (q (q (w 0x7744bc811f06e2 0xb2c38c81270d7a 0x7c062858d0976 0x1a0402a85e1002e) (w 0x47e06080730ada 0x5c00f82350189 0x38fc060811f0596 0x17842dd80730ada)) (q (w 0x47e00f801700aa 0x8020d2c2cb0181 0x3b3417a889d1d1e 0x7c06284e70a42) (w 0x2e220edcd67002e 0xe64030805911e6 0xc941948e59153e 0x3ec70282ab06aa))))) (q (q (q (q (w 0x1784142818305ee 0x376a0f2c2690b76 0x3d4c68083710192 0x76c0f287bb1552) (w 0x5840ee88cd024e 0x27540d2897305ee 0x7471f811f135a 0x19b4340856d0182)) (q (w 0x5c062858d00e6 0x1542dd85e1003e 0x774066891e803b 0x5c062801f02d6) (w 0x4f2039c01d0b8e 0x1ccc48a40c181a2 0x33600e85c700e6 0x1af429980bb1475))) (q (q (w 0xcdc2f0843703aa 0x2494066891f02d2 0x7c00b80fb00aa 0x2454062829f12a2) (w 0x7600e85c700e6 0x24b40e68a431a4d 0x7408982b280ab 0x154159401d8146)) (q (w 0x5c07d80a3003e 0x171c4944055818a 0x24a2039c01d0b86 0x2092051c97d0596) (w 0x18c030888f162a 0x100c6b640bb81f6 0x30740d380cd8c1a 0xe644548b451b3e)))) (q (q (q (w 0x223c3a28b13007a 0x25442c6879d0f2e 0xcbc07d848f053e 0x22441f08fbf0662) (w 0x1d6441a85330d7a 0x1b7a089c0d50196 0x45a08fc2fd1e26 0x3ec2c681130176)) (q (w 0x1e343cb87690a66 0x22443d6811f0eca 0xcc413486bd0eb2 0x25e405dcfbf065e) (w 0x249405d411396a6 0x7c03981130596 0x15400e8017018a 0x27ec39789d480e7))) (q (q (w 0xf9c58f40bb803a 0x87451c88691962 0x8343dd85370a72 0xbdc6458d59128a) (w 0x3ec14f895112e6 0x1634397812f0d7a 0x2ec00e80c5003e 0x5c02a812700e6)) (q (w 0x21bc08f8e8280e7 0x37fc0b38aa91472 0x8343dd8539043a 0xbdc6458d59128a) (w 0x1cc49482cb12fa 0x3ec00f82690b1a 0x15435e801d018a 0x24a200fc017024e)))))) (q (q (q (q (q (w 0x5c00f86f3039a 0x5e00f8717003a 0x276202ac717003d 0x7400b80550e32) (w 0x294c6144017803e 0xf7c6f2401d9ca2 0x32fa00fc6470c9a 0x32b202ac56f0b6a)) (q (w 0x40c25640738a32 0x59c45840bb88c6 0x40c08487fe818b 0x17940c18bf28227) (w 0x36e448f4127848a 0x4f61928640825f 0x24720d2c6a117b1 0x14ac2a381cd84e2))) (q (q (w 0xb8c04f814083ab 0x6fc7638cd1024a 0x27e45e856b1aa6 0x51a0edc2c1123d) (w 0x2340478eb70452 0xdc0168083015e 0x81c0ce408380ee 0x161428d8608833b)) (q (w 0xc740158029028e 0x79c490819d045e 0x1dc002824104ca 0x245401282f71252) (w 0x5040a6809e8057 0x2bc04780290452 0x1dc041802b004e 0x176c2c289208057)))) (q (q (q (w 0xd40a283971aba 0x6fc60d891d006e 0x159c21f8445092e 0x1adc15e86b50056) (w 0x2454159892f1252 0x1ccc39287190e5e 0x5c49181db0ab2 0xae03b80050d46)) (q (w 0x20e455885b1cc9 0x39420cece810905 0x1c9c49641db961e 0x17842f38e8a83bb) (w 0x79e3c58a6a83cb 0x10c432441e98e92 0x2e6436e84531132 0x114c49d41f189e6))) (q (q (w 0x76c451843114f6 0x7c42f38c7d1ca2 0x1e6c3b287a50492 0x183c35e8d950f3a) (w 0x249448b871b125e 0x13cc00b8923069e 0x5c417882fd01b2 0x1ccc48f87311252)) (q (w 0x247c0b481b10b16 0x14840a841b18e66 0x5644988c5883e3 0x1ccc0b4891e8403) (w 0x8a67b2891c840f 0x24bc49480171246 0x10642a88200846b 0x3b1c456808f046a))))) (q (q (q (q (w 0x237c2908511040e 0x1b54399891f0e62 0xd6c38d81b11236 0x806399891f0c0e) (w 0x15346748e8116e1 0x2474734852b0aa2 0x237c74f84371eca 0x1af449480171246)) (q (w 0x247c38d892f0402 0x6c448d87310e66 0x81c0a88228840f 0x1ccc48f80171246) (w 0x6c448d87311252 0x6c6100871b125e 0x6161c081851a3d 0x341a0eec1b103b9))) (q (q (w 0x40c5d6420184c6 0x39ca103c33d0aa6 0x155460442299876 0x19ac33e8488846b) (w 0x98e0ee892a846f 0x99603180d5022d 0x1882142c1ab0559 0x3dfa143c1ab035a)) (q (w 0x1ec37480a5009a 0x33cc74342898846 0x1dc6238b8b070e 0x39c68d429399ee) (w 0xae600b892a852f 0x23bc01242bd9246 0xb4607480248583 0x1ce430780171245)))) (q (q (q (w 0x2d2a172c92f1252 0x3ec2ab42e783ba 0x56411680a485eb 0x30dc6a98ec685f7) (w 0x22460d43298a8e 0x323c0ab815b1aa6 0x3a60748434866f 0x4c6098822d02a5)) (q (w 0x4c40a285491eed 0x1f4c05b80b9172e 0x237c05580a70052 0x248440484728673) (w 0x177c2fa84d70342 0x30820d0c91b0802 0x68476343458cd6 0xc2c0ab892d0a82))) (q (q (w 0x9405b80e1045e 0x80c116808f011a 0x29c66a87d3122a 0x237c6d488a1015e) (w 0x68609b813b0192 0x4c2035c08900d5 0x237c05583390092 0x1ae0d0806b026e)) (q (w 0x2841718b97198d 0x10fc2228ec70a82 0xd142bd89208143 0x3d44968d5d1236) (w 0xc2c01287cd01c2 0x2240468cd50fa6 0x28445082fb122a 0x10fc4948ec70a82))))))) (q (q (q (q (q (q (w 0x4dc0358449088a 0x11d2035c8df0276 0x9dc37085e11012 0x1aec1a284fd1242) (w 0x24a455d84e5125a 0x3d62a0856708d2 0x335c55d8263063d 0x84407a891b0c7e)) (q (w 0x55c16c81ef0412 0x2343e980bd016e 0xbac06488df0112 0x1504224806b117e) (w 0x2f621f84451d8e 0x21c3e9804905f5 0x150405e8b9702aa 0x237c222843f1d8e))) (q (q (w 0x1a5c510406b80d6 0x1ba40a58c94810f 0x2d8a05eca5f04b2 0x9207ac811113a) (w 0x63c0124131862a 0x4ee14e8024826f 0x3ba076c28101d9 0x39401240ef8502)) (q (w 0x52e347802481cb 0x920c7c69b0049 0x65401241a18d32 0x82613a8024832b) (w 0x92116c3070049 0x66c0124197832e 0x8be14082cc8337 0x9212cc2810639)))) (q (q (q (w 0xa045ca42758632 0xa765d2802484ef 0x92166ca9d0049 0x30bc01240c7818e) (w 0xb8e61c802485b3 0x9217dc2811dad 0x36440124307930e 0x1fe140807e862b)) (q (w 0xb6a18cc2811d35 0xa0410542db8502 0xc761408bec8417 0x9218fc2810ba5) (w 0x103401243399906 0xd361408d28868b 0xada1a9c28117d1 0x38c01242818502))) (q (q (w 0x5e60bc802481c7 0x9206fc0df0049 0xbd401242b79352 0x96074802485eb) (w 0x3a64dc80171361 0x29b21abcf610c31 0x1af437d8a190822 0x1444290829486d3)) (q (w 0xc5e18b82aa86d7 0x272a1bfc6bd1595 0x27344df83818e4a 0xc1a1c4c9710162) (w 0xf321c9c29d17a2 0x55c43c80890242 0x3c9c45c823502b6 0xeae0bb86a90692))))) (q (q (q (q (w 0x8b6104822d0275 0x12d422d86970339 0x10363538c6687a3 0xc0217cc2ef05f1) (w 0xb72180c2fd0306 0x126a16ecaa91472 0x29445188cff1c8e 0x1096020873e8843)) (q (w 0xd1a213c01712fd 0xe54493434785fe 0x22dc4c78c1e8863 0x2d6c4f441e383c6) (w 0x19f416c443594f6 0x9d4168852313ae 0x32c41f385ee85b3 0x25a232c2f70dc2))) (q (q (w 0x10cc5288a3f18ae 0x21141218245085e 0xde47a08f3d1452 0x119e30785b70ade) (w 0x1efc47688571cdd 0x11be1958b1b0c1e 0x11ce2dc85e10961 0x11ca09ec13d1bc1)) (q (w 0x212c76d447589e6 0x117c22e82988903 0x122602b8f308533 0x2a3224ac67518c9) (w 0x125e5288a310a66 0x247c24cc2e71255 0x1296215856a893b 0x63c55f86971241)))) (q (q (q (w 0xdc41f68299090e 0x66c09d44ad890a 0x12c62908c968337 0x237c73485190151) (w 0x24ac0ee82e7123e 0x24ac173891f0a8e 0x24ac0ee80a8897b 0x374c44e8bb48153)) (q (w 0x2482267c6bd0eba 0x1a041b885831f02 0x121c24283530416 0x1a3431c86d503ba) (w 0x10ac49584bb0a32 0x2b0415a805a8417 0x3df445e83370142 0x39c0838167115a))) (q (q (w 0x2454174820b052e 0x183c31c84bd03ba 0x14642b580171246 0x28649584bb0152) (w 0xadc7be88bd0531 0x284489822f0bee 0x245434680a90a32 0x18e435e84bb03ba)) (q (w 0x24ac00b89230c1e 0xdbc3318e028143 0x22ac45287c310aa 0x245448980d31d1a) (w 0x1bcc25e891d03ba 0x5c491860f0d7a 0xba4495420b9256 0x191c4328cd0845f)))))) (q (q (q (q (q (w 0x37dc047843f191e 0x1bec63f88ad0646 0xc340b2862f1c8a 0x224444c87dd14a2) (w 0x1b8420188bf113a 0x245c273863f0a32 0x12f448e81dd122a 0x5c491860f0d7a)) (q (w 0x129432241659256 0x37dc36f8899061a 0x1bec63f8539065a 0x245448b8bb91c8a) (w 0x12ec25e891d03ba 0x5c491860f0d7a 0x16cc10581651256 0x12b42b542978142))) (q (q (w 0x22b414588bd0192 0xc341b78d5b0cc6 0x229c5138a3910aa 0x59414b88a3114a) (w 0x16cc105822f099e 0x245c492860f0142 0x77448a80171246 0x24ac25d84bd123a)) (q (w 0x596397892a8143 0x284105c72f1251 0x34c1da40a19256 0xb9474f82f51226) (w 0xadc0b2844f05d2 0x28407582f70a32 0x5c491868d0de6 0x12f448e81dd122a)))) (q (q (q (w 0x36e436a892b0976 0x28649586131256 0x2840b2c2e7123d 0x1cbc77540a19256) (w 0x14ac173891f0e32 0x248c25e891d0142 0x692050c92b002e 0x15ac76381091efe)) (q (w 0x33e42a38d530652 0x24ac45684b90d42 0x3a7c1388d5b123a 0xc3430786390b1a) (w 0x22fc279891f114e 0x228c51c8b1f09fa 0x8be050891b1ca2 0x1d140c48eb10e9d))) (q (q (w 0x6ac14387970f12 0x34c4cc8b83035a 0x51c03882e91226 0x1bcc2ba8917124a) (w 0x2d2445587c314a2 0xbbc35e88a31472 0x8bc17580eb05ee 0x394448a892b0daa)) (q (w 0x3df2038c0a11236 0x33e44368ec703aa 0x356c48e88ad0d42 0x18e4038834504e2) (w 0xbdc453830d0c1e 0xb9c48f822f01d6 0x394448a892b0daa 0x73625c81cc80e3))))) (q (q (q (q (w 0x247c0e68e9f00e1 0x18e42c6892b05ce 0x1c40d8892a80e3 0x191c0ff835880e3) (w 0x3bbc49641b1848a 0x98c48a8db700e2 0x24ac397816480e3 0x1c603881cd9252)) (q (w 0x24aa0eac2631229 0x1c449781ff8e32 0x247a038c499123e 0x1cf20ffc49903fe) (w 0x51a117c6cd08c2 0xaf2072c07701ca 0x10bc322407180e2 0xdc40bf8ba084c7))) (q (q (w 0xa5e06c85810b06 0x12e40d2886d0759 0x39ac06941a58d42 0x214471782998646) (w 0x22b215ac60f0de6 0xad44388d5b1efa 0x100c20581a51d8e 0x248c30785b90a56)) (q (w 0x77448a86a10972 0x15ac67c8f4a856b 0x123c295853b098a 0x7dc3b28829123e) (w 0x356c3258645115a 0x245448f84b9124a 0x1c9449641f783ba 0xa644388a511c22)))) (q (q (q (w 0x183c379887110a2 0x77448a86a10972 0xa6425281f68533 0x247c49584b9056a) (w 0x16e4038852b0932 0x7de15c89230c1e 0x111421f81a51d8d 0x24546ad88ad0ad6)) (q (w 0xc3449581dd0972 0x183c2dc8c57114e 0xc9c0ea42b59246 0xad6295849d056a) (w 0xa6412184a50c95 0x24ac0ee84b9122a 0x248c30785b90a56 0xad40fb8499123e))) (q (q (w 0x7360e680710572 0x39ba0fbc6af1cd5 0x36e210ccc350432 0x24ac24c891f039a) (w 0x371445484a6839b 0x205458987d51122 0x12446df899d0c1e 0x15841958451072e)) (q (w 0x245c07d84250d7a 0x5c49180a11236 0x24ac2ba81dd122a 0x73448e81ff125e) (w 0x36345f2424380e2 0x1ac0a24299915a 0x3b1c672812500f6 0x27c7be838d19a2)))))))) (q (q (q (q (q (w 0x237c2b5802b117a 0x245414c86b70142 0x18e400b892303ba 0x247c48e81ff125e) (w 0x14ac49581cd05ce 0x90c489820b00e2 0xae49582e7123e 0x1b8444b8a8715bd)) (q (w 0xac45f80eb09fa 0x7740ff892f0d7a 0x24747a284251256 0xae050891b039a) (w 0x1ae00b83d50349 0x12ca038ce751f2d 0x27e3578463020a 0x3ae4938c3d050d))) (q (q (w 0x1f7453d8a391ca6 0x23b445588a3035a 0x34c35e860f1c22 0x246c48b8925125e) (w 0x248c38c89130142 0x3a7c1748929002e 0x9dc49580170e5e 0x139c050891b069e)) (q (w 0x3b1c201851d125a 0xac054851b0a1a 0x249a015c49d03aa 0x2e0409d40a9819e) (w 0x19746ce8e62819f 0x178423341058c1e 0x4bc174892d01a6 0x126448f87250e32)))) (q (q (q (w 0x28448d8917124a 0xac00b89231242 0x34e49581dd122a 0x246c392857b1259) (w 0x245401589210142 0x594069892b03ba 0x126448f820b1256 0x336c4e5402b9256)) (q (w 0x34e165802a8143 0x4be43c80171d79 0xaa0b2cc5513c5 0x106c60c41a5858a) (w 0x7560b088c8839b 0x3d0a0eec7250e15 0x1c940ee897f05b2 0x20a0eec72d0e52))) (q (q (w 0x217c1958d590f86 0x16dc1cb87291416 0x1c944f4807f13ea 0x1cb473881dd0702) (w 0x183c248827083bb 0x120440641ff81f6 0x82e5ad83790b6e 0x2c22121cdb10289)) (q (w 0xcc451b8a511ef6 0x1a403389a084ef 0x39c14942998056 0xf541e7844c8527) (w 0xade79b802a856b 0x2f0a0c9c1930055 0x180c10a42b98052 0xb162e4802a857b))))) (q (w 0x3e2216ccb510dc1 0x6e401542e58d7e 0xb9e2db8f408373 0x5c50884f301d1) (w 0x225446c42e98b1a 0x2f59286 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11438305440071300866067),(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,2040039),(14,38388006967746293205286972),(15,500914421643819640010615308132436888911916),(18,66498779175495411019382836),(19,936845489248256133),(21,168),(23,990895282651873413),(24,6235476935654773530676),(28,37783433354932895636430868),(31,314473646385435442612294574127),(32,16979255381),(33,1022627332334852472087108960310),(34,2576175536713807476393939686580277),(37,9076843046387410083975),(40,113260906021007),(42,309519165776233375327597371445),(44,1393943594504892062658823270782897189607014420),(45,7305658333200229924999),(47,12101573076290661130247),(53,136904298946775),(54,2535563671855448907461400188731396),(55,1071984270166769830),(56,3991987215781210376314564201951288103161774124),(57,9003024536647970824339),(63,139103723774005),(64,71334740861516989099909253),(65,130568674500338612504674366),(66,1117016417478754461),(67,72846304058987637320040653),(73,837764099563708551),(75,2576170584952838601561957374214188),(76,8191282194922742087814),(79,999917328065290387),(80,12618689956779578343446),(81,136905304703040),(84,8052958443916356020440079561826310),(88,38388006967746290789048373),(89,1270064574820999191),(90,126033542186047456325828627),(93,1108007568621101203),(94,66498594793639010098192529),(96,4612235516959246426141),(97,64685353331873199203819573),(98,100065222336566),(99,118208037281844),(102,70126220897272134661693519),(103,6896623436806820511134950149881908),(105,2040001),(107,1824004582758588422),(109,68725181423645),(111,77077212084470798091427892),(113,9002970478055991173172),(114,8117414155483543019572),(116,14227914836),(117,284380816862834625200135811498177092768132582921789446),(118,702643465285042229),(119,954845044417790005),(122,15938549880221713530900),(126,136904230830134),(127,1540282755446136839),(130,63477898510499629484506816447320481875),(134,1080982120351064196),(137,968379483135443008),(143,114859316620756203868667949),(147,34156213151735781605679149),(151,119860593524838),(152,103915459944500),(153,477902286114187410320435323021),(155,95119098552372),(156,8154397711225463095432),(157,9002857882567748780084),(158,262473513872351470606270898180),(164,6493952054910864425096),(165,16712114228),(168,1121517267924459716),(175,1148554809210437728),(178,1603406818850963541),(183,32040223829836485148057604),(184,563003285440004149),(185,1301598570319036460),(186,218259904036963),(187,1966243),(188,1085494519158644788),(189,80273342496881),(190,8265145765950108827744),(194,257522057164249040121491521541),(195,66498779238543056218144881),(196,1315106070263595045),(197,1315106069726666756),(198,8560320689428623818916),(199,16443416628),(201,15369347237),(202,92919806599220),(203,125905424130100),(205,73752924452052736723288116),(206,604183958291987807583545737422),(207,9187455935386055524416),(208,16443547700),(209,4686036006804833140821),(210,1581108),(215,32038674285319895036256262),(216,911220587149068666456068571181),(217,3800421137435417001991),(218,16644833345),(220,15503646887),(222,3657476037803251011857949583505152904318681116),(223,594277717488728213050742702213),(224,1080995317242536077),(225,2576175536713844392406683654479925),(226,1035927981531652230),(228,1103486374928408733),(230,9076843046387410673871),(234,116558702215233),(237,314474553079777631738687881296),(238,1139536065151549495),(239,1806001728584532012),(241,74960522038528517447155728),(242,6653432572926306143540192748372038),(243,122112871425833647401771012),(244,6247229771624680451386450615779332),(245,8681183309035657821827841908973588),(246,555403963680349886941672969790262272868396),(247,102266259734690),(248,9187446939738988642461),(249,1387137825576951828),(251,7261652348774667935541383610040423),(255,38387564205356126589952055),(256,72845455400660107969831048),(258,9187451443338951557268),(259,1148536115432759443),(260,12550823988),(261,3800484193329771479060),(262,38388006954214600514904086),(265,138554371768461),(268,945894393560854487196821233711),(269,8620910540316525224013882622099503),(272,1052364497245899770231578312751),(274,1387155418165714980),(275,1720444885033271343),(276,7464694291124163338986240199745558),(277,3210116313280722427957),(278,9002853371271070253108),(279,1148541614736203933),(282,1148531717184864401),(283,1130522268021588116),(284,4685968444562810036279),(289,72544293960510362747117722),(296,66498041319243261519470732),(297,1085481871150817416),(300,9298023808194401632309),(301,8892267487368790024334),(305,13577312605488510992463),(306,153935184838661),(309,1387141674538803220),(310,15385134050510213914643),(312,572019281996005463),(313,15638257893),(314,139100905775156),(315,15237582629110666403887),(316,42374010715946587046437488984683856004),(318,257522056684557133011378012180),(319,3837359664329499262984),(320,102767107202242958334541877),(321,140204713115744),(322,11437445230550092996630),(323,2150190459327278751542655389589525),(324,8486398587000874836113),(327,37782326446705681499455508),(329,73752408055824055629127813),(330,131956026753228),(331,6896781910058950643047596661841973),(332,136349240926345),(333,2576175538829833561149505236582446),(334,851275997957562420),(336,520010942184180885987145490672198227517491),(338,1022571721747150195295640870967),(339,1396214294936739878),(343,31435281412782840919547912),(344,609131789255329249003517517909),(345,138555176222816),(346,131956093886608),(347,1499188),(348,73752444958323253210849413),(349,6916616149398299423720199720386615),(350,5111761500255376765756093939089548),(351,1581239),(352,1013428127953821748),(354,16175145189),(355,38388006967725399397015572),(356,2555893127109676154583733424791574),(358,9335025395928627650612),(359,124826276807624029391740932),(360,117108525670452),(361,307041168638461097597651427356),(363,126941712344346214680379418),(364,7707919829416659544664131376742421),(365,623988277804234892915739033653),(366,126035128867268016761905172),(367,16711385185),(368,76774980764688875326193806),(369,1139542110049198132),(370,1711436583985127484),(371,1603340847884836949),(372,1135034113918247005),(374,1139542661952872654),(377,38387564029689350561570836),(378,1135023664799686749),(380,15089999660526313381934),(381,1008859098793811989),(384,4612194981816908029997),(385,9335151509363719110844),(386,869298643609600157),(387,9408623198495906701364),(388,1040435979809603719),(389,1139514621251829917),(390,3481969),(391,5111771407403501709985383521550468),(394,9335097462319832473652),(395,2029367048981616689160),(396,702644564997996597),(398,14020390255875379257397),(399,1878101107352944693),(400,314474553079800153585719427120),(410,14462814842529937571886),(411,594279229125663105553351753873),(412,70126147164345635039248436),(415,105015642783906),(416,1031444175261311109),(417,140200551743650),(418,1080950232232017972),(419,14020088513048594522141),(422,85771907293237),(424,9335178530961013309619),(427,2341937569817591202135650259245628383423595000802405007413),(432,6247229771624791176886891294375942),(433,8376949636931804880066890956980228),(434,1139547609150259284),(435,3837386685926659776550),(436,63473212974266446591045718230008610878),(437,1080985420899664029),(438,950348591616016516),(439,13208440776058034995287),(443,1121514519011033236),(447,4686035998005518549021),(449,11953940565911115702276),(452,4340911062544107257598951643602997),(454,116561924366468),(455,125358017388676),(457,631415917375819351915316256820),(463,4685981958660562739208),(464,468430991934283783),(466,5152326320067807220812740979441799),(469,5172628539734697185774289047134340),(470,126457663250566),(471,126458200121478),(474,272378244514514778272236494870),(476,5132024103121295533908185363021988),(482,990895282651816076),(484,15053020595190753755202),(486,923326993851793540),(488,69219305198682468769243342),(489,932334193106534532),(491,986377388634980484),(492,76472860107361394892087380),(494,812186592599971418775486529540),(496,114860939934234693262360653),(498,1711436586065436741),(500,314473646274736963223181254703),(501,128452353245149422426816524),(506,6936846556150277352340245331492868),(510,76776087826007685165916213),(514,15348200035464847679556),(516,13577312604388730724400),(518,9408839394920943370390),(519,65894427121817113412665477),(521,1860056472676393039),(522,128452427041132916653998094),(524,76171514123198172359172303),(526,932341889620869256),(527,7637744775168464658568),(528,1022608598670229526448183894038),(529,15436669071),(530,8322211925),(531,15503720512),(534,1585336894333091919),(536,841831267048722031688428978182),(538,15385701575531854209044),(562,7708216907519667890909367100678188),(563,21103786612797840941451959652892287038),(566,136352328237109),(567,314470925970277376929588224038),(569,4612194981816908349525),(570,4612194981816908390485),(572,11363757335096324431892),(573,604184865318429917035959107732),(574,126035128889805807785902133),(578,990910679573102740),(580,9076694405056833142919),(582,9261364524272049627284),(586,1148548762098712766),(587,15237582622516415488022),(593,8191223658023996309654),(597,999917878962077846),(599,40878142403238244656329596767354413109),(600,7859236316688510255249),(615,420610109544294034534921802653665629536309),(617,124826092304153396034289690),(618,1022612829947960112727198457911),(622,1085494519158989007),(623,136902083084342),(642,12839492374438441811996),(660,1135030266232430748),(696,138554573168781),(701,4612194980716322758709),(706,1062977070777794724),(718,257522661221262924919569956886),(723,131951194325124),(728,609132998218447722479577358476),(734,15385156547615750807578),(748,12987079847173117673559),(749,38388006967746293205090369),(750,1144045712428351662),(758,14020088513049668362285),(759,13429734148748914294828),(760,500916249433740747871159991840370332123180),(761,16644833472),(768,1842008532686258180),(770,1135039063399366828),(772,1135039063399170220),(773,14093884498192760496175),(777,16711950460),(780,4237311749177297981555786200275051154778791982),(783,945896811412547764048678862926),(791,115464222261428487545389103),(792,999885439006564494),(793,131957436235919),(794,1144046262788145326),(795,9335097462319832735908),(797,136903559659584),(801,1477237857751433221),(808,37782141979267693317365780),(820,1103503968993730758),(824,1481734860644581396),(828,9335174015816043831444),(842,76774980764688875527520398),(867,1040457421293019302),(868,139102919516317),(871,1148553160883421371),(873,11437661439067005837365),(884,7674638263315883761806),(885,71335183677961896652873934),(890,169876023050248),(894,4888645092304779248445423617441966),(900,1391660119317725204),(901,139104865665236),(904,16644579382),(926,1126023616599310493),(927,2064508),(928,138555176222784),(929,129659803073003585993244677),(930,1787965337157812228),(931,1711498158918287452),(932,1823994134176776196),(933,123709488275639),(934,436896998315450421),(936,15385147558008749203476),(937,7896026205001935413382),(941,1751958533056086060),(942,3547445),(943,8449599696438547423365),(945,3318029),(946,1769972931565568044),(951,3514649),(952,3547417),(953,3186971),(954,3219739),(957,3350811),(961,3318049),(962,3350817),(964,3252517),(967,3252519),(970,126035017979635242799349786),(971,1783483730447679532),(972,153935319040007),(973,1819512527466643500),(974,1842030525603495980),(975,14499618272979467206722),(976,14794766178158820032578),(979,13134644792563942072388),(981,3350833),(984,13208440776058035019863),(990,3137847),(993,3547447),(994,14942340130748496445506),(995,15827815377532200001548),(996,1080990367291875392),(1006,3547457),(1007,3219821),(1008,3252549),(1013,3481929),(1014,1932101420115869704),(1015,285879952189649323800356369704677015495351146732011564),(1016,462804624196584106184806590227570263031828),(1017,14610298737421724516418),(1020,3318109),(1021,3318111),(1022,999908531435061383),(1023,864771401797632064),(1025,2271892347914856037619194541916176),(1029,136904499298368),(1031,124825649627337670324174870),(1033,1148539962515472529),(1037,38387232159456451411697686),(1040,136355549839465),(1046,1580821747216007212),(1049,1580810202880581638),(1052,8560320698775009263749),(1053,3514721),(1054,1148536114761842854),(1056,1008886589873487968),(1057,8302034751048126169245),(1059,16711491636),(1064,3383655),(1066,3449191),(1067,3481959),(1076,2271904730338006202848682145497134),(1078,9076811514592278274183),(1083,1126021967331893405),(1084,136354073264332),(1087,1860053722890649650),(1089,114859759342613973703311405),(1090,136355616923774),(1091,38388006882169101574660118),(1092,61146779990770191806619569453269368848),(1095,14648255077280829849604),(1097,14056927951404959334448),(1103,3137877),(1104,544751954929962656136533475464),(1111,68009715093579065745014919),(1116,631423777828923345248166854813),(1118,1013430876934627473),(1120,986405429000249492),(1123,1878047778421571637),(1127,1148538865957093533),(1136,66498890031626629103722644),(1137,9408771817283609903246),(1138,4685909891719199383605),(1139,1387155418836852789),(1140,1121517267924459668),(1142,314473646274736963220564008998),(1144,1139529467276009619),(1147,1121518367436087446),(1149,860283745827127432),(1153,869299744127860893),(1156,1121520016703504534),(1164,15384967400829514850324),(1171,102762605791365006471888902),(1176,67102504229050576106823822),(1177,945894393560867997995703713862),(1180,846789374361613980964590379047),(1182,1080981019094589574),(1184,8449599695888791928980),(1186,4686035996358532931639),(1187,1035944469373296661),(1192,1491011),(1206,1787965339640979460),(1225,837764099563724943),(1226,609136020754362200886062203014),(1227,314473646385412919117069566022),(1228,170428463505427),(1229,572019281995890755),(1230,15237402456538739040278),(1232,136349240836228),(1233,6896289168210393001981406527668228),(1234,77076990962235442539315332),(1235,990909028627619987),(1266,563000536660934709),(1269,20771459326487225480858085001590751248),(1272,3210116313280856645670),(1280,16644177985),(1281,609136020865056176677292982406),(1286,76171182027701718755057717),(1291,1540287703718486098),(1292,1720444885033271358),(1293,9150648037628500541540),(1295,114860497212369227316109380),(1297,1720444882952806462),(1298,8301971695703124467847),(1299,3416421),(1300,279807698323500494243930701892),(1301,108313439240333),(1303,1387155418501275701),(1304,3383639),(1305,2810185),(1307,3383607),(1308,3416445),(1310,131401304367238),(1311,14093884496544566927422),(1312,13245334262553636167702),(1314,1099005867796832419),(1316,103374594950228148538884118),(1317,1396149973036736534),(1318,1531274456680013844),(1319,123155772080193),(1320,3383679),(1321,3137917),(1322,309521886228302930912586989648),(1323,1387177408264028189),(1325,139104931807296),(1326,136897519943744),(1327,106115691282594),(1328,519972560685200637016364630313066043916332),(1329,314474553079809160784370073648),(1330,628947897750361596845895303334),(1331,999903583431532686),(1332,140204443664448),(1333,93098061459272188503171076),(1334,262472306053458114634320543810),(1335,3137889),(1336,3800421139085556629524),(1338,1400689311288639550),(1341,3416405),(1342,29319919527918515348176916),(1343,128105990357056),(1346,1720444885033402462),(1347,3449173),(1351,7220847338065807797775501864902677),(1352,1720444885033402430),(1353,14093884496543291547703),(1354,14093884498192558989367),(1360,262470492037476332793191841836),(1361,14093884491596093440062),(1362,8117526762517462917253),(1363,72543814246061062355009672),(1364,3416373),(1366,837766848812695697),(1367,2924885),(1368,2576175538828136249009048058765332),(1369,537330359618613449152261136518),(1370,117110270566547),(1371,136903425425472),(1372,3514709),(1374,12101573076292473503812),(1377,74357719601440902302318798),(1379,1139547609955811424),(1383,1391681012522254396),(1384,6493961058811382923397),(1385,3121463),(1387,11437553318590417354790),(1388,74357940935341591244529842),(1390,136903559749718),(1392,3449175),(1393,3137879),(1394,12618144956902162350135),(1395,3449161),(1397,15053034108739421585474),(1398,623995533130310267332200071364),(1401,1387141674270367780),(1403,11990861078954968186946),(1405,8412652158497456267406),(1407,9371959419221404950654),(1408,136354408882380),(1410,12886179937),(1411,1540298698364862486),(1416,3121495),(1417,3514711),(1422,968378385771675814),(1423,1711437685778513980),(1425,1026926273861558336),(1426,117661570228358),(1428,136901411995702),(1430,12101573076290661130248),(1431,3210116308882340356116),(1432,131954281152609),(1435,9371959420870940672028),(1436,1531274456680013877),(1437,116561118240852),(1439,8523395679932774629508),(1440,1148555905367113890),(1441,28412966863738020437475350),(1442,3468379737511575330854),(1450,139650862661729),(1452,136903425531988),(1453,1531279404817883156),(1454,1720506457818898526),(1456,40546159957512829663711936759556907028),(1461,13208440776058035019846),(1463,27808430157955459302195208),(1466,7084252354570109820981),(1467,1148539963320803478),(1470,563000536660975669),(1473,314470925970277392872976605222),(1475,68007870329103000978653317),(1477,8449599695888791535749),(1478,9408915964910768808070),(1483,122055791108238),(1484,37783433354950489835978772),(1485,936845491261546632),(1489,1932101420115869764),(1491,14020088513050473963612),(1492,555404300916011507175164883964768922746946),(1495,26297162157928486757777430),(1496,3210102802481504755750),(1498,14020088513050473570349),(1499,38387564200843730399445000),(1500,14093884496544566927454),(1501,8302025743849005637831),(1502,3210012724991399206932),(1503,631424986976148929156377723030),(1504,277331515939669825596911108140),(1505,9002984003701568995476),(1506,14056914439506230026321),(1507,3137893),(1508,314470926191642825358326612016),(1510,13245334264205454065726),(1515,8523409190731657134287),(1517,923346238124040346),(1519,9003042556540749717573),(1520,1044962114592628775),(1521,4686035991410395021341),(1522,4685981958110806671377),(1528,279807698323500495343442067494),(1532,14020088513050473963580),(1534,76472675441738631538253972),(1535,1080981565830127687),(1537,314474553079800153584981114928),(1538,812162418363741736170538270741),(1539,12101573076290526912520),(1542,999903582626168977),(1543,75263823593770421912248452),(1544,13208364209916567396390),(1545,8892344050210917417096),(1546,8781650092566125265041),(1549,8855365009064546492550),(1556,14020097521898996146236),(1558,123314344747336099095494722),(1560,1711436584052031547),(1561,136353871487108),(1563,1108005919353659542),(1567,1004420927289540672),(1568,13208337187768912715823),(1569,1711436584253612092),(1570,881516070503235683983752314957),(1571,9003002018100078477460),(1576,69521425950599287018021011),(1577,972895727079120967),(1581,1085481321462112396),(1582,1085494518219399313),(1583,14020097521898996146268),(1584,8117414164280441520273),(1585,1711471770773463132),(1589,1139547059999326365),(1590,626471413061253001856599474333),(1591,9150557956290641444996),(1594,51510140682738183651674896389533696022),(1598,122408425186410819356295234),(1600,1004420928095387712),(1602,1080987069898653895),(1603,9076798001593969721415),(1604,70126220933327874010955926),(1605,38385793119740276307787798),(1609,29319919527918515213860884),(1612,936845491261546636),(1613,792713258406576263),(1614,76171182140351089174880404),(1616,13134644787616005505101),(1617,9408852906269715611783),(1618,11437445232199360462895),(1619,421967749342159459622661963987299036446724),(1621,14093884496543895789647),(1622,9003002018649833971859),(1624,14020088513050138124341),(1626,1585329197751713884),(1627,314474553079800153585719410768),(1628,2535563671855448907461402672087084),(1629,5152356030023180206816579912515638),(1630,421971072473048146018559333621012361478166),(1631,2535581006341135292622127065735221),(1633,609136020532996765652402487430),(1634,1612350795918622799),(1637,11363649242107861958661),(1638,9003096605238333579428),(1641,9076770979996407218326),(1646,13577600837514064396392),(1649,6936846556150277352341345514569732),(1650,67102135271651103778979985),(1651,14130714927699797540944),(1652,314473646385435442613838397520),(1653,1477242807164370961),(1654,56494339993990114379708428226505752596),(1655,8191178622027722571918),(1656,140204377104438),(1657,986405426919800972),(1660,8302025743849005637777),(1661,1540278906820018231),(1662,139103657795686),(1663,15237433991081509568534),(1664,1387141674270367764),(1665,9003002018649834406021),(1666,9187469459386929922181),(1668,8892253978219175354504),(1669,1540300897656692758),(1675,4169432572404477100049),(1676,1657456611449176161),(1680,9076770979996205965462),(1681,188023401275411),(1686,936845489248239751),(1688,9076798002144061571207),(1689,1121518367436087431),(1690,11363757346092111814709),(1692,9076838537839242788999),(1697,1130525566757953671),(1698,15385134050509878386741),(1702,3800443658184346230804),(1704,7637807827212045525128),(1705,8302034751047588880529),(1706,11437553318590417354774),(1707,11437553318590417379350),(1708,11437553330685716389941),(1710,1135039063399170237),(1711,9076798003793396162710),(1714,126035018141776923609833493),(1715,140202431127709),(1719,1612349146651205719),(1720,8301958157414907936913),(1722,9408884439714182652111),(1723,71939646596776409689276550),(1725,2576128490155799620174094440783916),(1727,59243416400319521383055493),(1730,1860038328989499447),(1732,125358352932996),(1733,15385147558008279416877),(1735,188022797295635),(1738,4686022490505305563183),(1740,73753035317191154599231637),(1741,9261373532570816012438),(1749,623995533130310267332200112324),(1753,1076480171736342663),(1757,9187451443338950516757),(1758,311992929976338370547801489474),(1759,1540287703248683030),(1760,12138466567739165966416),(1761,9187514498681872752846),(1763,1148555359436914863),(1764,76473782561670216627486877),(1765,9408852905719624155286),(1766,13577312602188096593959),(1767,136354543165644),(1770,2576128491667288936085707345477676),(1771,1878056575655444533),(1773,1022438075987951764),(1774,30830043577577798159613956),(1775,12876304794493026664514),(1778,279808000370424893023302664236),(1779,314470926191642827008533577776),(1782,16644571233),(1784,1067474069576982676),(1785,2150173130585465956269840052797468),(1786,549710667369995814319500083332),(1787,309519165997544756919495245870),(1794,1396163717401862197),(1797,139653010145345),(1799,9076901588234025877654),(1800,14093884498193834369086),(1801,1139547607136993334),(1802,71335183677954199131553924),(1803,13208364209916567281715),(1804,1013430876867567824),(1805,12101573075742046683204),(1806,1860038328989442086),(1807,1013428127954239645),(1808,116561924366485),(1810,126045163959114853190877234),(1815,124826276857169123924820030),(1816,115457101795693092269465647),(1817,1540300898462031959),(1818,563003285440045109),(1821,1387207095547764772),(1824,9408960932729871671381),(1826,1720444884026400827),(1828,14020088513050138288205),(1829,1842020080779714564),(1830,1711436585125765173),(1832,14093884498193834369118),(1833,11806479219254303899693),(1834,13577312605488242360365),(1836,32040297616812779986280454),(1837,999919526551462030),(1838,1477237858758156356),(1840,14905541226988472623148),(1843,15385147574503235821645),(1844,9187478468785342161058),(1846,8117454704923425013893),(1851,16644833309),(1852,139104865493118),(1853,1531274456545263635),(1855,115465033918169381509677135),(1856,1031444175731146949),(1858,1531279404482338836),(1861,812186592599971418776158175302),(1862,14093884496544365289527),(1868,307041168638452088749129302044),(1872,1711436585125814331),(1873,153941627289608),(1877,1540287703248429078),(1878,13429788191944442880044),(1879,119688268305299409180672066),(1880,218257487446025),(1881,999908531435126919),(1887,1842008535035191302),(1888,3800484193329906098198),(1889,9003056068993060839629),(1894,14020088505352482988085),(1895,114859316620751259287593005),(1897,1004372543476129879),(1901,13134550211474074664996),(1902,21104029996757999467943174895263260718),(1905,15237506058024617959431),(1906,16980516928),(1907,792729751416569992),(1908,72544035543912610829885504),(1910,76472675441733133644497041),(1912,1148540514217754688),(1913,1720444882952609847),(1916,876598),(1917,16710983734),(1918,1324114369768120326),(1919,1144050660901650557),(1923,1842018981268070406),(1924,56494339979131811446129349467662991366),(1925,9076811516241478590662),(1927,1477237858623922246),(1930,67133762608537995128238390456628027445),(1931,67102135280663800927461526),(1936,32038895686787773938122796),(1938,1013430327178862800),(1939,136351724003460),(1940,1878069771338743868),(1941,1932092074602184724),(1948,16644177929),(1949,74357830281905344559308966),(1950,38387564223370526038982704),(1951,1117016417277452433),(1953,16644276289),(1955,136355616923772),(1956,1035947775090065607),(1958,16644178017),(1960,1400667318572466196),(1961,126035128867289459990233148),(1963,16644571292),(1964,609133602681357510002217107588),(1965,1769950940997263366),(1968,945897415875457571913424764975),(1970,572019281996030039),(1971,1873531533537984534),(1973,37783470270965980770877486),(1974,1616849447609221125),(1976,67103315912816914985099409),(1977,940937797626638517488289628182),(1979,1013431426018943123),(1980,2211045119104011747347490360803356),(1983,126457864577158),(1986,139654687866944),(1990,32038895664264827462058000),(1992,1720444884026351671),(1994,14021056788619625930829),(1997,628947897750361596845895565510),(1998,1387177408263913501),(1999,73752777022235678772707524),(2004,6287858970060813425031847625457686),(2005,9076811514592278274198),(2006,8449613206687674122437),(2008,172884213875458018691234231915361341915180),(2011,1144046262788145343),(2012,4685981958110806810641),(2013,13023973340269412933726),(2015,4686035998007800348727),(2017,1121518367436087494),(2018,623997044287548752973023338705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9e2d58b8d0b5d 0x287a194ca0d12f9 0xaa1a9ca7b1472 0xf564ab83818586) (w 0x1bea20dc8470055 0xb0c4ab448199ce 0x2b744df872d0712 0x272438789cf0056)) (q (w 0x106c00b89c30e46 0xaa1c4c9cb0587 0x65401544918b8a 0x4de09b802a832b) (w 0xaa24cc5cb0055 0x65c01541bb8376 0x6de0db802a832f 0x34021a3c6bd068d))) (q (q (w 0xb665548a3905b2 0x16ac1c881a71491 0x5f224ec0fb0b52 0xfbc005417d8aa2) (w 0x4fc20e80af09b6 0x1dc1ae835f028e 0x2ed40388e10894b 0x28e44288a511c9a)) (q (w 0x13dc275887310e2 0x17842b78cb70c8a 0x16e430784370d7a 0x179c27b8cb680e3) (w 0x12b653a8a4a894f 0xda2259c5b913e9 0x5ac52744bd94a2 0xf1e1e3853a89a3)))) (q (q (q (w 0x37ca26bcaad0055 0x76401544d987be 0xb2e16589a083b3 0xaa26dc16b11d5) (w 0x5ac42044e18b9a 0x13964d182e689c7 0x241c39784db1081 0xb2e01582cb0b4e)) (q (w 0x21e42d3872f09c5 0xb2c1e983cd07ae 0x136c06987fe89b7 0xf4c1e683d710f2) (w 0x63c07142cb8596 0x5f62a3817c81c7 0xc721e6c0171b85 0x39c207431d8baa))) (q (q (w 0x21e1e5808687a7 0x1092100c4470401 0x118c62843d79cce 0x136e2e78bc0881f) (w 0x21a21f4c61d07d1 0x24445744e38ba2 0x4ce48181328123 0x61206fc01301bd)) (q (w 0x87410c40dd81ba 0x86630b829a830b 0xc9a14dc2f705b9 0xbdc55842dd8d4a) (w 0x141e2a788b8864f 0x18ba284c4f313d5 0x2541d2450b8d7a 0x143606c8b2e874b))))) (q (q (q (q (w 0x3b0417386d71ac9 0x59401580310ade 0x289c76d8a710aea 0x16dc2288dbf102a) (w 0xaa018c379084a 0x95c015416584aa 0x6460c8802a84ab 0xaa12bc25d0055)) (q (w 0x984015425d84be 0x93e127802a84bf 0xaa126c24d0055 0x19c015406980d2) (w 0x75e0eb802a80cf 0xaa0e8c1d10055 0x72c01541998332 0x71e0e3802a8397))) (q (q (w 0xaa0e9c1d30055 0x65c2c3402b839e 0x6e42d741cf8342 0xb1434b858684c3) (w 0x144e16281ce8a1f 0x1622130c6ad04c1 0x97c609451b8d2e 0x3772293c0770a3f)) (q (w 0x14d6023839704ca 0x35408b801b0519 0x13961ca84e48037 0x2ba231c4631b95) (w 0x153e03c816500d2 0x1d220c7c18f0275 0x25da06bc0d71cf6 0x5622aac01701a6)))) (q (q (q (w 0x93c0f74557811a 0x2164499424f84aa 0xe142c242559152 0x116c7cf455d8bea) (w 0x25941c88bb08ac3 0x85c1848f9b1bba 0xc1411d862b007a 0x117c0a38ac30596)) (q (w 0x235c33b8685089e 0x34406a80cb0916 0x272c52283cb0192 0x16344cf85150ac2) (w 0x6642c085fb0ae2 0x1a5c2b98587032e 0xf3c04385b3070a 0x95c05745658976))) (q (q (w 0x1dbc08b805d1e72 0x9a407d828d0f6a 0xafc4b285650aef 0x3b0c28a85611396) (w 0x161c0cb817f0ae2 0x16042fd83cf010e 0xe1434b85b30ae6 0xedc58345658976)) (q (w 0x227406481171962 0x1d7416d8a310ede 0x2bcc7a187ad0f6a 0x15e650882f701f6) (w 0x3edc2678e3b0911 0x183400682791426 0x1ab41308ac3164a 0x109c17b857912ca)))))) (q (q (q (q (q (w 0x6640cb8a110aca 0x17ec2b885ff02fe 0x282c2c085870bbe 0xf3c1e580870ae6) (w 0x15844e589ff0b66 0x267c28a83850d2e 0x8ec0ae400d8976 0x177405c8563047a)) (q (w 0x1c7407683190cb2 0x59c45b807d04be 0x3b622183cb12fe 0x65c3758ddb0e6a) (w 0x15742fa84010332 0x342598a0b0886 0xe141e783cb0b66 0x1c42006c4bb0a2a))) (q (q (w 0x229c5da8a911af6 0x14dc42988571472 0x9c41b7860f0a72 0x1c845088a130d7a) (w 0x27d44cf89ff0e5a 0x3ce4596415d8ada 0x574375423b916e 0x272c1e783db0796)) (q (w 0x14541c286970ac2 0x12ec1ff87351416 0xdbc0e8851a86df 0xf6c0ae838507fe) (w 0xe1434b85611396 0x12ec39a8a0b0a2a 0x74607d871082bb 0x297c5098ed302ad)))) (q (q (q (w 0x2e405b89070e42 0xb2c505845f0916 0x1a403385f50bfe 0x95c22280af0802) (w 0xe1434b85611396 0x186205bc4bb0a2a 0x2f941cf8e33030a 0x28443908a130d7a)) (q (w 0x27fc1ed85df0bf6 0x7445db40b9933e 0x15a4200418593ea 0x214451889f50172) (w 0x1f9c3f28a3914a2 0x22dc4fa83970476 0x5740d240b99e72 0x5761c285150802))) (q (q (w 0x3cfc1f980b90349 0x272c00683cf02ba 0x14541c286970ac2 0x2e625d87351416) (w 0x10e439081851425 0x15c405b88b71e72 0x1cd450580b90bf6 0xe1434b85611396)) (q (w 0x2de25d89f50a2a 0x65a05cc2511a59 0x16146ed819901da 0x17d416284010dd6) (w 0xe141e783cb0886 0x3b605b84bb0a2a 0x59c45b807d1e85 0x61615b896482bb))))) (q (q (q (q (w 0x12ec05b815d12fd 0x94679f8a0082bb 0x25fc128815d0801 0x12ec28a8385016e) (w 0x1844131415d879e 0x14ac0788ce484c7 0x10bc745436f92ca 0x3ac430087f30fc6)) (q (w 0x51a031c06300c2 0x1b9476682eb05a2 0xf0421783f39be6 0x27fc234855900c6) (w 0xfca1ffc12b133e 0x27fc234855904c6 0xffa1f9c12b133e 0x21d45188ae71a46))) (q (q (w 0xfce1cb83f310e2 0x2594021852b19c9 0x8408b80f101f6 0x1fcc3c887e107ba) (w 0x18c13183bf0f8a 0x28c4573830d1a46 0x224444b88990ee2 0x27fc23483f3113a)) (q (w 0x861cb899f120e 0x33ec50b836f1b7d 0x3262021c397120e 0x32c40128063849a) (w 0x115c02188151472 0x59c45b80210d7e 0x15c42ff8a111e86 0x9440ae85df0bf6)))) (q (q (q (w 0x342ba83cf07b6 0x25fc4e589f5120e 0x158425d80ed1416 0x2dc28a83850d2e) (w 0xe441c182ae8043 0x6ec30085af0fc6 0x113c22f836d007a 0x354065848b0cee)) (q (w 0x9623480c9022a 0x1afc76684091be5 0xe4186889d048a 0x1d740b082f700b2) (w 0x15dc146897f0f66 0x27fc2348269004a 0x282c4cf89cb120e 0x25fc0538a00804b))) (q (q (w 0xafc592804d00a6 0x2844012896504c2 0x17ec2b8817f0332 0x3b0c0e785870bbe) (w 0xf6c1e582730dd6 0x21c34b83850aea 0x15640108573079e 0x14541c286970ac2)) (q (w 0x21fa006c00d0976 0x102c6fb8269099a 0x166410f8047035e 0x183c7088bb90b36) (w 0xbc417e8a5110a2 0x128a010c6d90b9e 0x15d40ba40258a8e 0xcc227838f10fe))))))) (q (q (q (q (q (q (w 0x51c470879707f2 0x160a019c2eb05e2 0x10e34b857304e6 0x303a023c55311ed) (w 0x32fc0af405381ce 0x16dc2b780d312e6 0x40c4d2838b13a2 0x139c0298bc306e2)) (q (w 0x23e42a98d311cd2 0x1a3400b89d30d3a 0x276c20d804708b6 0x14841c28484808f) (w 0x21e6618cd280b3 0x9cc2b981991071 0x3b66818318816f 0x21fa0aec38b1785))) (q (q (w 0x57e4288a51020a 0x29445518c531c5d 0x14ac5e68b6a82eb 0x1a8466988f70722) (w 0x94612f8d08848b 0x19e447880e70595 0x21e22d8086855f 0x15e02b84af12b1)) (q (w 0xae2026c04d19a5 0x12402642b9805a 0x48c04982ca809b 0x24e0ab815b0242) (w 0x61a19ac7650669 0xbc4135436d86d6 0xdbe0dc86c684d7 0x392c3ce8b071c61)))) (q (q (q (w 0x21c44538ba91c8a 0x216442888571626 0x183c1cb87b1024e 0x326a1eec2710a72) (w 0x59403d83f380ce 0x2ad467282cb07ff 0xcb430e8a908813 0x109e37a8290865b)) (q (w 0x3cea227cd231d61 0xb2a22fc491036e 0x2e0058011002a 0x1a9c2a28ca31329) (w 0x363c29a849a8023 0x12264368a02802b 0x64c03d81650429 0x128e0c985828917))) (q (q (w 0xd0a266c6910bfa 0x5dc2558bbf0512 0x4ea0bbc5530d4e 0xd141658267032a) (w 0x31c07881090552 0x1dc03480a6832b 0x192c165842b068b 0x2efc30686330212)) (q (w 0x1a9c19183550e1a 0x1e2443045158aa6 0x424165451b8316 0x234126815b004e) (w 0x1f40458294804f 0xa52045cd2d015a 0xa560458445087e 0x56c33e84231b95))))) (q (q (q (q (w 0x15763538545177e 0x2a232c51b08c9 0x9bc3ca451b811e 0x1dd43b2811b0d82) (w 0x5da08dc24b0f4a 0x122a0bbc6a71b36 0x1afc00f448b8bfa 0x4f42f08bf91d9a)) (q (w 0x33a00fc32505ee 0x16142c183710d06 0x95c0ec40cf8342 0x8541f8844a827b) (w 0xc9603d80af083a 0x11f21f8ce3512b1 0xac44ba447d86f2 0x1ec0b280ae8563))) (q (q (w 0x177c1b883528acb 0xd4e0d08583039e 0x6ec033810900b5 0x59420f45718752) (w 0x17e1cc805e883f 0xd2c046824d047d 0x35721a5c62b036e 0x37942f8457787ee)) (q (w 0x1b345eb800a8af3 0x4c40cd457d8cfa 0x82456c41318342 0x15fe1788c308337) (w 0xc8c28a8103177d 0x1a42d345818d4e 0x484165458980ce 0x1f403380690282)))) (q (q (q (w 0x162e12f8d090a42 0x2c165807d07e5 0xb140ec42938526 0x3c1654593832e) (w 0x2a9a004c0130012 0xeb2007c04f0092 0x22ca009c4230ffa 0x2e2a024c8c504a2)) (q (w 0x1a5c0ae425181ce 0xeb6740894082bb 0x2dd22cdc16b187d 0x146c05645a385ee) (w 0x1104005451b9a12 0x146e12f8d090a36 0x23c12d855119dd 0x96e004810b0882))) (q (q (w 0xb4e14582d30519 0x24a2d2c99b1321 0x2403b807b0686 0x15e672a85788b5b) (w 0xd422dfc05d0a35 0xe044aa43518cfe 0x170e1c089628b83 0x341418c834d010d)) (q (w 0x21e22d84b711d2 0x228a18cc0b10b81 0x3eb22e2ca9305b2 0x5c04345c78aa2) (w 0x33f44e940878d42 0x172e39289d08b93 0x3984122810d00ad 0x27544ec860f024e)))))) (q (q (q (q (q (w 0x171c39285cb13be 0x23a4682893d0e1e 0x116c7348151096e 0x2400b85c90d42) (w 0x14143fc872306ca 0x4ac0b584e70daa 0x4362e389d080af 0x277c4ac86bd0b89)) (q (w 0x1c5c295872f0702 0x116c73484b70d1a 0x26b2093c00905ee 0x49e09383658e5e) (w 0x11c4ef801d0219 0xbdc00b89d313b2 0x151c29584b70566 0x760048e6902a2))) (q (q (w 0x26b418c87191379 0x49c00e80e9136e 0x5ac27380570566 0xa5c1758302803b) (w 0x228c3ae8a7b145e 0x5f455185fb1156 0x1b4c0ba40578a56 0x3372074c32b146e)) (q (w 0x5fc42e81d91d5a 0x21c447382250eb6 0x6ac2c480e90f5a 0x59c23788b5034e) (w 0x276430789d50b72 0xcac17980570176 0x1b54350838112b2 0x1c8c4ec82fb0d12)))) (q (q (q (w 0x126400b85c909ce 0xc6c245410d93a2 0xcfc02b8958824f 0x162409081530646) (w 0x31b4126808d154e 0x127c0be85510bf6 0x27640b388b5024e 0x3dc445a40578012)) (q (w 0xb2a0a9c00902ce 0x2b403b841700b6 0x4842c488fb154e 0x234126815502b6) (w 0x2b60cc81d880b7 0x40c08485890596 0x5d624c824d00b6 0x23c03b8b9701dd))) (q (q (w 0x17ec091800b028a 0xc2c5fe8c6d03de 0x11bc0d386c902ea 0x49c02b815312b2) (w 0x4342dc8167116a 0x1a2423489d10932 0x1724273872313b2 0x2daa02bc009002e)) (q (w 0x29ec513885509ca 0x2a8c0d688a3114a 0x9a4195846f01ba 0x2754295838112b2) (w 0x17242da856f05f6 0x37639189d9002e 0x162416580350649 0x3bb40a283f30242))))) (q (q (q (q (w 0x1ec0b2831b03c2 0x2b44165410d8012 0x16c08181090b12 0x177c636824d011a) (w 0xcac2378467034e 0x3740868f7112b2 0x15c2da8167116a 0x275400b85c90d12)) (q (w 0x139c39189d91316 0x5ac00e8ac70012 0xdec23240578e4a 0x54e25e87ac81bb) (w 0xe044ac84790656 0xbec4c589d5091e 0xacc27d84ed0566 0x5f438b89de82fb))) (q (q (w 0x10bc6fb417d93b2 0xa5e307832114c6 0x274c15980b101f9 0x135c0bb4303802e) (w 0x5de004855316ee 0x5d40ec81651681 0xb2c2c081a70332 0x3c408482a90556)) (q (w 0x5c05d858902ee 0x9a42a986390d42 0x1ecc18687ad146e 0x5d6004849908f2) (w 0x2ddc0f783431819 0x1adc0ba43198012 0x274c2dc857b13a2 0x25640b388b5002e)))) (q (q (q (w 0xbec18189df0702 0x7402b817d0566 0x1114005417582d6 0x54c517417d887e) (w 0xbdc4fd89630656 0x5f4062415392a2 0x123c0a980b100d6 0x12e42a3856b0e5e)) (q (w 0x36416341538702 0xe040a989f312ba 0x2bfa0a9c72f002e 0x15ac0b388bb00d6) (w 0x54c25c87190a8e 0x3514235847882a7 0xb1e45588a30eba 0x13b427d815302e9))) (q (q (w 0x139c00e80570566 0x21c0ea401d82d6 0x134439282b280af 0x2c41c088c282a7) (w 0x234446d872f11aa 0x134438c815309fa 0x5c0b584e700ae 0x1b241ec401d803a)) (q (w 0x59c45b89b91c32 0x5ac4ed84e700af 0x19cc43b4153803a 0x110c21e88790912) (w 0x12d42c685471c3e 0x740b589db1372 0xf4c335887682eb 0x2f5c2a38b3f1a06)))))))) (q (q (q (q (q (q (q (w 0x116c273817513ea 0x5ac4ed89b9096a 0x1bcc39c8009003a 0x54e00e8153069e) (w 0x22dc42188cf1e7d 0x54c509854502ce 0x139c4dc845b096a 0x54e00e816b13b6)) (q (w 0x16220bac65d147d 0x5942b28289013e 0xb2a04fc0091ee2 0x7561a28c330c62) (w 0x7ba181c08f074a 0x48409180ef0a9e 0x18c1858eed028a 0x3cfc181800b00fa))) (q (q (w 0xb2a077c0090d92 0x162420e829500ee 0x2bc03e800a8607 0xc0e2c48f3f0606) (w 0x59c45b854701dd 0x54c39486f308d2 0x740b589db09ce 0x7562a381d48637)) (q (w 0x48c2c4856503dd 0x2c03e81450242 0x754046808f0616 0x2436485711e7e) (w 0x1ca418d81d59402 0x740b589db09ce 0x153c03382ca8617 0x96c7b8840f0aca)))) (q (q (q (w 0xb1c1b4425b8012 0x13b4022832b0ade 0x96a163c6bd09f6 0x259212dc5470892) (w 0x123c4fa825b058e 0x276c500899f13fe 0x54c1858a1102d6 0x101c284425b803a)) (q (w 0x1f9c45183bd0dfe 0x286a163c2f7118e 0x1834163837106f2 0x51419182110cb2) (w 0xe4413d8121163a 0x3224015805d0596 0x6e42b2854f00f6 0x267c4ff810b1ee2))) (q (q (w 0x97c224809b0a8e 0x280412d85710922 0x18e4273816b13b6 0x740a9830b1422) (w 0x228c1b4410b8012 0x2594022832b1bae 0x27fc0b5848f0216 0x13ec27682f7133e)) (q (w 0x741858a1102a6 0xd3c00e830b0e72 0x2d0428a40458de6 0x30cc081854f004e) (w 0x3cfc25983230aba 0x59c45b8545045e 0x118a013c0091416 0x90418c83030512))))) (q (q (q (q (w 0x9c154835901e2 0x2aa451b830d0fae 0x9a469a87ad0f66 0x22dc79f809f12ca) (w 0x1c4c50882f702ce 0x9e2a2822f0e3a 0x98413d854f04f1 0x35d40dc883d1ee2)) (q (w 0x11b4004857304e6 0x9c0b388b71e7e 0x282c2bd89e9069e 0x8bc38e87131422) (w 0x11450981530a8a 0x9e0b5801d13b6 0x11847d586730e79 0x27e3a58964808b))) (q (q (w 0x3d0a076c0ed090d 0x12200ec01d004e 0x1344b98c8102d2 0x32b416587310d42) (w 0x116c682868d010e 0x9e00e8ab709ce 0x4ac04382f51359 0x9e39184e7004e)) (q (w 0x1264b984f31301 0x74391802701a6 0x13600e8ee4804f 0x34c024c04912dd) (w 0x9c25b804d809a 0x39a40264027803a 0x2400e84e7004e 0xe445d18254804f)))) (q (q (q (w 0x14ac21b811319a6 0x25d42da897306e2 0x25f44bb85c7009b 0x54473486a1002e) (w 0x12dc273845b1a0a 0x9c00e80d30012 0x29401585848207 0x18c046824d07da)) (q (w 0x22cc093807d18da 0x126464085fb02d2 0x952085c0090d12 0x16a0a8c5b90fda) (w 0x108c170815b0466 0x29a02dc0170956 0x51a053c4231efe 0x1a0401b85830dde))) (q (q (w 0x66405384a90772 0x16c089810900ee 0x2ec0b488b30b12 0x139c08584990702) (w 0x1bcc00b86890d42 0xde4b984f5118a 0x2947bf85b10b11 0x934046806307e6)) (q (w 0x3204086807d18da 0x1a2435081691166 0x296004801712e6 0x23403b841d154d) (w 0x16246368113049a 0x22cc05d810d00b6 0x177c05281690702 0x2c8c4ba856f1452)))))) (q (q (q (q (q (w 0x139c21b85b9006e 0x183c37986890d42 0x23144be801712ee 0x244b7897309ea) (w 0x16e1268ee6806f 0x40c06986b7006d 0x120201bc01d004e 0x1bcc39d40a58c1e)) (q (w 0x9e013803701a6 0xc3410d8f910af1 0x1ecc51b885114a2 0xf0201bc60f0f5a) (w 0xe5420a8249013a 0x1d6c55087a3085e 0x2b9c453860f052e 0x2762dc8e51114a))) (q (q (w 0x17a45da81f31125 0x29c135809c814f 0x183c72888ab0eba 0x1af46ca85b90d7a) (w 0x34c3878982813b 0x30fc73440a7803a 0x34c00484e70092 0x9e013801d014e)) (q (w 0xb2a024c0d312e5 0xa4a053c93d1716 0x16240868a5f1aa2 0x269c364869304ae) (w 0x4247a680090626 0x42e4ed84e70207 0x24f41658e6d188d 0xc4c4d3810b02a7)))) (q (q (q (w 0x3b944bf84e70d26 0x8c1c1410b803a 0x6e673b88d68047 0x3ab2085c0270216) (w 0x92467487a50fbe 0xb4c74c8bc90d8a 0x6ac5c141f38c1e 0x8940fc81f30662)) (q (w 0x27d42598037145e 0x9a406c899f13fe 0x21e4015863683e7 0x23411f862d154e) (w 0x49c52f8257036e 0x7e6004857304e6 0x3bb453281c71b31 0x1aac139857303f2))) (q (q (w 0x156c0b488b703e6 0x13a436a84e7086e 0x15d43798a0b09e2 0x1b2400e897f0d22) (w 0x42c4dc84f511ae 0x1c44004802713b6 0x71e013801d12fe 0x48c0e482430de1)) (q (w 0x9246f341c98d96 0x13a46168d7b0f56 0x1740a841f389e2 0x7cc2018395154e) (w 0xf120a8c2570c1e 0x2a9c43c858900fa 0x27d40db823f0c5a 0x7bc10b808d02a2))))) (q (q (q (q (w 0x297c13e81c90306 0x139c086882106f2 0x27a4189899f13fe 0x235c505843704d2) (w 0x22dc12b89db09ea 0x156c0b4800912fe 0x13d446b80d90d92 0x26e438889db003a)) (q (w 0x42c0e3801d12fe 0x39e400e8ee5004e 0x42e013801d12fe 0x4844d3890302ad) (w 0x34e405b80a71866 0x29e004845b0d56 0x15442a6893d0759 0x3012053c0a70ae2))) (q (q (w 0x394404e88a515ce 0x10dc05389f50966 0x744bf84e70d2e 0x13e446b84f31372) (w 0x13dc2758169116e 0x29e50589ff133e 0x224411f8a5116b9 0x240c614808d036e)) (q (w 0x15c40c382eb060a 0x27d20a8c00904ae 0x29c4f4815100e2 0x25fc2738169116e) (w 0x26e44cf89ff003a 0x282c27c88d709e6 0x744bf855b0e22 0x9c4ed810b1422)))) (q (q (q (w 0x1dc03488a080e3 0x502053c009154a 0x38409089a70266 0x2c0472d41338012) (w 0x78c100851b14be 0x4cc165808900ce 0x5a445b80a71866 0xc4463041518012)) (q (w 0x276c0a889b8838f 0x235c00e897f09ce 0x276c50884f309f2 0x111c03e80b882a3) (w 0x54403840b98012 0x3d32038c0270216 0x235c00e897f014e 0x284427989b909f2))) (q (q (w 0x139c01389db0216 0xb2c759840c82a3 0x154c19e82071866 0x8c06a828c8393) (w 0x5440e440238706 0x13e446b80711426 0x42c50884f31372 0x9c00e897f13b6)) (q (w 0x12ac5dd8df4804f 0x340c24380ed069a 0x26e425a845b09ce 0x1cb450888d709fa) (w 0x24013801d12fe 0x1784060809e80e3 0x1af4038869713d2 0x284446b84fd1372))))))) (q (q (q (q (q (q (w 0x9c00e897f0e5a 0x14fc2a183d080e3 0x9c2a3807081db 0x1cf47a440719416) (w 0x34c46a186ab18de 0x121c2b0893d070a 0x12d422d869704a2 0x3b3c72681de8217)) (q (w 0x21f4439875d1472 0x140c30a88230c8a 0x2cfa0a8c5e11be6 0x33a44fa8bd707a6) (w 0x12d422d84c5098e 0x2eec33441f38012 0x116c0738d03037e 0x3d220dfc4b50ad6))) (q (q (w 0x2cfc6198c6f008a 0x7cc0a883db037e 0x15643a58965007e 0x4ac35e899f13fe) (w 0x12d42b5842b08d2 0x1cb450885e109ce 0x24505801d12fe 0x15ac08589e91042)) (q (w 0x1162a384b509ce 0x5463d987eb0475 0xc144818a2f0aae 0x7ce004802f05d6) (w 0x1d740fcc78914d5 0xbc417e887d0f2e 0x36435e80390c8a 0x28bc79f81508423)))) (q (q (q (w 0x8442ef86db0102 0x7cc0928c1b0682 0x2745368403072a 0x1564273860f1b2a) (w 0x282c35e899f13fe 0x284427d84ed01b2 0x142ba897f0e5a 0x19418b40818032)) (q (w 0x25b43c281a702da 0xe8c75783c90b5e 0x13ec27680d90806 0x8420a8c6ab04d2) (w 0xfc17882fd1f62 0xd042c285df0072 0x3e6c1c881f3024a 0x1aac2b9827302a2))) (q (q (w 0x640cc808113ea 0x27fc2ac84e7091e 0x284450586bd133e 0x744bf812b0e5a) (w 0x1142ba89b901b2 0x2b9c72e40399426 0x1914108887506f6 0x8ec04d88888103)) (q (w 0x29443f5830d1f22 0x1b6c51787ad0f66 0x27453683950102 0x267c4ff860f1b2a) (w 0x13ec27680d90d7a 0xe8c707830e83e7 0x8462b986ab0796 0x48401281c70131))))) (q (q (q (q (w 0x8447cd83a90596 0x1aac2b98273004b 0xe461981f313ea 0x28442ac84e7091e) (w 0x744bf8a0b0e5a 0x284c02285751372 0x1e140b640398012 0xe421c842f0792)) (q (w 0x282c4cf89ff0ab2 0x26e427d84ed0256 0x1cb45088a13008a 0x25fc388801d12fe) (w 0x1446bb4039803a 0x56c0928303147a 0xd741ad835f005e 0x14003856b0942))) (q (q (w 0x11341a0818c800f 0x22840a24051856a 0x3cfc03b8069024a 0x1c004819900a2) (w 0x27fc2ac81511f36 0x26e40958a11133e 0x1aac2d98a13008a 0x25fc39684b30ae6)) (q (w 0xe450584e7003a 0x30cc01240078032 0x15cc15f8965000e 0x1cb427384b30d56) (w 0x11400e897f1416 0x284c03880390b66 0x6f2003c009004e 0xde423e87e7080a)))) (q (q (q (w 0x4ac4cf89ff1042 0x282c4f485e11372 0x26e427d84ed0ab2 0x744bf872d1422) (w 0x284c0388045000e 0x1e0138547004e 0x1a012c37b0c85 0x9c00e897f0e42)) (q (w 0xe61ca853a800f 0x11625a810b0ad5 0x9a028c6171f61 0x1c00e897f0e6a) (w 0x2972038c0d3000f 0x9c00380998ab2 0x57c3d6410b803a 0x1b6c761828b0ada))) (q (q (w 0x100c21780810016 0x2746ca8a6d0ad6 0x12641c0894f04d2 0x156424785750d16) (w 0x25ac4bc84b90d42 0x1af400b89770c1e 0x13ec27687191306 0x139c734896f01b2)) (q (w 0x2f1430c40818012 0x101451488531882 0x15bc2f0847d1e7a 0x1f2404089751646) (w 0x183c4b5897900d6 0x1af400b897712fa 0x13ec27687191306 0x242738e6912de)))))) (q (q (q (q (q (w 0x74038810b0a8e 0x1c3978027000e 0x40c0a94007804e 0x148c3498313134e) (w 0x1a420e401d93b6 0x56c619802780ee 0x522035c257011e 0x51c0a28c330052)) (q (w 0x21e4009807d0956 0x3eea014c25700d6 0x14ac53e855f0cba 0x22dc0868a5f0052) (w 0xc4c00386c902d2 0x27d400e89b901b2 0x244ed8a0b086e 0x6e400e84c31cf2))) (q (q (w 0x32142618c6e80e3 0x297c0f186e900d2 0x22dc12b808f00d6 0x276c00e855102d2) (w 0x6e4038852518d6 0x48c4c940718012 0x1ac0178069154e 0x2452f8257167e)) (q (w 0x29441698a22805f 0x20fc41a82770eba 0x9a453e855f0cba 0x22dc086802e8103) (w 0x1c418984c302d2 0x282c21b80810a56 0x1b5400e89b901b2 0x276c1a781b90256)))) (q (q (q (w 0x9a04ec00713fe 0x31ac0b488b704ae 0x14ac261809d167e 0x27fc00384370102) (w 0x1b540958a0b069e 0x744dc80d913b6 0x39e400480710372 0x294c2bf401d8e22)) (q (w 0xb2a013caa11c22 0x1c60538c330266 0x27600e86f30e6d 0x724053806b06d5) (w 0x5a445b8553067a 0xa41f780ae8207 0x162443c807d0986 0x81c283825700d6))) (q (q (w 0x5a445b8553067a 0x40c4dc817105d6 0x276c00e8a110372 0x7604e8a130d4e) (w 0x112c19283ef005d 0x129401a82570986 0xb2c1828077015e 0x15c41a5858900d6)) (q (w 0x154c19e820704ae 0x740b48103116e 0x276c0dc809d1426 0xa6395801d8012) (w 0x78a017cacf1a01 0x31bc2558069029e 0x2445b8a5f1602 0x14440448070813b))))) (q (q (q (q (w 0x2c04035800b1cb6 0x148405c80708207 0x2c28880708173 0x1ec62d83f300e3) (w 0x22dc05c810314be 0x42e004825d02d2 0x2bc01a865503b1 0x1a4046813f038a)) (q (w 0x396c092810900ee 0x4c00584ab18de 0x4e12e8b0100d6 0x1bf416583fb0789) (w 0x75c033806900c6 0xf2c100807d088e 0x852009c25d0026 0x111c2fc86fd03a6))) (q (q (w 0x1ec62d809d0402 0x4c19d8a5f0512 0x42c2618169116e 0xbc175829f04ba) (w 0x6e438f8a130d7a 0x284400389db003a 0x40a009c0090052 0x2e403840638172)) (q (w 0x161421a87ba80d7 0x7640d386530556 0x3c40578e21006a 0x357c03b8069027e) (w 0x2c040058b3f024a 0x26e424886ab04ba 0x2462e857100d6 0x1be444f8b5a806b)))) (q (q (q (w 0x19642c2860d13d2 0x2f6c0a2802b07f6 0x1a459f852b029a 0x111c100807d0156) (w 0x1ac4dc84c3006a 0x5a445b8c5d0ae2 0xbc175826904ba 0x6e438f8a130d7a)) (q (w 0x1c0148a1113b6 0x2400e80130922 0xbc417e87968027 0x1ec62d88788053) (w 0x18c4818a5f1182 0x26e40b488b70172 0x276c00980c901b2 0x240dc801d04ba))) (q (q (w 0x27a009c5f30e22 0x1c50986bd005e 0x1cb450882ff01a2 0x4c46b87210026) (w 0x33141cd8926803b 0xae4288a870b32 0x1cb450880db11ad 0x7600e89b90026)) (q (w 0x3bf201ac0ed0089 0x292c1558cb7007a 0x1e3c4b6842b127a 0xbac0148e1911c2) (w 0x9a401782771996 0x12d422d899f13fe 0x22442f088210d7a 0x317c44e875d0f86))))))))) (q (q (q (q (q (q (q (q (w 0x4c28c803513d2 0x6fa022c0071416 0x38642428d8907da 0x259402280c90a8e) (w 0x1cb45088035057e 0x740098519096a 0xd43908a12806b 0xdec0fc40358026)) (q (w 0x29ec13b84770052 0xbc3b587691552 0x92022c6bd01b2 0x7a4012c37b0ce2) (w 0x3ce421c811701e6 0x3643cc899f116e 0xdec06b40639372 0x9dc55c879b08ee))) (q (q (w 0x1ae06c87ad0f6a 0x29ac0b687830f15 0x5ca038c2690036 0x11dc403816d04ee) (w 0x1c407981e906f6 0x1c606c879900d6 0xdec3378c8716dd 0x1aac2b981e916c2)) (q (w 0x16cc25980f101e6 0x10e40328063022e 0x15642a380710136 0x1ac112817f13d2) (w 0xbf40d180450f32 0x1af406c802f05e2 0x4c4bf872d1422 0x26e400389ff133e)))) (q (q (q (w 0x1b74330802080c7 0x1da453d8a3908e2 0x1dc407a86bd0ed6 0x284c03187108043) (w 0xd400e812b1416 0x4c4bf872112fe 0xd600481ee803b 0x2d02031c00914bd)) (q (w 0x2414e408d8012 0x27e0048ab2813b 0xc1a057c0090609 0x2478b40b98012) (w 0x36e0048bfc81af 0x3d62076c00919c9 0x241a140f58012 0x42e0048e688207))) (q (q (w 0x238a086c0091261 0x2405e41338012 0x4fe0048392817b 0x1022049c0090125) (w 0x2402941458012 0x26004824e80a7 0x25fc00e87350025 0x720a4cf43003b)) (q (w 0x15e009851d00ae 0x151c0ea80ef1401 0x11a400981490a3a 0x11c2077c01d0de6) (w 0x1da453d8a5102ea 0x3bc509414f8ed6 0x52400980570e26 0x3be5be89b880af))))) (q (q (q (q (w 0x354c2be873d0015 0x33e439c85450022 0x12d428c8167116e 0x15c50880ef08b6) (w 0xd3c00980070292 0x1ca40094011803a 0x11e40888d5680af 0x1f0c3ae874b12ca)) (q (w 0x1c745098b1f113a 0x7417b8013000e 0x4402b8a1101de 0x672008c01d000e) (w 0x116c6908c3705da 0x32ac537842c8027 0x34c582819e803b 0xdc0f34057891e))) (q (q (w 0xde297826918fa 0xc3410d8f911111 0x20343e1885114a2 0xdcc23b8811100e) (w 0x9a40408169006e 0x25ac1c0894f006f 0x5c4bb860f12f2 0x20606c8437004a)) (q (w 0x10dc012860f006d 0x1b542ba84df01b2 0x25dc4bc896b0256 0x37341244037802e) (w 0x31f4608864b0f52 0x5a42f18851061a 0x28a4403880d0306 0x15bc5ad820b1926)))) (q (q (q (w 0xdc0a4c9751646 0x25f421b80d90c1e 0x25e44b787c912ee 0x12dc00b80d312d6) (w 0x3e1425c804900ae 0x26644738ca6806f 0x15e13487c30eba 0x15c40884310105)) (q (w 0x11bc17981ad0356 0x262c1c089590656 0x12dc4d680d913aa 0x12e400b89d30b72) (w 0xbcc110809680af 0x25644738e8d04d2 0xe043e1875d14a2 0x10bc4088807101a))) (q (q (w 0xdec01284770866 0x3644ea898b00ae 0x5c4e9860f0b72 0x276425c84b7135a) (w 0x4425c800702d6 0x12e400380371c16 0x365401340378022 0x14bc15f89551af6)) (q (w 0x32dc0ed801d0bd2 0x16e421b86bd094e 0x26144d989b71376 0x1aa013c9b112de) (w 0x15e06c8a6b0f32 0x15c04bc3811651 0x1e2c0c5828f05e2 0x842e785e918fa)))))) (q (q (q (q (q (w 0x1af40ed84a7196e 0x16e4012874108e6 0x169421b80d90aaa 0x5c25b8027086e) (w 0x5ac00880070146 0x19840154027806e 0xd1c5f18891112e 0x16e430780d905fe)) (q (w 0x36543c480288057 0x15e17886bd00ae 0x26b44ee8b7d0091 0x12e425b8007004e) (w 0x26f2013c0370022 0xdc01389df07fa 0x9e00884b9096e 0x9c01bc70f0021))) (q (q (w 0x44c081809282a3 0x2952049c1990326 0x114c2c28de50bbe 0x11c41b883730cba) (w 0x31d44cc415388ee 0x1d743cc81e901e6 0x54c40887c30ee2 0xbf44a782690126)) (q (w 0x9453f897505e2 0x1f2423a81710702 0x25dc4c08c3f160a 0x5ac069896b12f2) (w 0x9c5ac86f3002e 0x5440038011096e 0x34c19440f3886e 0x4425b815101e6)))) (q (q (q (w 0x3cc06c8b5881e7 0x1e9a079c011096e 0x5461bc8477155e 0x27740698b7d033d) (w 0x123c07989ad0e1e 0x4425c84b7000e 0x34c0084027804e 0x5ce1c0895c81e7)) (q (w 0x5c0bac16b12ed 0xabc08480128307 0x1a843448b59160a 0x5ac462418b8022) (w 0x63433c8b3a831b 0x25e419580a4831b 0x173c2ea8ef9140e 0x39c02684828327))) (q (q (w 0x6344c1852300a6 0x1a840b1816b160a 0x2d6422d86890ab2 0x9c0c180110316) (w 0x260a026c0f30022 0x15d40b1816b0102 0x266c0b581488103 0x3642dc84370c1e)) (q (w 0x64c026808116aa 0x3cc0c184370b72 0x2cc436a80070022 0x3cc2ac873b01e6) (w 0x3d201bc037009b 0x14c69980bb02ba 0x1bcc3508b050b36 0x1f0c7d4408181a6))))) (q (q (q (q (w 0xbf407881531022 0x9a4049817705e2 0x26044a788b302e2 0x5ac0b48b050b36) (w 0x2045ac80d91c82 0xe044a881750b72 0x1bcc003849901a6 0x4400b8027009a)) (q (w 0x42040c437006e 0x812049c04d0e36 0x14847e2842315f6 0x22cc0858fc300a6) (w 0x5c0b48b050b36 0x2782079c45b0ab2 0x3ca07ac5b90b76 0x25ba079c6f302d6))) (q (q (w 0x3cc0b589810562 0x4435080810126 0xde01b804d004e 0x13401b871b1661) (w 0x3c400940378022 0xe4404187c31aae 0xcac2dc860f095e 0x296c4ac89d313be)) (q (w 0x1a8400b83810e4a 0x2daa009c45b0d12 0x9141c880f11482 0x116c350832b095e) (w 0x25cc4ef80fd0c1e 0x4c39289d113a6 0x1c944ec80d3002e 0x11541b040138e1e)))) (q (q (q (w 0x1eb4403847708e2 0xbec0a780e90f32 0x26b4134832b0b72 0x296c4ac89d313be) (w 0x5c2ba83810e4a 0x20600b85c8809b 0x1c944d682fb16b5 0x3d407488070b96)) (q (w 0x1c944ef4083802e 0x2047098a5b0106 0x1c1c08013009a 0x4e0088027006e) (w 0x4a026c72513b1 0xdc008804d0e1e 0x168c064802e8027 0x42c089851902ba))) (q (q (w 0x260c35e85471212 0x4447b3404d88b6 0x1af4195802f05b2 0x3b32040c2f704d2) (w 0x22746528cc51ed6 0x1d7432d87bb10a6 0x9a423c802f0ea2 0x2cdc474408385ee)) (q (w 0x27e404180c901a2 0x116c00b804d0102 0x4e40ae404d8d1a 0x3142b384230572) (w 0x42c7858d3302f6 0x1344a785470176 0x34c1c0873b12a2 0x13634686a1002e))))))) (q (q (q (q (q (q (w 0x178462f8bc5196d 0x260c4bb80938c1e 0x15205dc0f512ea 0x27e44f680831b76) (w 0x254406980bb0102 0x1a3422d8017053e 0x274c3a5895c80ab 0xe443a58cba818b)) (q (w 0x2944728852b1e16 0x25a2074cb1f1122 0x31407e80e90e96 0x15406980bb05ee) (w 0xacc3508017009a 0x2043a58962809b 0x276450780d312fa 0x1a3422d82b3009a))) (q (q (w 0x14a42a983cc809b 0x441598047010e 0xdc009804d0e32 0x11e0088007004e) (w 0x27e44f081a31361 0x27b406c8150809b 0x2df44d84055937a 0x10e4012408792ee)) (q (w 0xbc417e805700e2 0x3640158021005e 0x1af4058896f12f2 0x2df44c140218b72) (w 0x2df44a74025937a 0x21c012802112aa 0x5c2ba838112a2 0x7dc14089548043)))) (q (q (q (w 0x3844082852b0646 0x21445288a871ca2 0x183c0588891112e 0x13417b8055163e) (w 0x34c01080f50176 0x1c15986a1002e 0x4401b8013004e 0x2df44be4021808e)) (q (w 0x1c01089b701a6 0x4401b80130566 0x2df44d64021808e 0x84069871912e6) (w 0x1c00982b3008e 0xc9a009c0370022 0x8619580b1128e 0x3852012c21f0669))) (q (q (w 0x7b436e83db0bbe 0x89455c817f1136 0x1e7400c806b0152 0xbf401480570f32) (w 0x3640b8804505e2 0x25e44b5857512de 0x7635e801d1b2a 0xddc08985c711ed)) (q (w 0x3202013c4b702ba 0x9c02985c703e2 0x26041bf88c5003a 0x138431c82690e46) (w 0x137c00b80d312ee 0x34c4b980d31306 0x1c8c3a0401d8e5e 0x23c57d8376804f))))) (q (q (q (q (w 0xf3408580530832 0x384149402b9902 0xac1e583cf0b16 0x1a340b488b304be) (w 0x70c1bf896f118a 0x156406989791306 0x4c2aa856f04d2 0x9c40587230022)) (q (w 0x440098007003a 0x25ca00ec011012e 0x4c00e80d30e5e 0x4c00887170022) (w 0xacc0408958803b 0x5c0b9402b93be 0x25541f88966806f 0x1cbc1c0802a808b))) (q (q (w 0x116c25b868d0e46 0xacc5be83648057 0x1c0b5802b0e46 0x1e00e80130022) (w 0x764d88e3513ed 0x440098717000d 0x27d403f8736800f 0x284c50585591eca)) (q (w 0x37ca008c0071396 0x1eb43f28a571e1e 0x9c440784c70a72 0x27d4259860f072e) (w 0x3ec13489ff133e 0x35ea009c0071396 0x2ef43d685e90826 0x13bc27f8a570182)))) (q (q (q (w 0xae13486bd01a2 0x18d411e87fd1649 0x7345618f9b1f6e 0xae17f802a808f) (w 0x18c05785571455 0x13623d81430282 0x18b401a8df10945 0x21e41d380950852)) (q (w 0x48409181250b4e 0x373c23f8569009a 0x9cc34b800d15da 0x1363968573016e) (w 0x1f9c5138a8f1ea5 0x22dc79c8c071a2e 0x178400389cb01f6 0x47c02f8e5880a7))) (q (q (w 0xcbc44887ad0fca 0x132444382cf1686 0xdf401f8df30a6e 0x22dc029843907c6) (w 0xac07d82690d7a 0x267c4ff80071396 0xe7c2f080130b1a 0xfe00389cb1e72)) (q (w 0x61c18180891cb5 0x2f41ae8a0b134e 0xfc12b85630ad2 0x4c02689e91042) (w 0x235c27384bf08d2 0x276c3968a110056 0x272c5058a130022 0x14e4cf89ff000e)))))) (q (q (q (q (q (w 0x11346d9841700dd 0x15cc6d58ec3056a 0x1643b48ea280ab 0x15ac2958dcf0842) (w 0x169c07d8f3900aa 0x1563af869700e6 0x117439e8673008d 0x95c18185411e4a)) (q (w 0x9cc2d381bb00aa 0x1d7c00980730ae6 0x235c27384690d2e 0x276c3968a110056) (w 0x1c4e58a0b1426 0x2982009c99f13fe 0x22a43da811f00a2 0xcc41978f2b1136))) (q (q (w 0x26e428680d909f6 0x282c4ff899f0026 0x276c3968a110d7a 0x272c07d82691426) (w 0x4846b84013800e 0x11e181887901c2 0x1cf41c7866b0905 0x22f402383cf08ba)) (q (w 0x11a401f8257014e 0x284401588d709ce 0x272c50589db0e5a 0x27a44cf89ff000e) (w 0x226c1ab403f9042 0x3cac20288731146 0xde427d84ed08fa 0x178401f89b901b2)))) (q (q (q (w 0x14c00989e91042 0x272c4ff899f01f6 0x284435e8a0b000e 0x25fc00889db0e5a) (w 0x464bf87111426 0x1cb44fa8f6513b5 0x4e00389cb00fe 0xf9c1ef8dc11e1d)) (q (w 0xe7429c8996807f 0x38143de8a9080a3 0x14e46ef850080a7 0xe5c138803f098e) (w 0x10944ff899f1eca 0x27d4259860f1396 0x1c4e58a1100fe 0xd3c77f403f9426))) (q (q (w 0x282c008803f00ab 0x2844009897e8023 0x35fa009ca131416 0x3c9c49e838b0332) (w 0xfe55a8589020e 0x235c01f812701d9 0x7fc4b2852b02c2 0x22dc138870b0966)) (q (w 0x282c03f89f51f72 0x4c4f480071396 0xf7201fca131422 0xe5c01f8d6f1eda) (w 0x183c25989ff133e 0x272c508807f13ea 0x4c5098a0b000e 0x1bdc70287108027))))) (q (q (q (q (w 0x34041358332807f 0x89c50c8ce301aa 0xef202bc7a10fa2 0x14d4758816d0872) (w 0xaac0008a570046 0x9a407d8e050662 0x1f0c4bf82bf12ca 0x2b9c44e875d0ee2)) (q (w 0x1fcc3f0878f112e 0x27fc4cf87a10f02 0x282c50988910826 0x623480071396) (w 0x8ec75f8493022d 0x267c04d806500be 0x22743b880071396 0x5b2011c89715ce))) (q (q (w 0x8c15f89650182 0x22743ae897f00ae 0x20ec2ec8a511462 0x1e843c083c91136) (w 0x224420989ff133e 0x284c35e80110dc2 0x17842dd80071396 0x176400080131416)) (q (w 0x1af4370889b1076 0x282c0088a130026 0x1912000c0071396 0x10cc2f3897f007e) (w 0x1c4e58a131416 0x3540fd816e8047 0x38141988af3065e 0xdc44b283eb005e)))) (q (q (q (w 0x27fc2d98aed057e 0x226436a80071396 0x1b8444e875d0f86 0x179c1ed8a130d7a) (w 0x27a42b98a0b0866 0x259407d8420807f 0x284c4e58273057e 0x25fc01f802300af)) (q (w 0xc34448889d0f86 0x284c35e86e11132 0x8e4f48697000e 0x1e944b28f5b005d) (w 0x7d40308249057e 0x3d846018ceb0786 0x8c2dd83750f8e 0x267c00085e70866))) (q (q (w 0x224452889f512fe 0x2264186889715ce 0x4c35e86e11136 0x650580111426) (w 0x2a1c0008b391371 0x1c4e586e1112e 0x284c00986bd0022 0x35ec30b80528003)) (q (w 0xbf417885391baa 0x223c5718a848047 0xcc413286150052 0x15c25687691af6) (w 0xafc4b280fb0046 0x282c4e589ff133e 0x27d44bf8a130d7a 0x4c4f482fd000e)))))))) (q (q (q (q (w 0xc343f7403f8002 0x224444c8a510826 0xfc2dd85e1174e 0x444e589ff133e) (w 0x1c50986bd1416 0x4c00082fd05e2 0x396401e893c807f 0x9dc155804d0066)) (q (w 0x2bb44b2826901f6 0x272c4ff8273057e 0x284c35e86d5000e 0x235c28c82fd05e2) (w 0x1a5c4fa857305fe 0x22743e1889107b6 0x226c41d85d913b6 0x284c35e85e70dba))) (q (q (w 0x4400389cb1416 0x33ac7c640338026 0x20841ba8c031ec2 0x2b9c186803313d2) (w 0x224444b889914a2 0xfc2f384330dba 0x1af4505801113fe 0xbf4178897f1426)) (q (w 0x1c42019c0130002 0x201c10c84130576 0x3642288a4d1732 0x417880331372) (w 0x4400389cb133e 0x284c00986bd1416 0x6047ce400192fe 0x1f3c3ba80030232)))) (q (q (q (w 0x3ec07c83331e42 0x363c50c822705aa 0x28c452884d31a16 0x267c44e88910eba) (w 0x115c29b86bd13fe 0xa2001c0071396 0x342c19888151c4a 0x1af413480fb095a)) (q (w 0x1b8438884570a6e 0x444ff800318be 0x25fc00986bd1416 0x1c4e580011426) (w 0x22440e8880e8003 0x12cc30786bd0dc2 0x1c4e583970b1a 0x37dc2198cb68007))) (q (w 0x14dc35e8d950046 0xc38882f10a72 0x27fc4cf82710966 0x16344bf80071396) (w 0x284c00980110002 0x19416 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1144050660900601909),(3,1761333),(4,16174760113),(5,14631420108),(6,1031448024290336973),(7,72543814246061062757687431),(9,1144050660901093429),(10,6937277359283837889623230068875286),(11,2040039),(13,11364455386441161293829),(14,76170813092814747005886517),(15,19084645202558091937032809702182296596117043652447142964142084),(16,569516495825750508602273488949),(17,1416267480067650649834985084687460047216107573),(18,38085074315869460088848423),(19,136905371910208),(21,21104030014092484785352907453825982493),(23,37783433282875301598502932),(24,463926292795531286),(26,12483674284),(27,16710942774),(28,105784809677957034024812615),(32,16979255381),(33,1062976521022120100),(34,76170591731929840808804405),(35,5030631860934592340789880480309393),(36,136904230830144),(37,9076843046387410083975),(40,38387896287281850008354895),(42,1144050660901101633),(45,96216999362696),(51,9731907719),(52,9731907717),(54,2535563671855448907461400188731396),(55,1071984270166769830),(63,139103723774005),(65,2535581006038571652195110644785172),(66,1117016417478754461),(69,594277112988789783760586473607),(70,140204578291884),(72,8301967174509163249799),(73,38388006967746843095375964),(76,136904298168384),(78,103915527053364),(79,65592084914381524219076742),(80,12618689956779578343446),(81,136905304703040),(82,314473646385435442613838282814),(86,8560320671284064223365),(87,106115557081245),(88,38388006967746290789048373),(89,1270064574820999191),(90,126033542186047456325828627),(91,127008962683013),(92,1148513574035103796),(97,64685353331873199203819573),(99,118208037281844),(102,70126220897272134661693519),(103,6896603643066257636832965005320244),(105,2040001),(107,8191178623127905345686),(109,9335043388884110254228),(110,517249969381991904215428989827118587543589),(111,9408839363030676545588),(113,959370085729984564),(114,8117414155483543019572),(117,284380816862834625200135811498177092768132582921789446),(118,8191178622027387027601),(119,9150539892406591430709),(126,136904230830134),(127,1540282755446136839),(129,17114325164),(133,1121518367771648213),(134,8191223660772439761038),(141,312047864807224770123569977191680805879127891995934736),(143,114859316620756203868667949),(151,119860593524838),(152,8449410521610939695156),(153,1148531715976937614),(155,11611185204),(157,9002857882567748780084),(158,8560158536199786602632),(159,77077138351537698848776244),(162,67103242125832373004279940),(165,16712114228),(175,562187348295793554798136455917598445158450),(178,11879686289),(188,1085494519158644788),(190,123709689569425),(194,16643440692),(195,66498779238543056218144881),(196,1315106070263595045),(199,7859159749997756579892),(200,11611185285),(202,51512534338884986639075704858474897460),(203,15369281588),(205,74357940935341591244529716),(207,9187455935386055524416),(208,16443547700),(210,1581108),(215,32038674285319895036256262),(216,911220587149068666456068571181),(217,3800421137435417001991),(218,16644833345),(219,15503581351),(221,15503515783),(224,1080995317242536077),(229,1368201),(231,1044961022799544372),(232,136352394567703),(236,1044931881714614408),(238,1139536065151549495),(239,1806001728584532012),(242,6653432572926306143540192748372038),(245,8681183309035657821827841908973588),(255,38387564205356126589952055),(260,12550823988),(262,38388006954214600514904086),(265,138554371768461),(269,8620910540316525224013882622099503),(276,7464694291124163338986240199745558),(277,3210116313280722427957),(278,9002853371271070253108),(279,1148541614736203933),(282,1148531717184864401),(283,1130522268021588116),(284,4685968444562810036279),(285,12102181084233475096646),(294,11879702673),(297,1085481871150817416),(299,12953460881),(300,9298023808194401632309),(303,16174686353),(305,13577312604388730921039),(306,153935184838661),(309,1387177408666705940),(310,15385134050510213914643),(312,572019281996005463),(313,15638257893),(314,139100905775156),(319,3837359664329499262984),(321,140204713115744),(322,11437445230550092996630),(323,2150190459327278751542655389589525),(330,594279228977908990835833241735),(332,136349240926345),(333,15385147566805177770004),(336,520010942184180885987145490672198227517491),(338,1022571721747150195295640870967),(339,1396214294936739878),(345,138555176222816),(347,1499188),(350,5111761500255376765756093939089548),(351,1581239),(352,1013428127953821748),(353,139104932773974),(354,16175145189),(356,2555893127109676154583733424791574),(357,9798992004),(358,9335025395928627650612),(360,117108525670452),(363,126941712344346214680379418),(364,69290958723086510902068671892070785077),(365,623988277804234892915739033653),(366,77077581330138584218648710),(367,16711385185),(369,1139542110049198132),(370,1711436583985127484),(371,1603340847884836949),(372,1135034113918247005),(380,15089999660526313381934),(384,4612194981816908029997),(385,614090803336742208756073513105),(388,1040435979809603719),(390,3481969),(394,9335097462319832473652),(396,9408839371277684883601),(398,1711473419906539573),(399,1878101107352944693),(402,4868332958840008307124918115508360),(406,14093884498193162969135),(411,594279229125663105553351753873),(412,70126147164345635039248436),(421,140203236122769),(424,1139540462862303411),(425,8458339278120316823151458489376820),(433,8376949636931804880066890956980228),(435,3837386685926659776550),(436,63473212974266446591045718230008610878),(437,1080985420899664029),(438,594275601757782332374808313969),(439,127008962560183),(448,2039991),(449,11953940565911115702276),(452,16980295766),(454,116561924366468),(464,468430991934283783),(469,5172628539734697185774289047134340),(471,126458200121478),(474,272378244514514778272236494870),(483,12913153249393488019533),(484,15053020595190753755202),(490,136903559659574),(491,1878068120661958733),(496,114860939934234693262360653),(498,1711436586065436741),(500,38387896246749454301323311),(506,6936846556150277352340245331492868),(511,95118293082247),(525,2039860),(526,932341889620869256),(527,932340241158774920),(528,1022608598670229526448183894038),(530,8322211925),(531,2213847999418082689032),(551,14648255082228632535049),(559,1108018014988288175),(572,11363757335096324431892),(578,990910679573102740),(582,9261364524272049627284),(584,16175145191),(586,1148548762098712766),(587,15237582622516415488022),(590,6937351681630947822201299698114615),(600,7859236316688510255249),(601,136354877808745),(614,1139538264443338925),(615,420610109544294034534921802653665629536309),(618,1022612829947960112727198457911),(620,2150173130585465956271489454456860),(621,33853944789819433645621292),(622,1085494519158989007),(623,136902083084342),(625,277332120254960645426268094510),(643,77078097879507244091424925),(645,115464222261430136812830767),(647,8892362092101781455012),(649,1085493419445878836),(653,1085487367500996744),(655,1085491214986346632),(659,8892344039765556920453),(679,114360820310149),(682,16710942784),(688,9003024538847128756420),(690,936843840786145416),(699,1135039063399112893),(701,4612194980716322758709),(703,1711436584052023349),(708,131951194415241),(709,8892290022959112945809),(713,8892362064610836152372),(718,257522661221262924919569956886),(723,131951194325124),(726,9408839363030877872269),(734,15385156547615750807578),(735,1085487367500996617),(736,136903425425462),(737,136905304703030),(749,38388006967746293205090369),(758,14020088513049668362285),(759,13429734148748914294828),(768,1842008532686258180),(770,1135039063399366828),(772,1135039063399170220),(773,14093884498192760496175),(777,16711950460),(783,945896811412547764048678862926),(797,136903559659584),(808,37782141979267693317365780),(842,76774980764688875527520398),(868,139102919516317),(871,1148553160883421371),(884,7674638263315883761806),(900,1391660119317725204),(901,139104865665236),(904,16644579382),(927,2064508),(929,129659803073003585993244677),(930,1787965337157812228),(931,1711498158918287452),(932,1823994134176776196),(934,436896998315450421),(936,15385147558008749203476),(937,7896026205001935413382),(942,3547445),(945,3318029),(951,3514649),(952,3547417),(953,3186971),(957,3350811),(964,3252517),(971,1783483730447679532),(972,153935319040007),(973,1819512527466643500),(974,1842030525603495980),(975,14499618272979467206722),(979,13134644792563942072388),(993,3547447),(994,14942340130748496445506),(996,1080990367291875392),(1006,3547457),(1013,3481929),(1016,462804624196584106184806590227570263031828),(1021,3318111),(1025,2271892347914856037619194541916176),(1029,136904499298368),(1031,124825649627337670324174870),(1033,1148539962515472529),(1037,38387232159456451411697686),(1040,136355549839465),(1046,1580821747216007212),(1049,1580810202880581638),(1057,8302034751048126169245),(1064,3383655),(1066,3449191),(1067,3481959),(1083,1126021967331893405),(1084,136354073264332),(1089,114859759342613973703311405),(1090,136355616923774),(1091,38388006882169101574660118),(1092,61146779990770191806619569453269368848),(1095,14648255077280829849604),(1120,986405429000249492),(1127,1148538865957093533),(1138,4685909891719199383605),(1142,314473646274736963220564008998),(1164,15384967400829514850324),(1171,102762605791365006471888902),(1180,846789374361613980964590379047),(1182,1080981019094589574),(1186,4686035996358532931639),(1192,1491011),(1228,170428463505427),(1229,572019281995890755),(1230,15237402456538739040278),(1235,990909028627619987),(1266,563000536660934709),(1272,3210116313280856645670),(1280,16644177985),(1291,1540287703718486098),(1298,8301971695703124467847),(1299,3416421),(1304,3383639),(1305,2810185),(1307,3383607),(1308,3416445),(1311,14093884496544566927422),(1317,1396149973036736534),(1320,3383679),(1330,628947897750361596845895303334),(1331,999903583431532686),(1332,140204443664448),(1336,3800421139085556629524),(1341,3416405),(1346,1720444885033402462),(1347,3449173),(1352,1720444885033402430),(1353,14093884496543291547703),(1354,14093884498192558989367),(1360,262470492037476332793191841836),(1361,14093884491596093440062),(1364,3416373),(1370,117110270566547),(1371,136903425425472),(1374,12101573076292473503812),(1379,1139547609955811424),(1385,3121463),(1387,11437553318590417354790),(1392,3449175),(1394,12618144956902162350135),(1395,3449161),(1397,15053034108739421585474),(1401,1387141674270367780),(1403,11990861078954968186946),(1411,1540298698364862486),(1416,3121495),(1417,3514711),(1423,1711437685778513980),(1426,117661570228358),(1428,136901411995702),(1441,28412966863738020437475350),(1442,3468379737511575330854),(1467,1148539963320803478),(1470,563000536660975669),(1475,68007870329103000978653317),(1485,936845491261546632),(1495,26297162157928486757777430),(1502,3210012724991399206932),(1507,3137893),(1519,9003042556540749717573),(1520,1044962114592628775),(1528,279807698323500495343442067494),(1535,1080981565830127687),(1546,8781650092566125265041),(1561,136353871487108),(1569,1711436584253612092),(1570,881516070503235683983752314957),(1585,1711471770773463132),(1605,38385793119740276307787798),(1614,76171182140351089174880404),(1616,13134644787616005505101),(1619,421967749342159459622661963987299036446724),(1622,9003002018649833971859),(1626,1585329197751713884),(1628,2535563671855448907461402672087084),(1630,421971072473048146018559333621012361478166),(1634,1612350795918622799),(1638,9003096605238333579428),(1654,56494339993990114379708428226505752596),(1656,140204377104438),(1657,986405426919800972),(1661,1540278906820018231),(1663,15237433991081509568534),(1664,1387141674270367764),(1668,8892253978219175354504),(1676,1657456611449176161),(1690,11363757346092111814709),(1702,3800443658184346230804),(1705,8302034751047588880529),(1706,11437553318590417354774),(1708,11437553330685716389941),(1710,1135039063399170237),(1715,140202431127709),(1730,1860038328989499447),(1733,15385147558008279416877),(1738,4686022490505305563183),(1740,73753035317191154599231637),(1758,311992929976338370547801489474),(1759,1540287703248683030),(1763,1148555359436914863),(1764,76473782561670216627486877),(1766,13577312602188096593959),(1767,136354543165644),(1770,2576128491667288936085707345477676),(1771,1878056575655444533),(1782,16644571233),(1785,2150173130585465956269840052797468),(1787,309519165997544756919495245870),(1794,1396163717401862197),(1797,139653010145345),(1800,14093884498193834369086),(1803,13208364209916567281715),(1805,12101573075742046683204),(1806,1860038328989442086),(1815,124826276857169123924820030),(1826,1720444884026400827),(1828,14020088513050138288205),(1832,14093884498193834369118),(1833,11806479219254303899693),(1834,13577312605488242360365),(1836,32040297616812779986280454),(1837,999919526551462030),(1855,115465033918169381509677135),(1858,1531279404482338836),(1862,14093884496544365289527),(1872,1711436585125814331),(1877,1540287703248429078),(1887,1842008535035191302),(1902,21104029996757999467943174895263260718),(1905,15237506058024617959431),(1908,72544035543912610829885504),(1912,1148540514217754688),(1913,1720444882952609847),(1917,16710983734),(1919,1144050660901650557),(1923,1842018981268070406),(1924,56494339979131811446129349467662991366),(1927,1477237858623922246),(1930,67133762608537995128238390456628027445),(1939,136351724003460),(1940,1878069771338743868),(1941,1932092074602184724),(1948,16644177929),(1951,1117016417277452433),(1953,16644276289),(1955,136355616923772),(1960,1400667318572466196),(1963,16644571292),(1965,1769950940997263366),(1970,572019281996030039),(1977,940937797626638517488289628182),(1979,1013431426018943123),(1980,2211045119104011747347490360803356),(1992,1720444884026351671),(1994,14021056788619625930829),(2015,4686035998007800348727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720983 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4a001c34f0e71 0x2842000c00100aa 0x464bf80010e2a 0x156c009c72113b5) (w 0x1dbc11480148053 0x28dc5188e1d061a 0x2ef43d687b30f6a 0x2af200ac0fb1a02)) (q (w 0xce1cc80ff1466 0x3afc1e4811504fd 0x32424283710066 0x5621b80fb002a) (w 0x12c45b817f0279 0x169c0b48af30376 0x2dc26a8cad0f5a 0x16cc41085730d2e))) (q (q (w 0x13e426088d7002a 0x282c4ff899f0ab2 0x259427380010d4a 0x400980071396) (w 0x4a00ac01112fe 0x4014801509ee 0x564fa801112fe 0xa607d82691979)) (q (w 0x42ad801312fd 0x2c4c00d83f48067 0x1eec3e08aa90ede 0x9a427b8029007f) (w 0xcc00982fd01f6 0x27fc4cf8965002a 0x25fc00086f31396 0x25fa00ac011000e)))) (q (q (q (w 0x5600a8033857e 0x25fc00a84eb0025 0x4a00ac0010022 0x1b544bf801505d2) (w 0x5600089f50022 0xedc6e6860d1111 0x2c1c15581170e1a 0x205443986bb0d82)) (q (w 0xbc0b487bb0ed6 0x10dc07d82690ea2 0x136335848c8097 0x18a40a383f910f1) (w 0x1346e3870d015e 0x359c19e86a5090a 0x12742d983c2809b 0x1eec3f38815022a))) (q (q (w 0x1aec11b82d906e2 0x1c3424a866b0cfa 0x324026836b0c52 0x58c46b84370d4a) (w 0xcf429589651416 0xcf402580071396 0x282c4e589ff0a56 0x259400386a512fe)) (q (w 0x38742bf80248097 0x20d451c8d8b1b0a 0x10dc025855f106e 0x282c4ff89db0982) (w 0x27d400880010de6 0x272c4b28269002a 0x25fc0008721000e 0x944f289b8804b))))) (q (q (q (q (w 0xdb2012c0150022 0x1c345bb8629001e 0x174192808d006a 0x45c0bf82570696) (w 0x3ec13486a5051a 0x162420e400f867a 0x56408680bf026a 0x1341b58235011e)) (q (w 0x5a445b800f0192 0x1eec3e08aa90ede 0x276c2608029067a 0x25fc3798a0b13fe) (w 0x1c4e589650002 0xbfc46b82fd05d6 0x4390852b0022 0x1f0c014400f92fe))) (q (q (w 0x4a025c2fd107e 0x27fc007804b196a 0x25fc00086f31416 0x272c4b2801513ea) (w 0x3e0088025000e 0x3ec00782c91371 0x1bcc4e589ff12ca 0xafc00880070002)) (q (w 0x2c4c583400f92fe 0x5607d802f03d6 0xf042f38f290fcd 0x5475f81150792) (w 0xe841cb89ff133e 0x10dc2dc80071396 0x28e45898f72802b 0xa46fb87bb0f82)))) (q (q (q (w 0x156c00a82f105fa 0x27fc4cf852d0a62 0xe5c1b381ab01f6 0x562dc80071396) (w 0x544bf80130001 0x1bcc008800f12ca 0x7aa00aca0b0002 0xe5c21b83c1022a)) (q (w 0x1fac00980258b72 0x5405088191626 0x25fc00086f313fe 0x1c4e580fb0022) (w 0xcc505800f12ca 0x1002008c16b001f 0x59416d860508fe 0x21e403e800d008e))) (q (q (w 0x1ba2006c17d0a32 0xe9c0c382590406 0x18a404786cf0852 0x22dc0be8843001a) (w 0x27d43528a0b02ce 0x359c4ed85190a96 0x440008f43069e 0x272c00789f500fe)) (q (w 0x2c446df4013800e 0x3c3a00ac4571886 0x3d6c041829b0fce 0x14f46de88290bce) (w 0xe8417b80fb002a 0x3c3c1c14015872e 0x362c18083bf0fc6 0xd5400f81151d7e)))))) (q (q (q (q (q (w 0x38141328d0115e6 0x1d7451c87eb061a 0x205440c87c30ee2 0x100c00a80a1103a) (w 0x22dc0be856b001a 0x27fc4cf839702ce 0xe8407d826908d2 0x1464505858d0966)) (q (w 0x25941a78a1105ee 0x359c4ed80071396 0x1c4c2a586f31e86 0x276c000800f0026) (w 0x44141400d8022 0xc0c45b40298002 0xce5058241048e 0xb6a023cb2506dd))) (q (q (w 0x5f407380770a9e 0x152c28c8d670756 0xa41a78a011e86 0x34009858d001e) (w 0x3600889db0002 0x3644b287091a69 0x4e00389cb084a 0x4c1a48309008d)) (q (w 0x272c212857b13d2 0x33c40ab4029800e 0x141a023c0f101f6 0x11c00980290692) (w 0x233c09286770d0a 0x15ac45b8f3f087e 0x139c50584bf02ce 0x13f446b80010a96)))) (q (q (q (w 0x26e4212800f16fa 0x276c00389cb001a 0x25fc39580018022 0x16541368ca6801b) (w 0xaac779811f0036 0x2a1451c86bd04d2 0x22a43058711001f 0x2c4c3e187710eba)) (q (w 0x14cc050881d102a 0x28444bf89ff133e 0x1c4e589f5001a 0x276c39a8000801b) (w 0x284c4bf800d0023 0x3438f8000801b 0x115c01f400d92fe 0x47c72c82ab1686))) (q (q (w 0x1eb441a83e10f32 0x124421088910ed2 0x14cc35e82690b1a 0x4e7df832f0662) (w 0x2a140d384910199 0xe644548b450c3e 0x1d144378b13007a 0x47c3cb879d111e)) (q (w 0x32c1b188910f5a 0xcc4197801301aa 0x18e435e85331f7e 0x284a009c2690b1a) (w 0x267c4b280130e3e 0x1fc508800113fe 0x3415f80071396 0x7444bf801112fe))))) (q (q (q (q (w 0x3600389cb12fe 0x32008c2990a35 0x43948013836a 0x3d0c006401b9422) (w 0x1b4410782588053 0xf643b8cf31182 0x15941298f2701ad 0x32c08f811a807f)) (q (w 0x2ef410e8aa91472 0xcac645820d0f76 0xbdc13480fb1ab2 0x3aac14540478d7a) (w 0x1dac3b48aa91462 0xf4008404b822e 0x32406c89b9156a 0xf6006834f0002))) (q (q (w 0x2bac0fe850b0f39 0xa6c52887db04d6 0x1da43b78aa90ea2 0xbdc08b84270ed6) (w 0x3ddc25f856a809b 0x153c14c808f028a 0x14e07685650dd2 0x259401e804d01e2)) (q (w 0x267c29b8539008e 0x1c31c89cb13fe 0x4ac295801b0daa 0x97c00984490052) (w 0x40068167116e 0x2594293803e807b 0x14dc01e804700ba 0x22dc224871d1426)))) (q (q (q (w 0x1c4e589ff02ce 0x4c00680010c72 0xa4095852b0036 0x2c7c7bc86de807b) (w 0xa64293403f8d7a 0x372026c1011e4e 0x24646eb829103fa 0xbdc5548a390536)) (q (w 0x39fc2718a8480ab 0x2054451850b142e 0x32402a40578fae 0x3bc22884ed00ae) (w 0x53455a81411372 0x1f468480ab0532 0x15246e7808507b6 0x112412f804d00a6))) (q (q (w 0x25144b28167116e 0x18e44e5899f0d7a 0x6c17b80070002 0x4c014803d001a) (w 0x60098001110a 0x2d409684cb0239 0x1e6c3bc874908b2 0xe1c225400d83be)) (q (w 0x1e40c8841d0076 0x2b2009c1650a9e 0xb943e2401b858a 0x20344538f151f2a) (w 0xa617b87d91132 0xee508872d12fd 0x7fa01ec0d30001 0x2026c9590b72))))))) (q (q (q (q (q (q (w 0x58402440538702 0xac0174055919a 0xae35e82ff01a2 0x2017cee91305) (w 0x156000805505be 0x15e00080070c75 0x166000809900a9 0x20ac22b86110a79)) (q (w 0x36fc152802b0936 0x25e41cb804b089e 0x2ef407d87c912ee 0x34468087ad1462) (w 0x156400b80d305fe 0x16405189511652 0xe0402a80570002 0xa94708402b8002))) (q (q (w 0xaa025c60f14a2 0x98c550402b82c2 0xbc417e81ab10f6 0x3cac27d84ed0db6) (w 0x3ec6a6822b175e 0x16e41cb845104d2 0x7fc38788da80b3 0x5c46888cb0b72)) (q (w 0xacc46a83811186 0x231400080070ab2 0x17e0158055007a 0x2344058871911b5) (w 0x23141c088c3002e 0x15402f8001007a 0x2732015c02b11aa 0xbc4b940558586)))) (q (q (q (w 0x29a402a801701a6 0x274a02fc0070002 0x132030c01702d6 0x1360308f650702) (w 0x134563816b00bd 0x1c000805500be 0x22c0e0823e809b 0x299c01a824d00b6)) (q (w 0x1561ff80890206 0xb2c08780130631 0xaca009c93d195a 0x17c000804d02d6) (w 0x17c0b589d8809b 0x184c000404d809a 0x1554000404d809a 0x7941f28af680bf))) (q (q (w 0x183c35e8e1b0c8a 0x14e429b85b9072e 0x21c43f2889104e2 0x8c6f986e080c3) (w 0x12c44880610866 0x14dc2dc83970d7a 0x122011c2710a72 0x15c000805f1eca)) (q (w 0x162402a80128097 0x1c35b8d67195a 0x4e000868d0056 0x40c099875302b5) (w 0x1560478055083e 0x1f940ac83231339 0x1742c483c10242 0x15614f808f00aa))))) (q (q (q (q (w 0x22cc02a836b0025 0x10dc2ce8169034e 0xbc3e48d67072e 0xa7c13480fb01a6) (w 0xac2aa8017000e 0x4e02b852b0002 0x4c000803d09bd 0xc3468c80248027)) (q (w 0x126c40c8b130fd6 0x137c2dc839701f6 0x12c2aa8013007a 0x124000804d00ae) (w 0x960b580138002 0x1f9423c81150781 0x10bc308880f0f5a 0xe5c05880fb002a))) (q (q (w 0x4c07e80158b72 0x400b89d3009a 0x1c4df89d51316 0x10cc1c1402f804a) (w 0xf041df87e30602 0xd5408a8ebf003e 0x292c132847915e6 0x1d7451c87eb061a)) (q (w 0x205440c87c30ee2 0x3ec1d0849b103a 0x7e2dc839705ee 0x4c234802f01fa) (w 0x400b89d3009a 0x944df89d51316 0x5ac0514013800e 0x4e00989d90002)))) (q (q (q (w 0x25e401187191305 0x134095855501a6 0x4c000855908d2 0x15c14f89510056) (w 0x40698053129e 0x9638c89ce8047 0x5c00389c30162 0xbe02680130002)) (q (w 0x14e46ac8ad3007d 0x1c644fc89450a6e 0x1564095801713de 0x12614f895105ee) (w 0x156438c8a070029 0x124058829f12a2 0x203c448404b88d2 0x7a029c5d1063a))) (q (q (w 0xe5c2dc80530096 0x12407d829f12a2 0x4c01780d308d2 0x13401180010056) (w 0x400383d4805f 0x391472a81ae8093 0x3b8c186859f065a 0x18444c885114a2)) (q (w 0x183c2dc8397007e 0x3bec13885390a6e 0x14ac2b5842b1336 0x12e2ac812b04e2) (w 0x12c000838112d1 0x8c17b8049006e 0xbc01584690a32 0x13400080130976)))))) (q (q (q (q (q (w 0x8e00080130e32 0x251429b8167008d 0xbc38c8a0e805f 0x170c05189fb0256) (w 0x4c01180071392 0x4e02680010056 0x34c4b9874d12dd 0x4c00083811652)) (q (w 0x30c4df402380ae 0x7600e89d28057 0x26b411583810089 0x7417b839702d6) (w 0xac00080170daa 0x1c02680130046 0x4c01e896e803b 0x205418f80588047))) (q (q (w 0x114414f8cfb12a2 0x2ca4015c0d9072e 0x8c02b80010aaa 0x8e0008381009a) (w 0x400b80210049 0x4c0268023003a 0x7a010c049000e 0x26144d98559002a)) (q (w 0x42e080171362 0x134011801d0026 0x19444ae40158042 0x7e00b838101b2) (w 0x16e414588571c2d 0x1444af84cf0052 0xbdc05886bd0c1e 0x25a2012c95108a2)))) (q (q (q (w 0x364012802b0e32 0x400a801f0702 0x840268023003a 0x2ffc11585c2802b) (w 0x28c17b801713e6 0x1c4e48013136e 0x4e0008015009a 0x26fa00ac16b00ad)) (q (w 0x400980150e5e 0x24e467f4015800e 0x762998a31092e 0x7e00080270025) (w 0x1eb43e188a9001d 0x207440a8b130ed2 0x365407d8ae5003a 0x25e44a78533072e))) (q (q (w 0x5c01e897312ee 0xe044a880150d7a 0x22ca007c01f0002 0x1dbc0b481170b7e) (w 0x260c4bc8d6703d6 0x110460a401d81f6 0x3bc400583af0c4e 0x22cc28d858b00ce)) (q (w 0x400b800702d2 0x3244c18d670026 0x540b188c5003a 0xf44b9894f0026) (w 0x7c0008381156e 0x4009872f001e 0xbf40d5800c800f 0x2ebc40a837b05e2))))) (q (q (q (q (w 0x35346df8a710456 0x3ec06c8425072e 0x25ac22882690366 0x25e4000801712ee) (w 0x1c01e8015129e 0xaca003c0010702 0x2562006c96711ca 0x5ac0b089d5005e)) (q (w 0x1c8c0038639001a 0x400a80130e5e 0x1cbc38b80071c16 0x41c080130002) (w 0x38bc36180388003 0x183c528832b1d1a 0x361268b9a800f 0x3e27d84ed06d1))) (q (q (w 0x104467640139156 0x2304258800a802b 0x7e000819a803b 0x40d24021806a) (w 0x9600082b68047 0x9d41668685031d 0x106a013c00105a2 0x6946f680298002)) (q (w 0x1cb47ab402b8002 0xa401589db0582 0x612017c0010e7e 0x282c4fa84b303fe) (w 0x24201bc0010e52 0x27c00e80db0b12 0x145c13a8027134e 0x22dc7a182d10002)))) (q (q (q (w 0x9cc0e7831502ce 0x276c39480370ae6 0x284401789cb02d6 0xa0a00ec001032e) (w 0x284400e8a131bda 0x76014802312fe 0x9cc02185770b0d 0x65c00e86d50342)) (q (w 0x162400640278002 0xb4428c80df027e 0x5f4006c0010a96 0xde0118970805f) (w 0x15cc02180271939 0xb440cb801d0daa 0x6944bf40278002 0xf600081b50073))) (q (q (w 0x17479c825f0b25 0x8c7ab40458002 0x272c01e82c1008f 0xcac44240498002) (w 0x38c46080108097 0xfa008c00105a2 0x14e429b801105d6 0x58438e8a13110e)) (q (w 0xa7c4a884691e86 0x22dc448855913fe 0x3ec1cb899d02ce 0x65c0258049003a) (w 0xef2026c001007a 0x22443f286e509b2 0x1140378391133a 0x193c175809d036e)))))))) (q (q (q (q (q (q (q (w 0x3d0c0b088b70022 0x221c29c853702ce 0x143c2ef8a1306e2 0x27d42b980430e3a) (w 0x11a4162804b009a 0x65c14f8951003a 0x156402480fb13fe 0x32008c001007a)) (q (w 0x7fc5098d671e7e 0x146401384b313ea 0x282c0b38f43116e 0xe401e80490022) (w 0xa400081850002 0x28e43a380ce801b 0x25fa008c00114f6 0x41a9401d8046))) (q (q (w 0x4ec3dd82a6804f 0x366400081a1004e 0xe6000800d0342 0xb4201ec0010275) (w 0x40a540438002 0x12e00081a08093 0x622026c0010411 0x413a40518002)) (q (w 0x156000809c80a7 0xb8a02bc001018d 0x405c40598002 0x17e000833880bb) (w 0x37a030c00102f1 0x407240638002 0x1ae000822c80cb 0x65a038c001039d)))) (q (q (q (w 0x409b40738002 0x1e6000819480ef 0x4c203ec0010a25 0xa44ed40018002) (w 0x1ca44dd407f8056 0x1cbc7a34081801a 0x28e4441408380fe 0xd641b4824b1146)) (q (w 0xf243d282f902ce 0xcac30e861b0f3e 0x1dcc42e40858d7a 0x16f4043c5ef0166) (w 0x23651c82ef1d42 0xdec03a80510e85 0x329c3b181670f12 0x2343cd82870f2e))) (q (q (w 0x6ac19589990546 0x45c137828680a3 0x69c02280510552 0x26e44ff832b0aea) (w 0xecc7844051801a 0x198c33285a1072a 0xab456b88ed01ee 0x28e442a888300a2)) (q (w 0x22a43e1877114f6 0x2a4445588a3114a 0x254427d84ed010a 0x4ac4ff86bd0056) (w 0x20c195800d1372 0x14603f872f091e 0x1af451c8c630021 0x20140b3843a8023))))) (q (q (q (q (w 0xf041bd83730c02 0x16442cb8045077e 0xac4a881a7035a 0xf1a022c00d1372) (w 0x1b743cd84db0ff6 0x44449340759106 0x9bc03a8897150e 0x1141568ad701ee)) (q (w 0x2a541968a910c36 0x27fc35e802b0aea 0x443dd89990fce 0x1cbc006848f1372) (w 0x1cc162808300fe 0x14400888a30656 0x1cc16280831372 0x11603f872f001a))) (q (q (w 0x1f5c528800f0021 0xac4a880450faa 0x27fc00689b90656 0x123c03982c50106) (w 0x1cbc7a1807f0e5e 0x21c16b400f80fe 0x9bc1778ea10552 0x1cbc00788848023)) (q (w 0x7c097400f80fe 0x117c66680350bea 0x15cc03084dd0d56 0x3c039804b13ea) (w 0x202007c07f0e5e 0x7e39f83890082 0xf5c44180111ba9 0x6ac3ea88910f86)))) (q (q (q (w 0x267440e881515c2 0xcac1cb8dbf13e2 0x58422880fb0d7a 0x6a008c9450a6e) (w 0x2401a802d036e 0x36642fa806b071a 0x15cc0308ccd00fa 0x272c7a1801113ea)) (q (w 0xb1401489b913fe 0x34025857500e6 0x1fc007801f12a2 0x2401488848013) (w 0xa44bf400980fe 0x52004c0090046 0xf45498e8d0192 0x17ec6e483510d76))) (q (q (w 0xac4a8804b07b6 0x282a007c0530a3a 0x2600480118052 0x259200ac0690a4d) (w 0x26004801b8052 0x14ec3f881ad1065 0xcc2ef840317e2 0x3c02b8dc910f2)) (q (w 0x18e446b80530d92 0x183c4ff8073091e 0x197432d86bb1546 0x25fc1958a3f0d86) (w 0x27d42598a110e5a 0xac004800d1372 0x1fc014804b12a2 0x2844396897f02c2)))))) (q (q (q (q (q (w 0x20b2007c07f0052 0x1c186821b0362 0x20343ee87c310a2 0x197c0078811100e) (w 0xac7c88a3f1546 0x27d430789ff091e 0x25fc19580090966 0x1fc0148a110e5a)) (q (w 0x3e0448694800f 0x1e42c482cb052a 0x14c364805700ca 0x3d0c2a3872d0a3a) (w 0x22ac3e18167116e 0x1cb44bf832b000e 0x1bcc31c804b1422 0x1e03f80290012))) (q (q (w 0x16f43bd80b31aa9 0x2a841e4826f05de 0xeec2b68bde803f 0x10bc1ca8cc504c6) (w 0x229442a8ae70096 0x249a019c8a7061a 0x13b40754045850e 0x6c47ca8033003e)) (q (w 0x1f0c53d8a39061a 0x229c0d581ad0fba 0x23b409588ab1146 0x25441958f43147e) (w 0x2435e860f13fe 0x1c00e800d1372 0x1cc00489f50966 0x13401e40078052)))) (q (q (q (w 0x840974033806a 0x16a42d583a3036e 0xca010c6ab0b1a 0x762019c059036e) (w 0x840198a650462 0x1aac0148a11099a 0xfdc1c6802d1b32 0x3402580730b06)) (q (w 0x1c400486390de6 0x86003857304e6 0x2b5c01c87c30025 0x26e44ff897f0656) (w 0x17c5328267034e 0x1b543048d5d03c2 0x160c03883f70042 0x1aac1398d990046))) (q (q (w 0x1cc01480070ae6 0xac4a8800d0096 0x123c37980090c72 0x4e1598a10800f) (w 0x864b780d31371 0xb64bb80d313e9 0x1c2c37986390005 0x1c004800d003a)) (q (w 0x16c02e40038052 0x16240be85ad0aca 0x1745c38812800f 0x5f400385651866) (w 0x8bc02b85450b12 0x24003c6391402 0xc4ed8a131396 0xce023801d0056))))) (q (q (q (q (w 0x18441378cb90089 0x10941da8e530552 0xe5c1b381ab0742 0x29ec40e87c30fba) (w 0x3ec2288dbf102a 0x1594512805c8073 0x396c0be82950016 0xc8c19b810f009e)) (q (w 0x18c2c48d530072 0x20642a587eb0476 0x12cc4fa83971b7e 0x1144247863912a2) (w 0x9a01cc0fb13fe 0x3d44205839900da 0xaac5a18baf0f76 0x416e8267034e))) (q (q (w 0xe3430480050032 0x160c6cc858707ee 0x235c01c857304e6 0x18e44a8804b02c2) (w 0x109422880730012 0x284c4ff89db0082 0x26e407d848f097e 0xcc006802b0006)) (q (w 0x4390897e8003 0xc01589db1426 0x3c04540018052 0x5f403282cb0212) (w 0x162436480530a3a 0x6a001c54700ae 0x146a000c0250002 0x2240338155024a)))) (q (q (q (w 0xa44f440058212 0x1416540098002 0xa44e54005802a 0x2c0948142801b) (w 0x18943118055006a 0x3424109807b0cb2 0x97c22484910a3e 0x151c002400b8002)) (q (w 0x3d0c03f8a0100ae 0x1603f872f003a 0x32007c5eb1c91 0x2592002c011000a) (w 0x4012800d83ba 0xfc6508edc8023 0x14dc4ce8891108a 0x4ac4a2881b072e))) (q (q (w 0x15642b783e91e86 0x3ec4cf89ff00fe 0x2435e832b000a 0xa64005401588d2) (w 0x59c17588b7134e 0x27fc2ac8891007e 0x4ac2348a11133e 0x2e03f80430a32)) (q (w 0x26741568be11521 0x3d0a00cca3714a2 0x14e429b80190016 0x27d4248800b928a) (w 0x284419580fb002a 0x1fc002848f0022 0x944b2802312fe 0xab42cb8a90802b))))))) (q (q (q (q (q (w 0x6e51b8a51133a 0xd643d481670495 0x17b46228edd0f8a 0x1f544488807108a) (w 0x242b783e90036 0x114435e832b01f6 0x144a285370a72 0x1964109851e804f)) (q (w 0x1bc224825f0396 0x27c40b38391116e 0x2a4430684e30446 0x3c4a285370a72) (w 0x27d424880191122 0xcac4ff899f004e 0x26e4012896501f6 0x1af4011897f002a))) (q (q (w 0x1424780111422 0xae000800900fe 0x7c0d48f071d09 0x22ac45187c3055a) (w 0x17b400783c90056 0x124400c8891100e 0x14e429b802713ea 0x544dc8161128a)) (q (w 0xcac07d899f13fe 0x4450880090d7a 0x25fc03f8005091e 0x5601289650046) (w 0x27d200fc5b70011 0xcac07d801f0016 0x1424780111422 0x2594011897f00fe)))) (q (q (q (w 0x2e00a85b3004a 0x7e2c8858f13e1 0x22ac6ea87c30509 0x3c00f8e8d0472) (w 0x15bc00d88910bda 0x2435e832b01f6 0x6e002894508a2 0x3c1c40183990779)) (q (w 0xde47428167022a 0x1f94403800f0792 0x6c4fa80191122 0x26e44a285390a6e) (w 0x1af400a85b30016 0x3ec19580111422 0x94011896512fe 0x123c004807f0ab2))) (q (q (w 0xa44cf89ff000a 0x772002c0291416 0x289c3d340098002 0x384405288a30762) (w 0xc7a1400b8bb6 0x18e43798167116e 0x1fc2ac8013069e 0x18e477f4003800a)) (q (w 0xc00286f3069e 0x2f1c3d34003804a 0xe0148002801f 0xc03f80091399) (w 0x4600189ca8013 0x5c4e185b50015 0x2435e85e10022 0xcac00189c1000a))))) (q (q (q (q (w 0x9400189570002 0xa403f803b0007 0x440589e88013 0xdc40078e508017) (w 0x1fc08585610a56 0x57a007c049000a 0x21144288a510542 0x139c007802105ce)) (q (w 0x1f24307856f0126 0x5c0cf86a1005a 0x18e42ac897f129e 0xc00585e10d7a) (w 0x24011800500fe 0xc01b4009804a 0xa400640038012 0x403f8003091e))) (q (q (w 0x1bcc01487388007 0x14001834f0c72 0xe0128029003a 0x282a002c00113d1) (w 0x284c4e580070e3a 0x3d0c001816b13b6 0x359c38e802e800f 0x284c0b58f4313b6)) (q (w 0x260b388b70006 0x259407d80311372 0x160128005000e 0xc509871d0369) (w 0x59403d82bc8017 0x17402a8d5300ee 0x59c45b834b097e 0x27d4509800b0a96)))) (q (w 0x123c385816b13b6 0x14004816111ae 0xa40018001000e 0x29003a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h12 h16 h20 h28 h36 h44 h58 h59 h64 h79 h92 h100 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1086 21),(R Z4157 u60 60),(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1957,Z2799⟩,⟨⟨Z291,Z3835,Z291,Z291⟩,Z1288,Z2161,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z550 79),Z4008,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1521,Z2350,(R u128 Z3239 128)⟩,⟨⟨Z900,Z4077,Z900,Z900⟩,Z1732,Z2588,Z3472⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1141 21),(R u101 Z1996 101),Z2837⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,Z1352,Z2205,(R u121 Z3028 121)⟩,⟨⟨(R u79 Z645 79),(R Z4026 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1552,Z2373,(R u128 Z3300 128)⟩,⟨⟨Z930,(R Z4098 u60 60),Z930,Z930⟩,Z1785,(R Z2620 u59 59),Z3543⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,Z2047,Z2869⟩,⟨⟨(R u65 Z446 65),Z3944,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1427 92),(R (R Z2274 u76 76) u100 100),(R u57 Z3112 57)⟩,⟨⟨(R Z719 u80 80),Z4043,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1592,(R u79 Z2412 79),Z3318⟩,⟨⟨Z982,Z4125,Z982,Z982⟩,(R (R u36 Z1843 36) u44 44),Z2677,Z3578⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z3813,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1227,(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨Z492,Z3983,Z492,Z492⟩,(R u85 Z1487 85),(R u101 Z2320 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4060,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,(R u37 (R u1 Z1666 1) 37),(R u128 Z2464 128),Z3375⟩,⟨⟨(R u85 Z1060 85),Z4141,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1908 37),Z2764,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1107 85),Z4161,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1961 37),Z2803⟩,⟨⟨(R u79 Z331 79),Z3854,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1310 u28 28) u58 58),Z2167,(R u121 Z2973 121)⟩,⟨⟨(R u79 Z556 79),Z4013,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1533,Z2355,(R u128 Z3246 128)⟩,⟨⟨(R Z905 u20 20),Z4084,(R Z905 u20 20),(R Z905 u20 20)⟩,Z1757,Z2592,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3752,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1154,Z2009,Z2849⟩,⟨⟨Z402,Z3885,Z402,Z402⟩,(R (R Z1364 u28 28) u59 59),Z2217,(R u121 Z3038 121)⟩,⟨⟨Z654,(R Z4030 u20 20),Z654,Z654⟩,Z1558,Z2379,(R u128 Z3304 128)⟩,⟨⟨Z953,Z4102,Z953,Z953⟩,Z1811,Z2641,Z3550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3778,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1203 u20 20),Z2057,(R Z2883 u64 64)⟩,⟨⟨Z459,Z3950,Z459,Z459⟩,(R u92 Z1435 92),(R u37 Z2281 37),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z761 79),(R Z4047 u60 60),(R u79 Z761 79),(R u79 Z761 79)⟩,(R u79 Z1598 79),(R u79 Z2417 79),Z3325⟩,⟨⟨(R u92 Z1020 92),Z4129,(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R u37 (R Z1888 u5 5) 37),Z2686,Z3593⟩⟩,⟨⟨⟨Z179,Z3820,Z179,Z179⟩,(R u57 Z1239 57),Z2117,(R u121 Z2930 121)⟩,⟨⟨Z504,Z3987,Z504,Z504⟩,Z1496,Z2330,(R u128 Z3187 128)⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4064,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,(R u101 (R u65 Z1692 65) 101),(R u128 Z2478 128),Z3432⟩,⟨⟨(R u85 Z1066 85),(R Z4145 u60 60),(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1915 37),Z2768,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1111 85),(R Z4165 u60 60),(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1972 37),Z2812⟩,⟨⟨Z336,Z3873,Z336,Z336⟩,(R (R Z1314 u28 28) u58 58),Z2181,(R u121 Z2977 121)⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z4017 u20 20),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,Z1540,Z2362,(R u128 Z3292 128)⟩,⟨⟨Z921,Z4089,Z921,Z921⟩,Z1765,Z2601,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),Z2019,Z2854⟩,⟨⟨(R u1 Z408 1),Z3902,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1369 92),Z2221,(R u128 (R u92 Z3085 92) 128)⟩,⟨⟨Z703,Z4034,Z703,Z703⟩,Z1571,Z2387,(R u128 Z3308 128)⟩,⟨⟨(R Z959 u20 20),Z4117,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u36 Z1819 36),Z2645,Z3566⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3784,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1216,(R u57 Z2067 57),(R u128 Z2893 128)⟩,⟨⟨(R u12 Z471 12),Z3954,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u92 (R Z1446 u76 76) 92),(R u37 Z2291 37),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z770 79),Z4051,(R u79 Z770 79),(R u79 Z770 79)⟩,Z1608,(R u79 Z2426 79),Z3331⟩,⟨⟨(R u92 Z1030 92),Z4133,(R u92 Z1030 92),(R u92 Z1030 92)⟩,(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37),Z3610⟩⟩,⟨⟨⟨Z247,Z3826,Z247,Z247⟩,(R u57 Z1251 57),(R (R Z2140 u44 44) u58 58),(R u121 Z2934 121)⟩,⟨⟨Z512,Z3992,Z512,Z512⟩,Z1507,Z2340,Z3209⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4069,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1712,Z2511,Z3439⟩,⟨⟨(R u21 Z1077 21),Z4149,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1934 101),Z2778,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3721,Z35,Z35⟩,(R u21 Z1130 21),(R u101 Z1986 101),Z2816⟩,⟨⟨(R Z349 u69 69),Z3877,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1325 92),(R (R Z2194 u44 44) u59 59),(R u121 Z2981 121)⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R Z4021 u20 20),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1545,Z2368,(R u128 Z3296 128)⟩,⟨⟨Z925,Z4093,Z925,Z925⟩,(R u36 Z1774 36),(R Z2615 u59 59),Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),(R u36 Z2030 36),Z2859⟩,⟨⟨(R u65 Z437 65),Z3916,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1393,Z2255,(R u92 Z3098 92)⟩,⟨⟨Z715,Z4039,Z715,Z715⟩,Z1586,Z2399,(R u128 Z3312 128)⟩,⟨⟨Z971,(R Z4121 u60 60),Z971,Z971⟩,(R u36 Z1831 36),(R u36 Z2653 36),Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3791,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1222,(R u57 Z2080 57),Z2908⟩,⟨⟨(R u12 Z475 12),Z3959,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u85 Z1475 85),(R u101 Z2310 101),Z3167⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4056,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,(R (R Z1628 u28 28) u64 64),Z2435,Z3337⟩,⟨⟨Z1038,Z4137,Z1038,Z1038⟩,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101),Z3617⟩⟩,⟨⟨⟨Z285,Z3830,Z285,Z285⟩,(R u121 Z1274 121),Z2148,(R u121 Z2938 121)⟩,⟨⟨(R u12 Z521 12),Z4000,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1515,Z2345,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4073,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u36 Z1726 36),(R Z2562 u58 58),Z3446⟩,⟨⟨(R u21 Z1081 21),Z4153,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1938 101),Z2795,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 Z1104 85),Z4158,(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z1958,Z2800⟩,⟨⟨Z293,Z3839,Z293,Z293⟩,Z1293,Z2164,(R u121 Z2943 121)⟩,⟨⟨(R u79 Z551 79),Z4010,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1524,Z2351,(R u128 Z3240 128)⟩,⟨⟨Z901,Z4078,Z901,Z901⟩,Z1737,Z2589,Z3473⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R u101 Z1997 101),Z2838⟩,⟨⟨Z389,Z3882,Z389,Z389⟩,Z1355,Z2207,(R u121 Z3029 121)⟩,⟨⟨(R u79 Z647 79),(R Z4027 u20 20),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1553,Z2374,(R u128 Z3301 128)⟩,⟨⟨Z932,Z4099,Z932,Z932⟩,Z1808,Z2630,Z3545⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1191,Z2051,Z2872⟩,⟨⟨(R u65 Z449 65),Z3945,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1429 92),(R (R Z2275 u76 76) u100 100),(R u57 Z3117 57)⟩,⟨⟨(R Z720 u80 80),Z4044,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u79 Z1595 79),Z2413,Z3319⟩,⟨⟨Z983,Z4126,Z983,Z983⟩,(R (R u36 Z1844 36) u44 44),Z2678,Z3579⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3816,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1228,(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨Z495,Z3984,Z495,Z495⟩,(R u85 Z1488 85),(R u101 Z2322 101),(R Z3183 u58 58)⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4061,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,(R u37 (R u1 Z1672 1) 37),(R u128 Z2467 128),Z3378⟩,⟨⟨(R u85 Z1062 85),Z4142,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1910 37),Z2765,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1108 85),(R Z4162 u60 60),(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u37 Z1969 37),Z2804⟩,⟨⟨Z333,Z3861,Z333,Z333⟩,(R (R Z1311 u28 28) u58 58),Z2168,(R u121 Z2974 121)⟩,⟨⟨(R u79 Z557 79),Z4014,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1536,Z2356,Z3252⟩,⟨⟨(R Z906 u20 20),Z4085,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1758,Z2593,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3753,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),Z2011,Z2850⟩,⟨⟨(R Z403 u80 80),Z3886,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1365 u28 28) u59 59),Z2218,(R u121 Z3039 121)⟩,⟨⟨Z671,(R (R Z4031 u20 20) u60 60),Z671,Z671⟩,Z1560,Z2382,(R u128 Z3305 128)⟩,⟨⟨Z954,Z4114,Z954,Z954⟩,(R Z1813 u100 100),Z2642,Z3551⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3780,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1205 u20 20),(R Z2058 u100 100),(R Z2884 u64 64)⟩,⟨⟨(R u12 Z462 12),Z3951,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u92 Z1438 92),(R u37 Z2285 37),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z764 79),Z4048,(R u79 Z764 79),(R u79 Z764 79)⟩,(R u79 Z1599 79),(R u79 Z2418 79),Z3327⟩,⟨⟨(R u92 Z1023 92),(R Z4130 u60 60),(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u101 Z1889 101),Z2688,Z3598⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3821,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u57 Z1242 57),Z2124,(R u121 Z2931 121)⟩,⟨⟨Z505,Z3988,Z505,Z505⟩,Z1500,Z2332,Z3193⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4065,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2483 u80 80),Z3433⟩,⟨⟨(R u85 Z1068 85),Z4146,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1931,Z2770,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1112 85),(R Z4166 u60 60),(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u37 Z1974 37),Z2813⟩,⟨⟨(R u79 Z343 79),Z3874,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u92 Z1315 92),Z2188,(R u121 Z2978 121)⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z4018 u20 20),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,Z1542,Z2365,(R u128 Z3293 128)⟩,⟨⟨Z922,Z4090,Z922,Z922⟩,(R u36 Z1770 36),Z2604,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u36 Z2023 36),Z2855⟩,⟨⟨(R u1 Z417 1),Z3903,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1370 92),Z2222,(R u128 (R u92 Z3091 92) 128)⟩,⟨⟨Z705,Z4035,Z705,Z705⟩,(R Z1574 u15 15),Z2388,(R u128 Z3309 128)⟩,⟨⟨(R Z960 u20 20),Z4118,(R Z960 u20 20),(R Z960 u20 20)⟩,(R u36 Z1821 36),Z2647,Z3568⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3786,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1218,(R u57 Z2070 57),(R u128 Z2899 128)⟩,⟨⟨(R u12 Z472 12),Z3955,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u21 Z1449 21),Z2299,Z3155⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4052,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,(R u16 Z1609 16),(R u79 Z2427 79),Z3333⟩,⟨⟨Z1031,Z4134,Z1031,Z1031⟩,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37),Z3613⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3827,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1265 121),(R (R Z2141 u44 44) u58 58),(R u121 Z2935 121)⟩,⟨⟨(R u12 Z515 12),Z3996,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1511,Z2341,Z3211⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4070,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u36 Z1723 36),(R u121 Z2516 121),Z3441⟩,⟨⟨(R u21 Z1078 21),Z4150,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1935 101),Z2790,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1131 21),(R u101 Z1987 101),Z2823⟩,⟨⟨Z353,Z3878,Z353,Z353⟩,(R u92 Z1328 92),(R (R Z2195 u44 44) u59 59),(R u121 Z2982 121)⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z4023 u20 20),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1546,Z2370,(R u128 Z3297 128)⟩,⟨⟨Z927,Z4095,Z927,Z927⟩,(R u36 Z1775 36),(R Z2616 u59 59),Z3524⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,(R u85 Z1170 85),Z2035,Z2862⟩,⟨⟨(R u65 Z440 65),Z3917,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1422 92),Z2261,Z3105⟩,⟨⟨Z716,Z4040,Z716,Z716⟩,(R u79 Z1587 79),(R Z2404 u15 15),(R u128 Z3314 128)⟩,⟨⟨Z972,Z4122,Z972,Z972⟩,(R (R u36 Z1839 36) u44 44),(R u36 Z2659 36),Z3574⟩⟩,⟨⟨⟨Z139,Z3792,Z139,Z139⟩,Z1224,(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨⟨Z478,Z3960,Z478,Z478⟩,(R u85 Z1481 85),(R u101 Z2311 101),Z3178⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4057,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,(R u128 (R u92 Z1639 92) 128),(R u16 Z2439 16),Z3338⟩,⟨⟨(R u21 Z1044 21),(R Z4138 u60 60),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1905,(R u101 (R u85 Z2745 85) 101),Z3618⟩⟩,⟨⟨⟨Z287,Z3831,Z287,Z287⟩,(R u121 Z1277 121),Z2152,(R u121 Z2939 121)⟩,⟨⟨(R u12 Z522 12),Z4002,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1516,Z2346,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4074,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u36 Z1727 36),(R Z2563 u58 58),Z3449⟩,⟨⟨(R u21 Z1082 21),Z4154,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u101 Z1939 101),Z2796,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1105 85),Z4159,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u37 Z1959 37),Z2801⟩,⟨⟨(R Z296 u69 69),Z3840,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1296,Z2165,(R u121 Z2944 121)⟩,⟨⟨Z554,(R Z4011 u60 60),Z554,Z554⟩,Z1529,Z2352,(R u128 Z3242 128)⟩,⟨⟨Z903,Z4081,Z903,Z903⟩,Z1755,Z2590,Z3475⟩⟩,⟨⟨⟨Z61,Z3747,Z61,Z61⟩,(R u21 Z1143 21),(R u101 Z1998 101),Z2839⟩,⟨⟨(R Z400 u80 80),Z3883,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1358,Z2211,(R u121 Z3036 121)⟩,⟨⟨(R u79 Z648 79),(R Z4028 u20 20),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1554,Z2375,(R u128 Z3302 128)⟩,⟨⟨Z934,Z4100,Z934,Z934⟩,Z1809,Z2636,Z3546⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3775,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1197,Z2052,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z450 65),Z3946,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1431 92),Z2276,(R u57 Z3118 57)⟩,⟨⟨(R Z721 u80 80),Z4045,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u79 Z1596 79),Z2414,Z3321⟩,⟨⟨Z988,Z4127,Z988,Z988⟩,(R u37 Z1873 37),Z2680,Z3589⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3817,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1230,(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨Z502,Z3985,Z502,Z502⟩,(R u85 Z1490 85),Z2325,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u16 Z791 16),(R Z4062 u60 60),(R u16 Z791 16),(R u16 Z791 16)⟩,(R u37 (R u1 Z1677 1) 37),(R u128 Z2469 128),Z3401⟩,⟨⟨(R u85 Z1064 85),Z4143,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1911 37),Z2766,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1109 85),Z4163,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 Z1970 37),Z2806⟩,⟨⟨(R u79 Z334 79),Z3866,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1312 u28 28) u58 58),Z2169,(R u121 Z2975 121)⟩,⟨⟨Z558,Z4015,Z558,Z558⟩,Z1538,Z2359,Z3263⟩,⟨⟨Z908,Z4086,Z908,Z908⟩,(R Z1760 u100 100),Z2594,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),(R u36 Z2016 36),Z2851⟩,⟨⟨(R Z404 u80 80),(R Z3900 u20 20),(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1366 u28 28) u59 59),Z2219,(R u121 Z3040 121)⟩,⟨⟨(R u16 Z675 16),(R Z4032 u20 20),(R u16 Z675 16),(R u16 Z675 16)⟩,Z1562,Z2383,(R u128 Z3306 128)⟩,⟨⟨Z956,Z4115,Z956,Z956⟩,(R Z1814 u100 100),Z2643,Z3563⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3782,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,(R Z2060 u100 100),(R Z2885 u64 64)⟩,⟨⟨(R u12 Z463 12),Z3952,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u92 (R Z1441 u76 76) 92),(R u37 Z2287 37),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z765 79),Z4049,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1601,(R u79 Z2421 79),Z3328⟩,⟨⟨(R u92 Z1026 92),Z4131,(R u92 Z1026 92),(R u92 Z1026 92)⟩,(R u101 Z1890 101),Z2691,Z3602⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3823,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u57 Z1245 57),Z2135,(R u121 Z2932 121)⟩,⟨⟨(R Z506 u76 76),Z3989,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1501,Z2335,(R u128 Z3198 128)⟩,⟨⟨(R u16 (R Z801 u15 15) 16),Z4066,(R u16 (R Z801 u15 15) 16),(R u16 (R Z801 u15 15) 16)⟩,(R u101 (R u65 Z1703 65) 101),Z2488,Z3436⟩,⟨⟨(R u85 Z1073 85),Z4147,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1932 101),Z2771,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,Z4167,Z1128,Z1128⟩,Z1983,Z2814⟩,⟨⟨(R u79 Z344 79),Z3875,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u92 Z1316 92),(R (R Z2191 u44 44) u59 59),(R u121 Z2979 121)⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z4019 u20 20),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,Z1543,Z2366,(R u128 Z3294 128)⟩,⟨⟨Z923,Z4091,Z923,Z923⟩,(R u36 Z1771 36),Z2607,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),Z2025,Z2856⟩,⟨⟨Z429,Z3909,Z429,Z429⟩,(R u92 Z1372 92),Z2250,(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨Z706,Z4036,Z706,Z706⟩,(R Z1577 u15 15),Z2390,(R u128 Z3310 128)⟩,⟨⟨Z967,Z4119,Z967,Z967⟩,(R u36 Z1822 36),Z2648,Z3569⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3787,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1220,(R u57 Z2074 57),(R u128 Z2902 128)⟩,⟨⟨(R u12 Z473 12),Z3957,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u21 Z1461 21),(R u101 Z2304 101),Z3158⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4054,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,(R u16 Z1614 16),(R u79 Z2428 79),Z3335⟩,⟨⟨(R u92 Z1033 92),Z4135,(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37),Z3614⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3828,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u121 Z1268 121),(R Z2142 u58 58),(R u121 Z2936 121)⟩,⟨⟨(R u12 Z516 12),Z3998,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1512,Z2342,Z3225⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4071,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u36 Z1724 36),Z2541,Z3443⟩,⟨⟨(R u21 Z1079 21),(R Z4151 u60 60),(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R u101 Z1936 101),Z2791,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1133 21),(R u101 Z1988 101),Z2824⟩,⟨⟨Z359,Z3879,Z359,Z359⟩,Z1339,Z2201,(R u121 Z3026 121)⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R Z4024 u20 20),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1548,Z2371,(R u128 Z3298 128)⟩,⟨⟨Z928,Z4096,Z928,Z928⟩,Z1782,(R Z2618 u59 59),Z3525⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,(R u85 Z1171 85),Z2045,Z2863⟩,⟨⟨(R u65 Z441 65),Z3942,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1424 92),(R (R Z2271 u76 76) u100 100),(R u57 Z3106 57)⟩,⟨⟨Z717,Z4041,Z717,Z717⟩,(R u79 Z1589 79),(R Z2406 u15 15),(R u128 Z3315 128)⟩,⟨⟨Z980,Z4123,Z980,Z980⟩,(R (R u36 Z1840 36) u44 44),Z2674,Z3575⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,Z1225,(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨Z479,(R Z3981 u20 20),Z479,Z479⟩,(R u85 Z1482 85),(R u101 Z2316 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z776 79),Z4058,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u128 (R u92 Z1645 92) 128),(R u16 Z2444 16),Z3339⟩,⟨⟨(R u21 Z1050 21),Z4139,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101),Z3619⟩⟩,⟨⟨⟨Z288,Z3832,Z288,Z288⟩,(R u121 Z1280 121),Z2154,(R u121 Z2940 121)⟩,⟨⟨Z528,Z4004,Z528,Z528⟩,Z1518,Z2348,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4075,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u36 Z1728 36),(R Z2565 u58 58),Z3456⟩,⟨⟨(R u21 Z1083 21),Z4155,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1940 101),Z2797,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1106 85),Z4160,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 Z1960 37),Z2802⟩,⟨⟨(R Z298 u69 69),Z3841,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1305,Z2166,(R u121 Z2945 121)⟩,⟨⟨(R u79 Z555 79),(R Z4012 u60 60),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1532,Z2353,(R u128 Z3245 128)⟩,⟨⟨(R Z904 u20 20),Z4082,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1756,Z2591,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3749,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),(R u101 Z2000 101),Z2840⟩,⟨⟨(R Z401 u80 80),Z3884,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1363 u28 28) u59 59),Z2214,(R u121 Z3037 121)⟩,⟨⟨Z651,(R Z4029 u20 20),Z651,Z651⟩,Z1557,Z2376,(R u128 Z3303 128)⟩,⟨⟨Z936,Z4101,Z936,Z936⟩,Z1810,Z2639,Z3547⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3776,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1202,Z2053,(R Z2881 u64 64)⟩,⟨⟨Z455,Z3948,Z455,Z455⟩,(R u92 Z1433 92),(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨⟨(R Z723 u80 80),Z4046,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1597,(R u79 Z2415 79),Z3322⟩,⟨⟨(R u92 Z1017 92),Z4128,(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u37 Z1875 37),Z2682,Z3591⟩⟩,⟨⟨⟨Z173,Z3818,Z173,Z173⟩,Z1235,Z2112,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z503,Z3986,Z503,Z503⟩,(R u85 Z1493 85),Z2329,(R u128 Z3186 128)⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4063,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,(R u37 (R u1 Z1678 1) 37),(R u128 Z2475 128),Z3403⟩,⟨⟨(R u85 Z1065 85),Z4144,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 Z1913 37),Z2767,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1110 85),Z4164,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u37 Z1971 37),Z2811⟩,⟨⟨(R u79 Z335 79),Z3868,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1313 u58 58),Z2170,(R u121 Z2976 121)⟩,⟨⟨(R Z562 u76 76),Z4016,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1539,Z2361,(R u128 Z3291 128)⟩,⟨⟨Z920,Z4088,Z920,Z920⟩,(R Z1761 u100 100),Z2600,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3755,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1158 85),(R u36 Z2017 36),Z2852⟩,⟨⟨(R Z405 u80 80),Z3901,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1367 u59 59),Z2220,(R u121 Z3041 121)⟩,⟨⟨Z696,(R Z4033 u20 20),Z696,Z696⟩,Z1566,Z2385,(R u128 Z3307 128)⟩,⟨⟨(R Z957 u20 20),Z4116,(R Z957 u20 20),(R Z957 u20 20)⟩,(R Z1815 u100 100),Z2644,Z3564⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3783,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1215,Z2064,(R u128 Z2887 128)⟩,⟨⟨Z469,Z3953,Z469,Z469⟩,(R u92 (R Z1443 u76 76) 92),(R u37 Z2290 37),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z767 79),Z4050,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1606,(R u79 Z2424 79),Z3329⟩,⟨⟨(R u92 Z1029 92),Z4132,(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37),Z3608⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3825,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u57 Z1248 57),(R (R Z2138 u44 44) u58 58),(R u121 Z2933 121)⟩,⟨⟨(R Z509 u76 76),Z3991,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1504,Z2339,(R u128 Z3199 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4068,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2490 57),Z3437⟩,⟨⟨(R u85 (R Z1075 u69 69) 85),Z4148,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1933 101),Z2776,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3719,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1129,(R u101 Z1985 101),Z2815⟩,⟨⟨(R u79 Z346 79),Z3876,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u92 Z1317 92),(R (R Z2193 u44 44) u59 59),(R u121 Z2980 121)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z4020 u20 20),(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1544,Z2367,(R u128 Z3295 128)⟩,⟨⟨Z924,Z4092,Z924,Z924⟩,(R u36 Z1773 36),Z2613,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),(R u36 Z2028 36),Z2858⟩,⟨⟨(R u65 Z434 65),(R Z3915 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1375 92),Z2252,(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨Z714,Z4037,Z714,Z714⟩,(R u79 Z1582 79),Z2394,(R u128 Z3311 128)⟩,⟨⟨Z969,Z4120,Z969,Z969⟩,(R u36 Z1828 36),(R u36 Z2650 36),Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3789,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1221,(R u57 Z2076 57),(R u128 Z2905 128)⟩,⟨⟨(R u12 Z474 12),(R Z3958 u60 60),(R u12 Z474 12),(R u12 Z474 12)⟩,Z1470,(R u101 Z2307 101),Z3166⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z4055,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,(R u16 Z1620 16),Z2429,Z3336⟩,⟨⟨(R u92 Z1035 92),Z4136,(R u92 Z1035 92),(R u92 Z1035 92)⟩,(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101),Z3615⟩⟩,⟨⟨⟨Z284,Z3829,Z284,Z284⟩,(R u121 Z1271 121),(R (R Z2143 u44 44) u58 58),(R u121 Z2937 121)⟩,⟨⟨(R u12 Z520 12),Z3999,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1513,Z2343,Z3231⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4072,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u36 Z1725 36),Z2554,Z3445⟩,⟨⟨(R u21 Z1080 21),Z4152,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1937 101),Z2792,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),(R u101 Z1995 101),Z2829⟩,⟨⟨Z383,Z3880,Z383,Z383⟩,Z1341,Z2203,(R u121 Z3027 121)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4025 u20 20),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1549,Z2372,(R u128 Z3299 128)⟩,⟨⟨Z929,(R Z4097 u60 60),Z929,Z929⟩,Z1783,(R Z2619 u59 59),Z3540⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,Z2046,Z2866⟩,⟨⟨(R u65 Z443 65),(R Z3943 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1425 92),(R (R Z2273 u76 76) u100 100),(R u57 Z3111 57)⟩,⟨⟨(R Z718 u80 80),Z4042,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u79 Z1591 79),Z2409,Z3317⟩,⟨⟨Z981,Z4124,Z981,Z981⟩,(R (R u36 Z1842 36) u44 44),Z2675,Z3577⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3811,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1226,(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨⟨Z491,(R Z3982 u20 20),Z491,Z491⟩,(R u85 Z1484 85),(R u101 Z2317 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4059,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,(R u128 (R u92 Z1650 92) 128),(R (R Z2456 u44 44) u64 64),Z3341⟩,⟨⟨(R u21 (R Z1059 u5 5) 21),Z4140,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1907 37),Z2753,Z3620⟩⟩,⟨⟨⟨Z290,Z3833,Z290,Z290⟩,Z1282,Z2158,(R u121 Z2941 121)⟩,⟨⟨Z532,Z4007,Z532,Z532⟩,Z1519,Z2349,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z883,(R Z4076 u60 60),Z883,Z883⟩,Z1729,(R Z2567 u58 58),Z3470⟩,⟨⟨(R u21 Z1085 21),(R Z4156 u60 60),(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1941 101),Z2798,Z3680⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
