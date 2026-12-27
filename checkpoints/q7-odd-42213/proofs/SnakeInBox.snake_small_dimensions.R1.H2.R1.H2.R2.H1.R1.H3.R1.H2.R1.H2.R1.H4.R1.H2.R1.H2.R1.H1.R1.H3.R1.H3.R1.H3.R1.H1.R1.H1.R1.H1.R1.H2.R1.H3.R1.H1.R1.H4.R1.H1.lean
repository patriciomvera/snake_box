import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2720959 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 11745419399) (lf 16644923512) (lf 11745419399) (lf 11745419399)) (lf 110514274869385) (lf 1013431976714764448)) (node (node (lf 24740957921293) (lf 86871082516496) (lf 24740957921293) (lf 24740957921293)) (lf 1369121227842879504) (lf 16040714383) (lf 139104127590573)) (node (node (lf 954848892909928580) (lf 10604077086) (lf 954848892909928580) (lf 954848892909928580)) (lf 1548349) (lf 188022327492678) (lf 8389615707)) (node (node (lf 14966579355) (lf 14227767363) (lf 14966579355) (lf 14966579355)) (lf 106115557105825) (lf 123709890863261) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (lf 876603) (lf 745539) (lf 130307766132901)) (node (node (lf 9961593105863934074886) (lf 10469212184) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12953460881) (lf 123709085573265) (lf 16040927409)) (node (node (lf 32437673631771) (lf 1925155) (lf 32437673631771) (lf 32437673631771)) (lf 103916399665309) (lf 1008925627905638600) (lf 14020088513050138345532)) (node (node (lf 53328528777241) (lf 16913031292) (lf 53328528777241) (lf 53328528777241)) (lf 1613893) (lf 53332690001999) (lf 3195187))) (node (node (node (lf 2617368583) (lf 3244399) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 6241755205) (lf 66527500755045)) (node (node (lf 7674638247921714299016) (lf 16643981336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557072917) (lf 5839151123) (lf 679987)) (node (node (lf 51131384569883) (lf 16644374648) (lf 51131384569883) (lf 51131384569883)) (lf 9298010295745849426076) (lf 14967070875) (lf 140204511707358)) (node (node (lf 123708011454609) (lf 14227955796) (lf 123708011454609) (lf 123708011454609)) (lf 125908377247941) (lf 123710025195679) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 40133852209157) (lf 40133852209157)) (lf 7449468943) (lf 6376005711) (lf 1007723)) (node (node (lf 29139004497941) (lf 15771861020) (lf 29139004497941) (lf 29139004497941)) (lf 8120705077) (lf 121510599237843) (lf 16712114357)) (node (node (lf 8117414155484147122316) (lf 139650057355316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115691307167) (lf 51132995575837) (lf 3547567)) (node (node (lf 125905692598437) (lf 15772418144) (lf 125905692598437) (lf 125905692598437)) (lf 98531217821735768159698950) (lf 9371950412022486253726) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 138555109113976) (lf 128104447402149) (lf 128104447402149)) (lf 128107668906181) (lf 6913040483)) (node (node (lf 112709673787525) (lf 9664225296) (lf 112709673787525) (lf 112709673787525)) (lf 106114751783057) (lf 44535523123217) (lf 69826438291503)) (node (node (lf 1302675) (lf 1376291) (lf 1302675) (lf 1302675)) (lf 68723570860061) (lf 14967038151) (lf 17114833147)) (node (node (lf 18144022470681) (lf 15033172035) (lf 18144022470681) (lf 18144022470681)) (lf 869299194305052832) (lf 139103053717661) (lf 3260711))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 1794253) (lf 8707908163813707907236)) (node (node (lf 113810124972175) (lf 12080021528) (lf 113810124972175) (lf 113810124972175)) (lf 3959840787) (lf 15101206733) (lf 15906513073)) (node (node (lf 102815008792731) (lf 12080971828) (lf 102815008792731) (lf 102815008792731)) (lf 106115557138589) (lf 1117015867454554312) (lf 1139548161054703836)) (node (node (lf 35736342700049) (lf 123158724870216) (lf 35736342700049) (lf 35736342700049)) (lf 46734143692805) (lf 53332689936415) (lf 3391797))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (lf 12684992653) (lf 7315496973) (lf 16712016101)) (node (node (lf 1204243) (lf 11275567132) (lf 1204243) (lf 1204243)) (lf 134702322458773) (lf 14698602707) (lf 2007251)) (node (node (lf 85837127663781805736230924) (lf 12080144436) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356146207) (lf 68725987057755) (lf 1148555359906676926)) (node (node (lf 1008911880453079184) (lf 139652204838996) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 7822338331541218279556) (lf 140202833862863) (lf 3178821))) (node (node (node (lf 110510650499207) (lf 3416479) (lf 110510650499207) (lf 110510650499207)) (lf 16040468655) (lf 7449731143) (lf 2056427)) (node (node (lf 46732801155093) (lf 10603487262) (lf 46732801155093) (lf 46732801155093)) (lf 1531963) (lf 119311307415701) (lf 16443547861)) (node (node (lf 34636696870927) (lf 116561118134336) (lf 34636696870927) (lf 34636696870927)) (lf 17114325179) (lf 105181121531399715726917660) (lf 3522833)) (node (node (lf 99517413499013) (lf 15301656676) (lf 99517413499013) (lf 99517413499013)) (lf 927851487757353094) (lf 12986944728738600452128) (lf 3490127)))) (node (node (node (node (lf 1597575) (lf 3277149) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 112711552835717) (lf 117657408552976) (lf 112711552835717) (lf 112711552835717)) (lf 97318390276241) (lf 53331750395921) (lf 17114718415)) (node (node (lf 14429708423) (lf 1597475) (lf 14429708423) (lf 14429708423)) (lf 68723839311901) (lf 136903762043093) (lf 17114816699)) (node (node (lf 18144022437905) (lf 835651) (lf 18144022437905) (lf 18144022437905)) (lf 565315) (lf 9298167940976811344028) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 1925327) (lf 61029942616135)) (node (node (lf 927837191354310790) (lf 13422362648) (lf 927837191354310790) (lf 927837191354310790)) (lf 12148170899) (lf 14027399313) (lf 130857723101360)) (node (node (lf 120409073885339) (lf 13423149128) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472861) (lf 8255168603) (lf 1139544861982818492)) (node (node (lf 88521357631633) (lf 15772221512) (lf 88521357631633) (lf 88521357631633)) (lf 97926090784102505085681668) (lf 69825364451359) (lf 3211577))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 14832738501) (lf 128108474212521)) (node (node (lf 10403094675) (lf 13087506460) (lf 10403094675) (lf 10403094675)) (lf 1098977826827436180) (lf 1744981) (lf 2056371)) (node (node (lf 103914654638229) (lf 117659824472116) (lf 103914654638229) (lf 103914654638229)) (lf 69823216607263) (lf 68725718605853) (lf 3252619)) (node (node (lf 811043) (lf 14362173526) (lf 811043) (lf 811043)) (lf 47834058006599) (lf 122610245099679) (lf 3227975))) (node (node (node (lf 110512261111941) (lf 3359103) (lf 110512261111941) (lf 110512261111941)) (lf 12819226767) (lf 14027448519) (lf 13429720636300764741676)) (node (node (lf 99516339626131) (lf 10603749406) (lf 99516339626131) (lf 99516339626131)) (lf 94905178124558541550665754) (lf 9003002018649834406036) (lf 25233924200)) (node (node (lf 10551960982613844549658) (lf 12885737536) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 17114325151) (lf 123709890977949) (lf 3408153)) (node (node (lf 1026919682631073957) (lf 138553766936676) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 44535120453641) (lf 1585320401323032608) (lf 3375445)))) (node (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (lf 1044931881915957384) (lf 8560262142083443753096) (lf 13134550210374361710628)) (node (node (lf 17043571204103) (lf 15771762704) (lf 17043571204103) (lf 17043571204103)) (lf 11879686289) (lf 123709085573321) (lf 16040960233)) (node (node (lf 2214797333) (lf 15033172003) (lf 2214797333) (lf 2214797333)) (lf 95507501207548606221221916) (lf 123709622493385) (lf 68727732019261)) (node (node (lf 53328528793617) (lf 1597547) (lf 53328528793617) (lf 53328528793617)) (lf 1614019) (lf 1826911) (lf 3326251))) (node (node (node (lf 1105927) (lf 3539303) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 5436448837) (lf 13208364209916567371814)) (node (node (lf 44531361882121) (lf 15301640216) (lf 44531361882121) (lf 44531361882121)) (lf 4094074931) (lf 5839167571) (lf 1007699)) (node (node (lf 981871590655615122) (lf 15302197348) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905906333) (lf 14832853203) (lf 1720444884831944766)) (node (node (lf 123708011454623) (lf 117661971955796) (lf 123708011454623) (lf 123708011454623)) (lf 112713432342661) (lf 105785658228184424664121374) (lf 3178813))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 15906480269) (lf 136904835670185)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (lf 1466535) (lf 1531274456545771540) (lf 1126034062429536434)) (node (node (lf 6936696433977169445004) (lf 12080472116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200686117051) (lf 68725987057741) (lf 3350935)) (node (node (lf 10773132750418740527108) (lf 139652339056726) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 56629748359175) (lf 140202699579551) (lf 3457353))) (node (node (node (lf 900812293645844612) (lf 3506559) (lf 900812293645844612) (lf 900812293645844612)) (lf 1450033) (lf 16040714439) (lf 15906676909)) (node (node (lf 117108525670533) (lf 117658348077086) (lf 117108525670533) (lf 117108525670533)) (lf 16845873339) (lf 1761367) (lf 136905574121688)) (node (node (lf 12819112095) (lf 138551351017536) (lf 12819112095) (lf 12819112095)) (lf 35738356260897) (lf 123709890928845) (lf 3277083)) (node (node (lf 1324083581831888902) (lf 16643981414) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 12101424440460528091144) (lf 123709890961569) (lf 3490133))))) (node (node (node (node (node (lf 155655) (lf 3473751) (lf 155655) (lf 155655)) (node (lf 95668787273862) (lf 16912449643) (lf 95668787273862) (lf 95668787273862)) (lf 114912455614601) (lf 1013431976714698912)) (node (node (lf 42333143965709) (lf 11275468816) (lf 42333143965709) (lf 42333143965709)) (lf 106114751783081) (lf 8781650092566125265038) (lf 9298226494919463764140)) (node (node (lf 954862087519248530) (lf 136350046027806) (lf 954862087519248530) (lf 954862087519248530)) (lf 35738222026805) (lf 188022797295686) (lf 8389615675)) (node (node (lf 14966579343) (lf 14228676692) (lf 14966579343) (lf 14966579343)) (lf 869299194305052832) (lf 139103322218653) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3375461) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 128108474179749)) (node (node (lf 87420906365063) (lf 10603446296) (lf 87420906365063) (lf 87420906365063)) (lf 1466419) (lf 14027448465) (lf 16040730801)) (node (node (lf 50029859676187) (lf 16643981347) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021045) (lf 1117015867454570708) (lf 1711436585126035516)) (node (node (lf 35736342732817) (lf 17047249022) (lf 35736342732817) (lf 35736342732817)) (lf 46734412161093) (lf 69825498701911) (lf 3227955))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (lf 12684992677) (lf 7315497029) (lf 57731273498697)) (node (node (lf 7674638256168252850316) (lf 16912449560) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661720085) (lf 14430150867) (lf 1666398938913718322)) (node (node (lf 51131384602653) (lf 16912810108) (lf 51131384602653) (lf 51131384602653)) (lf 9298023808193998979228) (lf 9224371956933029675162) (lf 140204511707326)) (node (node (lf 864779649745649808) (lf 15772319828) (lf 864779649745649808) (lf 864779649745649808)) (lf 117111747289221) (lf 123710025162959) (lf 3408193))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 40133852274697) (lf 40133852274697)) (lf 91277957943850287122137102) (lf 7449747535) (lf 1941739)) (node (node (lf 46731190542357) (lf 136349911810076) (lf 46731190542357) (lf 46731190542357)) (lf 8120606745) (lf 119311307530389) (lf 16980549861)) (node (node (lf 8117414157133615890572) (lf 12885450816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 140200686117039) (lf 68725718556701) (lf 3383707)) (node (node (lf 99517145063557) (lf 136354475212896) (lf 99517145063557) (lf 99517145063557)) (lf 118211393167559) (lf 1843297) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 139654620758136) (lf 128104984289447) (lf 128104984289447)) (lf 119310502109321) (lf 128658163130562)) (node (node (lf 95118293082253) (lf 13087408144) (lf 95118293082253) (lf 95118293082253)) (lf 12953460911) (lf 53331750412305) (lf 69826438094895)) (node (node (lf 14429708435) (lf 12080021539) (lf 14429708435) (lf 14429708435)) (lf 35738221977645) (lf 999917878962176198) (lf 16980599003)) (node (node (lf 18144022470673) (lf 15033983072) (lf 18144022470673) (lf 18144022470673)) (lf 106115624206496) (lf 139103053652125) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3506533) (lf 10000375941) (lf 10000375941)) (lf 1925295) (lf 1925325) (lf 9003056068993060733092)) (node (node (lf 113811198713999) (lf 12885426200) (lf 113811198713999) (lf 113811198713999)) (lf 11289668610479358230546) (lf 123709085556881) (lf 130857723298000)) (node (node (lf 120407194837147) (lf 12886278208) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472885) (lf 1794139) (lf 1139548161054703804)) (node (node (lf 53328528744465) (lf 125357748158536) (lf 53328528744465) (lf 53328528744465)) (lf 55530236715013) (lf 69825498701855) (lf 3424565))) (node (node (node (lf 11208302727) (lf 3359091) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 14027432133) (lf 15638241481)) (node (node (lf 3422724115) (lf 98966515908636) (lf 3422724115) (lf 3422724115)) (lf 846776247694688404) (lf 14430134419) (lf 2007219)) (node (node (lf 88521223397525) (lf 13087703092) (lf 88521223397525) (lf 88521223397525)) (lf 69823350956079) (lf 53332555816989) (lf 3162371)) (node (node (lf 303139) (lf 123159664394326) (lf 303139) (lf 303139)) (lf 8412634141899923931268) (lf 123710025097375) (lf 3227973))) (node (node (node (lf 110512261111943) (lf 3441021) (lf 110512261111943) (lf 110512261111943)) (lf 12819226791) (lf 7449862223) (lf 1941613)) (node (node (lf 46731190509573) (lf 11275583518) (lf 46731190509573) (lf 46731190509573)) (lf 4228358203) (lf 121510330671253) (lf 16443547829)) (node (node (lf 52231030431771) (lf 117660629778496) (lf 52231030431771) (lf 52231030431771)) (lf 140200551866527) (lf 105181121517887267174711324) (lf 3522835)) (node (node (lf 125906229502117) (lf 15301697636) (lf 125906229502117) (lf 125906229502117)) (lf 963880284776317062) (lf 1585320401457348640) (lf 3178833)))) (node (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (lf 1044931881915957412) (lf 8560226109437932765320) (lf 59930430971973)) (node (node (lf 918828892453732493) (lf 123154966773776) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686313) (lf 53331750363153) (lf 17114718383)) (node (node (lf 1761439) (lf 13422362659) (lf 1761439) (lf 1761439)) (lf 68723570810925) (lf 123709622509769) (lf 9372081034554964132026)) (node (node (lf 35736342749209) (lf 1597542) (lf 35736342749209) (lf 35736342749209)) (lf 581699) (lf 9298167940976811278492) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 1794243) (lf 61029808365639)) (node (node (lf 1187857) (lf 14227767320) (lf 1187857) (lf 1187857)) (lf 1532083) (lf 15101206673) (lf 130857454665904)) (node (node (lf 120407194820755) (lf 14228455508) (lf 120407194820755) (lf 120407194820755)) (lf 103915996946589) (lf 6376087579) (lf 2089087)) (node (node (lf 106113677910173) (lf 136352864600136) (lf 106113677910173) (lf 106113677910173)) (lf 97926681079912863791333380) (lf 69825364418639) (lf 3309881))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 15906480325) (lf 16712016073)) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (lf 9002857884217955877012) (lf 51132995510293) (lf 1859795)) (node (node (lf 121506840682645) (lf 123157382692916) (lf 121506840682645) (lf 121506840682645)) (lf 11732417495893935505438) (lf 53332555767885) (lf 3260675)) (node (node (lf 1351717) (lf 15772336214) (lf 1351717) (lf 1351717)) (lf 56630151028807) (lf 140202699612319) (lf 3375433))) (node (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 14966989007) (lf 13429788191944845393964)) (node (node (lf 117108525670547) (lf 13087522846) (lf 117108525670547) (lf 117108525670547)) (lf 12819341499) (lf 9002984002601856041108) (lf 136905574121688)) (node (node (lf 10551960982613844549646) (lf 12885778496) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 140200551768223) (lf 139103053766869) (lf 3473689)) (node (node (lf 1026915284316102788) (lf 139653278580836) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 44535120437257) (lf 123710025212065) (lf 3391829)))) (node (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (lf 1044931881915941000) (lf 647245) (lf 13134568224772871192612)) (node (node (lf 25840603766799) (lf 136349106503696) (lf 25840603766799) (lf 25840603766799)) (lf 106114751733905) (lf 14027448521) (lf 16040960209)) (node (node (lf 1677893641) (lf 15301640227) (lf 1677893641) (lf 1677893641)) (lf 106115557187765) (lf 136904298930389) (lf 1711436586065690716)) (node (node (lf 53330676293663) (lf 16643981379) (lf 53330676293663) (lf 53330676293663)) (lf 1630403) (lf 53332690034775) (lf 3359023))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (lf 7315365933) (lf 6241787981) (lf 13208337187768711561254)) (node (node (lf 82209907429036952849072140) (lf 835608) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 29140480991253) (lf 6107603027) (lf 1007667)) (node (node (lf 981886983952621714) (lf 1376358) (lf 981886983952621714) (lf 981886983952621714)) (lf 9298023808194401697964) (lf 16846135515) (lf 1720444884026638398)) (node (node (lf 106113677893777) (lf 123159530176596) (lf 106113677893777) (lf 106113677893777)) (lf 125908377215173) (lf 105785658223678075989245982) (lf 3309885))) (node (node (node (lf 13745036271623) (lf 3473785) (lf 13745036271623) (lf 13745036271623)) (lf 4228243495) (lf 8707854109071898083468) (lf 893035)) (node (node (lf 46730922074131) (lf 125354795368476) (lf 46730922074131) (lf 46730922074131)) (lf 1564839) (lf 1531270608053633044) (lf 16980582645)) (node (node (lf 8117288054694580748428) (lf 15772057652) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953575599) (lf 53332555702301) (lf 3416479)) (node (node (lf 10773348923200854310916) (lf 125359358771296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 56630687948871) (lf 140202699514015) (lf 3490121))) (node (node (node (lf 900812294115631238) (lf 3539327) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622097) (lf 13893165199) (lf 16980484301)) (node (node (lf 117110136348821) (lf 123155906297886) (lf 117110136348821) (lf 117110136348821)) (lf 12819325083) (lf 52232641470535) (lf 16712007896)) (node (node (lf 14966595743) (lf 139650862661696) (lf 14966595743) (lf 14966595743)) (lf 11806208975238779502624) (lf 139103322218709) (lf 3326235)) (node (node (lf 11745435815) (lf 16912449638) (lf 11745435815) (lf 11745435815)) (lf 12101532526851584983048) (lf 123709890896033) (lf 3539285))))) (node (node (node (node (node (lf 286727) (lf 3490135) (lf 286727) (lf 286727)) (node (lf 97318121824421) (lf 16913358972) (lf 97318121824421) (lf 97318121824421)) (lf 128106595147913) (lf 1013431976446263456)) (node (node (lf 86321394720901) (lf 98965710602256) (lf 86321394720901) (lf 86321394720901)) (lf 97318524493969) (lf 1712209) (lf 1957999)) (node (node (lf 954862087049461892) (lf 138549069316126) (lf 954862087049461892) (lf 954862087049461892)) (lf 68723839311931) (lf 122610110881991) (lf 8523833435)) (node (node (lf 8191210140627843104910) (lf 14362001475) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115624304816) (lf 139103053717709) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 1695949) (lf 9003074085041039229124)) (node (node (lf 113809185431687) (lf 286744) (lf 113809185431687) (lf 113809185431687)) (lf 3959857203) (lf 123709085556937) (lf 15906709713)) (node (node (lf 10404369013426366930962) (lf 16912449571) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100906021021) (lf 1117012018962530504) (lf 139105067180253)) (node (node (lf 53328528777233) (lf 116561655005256) (lf 53328528777233) (lf 53328528777233)) (lf 55530505183301) (lf 53332690001951) (lf 3277107))) (node (node (node (lf 4765048839) (lf 3309935) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 5167947789) (lf 66527500755017)) (node (node (lf 7674638256168252850312) (lf 17046683672) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363464594523139899412) (lf 14698586323) (lf 2056437)) (node (node (lf 85837127537679366701088780) (lf 17047027838) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1564735) (lf 1810525) (lf 140204511576254)) (node (node (lf 1008894837821505680) (lf 136353669906516) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 125908377182341) (lf 140202833862871) (lf 3522881))) (node (node (node (lf 9740205138888510980100) (lf 3375485) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702695) (lf 5436465167) (lf 1958123)) (node (node (lf 29138736029701) (lf 138548935098396) (lf 29138736029701) (lf 29138736029701)) (lf 8120705049) (lf 121510330785941) (lf 16980549845)) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (lf 140200686117023) (lf 68725718491165) (lf 3178761)) (node (node (lf 125906229469349) (lf 138553498501216) (lf 125906229469349) (lf 125906229469349)) (lf 113812943986823) (lf 53332690051153) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 139654889193596) (lf 97318121808009) (lf 97318121808009)) (lf 119311039013001) (lf 1876069)) (node (node (lf 112710479126669) (lf 109960827043856) (lf 112710479126669) (lf 112710479126669)) (lf 11879702673) (lf 53331750395977) (lf 13503516619794991923246)) (node (node (lf 1761427) (lf 12885426211) (lf 1761427) (lf 1761427)) (lf 68723839311925) (lf 123709622509781) (lf 16980598971)) (node (node (lf 35736342749213) (lf 15301640259) (lf 35736342749213) (lf 35736342749213)) (lf 106115489988768) (lf 9298167940976811344076) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (lf 128655344124076) (lf 1695939) (lf 9003074083391570215076)) (node (node (lf 113811198828687) (lf 548888) (lf 113811198828687) (lf 113811198828687)) (lf 1482931) (lf 14027432081) (lf 130857723297968)) (node (node (lf 102814874558611) (lf 1376323) (lf 102814874558611) (lf 102814874558611)) (lf 106115557073053) (lf 6376104027) (lf 1139548161054572732)) (node (node (lf 53330676293657) (lf 13422608456) (lf 53330676293657) (lf 53330676293657)) (lf 55531042086981) (lf 69825364451415) (lf 3506485))) (node (node (node (lf 13355786375) (lf 3391859) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 14832771277) (lf 15638241449)) (node (node (lf 10109185075051814354963) (lf 105563585773596) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 1098981675319574692) (lf 14698569875) (lf 2056419)) (node (node (lf 103914654638235) (lf 109963242962996) (lf 103914654638235) (lf 103914654638235)) (lf 69823350956063) (lf 68725718605909) (lf 3187075)) (node (node (lf 319523) (lf 125358687682646) (lf 319523) (lf 319523)) (lf 8412670172895966150788) (lf 140202833862815) (lf 3342661))) (node (node (node (lf 92918464454789) (lf 3506557) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 7449731087) (lf 68726792429645)) (node (node (lf 46732801187861) (lf 98966650126366) (lf 46732801187861) (lf 46732801187861)) (lf 4094124083) (lf 9003002018649834406084) (lf 16443416757)) (node (node (lf 10551816850933027127310) (lf 123158187999296) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 12819226783) (lf 123709890978005) (lf 3227925)) (node (node (lf 125906229436549) (lf 15772450916) (lf 125906229436549) (lf 125906229436549)) (lf 963883583311200390) (lf 12986944728738600452128) (lf 3211601)))) (node (node (node (node (lf 106662426886276) (lf 3318163) (lf 106662426886276) (lf 106662426886276)) (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 13134568226422340206660)) (node (node (lf 918828892453707908) (lf 125353990062096) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766673) (lf 12396576851988690042896) (lf 16040714415)) (node (node (lf 1761415) (lf 14227767331) (lf 1761415) (lf 1761415)) (lf 68723570810909) (lf 136904298930391) (lf 2072701)) (node (node (lf 53328528793625) (lf 876611) (lf 53328528793625) (lf 53328528793625)) (lf 680003) (lf 9298154428528259072156) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (lf 4094009381) (lf 1053962173398220994) (lf 61029808365607)) (node (node (lf 44531361898505) (lf 14362001432) (lf 44531361898505) (lf 44531361898505)) (lf 1466515) (lf 8265082710607389065360) (lf 129757943038128)) (node (node (lf 120409073901723) (lf 14362673238) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 104576584825608357357961242) (lf 1720444884832075870)) (node (node (lf 123705863954589) (lf 138551887888456) (lf 123705863954589) (lf 123705863954589)) (lf 117111747322053) (lf 69825364418591) (lf 3326265))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 13758931085) (lf 16712016041)) (node (node (lf 1269907) (lf 116558702215196) (lf 1269907) (lf 1269907)) (lf 1098981675319459988) (lf 1531274456545771588) (lf 1859763)) (node (node (lf 121506840682637) (lf 125356405981236) (lf 121506840682637) (lf 121506840682637)) (lf 12953575611) (lf 68725987057749) (lf 3293443)) (node (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (lf 56630687899719) (lf 140202699579599) (lf 3408201))) (node (node (node (lf 756683911430455428) (lf 3408255) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040452239) (lf 16040730831) (lf 16980484325)) (node (node (lf 117110136283283) (lf 109961766567966) (lf 117110136283283) (lf 117110136283283)) (lf 12685107379) (lf 9003002017000365523092) (lf 16712106216)) (node (node (lf 10805829787) (lf 15772155968) (lf 10805829787) (lf 10805829787)) (lf 9371810785588751483038) (lf 121510733455517) (lf 3490073)) (node (node (lf 1026919682631049348) (lf 876646) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 57729796874249) (lf 123710025179297) (lf 3424597)))) (node (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (lf 483375) (lf 745549) (lf 13134568226422339960868)) (node (node (lf 43432789811215) (lf 138548129792016) (lf 43432789811215) (lf 43432789811215)) (lf 12953460905) (lf 114912858284177) (lf 16040960177)) (node (node (lf 1261025489527668744) (lf 835619) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106115557187741) (lf 136903762026697) (lf 1711436586065690684)) (node (node (lf 18143888220177) (lf 16644595832) (lf 18143888220177) (lf 18143888220177)) (lf 1728707) (lf 69825498701915) (lf 3211569))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (lf 11879686309) (lf 7315529805) (lf 13208364209366475784230)) (node (node (lf 6493974569610265067656) (lf 876568) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074917) (lf 5704933395) (lf 811091)) (node (node (lf 1286173) (lf 1376363) (lf 1286173) (lf 1286173)) (lf 9298023808194401697948) (lf 14832853147) (lf 14093884496544365527102)) (node (node (lf 123705863938193) (lf 125358553464916) (lf 123705863938193) (lf 123705863938193)) (lf 117111478853765) (lf 123710025195735) (lf 3211583))) (node (node (node (lf 40133852209159) (lf 3506553) (lf 40133852209159) (lf 40133852209159)) (lf 7449468967) (lf 1695823) (lf 909419)) (node (node (lf 46731190509587) (lf 10469818396) (lf 46731190509587) (lf 46731190509587)) (lf 12752142502) (lf 12544200348022960848916) (lf 16712114405)) (node (node (lf 8117414157133615939732) (lf 136351522422836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953575583) (lf 68725987057693) (lf 3449251)) (node (node (lf 99517413531813) (lf 15033221216) (lf 99517413531813) (lf 99517413531813)) (lf 56630687883271) (lf 8265145767599913156766) (lf 3162443))) (node (node (node (lf 900812294115631236) (lf 9663873040) (lf 900812294115631236) (lf 900812294115631236)) (lf 35737416605713) (lf 16040845519) (lf 16980484269)) (node (node (lf 117110136283269) (lf 125354929586206) (lf 117110136283269) (lf 117110136283269)) (lf 16845889723) (lf 1540282755446358086) (lf 2056315)) (node (node (lf 10671579279) (lf 13422362691) (lf 10671579279) (lf 10671579279)) (lf 106115691421857) (lf 123709890928797) (lf 3391773)) (node (node (lf 96218610196615) (lf 17046683750) (lf 96218610196615) (lf 96218610196615)) (lf 12101532530700077023240) (lf 1013431976714764496) (lf 3359063))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539287) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 92919941079177) (lf 17046683755) (lf 92919941079177) (lf 92919941079177)) (lf 114912455598217) (lf 1013430876934635680)) (node (node (lf 95117487743109) (lf 105562780467216) (lf 95117487743109) (lf 95117487743109)) (lf 11879702697) (lf 53331750412361) (lf 69826438291535)) (node (node (lf 954862087519248516) (lf 139648580960286) (lf 954862087519248516) (lf 954862087519248516)) (lf 68723570860085) (lf 14967054551) (lf 8523833403)) (node (node (lf 1318945) (lf 14362894422) (lf 1318945) (lf 1318945)) (lf 106115624304800) (lf 121510330736797) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 1679555) (lf 9003074085041039229092)) (node (node (lf 96217938927759) (lf 1376280) (lf 96217938927759) (lf 96217938927759)) (lf 3557187603) (lf 14027432137) (lf 15906709681)) (node (node (lf 87421711769747) (lf 17046683683) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138605) (lf 1117015867454570696) (lf 139104127525053)) (node (node (lf 53330676293661) (lf 117661166649416) (lf 53330676293661) (lf 53330676293661)) (lf 55531042054213) (lf 69825498701903) (lf 3309875))) (node (node (node (lf 9597689991) (lf 3342703) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 7315628109) (lf 66527500738633)) (node (node (lf 7674638256168252833928) (lf 86871887822876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996881045) (lf 14295916691) (lf 2007267)) (node (node (lf 85837127663781805736280084) (lf 105565196386356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956091) (lf 53332555817045) (lf 140203706269886)) (node (node (lf 1008911880453079196) (lf 138552693194836) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 8412670172896167502018) (lf 123710025162911) (lf 3547567))) (node (node (node (lf 92918464454791) (lf 3391869) (lf 92918464454791) (lf 92918464454791)) (lf 12819243183) (lf 6375989319) (lf 1925347)) (node (node (lf 46730922074117) (lf 139648446742556) (lf 46730922074117) (lf 46730922074117)) (lf 171531867521076) (lf 121510599237781) (lf 16980549813)) (node (node (lf 34636831121435) (lf 109964048269376) (lf 34636831121435) (lf 34636831121435)) (lf 12819325087) (lf 105180088500219139439820828) (lf 3326223)) (node (node (lf 125905424130181) (lf 139653010145376) (lf 125905424130181) (lf 125905424130181)) (lf 118210990497927) (lf 1585320401457348688) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (lf 128104984289445) (lf 8560262142083443769540) (lf 59930162520133)) (node (node (lf 95118293049477) (lf 116557896908816) (lf 95118293049477) (lf 95118293049477)) (lf 106114751766697) (lf 44535388905489) (lf 13503584176538449985582)) (node (node (lf 1302663) (lf 548899) (lf 1302663) (lf 1302663)) (lf 68723839311917) (lf 119311441764553) (lf 17114816731)) (node (node (lf 53328528793629) (lf 15302418532) (lf 53328528793629) (lf 53328528793629)) (lf 1597507) (lf 8265136760400524181660) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 1794255) (lf 9003074085041038983332)) (node (node (lf 927828394321764486) (lf 1597464) (lf 927828394321764486) (lf 927828394321764486)) (lf 12550840499) (lf 15101206729) (lf 1071986469257216176)) (node (node (lf 120407060603027) (lf 1597608) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472877) (lf 6241869851) (lf 1139548160517701820)) (node (node (lf 53330676293649) (lf 13422649416) (lf 53330676293649) (lf 53330676293649)) (lf 55531042021381) (lf 52232909938719) (lf 3522869))) (node (node (node (lf 1171591) (lf 3506547) (lf 1171591) (lf 1171591)) (lf 8707709976289488437388) (lf 15906513101) (lf 136904835899561)) (node (node (lf 1220755) (lf 10469531676) (lf 1220755) (lf 1220755)) (lf 1098981675319574676) (lf 8043744303020015894674) (lf 2056403)) (node (node (lf 121506840682651) (lf 116560312827956) (lf 121506840682651) (lf 121506840682651)) (lf 69823216705567) (lf 51133398294557) (lf 3227907)) (node (node (lf 417827) (lf 14362132566) (lf 417827) (lf 417827)) (lf 1630279) (lf 140202699612375) (lf 3162439))) (node (node (node (lf 110510650499205) (lf 3539325) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 100949364644900102929432590) (lf 68726792429613)) (node (node (lf 83418980840616371454885892) (lf 105563719991326) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228341811) (lf 8117540287063797563540) (lf 2039929)) (node (node (lf 10551960966121102983182) (lf 125357211287616) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 17114325167) (lf 139103322218715) (lf 3375385)) (node (node (lf 810742502202318980) (lf 136354743648356) (lf 810742502202318980) (lf 810742502202318980)) (lf 1646665) (lf 1585320401457250336) (lf 3293521)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (lf 1044928033423917192) (lf 8560262142083443769480) (lf 13134568226422340206628)) (node (node (lf 1171471) (lf 9664512016) (lf 1171471) (lf 1171471)) (lf 12953460909) (lf 12396644407632502292496) (lf 1144045712696787118)) (node (node (lf 117658348568710) (lf 14362001443) (lf 117658348568710) (lf 117658348568710)) (lf 68723570745373) (lf 136903762043081) (lf 68727732019293)) (node (node (lf 35736342749201) (lf 1925187) (lf 35736342749201) (lf 35736342749201)) (lf 811075) (lf 9298167940976408625308) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3506535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3020201997) (lf 1679437) (lf 13208364209916567371846)) (node (node (lf 26939175837705) (lf 15033171992) (lf 26939175837705) (lf 26939175837705)) (lf 1482805) (lf 1728595) (lf 1007715)) (node (node (lf 837756402579759250) (lf 15033761888) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971869) (lf 14967087323) (lf 1720444884832075838)) (node (node (lf 106113677910161) (lf 139651399532616) (lf 106113677910161) (lf 106113677910161)) (lf 125907840344261) (lf 69825364353055) (lf 3522875))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (lf 3288719375) (lf 15906611405) (lf 15638012073)) (node (node (lf 1728659) (lf 117658213859356) (lf 1728659) (lf 1728659)) (lf 1564851) (lf 12544200348022960848916) (lf 1728691)) (node (node (lf 121508719763613) (lf 12080431156) (lf 121508719763613) (lf 121508719763613)) (lf 106115691405471) (lf 53332555767837) (lf 3326211)) (node (node (lf 55528894275589) (lf 138552827412566) (lf 55528894275589) (lf 55528894275589)) (lf 47833655336967) (lf 122609976598687) (lf 3424585))) (node (node (node (lf 900799099506311300) (lf 3441023) (lf 900799099506311300) (lf 900799099506311300)) (lf 8781505959783715618958) (lf 14966972615) (lf 15906676941)) (node (node (lf 99516339626117) (lf 116558836432926) (lf 99516339626117) (lf 99516339626117)) (lf 12685107355) (lf 9003002018649834291348) (lf 16712106200)) (node (node (lf 122606352326811) (lf 136352327729216) (lf 122606352326811) (lf 122606352326811)) (lf 1581121) (lf 139103053766813) (lf 3522841)) (node (node (lf 1368103) (lf 1925222) (lf 1368103) (lf 1368103)) (lf 12101532530700077023300) (lf 123709890961617) (lf 3473749)))) (node (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (lf 876591) (lf 745551) (lf 130307497681061)) (node (node (lf 43433863536647) (lf 139647641436176) (lf 43433863536647) (lf 43433863536647)) (lf 11879653521) (lf 15101206735) (lf 16040927441)) (node (node (lf 17044376608787) (lf 876579) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472891) (lf 136904298930377) (lf 1711436586065559612)) (node (node (lf 35736342732825) (lf 16912449603) (lf 35736342732825) (lf 35736342732825)) (lf 1859779) (lf 53332690034719) (lf 3326257))) (node (node (node (lf 4764803079) (lf 3211631) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 5436448781) (lf 1908841)) (node (node (lf 7674566190327676371080) (lf 1925144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074901) (lf 6107619411) (lf 811059)) (node (node (lf 33537319477275) (lf 1925288) (lf 33537319477275) (lf 33537319477275)) (lf 9298023808194401632412) (lf 14967070931) (lf 140204578693311)) (node (node (lf 123708011454621) (lf 14227914836) (lf 123708011454621) (lf 123708011454621)) (lf 125907571875973) (lf 140202833862875) (lf 3309887))) (node (node (node (lf 13745036271621) (lf 3539321) (lf 13745036271621) (lf 13745036271621)) (lf 7449600047) (lf 5436465223) (lf 876643)) (node (node (lf 15944596496389) (lf 10469859356) (lf 15944596496389) (lf 15944596496389)) (lf 4362510361) (lf 1531274456545656852) (lf 16712114389)) (node (node (lf 8117414157133615939724) (lf 138550545711156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 17114341567) (lf 68725718556749) (lf 3514795)) (node (node (lf 95119098552453) (lf 15033262176) (lf 95119098552453) (lf 95119098552453)) (lf 98530627489893313900199942) (lf 9371954918371161129118) (lf 3195211))) (node (node (node (lf 1155085) (lf 85771570872336) (lf 1155085) (lf 1155085)) (lf 1369129474381430828) (lf 14966972559) (lf 15906480301)) (node (node (lf 810733704834072708) (lf 10604036126) (lf 810733704834072708) (lf 810733704834072708)) (lf 9224227824150620029082) (lf 188022797295698) (lf 8523849851)) (node (node (lf 12819095707) (lf 13423370312) (lf 12819095707) (lf 12819095707)) (lf 106115691323553) (lf 139103322218701) (lf 3522845)) (node (node (lf 11342766215) (lf 16643981419) (lf 11342766215) (lf 11342766215)) (lf 12101532530700077006856) (lf 8302034753247350751392) (lf 3408215))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb52507c3d509f9 0xccc165c2cb0d96 0xb2a0f4c0f703d2 0x1ce2508c0f703c6) (w 0x12e427f4a138dfe 0x90c1228158942b 0x1c6c35c84d4942f 0xd641b1822c9433)) (q (w 0x286e35c873886b3 0x1cba50ec8691049 0x140a397c7310d8a 0x175428547318b4a) (w 0x288643987fc943f 0x21a44334a238fa6 0x1c6c513c819144b 0x19b42ac8a298bd6))) (q (q (w 0x18a4363862e9457 0x25405280c08c53 0x1b3c3a04095886a 0x19d401983ca814b) (w 0x1c2c39484ed09e2 0x4da317c4c50dca 0x4ea0a5c14b01a2 0x28b60ad816305ee)) (q (w 0x13fa517ca210edd 0x1b242774a318d82 0x1c2439444ef89ee 0x12e426c44f78dca) (w 0x28d643988709467 0x1c7c39c8a3790ca 0x28ee37f85b51473 0x28f607e83bd09e5)))) (q (q (q (w 0x28223c4c8430f11 0x241251fc6e10dce 0x29064f289790372 0xd5e1ab83610459) (w 0x253a1b0c6090c6d 0x290e4ae894d0a3a 0x25dc4b3851d12d1 0x22c428e88b2948b)) (q (w 0x147c45b4a479182 0x1df2524c8c11162 0x21cc429477d90d2 0x1c243964a4b90e2) (w 0x1ff443987f0949b 0x12e427e84d7149f 0x240c0dc897689af 0x212c3614a5193c6))) (q (q (w 0x218c3ef484b8ec6 0x29563738a4c94a7 0x21cc40b4a578656 0x17bc52dc87114b3) (w 0x1c2419a872c94bb 0x298635e84fc94bf 0x298e41a88491005 0x1862532c6590df5)) (q (w 0x21a43f94a678d7a 0x1ff2535c81914d3 0x20642f84a5994b2 0x13f2536c7f30eb6) (w 0x21c439d4a6f94b2 0x2072438c8170ec6 0x1bfc39a481d903e 0x29ce36d86f694e3))))) (q (q (q (q (w 0x1cd23fac8590fe9 0x297439c4a758d72 0x29e61da84ec94ef 0x276a53dc7090e55) (w 0x194c37d4a7d8c82 0x2a060ee822c94ff 0x13ba541c28f0459 0xa741c64a85876a)) (q (w 0x1b8436d895e950f 0x2a2e33a872e9513 0x2a3636586d10e55 0x2a3e36d86e51389) (w 0x2a4637386e5129d 0x108c3cb88150fc9 0x1a4c1164a938446 0x1b844a64a958cca))) (q (q (w 0xac41674a979366 0xe1254dc0f51533 0xf9c00a4a9d853a 0x2a860ee82ca953f) (w 0x2a8e373832b0e59 0x1e6611187590f31 0x1cb2552c4c309e1 0x8b2553c3370dce)) (q (w 0x1c341164aa98cfa 0x2ab615682ce9557 0x2abe20a844b082d 0x1ea2558c23d0459) (w 0x267400a47a990d2 0x162c33d872e933b 0x20a442487f68b17 0x2ad630c84db1567)))) (q (q (q (w 0xed42c380f309dd 0x2ae619b82ce956f 0x8b255dc0fb0dca 0x29b426f4abd86d2) (w 0x2b0640f87f8957f 0x2a7a561c5551185 0xa7410d4a9f8736 0x2b1e42c8856958b)) (q (w 0x20ba564ca6910a9 0x2b2e411882f90e6 0x1aaa566c7050e71 0x1c2c2a14acf8cea) (w 0x2b4e2bf85fc95a3 0x1a5a3cbc7970445 0x1b2c3944ad588f2 0x1334097854295af))) (q (q (w 0x133656486f0825f 0x2b6614781dd0435 0x1ad256dc29d0715 0x2b7e33e8add8526) (w 0x52570c6c50e89 0x15740a448f391e6 0x86c12386ac95c7 0x1b9c55c4ae58cae)) (q (w 0xa7410c4ab9855a 0x21644354ae78cae 0x2bae2ae871e95d3 0x1c72576c5871509) (w 0xeec3154aef946e 0x1b7c28e86f895e3 0x2bd60cd88a295e7 0x1a342118a53107d)))))) (q (q (q (q (q (w 0x2be642c880095ef 0x21643eb4afb90ee 0xff457ec81b0faf 0x1c243a04aff8bde) (w 0x2c0e428874e9603 0x8b2582c0070f26 0x1f82583c323066a 0x2c0e21180071606)) (q (w 0x2c263ad88670e3d 0x17c4585ca270e3d 0x2a0654082d0961b 0xb42587c8510fc1) (w 0x168c27e4b11855a 0x1fcc43487d49627 0x2c5e036821a962b 0x2c6609585770a85))) (q (q (w 0xc9619283390459 0x29da58dca5b0e71 0x1d5a53bc34d0b56 0x1af430a47578eb2) (w 0x1d6c3f9882509aa 0x209651088648eb3 0x2a62402c81f1009 0x3c455c4a9981e2)) (q (w 0x2c7e07b8ab8963b 0x17ac38f83791425 0x1d7440b886510ee 0x13f43fe88010ec6) (w 0xde62aa86ff0972 0x1b62400c6ff0e35 0x3b426c4b218e16 0x1b8437a4b238aae)))) (q (q (q (w 0x2c9e37f871e964b 0x17aa594c355070d 0xe9c4b34a6f94de 0x2c2c2f54b2b92de) (w 0x1acc12086aa9617 0x2cbe52c85ea965b 0x2cc636f85110de5 0x2cb63558b2d0d05)) (q (w 0x24c2599c7110459 0x207c3ed4b358a3a 0x1dde3b087768fb7 0xe341c5832d06ad) (w 0xe9c26a4b378366 0x2cee07188ca9673 0x21aa59ec4850be1 0x1ae426c4b3f8fea))) (q (q (w 0x21ac3fc8b418e3e 0x1eac3d6875d0ebe 0x1d443a780068ebb 0x9ac13283848e9f) (w 0x1d7e24286aa8ea3 0x1ab4359844f0d05 0x1eb624286b28f57 0x25523fcc3010e3d)) (q (w 0x1aba5a1c94d074e 0x110c38d4b458cd6 0x2d2606c84de968f 0x1cda5a5c2ad0599) (w 0x4a40af4b4d868a 0x1d863b087ae969f 0x88a3d7c29b018d 0x19ac38d4b05960a))))) (q (q (q (q (w 0x2d4e0f58b4a96a3 0x18aa5aacafd0be1 0xb7c4b34b578742 0x1e4e3c9822296b3) (w 0x1c6c5adcb3f09b1 0x136435c871a96bb 0x18525afc7f110ca 0x1f842114b618d6e)) (q (w 0x2d8e18d822c8fc3 0x8b25b2c3291559 0x23345b3c3330642 0xbe45404b6992ea) (w 0x1c7a540c6690da2 0x219c26a8b6b8d72 0xfda433c75b0fe6 0x150a57ec5f115fa))) (q (q (w 0x2db638785d30256 0x234a5b7ca1d0fa9 0xc41674b7181c6 0x2dd612182ce96e7) (w 0x1f625bbc6db0de9 0x1dce3b987d99092 0x137a59dc0e91675 0x189a3adc75b0fe6)) (q (w 0x6844664b798d02 0x1aec39c4b7b835a 0x2dfe534877096fb 0x1a5c0c55309a9) (w 0xe0a3a5c74d0e96 0x155c2f5474d86ba 0x2e160d085ea9707 0xde25c3c35f0e85)))) (q (q (q (w 0x19a459943798b46 0x2e265bf84d89667 0x14025c5c1b70705 0x1d8e3f887630ffa) (w 0xacc17f4b8d89b2 0x168c5978b12971f 0x2e4638487429627 0x17ba5c9c3c50c55)) (q (w 0x13ba5cac50314b2 0x168c4a24b97878a 0xad436c4b99926a 0x155c4644b9b898e) (w 0x155c5368b22973b 0x63c5854a6d8972 0x294c4094b9f862a 0x23ba2ddc5bb0846))) (q (q (w 0x1b8437c4a5386e2 0x2d8e1938b629743 0xd0a5d1c243067d 0x13ca19ec33d044e) (w 0x21cc41143438986 0x16d41a68738974b 0x2ea659f871e974f 0x113c3564bab9466)) (q (w 0x16d42814bad8d66 0x1af431b4baf87aa 0xa245b14bb18a02 0x28ca5d9c38b070e) (w 0x2ede0718bb58ac6 0x4025dcc6e10ded 0xa541ac4bbb819e 0x1bda5dec387071a))))))) (q (q (q (q (q (q (w 0x28bc08e4bbf8a2a 0x29c0624a2f975e 0x2f0e2b184d89783 0x2f1609081231525) (w 0x1bda5e3cb7f0239 0x2f2e36f8bc98a36 0xdd6112822706e9 0x2f360058009022d)) (q (w 0xffa5e7c6cb05b9 0x2ba44134b15962a 0x5825e9c71d17a3 0x89c048813b065a) (w 0x5860df83408123 0xab45b9cb731695 0xe9c53384da97ab 0x2f66086899c97af))) (q (q (w 0x2f6e1af85c50e89 0x2f7650a8a4f09b1 0x2f7e1958a0516c5 0x158c43987f109b1) (w 0x12e450a8b3b0ffa 0x2f8646586df129e 0x2f8e18e832d0459 0x4725f2c5cd0e89)) (q (w 0x2e2408e4be78eee 0x2fa659584da9713 0x158c5adcb5b0e3d 0x38c5f6c6ff17d7) (w 0xabc0f982cc97df 0x6fc1c64bf1844e 0x1dce3b9811c97e7 0x21a44184bf587fa)))) (q (q (q (w 0x16562ca85fc97ef 0x2d2c06780311339 0xfea5fcc2ad059e 0x1a245494b6f96de) (w 0x288c1fd4bfb8d0e 0x2ff60fb86389447 0x2e3625c83d51719 0x2f8a5ffc28b0715)) (q (w 0x30061c5838d06b6 0xa2c1168be31651 0x1c82594cc01052e 0x300e26e8b3f967e) (w 0x1852413c859104d 0x48c0a34c059566 0xe3414b8356980f 0x212441a4c09870e))) (q (q (w 0x1fce5fb87f2906b 0x18125fbc5c70c09 0xe2a605c49f0b86 0x1a861af87430d42) (w 0x2c12606c09b1789 0x48408f80990136 0x26e0c5817102e6 0x3002582c3451425)) (q (w 0x20a2607c22d052a 0x151427748299092 0xb3c1798ba29093 0x9941c54ba385a2) (w 0xe3414a83569823 0x29c13b4c13870e 0x2d8c14a838c982b 0x7045d9836306b2))))) (q (q (q (q (w 0x305e36882ce9767 0xd541ad82970459 0x215a60cc387071a 0x2ba638f885795d2) (w 0x307637f8c1b8de2 0x9943a385f50715 0x307e1ad82dd04de 0x140c610ca2110a5)) (q (w 0x3072611c3d50de2 0x292c3784c258ac6 0x1bc461084fe9497 0x8b2613c4b91843) (w 0x4a417f4c2986aa 0x30b61d084109857 0xb72617cafb1429 0x292c5094c3186be))) (q (q (w 0x9401382ca9867 0x1bc456484d8986b 0x30de33a872a9593 0x1ff261cc5b51865) (w 0xe9c2808619174a 0x2ac23fec60907aa 0xb541578ab184ce 0xb3216ac38d059e)) (q (w 0xb425d2c6c70daa 0x1aca61dc6c70daa 0x1a61ec64b095e 0x2045e247578eae) (w 0x30fe0c581470292 0x2d8a42bc8570de1 0x304416e4c418516 0x1b145c34c1186b6)))) (q (q (q (w 0xe2c1ad8b62970f 0x20c431c4c43871a 0xb743498202988b 0xd3451d4c478e86) (w 0x2af61b78abc9893 0xcfa625c5630e3d 0x7b41684c4d8452 0x9bc16e4c4f8dd6)) (q (w 0xdbc629c74318a3 0x182431c4c558e12 0x31662668bc298af 0x2dd41684c5b8972) (w 0x317642a86f096eb 0x3122616cc2d1365 0x1f1262fc3110ac6 0x21ec1bd87c58f8e))) (q (q (w 0x318e1a6837a98c3 0x31a632c34505b9 0x182431d4c678966 0x13fa635c3d518d3) (w 0x2bee2da8ba715f6 0x31545834c6d8dfe 0xeec0f94c6f855a 0x31ce16884f318e3)) (q (w 0x2fba5e3cbc709bd 0xd5c1c54c758972 0x14c16e4c778372 0x20ce42c883298f3) (w 0x8b242cc57b09e1 0x2f0a63dc32f063e 0x8a41a04c7d81da 0x1b443a14c7f844a)))))) (q (q (q (q (q (w 0x2f7625c8bdc9903 0x13f4641c3d513f1 0x1bfc6308ba6990b 0x1f1c3c04c61869a) (w 0x2bbe5778a128f03 0x2e9a643c51f14fd 0x1a4c5994c898dfe 0x1f2a645c7470e8a)) (q (w 0x1f2e1d98423161e 0x2c3e6218c411831 0x310619382970719 0x1d12621c6cd0c59) (w 0x3236599822d06d6 0xb5436886630e55 0xb561958387059e 0x323e4da83a713e1))) (q (q (w 0x1c4a648c5b51425 0x199434b47138cd2 0xfb61cd83ec8d2f 0x182a1f4c39b07d1) (w 0xe641e3460b873e 0x133e1ce84ce878f 0xf221e6c3990799 0xe641e543c98732)) (q (w 0xfae1cd83ea8797 0x2b52341c6630d05 0x1b845a54ad58cca 0x2c463708b109927) (w 0x19c2339c65b0ce5 0x7340fc46718cb6 0xaae0e782aa83f3 0xf7a1d9c3910765)))) (q (q (q (w 0xe4c1f043df8726 0x7660e581d887c3 0xec2347c65d0d1d 0x197434643b18722) (w 0x76e0e581da8d1b 0x2bc252fc6e714bd 0x1b8c5bc4af18dd2 0x2e4e3748b9296f3)) (q (w 0x2b92635c64318d5 0x1b145404ae58526 0x304e0db8c129503 0x2e7a317c4330c5d) (w 0x10a40484b9f8aba 0x2fee32e8bfa8123 0x303a5f0c6e117c1 0x4404a4c0f8376))) (q (q (w 0x1d563aa8006812b 0x332003c753000d 0x1e3c11140cd8ed6 0x1dae3c882228ea7) (w 0x98a111c7950445 0x1e8c15542638f36 0x1e463d282aa8f1f 0xaaa3cac7a10555)) (q (w 0x1edc17842ab8f4e 0x1e6e3ee842285e3 0x108a3d0c7df0845 0x1f9421147a38fc6) (w 0x108e3f384228f4b 0x14d2237c7e908dd 0x202c29a47a79012 0x14d640685348f6f))))) (q (q (q (q (w 0x1b0a3eec84d0d85 0x21cc13146c3909e 0x1e9e43987a684c7 0x1f723dbc8690f6d) (w 0x207c3ba47dd90d2 0x11be40f846e8eeb 0x1da23bfc7c70efd 0x1f1c06647698f8e)) (q (w 0xbc63e382f0819b 0x1d4a3e3c8610f9d 0x21843cd475390c2 0x1dae431876a8f37) (w 0x1e823cac8630f29 0x21443b647a190c6 0x1e1642887848edb 0x1e3a3e7c8510fa1))) (q (q (w 0x210c003478f90a2 0x88e4218222800f 0x1fba3d1c8430f45 0x20543aa47d1902a) (w 0x1e9640a87a48eab 0x1dea3b3c7c10ecd 0x1f043c6477b8f82 0x1e7e3e0879e8f1b)) (q (w 0x523dac7c10f69 0xe7400a442d885a 0xe661cc8014873b 0x523e0c9110029) (w 0xe3c00a47df9332 0xe6e1cd8014871f 0x521cfc39f0029 0x10cc00a4427884e)))) (q (q (q (w 0x1f8e49780148867 0x523f2c98f0029 0x260c00a47e792fe 0x1fbe4b280148fd3) (w 0x52404c9a10029 0x261c00a480b9346 0x20564c98014901b 0x5240fc8af0029)) (q (w 0x252c00a48439316 0x213e4458014909b 0x10d200ac8d10029 0x3421a40138026) (w 0x460088434801b 0x18ba21ac6e117a9 0x66c53b462f8852 0x246005809090a3))) (q (q (w 0x2a22430c6451845 0x2404a486397c2 0x1ff632187fc812b 0x13bc26383bd0739) (w 0x21a6372857b09e2 0x12bc32583bb0831 0x2dd401381f290e7 0x4c4ce488b85a2)) (q (w 0x22be500800d0022 0x192c25783bf0831 0x24465d182dc91a3 0xb3a497c24b0e59) (w 0x1b443888b75067e 0x12bc32b8416867f 0x8cc2218a929297 0x259630b86190cb6)))))))) (q (q (q (q (q (q (q (w 0x25fe4a683d512ad 0x260e4f983a7136d 0xab44c3c1e305a1 0x26b24c7c6e71317) (w 0x26924c9c6470c82 0xcfa4ccc9bd0c8e 0xc44465433f8d8a 0x127c2fe49a1861a)) (q (w 0x5ca53bc5c91347 0x5cc04e8171181a 0xa2414a8c2897ab 0xe2a5f0c38d070e) (w 0x31ec1448c0d86b6 0xe8427a4be197c2 0xabc01882cc9847 0x12ec5814bf197e2))) (q (q (w 0x38c26f4b03897a 0x155c0718abe992b 0x2d565aa83fe992f 0x1af416581d30c31) (w 0x287426f84d501b2 0x9045554c9994d2 0x1bda555c72f0e5a 0x1d1264dc6df0a22)) (q (w 0x91c0f94c9d8e12 0x1b4416682cf0062 0xb3a64fc72f0e5a 0x8b25f8c2af17e2) (w 0xe0a14ac2950512 0x16745664ca1868a 0x328e07887e8959b 0x30aa652c59f0bd5)))) (q (q (q (w 0x16643a04ca7855e 0x132458c4ca98d0a 0x17aa58cc70b0ba2 0x16745668cab94b6) (w 0x44c4814cad8a8e 0x32c62a384d4995f 0x151c659c59d0bd5 0xd741af8906996b)) (q (w 0x32962a38ca4996f 0x29a451a8a1b09b1 0x32e62f58819102e 0x212a65dc5cf115d) (w 0x1c343964cbd8c1e 0x32ce2a58cb2997f 0x330607a80fd071d 0x287a661c4570e59))) (q (q (w 0x161453c4cc587c6 0x4400987ee94f3 0x1bc0634cc7801a 0xd941c44cc9810a) (w 0x3424e80c69997 0x1ce224ec08500de 0x185c48d4ccd869e 0x23ba667c1cb03a2)) (q (w 0x4544054cd18226 0x335651a876e99a7 0x335e43d878102e1 0x280a66cc5550be1) (w 0x336e32d86610e3a 0x1c6a66ec7b90631 0x143c2784cdf8cc2 0x338e381871e99c3))))) (q (q (q (q (w 0x1bb451e4ce58612 0x2f6608a8bd8947b 0x96612a82590e6d 0x339e1ca839109a9) (w 0x33a639b86850d61 0x19ca675c67d06b1 0x33b632d879b1076 0x12543f5c79b0fd5)) (q (w 0xec43ab87cc99df 0x30523e6c3910042 0xdc464e4c1586da 0xbbc3c7879299e3) (w 0x19941378b068f1f 0xe141938c8a8f27 0x4344044cf386be 0xbb43ee4cf5822a))) (q (q (w 0x337e32d8cde85db 0x33de33683ad0eb1 0x332a182c30519c5 0x20a442d4ce38366) (w 0x33ee235863699f3 0xca44724cfd88ce 0xcac5564cff8656 0x182430a4d018dce)) (q (w 0x1b9c1958b4a9a07 0x107c20e84949a0b 0x341e1af8384883b 0x1cd2670c4c319c1) (w 0x1f32684c6610cba 0x95c0b947cd89a6 0x111c30a425584aa 0x342e37689c684af)))) (q (q (q (w 0x104a686c4c309e9 0x118c39a4d0f8962 0x1c72688c5a70bde 0xe62118c66f0462) (w 0x124c1ff4d13806a 0x345e2d58c329a2b 0x2022685c6e71a15 0x1f6c42e4d1981fa)) (q (w 0x130c07d84f49a37 0x331e4ba8cc69a3b 0x347e32d865f0c29 0x216a690c6911601) (w 0x19f453d485b906a 0x349637383351a47 0x8b2664ccc90799 0x1a145a64d2797e2))) (q (q (w 0x34a6009839a969b 0x34ae21c843d1431 0x34b63d2883d0ce1 0x105a697c8470d19) (w 0xa5c6454d31890a 0x2032679c35f19e6 0x274c009800d0022 0x34d61ad83849a67)) (q (w 0x2c9a69bc35d0709 0x1b343a44d398602 0x1a14335875e9a77 0x3d45ba8c729a7b) (w 0x31ce51e86ed0562 0x1d1269fc3b50821 0x35063848d25157a 0x349a6a1c4bb09a9)))))) (q (q (q (q (q (w 0xd646454d27960e 0xeae1d583fa9a8b 0x1bb419480fb1559 0x3526052850a9a8f) (w 0x10e438d8bd10c29 0xd141c24d4b8cda 0x22ba6a7c3011a9b 0x22ba6a8c49b094e)) (q (w 0x11441e54d538b16 0x3d46aac4f109e6 0x1c343954d578016 0x1354309871a9ab3) (w 0x32ae6558a129ab7 0xb7434981150405 0x28326aec2ad0e8e 0x7ca6afc9050b56))) (q (q (w 0x35863708b4b086a 0x8b4583867d0e55 0x359637f8b0a9ac7 0x446894d678b56) (w 0x169c2ce87a49ad3 0x169c2ce87e09ad7 0x155c0718cb89adb 0x32c625d8cb09adf)) (q (w 0x35c6261851109e1 0x17aa6b9c5550bd5 0xa2c1164d758aba 0x54c0804d77852e) (w 0x35ee6bb83849af3 0x2c2c6bec6fd0e85 0x326418088669aff 0x3ec07e80149b03)))) (q (q (q (w 0x361619482ca9b07 0x34a26c3c2a10719 0x1a0a694c3e307ce 0xa340614d89848e) (w 0x363607a839a9b17 0x10626c7c4c31479 0xf3420a4d918772 0x3d46c14aaf955e)) (q (w 0x182e333860a9b07 0x105e20b8029081d 0x13ca6c9c3cd081d 0x29ac26c4d9581ea) (w 0x4026cbc5eb14d7 0x1b845888b4b066e 0x366e51a87369b33 0x10426cec81d0bd5))) (q (q (w 0x1a1462b4d9f8092 0x368e3bb88389b43 0x36962f58a5b0e69 0x13da596c6911659) (w 0x35826d3c67b0b0a 0x2d9c1674da998de 0x91c6494dab81f6 0x1c246378da90e56)) (q (w 0x296c5094da98dc2 0x1a4c2cc8d7e9b5b 0xc041938b631a8a 0x2fc46bd4d7f870a) (w 0x34560318d149af7 0x121c1fb84670bdd 0xe9433686149b5f 0x36c622983ca874b))))) (q (q (q (q (w 0xf7a67eccfd0bdd 0x2b0426a4db3808a 0x352c30a86b91056 0x28626dac4390cda) (w 0x2894534866d075a 0x118c22f86369433 0x1a3a67eccfd1b6f 0x8c0614db9907e)) (q (w 0x16a42f74dbb818a 0x36fe0fd82dc9b7b 0x7626e0c5cf0a15 0x78c10d4dc38472) (w 0xebc07384de9b8b 0x1d2434286389b8f 0x372638f86fd0d6e 0x1bc260dc6b91835))) (q (q (w 0x17ac6e5c81b158e 0x373e186871c9b9b 0x2c2a6e8c47907d1 0xbf43894dd38b4a) (w 0x133e06b84ce85fb 0x16462cb84290b21 0x21722cbc5a511d5 0x29fa6eac5eb103a)) (q (w 0xf544988dd78a3a 0x124c2f74dd98a06 0x69c5c14ddb8356 0x11fc02780b09bbb) (w 0x377e23b83ec88ff 0x2b226f0c6df09e5 0x1b9c16a4de38972 0x16d42b18bdc85ab)))) (q (q (q (w 0x379e320893a9bcb 0x1f146314de98de2 0x37ae10182dc98c7 0x1bc26f6c5f30e59) (w 0x19d43944def8c8a 0x37ce3858df18dc6 0xc7c63d8d771819 0x360462e4df59832)) (q (w 0x191449d4c5d874e 0x37de1ea893a9b03 0x300e35b86bd1805 0x1ae44158ac109b9) (w 0x37e660187210c2a 0xfea6fdc35f0715 0x19dc35a4dfd874e 0x11c423a8d489bff))) (q (q (w 0x380651084fe9a93 0xf542814e03902e 0x2e7a703ca211c0b 0x289c2f64b9f8dfe) (w 0x382635c84fe944f 0x2e52701ce030bd5 0x1b7c37b4e0b8926 0x383e2ae8dcc9c1b)) (q (w 0x31ec1c2869d14f5 0x2e7a708cb910d26 0x36044984b9f8b56 0x1bfc58488749b03) (w 0x2c262ae83151426 0x2c2a222c4450291 0x29a463e83150d72 0x384e2aa85eb1032))))))) (q (q (q (q (q (q (w 0x2f722cbc5971269 0x155c65c4e158aae 0x38665108a149c2f 0x2e0a70dc3d50a01) (w 0xd641c34e1d9b96 0x372c2f84e1f9882 0xd431181f29c43 0x2c2c35c8e028c47)) (q (w 0x283c65486369c47 0xef46384ca987aa 0x389661d862a98e3 0x389e3a587c90765) (w 0x1694714cdcb0bcd 0x38b61808c1c9c57 0x23aa717c0ed17b9 0x2ef41b288830332))) (q (q (w 0x2ef60c3893f070e 0x106e338841b0d19 0x287426d82c10c31 0xdc43a24e3194d2) (w 0x38d642986f09c67 0x317271bc5451b99 0x192437a4c5d8c8e 0x29c13280bc9c73)) (q (w 0x14746388de09c77 0xf5427f8931096e 0x2c445ba85031276 0x157449988c901f6) (w 0xab40d685eb0aaa 0x250416f89290dc2 0x20643ff88a705ca 0x38f668984f49bc3)))) (q (q (q (w 0x23ac25b8109021e 0x251437f8ba709fe 0x35c46f089349c7f 0x15142ae88c901f6) (w 0x20646b989330bd6 0xb7c49486e1035a 0x378645382e51282 0x24e2628c27318a1)) (q (w 0xd1c5fd81ed0cde 0x1cd4509893b0fc6 0x201447588790212 0x24b448484ff18da) (w 0xa343574e418dfe 0x188c4988ddb1106 0x2c4427884f50a3a 0x43c475428d8dc2))) (q (q (w 0xa3425b8c6d1c82 0x251437f871d0cd6 0x15642a48de1144a 0xb3c1808b751622) (w 0xab449f8dab18a2 0x35c449a85ef090a 0x15142ae88c901f6 0x250416f89290dc2)) (q (w 0xa3645381ad05ca 0x6040bd802d02b5 0x131c3a481170fc6 0x188c59241818d9e) (w 0xb74100818109ea 0x2dd4588828d06de 0x31442a280fb1ae2 0x24fc2ae88c91b56))))) (q (q (q (q (w 0xb7c49482ad0dc2 0xa3645382e51282 0x6041ea8b3509e1 0xdbc16e82011276) (w 0x3ec6b889351622 0x1b8449f8dab18a2 0x250416f8929055a 0x140c71f88a705ca)) (q (w 0xa3440b8a21146a 0x3ec5888d71126a 0x1b842a2855d1192 0xb944a082df1252) (w 0x34e41674181914e 0xb944a086e1055a 0x251445382df1252 0x23241888b26851b))) (q (q (w 0x24a44a2828d01f6 0x1f8a146c8a705be 0x374a59ac0cf01fa 0x24d44758e030d72) (w 0x1c7a6e9c10d0212 0x2cd416783011afa 0xa341b782dd0402 0x24a437082ad18a2)) (q (w 0x229c172894105be 0xa360c08de1144a 0xbe45938c471289 0x3f45ba8ba3045a) (w 0x1c541bb8009086a 0xab46d588c90622 0x1f8a6bec6e1127e 0xc440d68dd39ba6)))) (q (q (q (w 0x24fc1568dab1192 0x6041468d7d0dc2 0xb944a08de1144a 0x35f645382df1252) (w 0x2de05b80bd1105 0x1fc1bd811d04f2 0x20840a487c50eee 0xd145d185eb01b2)) (q (w 0x43c02482dd038e 0x178c6be8053009e 0x37843be8715035a 0x36ac46483110302) (w 0x24fc1bb82ad051a 0x250416f89290dc2 0x2af20c0c8a705ca 0x13644a280d916ea))) (q (q (w 0x23ac25c83451922 0x14c087893505ba 0x1b84156893f022a 0xb944a082df1252) (w 0x28d42aa8de114d2 0x6044998d73102e 0x2d9a146c8a7035a 0x136407188c918a6)) (q (w 0x251437e86b9157a 0x2dd41808b270e3e 0x1b84156893f059e 0xb944a082df1252) (w 0x15546f08a2514d2 0x314e45381811266 0x1f8c35c87f90869 0x314c06c80cf09b2)))))) (q (q (q (q (q (w 0xb944a082df1252 0x229c6f08a2514d2 0xa340c089330aaa 0xa3607887e28303) (w 0x99c1bd81c7016d 0xddc1a2836d04e2 0x24c205bc07f00b2 0x220c0318a730a2e)) (q (w 0x24d408981c7017a 0xb741368265142a 0x16403f80b7816e 0x1dfc510811d0292) (w 0x208440b87c50eee 0x6b42f180e30bd6 0x2c1c1808ab91192 0x24fc37082ad059e))) (q (q (w 0x25041bb81811286 0x229c16f892905ca 0x14746fb893080ff 0x205c51085030dee) (w 0x1b8464d89350bd6 0x24a40d6807f1266 0x229c172894105be 0xb740fb8c6a80ff)) (q (w 0xdb449c88351276 0x13fc08b86211006 0x1b3c25b84c70e52 0x188c28e84f51262) (w 0x2dd458886f50dee 0x326c49a893f160e 0x24a437082ad059e 0x229c172894105be)))) (q (q (q (w 0x314e63884ee8c47 0x188c4994d7d8a3a 0x232403f85450aae 0x229c16f89291572) (w 0x522311c1811286 0x1dfc510811d016e 0x208440b87c50eee 0xc0458385570bd6)) (q (w 0x10d4012802b1192 0x6b42f1893f163e 0xddc15682e51282 0x24cc06c81811286) (w 0xb7c4948623166a 0x33c3f140b7914e 0x31e205bc623016e 0x43c1ba4623855a))) (q (q (w 0xddc49f8d611b52 0x19245674c798c46 0x17bc39d84850d0a 0x2884402881710f2) (w 0x251408a8935142a 0xb1c63c81eb157a 0x188c1a281ad127e 0xb7c49484d11b32)) (q (w 0xb944a081811286 0x2dc0078009114e 0x2ae45ce807e959f 0x229c16f8929159e) (w 0x220a567c1811286 0x12145cec493018a 0x24ec49883d5172a 0x24d46be8049038e))))) (q (q (q (q (w 0x15141b6827104ce 0x2dd403f8b071936 0x178c49f8b11059e 0x2dc31186e1035a) (w 0x24cc55d82e51282 0xab40c08943159e 0x229c16f892906ee 0x1c24637872c80ff)) (q (w 0x1ae47004c798dc2 0x21462f78851102e 0x349c49882671739 0x21442428e391bae) (w 0x24d447581c706ea 0x454027810f0092 0x1b840d685e3127e 0xb944a080b70c46))) (q (q (w 0x250c56789331576 0x24a41bb82ad0302 0x31e44a288a705be 0x25040c08943127e) (w 0x229c16f892905ca 0x13c27386f6809f 0x1b84567893300fe 0xb944a082df1252)) (q (w 0x10941e5404f914e 0x2f342ee852109ea 0x2cdc283815102ae 0x1b3c3878c8b18fe) (w 0x8943a88c110516 0x30c40298203188e 0x38e437b835f127e 0xb8c4a086f50ca6)))) (q (q (q (w 0x30203fc8a71252 0x71423f81170092 0x92405bc17b0a0e 0x1a7c1c28be3045a) (w 0x1d143508d770d26 0x1b4415982b50e86 0x24fc37a86f700fe 0x13c495835f0bc6)) (q (w 0x229c49482e31282 0x19ac24286b080ff 0x6061d38c9482af 0xe1c0dd8e0b1105) (w 0x24ac5de83d506be 0x351c49441c7809e 0x24ea350c8a705c6 0x250464d8935038e))) (q (q (w 0x24ac2ae88c90d42 0x71e2aa8933009e 0x1fa55dcc811861 0x1b7c38a81c70652) (w 0x157446486a11282 0x1554499804f1256 0x1b7c37b851d1262 0x24cc46486a11282)) (q (w 0x13c49585550aba 0x2b3e0298202838f 0x1b2c5c38c3118a2 0xd7c2838744973b) (w 0x2e7438a807e977b 0xa3264ac04f1256 0xd7c21a8aad0c46 0x24ac5ce8c950652))))))))) (q (q (q (q (q (q (q (q (w 0x6546e64b9d809e 0x24d408988eb192b 0x1a8449981c7184e 0x24ac4538b9d1282) (w 0x2e744a08de7009e 0xbfc0bb8c8a973b 0xa5c36286cb038a 0xe146bd82a11aee)) (q (w 0x178c1af893f1c3e 0x2e74306804f1256 0xd8c1458d7e82ef 0x68449f817716c6) (w 0x71c4538b9d1192 0x1fa0bbc04f1256 0x384c4a089330dbe 0x6840bb892905c6))) (q (q (w 0x1c544538b9d1192 0x5de031811c80ff 0x71e18e8295166d 0x24e418ec6dd1c71) (w 0x2322693c07f173b 0x15542ae89330d42 0x6841808dd29ac3 0x2cd44648aad189e)) (q (w 0x24a415686eb0d42 0x358402988a705c6 0x2dca350c04f1256 0x43458587e30602) (w 0x2ed426c89350d72 0x2e0c071881914d2 0xb8c49482ad0342 0x13c4958d61114e)))) (q (q (q (w 0x2ab45b9828c976b 0x24cc5da88c90652 0xab461880530d42 0x250417189290dd6) (w 0x229c03f89391a4e 0x384203fc04f1256 0x1b6c49f832f06b2 0x29ec6758e10851b)) (q (w 0x250c49f86db051a 0xa36027892b00fe 0x24a4373835f1c21 0x250c146894105c6) (w 0x24ac453893f00fe 0x14c3f1407f809e 0x17aa146c2dd019e 0x2c6e37e86a19636))) (q (q (w 0x91c397872b0a8a 0xd54475822d032a 0x24fc1a2835d06b6 0x340403f8945051a) (w 0x2dcc027892b1a0a 0xb8c49482ad0dce 0x6546ce4bb5914e 0xd7450988eb10f2)) (q (w 0xa844414ceb868a 0x349e0c381ab0706 0x33ac43c881d0bd6 0x25145da89431ac2) (w 0x229c027892b00fe 0x35846758d269afb 0x25144a08bb51286 0x229c027892b00fe))))) (q (q (q (q (w 0x19c4320868c9a4f 0x24ca245c4910916 0x184c5f88c970dda 0x512248c8a70c1a) (w 0x2ab405d80d902d2 0x24e433886eb0892 0x35dc441848b0922 0xb8c494893f0542)) (q (w 0x106a05dc25f114e 0x12c449886470c8a 0x2ec1c186af038a 0x18fc0b2813d04fe) (w 0x20ec37883530632 0x1e743de883f0f72 0x1d4c3bf8769158e 0xbac410881b0ed6))) (q (q (w 0x2c2c2f5866b0476 0x97c3428d271452 0x33ac6be8a130e6a 0x2ed44a186ff1ac2) (w 0x24ac2f1893d1212 0x1fc4a282e3009e 0x2c2a05dc8a71282 0x232437f8d610342)) (q (w 0xc0419583291286 0x250417189290176 0x2514027892b114e 0x1ec417340bb80fe) (w 0x3694509825f0ed6 0x1bbc027893d1212 0x8ec2f58817146a 0x251437f8b0b1452)))) (q (q (q (w 0x284c17580bb00fe 0x2c2c2f58817146a 0x51603f89450dfe 0x494549846d02dd) (w 0x137c25e84bb0886 0x20843c0892d09b2 0x1de42f5881914d2 0x2c2c514823b0446)) (q (w 0x5a6484893d0dfe 0x147444181771261 0x229c1c386f70376 0x232418088210eee) (w 0x1ef41a981691266 0x24f4514823b0ed6 0x28d4509825f1212 0x369467585eb102e))) (q (q (w 0xc5418382bf114e 0x2ec37f8b0b028a 0x13c495807f128a 0xd4c0b489330dbe) (w 0x284c12f876b0f7a 0x13c49e89091b4a 0x17ac40b8a350176 0xc1c18a8a290476)) (q (w 0x251437f8b0b057e 0x38e20a2c14500fe 0x376449941698db6 0x88e05d84ff0972) (w 0xd140748d7b1251 0x232450d84df0662 0x24c40c08b39074e 0x24d464d85171266)))))) (q (q (q (q (q (w 0x1b6c453893f0446 0x251405d81691272 0x24ec027892b00fe 0x28d40a2894314e6) (w 0x206440b8a691442 0x8b203fc0bb0bd6 0x19f4386838506b6 0xcc4397872d0d4e)) (q (w 0x155c4a188c90db6 0x2ec2a2893f0aaa 0x1cba0a2c04f1256 0xd541be835b1552) (w 0x1cbc353838484ff 0x88e51082228837 0x1864221c23919d9 0x208c6d786150917))) (q (q (w 0x156c11187d3102e 0x106c19888c90a96 0x24b449f8df504fe 0x24d449d86090a8a) (w 0x1fc0a289331936 0x13c49580bb0c7e 0x205c6ed427f8e2a 0x2ca40dd82231106)) (q (w 0x13c49588a7127e 0x1574464841b9276 0x326c49a827f1286 0x1fc05d81451266) (w 0xb9c070811c828b 0xfcc24387a10f62 0x152c3b788170bde 0x24b420d88c90446)))) (q (q (q (w 0x1bbc02788a7127a 0x326c49a807f0882 0x5141d389330176 0x1b7c29041459276) (w 0x178c111c6f50df6 0x5141f780bb04ff 0x298c31b441b89f2 0x2ddc4a144918a06)) (q (w 0x24d459889330aaa 0x1fc05d81450836 0x1bd20a2c0bb173a 0x2ec20dc6db0ca6) (w 0x24ca353c1451262 0x1a9c4a185551bae 0x514498807f0176 0x2ee402850280ff))) (q (q (w 0x68446481c71825 0x65447581ab1106 0x24ac49f88a700fe 0x9a45f1404f809e) (w 0x6cc1b283870e8e 0x2cd45ba407f966e 0x44c64586230a42 0x13c2cc85e306e2)) (q (w 0x194c37086f7055a 0x250416f8929164a 0x516453892b05ca 0xc041998ae31191) (w 0x7640e9801d1926 0x1dfc41487830c32 0x36d43fd87f70f36 0x2dd406c8abf09be))))) (q (q (q (q (w 0x2af42aa83a7045e 0x24d464d8d5d1266 0x23ac2d2859f0b52 0x194c3048931028a) (w 0x250c49d89390c7e 0x24fc6a08e39164a 0x13c2cc893d125a 0x24a415686e1035a)) (q (w 0x24ac172894105be 0x31445994145914e 0x71e55e87470e8a 0x37aa0eccb3d0825) (w 0x2ad2353c623055a 0x44c4754769874e 0x1de64a28b990b56 0x2afa0a2c04f028a))) (q (q (w 0x23aa08dcb550236 0xd7c1ae89450b56 0x45408785968f3b 0x31441018c308b2f) (w 0x1de43a287470da2 0x13c2cc879d0b2e 0xa34556404f828a 0x33a20a2c2ad16e6)) (q (w 0x80a146c34506fe 0x45414682dd0ea2 0x1c6c498866b095e 0x29a45128a350302) (w 0x24e4365885510a6 0x6fc46485630dd6 0x1bb4499893f1832 0x24dc5ed89450dfe)))) (q (q (q (w 0x250c45386c5009e 0x1bac49c8de90dce 0x2512146c6e11282 0x2f742cc85b519e6) (w 0x158c071828d126a 0x6fc0dc88c911d6 0x13c49b893f1832 0x1bb449986e71286)) (q (w 0x2e1c4a2428d914e 0x158c49d8641183a 0xca45b188c918a2 0x24cc4a1828d0602) (w 0x1bb437389411272 0x24fc36586e10dd6 0x158c0718bdc851b 0x1b3c06784f11266))) (q (q (w 0x17143a18935022e 0x8040dc85990be6 0x30c460881c718a2 0xa340278937183e) (w 0x250c19488c9064e 0x229c1ad82ad0656 0x24c22cbc93f16c6 0x19043228939187a)) (q (w 0x314416e82651276 0x30743cec04f126e 0xab419589430602 0x251449f8b6306b6) (w 0x146462947b18b2e 0x208e2868aa48f73 0x1ee44988baf126a 0x23ac42982d11442))))))) (q (q (q (q (q (q (w 0x6e43788b351276 0xb74608879d0402 0x1ec42a285631266 0xc9c146804f126e) (w 0xd6c15683291192 0xcac4a1893f16c6 0x2ec22cbc597128a 0x2ee23ceca21105e)) (q (w 0x165c4a087b18a36 0x229a3dcc04f126e 0x24dc5df893518ea 0x6740bb4aa5809e) (w 0x147c44189311553 0x2a944a286f71766 0x12e426c87fb0eee 0x1ee4499856301c6))) (q (q (w 0x165c4a08bbf126a 0xca419588c91286 0x24dc453893f0602 0x1dba2cbc28d009e) (w 0x5123dcc11d1c32 0x2a962cb828d06be 0x232403180e30239 0x61c0e081bf1106)) (q (w 0x220e0278937114e 0x23ac3b785b51c31 0x13c49b81b91106 0x2ad60df8bba9107) (w 0x51259ec3551561 0x2ad41c64b99851a 0x2d2c49f83551562 0xa3455682ad16e6)))) (q (q (q (w 0x2ad602789370b2e 0x5125cec2650405 0x5162cb828d156a 0xe3455acb3d1695) (w 0x165c146893f070e 0x2ec62bd872e967b 0x24c45d9c4af0d69 0x142a5dac63f0c8e)) (q (w 0x14342618c1380aa 0x24dc2cc85b5126a 0x250c5da8c33009e 0x24e43d889411762) (w 0x2cd411681eb048e 0x2d2c556835b06aa 0xa3449f834506fe 0x51455289450b2e))) (q (q (w 0x24dc59e81b911d6 0x5162cb8b99009e 0x28e2146c14102e1 0x165e37f8563062a) (w 0x220c2a28aab0719 0x1454498893517ba 0x29cc36d8c7b0a3e 0x2f2c49980e9127e)) (q (w 0xb8c4a0804f126e 0x24a41af894506b6 0x2ca23d8c8a7028a 0x24cc2cb88c9037e) (w 0x250402789371796 0xd7c4a2834505c6 0x229c0a28929127e 0x165c3d889428b2f))))) (q (q (q (q (w 0x13c64389368b2f 0x127c0df85948f63 0xfa4212842f1816 0x1b2428581150f62) (w 0x24d428a8bbf14e6 0x2f2c2cb85990b6a 0xb8c4a0804f126e 0xd74475835f128a)) (q (w 0x165645381451252 0x30422cbcc0509b5 0x894114875102c2 0x1b2c16e80530406) (w 0x250402789370dee 0x229c0a2892905c6 0x14020b0c7150b2a 0x18241ea8e310ffe))) (q (q (w 0x192449c893b074e 0x12e428f89310c7e 0x2f2c4998515126a 0xb8c4a0804f126e) (w 0x1ec645381451252 0x25144418c110405 0x1b2c16e8053188e 0x16543d886f50d8a)) (q (w 0x145449a851f1262 0x13c49b8bcb1266 0x51449482e31282 0x166450a4203914e) (w 0x12e43b184da8b2b 0x58610181608ec7 0x29ca3d8c1c117c1 0x25040b089430406)))) (q (q (q (w 0x229c0a2892905c6 0x2c440e987fc828b 0x12e41d3876301b2 0x192449c416187aa) (w 0x24cc28f893102c2 0x2efc49a86f71796 0x2c9402789370dc2 0xb944a082df1252)) (q (w 0x24ec45381451256 0x5162b18180809f 0x137a0b0c0f7189d 0x12fc7014203874e) (w 0x24e62a4859b1107 0x144c49dc4af0c09 0x2a9632089909473 0x2cd653488550de2))) (q (q (w 0x262446781bf161d 0x26264cb85550ac6 0xe544c48b3509a9 0x2cd64c6899f0722) (w 0x2d2c10981fb16c5 0x13c31f829d03ca 0x1bac53488550de2 0x267c4c48b3509aa)) (q (w 0x25241c88395132e 0x34d4614498985c6 0xa740ee8b35870a 0x26241958d05009e) (w 0x26261718949132e 0x265e276803309e1 0x6842f84b3d8dbe 0x86414d88889733)))))) (q (q (q (q (q (w 0xfa2444c05900c6 0x155c26f4bb18cb2 0x168c6ee4bb581c6 0x307e349874697c3) (w 0x30a625785130bf9 0x311e07c83bd09dd 0xb2a629c4b30c05 0x346c1fd4c9783ca)) (q (w 0x1a442e4874699d3 0x33b667c861899d7 0x1cba67cc24703dd 0x33b43784d1b8662) (w 0x349e1dd84f299db 0x1d1a6aec5cd0e8d 0x364a6b0c6910bb6 0x144c33d8d7b882e))) (q (q (w 0x21626becbb3095e 0x128430248598dca 0x13c422884f29aff 0x36660cd85ea9b27) (w 0xb3a6cec1950bd5 0x1a1431b4da98dc2 0x36d63ec83fa9b5f 0x304a6e9c3450715)) (q (w 0x1bca6ecc4c30a22 0x19d43134ddd8a2a 0x379e14f86b29bc3 0x29e2693c6e91a4d) (w 0x29e6261850f0dca 0xe226f4c49b0831 0x1a443a34deb8d3a 0x38061948c969bef)))) (q (q (q (w 0x1ad2705c5cd0c05 0x19043784e13853a 0x38e626384f09c33 0x1ac26acc6751ab1) (w 0x16f45684e3f84ce 0xe4c67486f09c83 0x1b8c61b4ce98722 0x13b43678728986f)) (q (w 0x390e372844b089e 0x1bea722c4c91825 0x297439d4e478caa 0x392e29086fa9c93) (w 0x3936256808d018d 0x393e3848337186d 0x1ab2728c49b0d65 0x103a729c6b508ea))) (q (q (w 0xf8c24d864b0776 0x395e34a86ac9cab 0x142a72cc5a50bd5 0x133426a4e5b87d2) (w 0x191c3784e5d8aaa 0x398632289909cbf 0x2f6a731c6d30c49 0x33e43124e658e12)) (q (w 0x33e636486d30c56 0x1a3a733c4af0831 0xaec3ee4e6984ba 0x39ae21485de8577) (w 0x39b615686eb05a1 0x3482737c5011309 0x7dc31e4e718b92 0x2644322863a8c7b))))) (q (q (q (q (w 0x39ce1cb839303ee 0xbfa73ac1e51cd9 0xb94456412d825a 0x13a6274862a9cef) (w 0x33a2730ce610de1 0x19344c888890c8a 0x3984429882f1ce6 0x39dc4b188ad125a)) (q (w 0x7fc03582169113 0x252473a81e51982 0x24b4456865105c6 0x233a444c88912fa) (w 0x26244c0492d8652 0x39dc4b188ad1112 0x26264c488ac9113 0x26461cb839119d9))) (q (q (w 0xb4466081151cdd 0x264442981d31442 0xab43768aa50de2 0x26044c683950726) (w 0xb8c4a449899312 0x39dc4b188891312 0x1c410b4889915a 0x105c22983cc9313)) (q (w 0x127c5964991881e 0x4c3f44aa5884a 0x2cb64e18011001a 0xb321b5c36b194d) (w 0x2a0a653c1e5055e 0x1b6c37c4a838506 0x11e402683ec9983 0xf32674c40f0832)))) (q (q (q (w 0x108a676c03309d6 0x28a2223c4470a5a 0x2332296c5550dfe 0x16408e4e61866e) (w 0x18ec12e81f89cdf 0x1bfc6d24e738c6e 0x6b457a4e778aaa 0x39e62aa886695eb)) (q (w 0x340088013103d 0x13247204e7b917e 0x2af45c84e418ade 0x92c179822c9cfb) (w 0x84273fc72d0e52 0x842011c02d0046 0x3702740c031004a 0xc545754dc18992))) (q (q (w 0xc4c38f4aeb8dfe 0x124c0cc85ee9d07 0x3a1e4028a149d0b 0x12e4744c5551c05) (w 0x1ff625c87fc9d17 0xf546358a630a05 0x3a3e2a28bdc9d1b 0x3a461e5844b0d5d)) (q (w 0x3a4e2ae83111615 0x3a0274ac51f0ded 0x195437a4e97847e 0x242474dc6e11d33) (w 0x3a7e1ad8dbe9d3b 0x7440e683d50c75 0x3a8e32b89089d43 0x244a752c64d1211)))))))) (q (q (q (q (q (q (q (w 0x246c30c83a71d46 0x1bc442a8a1d1d4a 0x248c31f81d10396 0x1e6c25f83de9d47) (w 0x247431c863b0d0e 0x19b41d887c90f8e 0x20bc48d8ccf0c32 0x214c7528a1d0fba)) (q (w 0x40e781cd10aa 0x243c0e881cb000a 0xfbc37f863f123e 0x3a8c491863f0de2) (w 0x3f44c340019d3a 0x4543e040058dda 0x3a8448b8005021a 0x214c4178909123a))) (q (q (w 0x245400089130de2 0x248c31f82ad1d46 0xb9448640019d3a 0xf7e2878d8e8763) (w 0x18623e3c1ff0f81 0x243e0e881cb074e 0x248c48fc2e51149 0x2d8c1c249879d3a)) (q (w 0x30c448481fb0416 0x249c4c3890d06be 0x615689210002 0x34140ee820f1669) (w 0x449289210656 0x247c48640019212 0x674e89230002 0x82e0f18025042d)))) (q (q (q (w 0xb241638ab50761 0x1f0402482170432 0x248c49082db0416 0x33c45280011d3a) (w 0xb9414e890c841f 0x1f040f180250436 0x33c10782dd00a6 0x474e8923055a)) (q (w 0x16410d4001914a 0xb261338212841f 0xec60ff80d5022d 0xbfc16e80d50f8d) (w 0x78c0ee822d06aa 0x2d8c16782cb0d8a 0x243400082ad1242 0x261c4868e9f130e))) (q (q (w 0x166427f4001855a 0x600089088f83 0x349a3e3ca7509fd 0x1d1a48fc4c30a1e) (w 0xf22490c6850b32 0x168c39a498788a6 0x15545194a758dfe 0x2ad624985f09467)) (q (w 0x329a59ac4c718e5 0x2ffa639c6eb0636 0x387c6208b6306b2 0x333e1af8ada97ff) (w 0x1b7c6c7ce991211 0x416f890a9c3f 0x1ba41dd84f49d3b 0x3a9617189229d47))))) (q (q (q (q (w 0x448589151c3e 0x65472c4e1f914a 0x39463488e509cb3 0x2292753c2e31149) (w 0x77c10d4e9d9d3a 0x4753890a9d53 0x32444744eab9246 0xd141af835d124e)) (q (w 0x243e565890e91d3 0x363a565c2b305b9 0x1c6430d4d8f8dba 0x1d844258829058a) (w 0x136c3fd87f10fee 0x242c0e881cb039e 0x16543a247198002 0x1bfc49388e91d5b))) (q (q (w 0x73c5108a351096 0x1b1470f84b903a2 0x4485830d121a 0x3abe28f86fa91d3) (w 0x1d8416288e90de9 0x155426c87fb0fe2 0xe9c4898eaf1232 0x246c48486550e32)) (q (w 0x12e40e581cf1b1e 0x2294000890b01d2 0x242c4528ea51c3e 0xc041c247198002) (w 0x244c4878ea091d3 0x193c32c891d1236 0x1b6c48486f50c7e 0x243e38c89251d56)))) (q (q (q (w 0x1bd26c7c5830e59 0x249448789150dca 0x32744934e1f8e32 0x1cc42cc85a3196e) (w 0x31ac41b88050176 0x246c48e891907aa 0x19643278bcb1226 0x229416f890d1212)) (q (w 0x2494000890b039a 0x387c48789150e32 0x7363498c7a8177 0x15aa142c2851781) (w 0x1464303456b8876 0x3a9c4914719895e 0x448580bb106f 0x61c2428abe8177))) (q (q (w 0xc04335838d0d6a 0x1d8441482c50c36 0x3a410187fb0fee 0x22944898555074e) (w 0x145c492891b1232 0x2ddc48a86dd0a2a 0x195459886f50df6 0x7440e581cf053a)) (q (w 0x2ec48b80011216 0x2ee4848e9d121a 0x1a5a0e5c5450e5d 0x1ab435a81cf88ea) (w 0x19ec25486b483a3 0x242c05d88368c37 0xcc42c540018002 0x60e0c1847e8177)))))) (q (q (q (q (q (w 0x29ea23fc45119d9 0x1b7c6b8458b8db6 0x21ce28c8872906f 0x31a2452c6ed1a39) (w 0x190462b49098c82 0x24362268e429217 0x3952487c6e31ab1 0x196c22349138a1e)) (q (w 0x24563758ca6888f 0x21a2317c5730c5d 0x1c2419f48698a32 0x245e3768d56867f) (w 0x2a9248cc55f1431 0x10ec6a5491b8862 0x248e3768daa923b 0x358a492c6e7193d))) (q (q (w 0x6846b749278dce 0x21462d188509433 0x1f205bc5f5016d 0x41a03dc07b0012) (w 0x245a03ec1030016 0x157c67b4103898e 0x245e2af8d2a820f 0x2a9620a8033155d)) (q (w 0x2abe4a0806b1339 0x1156228845502bd 0x108a5e0c1dd1a09 0x35a2634c5470aa6) (w 0x305c5534c9f8026 0x1b942c480fb066e 0x329e15d84da954f 0x20c43ff86c51951)))) (q (q (q (w 0x33b60008e269953 0x33de33e82990d69 0x1b6268ec65516ed 0x114c3974d2b8c16) (w 0x1a143d64d4b8796 0xf5426085008f5b 0x180c25785249aaf 0x193c1094d598c02)) (q (w 0x35a61ea86369ac7 0x12dc6114d6f8c12 0x214c51084fd07ee 0x1b62611c85d0fb6) (w 0xcd43974d718e12 0x14642fe4dab8cfa 0xf40fc4e1f895e 0x166c25f84fe9c4f))) (q (q (w 0x15f40df86069c87 0x16e272ac4af0a32 0x36322dcc7a11026 0x2d1c26a481381fa) (w 0x36365128a690abe 0x388274ec2ad0009 0x3a862ae8493034a 0x3a962d585a513b1)) (q (w 0x3a9447c85a3120d 0x3a9e32289e89d4b 0x19ca755ca590a05 0x1af430c86150472) (w 0x179c52c8a148473 0x160430146738aaa 0x16b439a4a598952 0x16d43e34eaf8e0a))))) (q (q (q (q (w 0x3ac62d784fe8f8f 0x42d685b31525 0x12ac250800c9d67 0x1b1c36984f49d6b) (w 0x17bc21d85ea8d8f 0x26e000809a9d6f 0x30fa5e2c0011789 0x45fd4c3f8002)) (q (w 0x2596000896497f7 0x1a3a5c0010e95 0x458140078002 0x1d5e00087569607) (w 0x1d523a7c0010e9d 0x43cb47558002 0x2f560008bd48f2f 0x1d4a3ccc0010f31))) (q (q (w 0x43b547538002 0x2a4e0008a928ed7 0x1f323c7c0010f1d 0x14dc2ee40018002) (w 0x3ae624286b48f9b 0x1be275dc4871525 0x144445a4ebd8c9e 0x13a75fc8b31182)) (q (w 0x2ddc4614ec18caa 0x195450982df1d87 0x3b161a685ab009e 0x3b14763c2df1181) (w 0x1e8c4084ec585c2 0x14dc2ef456b8ad6 0x1d543c581f89d93 0x9f454940418082)))) (q (q (q (w 0x1bbc75f427d99de 0x19c41298c6a9d7f 0x1e7c41e88b50502 0x108c3d282331662) (w 0x15542a4871d1166 0x3a142438ec30dfe 0x22b42d585ef1d6e 0x15547614233917a)) (q (w 0x8cc4588af31166 0x21dc4198875144a 0x3b041bd8879103a 0x3b1443d87c505be) (w 0x17ac45d819b069a 0x3b1443c881d05be 0x2272119c5ab0336 0x2302129c9b50926))) (q (q (w 0x8ce17082df0466 0xa06123823d0d5d 0x196032874b0ec9 0x29ca3b2c6dd1d31) (w 0x168c65c479f8a2a 0xe9c7188830907b 0x365a579c6091ade 0x1da2718c59b0a8e)) (q (w 0x129c35547698c12 0x30bc53a4ec58cf6 0x1d5c2114ecb8b46 0x35d60d38d749d9b) (w 0xb3461a82b1103d 0x2fce5f18bf29d9f 0x1afc16286111805 0x300e0dd83888c23))))))) (q (q (q (q (q (q (w 0x1cac397870b0b1d 0x7360e68b909da3 0x3b4e10c80270425 0x185256bc6d115ad) (w 0x203c2b34b6f96de 0x2af43a445678f36 0x3b561d18ecc901f 0x10426ccc5551b31)) (q (w 0x3b5e1de84ef004a 0x1caa76cc5b509fd 0x3b6e33186690dce 0x2fea76ec2e312b5) (w 0x3b7e39b8a130b62 0x3882567cacf05b9 0x130c36c4ee18356 0x1bb415686670cd2))) (q (q (w 0x19a614e893e8ccf 0x3b6a771c1c10c0d 0x8ae502822b17be 0xe6a502c5451c41) (w 0x265a76dc03301a2 0x3b962bd86e50986 0x19a44ba82e5117d 0x3ba615682dc9dcf)) (q (w 0x3bae11a823b0c2d 0x256a776c25f1525 0x19a44ba82df164a 0x19a645f8ee71402) (w 0x288451a8a1b141d 0x286e1878a92941f 0x24fc77386551401 0x195449f46698cd2)))) (q (q (q (w 0x3bbe326893e9dcf 0x1c72778c5191295 0xf543b14ef38dfe 0x199433486ac9deb) (w 0x288470d4ef78cc6 0x3bee0e9821a9df3 0x39cc77ec7550f15 0x3c062a48bfa9dff)) (q (w 0x2382773cee71ded 0x61c0d0838d0652 0xe9c3b14ef78cd2 0x3c0e2d185e68ec7) (w 0x212606c83a11091 0xe32028c05107d1 0x157447081bb0652 0x278425a8ef71c42))) (q (q (w 0x121433484310856 0x24fa215cee71402 0x10ac11544318cae 0x199421886ac8457) (w 0x2802215c6690cc6 0x8ac4ad8ee705c6 0x1ac4356863f0856 0x25d433486630cca)) (q (w 0xe9c77789ec8457 0xf544e986671386 0x21743ed83fd07fe 0x1214356863f0de2) (w 0x22640318ee71402 0x1ac425789b10966 0x3b7433486630cca 0x280445f89f70456))))) (q (q (q (q (w 0x16410c422b9dce 0x10c62aa8c5c8857 0x3bea331c5a310c1 0x19961ff861900b2) (w 0x199e30c8dc30c29 0x19a62d386870e69 0xf5425f85ad09f9 0x23863a9883a9133)) (q (w 0x242224bc7eb092d 0x1b9467047eb87ba 0x2804172822a927f 0x1c72115c8bf1dce) (w 0x2e12381c703060e 0x154c2f848bf8aba 0xd2c1a387968aa7 0x25d61ae838a92b7))) (q (q (w 0x346a4d8c4b91b19 0x3e45cb49c38b06 0x1014200862893a7 0x101625986b08803) (w 0x96e12d825f0c71 0x33c24f0c3a714cd 0xf7428049ed8b9a 0xcdc6c749f78eae)) (q (w 0xeb412b84d49403 0x8843c8884a84af 0xf6c67d47918cc2 0x11a45384a67942a) (w 0x1e4453387e0970b 0x288425c80070e9e 0x20442b44007905e 0x28c1f645698f46)))) (q (q (q (w 0x28e20980c508f6 0x1c723c8c65f0f21 0xcac73047a38cde 0x299e52a897a9023) (w 0x340468280310201 0x74c49682ca972f 0x136c30c80d901c6 0x29a41c8839712c6)) (q (w 0xcac4924397943a 0x6fc2c18d58925b 0x6cc0df88fa99c3 0x36361af838699f7) (w 0x21326c7ccf311cd 0x1d541554dc38026 0x1bfc4d884229cc3 0x370a76ec5ad0b66))) (q (q (w 0x38826e1c00d0022 0x192c35a4ee7835a 0x1c246f84eef8cea 0x3bde4af896112aa) (w 0x299e4bc881114cd 0x3ac2a785611d99 0x3c161d184229df7 0x22a2666c7071999)) (q (w 0xbac39c4f079a02 0x8ac73e47078e0e 0x2af61158abc9cfb 0x3c262af854d0fc1) (w 0x3c2e33a864b0c51 0x2582782cf0509a9 0x3272786ca0d1a02 0xd7c3a24f0f86be)))))) (q (q (q (q (q (w 0x3c4e23385009e23 0x254a78acd59116d 0x3c5e4f2896d1a0a 0x15bc2bf8e711b85) (w 0x8ac4a989611dee 0x258478789469b87 0x3c6636686249def 0xd6277dc0dd1df5)) (q (w 0x8ac11643598456 0x2561158094845b 0x2cda1abc22b06ad 0x8ac3d54b378456) (w 0xc9611583248f57 0x2d8a5b3c22b16cd 0x8ac5f14b638456 0x30061158c0097c7))) (q (q (w 0x3022607c22b181d 0x8ac5874c098456 0x2ac61158ab0961f 0x31da60cc22b1831) (w 0x8ac63d4c778456 0x2c1e1158b0698f7 0x31ba646c22b1919 0x8ac0064c6f8456)) (q (w 0x2aae1158aaa801b 0x4214ac22b0529 0x8ac00940118456 0x35061158d408027) (w 0x1272493c22b124d 0x8ac6a2449d8456 0x248e11589229a8b 0x35da708c22b1c21)))) (q (q (q (w 0x8ac63c4d778456 0x2ffe1158bfe98f3 0x2ca26fac22b1be9 0x8ac6944b298456) (w 0x71e11581c69a53 0x1ec203fc22b00fd 0x8ac73f47b18456 0x2a0e1158a829cff)) (q (w 0x327a75ac22b1d69 0x8ac5f94c9f8456 0x203e115880e97e7 0xb2a0e6c22b0399) (w 0x6e4451422b96c6 0x2d9446c4f1b916e 0x3c762aa8de296cb 0x279a78fc00d1099))) (q (q (w 0x3c864a9896d19e6 0x337265ec7171979 0x31444074cdd8ea6 0x3c9677b895e9e47) (w 0xb3c4078c51160d 0xab43848f2796ea 0x297c55e87449e53 0x23144618a5f8e12)) (q (w 0x4c4044f2b9152 0x207c0f1822a9e5b 0xb7406c810903f6 0xd7478e810f055a) (w 0x13c45588c31146 0xeb44fb84228457 0x136426a8ce701b6 0x25c2797c4b91b8e))))) (q (q (q (q (w 0x28847978f3199e6 0x1bc442a885314d2 0x8ac2cd85a10b32 0x288479789fc8457) (w 0x1bc442a885314d2 0x166c2d0822b118a 0x30445b183868457 0x228c78d8365055a)) (q (w 0x16e2608c8ab118a 0x288426a83ad1e26 0x21544298a69072e 0x7e21cbc4b90de2) (w 0x1d54730878b043a 0x18241b0863907ba 0x9743f58e608b73 0x211c2dc868f043a))) (q (q (w 0x371c26c80cb13ee 0x214c53487dd105e 0x87630484b910aa 0x8722dcc29d12e9) (w 0xadc37888531442 0x107c21085311e62 0x2c3a10ec599072e 0x279c483897b0372)) (q (w 0x8761158c11043a 0x77419386c51695 0x8ae15681c71e22 0x22aa066c11f0199) (w 0x114c341439799e6 0x195c35a841315b2 0x2a1a20fc29d095e 0xb2a210c329037e)))) (q (q (q (w 0x14c606c80e316d2 0x1acc109868517f9 0x2e344b384af0cae 0x13643f8882f0c12) (w 0xa4c2988f310972 0xab40e3822503ba 0x16641cb8cf312da 0xe5e10e85a5009e)) (q (w 0x288420f83cf0a01 0x16403187f1136e 0x38c5c4889f09b2 0x2c3c6c781870382) (w 0x25ec46284b90842 0x8742d2839713ce 0x876027860d0b32 0x3c74076807f1141))) (q (q (w 0xe5e46188a31152 0x2cec47681b315b5 0xb8c4af441f81d2 0xe5c20f85319e3a) (w 0x8740278599196e 0x22ac0748530872f 0xe5e10e8397128e 0x3c441c587111505)) (q (w 0x1fc476441f9e36 0x107c6f180e91676 0x39ea20fc04f196e 0x3c5452c86910ae2) (w 0x166420f4531916e 0x22aa1cbc397043a 0x1a3e4a3841f85c6 0x1fae4b082e31189)))))))))) (q (q (q (q (w 0x22844188a6918f9 0x22ec0fb8bf318ae 0x1a146188c511506 0x3c443a386d10e22) (w 0x230c45b88a906be 0x241e25c868f009e 0xe1c5fec28317c5 0x363e1af8c118716)) (q (w 0x2cec4a98dc7837e 0x241c6f18f1381d2 0x1a3c3f583970b4a 0x8762cc804f043a) (w 0xe5e14e8c4118ed 0xe2c1c6832706b1 0x2d8c1ac8386920f 0x241e4838283051e))) (q (q (w 0x3892527ca4f1c35 0x31060f2864d0dd6 0x38c48381b311b5 0xe8462088b911fa) (w 0x169402784b91cba 0x38c67f4e2581b2 0x38944f888c3192e 0x12e4564804f01b2)) (q (w 0xe8406c8c409593 0x28344f98e5d1e3a 0x13c10e84b91592 0x23640dc88c69593) (w 0x380446c4e2599f6 0x36445b80e313b6 0x325c1938d449c03 0x236a78ac8b91cbb)))) (q (w 0x108478a80e31cba 0x13c70080d90b32 0x325c19488e69c03 0x36446289f301c6) (w 0x2b24027821d1c02 0x38063498c3c9593 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,28110329535436439895031814),(2,959366238378991749),(3,37726170792566875208543278356156506557366801580036),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(17,792726454290980997),(32,2435177404754204680196),(39,168),(40,113263121064079),(50,21763099804354644795244548),(61,109962438246537),(62,116560313417877),(63,1148539963723473053),(72,544755581855044992760196268165),(74,4422080338314117699579800034803847),(77,47522051017481406482645614444041871364),(81,38551952828461553868751357334133022856),(82,140203706269907),(91,4523514670462009017169062422265996),(93,139101979811997),(102,130869245464508722273484819),(129,8412688192242479177875),(131,15385147564608570695757),(141,2109610786955825245820953133580313),(150,75564874335441879278264467),(151,9224371956933029240979),(162,102763306808172203745714201),(165,837758051981418645),(171,130853695758417),(176,1031423832416821381),(180,16980582629),(187,10330505461644010881041),(192,102762421323924269040902169),(193,14966702223),(227,140202632167596),(229,139104060145757),(230,1148557006153957565),(231,139654017458350),(232,1144044063294881966),(236,7139982645419444634745590923362336),(237,1315106069726666756),(244,99517413433477),(252,161631296610310),(257,12544240884268099248148),(261,8560104494653659848837),(263,1044931881915940873),(270,343025563651673620362058441344113638547520),(273,1121523865598214344),(277,1148539963723653289),(278,12483674284),(280,14020088513049668231213),(281,4685909879624235917343),(284,901327947572963502295234478148),(297,9298059812248247607377),(298,10551960975468025610271),(299,881516070503235683983752314957),(300,1720444884831576111),(301,13208337187768711503919),(305,124825649438156246720233486),(318,144294679032498808326202026140991415001134),(319,1121523864927010913),(320,1071984268623061157),(322,62870599741582824055120008),(326,708130115659372115452030607389),(330,106115355779217),(341,1819486138784964626),(349,126035018141776923609833493),(356,8560149533948669903012),(357,103366241058964),(362,1139516820744831124),(374,15385134050509878435899),(376,130870721258093759498174490),(382,1144052860663316671),(386,1711436584052072507),(398,2040037),(402,139100905914525),(414,1135012671898681500),(415,9408969986663605567636),(417,9002984003701568995476),(427,106115691282591),(428,140200686117036),(432,13208364209916567396422),(437,77078245219249011094184093),(442,1144019871287582878),(444,38388006895679902000398401),(455,80273342496835),(459,8301904127414525755551),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(466,107599010100150317097787465),(469,99135754586070623149162501),(472,963863240198307995),(473,11953940561512800755716),(483,1026937276964864197),(484,954875284611965060),(485,1026932878649892996),(486,1026937276964839556),(495,968391031363379333),(496,12027736550504854511622),(500,113263121064070),(501,117661167575174),(502,117661570228358),(512,8707894637619850805385),(514,1071986468787191953),(523,8560262142083443769477),(525,16980582601),(526,1513259508011958288),(527,105561236963381),(528,1013416031178530973),(529,15053020595190753755202),(531,112709740839044),(533,1044931881915957257),(534,113809252466820),(536,54708505568571484302647369),(537,120406322233476),(538,136901815607429),(545,37480722203628425615786021),(546,703177750449056501326776868884),(547,15053034108739421585474),(554,7564052382712339865754),(567,129661352860747545828704270),(575,125359158239381),(581,484582695740391207023071797774387937574978),(584,33249297426094277889024070),(587,262472305868950137102397882384),(590,539803519761609985081052635269),(614,22885113960),(615,119861130461395),(619,28413151353713249686683668),(628,604184865318429941228973097109),(631,990910679573102740),(635,1148557009039884501),(662,38388006945224996063715360),(664,42374172995028341120635686925890224152),(666,126941712488478997090025498),(681,12986944723789992796192),(691,2150173130585465956269840052797468),(692,2515281263158786803703400460992540),(693,20605184100368234344513846969725632540),(709,1148557009912430780),(712,1135030266232471708),(714,188031454339157),(715,267426484283635822124312592404),(732,106114214789279),(733,2555846082063747991168796903096350),(773,1868003),(776,51177813389013529809865595747207389204),(781,1139538264174731440),(785,12752167047),(788,1062977070777794724),(791,1139531116745236680),(798,13208620918393862373446),(817,4686017986908497043529),(818,484616593549198387544603745687694238883908),(819,881501563393400308432514744324),(820,14093884496543895789647),(824,1639370194458083372),(825,4612122919274128515152),(833,1135037413527748780),(838,1648378493358686254),(839,105565196853312),(843,139654017433774),(848,38387896215219308503482400),(851,104465752768680),(865,1927607717301207090),(867,1022438075987951764),(897,1711436585125765173),(899,1720444882952626235),(905,1144052860663316666),(908,1013430876733251744),(919,139104060407996),(920,1540284404713701407),(933,1751936540138848260),(934,869298093987987615),(935,1787965337157812228),(936,106115489980583),(937,1751958533056086060),(938,1823994134176776196),(939,1842008532686258180),(940,126034501659974905484714052),(941,1878051627853185044),(942,11400650838089163833364),(943,130857723297873),(944,3547445),(945,3726634162791054360596),(946,16711983273),(947,3350799),(948,257522661737839327822798422036),(949,1769972931565568044),(950,3252501),(953,1481701871268823048),(954,3514649),(955,3547417),(956,139649251811423),(957,3350811),(958,3416349),(959,3547421),(960,3547423),(962,3252517),(964,3285287),(966,3350823),(967,32038858743756181790359570),(968,15238812103564413272082),(969,1139542110049312935),(970,1769946542883889170),(971,1819512527466643500),(972,1842030525603495980),(973,14352044320389790793794),(974,15237506058024617959494),(975,139104932864215),(976,14499618272979467206722),(977,14020088513049668321325),(978,14942340130748496445506),(979,124826092304153396034289690),(980,3416373),(981,9298230997419579277484),(982,127555160891473),(983,62871263824369476659413128),(984,139103321989265),(986,3350841),(987,126035018123768025208995866),(988,28412966877236173257998344),(992,188031454339154),(994,3547457),(995,14094852773213029195807),(997,2150183033198643116711202311913476),(998,8265145769249180598430),(999,3252551),(1000,3318097),(1003,3449161),(1004,3481929),(1005,3514697),(1006,1878068121400131634),(1007,80273342496875),(1008,14610298737421724516418),(1009,92368775725188),(1010,1026900988382969956),(1011,900800198816596040),(1012,954843394345042004),(1013,139650057355385),(1015,864771401797632064),(1017,2941269),(1018,3449173),(1020,1711471770639220828),(1022,3800484190580992712740),(1024,1711437685778645084),(1026,3514711),(1028,1134987379439861884),(1029,1143994578694602878),(1030,963850593599782998),(1031,1148555359906676908),(1032,1139514621720789020),(1033,959376134184804486),(1034,80273342496870),(1038,3514721),(1039,80273342496792),(1041,9003024538847128756372),(1042,3121495),(1043,3449189),(1044,3481957),(1047,3383655),(1049,3449191),(1050,3481959),(1051,1121517267924459668),(1054,314466089824205014045408100372),(1057,1008886589873487968),(1060,972894623742074901),(1061,1860053722890649650),(1062,810728206269186100),(1063,657604719426961424),(1064,38386973832971928358617119),(1067,25569468520),(1068,9335065929974743187604),(1069,3088743),(1072,544992186069606473),(1073,75264671878220008560951321),(1075,15385147558010427047996),(1076,9335065928324669931654),(1080,1589840494832894014),(1081,1031448024021803144),(1089,3579091739248268337184),(1092,991299),(1093,73752887527039391577047177),(1100,12618144960200965808201),(1106,8117535783463230546077),(1111,1117012568181407864),(1119,12987070831177568067609),(1128,8449622214435878797445),(1136,1643872141999194156),(1140,106115624206397),(1145,711649014467035166),(1155,1148524019999645856),(1156,13208413748962578186278),(1157,13208413752811003355174),(1158,1139529467276435661),(1159,139103590383803),(1160,623995531359193124633513787540),(1161,1031442526463713481),(1162,1031427681311695017),(1163,14021056788617746849869),(1164,1878069770868924493),(1165,9408974512256620175567),(1166,37783433336941040001228877),(1167,1031442526463664276),(1168,140200484135007),(1169,959366238379032733),(1170,9335079442970970595496),(1171,1139548157161939118),(1174,9335079442971306139816),(1175,9335178535360200933549),(1180,563003285842878496),(1181,1013431976446206112),(1183,9335043411426850447508),(1189,8302007721203017785480),(1197,14905541226988472623148),(1202,484579372508127609298420768501293839138852),(1210,106114684551327),(1215,900818887359651892),(1217,9371972920119111884869),(1219,1067469673342738564),(1220,8560194566646207381637),(1221,1098977826223325317),(1223,1139510222869659781),(1224,586853704731496090487578239174),(1225,109959283810405),(1227,9003002018649834406021),(1228,8412670170691841892436),(1230,1116972980930379896),(1232,810733703222796349),(1233,1013431976714764495),(1240,15385147574503235821645),(1249,1139540463197888669),(1257,8449599696438547423365),(1264,107598235323379625314820132),(1270,140204712927391),(1275,1012738319093439253098075930628),(1280,9335178535359395307677),(1282,8154005873315648503840),(1287,124826276812127629019258942),(1288,846776247090651269),(1289,1720444885033271358),(1290,188022797295701),(1291,6383316631413488566420),(1292,38386973864499874327928857),(1293,20771337592410081520240230993746149422),(1294,3416421),(1295,9408812373322977894598),(1296,3383639),(1297,12654934849062871531528),(1298,3416445),(1299,14056855885013754445856),(1300,37783433354953239219109920),(1301,37783433323428041827393568),(1302,544759509646406076895413289100),(1303,2576121061608684877563108461281288),(1304,188022797295667),(1305,12544348973408069525524),(1306,3383679),(1307,3137917),(1308,1013431976379097248),(1309,38388006873161902319960095),(1310,7969952822025367494789),(1311,134702322122872),(1312,9297884160865784561694),(1313,8006697641899207491636),(1314,8006751685094735937600),(1315,977347095474798616),(1316,977347096280104984),(1317,25703686248),(1318,1148557009576755388),(1319,1535784103621312585),(1320,9150310206077084893214),(1321,1148523470914060318),(1322,1148557007965880501),(1323,1148557007965921461),(1324,1013431975707672733),(1325,3137889),(1326,1724931989905735712),(1327,1148557008100360373),(1328,1540285504695230534),(1329,2941271),(1330,136903694819497),(1331,66498004443749719185293340),(1332,3416405),(1333,1589821251701587988),(1334,29319661241973535297241117),(1335,29319919527919614859722784),(1336,1720444885033402462),(1337,16980582616),(1338,14093884498193632993367),(1339,1148541614803321039),(1340,1139528917520589001),(1341,1148557009576886460),(1342,8412724170455587283040),(1343,16711876809),(1344,9261116804849248575636),(1345,106115355779241),(1346,8117540287063462060180),(1347,106115489931424),(1348,136905640345652),(1349,139103590645948),(1350,139104060145843),(1351,139104663568468),(1352,139104663273524),(1353,262470492037476332793191841836),(1354,140203773083820),(1355,1103491867922202676),(1356,1098981675319402643),(1357,1098995419684708499),(1358,106115624304809),(1359,968384434159108228),(1360,846776247359185044),(1361,1139548159443738805),(1362,574473094970082794893888102536),(1363,139102516584605),(1364,10330505459994743439377),(1365,9335151500565008490670),(1366,134153036538004),(1367,9150490364358582894712),(1368,105015844151461),(1369,2924885),(1370,12986944727637813362705),(1371,7969952819276588228755),(1372,139100368904340),(1373,1148548759816749222),(1374,17114325164),(1375,29319845709414273399390228),(1376,3514709),(1377,1134960438653132824),(1378,1044941227764777096),(1379,3449209),(1380,23020803056258750612968291050333446517525420965909),(1381,12752216230),(1382,1720444883154198590),(1383,104465551442088),(1384,9335052421375286984858),(1385,9335065933273479381197),(1386,139654017376430),(1387,139104060407987),(1388,8560158544446727987336),(1389,106115624149152),(1390,1062977069368320169),(1391,1139538263033618601),(1392,140204176031934),(1393,703187724824897537175839735820),(1394,1071967223843987592),(1395,905329639316308104),(1396,1697925787183448124),(1397,14020097521897922011165),(1398,7969952819276588228756),(1399,38388007008281438160666684),(1400,8560320698775009566884),(1401,2231322579063421594970869566349365),(1402,86867928686625),(1403,274854729019115366590001463342),(1404,3449175),(1405,4686022481711024578591),(1406,257520848017045989606124191776),(1407,257520848090832965900962103304),(1408,140204713033950),(1409,262468981064678267941168398340),(1410,1720480069539831902),(1411,139100905971886),(1412,38388006895683748747452445),(1413,37783433305411993916112928),(1414,37783433305410893599178784),(1415,12953493664),(1416,136901345706132),(1417,38386973855493775927328800),(1418,12581147876616525348872),(1419,8560081976655388745861),(1420,1139531116677685405),(1421,75864781090713550014890016),(1422,139100368904339),(1423,139100368904325),(1424,9335151503865624019122),(1425,12544222866021097578525),(1426,16712007861),(1427,1711437685778513980),(1428,12953321629),(1429,8412616123095850721344),(1430,981901280825409620),(1431,1544788004811014176),(1432,136904768676053),(1433,140204578291884),(1434,7969952817076222886035),(1435,106114684543133),(1436,12544240884268099321929),(1437,810733700538114069),(1438,9187469459386929922181),(1439,12581242475300793319484),(1440,114860497212360430753120276),(1441,8412616116498780954676),(1442,1071984268623085677),(1443,14020088513049064480837),(1444,1531305793096949828),(1445,134153036538020),(1446,1720506462113882234),(1447,66497856896837421320347788),(1448,1711498158918287452),(1449,1099004215777730733),(1450,257520848017045989605989679112),(1451,9003056068993060470853),(1452,900825483422638105),(1453,37783433282889047305846804),(1454,37783433354950489835978772),(1455,15200680126069894455316),(1456,13134635782615975370820),(1457,106115557138606),(1458,73752740007131645353918492),(1459,103915996954781),(1460,7084401004151520624668),(1461,1711436584052219964),(1462,9408830389920510238877),(1463,267426484283635815526437519368),(1464,7379400237759766667285),(1465,1098981675319574661),(1466,1098977826827509908),(1467,16980582632),(1468,9335097462319832473764),(1469,864776896871931929),(1470,1720444882952634419),(1471,2793753),(1472,12544222866021097775172),(1473,12986944728738130296861),(1474,14093884498192559104071),(1475,140204176163009),(1476,27808430166941764950327304),(1477,7121298999746992791697),(1478,3800443658184346378260),(1479,1126004373065261210),(1480,140204713033918),(1481,8560320698775009263749),(1482,3579091736498750930976),(1483,9335007370533055725714),(1484,12986944727638283100185),(1485,1126034062429560979),(1486,97318054715526),(1487,4686035998005518393373),(1488,136904768684213),(1489,623995531359238162279860240532),(1490,124807187701924),(1491,14093884496542821785631),(1492,1535796200598110268),(1493,37783433282890147018801172),(1494,130857454641328),(1495,12618144960200697258015),(1496,9187528000683587739782),(1497,1062977070509400240),(1498,12544222866020157857817),(1499,12544348967910376710169),(1500,16711876789),(1501,116558702747780),(1502,1148555358497333441),(1503,136905574064343),(1504,1139516820744937641),(1505,12544348966810663755796),(1506,2150128559605231334346751075393563),(1507,27808430103891370167140360),(1508,136905574064341),(1509,16711950549),(1510,14362591365),(1511,16443228326),(1512,3121509),(1513,1607853794636169276),(1514,389300641935232441916208542080817074249745),(1515,881516070503235676836121051156),(1516,136353871331448),(1517,1148555359034204353),(1518,423388948346871828),(1519,869298644079460476),(1520,106390158035979087915786269),(1521,106115557081245),(1522,1148555359033999519),(1523,1950076232515354632),(1524,841868142865338988141386137620),(1525,37783433251362199170162708),(1526,38388006841633956014825492),(1527,38388006841633956014825497),(1528,9003038032051945513128),(1529,1013416030843027613),(1530,257515709381291294091886362632),(1531,8302007728900270194847),(1532,9150684042235256815736),(1533,314470321470415540720478142508),(1534,869298643810984093),(1535,140200686035104),(1536,106114684551325),(1537,7121298999746992775313),(1538,12581165904211053658180),(1539,703177750965524787600768081940),(1540,106115489857695),(1541,1013428677844263072),(1542,106114684674208),(1543,869296994342117521),(1544,869299193029853341),(1545,999917878962176135),(1546,8781442908838572581009),(1547,1130537659506532500),(1548,12953551008),(1549,4612231011163079073852),(1550,4686036011203080978492),(1551,140202632265903),(1552,544992735825420370),(1553,513186355233304162831088211282757472034886),(1554,38388007003775638906044445),(1555,544992735825420373),(1556,1013431976714756297),(1557,75564874335441879278280861),(1558,614083549154545128489636921413),(1559,210562785665109),(1560,140200686010534),(1561,4686036011203080994878),(1562,103366240837765),(1563,139105000005820),(1564,38388007003775639040278559),(1565,124806717800596),(1566,1071982620496699568),(1567,3166850113202627131669033295454382120826470417),(1568,1031432078955454612),(1569,9261364533069014925476),(1570,15348186522466875359270),(1571,8117540287063193264261),(1572,38388006873161902521286687),(1573,14020088513048594579485),(1574,9298023808193663434908),(1575,1031423832416747653),(1576,16040476847),(1577,1013431976714305681),(1578,140204712542383),(1579,13208364209916567396390),(1580,37783396443444095414935572),(1581,37783396443445195127889940),(1582,54708505568571483967103049),(1583,38388006850642804872568861),(1584,314474552120375782775898505247),(1585,130870905739045294737457183),(1586,11946737727),(1587,8301827554674377588872),(1588,123314344747336099095494722),(1589,13208332683068834390054),(1590,4686035992509906690079),(1591,140204712632501),(1592,7859218307238809895077),(1593,1031430430090764457),(1594,38388006850642804537008153),(1595,1013416030843011231),(1596,1148557009912299701),(1597,139101174472878),(1598,12544348966810663952413),(1599,1135011022027219100),(1600,140203706007731),(1601,1116958684124618823),(1602,103372307702594992545087561),(1603,16711950537),(1604,14093884498192089227295),(1605,140202632265900),(1606,1148539962448511135),(1607,9298185943824139460677),(1608,14093884498192089202719),(1609,136901815607460),(1610,36573843403010711197311001),(1611,1031427680908943508),(1612,1032498818955718821412696924228),(1613,16711868629),(1614,140204712902846),(1615,981897982156251301),(1616,869298093987987519),(1617,64079746868077093224218708),(1618,12986944727088862855199),(1619,8458606640825314068308624958464037),(1620,8438113818589674278390267153891401),(1621,38388006895683750760792096),(1622,4685909893919564873760),(1623,136353871233054),(1624,1531277205727518788),(1625,12987079838376621506589),(1626,12987079838376621940768),(1627,106115690905630),(1628,314466089898014508338383159316),(1629,77078171589914098054824056),(1630,1022576255403432186992227033138),(1631,1139544860908814523),(1632,139104932921560),(1633,9335178535360200810684),(1634,9408812373322977894601),(1635,981897982156210240),(1636,37887298265750795507885342006801834129),(1637,9408708775685859311775),(1638,1720444882952609823),(1639,140200685936800),(1640,118210385412126),(1641,1144032512651067518),(1642,3137817),(1643,14130629332913497563162),(1644,12987070831176964505632),(1645,208924121587772),(1646,262462633392378466706752110620),(1647,208915598762076),(1648,626472621581253276056335949981),(1649,9408708775685859303581),(1650,1711436584052023325),(1651,186923151433795),(1652,72241877984119475637133508),(1653,140202833731774),(1654,247610980104290664207699984388),(1655,262470492148165809933201719312),(1656,140204712902815),(1657,140202632290485),(1658,138552894587004),(1659,1139538263033618577),(1660,70126147096801536703266948),(1661,869283249305419806),(1662,886471457437845056170932953120),(1663,869298644079050780),(1664,139101174407316),(1665,13134568226422474448964),(1666,139101174407332),(1667,140200686092464),(1668,210015244607582),(1669,134702322122836),(1670,9003002018100078477460),(1671,8560194582591139094664),(1672,115465402853049207104331808),(1673,108312969494662),(1674,99135754568056224505602065),(1675,38388007003775639711367199),(1676,76170185763930494244798588),(1677,1139540462862344349),(1678,16980582569),(1679,1603340298196131908),(1680,140204712902863),(1681,1148557009576493229),(1682,140204712566957),(1683,8449581680390569533588),(1684,8043748802220925706372),(1685,1126034062563754162),(1686,269902968788186869195566759980),(1687,1837529677708247086),(1688,8560262138234951237713),(1689,981902380337037398),(1690,106115489988783),(1691,106115489988767),(1692,1711471770773463132),(1693,1148548762098712766),(1694,127550798798929),(1695,65289853509026811628535944),(1696,140204712902837),(1697,1531274456948449348),(1698,140202632290476),(1699,117110941851805),(1700,9408839395470833492175),(1701,76472970796824789261975684),(1702,106115489988671),(1703,106114683756605),(1704,1117012568382709880),(1705,76473708657583836319948920),(1706,604183655912936430039030988932),(1707,1540287703248609299),(1708,74961702850860256048349344),(1709,7708157486397782161131526119137362),(1710,1148548761964232863),(1711,9372080983420290474079),(1712,140201625632927),(1713,9187509969790390550692),(1714,38388006895683750760775712),(1715,38388006895682649101434911),(1716,108202919607636519910301769),(1717,122408425186410819356295234),(1718,119688342092277903713206338),(1719,108202919607636520111628361),(1720,9408979022453182972082),(1721,12987070831177568526368),(1722,12987070831177568362525),(1723,12953534641),(1724,8154415732221310812292),(1725,574473094970082798742581878982),(1726,5132024102819174754963721633185968),(1727,8302034751047723122833),(1728,109962438058089),(1729,959366236432547868),(1730,869294244891959444),(1731,106115489857681),(1732,1135037413527748773),(1733,7674633752568625479820),(1734,140200686092448),(1735,1148524019194265757),(1736,70125667467949770584162437),(1737,9002984002601856114836),(1738,73752444949314404689027219),(1739,29319919527918515347783700),(1740,106390084249006641368277023),(1741,1860056473280561214),(1742,12986944728738600050713),(1743,7969930299079227113607),(1744,13208945174268498190374),(1745,2941209),(1746,38387896273767753061204000),(1747,140204712829133),(1748,1121499673456427156),(1749,139102986346669),(1750,1589840495839526974),(1751,13208945174268498165830),(1752,1067478469435760772),(1753,12027664488512367419431),(1754,15680200877151237996552),(1755,13208337187768711651407),(1756,1765480330611507246),(1757,7674638256168252850309),(1758,12986944721041146249247),(1759,104465551450281),(1760,1148538315999994054),(1761,76471199486013560220024884),(1762,8560104498502151766149),(1763,1148541612990996637),(1764,517288685845201991186849101755144972238886),(1765,23690420328),(1766,4464580493531580956704),(1767,14020088513050138124341),(1768,131405062922374),(1769,106114684551231),(1770,1697910392141611040),(1771,16711852233),(1772,1121518367436087431),(1773,12986944728737324933137),(1774,1121530463204942039),(1775,122609909424262),(1776,9335151507164830122148),(1777,4464580490782332067860),(1778,38388006850642802590851092),(1779,1071984268623028369),(1780,8560262141533687939208),(1781,8818611126460476784800),(1782,76473782561664169179316385),(1783,206716307038281),(1784,139105000005852),(1785,139103590645979),(1786,16980123808),(1787,140202632405182),(1788,63140865368410444705342629295335899156),(1789,140200685994144),(1790,99135754586077220420763656),(1791,1044961021591658672),(1792,9408870925615087616175),(1793,3579091739247999860768),(1794,1540287703718486089),(1795,1860043277261791305),(1796,188024743510103),(1797,9408852908468268695711),(1798,16711876821),(1799,37783396443450693290033181),(1800,1148557009576534206),(1801,1062977069368484009),(1802,3579091736499086139412),(1803,314466089897982970494594555924),(1804,206716307038309),(1805,1540287703248683081),(1806,36573843403010710727557149),(1807,1013431976714739913),(1808,4464580493531446640672),(1809,37782510954696409709248544),(1810,869283245211238428),(1811,161631296610313),(1812,4464580493531580956752),(1813,36573843403009611350540319),(1814,6973441285742484324444),(1815,3468402264857574285341),(1816,29319808824936074953621524),(1817,140204511576223),(1818,27649843304),(1819,8154005873315648618528),(1820,9003002018649833898131),(1821,52896666541324006669254792),(1822,604181237950603200797040853126),(1823,1071986467646464175),(1824,1139534415481462938),(1825,188022998655063),(1826,999919528296767623),(1827,16711876777),(1828,38387453493361538668937248),(1829,9187523506980572004552),(1830,7563957791726800871560),(1831,1148557008569802909),(1832,1148545462221480112),(1833,129757943029936),(1834,1013427027637182621),(1835,1062977069301235887),(1836,12986944727638752878617),(1837,67103352950441144154128518),(1839,206716307021897),(1840,19949416080169151068422148),(1841,9003074085041039106244),(1842,1148557008301646017),(1843,8560302678878136598664),(1844,1648386740299874343),(1845,9371954918370355814558),(1846,125906229428372),(1847,1261083214357930004),(1848,140204712927439),(1849,108209708009455645025157126),(1850,125906229469332),(1851,38388006954232195318456352),(1852,15385147560759206117436),(1853,119860593524760),(1854,140204713033900),(1855,9335178535359059845294),(1856,792726454291046533),(1857,14020088513049064284205),(1858,12986944728737324982289),(1859,235851553103957),(1860,37782510954693660796141600),(1861,4612122919274128515104),(1862,3800484194429417627686),(1863,995347200534552596),(1864,589330793883514454853947883652),(1865,37783433305411992103944221),(1866,136905574064329),(1867,6973648475517619445893),(1868,16712106153),(1869,16711590057),(1870,117110136447109),(1871,106114818891945),(1872,37783396443450691880722449),(1873,8449599694789079015572),(1874,1144031963700273247),(1875,1026887242541203529),(1876,8560081978854747472005),(1877,194070111248454),(1878,12618721501774017650773),(1879,1720444884026613847),(1880,1540281106178916383),(1881,2576128491667288936085707345477676),(1882,1013429776952729733),(1883,1585320401457225760),(1884,129757942775889),(1885,17614238560735380151456110419145769004),(1886,1121530463003541673),(1887,1121515609998917656),(1888,2040041),(1889,136904767930392),(1890,1139541563179376841),(1891,136347495440437),(1892,9371954918371362455710),(1893,4686036005155297222741),(1894,262470492037476332790507159556),(1895,73751411787505796151033880),(1896,626471413061271037147977580700),(1897,1044931881915957381),(1898,17614096571487847391846150224063021060),(1899,66498890031625530464845957),(1900,1540300897388216351),(1901,896324638145159302),(1902,8458775002182810373307018299220034),(1903,519972560685230346670207241320874834755615),(1904,36573843403009610880327697),(1905,8302025743848535761041),(1906,9335065929974877429893),(1907,36573843403009610880655385),(1908,12752167078),(1909,13134550210374361653293),(1910,2251609936497372893390938420232236),(1911,1139536613766406320),(1912,8301994210404135673992),(1913,1711437685778645052),(1914,3800421139085892550676),(1915,9335052399378812108852),(1916,1860043276791988297),(1917,262471398990104467994314973190),(1918,1328598175166021636),(1919,7261360160768925103073702306693124),(1920,21104030009139818081447655068085469228),(1921,12987079838376689066064),(1922,67797524066767048029186841210625007682),(1923,1139516818529353752),(1924,119688268305299409180672066),(1925,1139536613296603300),(1926,9371815265544851914804),(1927,140204712902849),(1928,140204511576257),(1929,631407757347929373710959714325),(1931,8264880003536931782708),(1932,9261364533069216522436),(1933,869283245211238424),(1935,65894058146388948185825332),(1936,8265141213414830899252),(1937,9408965499556451442860),(1938,8191165085937522180148),(1939,631425893818105602715646574740),(1940,9408979022452914299028),(1941,8191345229922616901656),(1942,76170370343991457789018236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720959,get4 s2720959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x378a72ec1fb16c5 0x1a4c5f14ac99592 0xd9414e874719c6 0x228c07688a119c7) (w 0x23b278ac04f1152 0x3c5459d80e919c6 0x338e02785990b4a 0x1d1c356867906b1)) (q (w 0x6fc298829d0c9a 0x22a407688a1116e 0x1bbc27c84d11172 0x1fac671804f0b32) (w 0x3c7a298c21d1592 0x3c760098f158022 0x13c6718f130a61 0x189a298cac90fd6))) (q (q (w 0x2b2632681e10cf2 0x18a2298c5311bc5 0x19340f08ce38cf2 0x24ac06c8e749e27) (w 0x874298896f0d1e 0x14c65d98966843b 0x322a10ec21d1bc5 0x16647874f1f957a)) (q (w 0x2a0c1c14f2f843a 0xabc0d98f3186ae 0xb2c16788e703ba 0x3a946f180d901c6) (w 0x33844734f3389f2 0x378c46284d101c6 0x1b9c1958f3313ce 0x13e479788c50fd6)))) (q (q (q (w 0x13c10e85990dde 0x338618f8a828fd7 0x3cbe00680130fc5 0x3032799c32b150d) (w 0x2a1c18f8c7b1506 0x38c55c88cc981b 0x378c34788ab01b2 0x307a10ec21d0fd6)) (q (w 0x85a1b9cb0706e6 0x31bc55647eb83ce 0x5d41d84c1f8dce 0x8b415982ff05ba) (w 0x228c07488ec8763 0x255c06d89f69e6b 0x1c8a79bc4b91152 0x2b845ba4f39861a))) (q (q (w 0xab445181c706e2 0x3642d2859905ca 0x1c7a79dc21d1bc6 0xb9479b88c3061a) (w 0x26c477388c29e7b 0x1bf479e84230872 0x289479a83710e8a 0x8467388531442)) (q (w 0x1bc442a8a6909aa 0x166479d8de30972 0x8742cd85a10b4a 0x10e610e82e5118a) (w 0x3cb2673c2e112c1 0x2eca773c00d0022 0x77414982cb0496 0x2ce44588657038e))))) (q (q (q (q (w 0xab445b88c51172 0xb9410e4f2d9cea 0x10e42cc804f1e5a 0x21545348de301b2) (w 0x254a21cc4b90de2 0x22a2796c8b701d2 0x3cf61728f3b85c2 0x22a221cc439043a)) (q (w 0x2d9c5084f3f85ca 0x43c08481fb1012 0x3d06156837105ba 0x2c1a7a1c0e91185) (w 0x19d43144f458d26 0x3647934f478c9a 0x1b9c46287091bc6 0x8742cc82e5055a))) (q (q (w 0x182430c4f278872 0x228407688a89e93 0x33c479a4f4b9676 0x3cd66f185a50b32) (w 0x35ba7a6c3250e5d 0x2d0c4a684d50fe6 0x2eca3f9c60d0972 0x255c3f98f4f8cae)) (q (w 0x370c55e867d0526 0x1a1438a892912a6 0x3cd45808c9d05c2 0x166410e84391e4e) (w 0x87610e8f2719ce 0x23921b9c37314a9 0x3ca221cc9051e82 0x295c53347f38dce)))) (q (q (q (w 0x295619b8a5494af 0x295c52a82e51141 0x16942a2804f0872 0x10e610e85570aaa) (w 0x295614f86570431 0x22dc2cc82e51e41 0xb944774a578872 0xb944664a679146)) (q (w 0x6d46e1c8a119cf 0x8742b18e2514ce 0x36361948d8c9e43 0x207c793c2e50fdd) (w 0x4240fd8b671422 0x299c1b8810f05ba 0xab40278f211b1a 0x22844838ce694cf))) (q (q (w 0x158c0278f2114ce 0x3c8c1d84907843a 0xb2c36281dd157a 0x36fa533c2ad155a) (w 0xccc5b48ce7957a 0xa4c1084d8d855a 0xb740248abd03ba 0x339c5b34f2183fe)) (q (w 0x299e1568a670666 0x3c41568f21022d 0x5942cc804f14ce 0x13e421c8a57120e) (w 0x13c1158dc31ab2 0x8742a28a570ac6 0x134427c86ef0b32 0x2af45b38aa08873)))))) (q (q (q (q (q (w 0xb944bc490786de 0x13c7958a5f0456 0x8742a285990872 0x10e679f8f248457) (w 0x8ac10e85990aaa 0x297e172894694af 0x363c52f4a67837e 0x254c49488a914ce)) (q (w 0x8742b188cb14ae 0x166411584390456 0x10e617188b68457 0x295e10e85550456) (w 0x299e14382930459 0x22aa550c657042a 0x33c44514d8f85c2 0x16942cc82e31186))) (q (q (w 0x295c11584390456 0x2414087880894af 0x6d40df88ee9b87 0x22846e388aa9e47) (w 0x3cae171822a9e53 0x8ac79582e11e51 0x22aa52bc04f14ae 0xb8c17088c31e1e)) (q (w 0x8742cc8a570ac6 0x12bc2fe422b8456 0x250c787892a94af 0x1bac0f28b4a9e53) (w 0x279c0df8b0e9e57 0x8742b188e70aaa 0x8b279ac22b12c2 0x39ca7a0c36d06ce)))) (q (q (q (w 0xb944624f518c12 0x8ac79a8f5392f6 0x3cd611588c505c6 0x43c4738b1d1015) (w 0xcac5b98ea50aae 0x2e5a7aac6e7055a 0x3ccc0df8f57819e 0x25847868f5513ce)) (q (w 0x3c364bd8a0d09a2 0x3cce0df8331150d 0x3c324bacce112e9 0x251410e84f905c6) (w 0xb9411588c51e6a 0x876613822b118a 0xe14141828f0761 0x3d2c5ee422b86be))) (q (q (w 0x11dc23c87408763 0x9a4583447787da 0x129c762872b0d6a 0x2d2a670c6e70cf6) (w 0x371c4a34f0d83ba 0x3dc40f4f3592a6 0x1eda7aac8a101e2 0x12141ff4f598e02)) (q (w 0x3d7615a884c9eb7 0x3d7e25786570d65 0xe12066c2a70199 0x12410842a798f6) (w 0x3cbe0088f2e9ec3 0x230a7b1c3550459 0x309a7b2c8ab1e0e 0x185a7b3c21d0b46))))) (q (q (q (q (w 0xe5a7b4c1d30cd6 0x3dae45b88a31e36 0x19bc30782ed0631 0x13544008c1d0766) (w 0x21545128a690dfe 0x35440a42ed8de2 0x23741948a1102ba 0xe41eb82ed0a8a)) (q (w 0x1eec3e489f70e9e 0x1e943cd8edd0fc2 0x16cc2d684b90726 0x3644298a211362) (w 0x2edc71280e701b6 0x29a402786ff1ed6 0x16d47b386f110aa 0x288425c8501043a))) (q (q (w 0x25c2176c6f110a6 0x3b7406d80e713ee 0x12e417689631156 0x1bc44298a2110aa) (w 0x389458742ed843a 0xbb462d85b51ece 0x4a47984319843a 0x1eee08787ee8767)) (q (w 0x1f26508815d024e 0x3acc4b882a913ed 0x1c741288cbd0cde 0xebc3e4830116d2) (w 0x1bfc25c8e7512de 0x23bc2a283911442 0x1eea154c8cd0b6a 0x3c8c15480f101ee)))) (q (q (q (w 0xc644b688ef119a 0x136462d83911dba 0x13c25c82ed09b6 0x289453485b51ece) (w 0x214c37f88551362 0x572154c21d0de2 0x39c79b415d8766 0x252476e88531442)) (q (w 0x87437888551152 0xa3c0ae42ed8552 0xa0c63b415d8706 0x213218ccbe3065a) (w 0x57c01587c9819e 0xe0c0ae828f0766 0x1514087835d0632 0x2edc46582ed09b2))) (q (q (w 0x251c45488ed0372 0x13c25c82a912a6 0x215453485b51ece 0x29020aec21d0de2) (w 0x4246e1415f9a02 0xb2c0f182d5120a 0xd6c0fd8ee88553 0x57e0af82a917be)) (q (w 0xa7432b8ce91ebd 0x33ec2688f568553 0x5740af8b0f1482 0x13c7b3821d0b6a) (w 0x43c08487ee82bf 0xa1c74042d5931e 0x7ec067810105db 0x33c3f74319960e))))))) (q (q (q (q (q (q (w 0xece1568b73021e 0xb541d983370631 0x57c4bc88ef0dce 0x8742da804f09a2) (w 0x25d4543415f82ba 0x257c47683198372 0x13c0af8953128e 0x57410e85b51ece)) (q (w 0x305c551415d984e 0x8b20afc6e70656 0xa1c21543b385fe 0x3c12215c11d03f6) (w 0x86a4bacefb0eae 0x79463986511506 0x3ac06e897497bf 0x3ae386822c81bb))) (q (q (w 0x2132147c28f06ad 0x7fc5734975821e 0x31de1ad8f62982f 0x7d265ec66b16dd) (w 0x370e10882190c9a 0x36fa1d4c3a91da9 0x7a476acb671e82 0x210a774c2ad1422)) (q (w 0x1d5a77dc109021e 0xaaa782c0db01ce 0x2004307884b0196 0x8426987cb060a) (w 0x2282155c7a50dfe 0x2372182c81f1dd2 0x39c4fb88151dd2 0x13542b1830501b6)))) (q (q (q (w 0x16b451084b90556 0xc12155c3930b66 0xaac307cc5b05ca 0x3b740278a2514d2) (w 0x214c51085010726 0x1bc442a89b10972 0x42410e86ff02ba 0x3c1418242ab821e)) (q (w 0xaac1eb860f01ba 0x16cc2d6804f14d2 0x288428083931dba 0x1bc442a84b910a6) (w 0x43c084821d02ba 0x228c172815c81bb 0x37610e85b501ba 0xaae0878109103d))) (q (q (w 0x228c182c8c3131e 0x57406e82e507af 0x37610e85b5009e 0xb94451810f1ea9) (w 0x87406c85b518b6 0x2c1c0fd8aa08c1f 0x78c0128b730646 0xab43ab80c90202)) (q (w 0xe4421188b10dce 0x134400b8bba8f97 0x1f2c1ee88ba9363 0x22ea3e5c5b30b5a) (w 0x134428087cb1c36 0x230c4d88a210972 0x15a409e82e5043a 0x11042d188530c1e))))) (q (q (q (q (w 0xe442d985ad1bc6 0x29a425c80d909b6 0x37410e86f110aa 0xdea06ec04f02ba) (w 0x374613460f9dd6 0x29a4304825681bb 0x3cfc0ae4257943a 0x57617080dd81ba)) (q (w 0x1f2e46183191155 0x2cda301c49f0c05 0xb8c06e49b1853a 0x22ac4d888a098b7) (w 0x21545348c7d18b6 0x26c625c80dd0de2 0x26c2791c2e3103d 0xb8c45149b182ba))) (q (q (w 0x37410e85b51362 0x22dc3e588a281bb 0x16d42d1815d18b6 0x309c02780dd043a) (w 0xf5451184fc81bb 0x19d43718f1882bb 0x16e210ecdf10c9a 0x26c62f189051482)) (q (w 0x288e4618f331141 0x242e0fb890b1175 0x290676981f50425 0xe22613c49b0d2d) (w 0xebc7304c5b9aee 0x1f7c4f580c90c2a 0x237c1808a111e56 0x198432d85630e3a)))) (q (q (q (w 0x25644ca865f0442 0xebe31c89f48443 0x87c3c8878903f2 0x7e6417865f0cba) (w 0x7e428083dd13e9 0xb944b941f99442 0x378c1108a030632 0x22f40fc800301b6)) (q (w 0x16d44ef8901021e 0x1f7451a87350b46 0x21544298a1d144a 0x197433084b90de2) (w 0xe06e893d0cbe 0x197c32e81f7075d 0x25cc17288bc83f3 0x214c41781f91862))) (q (q (w 0xab40018a070de2 0x2ca2001c0dd12b2 0xb8c45e4221837e 0xe06e8003075f) (w 0x3765438bfd1801 0x31f42b18315167d 0x1e2615689108cbf 0x1b841678b751da9)) (q (w 0x4244ce4791855a 0x3ba43c88911821e 0x1fd459c894c932b 0x358c435807112aa) (w 0xc0411f8b270422 0x23c0ad81590a8a 0xb747a0817f142e 0x5fe0878109109a)))))) (q (q (q (q (q (w 0x285e70d8a6318d5 0x2cfe6438a87929a 0x7dc4ab876512aa 0x25740da84b902fe) (w 0x285c4aa4bfd8006 0x2ff26b1c9570eca 0x378e00180d9132a 0x193c0f38b5707f5)) (q (w 0x18243ab895500ba 0x200c3ee8edd0fb2 0x255c4bf8e1b0ffe 0x257437f84b907de) (w 0x1be25abc9490006 0x2132730c6590a3e 0x39c06d810f16ae 0xc4ae8e61129a))) (q (q (w 0xa8c36586d5056a 0x3644ca88a91bc6 0x1ff447f4b578006 0x39840e988fd11ea) (w 0x23b43708b111cea 0x38c4604de39206 0x285c40a4ed591c6 0x4240fb87e70fca)) (q (w 0x1e2473081e3021e 0x39d476a86e11622 0xddc6f18b571e96 0xc06c85b50e2a) (w 0x38c46c4b578972 0x254c47d88b70f22 0xc06c8b5713c6 0x257a5abc5b50b46)))) (q (q (q (w 0x26544ae8edd9a3a 0x2ae44824f198006 0x3c6678c8f3191da 0xc1408480e30029) (w 0xab416881e3021e 0xf5a182c0d9147e 0x3d2c18288c701c6 0x16d45ab8f1901b2)) (q (w 0xbfa182c0d90006 0x2d5e4ce822d01aa 0xb2c50886c503ba 0x7ec0ff8b67155a) (w 0xab4505890705ba 0x26dc3fe89fc9e33 0x7ec16e836f13e6 0xb3c73081d316ce))) (q (q (w 0x39d478c86e11622 0x386a79bc003055a 0x255c4bf836114c6 0x147c5324f6387de) (w 0x25543428f629ecf 0x3a6436286dd0e82 0x25747b3894d0972 0x3cdc4b08f6b8006)) (q (w 0x3dbe75289e69edb 0x2d9c0fd82dd06de 0x3c643708791059e 0x3af44aa4f71855a) (w 0x13e41f78a170a42 0x3dce32c86f49d7b 0x255c5708ebd129a 0x12e426882dd03ee))))) (q (q (q (q (w 0x25744b088ed06e2 0x1d1275ecf6d0006 0x23b41b88ebd0da2 0x3dc44b089530b4a) (w 0x166400184f91eda 0x1e2410486f49d7b 0x23123c4cb110dc2 0x71c7b6c8e701c6)) (q (w 0xab476a86e116ea 0x3d2c2cc80d90006 0xc1606c83051d7a 0x2ae450484b918d9) (w 0x378a7b8c00301b2 0x3ba44884f75932a 0x3b540018f711206 0x39644f24ee98006))) (q (q (w 0x134c6478e611186 0x3cc44f886b70c32 0xb741a28a130e72 0x2ae43c88b6703f6) (w 0xab437082cf1cea 0x134e06c8b1103a6 0x188c798c1090029 0x2c9c5d18de30ac6)) (q (w 0x78c25c871518da 0xab416783011622 0x18627b8c3770dc2 0x1adc68e89f1191e) (w 0x5408488c69eef 0xf5c1a280e30c46 0x3dc47bb8ba70e72 0x78c0e98e751cc2)))) (q (q (q (w 0x21e42698a251622 0x28745108817100a 0xc3708a150ffe 0x155446c4f7181b2) (w 0x27927bbcb270ac6 0x3ddc68e88e517c2 0x205c43c84d31ee2 0x28844028a1d144a)) (q (w 0xb3c1808a150ffe 0x3641568ee90dc2 0x18d46b144d3860a 0x1f74730894d12ae) (w 0x2ff453882a30d96 0x1ffc4028de310f2 0x257425c8a1518da 0xc1406c86ff0006))) (q (q (w 0x134c4ae8edd09a6 0x6b445446358006 0x254c76e8de39d16 0x257418286351dd3) (w 0x134c7a5800309a6 0x279c0d68e8889a7 0xdbc5068f37118a 0xb3c5b381fb05ba)) (q (w 0x12e455c8f190dc2 0x3db231ac2ad0006 0xc76a8789183e 0xe723c4c37701b2) (w 0x307e30586d901ae 0x18d606c86350f11 0x97402e8efd1c4d 0x255c7b18a1702ba)))))))) (q (q (q (q (q (q (q (w 0x22a406d80e71292 0x3d9c5a1894d0972 0xc4ae876512aa 0x1e260cd8e0282bb) (w 0x1be2713ce8b1511 0x134429086f98caa 0x3a267138f7309f2 0x18d44ae815d1dd1)) (q (w 0x576001830509a6 0x36448189951da9 0x1e4419488ee860b 0x134e15686e1059e) (w 0x42416e8e5d0fdd 0x18d6156810f1e82 0x18d446380e31145 0xb3c5ba81e309a6))) (q (q (w 0x16d418286e11622 0x45a182c2ad01b2 0x7ec0ff822d025a 0x21e4509834505ba) (w 0x7744888a15100a 0x2ab41658a110d8a 0x282415684f90652 0x25dc76a812d9a02)) (q (w 0x1ce23c8c30501b2 0x28541a2880510f2 0x25e40fd86ff05ba 0xb3c55c832916ce) (w 0x397416e4995855a 0x284c2b18345119a 0xc0415686ff0e3e 0x38c67f88cc9d17)))) (q (q (q (w 0x289443c8e8b1eca 0x265450a87ff100a 0xc143c886e1059e 0x3042182c0d9055a) (w 0x16d44768cfb06ba 0x6fc06e47918b46 0x337611d8cdc9823 0x1c6c1758cfb84be)) (q (w 0x15545098a710e3e 0x2a2437a4e8b8dfe 0x257c53985210cb2 0x3a1c43688791d16) (w 0x4f43c88c1112a6 0x3d2c4a384f909a2 0x3b52182c30512ba 0x25ea774c0d91e32))) (q (q (w 0x363609e83291b1a 0x3bf646680e31155 0x3bf479bce9f16c5 0x3ba437082cf1b1a) (w 0x3a22774c0d9055a 0x61c0d988ed0b4a 0x25846088f3501ba 0x25747a580dd928e)) (q (w 0xc0ae83051dd2 0xd2c1a38a1a82bb 0x38c441e8b0b1456 0x6b42aa89f907b6) (w 0x3dd44f185a306f2 0x282437f88c118da 0x12e473a8ab913de 0xc16001899b02ba))))) (q (q (q (q (w 0x16d441ec9111205 0x14bc22085689437 0x5c426d873b08da 0x1e04534887902e6) (w 0x2014636834d0326 0x285448188070ffe 0x266c25c891117ba 0x3d045b38f0c9d13)) (q (w 0x286c7444ee986da 0x286e09e80030bc6 0x47426d83f31859 0x21443bb8a69090a) (w 0x285448188070ffe 0x12e4488804900aa 0x278c29181ad0b46 0x3dc460899d1436))) (q (q (w 0x13e4268830501e2 0x29aa182c00302ba 0xfce25c8be10aae 0xb2c504830117d9) (w 0x286e48881e3131e 0x1cec23686b712c9 0xdec0b98ba7199a 0x1f143c08a1d10f2)) (q (w 0x201418081d304a2 0x2c1c2a788070ffe 0x2f7450a82cf05a2 0xd3462f8a3f1412) (w 0x67c50d89030b6a 0x12e473a89ef1182 0xc471899b055a 0x1bfc1888bea92cb)))) (q (q (q (w 0x29ae5338e809437 0x2dcc583832303f6 0x282451f82ad1222 0x238c00184b91436) (w 0xec7664be18006 0x1cec00d811f08da 0x4740b8817309b6 0x1ddc3c08a6910f2)) (q (w 0x153c40387ff100a 0xd345ee8a150ac2 0x67c5f089030b6a 0xc1447189651182) (w 0xc4cd815d0972 0x3dc790899c8037 0x282c1568f1901e2 0x1d22182c0030036))) (q (q (w 0x1fc42cc882f1b42 0x25962b18bc317ba 0xb744c781f71412 0xab425c83711222) (w 0xc4fc8e7513de 0x641ee800697c3 0x1404391811f0892 0x288443681470292)) (q (w 0x1fc456085af0efe 0x2f0c5c48bdd0ff6 0x133a003c4b90ac6 0x282436c87f30a7e) (w 0x2f844818007147e 0x13444fc860b0c12 0x27bc4cd82ad09f2 0xc04003c0031cea)))))) (q (q (q (q (q (w 0x28fc18880068033 0xddc19f8019155a 0x1e00188e3033e 0x1664417886d1b91) (w 0x2f0c5ee87f11582 0xc045838a090ac6 0x28fa00cc0030972 0x2dcc4f786c512ca)) (q (w 0x7ec4fc80191e56 0x2f341b882dd03ee 0x13e426880cf0202 0xc47182ad0972) (w 0xc1446080070033 0x574001801b1416 0x99c7b08116800f 0x2d9c0fd82dd1dd2))) (q (q (w 0x6e16386e1055a 0x3bec24285a30ce5 0x1da43f38e610826 0xb741048207102a) (w 0x3d04689839b0fca 0x81e0e984b9021e 0xb7436c81fb01d5 0x3d041cf8809073a)) (q (w 0x2d405040eb821e 0x108c2b4876710a2 0x98423683910882 0x5cc26d873b0a5e) (w 0x29a443c811d02e2 0x1ffc40287770f02 0x64c5ee8a15100e 0x6a050c4b90b6a)))) (q (q (q (w 0x7ec599401b81e2 0xe7c1ce82dd0db2 0x8260878f411016 0x27f43b48f73136d) (w 0x45c3118abd13e6 0x3cac0e981dd0412 0x12e427c801b1926 0x3dc07886e1055a)) (q (w 0x7ec5408c1e8413 0xb6c74b8f4084c3 0x1e74d8006860b 0x26dc224c6591649) (w 0x2af44f989fd0ed2 0x2dd473a84b905ba 0x1b8458881d3055a 0x1b841678e7504c2))) (q (q (w 0x98658881e3055a 0x19644fe8769136d 0x2af455889f30432 0x188c0ff804905e6) (w 0xb3c5ba81d304c2 0xab425c8e751622 0x2408042618dc2 0x16d4096446d819e)) (q (w 0xd14648412d9e32 0x133e1568a3f05ba 0x774297cc7705b9 0x201443c84cf059a) (w 0x30c450585b5142a 0x4b4078899d03fe 0x284415689111206 0xc4bb80030652))))) (q (q (q (q (w 0x36342da8994825b 0x1b8415682cf09a6 0x29a42248be8899f 0x23bc2da8a150ffe) (w 0x112625c87ef021e 0x188c08b820701d5 0xab427c844918ee 0x3cac10481dd0dc2)) (q (w 0x3c427c801b1926 0x57409684cf01ee 0x30c4505401b800e 0x2d8c38f81fb0dfe) (w 0x2d5a075c2ad0602 0x31dc16e81fb03fe 0xb2c36281dd03c6 0x2b0443680eb155a))) (q (q (w 0x340450485631786 0x29441cb40eb855a 0x158c5ee85a313c6 0x2e5c0b28a0b1412) (w 0x11b44ce8bcd0032 0x3ac27c84d1019e 0x12e4001897711c6 0x29a47308be88033)) (q (w 0x28542ab87ff12da 0x18d447785b517ba 0x9841678b7503c6 0xab425c8e751622) (w 0x762075c8cd0dc2 0x14044b683cf16f6 0x288440c86591cc2 0x2e343f88a6912ce)))) (q (q (q (w 0x25c44bc85631786 0xc1416e81fb160e 0x40421a80250066 0x33c23688ab022e) (w 0x13e426888cd01d6 0x6437082ad0972 0x2d8c63b8dbe81d7 0x1b841568da916ea)) (q (w 0x7661568f36825b 0x33c0ec84350201 0x6426880eb025a 0x1e0ae80070036) (w 0x90c11f86550425 0xb6c179833b0033 0x6e001895d0db6 0x168c075c55517b9))) (q (q (w 0x12e459f810192a6 0x15547b38952825b 0x25340968ebd17ba 0x2f3c0fb8957142e) (w 0x1b7454489550036 0xddc001895d0972 0x47401d8172840f 0x285440387770f02)) (q (w 0x23b40c985b50142 0xddc19d8f410e2a 0x5fa01dc2f3068a 0xdd44af80a182f2) (w 0xb5c16d83770672 0x347419d41798e66 0xddc25c817902ff 0x6455e417985e6))))))) (q (q (q (q (q (q (w 0x257416d817912c2 0x25720bcc0070006 0xddc001800702fe 0x3d8c4a6417f8566) (w 0xb7400c817e8413 0x5e4003800312ba 0x23b45fe810084c3 0xc944af810198da)) (q (w 0x12e413081fb05b2 0x2552130c00702ba 0x193c32c86850412 0x6419d86f51cfa) (w 0x257425c82dd0566 0x39845a140198006 0x254c26d82098eca 0x1ffc2aa833994d2))) (q (q (w 0xc944af8a1517ba 0x3af44b0801903f6 0x12e4103817904c2 0xc003895d02ba) (w 0x1a8c209417986ee 0x196410d874308ee 0x285c096894d12c2 0x255c01280330062)) (q (w 0x25540fb81ff109a 0x1b74544801b05ba 0x12e427c86c50d96 0x6e067800312ba) (w 0x81e06783050209 0x81c1ba803b1151 0xee399837709a2 0x81e11f8e810209)))) (q (q (q (w 0x134401d82dd02fe 0x1c0bc80cf027a 0x193c37a403b82ba 0x255c4af812d12aa) (w 0xec0fb81fb064a 0x5e400d800312ba 0xee0ae800706ee 0x134400c82071579)) (q (w 0x2a1c4aa4019819e 0x1bd4096c64f0cb2 0x258400c81f712ae 0x12e40bc801b0076) (w 0x1c001895d02ba 0x284476401986ee 0x1b2c5448bcf18da 0x19644c4401b8972))) (q (q (w 0xc74c895c8077 0x1c4ae801b0143 0x3d9c5a1401b8006 0x1554534895309b6) (w 0x12e450a8bdd0ffe 0x25740bcca890dba 0x29344af417f8006 0x136c10489530aaa)) (q (w 0x2f743ff854514d2 0x5fc103c4b9142a 0x6c0bfcebd12c2 0xc003895d02ba) (w 0x12e4080401b8032 0x5fc001895d1dba 0x25740ae801b05b2 0x6e00c8003000e))))) (q (q (q (q (w 0x23b41b38a6b0209 0x33c5448bcf18da 0x12e4001895d0142 0x406003801b09a2) (w 0x16642d28f6b12a5 0x2f3c1b888ed02f2 0x25320bfc00312ba 0x4145c680310076)) (q (w 0x16647b589530aaa 0xc4ae84d1040e 0x2f34082403b819e 0xec2cc895f19e2) (w 0x25840bf8957040e 0x57427c84d10202 0x64001800712ba 0x299a01dc01b019e))) (q (q (w 0x2532080c6c51856 0x155476e41059ac6 0x39844a985a317ba 0xc4ae8101020a) (w 0x166457041018972 0xc4ae810582f2 0x86c08089610dea 0x940188bcd025a)) (q (w 0xb6c16c884d12ae 0x33c01d81f703fe 0x12e427c80190036 0xc003895d02ba) (w 0x6e5448e988033 0x23b201dc4b91436 0x389c72c85991c66 0x22a47b3819f12a6)))) (q (q (q (w 0x1adc4ab8ca9129a 0x2b0440c886d0e3e 0x26842b18bc314d2 0x258425c86c51512) (w 0xc4ae88cb0076 0x155c19c87fe8077 0x253425c8b8d1c36 0x255c001895d0203)) (q (w 0xc4ae88cb1ee6 0x57400380190076 0x28d44368e8a8033 0x155426c87f11582) (w 0x30443c889531dba 0x251c25c813d01ba 0xe145a686ac8077 0xc0414e865501bb))) (q (q (w 0x28d4436866b0e3e 0x1bfc3f88ac116ba 0x251c54485631786 0xc4ae84b90142) (w 0x4161af81048143 0x1bd432c810112ad 0x232c0508961020a 0x257400c89470076)) (q (w 0x1e001815d000e 0x82c10b80cf155d 0x7ec0f28e750ca2 0xee1f684128033) (w 0x26cc7958019160d 0x2de200cca0913de 0x1cc52a40a183c2 0x128425588ae8203)))))) (q (q (q (q (q (w 0x8b4599836a820b 0x5760d78ab4825b 0x5e632b82870435 0x8620bfc5a50f11) (w 0x354a103c28703fa 0x28046ac870b0b96 0x6d45048337147e 0x82e34a86b08413)) (q (w 0x9865838727050e 0x2ce216cc5d3115d 0x189a182c4b9149e 0x8b219cc6750c9a) (w 0x2de411643678d02 0xdd621485e086d7 0x2c1c48a8ba506d5 0x79410b821b04ca))) (q (q (w 0xfdc342875e86d7 0x261a224c3d51ade 0x11b631586270066 0xb2c15781dd0459) (w 0x6547014477859e 0x15c42c080128957 0x134e60284d4899f 0x14fe47683650e89)) (q (w 0x251a255c5a50955 0x3d7a2b4c8cb0662 0x299c11688af0d2a 0x1cbc386870b0cf6) (w 0x195c2578adf0e5a 0x8262c182088b5f 0x267231ac691115d 0x127c130467383fe)))) (q (q (q (w 0x112433584d284c3 0x1fc441783a70c12 0x12e459c87f70fb2 0x1d7e64189b289a7) (w 0x1d9e33b83b70c51 0x1da62df85c9115d 0x11b216cc5db05b1 0x1eaa2edcc97174a)) (q (w 0x1e265f1832d0d26 0x14fe2cc85a50a7d 0x1e462b884cf1e29 0x1f9e2b7857f1e39) (w 0x1ff43ff8a69194d 0x18241d384b91c36 0x3b1a428c0070fe7 0x259600389158006))) (q (q (w 0xfb24c3ce1b13f5 0x262620a841908e2 0x26562d983db0921 0x1a500c2df1185) (w 0xefc3144a1785be 0x1252527c65103ce 0x209450a4495835e 0x20962aa85a3164e)) (q (w 0x209252ac2df116d 0x1541cd4825861a 0x2a0618a8bee94d7 0x27e2543c3011941) (w 0xb0430b4a89971a 0x19c647086709563 0x2f72470c0e917b9 0x1c5c30a4ab58b46))))) (q (q (q (q (w 0xe9c3f9830515c3 0x386c3ff8a1d0c12 0xc46047f38972 0xc48a8976967f) (w 0x28846424915800e 0x238c63e8b4d8fe2 0x240c2da84b91652 0x2d5e0018a0b0b72)) (q (w 0x16e25bcc4a90c0d 0x6fc5ab4be18372 0x16d45ee856311c6 0xc5058be11206) (w 0x18c5c44b5781d2 0x704471889b0ac6 0x2d5c6678187037e 0x2d5e07480030972))) (q (q (w 0x1c6c2f3868502ad 0x55e37f85a314ea 0x61c0db81771135 0x13643fd87770b72) (w 0x278c2aa84b901d2 0x2fae001800716ae 0x1cc45c483f10bd1 0x2fac48185a5032a)) (q (w 0x1fc45348a211032 0x2d5c4f1855509b2 0x1c07480030972 0x238c0df85b887e3) (w 0x19ac50586ff0cbe 0x374c39e4b578972 0x16d450a880510f2 0x238c0df8b571206)))) (q (q (q (w 0x12e450586ff0cbe 0x3c425abc66b053a 0x197c5ee86fd0b32 0x333c0df88e30ac6) (w 0x2ecc342866b16ae 0xa7407484b91ebe 0x166478f4b578cae 0x2e410d85e90486)) (q (w 0x129c35a4beb80b2 0xe145f5811c97df 0x238c44d831515c6 0x16e40c381b3036e) (w 0x1fec3bf877706ca 0x2b0443681571416 0x1fc451a8a691032 0x155425c80e909b2))) (q (q (w 0xa745048b5713c6 0x16469845b98cae 0x1cc45c485e9079e 0x16e448185a5032a) (w 0x1fc45348a211032 0x278c291855509b2 0xfc44d9865716ae 0x282425c84f909a2)) (q (w 0x2cfc07489150006 0x214445d43f1800e 0x292445c88c50dfe 0x21444b845b98006) (w 0x16e400382df12de 0x178c74c86dd1c8e 0x16e45ac86ff07e2 0x3a6436e8f671c8e))))))))) (q (q (q (q (q (q (q (q (w 0x245600383f10bc6 0x16e448a82df12f5 0x1c74c86dd1c8e 0x24ea2dcc3f10bc6) (w 0x287457049158a3e 0x134c3048ca910a2 0x22e445888bb074e 0x12e474c86dd1ece)) (q (w 0x134e2dc83f10caa 0x25bc4b387f312e1 0x3a6436e8f67142e 0x134e26983f1000e) (w 0x1824224866b0b2d 0x134c50089788893 0xfbc11144d3800e 0x16e632a84f90b2f))) (q (q (w 0x298c62b485187e2 0x1a1449dc1f7142a 0x1d143a182dd0b32 0x298e36586c506e2) (w 0x298c0bfc17f1145 0x155441288c51176 0xc25c88511492 0x195437d8e99000e)) (q (w 0xfc43b288b907e2 0x179a412c4d31156 0x168c53a8b5d1a7a 0x2b862aa84b90dfe) (w 0x298c5ee85a511dd 0x196437a8ae112f6 0x1d944b785b912ce 0x29a440c87f1146a)))) (q (q (q (w 0x12e44b6855509b2 0x20940748a1712e2 0x134e26983f1000e 0x230a2dcc6790d69) (w 0x134c4bc82df09a6 0x299445844d3800e 0x1fcc45d48259492 0x1eaa3f9c003104a)) (q (w 0x1fcc003482584e6 0x19ac75c47f387e2 0x392a332c665142f 0x13e426883ef0caa) (w 0x1fcc2f1885094c7 0x1eac2068ae490a3 0x2f8c1d84ae18d66 0x333c788822b0b32))) (q (q (w 0x1a4c36283b189f2 0x1a1476588c51d32 0x183415b829d15c2 0x22c453286590aaa) (w 0x134c42880070fe6 0x184433247f387e2 0x1d842b183150cbe 0x1fdc41487d90ff6)) (q (w 0x2372308c3a709b6 0x89441246659822 0x20960df8bf30716 0x12e437f86110cc9) (w 0x1bec290829d01d2 0xfbc26884f90caa 0x16562ca8f108c23 0x136c3f88a2113fa))))) (q (q (q (q (w 0x1b1407484b9074e 0x195422486111d32 0x1fdc3ec87f1105e 0x3a425c83a709b6) (w 0x1c3f983f109a6 0x184624f86968893 0x199635686b518a2 0x1ccc37f865f0cd6)) (q (w 0x21442ca89b690a3 0x288437a86c50d96 0x20944698c7d0fe2 0x195414e84b91352) (w 0x315c6d1811c8b2b 0x84c0c3805903ee 0x92c1238c190436 0x109424d86b50d06))) (q (q (w 0x3a430687330d2e 0x20964ee8685053a 0x8ac2b18be311b1 0x20944f38ccf0762) (w 0x1bd436286cb18a2 0x1bec57082b709f2 0x3d9c306829d0caa 0x18341f884d30b2a)) (q (w 0x112622480070fe6 0x7dc35a8d890425 0x182431c84250936 0x18341d889fd0d2e) (w 0xadc6288685053a 0x3a426c87f1105e 0x183414e8ae10972 0x148436286cb0b2b)))) (q (q (q (w 0xa740ab86fb0dea 0x134c27c84d10caa 0x1fc451a85e307e2 0x2b044368a691032) (w 0x3a4224855509b2 0x112600384b90fe6 0x11241f887651171 0x304454088da8fe7)) (q (w 0x134c3b289db0972 0x1c3f9844907e2 0x276c7b389aa904b 0x288470d89e890a3) (w 0x371c46d8c7d0fe2 0x1d9425c89db13e6 0x2a043b288509503 0xfc42698007104a))) (q (q (w 0xa740ab48258892 0x29a440c87f1146a 0x155426c8ac110da 0xec20abc4b901d2) (w 0x1b744f98b8718a2 0x196437a86c50d96 0x15540ab8e470a42 0x11243f988250bc6)) (q (w 0x1c15b84f909a2 0x230c0abc3f109a6 0x27ec5d789b08763 0x28847b389b506ee) (w 0x1d9464744498fe2 0x12e47b3844909b6 0x3a40ab83f109a6 0x84a1d8c0070762)))))) (q (q (q (q (q (w 0x1ad434182471276 0x1a5c4fd84250936 0xa74570868518a2 0x1ccc37a86cb0c1a) (w 0x27c453286590b46 0x279453189b50eca 0x55c1f884d30762 0x26d425c89868763)) (q (w 0x136c3f88a211ece 0x3a425c8f67191e 0x55c1f887651186 0x2f8c4724449800e) (w 0x165462883850aae 0x230c1af8b87053a 0x1b14532876513e2 0x283432c86f50d96))) (q (q (w 0x1d141b289048b2b 0x26d23f9c5990b4a 0x11244f28a630b2a 0x1c26981570762) (w 0xf6c766415787e2 0x2a406243b187ba 0xfc616f897687b7 0x22ba224c29b0e99)) (q (w 0x282a269c56f0afe 0x136a2cac5a319e2 0x209625c83a7169a 0x1b8c6f886cd0671) (w 0x50e0a1828c8673 0x282a146c5990b29 0x16562cc85b51e1e 0x19ac39783811e9d)))) (q (q (q (w 0x75416286bf0c2e 0xd3c1a881410f2e 0x108c04e817302de 0x18c3ab87551366) (w 0x287408e805b00be 0x1ddc3c08761019a 0x15842a788070ffe 0x266c25c8bdd142a)) (q (w 0x3ccc471800701d2 0x30340c387b11136 0xc644818595167e 0xc0ab896512ee) (w 0x26cc03582108283 0xad4579899d03ea 0x7ec62a89f9179a 0xcbc63d83810d0a))) (q (q (w 0x1c241af822b0e86 0x13e430681411416 0xc6400382b70972 0xc4b28977181a) (w 0x18c676414182ae 0x47426d805b00be 0x1ffc3bb80cd14d2 0x2f7450a8561100e)) (q (w 0x50402dc0e90972 0x238c59f899b000e 0x61c3d8889b1e66 0xc644818595181a) (w 0xc0ab896512ee 0xc6448185951d1e 0x1c59f80e902ae 0x278c001896512ee))))) (q (q (q (q (w 0xa3448140cd8006 0x31dc1c241418b4a 0x1afe14e867d051b 0x8ae60687090455) (w 0x15143aac6bf0e5d 0xcc449dcbdd10a3 0x385447149878282 0x5060748141130e)) (q (w 0x2cfc4b28977019a 0x3360ab80070006 0x55a4c3c0730435 0xe1a0abc0cd1a3a) (w 0xa3e0d98b37051e 0x2aaa4d8cd1d009d 0xc7c14a4a6384ce 0xd740db8d870716))) (q (q (w 0xe461c883a89503 0xea616e8751159d 0x1d461518c6516f9 0xd5a142c0730509) (w 0x2b8639583850cfa 0x238a571c537115d 0x30344a04af38aae 0x155c2d18e2e967f)) (q (w 0xefc0f6862a969b 0x2d66141838496af 0xedc64f849b0d69 0x189c312870b1aee) (w 0x2df63718de096bb 0x2d725f5ca830431 0x1b8c61b890f0d9a 0x168c7014b5d8cea)))) (q (q (q (w 0x26c44604bf38972 0x22c45ae88b897fb 0xc32080030c7e 0x29b2602c8bb17fa) (w 0x1ad40c388b7090a 0x2a0c33a8df51766 0x22c445388b91142 0xcc418f80030c7e)) (q (w 0x2ff40018641180a 0x20c61f4a6d9176 0x29b44544c1f8292 0xa536cc050656) (w 0x22ec5368bfd0c8a 0x30163868b8e94db 0x2d72615c22b1415 0x2f0463b4b5d8c96))) (q (q (w 0x30fe14e8385185b 0x303452885b51275 0x26c453680e90282 0x24ec61f895c9277) (w 0x250461589b11282 0x3bba49dc9b109f2 0x1643dc4c2b895e 0x61c52882190b2a)) (q (w 0x18fc0a08c0d03f6 0x27fc4a080cd1506 0xcc459d8c7b063e 0x24ec195895d14da) (w 0xd5c62d47b99362 0x4644288e029277 0x214625c80e91252 0x61c35f81cb1b2d))))))) (q (q (q (q (q (q (w 0xb8c494829d071a 0xbfa0e5c4b910a2 0x12403b48518a82 0xa7435f8bb298ab) (w 0xb8c494894d12a6 0x72e001863f0396 0x72e0e58c3f009d 0x23ea62dc2e312ad)) (q (w 0x1cbc35a835d0bf6 0xa7435f8c19070a 0x16d4001863f009e 0x2512632c1cb0b46) (w 0x72c2cc87151e52 0x31f653687b918ca 0xd744db8bb31edd 0xa7454e822b0d7e))) (q (q (w 0x72c001863f09f2 0x31f453687b918ca 0x8ae0fd8a408397 0x8640248f5d05b9) (w 0xb8c63b81fb1da6 0x13c54180030c7e 0xcac18f832f18f6 0x72e53687b90396)) (q (w 0x334520c64313f1 0x165402d40cd93fe 0x61c52888e31136 0x278c6068c110f62) (w 0x25744a080cd0282 0x72c53689b11336 0xc3228c5a80b7 0x16e0e58a6d00b6)))) (q (q (q (w 0x176a066c90f1aed 0x13446c089e903ca 0x191c19586e707de 0x1ee400186450c7e) (w 0x25c202dc1cb00b6 0x25dc00181418c82 0x22aa0e5c05b1362 0x25dc4a382e300b6)) (q (w 0x2a822cac05b1362 0x1ab435a8793080e 0xc8c322828712ce 0x1b3461b8971160e) (w 0x24ac0f28f470c4e 0x18fc0e5896f0cea 0x26c402d89770006 0x25ba02dc5950dce))) (q (q (w 0x19f411641418282 0x9bc13286ac8397 0x1a445718744880f 0x19f433d8e7d157a) (w 0x16563848a7b0e5a 0x176e33e86991cf9 0x1e4e24c85cb0bf9 0x1cb4397870d06cd)) (q (w 0x14347724367864a 0x1d9e32587668f73 0x2d5a000c4410001 0xe54581490f8dd6) (w 0x24ae25f8eb0872b 0xd9a096cb670259 0x340416a43678dc6 0xe4e1c983b085ab))))) (q (q (q (q (w 0x38c21d8cc2b1af9 0x62c5ea4a6d897e 0x2b8e3218d6e9543 0x1e221cbc1b9072d) (w 0x147c53947898662 0xcdc2c189248a3f 0x10d45dd82ce9607 0x18fc0ab4b57855a)) (q (w 0x1cbc38681ca97ab 0x30ae19281cb8e5a 0x316e24d86950d65 0x55a632c2df00b5) (w 0x31944604c7d8c86 0x26ca632c9b112ba 0x1545524c839482 0x284454c8aaf133a))) (q (q (w 0xfcc47183371572 0x1c541f780190c1a 0x18fc63286e709a2 0x27fc02d894112ca) (w 0x2bcc58940199362 0x27bc795875f066e 0x168c25c89b3104a 0x26c446081ad1416)) (q (w 0x250400c8c6500b6 0x134427c89e30a46 0x82200cc9b11416 0x26c44a042098e2a) (w 0x1ddc2158b0687e7 0x13fc2a288070b5e 0x1b9c4d884b917ba 0x641f9865718ca)))) (q (q (q (w 0x238a215c9b11182 0x64c0cf89030412 0x3b4c48842099182 0x2fe458381fb050e) (w 0x240c1f98657021e 0x13e4104842b0b6a 0x282c373805b09a2 0x82600c8c651362)) (q (w 0x16c4ff8a4112c9 0x8244d989411362 0x98426942099362 0xfcc0f28f2b0672) (w 0x26c4632820913de 0x3d1473e40198032 0x82669286e70b2a 0x29ea130c5cd06e5))) (q (q (w 0x82463243399986 0x228200cc9b10032 0x1d1a104c1a7035a 0x1ab42c782670a6e) (w 0x37c433a864b19c2 0x30dc58386931c9e 0x2dc445843738e12 0xa16258828487e7)) (q (w 0x319400c80d91571 0x664d880191daa 0x12bc58386930d55 0x19d43848373186e) (w 0x27cc32089fc86e7 0x255432089568857 0x165653e89dc89a7 0x3cfc00c82e100b5)))))) (q (q (q (q (q (w 0x13f22d7c01900b6 0x190445d475f8c62 0x259617288259172 0x6600c800300b6) (w 0x39d419b80331775 0x640f28f471e56 0x662d7804f09a2 0x1b9c5838cbf0459)) (q (w 0x264c75389aa80b7 0x4c006839e866f 0xb2416e45af8022 0x18a4393805b03f6) (w 0x3cac19a82ad03ca 0x264e38587288593 0x29064a78bcb12a5 0x16642d18f0f1189))) (q (q (w 0xcc40d288a094f7 0xd74540838710fa 0xcc46c34a7d830e 0x63c0cc88a110fa) (w 0x29f60c38a7d1146 0x3002552c5891a35 0xc42774aaf8376 0x2bce1e28b931573)) (q (w 0x1b94384892f09ed 0x24be2348eec89ef 0x4ac0be8eb5017d 0x15bc2bf8b2c8257) (w 0xe1c531838c82fb 0x3b4c12381f494c7 0x16144574b138426 0x99c1164b718ae6)))) (q (q (q (w 0x2fe6121822c84cf 0x4ae04281b50255 0x16b425f87050a69 0x14d622583ca836b) (w 0x2e9e5d385b51c11 0xf6a632c0f31099 0x10941ba43db80e6 0x44009839886eb)) (q (w 0xfc2642c3c50782 0x28d45d343f185c6 0x6fc5314c939442 0x325e79e894694c7) (w 0x23b264fcf3d12b9 0xcc45314ca1832a 0x329e17189c494c7 0x32a621284290bb9))) (q (q (w 0x16162b985851e39 0x2fe0178029017d 0x24ea65fc7991a5d 0x1cb4397870d0cfa) (w 0x330e60689329277 0x349a670c35f1c21 0x19d41dd864b1cc6 0x13142764ced8dca)) (q (w 0x340a678c6e50ae6 0x3382692c66b0742 0x6cc49d4ce18dca 0xb3249dc6e50b12) (w 0xd5c3688d2f83ba 0xcac14e8a9d15c2 0x226c03189b295c3 0x25602680949a63))))) (q (q (q (q (w 0x73619783590399 0x7341ac867d0b15 0xbd617a86d89a7b 0x11cc33e823f0d61) (w 0xb740fb8e8c9aa7 0x358e3668c369ab3 0x37c410e870b1909 0x35be28e8a64843b)) (q (w 0x82a6bec6cf09d9 0x82e18f8c7b1aee 0x1a4473e8d531601 0x72e63d81ca9aa7) (w 0x8b26c4c3651ac1 0x1c340508a671cae 0x28632686750d9a 0x370a6c6c4a90d61))) (q (q (w 0x7ec32b8bcd18aa 0xa7418c87b10456 0x16fc64e4da1844a 0x369c27b8abd1cf6) (w 0x297a27bc57b118a 0xb9440f4a5f85c6 0x16451789709b47 0x13d406c82c70422)) (q (w 0x62474e81fb0796 0x3a743dd42c792ce 0x23bc2e085430266 0x1c2c262872d058e) (w 0x2a9c46686e50852 0x15ec6d5805b050e 0xb1e62886b08267 0x331c33d84a915ae)))) (q (q (q (w 0x16c14388ab0266 0x4ce2bd868f1b56 0x297c4628d531499 0xfaa517c57b0dca) (w 0x70c1388483012a 0x172413087470c06 0x1a5424f842f084a 0xa1c7a98dab00b6)) (q (w 0x2a9c6d584f900b6 0x70a04ac57b145e 0xa1c14f8aab064a 0x387c3c9847d1ebe) (w 0x1b9404a85190e32 0x28410e40958af6 0x986490879c8143 0x3fa138c2e31ded))) (q (q (w 0x12942fe4325819e 0x7ec63d43eb8a32 0x120e34b86b088fb 0x39fa252cdab00b5) (w 0x180e5808c9d0d26 0x1ca433d8b2d0b7e 0x1b6c3848e7102fa 0x1e4e198893a82fb)) (q (w 0x156e246855b0be1 0x15a2490c1a1118d 0x35f439645699022 0x3424503493b8dca) (w 0x354e0c3838a945f 0x87239dc3510e75 0x1ab42428475140a 0x19d4326829d1c26)))))))) (q (q (q (q (q (q (w 0x281625b8c20843b 0x35f632e8ae313e9 0x31ac3d0825d1b71 0x23ba6becd7d15c6) (w 0x2b7c1154da99e1e 0x87414e86570396 0x381c458821d8dca 0x17bc2f584850a8a)) (q (w 0x214c42e88bb103a 0x22ac53d82b70de2 0x2b9c4584adf809e 0x207c0ff804910c2) (w 0x3c1c74e80f51176 0x13c4558a7b1152 0x2b7c0c38df494f7 0x104a53dc8ab14f6))) (q (q (w 0x29ea56fc6510776 0x19441b54dab85c2 0x182c5028d7086d7 0x339c5834a058dca) (w 0x2812673c2ad066a 0xab40278ce71e56 0x36e607a881e940b 0x3a745d382ab1145)) (q (w 0x29ec155ca351442 0x22a450288c5009e 0x18da6d5ce351b56 0x29ea27dc6bd09f6) (w 0x43c6dc4a7b9e7a 0x228c53d8e9d07ae 0x13c38a8dab0b4a 0x253253dc2e307af)))) (q (q (q (w 0x12142a28e07043a 0x217440e85ef0bd6 0x251c02786f110a6 0x29ec4ab421d94f6) (w 0x8761eb82e5043a 0x168c2cc827107ad 0x39a431d421d843a 0xb9410e427189f6)) (q (w 0x182c6b8421d87ae 0xb3c795872d09ca 0x1c2437282ad19ce 0x13ee502821c89cb) (w 0x472502c32b187d 0x8641c9805901be 0x1ddc51086570a06 0x217c42989670982))) (q (q (w 0x37e37888611842 0xc8c5838a6703f6 0xa1c5554a7b940a 0x3d43f781ff01be) (w 0x23346598a7b155a 0xf5c3728a0512f6 0x13c10e8aa71d3a 0x372c2f585451d6e)) (q (w 0x28144b940df89f6 0x87402780df09f7 0x327206fc3d705ca 0x3d43dd4a7b996e) (w 0x36a453d8e9d05aa 0x43c07a880a8f77 0x1eec7528e9d05aa 0x194457842d58b32))))) (q (q (q (q (w 0x169417282d48f77 0x13c10e80df0b46 0x25c206fc3d709f2 0x87402780df140a) (w 0xe0a06fc3d705ca 0xb8c2b4421d86ae 0x23b4224888485ab 0x13c52f82d505c6)) (q (w 0x6540d081ad030e 0xb561eb80df0356 0x2ab4463810f1b05 0x65416a8811154e) (w 0xf5c06f81ad0342 0x101c57340df8dca 0x113c225862485ab 0x25c4322896687af))) (q (q (w 0x281417184d2880f 0x37c0278141104a 0x441cf86248893 0x11d40098c85001a) (w 0x384c356862f121a 0x112e33a86e5053a 0x18fc3778527080e 0xb7423e8b5c9023)) (q (w 0x1d7c757447d98ee 0x11f4347490d897e 0x3c4c16486250daa 0x112433a88110776) (w 0x13c2f186e509f2 0xe72164c0df0c7e 0x259406f4449801a 0x19144a6447d8592)))) (q (q (q (w 0x1914458481192ae 0x3cf416449659176 0x29ee0fd82128593 0x3cac1918b0714ce) (w 0x13c23e82c903ca 0x3fa06fc0df0c7e 0x13145b640d181a2 0x1064026840e8593)) (q (w 0x31ec1be8dbe88fb 0x37c45b4a678dae 0x72c27c8da09557 0x22ac502857b0dca) (w 0x254a556caab009e 0x13c4b68a0505c6 0x36825b6c0df155a 0x13c0e584f9140a))) (q (q (w 0x2db461fc57b0dca 0x2b41b68276993b 0x25ec5d7813311de 0x1a3c252828709ca) (w 0x2b8c635868503ee 0x2db42bd804f12ce 0x1bc4429882f1442 0x2b664e896f0282)) (q (w 0x3d7c35a8d2519d1 0xb8c4a384a5050e 0x2b432b8519095e 0x5043788855143a) (w 0x2db42bd8c9d12de 0x2b6556804f09f2 0x207a04ac09509ed 0xaac79d413381fa)))))) (q (q (q (q (w 0x13c04a86f110a6 0x209455580ad06ee 0x126c253800c812b 0xeae03083aa8557) (w 0x13fa272c3dd0a05 0x355c77f44f78982 0xb9404a4aad87aa 0x2846f84095815a)) (q (w 0x13c55580a18af6 0x79478b40ad812a 0x37c38a82e312a6 0x25405680a105ca) (w 0x2b645d8095809e 0x34bc5418d350459 0xcac55186d10e1a 0x13c37282e312ae))) (q (q (w 0x25406f89dd0af6 0xb944b840df815a 0x256056809501be 0x2ab2056c2290949) (w 0x205c06fca21105e 0x2bfc2f7805d00c2 0x2f8c1c24aab87aa 0xb8c5b18958955b)) (q (w 0x8945678a831a0e 0x2f6c3688711038e 0x1714172897306be 0x2db6171895895ff) (w 0x25ca64ec0fd189d 0x2dcc172893d03b2 0xb8c4ac82ad0dd6 0x32de08681150fbe)))) (q (w 0x155406c882f16bd 0x270450182cb03f2 0x78c68281d91862 0xb9449e8973000a) (w 0x4543ef82ad0cb6 0x27ac32089d1021a 0x2bfc4ef8cb716da 0x7e64fa8a0713a2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3431418694817707868166),(1,66527433515093),(2,959366238378991749),(3,6235476935654773530676),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,16979255381),(13,136900540071988),(17,792726454290980997),(29,574468863434539216914525257862),(32,2435177404754204680196),(39,168),(40,113263121064079),(45,1139531664151920812),(50,21763099804354644795244548),(61,109962438246537),(62,116560313417877),(63,1148539963723473053),(72,544755581855044992760196268165),(74,139102516093015),(77,47522051017481406482645614444041871364),(80,1139536614907355305),(81,38551952828461553868751357334133022856),(82,140203706269907),(86,139102986395829),(91,4523514670462009017169062422265996),(93,139101979811997),(95,7674732831760427630725),(102,1139536612759666865),(104,810733705236750468),(110,945857525197546341439458238586),(111,8376892688969767052955846304645124),(117,4612122919274128515092),(128,110512261349521),(129,8412688192242479177875),(130,9150598490336890331256),(131,15385147564608570695757),(141,2109610786955825245820953133580313),(149,68007944125088694094856325),(150,9408654724793481027741),(151,9224371956933029240979),(153,7859128208856238309400),(160,1026926276277772352),(161,86441664509200697687007261),(162,102763306808172203745714201),(165,837758051981418645),(171,761166618121920597),(174,12986944727637813633041),(175,1139531664957284500),(176,1031423832416821381),(180,16980582629),(187,10330505461644010881041),(188,905319743711641736),(190,9408979025201894948948),(191,47756148957507152031260696),(192,102762421323924269040902169),(193,14966702223),(218,15495837029652341907482),(227,140202632167596),(229,1139544860908855470),(230,140204712665277),(231,139654017458350),(232,1144044063294881966),(236,106115557138601),(237,1315106069726666756),(244,99517413433477),(252,567520080683515929),(257,12544240884268099248148),(259,1044931332159897735),(260,85768417058849),(261,9335115465172194959549),(263,1044931881915940873),(270,7121289985950399856799),(272,15101075613),(273,1121523865598214344),(277,70126110063690805383889065),(278,12483674284),(280,14020088513049668231213),(281,4685909879624235917343),(284,901327947572963502295234478148),(297,9298059812248247607377),(298,10551960975468025610271),(299,126034354081518715711144013),(300,1720444884831576111),(301,13208337187768711503919),(304,1022615548480955718678665158726),(305,124825649438156246720233486),(307,105015844151468),(312,498232870680906418217430547965536134348870),(318,144294679032498808326202026140991415001134),(319,1121523864927010913),(320,1071984268623061157),(322,7416379340485500854417),(326,106115489988780),(327,869298093518217373),(330,106115355779217),(339,1139516821348941998),(340,557138307568823636464294699177),(341,119860794826885),(349,126035018141776923609833493),(355,1062963873215545519),(356,9408830389920711565469),(357,103366241058964),(362,71335183551842962258600072),(364,9408956492908697215096),(374,788222854663676037),(376,130870721258093759498174490),(378,9224471039422762557627),(382,1144052860663316671),(386,3800484193329906098249),(396,1139534413736255647),(398,2040037),(402,98966516703364),(411,125357748330601),(412,9408979025752925774012),(414,1135012671898681500),(415,9408969986663605567636),(417,9002984003701568995476),(427,106115691282591),(428,140200686117036),(432,13208364209916567396422),(435,1139536614571491485),(437,9335083936124767641736),(441,77078356097894928780697781),(442,1144036915261579422),(444,38388006895679902000398401),(455,80273342496835),(456,262470492295739760873408970758),(457,262474421489161483201370275844),(458,32039670540121858879045636),(459,1013416031178530975),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(466,107599010100150317097787465),(468,869299194305069224),(469,99135754586070623149301765),(471,8121049141),(472,626467785877943291241995747504),(473,75564874335436931207626906),(483,1026937276964864197),(484,954875284611965060),(485,1026932878649892996),(486,1026937276964839556),(491,9003056068993060839629),(493,515045625670267095502954946705),(495,968391031363379333),(496,12027736550504854511622),(500,113263121064070),(501,8302034753247149400265),(502,117661570228358),(504,136352327180313),(505,900805693085909013),(512,8707894637619850805385),(514,1071986468787191953),(515,900825486711398464),(523,8560262142083443769477),(525,16980582601),(526,1513259508011958288),(527,105561236963381),(528,1013416031178530973),(529,15053020595190753755202),(531,112709740839044),(533,1144039658134380649),(534,113809252466820),(536,54708505568571484302647369),(537,120406322233476),(538,136901815607429),(540,123153423269941),(545,37480722203628425615786021),(546,703177750449056501326776868884),(547,15053034108739421585474),(548,8043730788922128744582),(549,626467786025521747980988194985),(554,7564052382712339865754),(566,604184865318429938479321612437),(567,129661352860747545828704270),(571,9002857884217687482516),(574,8560262142083443753095),(575,125359158239381),(577,9372008953319546814638),(581,484582695740391207023071797774387937574978),(584,33249297426094277889024070),(586,831925025839625061987854589985),(587,262472305868950137102397882384),(590,539803519761609985081052635269),(594,139102986346670),(597,3579082729299630088217),(614,22885113960),(615,1013431426018943123),(617,1026919679208005684),(619,28413151353713249686683668),(626,1540287703718486023),(628,604184865318429941228973097109),(631,990910679573102740),(635,188022797295635),(637,1139510222869323840),(655,139104932864201),(662,38388006945224996063715360),(663,106114818867366),(664,71335183659928803625992256),(666,1026935627428962436),(671,631424985020523768239476105268),(681,12986944723789992796192),(685,12986944719391476154397),(691,2150173130585465956269840052797468),(692,1139514613868953628),(693,20605184100368234344513846969725632540),(706,9335047913926496256052),(709,1148557009912430780),(712,1135030266232471708),(714,1026943868463816800),(715,1121523865598214217),(727,124809201172684),(732,1044961021591421101),(733,2555846082063747991168796903096350),(749,140204713025769),(769,9408979025752925913308),(773,1868003),(775,59157136441023982042914050379499282464),(776,1144045712092831918),(781,1139538264174731440),(785,12752167047),(788,1062977070777794724),(791,1139531116745236680),(794,9408956501705730130040),(798,13208620918393862373446),(815,37783433354946641343717405),(817,4686017986908497043529),(818,9372008966514961432752),(819,881501563393400308432514744324),(820,14093884496543895789647),(824,32947139744644019507281964),(825,9150346260715983110264),(833,1135037413527748780),(838,1648378493358686254),(839,105565196853312),(843,139654017433774),(848,38387896215219308503482400),(851,104465752768680),(863,1139541010806177961),(865,1927607717301207090),(867,1022438075987951764),(892,136905573990569),(897,1711436585125765173),(899,1720444882952626235),(905,1144052860663316666),(908,1013430876733251744),(919,139104060407996),(920,1540284404713701407),(925,14093884489946221633567),(933,1751936540138848260),(934,869298093987987615),(935,1787965337157812228),(936,1720466325644230707),(937,1751958533056086060),(938,1139531664957341865),(939,1842008532686258180),(940,126034501659974905484714052),(941,1878051627853185044),(942,11400650838089163833364),(943,103367253227169749989515346),(944,3547445),(945,3726634162791054360596),(946,16711983273),(947,125907840344228),(948,9408956494009484279928),(949,1769972931565568044),(950,3252501),(953,1481701871268823048),(954,3514649),(955,3547417),(956,139649251811423),(957,3350811),(958,3416349),(959,3547421),(960,3547423),(962,3252517),(964,77077581316609641717039261),(966,3350823),(967,32038858743756181790359570),(968,68010231742057156204273716),(969,1139527816666407069),(970,1769946542883889170),(971,1819512527466643500),(972,1842030525603495980),(973,14352044320389790793794),(974,15237506058024617959494),(975,139104932864215),(976,14499618272979467206722),(977,14020088513049668321325),(978,14942340130748496445506),(979,124826092304153396034289690),(980,3416373),(981,9298230997419579277484),(982,127555160891473),(983,62871263824369476659413128),(984,139103321989265),(986,3350841),(987,126035018123768025208995866),(988,1139534415213011077),(989,8449626716386238996644),(992,188031454339154),(994,3547457),(995,14094852773213029195807),(996,810729855536627764),(997,8301796028925820272664),(998,8265145769249180598430),(999,3252551),(1000,3318097),(1003,3449161),(1004,3481929),(1005,3514697),(1006,1878068121400131634),(1007,80273342496875),(1008,14610298737421724516418),(1009,92368775725188),(1010,1026900988382969956),(1011,9335065932723052249140),(1012,954843394345042004),(1013,8560320667435773526149),(1015,864771401797632064),(1017,631425591586420961595649417303),(1018,3449173),(1020,1711471770639220828),(1022,3800484190580992712740),(1024,1711437685778645084),(1026,3514711),(1028,1134987379439861884),(1029,1143994578694602878),(1030,963850593599782998),(1031,1148555359906676908),(1032,900818889641631796),(1033,959376134184804486),(1034,80273342496870),(1038,3514721),(1039,80273342496792),(1041,9003024538847128756372),(1042,125352446599192),(1043,3449189),(1044,3481957),(1047,3383655),(1049,3449191),(1050,3481959),(1051,1121517267924459668),(1054,136348301197342),(1057,1008886589873487968),(1060,972894623742074901),(1061,1860053722890649650),(1062,810728206269186100),(1063,657604719426961424),(1064,75566091960163982495932594),(1067,25569468520),(1068,9335065929974743187604),(1069,3088743),(1072,544992186069606473),(1073,75264671878220008560951321),(1075,15385147558010427047996),(1076,9335065928324669931654),(1080,1589840494832894014),(1081,1031448024021803144),(1089,3579091739248268337184),(1092,991299),(1093,73752887527039391577047177),(1100,12618144960200965808201),(1106,8117535783463230546077),(1111,1117012568181407864),(1119,12987070831177568067609),(1128,8449622214435878797445),(1136,3468402264857574285337),(1140,106115624206397),(1145,711649014467035166),(1155,9408699764637844086932),(1156,13208413748962578186278),(1157,13208620924441646112792),(1158,945889557857553510131626106967),(1159,8560320698774204096645),(1160,136350113235064),(1161,1031442526463713481),(1162,1121520017173192864),(1163,14021056788617746849869),(1164,1878069770868924493),(1165,9408974512256620175567),(1166,37783433336941040001228877),(1167,1031442526463664276),(1168,5829873742162616893465),(1169,959366238379032733),(1170,9335079442970970595496),(1171,1139548157161939118),(1173,188022595969055),(1174,9335079442971306139816),(1175,2251609936497299083896645445173292),(1180,563003285842878496),(1181,9335043411976606220476),(1183,9335043411426850447508),(1189,8302007721203017785480),(1197,14905541226988472623148),(1202,109959283810328),(1210,810735353900073012),(1215,900818887359651892),(1217,9371972920119111884869),(1219,8560194570494699405457),(1220,70125667494969168989585542),(1221,1098977826223325317),(1223,1139510222869659781),(1224,586853704731496090487578239174),(1225,1139544861982818523),(1226,38387453524891685071020111),(1227,9003002018649834406021),(1228,8412670170691841892436),(1230,1116972980930379896),(1232,810733703222796349),(1233,1013431976714764495),(1240,2072825),(1249,1139540463197888669),(1257,8449599696438547423365),(1264,107598235323379625314820132),(1270,140204712927391),(1275,1012738319093439253098075930628),(1280,138546787131445),(1282,139101174407337),(1287,124826276812127629019258942),(1288,846776247090651269),(1289,1720444885033271358),(1290,188022797295701),(1291,127555160875089),(1292,38386973864499874327928857),(1293,38388006841633956350369812),(1294,3416421),(1295,9408812373322977894598),(1296,3383639),(1297,8301904120814435008536),(1298,3416445),(1299,14056855885013754445856),(1300,37783433354953239219109920),(1301,37783433323428041827393568),(1302,544759509646406076895413289100),(1303,210023767433310),(1304,188022797295667),(1305,12544348973408069525524),(1306,3383679),(1307,3137917),(1308,1013431976379097248),(1309,38388006873161902319960095),(1310,7969952822025367494789),(1311,134702322122872),(1312,1121495269704892468),(1313,8006697641899207491636),(1314,8006751685094735937600),(1315,977347095474798616),(1316,977347096280104984),(1317,25703686248),(1318,1148557009576755388),(1319,1062975419631083653),(1320,9150310206077084893214),(1321,1148523470914060318),(1322,123151745294389),(1323,1013431976714764489),(1324,1013431975707672733),(1325,3137889),(1326,1724931989905735712),(1327,105565196853273),(1328,1540285504695230534),(1329,9335151503315935174813),(1330,136903694819497),(1331,9335002866933965332641),(1332,3416405),(1333,13355860100),(1334,3579078225700204052500),(1335,29319919527919614859722784),(1336,1720444885033402462),(1337,16980582616),(1338,14093884498193632993367),(1339,1148541614803321039),(1340,1139528917520589001),(1341,1044931882318635172),(1342,1139516815106646040),(1343,16711876809),(1344,139101174227089),(1345,106115355779241),(1346,8117540287063462060180),(1347,869291495843684413),(1348,74957828449063699302916116),(1349,139103590645948),(1350,139104060145843),(1351,139104663568468),(1352,139104663273524),(1353,262470492037476332793191841836),(1354,140203773083820),(1355,1103491867922202676),(1356,1098981675319402643),(1357,1098995419684708499),(1358,106115624304809),(1359,968384434159108228),(1360,47522051017484428944849675546907615249),(1361,1139548159443738805),(1362,1139540462392582301),(1363,139102516584605),(1364,10330505459994743439377),(1365,141574580437472461531079393268395602608153),(1366,869299193499730077),(1367,106114684526737),(1368,107598382910851810972835861),(1369,2924885),(1370,4685909894469455093780),(1371,7969952819276588228755),(1372,8117540287062857785477),(1373,1148548759816749222),(1374,17114325164),(1375,29319845709414273399390228),(1376,3514709),(1377,1134960438653132824),(1378,1044941227764777096),(1379,3449209),(1380,1099004218327802025),(1381,12752216230),(1382,1720444883154198590),(1383,104465551442088),(1384,9335052421375286984858),(1385,9335065933273479381197),(1386,139654017376430),(1387,139104060407987),(1388,8560158544446727987336),(1389,106115624149152),(1390,1062977069368320169),(1391,69218862422772157221511304),(1392,9335151485721131688095),(1393,13208364209366677250121),(1394,1071967223843987592),(1395,905329639316308104),(1396,1697925787183448124),(1397,14020097521897922011165),(1398,7969952819276588228756),(1399,38388007008281438160666684),(1400,8560320698775009566884),(1401,70126147164368727669645445),(1402,86867928686625),(1403,274854729019115366590001463342),(1404,3449175),(1405,4686022481711024578591),(1406,257520848017045989606124191776),(1408,140204713033950),(1409,9335079445719279796381),(1410,1720480069539831902),(1411,139100905971886),(1412,38388006895683748747452445),(1413,37783433305411993916112928),(1414,37783433305410893599178784),(1415,12953493664),(1416,136901345706132),(1417,71637415128336662732808358),(1418,12581147876616525348872),(1419,8560081976655388745861),(1420,1139531116677685405),(1421,75864781090713550014890016),(1422,139100368904339),(1423,139100368904325),(1424,9335151503865624019122),(1425,12544222866021097578525),(1426,16712007861),(1427,1711437685778513980),(1428,12953321629),(1429,8412616123095850721344),(1430,981901280825409620),(1431,1544788004811014176),(1432,136904768676053),(1433,140204578291884),(1434,7969952817076222886035),(1435,106114684543133),(1436,12544240884268099321929),(1437,810733700538114069),(1438,9187469459386929922181),(1439,1139547058119901304),(1440,114860497212360430753120276),(1441,8412616116498780954676),(1442,1071984268623085677),(1443,14020088513049064480837),(1444,1531305793096949828),(1445,134153036538020),(1446,4685909891720541544477),(1447,66497856896837421320347788),(1448,1711498158918287452),(1449,1099004215777730733),(1450,257520848017045989605989679112),(1451,9187577543577285599388),(1452,869299194305044649),(1453,37783433282889047305846804),(1454,1139536613296578748),(1456,13134635782615975370820),(1457,106115557138606),(1458,73752740007131645353918492),(1459,103915996954781),(1460,7084401004151520624668),(1461,1711436584052219964),(1463,267426484283635815526437519368),(1464,9335169515514951745656),(1465,1098981675319574661),(1466,1098977826827509908),(1467,16980582632),(1468,1013430876934611104),(1469,864776896871931929),(1470,1139538264443338916),(1471,2793753),(1472,12544222866021097775172),(1473,12986944728738130296861),(1474,14093884498192559104071),(1475,140204176163009),(1476,27808430166941764950327304),(1477,7121298999746992791697),(1478,3800443658184346378260),(1479,1126004373065261210),(1480,140204713033918),(1481,8560320698775009263749),(1482,3579091736498750930976),(1483,9335007370533055725714),(1484,12986944727638283100185),(1485,1126034062429560979),(1486,97318054715526),(1487,4686035998005518393373),(1488,136904768684213),(1489,623995531359238162279860240532),(1490,124807187701924),(1491,14094852773211485511711),(1492,1535796200598110268),(1493,37783433282890147018801172),(1494,130857454641328),(1495,12618144960200697258015),(1496,9187528000683587739782),(1497,1062977070509400240),(1498,12544222866020157857817),(1499,12544348967910376710169),(1500,16711876789),(1501,116558702747780),(1502,1148555358497333441),(1503,136905574064343),(1504,1139516820744937641),(1505,12544348966810663755796),(1506,2150128559605231334346751075393563),(1507,27808430103891370167140360),(1508,136905574064341),(1509,16711950549),(1510,14362591365),(1511,16443228326),(1512,3121509),(1513,1607853794636169276),(1514,1049431629024125013),(1515,881516070503235676836121051156),(1516,136353871331448),(1517,1148555359034204353),(1518,423388948346871828),(1519,8449514115399096279176),(1520,123708011520159),(1521,106115557081245),(1522,1148555359033999519),(1523,1950076232515354632),(1524,841868142865338988141386137620),(1525,8560158547195238596744),(1526,38388006841633956014825492),(1527,1062977069167222960),(1528,9003038032051945513128),(1529,4685909894469455093792),(1530,257515709381291294091886362632),(1531,8302007728900270194847),(1532,103916332499109),(1533,314470321470415540720478142508),(1534,16979525656),(1535,140200686035104),(1536,106114684551325),(1537,7121298999746992775313),(1538,1139515171947372698),(1539,703177750965524787600768081940),(1540,106115489857695),(1541,1013428677844263072),(1542,139101174309024),(1543,869296994342117521),(1544,123708011520157),(1545,999917878962176135),(1546,8781442908838572581009),(1547,905329639316062343),(1548,12953551008),(1549,4612231011163079073852),(1550,4686036011203080978492),(1551,3166850113202627106908418604445470220431294481),(1552,544992735825420370),(1553,513186355233304162831088211282757472034886),(1554,38388007003775638906044445),(1555,1144045711019024558),(1556,1013431976714756297),(1557,1139544860908699805),(1558,1139516821416091817),(1559,210562785665109),(1560,140200686010534),(1561,4686036011203080994878),(1562,103366240837765),(1563,139105000005820),(1564,38388007003775639040278559),(1565,124806717800596),(1566,1071982620496699568),(1567,9335079445721427484759),(1568,1031432078955454612),(1569,9261364533069014925476),(1570,15348186522466875359270),(1571,8117540287063193264261),(1572,38388006873161902521286687),(1573,14020088513048594579485),(1574,9298023808193663434908),(1575,1031423832416747653),(1576,16040476847),(1577,1013431976714305681),(1578,109960827576452),(1579,13208364209916567396390),(1580,37783396443444095414935572),(1581,1044948926493753519),(1582,54708505568571483967103049),(1583,38388006850642804872568861),(1584,314474552120375782775898505247),(1585,130870905739045294737457183),(1586,64381941429492603098791988),(1587,8301827554674377588872),(1588,123314344747336099095494722),(1589,13208332683068834390054),(1590,4686035992509906690079),(1591,140204712632501),(1592,7859218307238809895077),(1593,1031430430090764457),(1594,38388006850642804537008153),(1595,12953575596),(1596,1148557009912299701),(1597,139101174472878),(1598,51081027052388001851809865),(1599,1135011022027219100),(1600,140203706007731),(1601,1117002666804584549),(1602,1031444175731146949),(1603,16711950537),(1604,14093884498192089227295),(1605,140202632265900),(1606,1148539962448511135),(1607,9298185943824139460677),(1608,14093884498192089202719),(1609,1860056470931382303),(1610,36573843403010711197311001),(1611,105565196853300),(1612,1032498818955718821412696924228),(1613,16711868629),(1614,1031441424804364421),(1615,136351521972276),(1616,6641539488606366998553),(1617,64079746868077093224218708),(1618,12986944727088862855199),(1619,1117009261458006041),(1620,1008928926440464542),(1621,38388006895683750760792096),(1622,4685909893919564873760),(1623,136353871233054),(1624,1531277205727518788),(1625,12987079838376621506589),(1626,12987079838376621940768),(1628,314466089898014508338383159316),(1629,77078171589914098054824056),(1630,586815014419263926450411569160),(1631,33551602663459632861003820),(1632,139104932921560),(1633,1139527266910601300),(1634,9408812373322977894601),(1635,981897982156210240),(1636,37887298265750795507885342006801834129),(1637,9408708775685859311775),(1638,1720444882952609823),(1639,140200685936800),(1640,118210385412126),(1641,1144032512651067518),(1642,3137817),(1643,14130629332913497563162),(1644,12987070831176964505632),(1645,208924121587772),(1646,269902967459890680502558244892),(1647,208915598762076),(1648,140204712829121),(1649,1044961020786090148),(1650,1711436584052023325),(1652,72241877984119475637133508),(1653,140202833731774),(1654,9335083944373252595860),(1655,262470492148165809933201719312),(1656,1139531116745236676),(1657,140202632290485),(1658,138552894587004),(1659,1139538263033618577),(1660,70126147096801536703266948),(1661,2251617368972795316747496375877660),(1662,886471457437845056170932953120),(1663,869298644079050780),(1664,139101174407316),(1665,13134568226422474448964),(1666,139101174407332),(1667,140200686092464),(1668,210015244607582),(1669,134702322122836),(1670,9003002018100078477460),(1671,8560194582591139094664),(1672,115465402853049207104331808),(1673,108312969494662),(1674,99135754568056224505602065),(1675,38388007003775639711367199),(1676,76170185763930494244798588),(1677,1139540462862344349),(1678,16980582569),(1679,1603340298196131908),(1680,140204712902863),(1681,1148557009576493229),(1683,8449581680390569533588),(1684,8043748802220925706372),(1685,1126034062563754162),(1686,269902968788186869195566759980),(1687,9002857884217955950761),(1688,9150485859658302169097),(1689,981902380337037398),(1690,106115489988783),(1691,106115489988767),(1692,1711471770773463132),(1693,1148548762098712766),(1694,1148557009912078527),(1695,65289853509026811628535944),(1696,140204712902837),(1697,1531274456948449348),(1698,140202632290476),(1699,117110941851805),(1700,9408839395470833492175),(1701,76472970796824789261975684),(1702,106115489988671),(1703,106114683756605),(1704,1117012568382709880),(1705,106115624206369),(1706,604183655912936430039030988932),(1707,1540287703248609299),(1708,57430543936511419664228425),(1709,7708157486397782161131526119137362),(1710,1148548761964232863),(1711,9372080983420290474079),(1712,140201625632927),(1713,139103590703292),(1714,38388006895683750760775712),(1715,38388006895682649101434911),(1716,108202919607636519910301769),(1717,122408425186410819356295234),(1718,119688342092277903713206338),(1719,136903493492905),(1721,12987070831177568526368),(1722,12987070831177568362525),(1723,12953534641),(1724,8154415732221310812292),(1725,574473094970082798742581878982),(1726,59485508650031222213458178638443257922),(1727,8302034751047723122833),(1728,109962438058089),(1729,959366236432547868),(1730,869294244891959444),(1731,106115489857681),(1732,140201625657503),(1733,7674633752568625479820),(1734,1071986468787429552),(1735,105561236873240),(1736,70125667467949770584162437),(1737,9002984002601856114836),(1738,73752444949314404689027219),(1739,29319919527918515347783700),(1740,106390084249006641368277023),(1741,1860056473280561214),(1742,12986944728738600050713),(1743,7969930299079227113607),(1745,657599221734514753),(1746,38387896273767753061204000),(1747,140204712829133),(1750,1589840495839526974),(1751,13208945174268498165830),(1752,1067478469435760772),(1753,12027664488512367419431),(1754,15680200877151237996552),(1755,13208337187768711651407),(1757,7674638256168252850309),(1758,12986944721041146249247),(1760,1148538315999994054),(1762,8560104498502151766149),(1763,1148541612990996637),(1765,23690420328),(1766,4464580493531580956704),(1767,14020088513050138124341),(1768,131405062922374),(1770,1697910392141611040),(1771,16711852233),(1772,1121518367436087431),(1773,12986944728737324933137),(1774,1121530463204942039),(1775,122609909424262),(1777,445696196653691592624480722996),(1778,38388006850642802590851092),(1779,1071984268623028369),(1780,8560262141533687939208),(1781,8818611126460476784800),(1782,76473782561664169179316385),(1783,206716307038281),(1784,139105000005852),(1785,139103590645979),(1786,16980123808),(1787,140202632405182),(1788,63140865368410444705342629295335899156),(1789,140200685994144),(1790,99135754586077220420763656),(1791,1044961021591658672),(1792,9408870925615087616175),(1793,3579091739247999860768),(1794,1540287703718486089),(1795,1860043277261791305),(1797,9408852908468268695711),(1798,16711876821),(1799,37783396443450693290033181),(1801,1062977069368484009),(1802,3579091736499086139412),(1803,314466089897982970494594555924),(1804,206716307038309),(1805,1540287703248683081),(1806,36573843403010710727557149),(1807,1013431976714739913),(1808,4464580493531446640672),(1809,37782510954696409709248544),(1810,869283245211238428),(1812,4464580493531580956752),(1813,36573843403009611350540319),(1814,6973441285742484324444),(1819,8154005873315648618528),(1820,9003002018649833898131),(1821,52896666541324006669254792),(1822,604181237950603200797040853126),(1823,1071986467646464175),(1824,1139534415481462938),(1825,188022998655063),(1826,999919528296767623),(1827,16711876777),(1828,38387453493361538668937248),(1830,7563957791726800871560),(1832,1148545462221480112),(1833,129757943029936),(1834,1013427027637182621),(1836,12986944727638752878617),(1837,67103352950441144154128518),(1838,869298644079419559),(1839,206716307021897),(1842,1148557008301646017),(1843,8560302678878136598664),(1844,1648386740299874343),(1845,9371954918370355814558),(1846,125906229428372),(1847,1261083214357930004),(1849,108209708009455645025157126),(1850,125906229469332),(1851,38388006954232195318456352),(1852,15385147560759206117436),(1853,119860593524760),(1856,792726454291046533),(1857,14020088513049064284205),(1858,12986944728737324982289),(1859,235851553103957),(1862,3800484194429417627686),(1864,589330793883514454853947883652),(1865,37783433305411992103944221),(1866,136905574064329),(1868,16712106153),(1869,16711590057),(1870,117110136447109),(1871,106114818891945),(1872,37783396443450691880722449),(1873,8449599694789079015572),(1874,1144031963700273247),(1876,8560081978854747472005),(1877,194070111248454),(1878,12618721501774017650773),(1881,2576128491667288936085707345477676),(1883,1585320401457225760),(1885,17614238560735380151456110419145769004),(1887,1121515609998917656),(1888,2040041),(1889,136904767930392),(1890,1139541563179376841),(1891,136347495440437),(1892,9371954918371362455710),(1894,262470492037476332790507159556),(1895,73751411787505796151033880),(1896,626471413061271037147977580700),(1897,1044931881915957381),(1898,1116978477548609557),(1899,66498890031625530464845957),(1900,1540300897388216351),(1901,896324638145159302),(1902,1121495274604167220),(1903,519972560685230346670207241320874834755615),(1904,36573843403009610880327697),(1905,8302025743848535761041),(1907,1135026966690889852),(1909,13134550210374361653293),(1912,8301994210404135673992),(1913,1711437685778645052),(1914,3800421139085892550676),(1915,9335052399378812108852),(1916,1860043276791988297),(1917,123155973701728),(1920,21104030009139818081447655068085469228),(1921,12987079838376689066064),(1922,15089819494548301324294),(1924,119688268305299409180672066),(1925,1139536613296603300),(1928,140204511576257),(1929,125907236135081),(1933,869283245211238424),(1934,981897982156111924),(1935,17114579116),(1937,657599221734514741),(1938,8191165085937522180148),(1939,7084207323526202335257),(1941,125906699329705),(1942,1008905279020638229),(1943,119860593524904),(1944,716158111652544540),(1948,14020088505352482988085),(1950,12080586817),(1952,12819202207),(1953,1134975281522974741),(1955,1139536612960837796),(1956,13134550211474074664996),(1957,98966516178965),(1958,1139540462862188701),(1959,1062973220607885481),(1960,108209708009455645226483718),(1962,815233455163146264),(1963,9335007370533055725717),(1964,126035128804232467466305562),(1965,12102005421855090442248),(1967,1071980419862626473),(1971,136904298799273),(1972,13135149224309576999010)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2c6288655159d 0xd7c37b8b870df6 0x340a57fc2df12e6 0x27ac1d382031566) (w 0x3a432d85550eca 0x2acc68e8a029567 0x2bfc28b89af127a 0x2ace5038c9b1382)) (q (w 0x190c37a86dd13d5 0x18fc57f8517135e 0x3742559ca071566 0x1d042858c13190e) (w 0x171437b86c50d92 0x31e45014aff8a2a 0x27aa5afc5450aaa 0x2dd406c831d0406))) (q (q (w 0x21ac2cc87f5038e 0x198432d8cdf1452 0x19865af86e1055a 0x2c9463785db0b15) (w 0x176c3308a028bb7 0x145c28889af1382 0x44c48081951772 0x2bfc4ef8ab312b2)) (q (w 0x281c4e881f913fe 0x143428541f993ea 0x7e445e45db8986 0x1986326804e83f3) (w 0x347a503c657009d 0x1b242854ab3874e 0x2d7e37b847115ff 0x24f25b6c1131201)))) (q (q (q (w 0x1f7a5c3c5151c8e 0x27d2637c10d022a 0x27d656386f10c82 0x27042b1880110d6) (w 0x1f7c5088e9d11be 0x764795811513d6 0xb94027895912e6 0x27fc32d810d05c6)) (q (w 0x7e445e8a03170e 0x8141c247df93a2 0xb9427d8958970f 0x13c3cf89ff05c6) (w 0x13ee3ef89d1117a 0x21da3efce47009d 0x16ac4f58d0913ea 0x44c0ec89011e56))) (q (q (w 0x27d6172893d12e6 0x27d44ff843518dd 0x289468e8cda98df 0x2db263cc30110ea) (w 0x24f463c8a2f0b56 0x27d44ff873318de 0x27d645e89df13a2 0x7e44fa83af12b1)) (q (w 0x2ddc50143af89f6 0x195459889c10a5a 0x44c48081950b56 0xebc4ff865b127a) (w 0x7e445e84fb13be 0x3943a741f993a2 0x10c05a87e1023a 0x1cc427b85ef08ca))))) (q (q (q (q (w 0x28ac49c888f02e6 0x1ddc3c08af9103a 0x21dc43c8195181e 0x1ce447b88d510f6) (w 0xd6c1ae83551612 0x168c4c089c1068a 0xc5458540438dfe 0x2ab205ac1a10aba)) (q (w 0x29821d7c1fb053a 0x4da232cdb708c2 0x5d406a82f7029a 0x24f6257862e829b) (w 0x5d472049df938a 0x17f44ef801913aa 0x1bea4efc56f0c02 0x15bc36d87290d4a))) (q (q (w 0x17f44ef89f58e16 0xb944b449df8ade 0x254556c8b314c3 0xb9445a4b6d8032) (w 0x1802637c96b181f 0x31ba0bac56f02ea 0x277c5b681751c82 0x5d62b786010372)) (q (w 0x25424efc56f14ad 0x304c1f44b6d85c6 0x10bc264850b18f3 0x32dc00c8c6e996f) (w 0x1afc45349df93be 0x22d4720814d0e5e 0x15bc30089df0032 0xd54354838498df)))) (q (q (q (w 0x3540a681370e5e 0x6fc0ba85fd1c82 0x31bc5b6856f0c02 0x15bc38589df1546) (w 0x27d44ea49df8032 0x642b785fd196e 0x15bc2fe84af13be 0x25a40af894e93bf)) (q (w 0x47417282e301b2 0x2664378885f0eee 0x223c4d28df100c6 0x15bc385893d1166) (w 0x25a404a896a82bf 0x150c191814a927b 0x254262885912a2 0x22ca4ccc56f0e16))) (q (q (w 0x2a44396899905ca 0x57c0e0893d0e16 0x18042fe818702ea 0x26664ef8cb70ade) (w 0x150a4fac2e31165 0x131442c899701a2 0x266415b89f50dca 0x17f4385815f037a)) (q (w 0x277c2b78601030e 0x150c17b814a81a3 0x15bc38584c510b2 0x17f435286f28297) (w 0x1cb40a589c50e52 0x180438580d1151e 0x3464ef81750ade 0x3420a5c2e3129d)))))) (q (q (q (q (q (w 0x3462b785fd095e 0xcda0afc2e31169 0x64c44041759be2 0x64444349998352) (w 0x1d524efc99911de 0x4542194755829a 0x1b8c1e381f1006e 0x89c17b80930e5a)) (q (w 0xde3858429026e 0x24e33e832f0e5d 0x1f403d80d5006d 0x39043d8870b1546) (w 0x15bc06885130a1a 0xe2201bcc0d0b7a 0x4c46bb867d18ee 0x44c01b83311386))) (q (q (w 0x1d5402740379c82 0xde2b78e41006e 0x1cb436d86e50a49 0x1c2c2a080d1029a) (w 0x1cb203dc0370ade 0x25420f8c6c914ce 0x275217bc94f0032 0x27121c4c8b505c6)) (q (w 0xbdc1c4801913ea 0x37b436d83c78dca 0x7c42a180371546 0x1ec2b7870b009e) (w 0x84431081f480f7 0x1ca462a81f18432 0x31ec0fd8bcd179e 0x1ec197837d0702)))) (q (q (q (w 0xdc385856f1546 0x1ee02781c10372 0xad40f8806b022d 0x31ec0fd82dd179a) (w 0x1ca4197837d0702 0x147c1e38aa30e5a 0x15bc551804f00f6 0x1ee0dc80370e16)) (q (w 0x7c600c80951265 0x26921e3c5bf1e21 0x24d228fc88f00c6 0xde03d8037181a) (w 0x2cfc539851b1985 0xdc00c807b0a4b 0x150460681f08a83 0x257201bc07b006e))) (q (q (w 0x1ee4a78a41012a 0x7c666180950a49 0x28661f80a1009d 0x3402292ca830709) (w 0x7c40df85419eae 0x28449941f18142 0x188468e8ca68c43 0x22cc2f181f100f6)) (q (w 0x3341c2407b8142 0x341419581eb18ee 0x7ae0868b968143 0x2c0c496857b1372) (w 0x24d2050c07b0142 0x24ca0f8c07b021a 0xf8c28546218dca 0x1ee407f88588eab))))) (q (q (q (q (w 0x24d43dcc4c30a1a 0x1884499857b14c6 0x286050807b03e2 0x25445e5807b0711) (w 0x2d6402d41f180f6 0x7c41958bc1185a 0x1ee202dc57b0142 0x16c5028c11021a)) (q (w 0x52c4e2405b8142 0x22cc60881eb0f3e 0x1ec050805b1372 0xacc16b852480b7) (w 0xe1417f8a8280f7 0x34ac25b8b888143 0x1a04123821100b2 0x28463b837f05b6))) (q (q (w 0x61c395872d0a8a 0xc646088139181a 0x93a0a5c07b006e 0x142c1cd81df0046) (w 0x17cc2fc872503e3 0xb8c78e42d78d9e 0xb5c0e54525915e 0xe141ad8c7705b6)) (q (w 0x30340a5870d1506 0x52e08a8c111676 0x1cbc2f985f903e1 0x31dc1bf82db0d7e) (w 0x52c36286c90142 0x43409c8c0d00f6 0x45401b83191822 0x11ec23c827680f7)))) (q (q (q (w 0x17e4285839b001a 0x320a5c57f0be6 0x142c2fe8471089e 0xb5e171888483e3) (w 0xb5c03182e31299 0x19ec00642d79a62 0x14920f8c1f10b86 0x1e7c0f8842d084e)) (q (w 0x5d44ce41f18296 0x8620bac63f1da6 0x340a18cced300ee 0x19344f7444f874e) (w 0x1bc44d989f9089e 0x1dd450e885d0632 0x5d416b811d0ee2 0x2b5c33581f10a26))) (q (q (w 0x7ec16e86d10296 0xdf41c08c7b14ce 0x2cec086811500f6 0x30343d8818703d6) (w 0x16c26880371822 0xe04602407b8f3e 0x93a0bac37f1506 0xb6c0ef80230d7e)) (q (w 0x4e40ba838518ee 0x43408a881f181a 0x288c09e83770f96 0x7c601b871500f6) (w 0x2f14549834f02d9 0x307c0ea85610a9e 0x1e043b0877f058a 0x113c22e8097105a))))))) (q (q (q (q (q (q (w 0x22e445d8e7b04ee 0x193433d86991162 0xa8c31f866b0cae 0x52c16e8ed315ae) (w 0x31ec533825103f6 0x13ec0f8830106fa 0x399446288ad0032 0x21f40c38f4b1146)) (q (w 0x4e40ba88a90f62 0x43408a881f181a 0x1f2c02d84d103d6 0x1ec511813d06ee) (w 0xe2201bc0370e2a 0x30442a089511a3a 0xdc02d801909a2 0x170c2898754806f))) (q (q (w 0x43420b839c80b7 0x12641f1805b022a 0xdc027407b8a26 0x34cc00c8b2c806f) (w 0x52e2e18d7e812f 0x13a068c5bd01a1 0x844027416d8ca2 0x7ae035804e82eb)) (q (w 0xe620f8c5750591 0x31a151c115021a 0x291a14cc4b10532 0x30ec5c942c98de2) (w 0x9ec67742d783da 0x1bb407d882284f7 0xe6c1ce850a8633 0x1fa445280148703)))) (q (q (q (w 0x12662a285550aba 0x140a27dc00312d5 0x24ca292c87715f2 0x3aac6ba45419c8e) (w 0x18861598d768bf3 0x333c34ccacf0716 0x1b3e1af8c1918fe 0x22ca386c1df0421)) (q (w 0x3a64499472585be 0x2f9a3aac6cb0e5b 0x70441c851f8a3e 0x1b3c63580e1030e) (w 0x30c411081f711aa 0xadc3aa872512d2 0x5f445989bd07de 0x1cb6370872c82fb))) (q (q (w 0x45a0bec17d129e 0x5f44df4755819e 0xfbc290854082fb 0x24ca0bec17d09f2) (w 0xfbc2f185210df2 0x10c6ac454189f2 0x271c4a7872512d2 0x150436586db0dc2)) (q (w 0x27242d188b3137a 0x85a021c9bf02fa 0x26fc74681f70caa 0x1dd616f89688a83) (w 0x2f843ba479f853a 0x13e45e689bb1166 0xa4c32a82188eeb 0x23dc2da854103ea))))) (q (q (q (q (w 0x1fa40ff810f0092 0x5f44e489bd0eea 0x1cb44a789330086 0x1e7c58986ac8087) (w 0x124432a81f70d0a 0x42447b85b51d1a 0x22cc4de860907aa 0x253c499817d1392)) (q (w 0x26fc32180430e5a 0x14547234043937a 0x6404a89ba82fb 0x150632a8ac48923) (w 0x3c7223bcb6308ed 0xbda396c5d50b9e 0x1f8a17bc951012a 0xf4c1fb47758cae))) (q (q (w 0x1c2461b479f9b6e 0x1f2e2338a928f63 0xfa2411c3e90bb5 0x306c26c482d88e2) (w 0x22965258a709073 0x18de31c8db30c6d 0x180231cc44d0c01 0x270e2de892d8ada)) (q (w 0x208e21785bd1045 0x3162511c2e51339 0xc62520c5631836 0x1ba427943198afa) (w 0xb8c4ce4a4b8a1a 0xb745c38b4a94c7 0x18da533c2ad03b2 0x44c47946378f9e)))) (q (q (q (w 0x2b160538be29547 0x13b2581c50d09d9 0xab436c4b3b8dda 0x2d660ec8f2a967f) (w 0x1f8e17187e3109a 0x13d25b6c2df0fdd 0x1bb42a2855d1b06 0x2e4e28e84ec970f)) (q (w 0x8425cbc6b90a01 0x12cc7714bc183fe 0xab40298c30979b 0x30b62b18c5c980b) (w 0xb1435d86c116b5 0x155450646bb8eba 0x28744f084d48d83 0x17406f475d94d2))) (q (q (w 0x15642f840df80c2 0x91c0e849e1891a 0x2ae20e8c225047a 0xeec67c4ab9806a) (w 0x30fe1448be296b7 0x3a625adcb5b1a4d 0x121c5ca4c558dbe 0x6cc3a64c598b42)) (q (w 0x282c62a894498df 0x4346694ca79392 0x161c2ba800c996f 0x334e3768d949987) (w 0x111a5bcc57916f1 0x202a223ce730f1a 0x76416e8a9b03fe 0x78c63b82ad0dda)))))) (q (q (q (q (q (w 0xb8c4a2896103ba 0x33c06a81588f1b 0x4ee29e813a99b7 0x1e36653878d1391) (w 0x25ea669c4c719a5 0x2314653878d05ca 0x329e14e82128f1b 0x13c266fc57509e1)) (q (w 0x339e37684c701ea 0x330628b86531981 0x1ad25f7c67f17dd 0x164a68fc6770c9a) (w 0x3592692c425085e 0xf8c0064d2b8b46 0x113478e4d299a52 0x3c72239c53708e6))) (q (q (w 0x9d40584d658ada 0x9ce139822c84eb 0x23b26b8cedd1251 0x35fe2d58d758226) (w 0x3c726cac11312a1 0x2407f4da18946 0x36ae1928d549b53 0x3c726d9c1bb1b0d)) (q (w 0x213224fc49f0952 0x36e608a8db7821a 0x302c52c87910c01 0x181c2de849e8f23) (w 0x1b1437b4a598c02 0x304c6e84dbf8e82 0x37260be89289b87 0x3d9c00386431299)))) (q (q (q (w 0x255436f894f12b2 0x25444ab89290dba 0x19544944dc99b92 0x37446e486f49ba3) (w 0xff403188a89b93 0x2214378885d0fb6 0x12bc259894d12fe 0x92c1394dd1890a)) (q (w 0x9ce17986b50d66 0x9cc25788111ba1 0x257414e838b071a 0x50a6e8c9291b92) (w 0x1c7438d83011a9a 0x21ec43a8781144a 0x3d7c335868514e2 0x21844a6829d1e9e))) (q (q (w 0x6e446588ed0b6a 0x255c4948dd1037e 0x13e417b895f0dfe 0x35920a1cdc912ba) (w 0x143452c8c0b16f2 0x3c141ec83fa94b3 0x1aac14586969a9b 0x1ad4335844e9acb)) (q (w 0x46c3fb84851052 0xe9c4548bb50342 0x1b7c4aa894f0c86 0x35c42ae86550dba) (w 0x254c4ab86f51ba3 0x374e32a829d1b92 0x65408d87ad1ced 0xe9c2d586431152))))) (q (q (q (q (w 0x253c4ab8d710aaa 0x1bd436e86df12aa 0x374c4658b3711da 0x37244a98655053a) (w 0x2c5e14d8b168f5b 0x46a3d6c7ad12b9 0x36cc0ca88850926 0x232c59b878911da)) (q (w 0x155414e86551ba2 0x2d0c6b88dc912a6 0x1b7c4a788a907de 0x25544ab86431d32) (w 0x7dc6224dd18eca 0x1a143358b130eb2 0x182432186b30d6a 0x31163c48d068eb3))) (q (q (w 0x1b2457f8dc30e81 0x37444b04dc38d8a 0x1eb6494895d0f5a 0x1eb44a68dd7129d) (w 0x4647014dd192ba 0x37442aa84b9156a 0x321c4a988a91ae2 0x4664ae87ad129a)) (q (w 0x37462aa84b91b2d 0x25446e9c51714fd 0x1eb44a681191bc3 0x168c6f0411992ba) (w 0x253464389530232 0x177208cc95d0f5a 0x1a440d98d7710a2 0x1d0c3a28387070a)))) (q (q (q (w 0xa2c3c4438786be 0x14fc431838717c6 0x145c36286cb12a2 0xc7453f88a90dea) (w 0x254c08c89610ca6 0x25743d6894d190e 0x12e42aa84aa8233 0x1a4c5f78b32870f)) (q (w 0x35dc72886b31e3a 0xe1229fc7110e1e 0x145c53245dd8c42 0x28a435c8d968c43) (w 0x232c2ae8f4b0f5b 0x218e6b286b490a3 0x2f8a53fc3011a55 0x2cdc0d98c090516))) (q (q (w 0x300461f8d869667 0x300614e8928966f 0x332604c4a71bfd 0x1f22066c28b18f6) (w 0x1f2620a807100d6 0x293c61fc6a90435 0x3c74086843303ce 0xf9c48984a70806)) (q (w 0x100e1dd891f0f92 0x100c20c80711b6d 0xeec48f87c907ce 0x134c31f88111252) (w 0x100c28788108807 0x370472283e88807 0x9d6240827487d3 0x1d3e030805d0e9d)))))))) (q (q (q (q (q (q (q (w 0xbda3e4c4af1021 0x2f9c42f4a4f8226 0x1bc40c58d6580c6 0x232c7a588851152) (w 0x15ec2c184a1129e 0x128624d8811129a 0x151424285ab1c51 0x12844a9849b1022)) (q (w 0x128458089608943 0x23b2250c47308ea 0x134a250c4a1149e 0x2044710458383ce) (w 0x22a40d08545090a 0x15dc46587e712a6 0x378622684a11e3a 0x297c6fa81130389))) (q (q (w 0x15dc4548de10962 0xbdc2508f1d0fce 0x1c410d44a1889a 0x79c58b84b5053a) (w 0x43408a843309a6 0x11342c6842f0c7e 0x22a452f804f0942 0x1fe03f8960896b)) (q (w 0x285425585a311da 0x297c25a89510972 0x12142f888171442 0x254c2c884730a8a) (w 0x12d645484a1129e 0xd741c18ac50309 0x23b4562c04f0536 0x22140d68947032a)))) (q (q (q (w 0x12d40c388a90356 0x1644226858d0a7a 0x1f244a984a108e6 0x16462b6849e896b) (w 0x18c45ca4de1896a 0x35144b085a314ea 0x205c51a89291e26 0x25444a983bb0be2)) (q (w 0x22140d28c970806 0x232c4ab84d30962 0x11cc2a284850aea 0x37844a984a112be) (w 0x3c720d2c811096a 0x113440881a50936 0x128629e8ac4834b 0x12bc4428ee112a5))) (q (q (w 0x151424288a90962 0x128478e44b5834a 0x232c44288ed0946 0x297c0d081ab032a) (w 0x38840c3844d08e6 0x22a42a28485034a 0xf641e983908943 0x136426f83fd097a)) (q (w 0x253c4548f4b00c6 0x29643c888850a56 0x17dc2fd84b3093e 0x29a43ed84a112a6) (w 0x2564378885510ba 0x6942398545090a 0xe4625a894d12ae 0x142a052c0a5143d))))) (q (q (q (q (w 0x7c46d044a18986 0x69c47688851196 0x12147108e2b035e 0xc4a7844d0a8a) (w 0x7c60d2839112a2 0xd943a386a30715 0x7c40c388ed128e 0x16444a98e211c56)) (q (w 0x253c2398545090a 0x6941c889510006 0x3c0c2c8895283e3 0x2584378885d103a) (w 0x2544001894f03e2 0x151424281a50722 0x26847a58baa834b 0x127c2b68571129e))) (q (q (w 0x4644a386ff0a8a 0x7c60d2895d1ae2 0x142c0278bb10df5 0xe4621785391c8a) (w 0x25441c88b5f1e39 0x2574226847303e2 0x1c7a0f8c5f7034a 0x21b43f88a21172e)) (q (w 0x35c425c84d91582 0x11cc2fd89148723 0x25fc25ac1a512ba 0x253c4d08f4b0722) (w 0x35c42a2856d0ae2 0x25744a98119128e 0xdc44764391834a 0x3c7423a8dbe897b)))) (q (q (q (w 0x17dc22684730722 0x25744a981f112c2 0xfbc4164391834a 0x11d425a894c88eb) (w 0x352478e8e451b82 0x7c44b0839112a2 0x113423989530bee 0xe4634f874083e3)) (q (w 0x6944ae853b0df6 0x12ac25e447588e6 0x190c08d44b58972 0x145c4a68b4312ae) (w 0x22a40d684b512a2 0x1b7436f8955129e 0x1d141c884750dea 0x7c42398545090a))) (q (q (w 0x69408c894712ba 0x36b42f6411b8a76 0x12146ba85ab069a 0x35c408d89610a8a) (w 0x251c0f881ad12ba 0x26821c8c1a50232 0x28544a78b270aea 0x289451085a30a8a)) (q (w 0x168c2f68819102e 0x12140d6839112a2 0x4644a381f10a8a 0x25746b8811b12c2) (w 0x128208dc8a9034a 0x38342c643918a22 0x11340f885e30236 0x6944ae8d710e2a)))))) (q (q (q (q (q (w 0x182406f83fc88eb 0x25544ab897f0c7e 0x24a44a487650dea 0x1f5c23a8a430a3a) (w 0x25442f888171036 0x1b7c45481ad0722 0x3c742c6847109a2 0x11cc2a284850236)) (q (w 0x7c42f18715089a 0x4644a3895d1ae2 0x168c703411b834a 0x11ce52f895c83e3) (w 0x24a223ac4cd1071 0x31ec5ae44a18cae 0x35c4269895c896b 0x37cc78e44bd8e2a))) (q (q (w 0x302435a8c5b0236 0x19d431f80cd096a 0x35c44ae8c97097a 0x293c4ae44bd8e2a) (w 0x3c7229cc7151ae2 0x21322c6c5d10bae 0x33464b410b8216 0x164638a8d7112ba)) (q (w 0x174638a8d71193d 0x316c78e811b1325 0x251c25a8c090d6a 0x19d432585910ba2) (w 0x1cc02744b58dc6 0x16ac0ca85ee8b23 0x17b62128e6a8baf 0x12bc28987e70bf9)))) (q (q (q (w 0x35c44ae82f712a6 0x3b6c56845f78e2a 0x130c53c84ed1a52 0xbdc1f3894f1522) (w 0x24fc38a8d7112ba 0x17ac4a785450a1e 0x4940b745fb9706 0x142417b40998132)) (q (w 0x49638a8d7112ba 0x2b345fd827d0c1d 0xd346668eb70bde 0x97458089610b56) (w 0xd8467e863b0d0a 0x28744178a35103a 0x2154429885d0f8a 0x25644a486f110be))) (q (q (w 0x18241e784bd07de 0x66425a895512ae 0xbdc1f181250bee 0x23b438a8d7112ba) (w 0x9da0b7c8850a72 0x18ec34281f718ee 0x1bc4429882f06c2 0x4c433e8d77045a)) (q (w 0x13242bb8ad10e5e 0x4f42b480bb1a52 0x255c30483cf097a 0x14e405784b512aa) (w 0xbdc1f1812507ce 0x251c38a8d7112ba 0x16ac2fd40af82de 0xd843428b0112c2))))) (q (q (q (q (w 0x214c42e882f103a 0x12d44aa84bd0de2 0x17dc0cc8957079e 0x257417b83e3024a) (w 0x14e447687151ae2 0x2be05788cb110a 0x49649486571c25 0x4c625886571bcd)) (q (w 0x1cc3578f690429 0x7dc4948657053e 0x20bc1b0863b0d0a 0x1bc442a8853143a) (w 0x255c30483cf097a 0x255438a8d7112ba 0x2be05784b1096a 0x25744a98037192d))) (q (q (w 0x3bda0b7c7151ae2 0x35c44ae88a905ca 0x3d3446542158e2a 0x20742f58b830a8a) (w 0x3b1413486f110ba 0x19ec25384bd0d6a 0x5bc17b8a79129e 0x128438a8d7112ba)) (q (w 0x19ec09289470336 0x176439688ed094e 0xbdc4b082150b32 0x5bc38a8d7112ba) (w 0x42e088810a824b 0x104c1d0823909b5 0x85601c806b1e0a 0x105a134cb610e71)))) (q (q (q (w 0x17bc24282778942 0x454454884d032a 0x207405782f7021a 0x12f40b786f110ba) (w 0xf9e38a8d7112ba 0xf9e1f3853911d9 0x232c58c80bb1e39 0xbdc0ca81a111da)) (q (w 0x5bc38a8d7112ba 0x300a05dc5d1128e 0x1afc49444178542 0x151446585691a36) (w 0x22a405d85eb1706 0xbdc1f3850f129e 0x217440e85d1128e 0x257425e816f0de2))) (q (q (w 0x4946bf87151ae2 0x35c44ae82f702de 0x35fc0b740bb8e2a 0xbdc05d8d2112c2) (w 0x49638a8d7112ba 0x136c06d80991e09 0x1c420983a10472 0x1dec41d89290cae)) (q (w 0x32d46348cef0f36 0x17ac2f78eb71706 0x287451a881d199a 0x214c42e878114d2) (w 0x253c426885f10aa 0x43408a81950de2 0x23b428588a90a1e 0x34844b081250a72))))))) (q (q (q (q (q (q (w 0xfbc17b89591292 0x257425a8955097a 0x5bc05787151ae2 0x26605d849b08ba) (w 0x35c44ae850705ed 0x9dc42641258e2a 0x2bc092810d022a 0x2ec17b80990936)) (q (w 0x26638a8d7112ba 0x104c1d0848b1a05 0x20ec10a884d00e2 0x25644a4879b0846) (w 0x1fb420e42158c12 0x6ac17780cb0f2a 0x32d43ee85e709b2 0x1c142a3859d159a))) (q (q (w 0x85449440cb94d2 0x95c51a881d0196 0x214c42e8a69143a 0x34844b086f110aa) (w 0x12f41f78d7b024a 0x126c22e8425015e 0x130c4a784cb096e 0x35c44ae816f05ee)) (q (w 0x2ec4ab86090e2a 0x22a425a89550132 0x175458040998942 0xe8c5c040af8d22) (w 0x1cd423483f68177 0x3732065c5a7090e 0xfc1f041258c8e 0x1cd42f283f707fe)))) (q (q (q (w 0x1e843e7883f0d1a 0x179a01fc0cb0fc2 0x29c2065c5a7090e 0x289451a871b19f6) (w 0x307442a885305d6 0x5be37f86f11866 0x85617b8ea112bd 0x39e073839509a9)) (q (w 0x8e66a281cd1a45 0x23b212bc3451865 0x251a088c1950222 0x9de3268f3d0896) (w 0x2f3c2ab8d0d129d 0x344c0dd8c771196 0x8c10880c703be 0x434426806d1d02))) (q (q (w 0x2a440e540238a8a 0x15142ab855d12be 0xe0c12b895e85df 0x232c0dd8be31bea) (w 0x13c01181fb05de 0x18644aa40238542 0x400f82579d46 0x17c426811d01e6)) (q (w 0x255c2728393002e 0x2564003894f03fe 0x64a685450a06 0x3cc077802104ad) (w 0x1ac0e9884d023a 0x2b9c1098ed300b2 0x1f8432b876d0002 0x3a1422f8545129a))))) (q (q (q (q (w 0x140c2f785eb1d6e 0x1ddc50e8a21103a 0x253c25b86bd0982 0x217c42a885310ba) (w 0x252437880071842 0x4f408c829d12b2 0x134a000c22112a6 0x7e26380f31d46)) (q (w 0x21340388583042d 0x7e408863f003e 0x20440358ae7192d 0xf9456f401f803e) (w 0x1a444b0402180d6 0x18c414e86af0f8e 0x1ae451489570cd6 0x23b439885a50956))) (q (q (w 0x18fc0c38a5f0366 0x3c7420189511152 0x15140d285870aea 0x205c5108a35003e) (w 0x3be03887ea803f 0x396425c801f129d 0x3cc27a401f8956 0x69637483bb098e)) (q (w 0x7c2a28555129e 0x3bc426810d12a2 0x7e04c895f0c7e 0x134c00f806b15cd) (w 0x6cc47681bf12a6 0x78463b83ae803f 0x1b3463b83b281df 0x3a8c3dd8f13029e)))) (q (q (q (w 0x2f8c1dd84c701e6 0x4344a8414f856a 0x21340a7894f070e 0xa74077821b00e2) (w 0x7c0ff81fb09a6 0x6cc476809912be 0x7e31f81bf12a6 0x22a452f804f1022)) (q (w 0x257c49c800081df 0x53e4a882f70b4a 0x95e2cc85ab1e49 0x2a4a15ac2a10809) (w 0x100c37842ef8b3e 0x1b7c37c8928872b 0xf8607c8c648767 0xe446ec80cf0735))) (q (q (w 0x232c0d08dcc8723 0x23b21f3c5450b0e 0x22a41f3858d192a 0x16641d9895d0806) (w 0x15e478e43ff8a8a 0xffc4a985c3080b 0xf0c15143ff8a6e 0x16f42e18f1d083b)) (q (w 0x42a225c3ff09de 0x122e27785ed0786 0x19bc38e82350c39 0x28ac68885491526) (w 0x23b40ca834f0bd6 0x29c412f848b0b1a 0x28745128a35103a 0x30cc42a885310ba)))))) (q (q (q (q (q (w 0x1bfc22589530de2 0x1ba41d0895f12aa 0xffc27884ef0dca 0x130c4ac89490b32) (w 0x257420187331152 0x340c01f42358766 0x15244a68a930cde 0xd3c68885eb077a)) (q (w 0x1f6c40e82a306a2 0x30cc5158a1d146a 0x2154429885d0dfe 0xe84378895f12aa) (w 0x13c427786e50dd2 0x130c27c89591292 0x16ac1d9895d0806 0x257a01fc8a9032a))) (q (q (w 0x23b213bc3bb04ee 0x1a1453885ab0216 0x254c14f864d0d5e 0x221413b88010cd6) (w 0xf144a68d151252 0x257445484030776 0x46c2a283a10766 0x26844a3427792a6)) (q (w 0x16ac47681b70362 0x24a20d8c1870bd6 0xbc0d880c7053e 0x34541e588850052) (w 0xbe60e83a107de 0x253408a83bd1b6d 0x2fc0db8a5e8363 0x17ac2d588ed0152)))) (q (q (q (w 0x16242c288cb0342 0xf2c442802f12be 0x9dc0d883ef1a2a 0x289420185450236) (w 0x1f6c4298a3510aa 0x254c1ca885d103a 0xe841d9895d1152 0xbc01f8d74805f)) (q (w 0x6840b7402f92a6 0x2fe2d58d9c807f 0xbc27785451aea 0x254c1ca885d103a) (w 0xbe1d9895d1152 0xa8a0d8c1b917ed 0x9de2618a4b078a 0x2fec549825b0e6d))) (q (q (w 0x9dc4aa86090cda 0x20bc37f89591292 0x257c3788853146a 0x257420184c310b2) (w 0x300435842778766 0x9dc2d88a710d0a 0x200433581b111da 0xc5c5128a35128e)) (q (w 0x215442989a10612 0x257c20186f1183a 0x232c1d9895d10b2 0x3c74261895708ba) (w 0x151408d857d0ada 0x35421941b1805e 0x130c69483bd0a86 0x17fc0e08a5e84ef))))) (q (q (q (q (w 0xfdc0318485110a 0x1bc442e87db07f6 0x304c1e78277129a 0x13bc3628aff0742) (w 0x130c01781b109e2 0xecc4ae84031152 0x1074277402f846a 0x35fc1f341b1805e)) (q (w 0x6c411ac57912a6 0x257420188a9005e 0x8d4454402f8766 0x6c61d9895d0806) (w 0x20742f581ad007d 0xd4a01fc6f110ba 0x97c3838a93061e 0x1efc37f873914e2))) (q (q (w 0x7043d742358f4a 0xe5608a83e084ef 0x28418088570e39 0x116c335867f18ee) (w 0x1b1401580330806 0x6c419289970d96 0x13c3dc895f0dfe 0x22a452f81b90272)) (q (w 0x10a4261839516f2 0xbc06783b312ba 0x157401f40a18952 0x265c372895f0273) (w 0x4541f0884d1196 0x33c05089531afe 0x22a426189590362 0xbc1d9895d0806)))) (q (q (q (w 0xcc71b84ec8143 0x4f401784c3064a 0x4e44af86e50342 0xecc4ae84031afe) (w 0x232a0d8c9591152 0x6c601781b1072a 0x3c72007c00f1b51 0x22121cac5bd0b86)) (q (w 0x253413b86f11aca 0x16c015802508e2 0x297c08683810a16 0x22a42618189009e) (w 0x3c06c895d0806 0xecc78e8d75027a 0x6c44a98395005e 0xe542fe42778142))) (q (q (w 0x254c13b856d0142 0x6c44a984af0362 0x12cc55488848797 0x1bc442f87770bfa) (w 0x9dc2b683cb129a 0xecc4ae84031152 0x254c1ca802f01b2 0xf8213bc0a10362)) (q (w 0xe5413b88cb1826 0xbc05081b112a6 0x1214011402f8986 0x16ac52f85d7017e) (w 0x257420181151b96 0x14344a988a90a22 0x2082011c8ed005e 0x372c6ed40a197ce))))))))) (q (q (q (q (q (q (q (q (w 0x23b401185ab110a 0x143c4a688a90226 0x257428689530806 0xe0a011c02f0a22) (w 0x2f8c5a7402f97c6 0x24a20d8c289052a 0x29c42680bd00da 0x58c0ad8be3024e)) (q (w 0x23b408881b107c2 0x61c52c8953032a 0x21408541119152 0x254c0ca88ed0222) (w 0x232c454818714b2 0x254c0d588850342 0x446454818714b2 0x257c37281cd1499))) (q (q (w 0x151401189610aba 0x12bc41641279196 0x17142ed8c130bfa 0x8c4b084c30a1a) (w 0x1ba41e28d0c82b7 0x8c78889608363 0x3c741af8df684ef 0x9dc01189610e1e)) (q (w 0x21340488d4484ef 0x4541f08113021a 0x246011896104ee 0xf8403c800b1459) (w 0x333c06180c7008e 0x22140dd808d0542 0x20742f78ddb090a 0x46445486f110ba)))) (q (q (q (w 0x464088840307de 0x17642cc815b12a6 0x8c4b085cf0e5a 0xed41f084ee8017) (w 0x2c4a681150a1e 0x254c09380910e5a 0x1514011896102b6 0x23636f8b928017)) (q (w 0x144459e82a309d9 0x11cc26185450dbe 0x180a048c8a90016 0xe4441b41278e12) (w 0x9de2618511167a 0x49a144c4871b79 0x2a5440743918dca 0x56c2b68404872b))) (q (q (w 0xbee17d826682b7 0xcc10d869d0c51 0x78c73a864d004a 0xf1622f84648767) (w 0x99a1e5ce191379 0x84411fc2f3047e 0x99e0d38e928423 0xf9e1ea85a30a49)) (q (w 0x2be45638a150591 0x15546ad42c990ee 0xb243208a470972 0x289453485a30dfe) (w 0x313a164c3e710ea 0x1bac0f6890f08da 0xf9e2648b2083db 0x2d4a1fbc3111141))))) (q (q (q (q (w 0xffe3758c7716c6 0x101645980191169 0x189220ecabd1595 0x2752225c6e9190a) (w 0x3a22fc9c50032 0x131427984ed0aea 0x12ec2a68f5888cb 0x15b42bc8f2e88db)) (q (w 0x4ce07a813288e3 0x11ce1da84a70831 0x52a245c2eb19b9 0x39a41b0414b8382) (w 0x6f462944b59212 0x17bc2a48eba896f 0x137a25eceb70bd6 0x36bc3a440e781ce))) (q (q (w 0x140a260c6fd0d6e 0x29c2265ca211d66 0x22ba26dca1304be 0x612279c56d0af2) (w 0x1bb454d41298252 0xf8607d83e0830b 0xfaa284c3271a5d 0x3f416b43eb8af2)) (q (w 0xf1e38783c685af 0x352229cc64b1811 0xd6c1ff45478baa 0x15a63238dfc87ff) (w 0x292139c23f04e5 0x196c24540a58baa 0x15de32e8cbe8917 0x8aa2c1c6871329)))) (q (q (q (w 0x192c1b9422b844a 0x16161e88c5886e7 0x15aa2c6c3a70eb9 0x87c13d443b8876) (w 0x9ee3708b56843f 0x9f20c5c18b183d 0x342411a421f843e 0x231463688a2846b)) (q (w 0x17242e582e50972 0x9f617280191186 0x3d545b3806b040d 0x209473a8f2b0ad7) (w 0xc31f8c5f1142 0x1d9a2e4c0191186 0x172e73d882503ca 0xc2e488c50b7e))) (q (q (w 0x3cf413e82e5009e 0x228c2e085ca8b93 0xb9402780030b92 0xc4b28f3d04fa) (w 0xb944b2427d85ca 0x23fc32088fc8b93 0x27ec32089f08b97 0x71c33c8adc8ba3)) (q (w 0x15ac45041c7809e 0x12bc0e388c517da 0x39d479580d90602 0xab4172804f0c7e) (w 0x172446188251e7a 0x12e400c82e504fa 0x28dc53841c78006 0x3d7c33586851002)))))) (q (q (q (q (q (w 0x22c42b185b51e9e 0xe5c32388a11146 0xc45c8421053a 0x22c213ec0191186) (w 0x9bc45d8645187a 0x10866398a8316c6 0x86c210804b1d9d 0x1bac0f28a830426)) (q (w 0x18fc455827d18e6 0x9f60e3804f0006 0xb3461a80d30fc5 0x12c72e86eb0596) (w 0x31cc54182130436 0x34e02781e50c7e 0x10862b18ba9176d 0x10845b4828714f5))) (q (q (w 0x25e437f8f2b0602 0x794001863f0032 0x71c027800301a6 0x16d46178c9081a7) (w 0xe5c54e85cb068a 0x13c00c81d90ba2 0x50413e80d30006 0x71c001827d01a6)) (q (w 0x1b34789880e81a7 0x313c0f680330766 0x42408787ef0282 0x7b6156863f0b9a) (w 0x5040ff87551ce9 0x14c213ec2ad05ba 0x25c40a086450cf2 0x7b413e8abd0526)))) (q (q (q (w 0x7b6027863f12f6 0x7b41af83ff0855 0x13e426881c701a6 0x76454e427d8006) (w 0x13e406981ed04fa 0x71c027800309a2 0x1c7c37e8eac81a7 0x1fc45608a2110da)) (q (w 0xd7c5e18563062a 0x22a46e38f4b1142 0x12e400c88c3118a 0x3c720f6c04f01a6) (w 0x1f2414e8e511a3e 0xf1c269863f1022 0xc0f682e312c2 0x197a0f6c0d3009e))) (q (q (w 0x22c44508f4f0cd6 0x1bfc322829d0442 0x50c17188c31176 0x18fc06984b90032) (w 0x1a3c0f6804f0006 0x257a069c1c701a6 0x29c20e3c8c301d2 0x16b448641ed8ebe)) (q (w 0x23147288e7a84fb 0xf6e14f83da872f 0x108633c82931765 0x12a41e480290435) (w 0x19e478981e10d6a 0x18fc6c083370526 0x14c62ae8a3a8793 0x26f22b5c2251899))))) (q (q (q (q (w 0x17364e685c98032 0x25aa2a9c48d0aa5 0x175e4bb896901a6 0x26b22f6cc5d1261) (w 0x2a741a2873717f6 0xc5c4298a350bda 0x307437883010612 0x2f0c25d897d0dfe)) (q (w 0x31741f984df075a 0xeb63758337027a 0x29a442a83370de1 0x15da1d6c6eb075a) (w 0x179c5fd825f08c6 0x2a721f9cc3314e2 0x171460945ed86be 0x17ee0798e388bef))) (q (q (w 0x2fda2ffc6491bb9 0x362a301c5c70c72 0xb8c45d460f8966 0x119e2338b848c33) (w 0x118e231846114e1 0x1b541598ac90459 0x187614d89868567 0x37722e0c5c11259)) (q (w 0x28fc0e346398ca6 0x18ee36f89c70dde 0x275a324cc7915fd 0x323c4da85151dea) (w 0x1bec36f89c70dba 0x18ec4a18f670caa 0x18ee4a18e9913f6 0x114620784511af5)))) (q (q (q (w 0x1a365348a1d17ad 0x7946398a830425 0x1a760388ea88d1f 0x28544da862113ad) (w 0x1b7c4e389fb0c86 0x1a7e18e8e9913e2 0x329c76981d103e9 0x83a351c29d1862)) (q (w 0x61c63b811d03a2 0x1ddc4728b29075e 0x1a7c5ee88070aae 0x18ec4f28a0d0b46) (w 0x275c36f89c7038e 0x190c4da88c30a2e 0x1bec35189f113f6 0x3a6c74c86cb053a))) (q (q (w 0x2392107c63f063a 0x1d141d785991c2a 0x275c351820f06be 0x190c4da8517038e) (w 0x1b2c36f89c713f6 0x3a6437d89f10d8a 0x279431f831d1d36 0x34c50441c78c76)) (q (w 0x2d642e8420f8c76 0xb8c027897912be 0x1a7e504800305ca 0x230a35bc1e70435) (w 0x174c3a2469f8d3e 0x195434f46f98e1e 0x1fcc4f2472d9286 0x1645724749841e))))))) (q (q (q (q (q (q (w 0x61c63b8685023a 0x20d459483af18ae 0x201c40188e50eee 0x27945ee8a150aae) (w 0x1a8c0fb89f1038e 0x27ec18e82b70d96 0x1cb437d85211d32 0x250c500897901d2)) (q (w 0x134427c820f0d3e 0x1d2450641c79186 0x3a6436281c70b46 0x250c34f820f13ca) (w 0x1a7c00d8a0112f2 0x3a942f5401b9286 0x15342af8496838f 0x31dc541870c841f))) (q (q (w 0x1164341449786aa 0x3bac779424d849a 0x1a7e5128a1d0cde 0x17ac60e813f02dd) (w 0x20745638549036a 0x136a09fc5a310ba 0xa546dd41b58b46 0x3c74054810b0252)) (q (w 0x15d444285d906ca 0x6ac476811b0b0e 0x22a40c381950222 0x17aa054c02312c2) (w 0x42e2cc85d91942 0x22a40d080a91195 0x2894474871e8153 0x1d1437e86f110aa)))) (q (q (q (w 0x446150811906be 0x42c2018493110a 0x17c4454802312c2 0x46e08c800b0152) (w 0x1e9442284b51a59 0x1c7c38d823b087a 0x100c011894912b2 0x4a41af84c08253)) (q (w 0x20bc08988ed0b3e 0x1bc442a8853144a 0x143c2858957079e 0x17c4230811b129a) (w 0x130c005810b0bd6 0x8c4b088a90806 0x100c6e581190152 0x42c11c40a98232))) (q (q (w 0x2c378885d103a 0x258445481190806 0x257c2688a910046 0x654454400b8152) (w 0x42e35e82708153 0x46e6f78ef910a5 0x1e843a7848d07f9 0x46c085883f1082)) (q (w 0x25642d185a10b36 0x20bc1ea86451292 0x28846ab885d0fb6 0x140c4548def10a6) (w 0xf546f788531442 0x4a60d68cd88217 0x2462aa8091129d 0x1be41498bef1e39))))) (q (q (q (q (w 0x8e632c8d611916 0x2b3a138c3c309dd 0x1b143a0429598a2 0x100e36e85fe86cb) (w 0x1062260c6c90c91 0x36421dfc3bf00e2 0x16ac35045ff80e2 0x2446b846498336)) (q (w 0x1922048cdc912a6 0x391c4944649869a 0x33e40138af08cb3 0x20642a946c98da6) (w 0xf4c57e470d9232 0x12fc537472d890e 0x3a6402747498b36 0x14843afc6df0ebb))) (q (q (w 0x1db66e4865909f2 0x206402e8a6901cd 0x4a60d6812916aa 0x24a432a829f0eb1) (w 0x4a42428493110a 0x253c5a1870d0e5a 0x1db44a885110122 0x22a40d6865912b2)) (q (w 0x4644a38dc912a6 0x25543218d710dde 0x24618e8957129a 0x168c1bc86311ced) (w 0x4646f189468253 0x290c6e489531ae2 0x145c4a886ef07de 0x8e2288c6590122)))) (q (q (q (w 0x23b4288859906e2 0x1c0948961070e 0x22a40d689591252 0xfbc521851712a2) (w 0x37244a986590122 0x35c43778119128e 0x122c38f409192ae 0x1c6208cc6ff1002)) (q (w 0x1b2c15941298372 0xace2ae8b988473 0x13a288c4870bdd 0xd3461c4659853e) (w 0x1c660488c9e8e1b 0x15642f3843d0e35 0x7ec22e80b0887b 0x40467780c503fe))) (q (q (w 0x2c624280b300e6 0xf8408b84c71d45 0x2f8c0fd8ae70092 0xeec7898c770706) (w 0x2c4442800109a6 0x251c4a48959053a 0x21844a681650e32 0x257427c89571152)) (q (w 0x24e475b804f0122 0x17bc2a28387129e 0x157446585a5032a 0xbdc4af88a91cb2) (w 0x6048895d09f2 0x6ec442801f029d 0x15744a688cb0002 0x13c0ca8e5910c2)))))) (q (q (q (q (q (w 0x1c644a389571152 0x13e417b895f0b4a 0x712000c09112ba 0x7e048895d01de) (w 0x2c6258807315bd 0x7c077cccf12c1 0xf3c31880b114ea 0x22a41c38731129e)) (q (w 0x1bc44a684d31252 0x288451a8ac71bde 0x257c00088171036 0x251c4ab84f905ee) (w 0x2444ae85e30e32 0x2a1c350400182ca 0x258437f85ab1ace 0x257c14e8ccf0aaa))) (q (q (w 0x253c40880991252 0x251c00089510016 0x2c6048895d0e32 0x95c04c8e851299) (w 0x24a20a7c71912be 0x16ac07742f781de 0x3be4948719128e 0x253c2aa80a90bd5)) (q (w 0x251c00089510016 0x2c2077c0ef0e32 0x2444ae86f10152 0x3bc6fa895e8153) (w 0x251c054885d103a 0x2b1c6f740a98e32 0x2642f5894d1036 0x1c644ab895f04ae)))) (q (q (q (w 0x2a40c3809112ba 0x18fc25886b48163 0x37bc37882a1129a 0x214440d866b158e) (w 0x2444ae89570bd6 0x232c2ab80b1030e 0x2c4a780a90376 0x1c644a3800112a2)) (q (w 0x18fc2dc84d281df 0x1bc41508d450962 0x1c644a3809112ba 0x17c448b8cee84af) (w 0x21745348a25103a 0x25644a6825710aa 0x155c05881871292 0x2a444281bb1196))) (q (q (w 0x44a8800b129e 0x16a42cc8719128e 0x95e2d589610b3e 0x258412b86450221) (w 0x25744ab85990b56 0x232c2ab80b10122 0x253c05488850376 0x251c00089510016)) (q (w 0x2c644280ef0e32 0x5942f1801f0de1 0x2cc054809112ba 0x14fc788401f8162) (w 0x25344b086570167 0x124c2cc85ab1252 0x15542f885eb090a 0x7c42e881d029e))))) (q (q (q (q (w 0x253c05481870162 0x251c00089510016 0x7e6ba80018e32 0x25442d180b312c1) (w 0x12142f58599003e 0x257c2ae81870be2 0x23b40d988cb0132 0x207438c89470002)) (q (w 0x253a00fc4a110ba 0x8542f8800b0aae 0x7c4a688110926 0x6dc0d988851196) (w 0x257438c8947030e 0x207400088ed0122 0x42c4ae400b90ba 0x23b46ca89570122))) (q (q (w 0x5c4ba401f8002 0x19a417b40a98212 0xe4c21184fd0d72 0x139427b80a90eae) (w 0x251c4ab894912b2 0x214c51a8a210e32 0x23b42a485590016 0x253404c895f0002)) (q (w 0x168c03f40a9803e 0x157446580a90b32 0x44768719128e 0x7c4a6809912be) (w 0x1bf43fc8cca80ff 0x25846a28f11052e 0x1c644a385990b46 0x2154512800111da)))) (q (q (q (w 0x253404c895f0016 0x4fa054c07f003e 0x10f438f823504fa 0x25244ac84630dfe) (w 0x2894000871912ae 0x214c51a8a2110aa 0x7c4a6809912be 0x257442e881d0bce)) (q (w 0x1fc05482f70122 0x36540058719128e 0x1ada005c00111da 0x424426401f80e2) (w 0x37bc4a6829d003e 0x24a408784d30c7e 0x25744ab800b0de2 0x251c00088ed0122))) (q (q (w 0x146469340018e32 0x45c06980d7129e 0x36e4192805312a2 0x8e400f8be105ba) (w 0x108463b838518fe 0x304414e863f1022 0x134c38c8947006e 0x2e048895d1252)) (q (w 0x324434f834f0995 0x215450e83a5146a 0x31ac3048d6904ba 0x1fe6f78853105e) (w 0x1fc4b0835f1575 0x35a4635868503ee 0x37bc3048853105e 0x19344a6897f12aa)))))))) (q (q (q (q (q (q (w 0x255c4a489590cae 0x2574005803712be 0x254c5f088ed0122 0x1fe38c89470002) (w 0x1c746a286b90f81 0x288435a866b0496 0x214c24f8301144a 0x1bc41e38d0710aa)) (q (w 0xa7403f814312c2 0x251c4ae803712be 0x44a9800b0e32 0x37203fc9290122) (w 0x1c7c38d83010cd6 0xa7460888cb0ac6 0xdc4af86ff1252 0x1c644a3800112a6))) (q (q (w 0x1fc4a88023129e 0x214c51a8855144a 0x22a40c089548133 0x215404c8a690c9a) (w 0x2444ae89571bde 0x8844658563009e 0x44a9803712be 0x8c4a78719128e)) (q (w 0x1bc2011c07f12a2 0x8c4a686570132 0x2c048895d009e 0x1ad2005c00112a6) (w 0x1a4478e867f0942 0x171478f835f0e8e 0x25445ed87111aee 0x25841e3849f00fe)))) (q (q (q (w 0x254c38c89470016 0x5144aa40238002 0x24a46088ac91196 0x1c644a3803712be) (w 0x2640ad894e8133 0x25346f7885514d2 0x3c7c34888a90046 0x171436286cd0e8e)) (q (w 0x2c4b0835f17b6 0x254c4ab807f12a2 0x257438c89470002 0x11ec02840018122) (w 0x3345f88d768017 0x8e14e832b0dce 0x32aa028ca8b1249 0x13a03fc9d91d4a))) (q (q (w 0x2d8c000409195b6 0x2a625782a88133 0x2d1a058c32b0001 0x61468c40b38882) (w 0x3363768b6308ee 0x1bb415685090a5d 0x7ec0ff80cc81af 0x346206bc09501ae)) (q (w 0x14344e140dd81ea 0x2e9427482ca81df 0x155c4e3410b8dda 0x50e04a85c88223) (w 0x266a0a2c2f90459 0x175465d414f9112 0x8562bc827082b7 0x2c3211ac33f0001))))) (q (q (q (q (w 0x29a418a8b230d72 0x95e2aa85f11032 0x9764eb801b138d 0x9c619580230719) (w 0x136213ecb0f0001 0x206405f42a98aaa 0x9ac5fc42f794d2 0x9cc2068ae70a82)) (q (w 0x29941c5838d05e6 0x2bba135c653053a 0x37ac2c5433f8dfe 0xf8669e81cd1722) (w 0x26da210c26b009d 0x234c220c8f5173e 0x26d45948113199e 0x178c32a82230db6))) (q (q (w 0xd7c220445d9262 0x31fc4da869906ba 0x306474c8df511a6 0x108422e82b71652) (w 0x31fc34c444184fa 0x11765948c1906be 0x1b3a23bce471261 0xf864db83e11652)) (q (w 0x9ae135841b08b9 0xf841358c8713cd 0x9ae220827d056e 0xf8635a86110d59) (w 0x19ac498829d0caa 0x14544d384b90cbe 0x31fc4d286ff08ee 0x30645e589b511a6)))) (q (q (q (w 0x10844d480371652 0xadc220826b0e66 0x16d4470426b84fa 0x3c4447a89a7136e) (w 0x1bec2fa81b902fa 0x1b7c4d286c50caa 0x2ef44db441b9d32 0x88c08988f51ace)) (q (w 0x26942b1841b1352 0xc5474c86c50dbe 0x106e32a86fb030e 0x106e20d8d1d1369) (w 0x26dc1a285ab1971 0x8ac5f18d07070a 0x269407485550eca 0x26d44d4829d056e))) (q (q (w 0x23d462a865516ee 0x106c46981bf0366 0x106e1358931030e 0x1502210c5a31ba1) (w 0x7443bb84419cde 0xebc50a8c77100e 0x108471288d90b6a 0x1a8c399818701d2)) (q (w 0xc7415b8e990d96 0x474072839288bb 0x2be406480590e62 0x21dc3f485410eee) (w 0x324434e81d110f6 0x28ac47b834518ee 0x168c0d983af1272 0x27044dd89bf11aa)))))) (w 0x3d9c0c3845d137a 0x1bfc3998d6f053a 0x3a6436586a303fe 0x32618e82b70ca6))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,66527433515093),(2,959366238378991749),(3,6235476935654773530676),(5,13423403151),(6,119860593524869),(7,98966516703367),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,16979255381),(13,138546787311701),(15,8560320685028630929541),(16,69218862422775455957721223),(17,139101174407345),(23,7121298993149788815517),(27,16980385985),(29,574468863434539216914525257862),(31,21104030033899525819792412865741619225),(32,2435177404754204680196),(33,9187505485976468881481),(39,168),(40,1139531664621740200),(45,1013428127752904905),(50,21763099804354644795244548),(61,1044958823038181577),(62,116560313417877),(63,5152261925421520428136285602299936),(70,9187469457737461080260),(72,12953567392),(73,139102986444973),(74,139102516093015),(75,9335034403677772824780),(76,106115557081140),(77,47522051017481406482645614444041871364),(80,1589788262325714952),(81,38551952828461553868751357334133022856),(82,9408911453064871403718),(84,68010047310643567934316713),(86,139102986395829),(87,140204712845519),(88,139101174472756),(89,1711436586065436741),(90,37783433305411991298613273),(91,4523514670462009017169062422265996),(93,12544222866021097775177),(95,12987079838376688607257),(100,338954638221572331522828942990498326609945),(101,12987079838376689000521),(102,623986162220984597206006808700),(104,1139534415481471191),(105,123703179010133),(107,64382421152935905049124951),(110,9298118379386046562428),(111,8376892688969767052955846304800777),(115,6896281736338326593711902633959430),(117,4612122919274128515092),(119,1013430327111753888),(128,110512261349521),(129,8412688192242479177875),(130,9150598490336890331256),(131,15385147564608570695757),(133,70126147123832480853303460),(136,9298113844446847803421),(140,7707630123939939599821518391328796),(141,544992185599803465),(146,36573732722546268940345376),(147,1148557009576771804),(148,8302025742198798557343),(149,68007944125088694094856325),(150,9408654724793481027741),(151,9224371956933029240979),(152,130855373971601),(153,959366236432547864),(156,21104030033899525819792412863057076249),(157,995397782834733202),(159,513166913346809102428588700418322601607220),(160,1026926276277772352),(161,1139536058171293783),(162,138001394286764),(165,8302007728900203356305),(166,12684894363),(167,2031683),(171,761166618121920597),(173,9408956492909435781240),(174,12986944727637813633041),(175,117655865049141),(176,1031423832416821381),(180,16980582629),(182,15638241481),(183,21104030033899525819778900965468831772),(186,96768164659336),(187,10330505461644010881041),(188,905319743711641736),(190,136904298913961),(191,47756148957507152031260696),(192,102762421323924269040902169),(193,14966702223),(194,117110606307475),(197,386578382959305066761281567924922548912145),(210,8449599694788474675347),(216,8449599695888791535749),(218,14093884498192760496175),(227,106394844035934000012558368),(229,1139544860908855470),(230,140204712665277),(231,139654017458350),(232,139653547401381),(236,106115557138601),(237,1315106069726666756),(244,99517413433477),(245,13490004103),(246,7748727257969816233773376708730962),(248,15237582618668124790857),(252,876630),(257,12544240884268099248148),(259,1044931332159897735),(260,85768417058849),(261,9335115465172194959549),(263,2535563672762438451610998977085456),(264,7047507509406495703176),(266,8302007727800557142149),(270,7121289985950399856799),(271,17614096561584327188257083269163991089),(272,15101075613),(273,1121523865598214344),(277,8560316169884131516585),(278,12483674284),(280,14020088513049668231213),(281,4685909879624235917343),(282,9408969986661927780404),(284,125906095292585),(287,12819341489),(294,138554371768461),(297,9298059812248247607377),(298,10551960975468025610271),(299,37782510914157413711216669),(300,1720444884831576111),(301,13208337187768711503919),(302,138552828133500),(304,1022615548480955718678665158726),(305,124825649438156246720233486),(307,4612235510914549817373),(308,7748761920290289030617868620300350),(309,136902150979656),(312,139101174407328),(313,127557309030589),(314,131402243891334),(315,1121518367771648213),(317,1121512868065747100),(318,12953321524),(319,1121523864927010913),(320,1071984268623061157),(322,7416379340485500854417),(324,12986944720490987782175),(326,106115489988780),(327,869298093518217373),(330,131404391661736),(332,7416370328337436999816),(337,14430019716),(339,1139516821348941998),(340,12544348973407935283220),(341,119860794826885),(345,12987070831176628543513),(346,1071986468787331217),(349,126035018141776923609833493),(355,1062963873215545519),(356,7768700182563646550120300613918744),(357,103366241058964),(362,71335183551842962258600072),(363,1044961021927006341),(364,9408956492908697215096),(374,788222854663676037),(375,17614238573113873849913672600012554271),(376,130870721258093759498174490),(378,9224471039422762557627),(379,12581251468755078471705),(381,105015240130715),(382,1144052860663316671),(386,3800484193329906098249),(396,1013428127954018461),(398,2040037),(402,98966516703364),(411,125357748330601),(412,9408979025752925774012),(414,1135012671898681500),(415,4686036004055584063548),(417,9002984003701568995476),(427,106115691282591),(428,140200686117036),(432,13208364209916567396422),(434,140204176163038),(435,1139536614571491485),(437,9335083936124767641736),(441,9408979014205906165941),(442,1144036915261579422),(444,38388006895679902000398401),(448,8191327264453851922564),(451,4612122915425703157785),(452,136353803845685),(455,80273342496835),(456,1148557008100360405),(457,262474421489161483201370275844),(458,1148555358832640172),(459,70125741236909466211827736),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(466,107599010100150317097787465),(468,869299194305069224),(469,99135754586070623149301765),(470,333509954197367543277930413714962945581085),(471,869299193029910685),(472,626467785877943291241995747504),(473,1076486217171017861),(479,70126147119326133319180421),(482,108211478896886720404004943),(483,140202833830081),(484,8301989706253074374761),(485,13872978480700976848980),(486,1026937276964839556),(491,9003056068993060839629),(493,62871780477323677411827857),(495,968391031363379333),(496,9372008966514961416366),(499,9335151503865624060082),(500,77077212341208417008468168),(501,1013431976244912329),(502,117661570228358),(504,136352327180313),(505,285878490688016077614988061141964178084869912538857516),(507,702630265709109272),(511,125907034955957),(512,8707894637619850805385),(513,136904567431383),(514,139102583947288),(515,900825486711398464),(523,869299194304897169),(525,9187379374740535156761),(526,140200283308198),(527,105561236963381),(528,38388006895679902000087060),(529,15053020595190753755202),(531,112709740839044),(533,1144039658134380649),(534,113809252466820),(536,54708505568571484302647369),(537,120406322233476),(538,136901815607429),(540,123153423269941),(541,2515281262251981731508037960089628),(542,114860939934234693262360653),(544,693321684753288375560648728596),(545,37480722203628425615786021),(546,703177750449056501326776868884),(547,487302462271852093208375145450702344044550),(548,8043730788922128744582),(549,71335183677961896652873934),(551,107598382910852910686052425),(552,574473095154568256077478568134),(554,7564052382712339865754),(559,1139547059529613432),(561,1720444885033164879),(562,73752555643291295095881863),(563,1720444885033148487),(566,15385147559110341468186),(567,129661352860747545828704270),(568,1013431426489106600),(569,8560262144832491298952),(570,37783396443447943907213332),(574,8560262142083443753095),(575,125359158239381),(577,9372008953319546814638),(581,32945590051500394952376348),(584,1139533859148005463),(586,831925025839625061987854589985),(587,7121303492900588421253),(588,4361203391989789400602839052197981),(590,539803519761609985081052635269),(594,139102986346670),(597,3579082729299630088217),(602,7424248318090267605799171332358214),(603,1013431976714281105),(606,479138343962291102634094280808997119688736),(608,9039904513996642435272),(614,22885113960),(615,1013431426018943123),(619,28413151353713249686683668),(621,1720444885033271343),(631,990910679573102740),(633,9150598491986426708088),(635,188022797295635),(637,7896071221203576725568),(644,9002880402216092803241),(648,12986944728737727979552),(655,1072120154468925087420699058196),(658,210562785665094),(662,38388006945224996063715360),(663,106114818867366),(664,314474552489409744542208614429),(666,1026935627428962436),(668,125907840344240),(672,1121502421430075528),(675,1148536666665394383),(681,12986944723789791436832),(685,12986944719391476154397),(691,2150173130585465956269840052797468),(692,99136381775375726545518600),(693,1135012671898640540),(699,4095636594410358423596),(705,4685941425714898853967),(706,436896997912944672),(710,126034354072506568654004260),(712,13490069641),(714,1026943868463816800),(715,1121523865598214217),(727,124809201172684),(733,2555846082063747991168796903096350),(736,8302021240249243664543),(741,1026907584580100126),(742,1139536064413335652),(744,1135032458745421929),(747,9150598488138068787264),(749,1013431976379195590),(750,106115624304819),(758,140200686092457),(763,9408852906269715611783),(764,37782510954693659789369373),(765,9003002018649833971859),(767,70125667467949770584432773),(769,8302007728900068868255),(773,1868003),(775,8301823051074750234764),(780,8121008181),(781,1139538264174731440),(782,8560194579840548241553),(784,136903627710633),(785,12752167047),(788,1062977070777794724),(791,1139531116745236680),(794,9408956501705730130040),(795,8053003010967138916678163885572168),(796,1121530462735098057),(797,138555177050236),(798,13208620918393862373446),(804,4686022487209253806111),(812,1450129),(815,37783433354946641343717405),(816,1908965),(817,4686017986908497043529),(818,9372008966514961432752),(819,881501563393400308432514744324),(820,14093884496543895789647),(824,32947139744644019507281964),(825,9150346260715983110264),(833,1135037413527748780),(838,126034354072502719557697556),(839,8560320680630919962790),(843,139654017433774),(846,8560194570494967881861),(847,126035202730826948493983789),(848,38387896215219308503482400),(849,70126110122239799764263078),(851,104465752768680),(861,37782326446705681499455508),(863,1139541010806177961),(864,9372080965826292457557),(865,1927607717301207090),(867,1022438075987951764),(868,4706086068968265568331064403099785),(892,140202430939295),(897,1711436585125765173),(899,1720444882952626235),(902,38388007003775639040303135),(905,1144052860663316666),(914,116553870221365),(919,139104060407996),(920,1540284404713701407),(925,14093884489946221633567),(932,3579082731498989207584),(933,1751936540138848260),(934,869298093987987615),(935,14647043593583743614985),(936,1720466325644230707),(937,1751958533056086060),(938,117658348593286),(941,1878051627853185044),(942,2040052),(943,2040021),(944,3547445),(945,3726634162791054360596),(946,16711983273),(947,125907840344228),(948,9408956494009484279928),(949,1769972931565568044),(953,1481701871268823048),(954,1049449223894909060),(955,3547417),(956,139649251811423),(958,3416349),(959,3547421),(960,3547423),(962,3252517),(964,77077581316609641717039261),(966,139649050722388),(967,32038858743756181790359570),(969,1139527816666407069),(971,1819512527466643500),(972,1842030525603495980),(973,14352044320389790793794),(974,15237506058024617959494),(975,886464203882927368394676707396),(977,14020088513049668321325),(978,14942340130748496445506),(979,124826092304153396034289690),(980,3416373),(981,9298230997419579277484),(982,309517654397566402960363356180),(984,140204712960188),(986,3350841),(987,126035018123768025208995866),(994,3547457),(995,14094852773213029195807),(997,2150170653798176453410861072367660),(998,8265145769249180598430),(1000,3318097),(1004,3481929),(1005,3514697),(1007,2040024),(1008,14610298737421724516418),(1010,1026900988382969956),(1012,954843394345042004),(1015,864771401797632064),(1018,3449173),(1022,3800484190580992712740),(1024,1711437685778645084),(1026,3514711),(1028,1134987379439861884),(1029,1143994578694602878),(1030,963850593599782998),(1031,1148555359906676908),(1033,959376134184804486),(1034,80273342496870),(1038,3514721),(1039,80273342496792),(1041,8302021239699488178310),(1042,125352446599192),(1043,3449189),(1044,3481957),(1046,114912388505734),(1047,3383655),(1049,3449191),(1050,3481959),(1054,136348301197342),(1057,1008886589873487968),(1060,972894623742074901),(1061,1860053722890649650),(1063,657604719426961424),(1067,25569468520),(1069,3088743),(1072,544992186069606473),(1073,9372008966513820811457),(1075,15385147558010427047996),(1076,9335065928324669931654),(1080,1589840494832894014),(1081,1031448024021803144),(1089,3579091739248268337184),(1093,73752887527039391577047177),(1100,12618144960200965808201),(1106,4686036011203483730014),(1111,1117012568181407864),(1119,12987070831177568067609),(1128,8449622214435878797445),(1145,711649014467035166),(1155,9408699764637844086932),(1156,13208413748962578186278),(1157,13208620924441646112792),(1159,8560320698774204096645),(1160,136350113235064),(1161,1031442526463713481),(1163,14021056788617746849869),(1165,9408974512256620175567),(1166,37783433336941040001228877),(1167,1031442526463664276),(1168,5829873742162616893465),(1169,959366238379032733),(1171,1139548157161939118),(1173,188022595969055),(1175,2251609936497299083896645445173292),(1180,563003285842878496),(1181,9335043411976606220476),(1182,9335016377178527531072),(1189,8302007721203017785480),(1197,14905541226988472623148),(1202,109959283810328),(1217,9371972920119111884869),(1220,70125667494969168989585542),(1221,1098977826223325317),(1223,1139510222869659781),(1224,586853704731496090487578239174),(1227,9003002018649834406021),(1228,711647910324084761),(1230,1116972980930379896),(1233,1013431976714764495),(1240,2072825),(1257,8449599696438547423365),(1263,864777999537676313),(1264,12987070831176427577376),(1270,140204712927391),(1274,116556353404981),(1275,1012738319093439253098075930628),(1280,138546787131445),(1282,139101174407337),(1283,1908937),(1287,124826276812127629019258942),(1288,846776247090651269),(1289,1720444885033271358),(1290,188022797295701),(1291,127555160875089),(1292,38386973864499874327928857),(1293,38388006841633956350369812),(1294,3416421),(1296,3383639),(1297,9150242659781671657497),(1298,3416445),(1299,14056855885013754445856),(1300,37783433354953239219109920),(1301,37783433323428041827393568),(1303,210023767433310),(1304,188022797295667),(1305,12544348973408069525524),(1306,3383679),(1308,1013431976379097248),(1310,7969952822025367494789),(1311,134702322122872),(1312,37783396443444093938540564),(1314,8006751685094735937600),(1315,977347095474798616),(1316,977347096280104984),(1320,9150310206077084893214),(1321,1148523470914060318),(1322,123151745294389),(1323,1013431976714764489),(1325,3137889),(1326,1724931989905735712),(1328,954868682239672345),(1329,9150242659781671559193),(1330,136903694819497),(1331,1098984424702648489),(1332,3416405),(1333,13355860100),(1334,3579078225700204052500),(1336,1720444885033402462),(1337,16980582616),(1338,14093884498193632993367),(1339,1148541614803321039),(1340,1139528917520589001),(1342,1139516815106646040),(1343,57126431012789236640964640),(1344,139101174227089),(1345,106115355779241),(1346,8117540287063462060180),(1347,869291495843684413),(1348,74957828449063699302916116),(1349,139103590645948),(1350,139104060145843),(1351,139104663568468),(1353,262470492037476332793191841836),(1355,1103491867922202676),(1356,1098981675319402643),(1358,106115624304809),(1359,968384434159108228),(1360,47522051017484428944849675546907615249),(1361,968354193227153438),(1362,1139540462392582301),(1363,139102516584605),(1365,141574580437472461531079393268395602608153),(1366,116561118437460),(1367,106114684526737),(1368,107598382910851810972835861),(1369,13134563722822712729673),(1370,4685909894469455093780),(1371,7969952819276588228755),(1372,990910679572848773),(1374,17114325164),(1375,29319845709414273399390228),(1376,3514709),(1377,1134960438653132824),(1379,3449209),(1383,104465551442088),(1384,9335052421375286984858),(1385,9335065933273479381197),(1386,139654017376430),(1387,139104060407987),(1388,8560158544446727987336),(1392,9335151485721131688095),(1393,13208364209366677250121),(1394,1071967223843987592),(1395,905329639316308104),(1396,1697925787183448124),(1397,14020097521897922011165),(1398,7969952819276588228756),(1400,8560320698775009566884),(1401,70126147164368727669645445),(1402,86867928686625),(1403,274854729019115366590001463342),(1404,3449175),(1405,4686022481711024578591),(1409,73752777022235678772707524),(1410,1720480069539831902),(1411,139100905971886),(1412,38388006895683748747452445),(1413,37783433305411993916112928),(1414,37783433305410893599178784),(1415,12953493664),(1416,136901345706132),(1417,71637415128336662732808358),(1418,12581147876616525348872),(1419,8560158537849054044293),(1421,75864781090713550014890016),(1422,139100368904339),(1423,139100368904325),(1426,16712007861),(1427,1711437685778513980),(1428,12953321629),(1429,8412616123095850721344),(1430,981901280825409620),(1431,1544788004811014176),(1432,136904768676053),(1433,12953313437),(1434,7969952817076222886035),(1435,106113610784913),(1436,12544240884268099321929),(1437,8117540287063797563573),(1439,1126034062429536437),(1440,114860497212360430753120276),(1442,1071984268623085677),(1444,1531305793096949828),(1445,134153036538020),(1446,4685909891720541544477),(1448,1711498158918287452),(1452,125907034874025),(1453,4706086069875033720009534223843460),(1454,1139536613296578748),(1457,106115557138606),(1458,73752740007131645353918492),(1459,103915996954781),(1460,7084401004151520624668),(1461,1711436584052219964),(1462,7084207323526201778201),(1463,267426484283635815526437519368),(1464,9335169515514951745656),(1465,1098981675319574661),(1466,1098977826827509908),(1468,1013428677710028960),(1469,864776896871931929),(1470,1139538264443338916),(1471,2793753),(1473,12986944728738130296861),(1475,527425932573040667241065750621),(1476,27808430166941764950327304),(1477,7121298999746992791697),(1478,3800443658184346378260),(1479,1126004373065261210),(1482,3579091736498750930976),(1483,188024743452742),(1485,1126034062429560979),(1486,97318054715526),(1487,4686035998005518393373),(1488,136904768684213),(1489,623995531359238162279860240532),(1491,14094852773211485511711),(1494,130857454641328),(1495,12618144960200697258015),(1497,1062977070509400240),(1498,12544222866020157857817),(1499,12544348967910376710169),(1500,16711876789),(1501,116558702747780),(1502,1148555358497333441),(1503,136905574064343),(1504,792726454156722311),(1506,2150128559605231334346751075393563),(1507,27808430103891370167140360),(1508,136905574064341),(1509,16711950549),(1510,1013430876934512785),(1511,16443228326),(1512,3121509),(1513,1607853794636169276),(1514,1049431629024125013),(1516,136353871331448),(1518,423388948346871828),(1519,8449514115399096279176),(1521,106115557081245),(1522,1148555359033999519),(1523,1950076232515354632),(1524,841868142865338988141386137620),(1525,8560158547195238596744),(1527,1044947826982125741),(1529,4685909894469455093792),(1530,257515709381291294091886362632),(1533,314470321470415540720478142508),(1534,16979525656),(1535,140200686035104),(1538,140200686035079),(1539,703177750965524787600768081940),(1541,1013428677844263072),(1542,139101174309024),(1543,117655865049153),(1544,123708011520157),(1546,8781442908838572581009),(1547,905329639316062343),(1549,4612231011163079073852),(1550,4686036011203080978492),(1553,513186355233304162831088211282757472034886),(1554,38388007003775638906044445),(1555,1144045711019024558),(1556,1013431976714756297),(1557,1139544860908699805),(1558,54708505568571483497242653),(1560,140200686010534),(1561,4686036011203080994878),(1562,103366240837765),(1563,139105000005820),(1565,124806717800596),(1567,8744801640962185265288),(1568,1031432078955454612),(1569,9261364533069014925476),(1570,9408884438062700298397),(1571,8117540287063193264261),(1572,38388006873161902521286687),(1573,14020088513048594579485),(1575,1031423832416747653),(1576,16040476847),(1579,13208364209916567396390),(1581,1044948926493753519),(1582,54708505568571483967103049),(1584,314474552120375782775898505247),(1585,130870905739045294737457183),(1587,8301827554674377588872),(1589,13208332683068834390054),(1590,4686035992509906690079),(1591,869298093987979421),(1592,7859218307238809895077),(1594,38388006850642804537008153),(1595,12953575596),(1597,139101174472878),(1598,51081027052388001851809865),(1599,1135011022027219100),(1600,140203706007731),(1601,1117002666804584549),(1602,1031444175731146949),(1603,16711950537),(1604,14093884498192089227295),(1606,1148539962448511135),(1607,9298185943824139460677),(1608,14093884498192089202719),(1609,1860056470931382303),(1612,1032498818955718821412696924228),(1613,16711868629),(1614,1031441424804364421),(1617,64079746868077093224218708),(1618,12986944727088862855199),(1619,1044941227764793508),(1620,1008928926440464542),(1621,38388006895683750760792096),(1622,4685909893919564873760),(1623,136353871233054),(1624,1531277205727518788),(1625,12987079838376621506589),(1627,139652406214782),(1630,586815014419263926450411569160),(1632,139104932782281),(1633,995412629462950021),(1634,9408812373322977894601),(1635,981897982156210240),(1636,37887298265750795507885342006801834129),(1638,1720444882952609823),(1639,140200685936800),(1640,118210385412126),(1641,972894630655205523),(1642,3137817),(1643,14130629332913497563162),(1644,12987070831176964505632),(1645,846764701413171340),(1647,73752555643291296035217556),(1648,140204712829121),(1649,1044961020786090148),(1650,1711436584052023325),(1651,990910679572979859),(1652,72241877984119475637133508),(1653,140202833731774),(1654,9335083944373252595860),(1655,262470492148165809933201719312),(1656,1139531116745236676),(1657,140202632290485),(1658,138552894587004),(1659,1139538263033618577),(1660,70126147096801536703266948),(1663,869298644079050780),(1664,139101174407316),(1665,13134568226422474448964),(1666,139101174407332),(1667,140200686092464),(1669,134702322122836),(1670,9003002018100078477460),(1671,8560194582591139094664),(1673,108312969494662),(1674,99135754568056224505602065),(1675,38388007003775639711367199),(1677,1139540462862344349),(1678,16980582569),(1679,1031438677635891369),(1682,1135030266232430748),(1683,8449581680390569533588),(1684,981902929958609095),(1685,38388006895682650913603616),(1686,269902968788186869195566759980),(1688,9150485859658302169097),(1689,981902380337037398),(1690,106115489988783),(1691,106115489988767),(1692,1711471770773463132),(1693,1148548762098712766),(1695,65289853509026811628535944),(1696,140204712902837),(1697,1531274456948449348),(1698,140202632290476),(1699,117110941851805),(1701,76472970796824789261975684),(1702,556756452740108147897103624001679421251592),(1703,106114683756605),(1704,1117012568382709880),(1705,106115624206369),(1706,604183655912936430039030988932),(1707,1540287703248609299),(1708,57430543936511419664228425),(1710,1148548761964232863),(1711,9372080983420290474079),(1712,140201625632927),(1713,139103590703292),(1715,38388006895682649101434911),(1717,122408425186410819356295234),(1718,119688342092277903713206338),(1719,136903493492905),(1721,12987070831177568526368),(1723,12953534641),(1724,8154415732221310812292),(1726,59485508650031222213458178638443257922),(1728,109962438058089),(1729,959366236432547868),(1730,869294244891959444),(1731,106115489857681),(1732,140201625657503),(1734,1071986468787429552),(1735,105561236873240),(1737,9002984002601856114836),(1739,29319919527918515347783700),(1740,106390084249006641368277023),(1741,1860056473280561214),(1743,7969930299079227113607),(1745,657599221734514753),(1746,38387896273767753061204000),(1747,140204712829133),(1749,4949472509238775234879744009011332),(1752,1067478469435760772),(1753,106115489833105),(1754,15680200877151237996552),(1757,7674638256168252850309),(1760,1148538315999994054),(1761,9408942981560865054920),(1762,8560104498502151766149),(1766,4464580493531580956704),(1767,14020088513050138124341),(1768,37782510954693660795731988),(1769,16711868617),(1770,1697910392141611040),(1771,16711852233),(1773,12986944728737324933137),(1775,122609909424262),(1778,38388006850642802590851092),(1780,8560262141533687939208),(1783,206716307038281),(1784,139105000005852),(1786,16980123808),(1788,63140865368410444705342629295335899156),(1789,140200685994144),(1792,9408870925615087616175),(1793,3579091739247999860768),(1794,1540287703718486089),(1795,1860043277261791305),(1797,9408852908468268695711),(1799,37783396443450693290033181),(1803,314466089897982970494594555924),(1805,1540287703248683081),(1806,36573843403010710727557149),(1807,1013431976714739913),(1808,4464580493531446640672),(1809,37782510954696409709248544),(1814,6973441285742484324444),(1821,52896666541324006669254792),(1822,604181237950603200797040853126),(1823,1071986467646464175),(1825,188022998655063),(1827,16711876777),(1828,38387453493361538668937248),(1830,7563957791726800871560),(1832,1148545462221480112),(1833,129757943029936),(1834,1013427027637182621),(1837,67103352950441144154128518),(1838,869298644079419559),(1839,206716307021897),(1843,8560302678878136598664),(1846,125906229428372),(1849,108209708009455645025157126),(1850,125906229469332),(1851,38388006954232195318456352),(1852,15385147560759206117436),(1853,119860593524760),(1856,792726454291046533),(1857,14020088513049064284205),(1859,235851553103957),(1862,3800484194429417627686),(1864,589330793883514454853947883652),(1866,136905574064329),(1868,16712106153),(1870,117110136447109),(1871,106114818891945),(1872,37783396443450691880722449),(1873,8449599694789079015572),(1874,1144031963700273247),(1883,1585320401457225760),(1887,1121515609998917656),(1888,2040041),(1889,136904767930392),(1891,136347495440437),(1892,9371954918371362455710),(1894,262470492037476332790507159556),(1896,626471413061271037147977580700),(1897,1044931881915957381),(1898,1116978477548609557),(1899,66498890031625530464845957),(1900,1540300897388216351),(1903,519972560685230346670207241320874834755615),(1907,1135026966690889852),(1912,8301994210404135673992),(1913,1711437685778645052),(1914,3800421139085892550676),(1917,123155973701728),(1920,21104030009139818081447655068085469228),(1921,12987079838376689066064),(1924,119688268305299409180672066),(1925,1139536613296603300),(1928,140204511576257),(1929,125907236135081),(1933,869283245211238424),(1935,17114579116),(1937,657599221734514741),(1939,7084207323526202335257),(1941,125906699329705),(1942,1008905279020638229),(1944,716158111652544540),(1948,14020088505352482988085),(1950,12080586817),(1952,12819202207),(1953,1134975281522974741),(1955,1139536612960837796),(1956,13134550211474074664996),(1957,98966516178965),(1959,1062973220607885481),(1960,108209708009455645226483718),(1962,815233455163146264),(1965,12102005421855090442248),(1967,1071980419862626473),(1971,136904298799273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6cc1d7834500fd 0x26e44e588d70aaa 0x35bc7b381870192 0x1b2c35187330c42) (w 0xc7415b86531d32 0x1ad461386ac80ff 0x1a6c57286828193 0x7121d7c4a7081a)) (q (w 0x7441c2861d06ba 0x1a5c21286830496 0x4f406483af0d66 0x1ccc5328f6700fe) (w 0xadc14e822b0e2a 0x150203fc653063a 0x1176004806b03ea 0x1ad4064840d05a9))) (q (q (w 0x347412e42d5853a 0x18846b7826b00fe 0x110203fc41b009e 0x1a5c212868303a2) (w 0x8ac06483af0d66 0x1fec3bb86f50dba 0x27244f380e91466 0xa747b382b713b2)) (q (w 0x194c68e825d14ca 0x7120e8c6211ade 0x341c7888be302f6 0x104a039cf6700e6) (w 0x1a0c22e8ddf08a6 0x1cc2a082471a8a 0xebc58986b304de 0x29943108653053a)))) (q (q (q (w 0x1ce74c86c5063a 0xaac5f186f90389 0x12c41ac81f5070a 0xebc1218d06875f) (w 0x1ab420686930a82 0x1ce18e80730d6a 0x299403f8d1d03a2 0x194c0278f67053a)) (q (w 0xadc13581870836 0x194c15b807280ff 0x18842028f67053a 0x1a82039ca651ade) (w 0x168c37f8d2b1a9e 0x6c2aa8073118a 0x22dc45988b5080a 0x3d9c14e8d6f0c42))) (q (q (w 0x15545f94073830e 0x22c403988a683a3 0x1a82039c26b00fe 0x1fe2d18e030d72) (w 0x9ae00086e10eb9 0x4bc54f407380e6 0x1802097c70f0b9e 0x2a121d7c1bf0afa)) (q (w 0xf94207441b8af2 0x110672e868e87cb 0x78c5088b170389 0x11de171800088bb) (w 0x11ee50e87870ccd 0x7c2ff869d0d05 0x127e14e86571766 0x127a250c4af009e))))) (q (q (q (q (w 0x3c7a24fc4af006e 0x17741d444cb8b8a 0x23145128ef28753 0x115e22b868289a7) (w 0x139601b85130941 0x24ca274c29717dd 0xea27ec93501a6 0x1094004865700e2)) (q (w 0x34c45a403b8772 0xec27e453f9166 0x3b5a01dc4e5095e 0xec28c857907da) (w 0x139400484af084a 0xdc28c84a08077 0x276406989c88943 0x1a7400f86828a83))) (q (q (w 0xdc14e86571e9e 0x139401d84a109fa 0x235c06988d48077 0x34cc0698b2c8943) (w 0x1a0c1dd80a889cb 0xdc15686ed0a12 0x162e28c829d1e9e 0x167e28c83bb19d1)) (q (w 0x242c68384d31061 0x1a0c58988b90496 0x230c45083150b3e 0xdc2c5800105c6) (w 0x1a1432b8c11095e 0xa747a7866b1ebe 0x2f9c43d44d3809e 0x15041a286ff0e6e)))) (q (q (q (w 0x341c54e805901b2 0x91c1258ad90596 0x61c01b825d053a 0x2d64341458b961e) (w 0x14fc17180010b16 0x3d7c7a7868509a6 0xdc027829d0cae 0xa8c1cd840e89a7)) (q (w 0x162e2898115021a 0x12bc2c5810d0ee9 0x134e01d84d3022a 0xd6c6bb867f0905) (w 0x120e212835518ee 0x4542cfc10d084d 0x106e28c841a8b73 0x17264e780d3137d))) (q (q (w 0x34fa2eec0cf0836 0x15402485c90a32 0x177625785dd084e 0xc942f08c05022d) (w 0x15e420d8129019e 0x10a42128e5507d6 0xfae4a584fc8253 0x114c2748f1f10c5)) (q (w 0x2204c4250812 0x281c209441b99e6 0xfac25785f50812 0x12457384fc87d7) (w 0x2c3c23b440980a6 0x10941f683eb0853 0x47407183ca87d7 0x21bc4358777158e)))))) (q (q (q (q (q (w 0x351418085411de6 0x264463b85f5070a 0x13a425081870cd6 0x304468f84291e9e) (w 0x16427e829d0cae 0x10241f6853f07d6 0x97421284af0bba 0x134c2dc80370252)) (q (w 0x31dc533403b8076 0x11dc15686ed0a12 0x24c2094c8b11262 0xb8c45843eb9822) (w 0x4a601d81288813 0x1422214c1d908ed 0xeb62b182ad075a 0x31da1f5c03b07d5))) (q (q (w 0x341c1c289b7075a 0x26d45ac81d91356 0x24c414e8477006e 0x269445883eb11a6) (w 0xea21d6c03b0252 0xc5423a43eb953a 0xfcc0b3846c88ef 0x30cc38385eb087a)) (q (w 0x214c51a86ff0b56 0x200411d885d103a 0x15543788855144a 0x8ee318850282cf) (w 0x351c000446d94ea 0x269446982e309a7 0x1bfc35085550aba 0x23d42d58195068a)))) (q (q (q (w 0x13f61af89b706ba 0xb8c37e89270001 0xcbc39785450d42 0x16ac27e89b50cfa) (w 0xd6c47a89b7032a 0xd5463b835d06be 0x2814000432f868a 0x13f645882e31262)) (q (w 0x146502832b00a1 0xcbc49883291539 0x36046e6453f9352 0x714150838503b2) (w 0x2ffc679859902f6 0xfc79583368b73 0x469585a30602 0xcdc2d581388bbb))) (q (q (w 0x269c0898b5911ea 0x16e44db89310bba 0x14fc46981a10aba 0x13f44da84090002) (w 0x26bc4d488b1065e 0x12c40e2432f875a 0x59414e83830d5e 0x18fc3de8353009e)) (q (w 0xd1412f803f0ed6 0xc0418b83090cd6 0x28a435086850cba 0x1bfc1bb8da51616) (w 0x3caa27ec1a1027a 0x20bc31b44418882 0xc244298bfb1ada 0x3074378891d062e))))) (q (q (q (q (w 0x273430486411c42 0x168c37f8985139e 0xe0a29fc5a70b3a 0x44c08688f308ba) (w 0x2fec6cd445d822a 0xc5c1848853068a 0x1bc4304845d123a 0x23fc47e8e21183a)) (q (w 0x44c21485cb11e2 0xa7432b84410a7e 0x16742d581a10dfe 0x13f43bc85a303f2) (w 0x1ccc000832f075a 0x13f6399877888bb 0x44c3a6832911ad 0x16e608688f28a7f))) (q (q (w 0x231c08a83291422 0x6cc46b45dd9d4a 0xa742ee81130a7e 0x1ccc2d585a309fa) (w 0x14fe1948c6e89fb 0x237c46d8641007d 0x97c24545dd91ba 0x359c6d28a290d42)) (q (w 0x5ba2f0c6ff032a 0x177429f85cb1202 0x414e86570882 0x1a9a2e5c3770bc2) (w 0x23241ae853f0516 0x178447580010bbb 0x117427e85cb06ee 0x3cc222ec001065e)))) (q (q (q (w 0x43c29f88d5000a 0x15742ee82ad053a 0x13f6000845d0aaa 0x2a4a29fcf2b1265) (w 0x30cc34f834f06a2 0xf2c320858310aa 0x14fc4de89bf0c12 0x14fe2d589811382)) (q (w 0x284408a810d0fd1 0x351c4dc83291266 0x351c19488f70a7e 0x4546c184f08a7f) (w 0x160e37684c30a1e 0x13c46738ab90739 0x131c08b45cb8dda 0x31c40fd8ae68bbb))) (q (q (w 0x172c2ee8b870816 0x2dd416782d116c6 0x160c37682ad1b06 0x305a2c1c5450aba) (w 0x23542c188c900d6 0x15742a484fd0a7e 0xcbc22e85590aaa 0x35c4a1445d8002)) (q (w 0x174206bc9d704ba 0x13f631f89430882 0x3a7c0668e1d138d 0x13f406b82ad022a) (w 0x33d2066c1a11286 0x239467f89431422 0x35c0898d5f019a 0x336399800108ba))))))) (q (q (q (q (q (q (w 0x22d422ec1131145 0x5bc00185ab09fb 0x22cc2aa88bd06ee 0x5be00088a11a8e) (w 0x5bc4128f2b114d 0x5be00088a10652 0x14fe2d585a309f9 0x28d440e843d07e5)) (q (w 0x214c42e813f144a 0x1bc418b830910aa 0x4fe2ae86ff183a 0x43258441114d) (w 0x454086881e87e7 0x387445983df0b07 0x22d408988a3031e 0x14fc1f98825027e))) (q (q (w 0x41bb88bd02de 0x2a1c60e416f915a 0x157446a43f39866 0x5bc461453f8aaa) (w 0xa066c32f019a 0x24da0b7c9bb0b2a 0x1bb40b7459583b2 0x16545b945cb8dd6)) (q (w 0x26ea2e8c5cb055a 0xc040ec8c75166a 0x210c0678b65059e 0x172e2e582ad0ba2) (w 0x14c42185950309 0x24da2e8c2ad0a5e 0x172c29185d1000a 0x14bc02988b709f2)))) (q (q (q (w 0x195c6e24005855a 0x30d449b85cb853a 0x272c08688430b2a 0xab42978053000a) (w 0xb2c0678842800b 0x2b640ee869d00d6 0x24dc19382970cae 0x3344f28001000a)) (q (w 0x1619783ad00e6 0x3361c28a9d1739 0x304654806f0b3d 0x1ac4325824d0d06) (w 0x5ec0e284b10d66 0xc9c1948bff19e6 0x9b4100831b1aee 0x7ec4a28b6304de))) (q (q (w 0xab4193852f16c6 0x1e343768b4a80df 0x11044a2417b9392 0x2512100c63f0856) (w 0x276465b8c350b96 0x1bc0bd82010006 0x30c20bdc3ad065e 0xd7c6028201819a)) (q (w 0xeb4002806f02f6 0x1600082ad065e 0x1be1af84a70905 0x1044034842d0d2d) (w 0x71453584b10d62 0x1bc768818509ce 0x11fc0f9835f0cfa 0xe1469a8d3702a6))))) (q (q (q (q (w 0x8c0288b7316ba 0xcac6828d0104e2 0xab400286e7140a 0x1619783ad0002) (w 0x19f402786570191 0xd541978c771aee 0x272a011c3eb06b6 0xa2c1c240698922)) (q (w 0x3260a189cc80df 0x44c0848433012d 0xb540e2832519da 0x3b4c03586750a72) (w 0x2fac62d822b0202 0x13c32b8c0d03f6 0xcc463d831f0516 0xadc19783ad0046))) (q (q (w 0x15647804101800a 0x1dac3de83528287 0x5ee0f3804e82a7 0x27920f9c0e91465) (w 0x644e5422b8c76 0x10e02189a4849b 0x2282136cb2f0a05 0x16942ae88a30366)) (q (w 0x9be0c385ef0be2 0x26e209dc13b02b1 0x15c400640438086 0x2c9400042718b02) (w 0x25ec55a896a852f 0x13e42aa82df01d2 0x11a42bb42d58e66 0x235407b8ca28637)))) (q (q (q (w 0x64519801a863f 0xd4e12586828657 0x11fe00080fb1b09 0x26ea085c1e50215) (w 0x131466f424d849a 0x124637f86488907 0x3264297c3011cf1 0x133c1cd45958aaa)) (q (w 0x644b544cf84e2 0x14544b5459f92d2 0x4422445cb92da 0x166c2a588828893) (w 0x166e43885ea8a97 0x2a5a2e8c5c51b85 0x1cc4b38e9905be 0x17862f186ef1492))) (q (q (w 0x7b65108a3503d9 0x221c09882850d2d 0x3342098c1870356 0x155426a42858b56) (w 0xca400044d58972 0x128e251820a8653 0x369217cc2f90e25 0x2e1c00045ff8d72)) (q (w 0x18465b980008c03 0x140c721863115ed 0x15540b38c1c8c3b 0x3146dd80788c43) (w 0x3163428b4480f3 0x218cc3190001 0x12a456940fb81f6 0x1a4c71f87428c63)))))) (q (q (q (q (q (w 0x18ee2a487488c6f 0xfa2329c5a10a21 0x21f4c42f0b9e 0x29a405d42b18562) (w 0x10d621a80008177 0x1be2347c6c51885 0x21bc5a0469986e2 0x1dfc0a446a38ff6)) (q (w 0x2353c5630d46 0x77400043338666 0xb36166800083bb 0x2168c2d10001) (w 0xb3c00041e983d2 0xc9e1938000859f 0x2169c2d30001 0x284400042cb8596))) (q (q (w 0x3fe15b80fe8d6f 0x207bc0f70001 0x3d400040f181e2 0x3f607e800081eb) (w 0x2367c6e10001 0x1bb400046dd8dce 0x1b9e37580008dc3 0x20f1c1e30001)) (q (w 0xadc1a042ad855a 0xabe15780008683 0x2190c3210001 0x79400043238646) (w 0x7be15b81ee83cb 0xcf20fac2b703e9 0xadc19d433d856e 0xcd619a80008677)))) (q (q (q (w 0x2375ca3f0001 0x2da400046ed9696 0x1c4e58f80008e0f 0x238ccb670001) (w 0x2e84000472d9622 0x1d3661a80008e93 0x23abcb750001 0x2c1c00047599746)) (q (w 0x1db662780008ed7 0x31fa3bacc3b0001 0x263c0004779856e 0x1e1e44580008ef7) (w 0x23c8cd0b0001 0x341400047959a02 0x1ebe6a080008f43 0x2081c1030001))) (q (q (w 0x33fc00047b9947a 0x1ef649180008f77 0x23dfcd830001 0x58400046238c46) (w 0x1f0615b8cf882c3 0x21efc3df0001 0x39b400047c99cea 0x1f5e62e80008f9f)) (q (w 0x23eecaa70001 0xadc03e47e39026 0x1f9e74e800080fb 0x3cb2218c4310001) (w 0x76400047eb856e 0x1fb65ef800083b3 0x23f9c2b71e95 0x310400047f99eaa))))) (q (q (q (q (w 0x4b609680009023 0x2409cf2b0001 0x2a640004837920e 0x9ee13d80009073) (w 0x241dcb1d0001 0xdcc000483f921e 0x210615b8f3c86e7 0x2284c5090001)) (q (w 0x2b84000436b86d6 0x2b60568000909b 0x2252c4a50001 0x126400042d785ae) (w 0xc9615b83248933 0x2428cce70001 0x2cfc00048599676 0x21c6533800090c7))) (q (q (w 0x2441ccd30001 0xadc6d54185830a 0x22266028000910b 0x2445cbb90001) (w 0xffc00043b38766 0x119615b846487ff 0x3a099c1330001 0x3274000400f856e)) (q (w 0x1b2615b86c8914f 0x2454c98b0001 0x110400048c9985a 0x35e06b80008883) (w 0x206ec0dd0001 0x144000431f863e 0x42e085800080a3 0x215bc2b716b5)))) (q (q (q (w 0x76406640018b2a 0xab41af88891862 0x158c3eb83ac819b 0x204c31f8e2c8b2b) (w 0x16544e644418882 0xe2406685410882 0x6fc2508563009e 0xdc12e89b90dde)) (q (w 0x158c23b40cd84fa 0x1bbc1c480cc8883 0x118c23383fc819b 0x142463b887088ef) (w 0x57c37082ad126a 0x6447b40cd819a 0x47c3a54595812a 0x6fc47148718f06))) (q (q (w 0x23862e28a389197 0x22ba3bac7750c55 0x2baa474c537089a 0x37e2475c55d144e) (w 0x3312476cd0317a2 0x240a478c4c30a1e 0x28d45108911174e 0x21641f888aa91eb)) (q (w 0x144c26183b5011a 0x243617188c2920f 0xec4ce849f1281 0x4345e58513022a) (w 0x127e1f888c08077 0x144c1da82e110b1 0x127c01d89070986 0x130c1da808d10b2)))))))) (q (q (q (q (q (q (q (w 0x295a046c03b0a26 0x16c289800d0b7a 0x18e2046c08d0986 0x368c4ce449f8dbe) (w 0x2343f7849f0c73 0xee086803b022a 0x16a046c6ff1dbd 0x195c238405b8986)) (q (w 0x341cd8399081e 0x434257805b0022 0x144c01d856d0af2 0x15bc2bf8d288077) (w 0x1c3c2e7874080b7 0x1004205850a88e3 0x6e00c801a8803 0x238a24fc3151895))) (q (q (w 0x63c70b44a18942 0x4ee09d81628a17 0x1e20b1c227065a 0x192c31240798966) (w 0x18a2196c3b70cee 0x10621dbc65103ca 0x3d222b6c64b0556 0x10a42f645799052)) (q (w 0x10a645a896b126a 0x88c66785f51e21 0x3a6432a8e470d8a 0x2754039893507de) (w 0x164a111c96b0852 0x19d42254429889a 0xc92225c5930b5e 0x112c2628d27004a)))) (q (q (q (w 0x103c22684af0936 0x194632583bb082a 0x13e404a8d2507d9 0xc9232ac5e30ca2) (w 0x22ac14e8907803e 0x243e32582e1009e 0x241e14e864b120d 0x112a48ac2e3121d)) (q (w 0x192c1dd8a7919e2 0x245448f49139226 0x10e40afc65502be 0x349c01280748cab) (w 0x2a430286c90382 0x12bc32583bb1bbe 0x1b24693407590e6 0x2a61dd8071004a))) (q (q (w 0x195417180751b1d 0x8340f746058ca2 0x181401d84388cab 0x16ac657415f82be) (w 0x282c0d088eb0c0b 0x230450489e311c6 0x121434d8b3108e2 0xc42b684190c52)) (q (w 0x247c32583bb004a 0x4341cd469b8076 0x194401d89130d36 0x1d41f8469b82be) (w 0x194403ac3ed1a4a 0x1b260af88c10d36 0x262414086550d5d 0x2dc46a8803108f2))))) (q (q (q (q (w 0x1b246788ced0cea 0x57c328864b0776 0x3c2c03a46558d36 0x19441dd88c10caa) (w 0x1d66eb869b02be 0x1ac19688730b25 0x349c67682b70da6 0x1d4004800f08ca)) (q (w 0x3e32583bb0dd2 0x1b4c2638af301fd 0x1ba400784ed09de 0x42007c64b0776) (w 0xe74196806b1bd2 0x17ec36984c50f82 0xeec37484ed13a6 0x8203ac00f0c96))) (q (q (w 0x11243e0839d0936 0x8632583bb098e 0x3fe008849b07c9 0x3cc40f8dd714c5) (w 0x15d407f80211a4e 0x192c00780750b0e 0x2a42b6415f8776 0x3c03a857502be)) (q (w 0x10b2007c64b0776 0x1b4c22480ff107e 0x3ec5768d270906 0x3c441864b0dd2) (w 0x12bc22540758776 0x10b41ce840f10b2 0x220c325839b084e 0x1d603a83bb001e)))) (q (q (q (w 0x2a607f84a708f9 0x3fe41f86d30f71 0x3fc1dd80a900e9 0x86203ac64b001e) (w 0x15c02783b70d52 0x3fc219847d009a 0x192c00780751106 0x7ac20a404d8776)) (q (w 0x3fc03a8433009a 0xeec325800f1106 0x1360f2804e801f 0x3a9446b828f12d5) (w 0x22ea02bc7330b46 0x28d439a82e30286 0x277a03ac6ff102e 0x61c1c688ab0262))) (q (q (w 0x121402b80750bde 0x1aa4399849b0962 0x1bfc6e788010e06 0x3bcc189830115d6) (w 0x14740a7850f0cd6 0x15e02781e5001e 0x22ac63b826f0715 0x207417182e1116a)) (q (w 0x1214354805710da 0x3c28783bb1e26 0x187202bc04f03ca 0x29d40da86690ab2) (w 0x22f445d8f030b46 0x207437882e3116a 0x21b45108a35158e 0x1d637f886510d6)))))) (q (q (q (q (q (w 0x3cc451810f0865 0x15d42f786c70332 0x22d443e88a10b46 0x11b2054caeb05c6) (w 0xb8c45a88bb0b46 0x288451a8ac70de2 0x1d405488171036 0x1ba402b86250b5e)) (q (w 0x12c4242850f0c96 0x53c1dd849b094e 0x79c0f2800f0a3a 0xb8c0f24057809e) (w 0x8e416e4075809e 0x33c2198053040e 0x35144554053957a 0x14c75185371082))) (q (q (w 0x129c32580751cf6 0xeec789840d0936 0x13c0f381e5001e 0x14e26880570f1a) (w 0x192c0298c3f0c51 0x3c1dd804f081a 0x16242b9844a80a7 0xb943f6897880af)) (q (w 0x13c20688c305c6 0xdaa029c00f00a6 0x147402980950712 0x3c287804f081a) (w 0x131c262844880a7 0xb943f6896c80eb 0x14c45b840d05c6 0x1464253849b00ea)))) (q (q (q (w 0x14c49b40a9801e 0x1464253849b00ea 0x10e2029c0a9001e 0x25b203ac00f0a32) (w 0x1d4172810b03b2 0x3c28c88b70c96 0x2a614e853880eb 0x24da07fc0490825)) (q (w 0x1d6007851900ea 0x82085c0d712f1 0xcf45c74021898a 0x14dc29e8d45072a) (w 0x4c655e870f0aea 0x1ccc09880a9072d 0xa741dd8f130c96 0x36940628a28829f))) (q (q (w 0x8ec45d40c58dfe 0x21945108a3514ea 0xe0c1f983010e3e 0x168c37f80c5030e) (w 0xa740a78c77118a 0x25446188411156 0x3c287864b116a 0x3c4c2a2807500a6)) (q (w 0x104a03ac2e30776 0x1aac106828715aa 0x1d4027414f8d6a 0x17ac2cc8d3a80eb) (w 0x2044027415f8d22 0x3c1dd84e700ea 0x43c067881e80eb 0x4d41ca420d85c6))))) (q (q (q (q (w 0x4d638785d30a86 0x346ef86911a75 0x943b38af10826 0x4d410680090062) (w 0x14c287864b0776 0xdc400784e300ea 0x18a411e86b4826b 0x14c32583bb0cf2)) (q (w 0x15407f4135826a 0x83632583bb01ff 0x3c287875500a6 0x33c7914135826a) (w 0x8e63258af10062 0xb8c4208ae71155 0x7bc11c81ff00d6 0x2bc431280310cf2))) (q (q (w 0x1ae32583bb0dd2 0xeec30f814f009d 0x1ac09a80530c96 0x329c0ff839e826b) (w 0x210448788ab01e6 0x4d4035864b009e 0x1ac07c890e80d7 0x5ec010406b85c6)) (q (w 0x1b1c7518af1065a 0x192c1dd86e900d6 0x1f24027406b80ea 0x132079c06b00eb) (w 0x204c027413580d6 0x2bc407f839e829f 0x3cc07a80fd026a 0x192c1dd805300d6)))) (q (q (q (w 0xb5c488875480a7 0x3d4168406b8f9e 0x267207fc6d501e7 0x1ba410680ff05ae) (w 0x2bc4007851d00a6 0x3643e740ff8c96 0x2af43a14135823a 0x1ac5e08940841b)) (q (w 0x18a407f840d0d52 0x3c287851d00a6 0x2502035c3bb0c96 0x3c28e806b03ca) (w 0x2d741f8406b80a6 0x3fc10583f081ff 0x291c33a8b710936 0x147402984d107de))) (q (q (w 0xa5207fc06b001e 0x1f3416c87430152 0x34ac1798a0b1a8a 0x684692833d0682) (w 0x15144ea89e3027a 0x1aba105c3011412 0xfc45f1828b0d2a 0x15d42c38d51115e)) (q (w 0x1b5430f820b11c6 0x13441f78a470c96 0x14c07f850f0a32 0x90c035800f0a3a) (w 0x8e61f88a468417 0x22bc5f1828b18b5 0xbd41a0423b8aea 0x82c19682390476))))))) (q (q (q (q (q (q (w 0x13441f7864b0dd2 0x147402980ff09c2 0x82e121806b001e 0xcb42c9823b0675) (w 0x1b3429d82f90e22 0x192c37482430416 0x147402980ff0a32 0x282a105c06b001e)) (q (w 0x68429b8d2b1a8a 0x278c11d88e30b26 0x8ee1808a090a8a 0x22bc505881d02bd) (w 0x15d41798d2b10da 0xcf419d81ad1e72 0x19ac33c823b148a 0x82c3b38af10c52))) (q (q (w 0x291c32583bb0602 0x14644f184d107de 0x28242a2850f13aa 0x3c28e805301fe) (w 0x14dc31a415f80d6 0x82e1ac8d450e86 0x226c48182a10439 0x28a40c381ab032a)) (q (w 0x82c50586ff0b46 0x19ac33c82df12ee 0x1d9c57886290d9a 0xfbc523864b0776) (w 0x275428c89e309a2 0x3fc50485450a1e 0x1ac007851d00a6 0x12740f7415f82be)))) (q (q (q (w 0x226c48183db0542 0x35440c381ab032a 0xa7402741ef915e 0x238c0f780c50417) (w 0x35442d186ff016a 0x6ac061889a83df 0x9140628481030e 0x22bc0f7823d0502)) (q (w 0x238c2ba85871aa2 0x282c37f85a3016a 0x23a478840c58a8a 0x189435a8e510d9a) (w 0xeec3748679047a 0x3fc504815f018a 0x278c28789d500d6 0x13441f78a470a32))) (q (q (w 0x192c007851d00a6 0x164c054894083df 0x394414e89408153 0x4c40548587115e) (w 0x291c32580c503de 0x14644f184d107de 0x2824035850f13aa 0x3c28e805301fe)) (q (w 0xfbc52383f102be 0x3c28e805309a2 0xfbc11c40a980d6 0x3c28e805309a2) (w 0x54419240c580d6 0x3a8c63b83850716 0x1ac05485390042 0xa740f383bb1e26))))) (q (q (q (q (w 0x14740298941018a 0x14c4a04021801e 0x19ca07fc00f0a3a 0x241c16e801f034a) (w 0x14c007851d18ee 0x2bc436386d500d6 0x8431486790152 0x3fc14e864b0776)) (q (w 0x1c4027400f818a 0x8614d804e803f 0x4fa029c35d1715 0x16ac666406b8b46) (w 0x16c42db84228153 0x3fe5a482d2818b 0x29669486910149 0x13a098c5c50f5d))) (q (q (w 0x38144ea413f8506 0x16f445741519366 0x26bc55989ea82bf 0x33606689d4834b) (w 0x15a20f3cbcb0b99 0x13a01ec03d008a 0x15e43fb404583c6 0x7be10183a70c86)) (q (w 0x8d4263860b10c5 0x7fc099881f0f92 0x1f9c37082ad05ba 0xa4c0248bc0843b) (w 0x1d6455e813303ba 0x87615686e1043a 0xedc06c83a109b9 0x43460742398f92)))) (q (q (q (w 0x7fc40f88250006 0x774149869d0426 0x2a8211dc65705c2 0x203c54985990692) (w 0x242c484868508d2 0x2af416e88bb03ee 0xab445e88ad0476 0x19b433788b905c2)) (q (w 0x1c0433582391172 0x339439186fd0d72 0x29a4512882f0e3e 0x217c42a88530f02) (w 0x8e62b1831105c2 0x3d4211dc82508e9 0x397c458423d8f16 0x21dc45b8ac71de2))) (q (q (w 0x23141a68c890a62 0x124450821d1146 0x3ec461810f00aa 0xb8402780950266) (w 0x209400140559156 0x3ec1fb80548487 0x25446188ab05c2 0x22cc37082cf00ab)) (q (w 0x204c45c82ad0486 0xa0645582e1009e 0x230c18885630475 0xb2c45086dd01b2) (w 0x78c35b86111166 0x454086881f0fce 0x13c4098281181e 0x8ee45582e1055a)))))) (q (q (q (q (q (w 0x1c6443e82391141 0x86c0bc86f1053e 0x2314458865700e2 0x306c2668c1d1672) (w 0x1c617081e30602 0x16dc42a87a508f5 0x30cc3788609074e 0x195c46288bb1162)) (q (w 0x2f3c109834506de 0x1c6416881fb050e 0x157c2a688a10ff2 0x22f445680710ac6) (w 0x5c1568c0f022a 0x207c11d82e103c6 0x228c086804f022a 0x1c64558c0f0226))) (q (q (w 0x1dac3bd81fb05d9 0x207c41280711186 0x90c6078115021a 0x8ec45582e1009e) (w 0x160c60740719172 0x5e617087e7012a 0x8e6156883705b9 0x21dc56388250de1)) (q (w 0x8e4121c8c51912 0xa0e4128c328503 0x230c10ec21d0485 0x228c2c188b502f2) (w 0x22cc3f3881f0212 0x22ac02782e100e2 0x1ef40fd82808487 0x207c08488a30486)))) (q (q (q (w 0x22d402a81791186 0xb8415687e70b06 0x1c445988ab009e 0x18fc38642439172) (w 0x1ef411c8207118a 0x228c10e81ff055a 0x154121810f0092 0x5e44618583116a)) (q (w 0x22e403888b30fce 0x15645582e1009e 0x1c60ff8049042d 0x148c32283bf1161) (w 0x1bbc27c80d30006 0x318c45141799166 0x230c779811310de 0x3d1c46281a3181e))) (q (q (w 0xa7c106887d02f2 0x1b3433586a904f2 0x3c4c31586290436 0x1fe41d98033004a) (w 0x22ec038881f0266 0x1f240f2864d019e 0x8ec18080550dce 0x15645582e1009e)) (q (w 0x108a038c21105b9 0x32cc2ad8d6b0a22 0x72a067c7970f32 0x2c6c61b41798dc6) (w 0x31ec0c781790a8a 0x5e601b88b70b56 0x91404782a30d1d 0x68e0f0804e811f))))) (q (q (q (q (w 0x23c0b1837f049e 0x1cac1ae8405021a 0x31ec3718c770d02 0x1fcc285408f86b6) (w 0xd14459808f1142 0x231401b88b70b56 0xffc1ae88a306be 0x22842c481ca811f)) (q (w 0xd6c1a2808f02f2 0xd74451835f118a 0x29f4350408f8dc6 0x151437e8037116e) (w 0x31ec1a283670e56 0xdc45b85ab06b6 0xd74451835f118a 0x58e63b86810dc6))) (q (q (w 0x13ac31680310649 0x1b8c395872f0d9a 0x23c0b1807d0d02 0xd6c63d8c7707fe) (w 0x23e012834280fb 0x8c2a28a7d0249 0xdc45b85ab0126 0x1f45fe88b9118a)) (q (w 0x31dc1ad835f18f6 0x21f2011c35d1146 0x1e04450806d0136 0x13c43d8c11092e) (w 0xd1445e88ad1426 0x31dc117835d1146 0x8c461835f118a 0xa94178407d802e)))) (q (q (q (w 0x1a241d28a93178a 0x209c45d87370c12 0x21bc432886b146a 0xc5427785450e3e) (w 0x125c3f38e810052 0xd1445e88ad1506 0x8bc1ae88a306aa 0xd7c46286ff18ee)) (q (w 0x191c28680231186 0x13c45c803b1162 0x16dc2d883af1142 0xb6c40f807d0b32) (w 0x228c286810d022a 0x1f61af88c506ba 0x21dc5638e5f0251 0xd1403e88b51922))) (q (q (w 0x231445c835d1146 0x1f601188c306be 0x1f445b85ab0505 0x230c1a2835d1146) (w 0x23041af88c50046 0x22dc1648c9080fb 0x1bdc5e588bb116a 0xd1403e86df1936)) (q (w 0xd74451835f118a 0x1f645c80231186 0x19e4027864d07c1 0xd5463b807d1aee) (w 0x345a04dc35f06b6 0x3c46088b10c8a 0x22ec04d88b7063a 0xd7c462834500fa))))))))) (q (q (q (q (q (q (q (q (w 0x8c461835d1146 0x93c045887c80fb 0x22840f0819917c6 0x19e4584804f0d42) (w 0x15542d586ff1aee 0xd541ad83451166 0x23141ae88a318ee 0x8c461807d06be)) (q (w 0x127c450409b87fe 0x1cdc43a8a250442 0x198435641298dfe 0x35dc33c81290d0a) (w 0x231401183ff1186 0xd141aa8c7706be 0x26c45b807d1166 0x16d41ea84d68137))) (q (q (w 0x13c45d817d116a 0x22842b183a70fe6 0x4a404c827a8253 0x22e445980730442) (w 0x228424f88c88253 0x1bc442a8a250442 0x230445983ad0c8e 0x4a645c86ff0252)) (q (w 0x61c0c78b291141 0x18820b1c5ab0d42 0x15540b14179904a 0x22cc04d8129116e) (w 0x8c46186ff00fa 0xd6c1ae88c51146 0x154011c34506be 0x12f414482ee80fb)))) (q (q (q (w 0x4a6321844e8137 0x44629f811111c9 0x58e212842f0b1d 0x1ce20bec5ff1b2d) (w 0x88c4ec41e199ae 0x81e155841083cb 0x2052106c21b009d 0x309400a42118c8a)) (q (w 0x86e10883010652 0x13a10ec1dd009d 0x1424027422f8c9e 0x90e15782fe8477) (w 0x30ca13dc4d50035 0x1b4416742818b46 0x17b402742838d8a 0x16cc2318c228513))) (q (q (w 0x13a145c853146a 0xd1465541d983b2 0xa6e2d588ea851f 0xa7618a855d0e45) (w 0x13a10bc217009d 0x31dc1d4429f95ce 0x2902151c0930d7e 0x7ec03842a581c6)) (q (w 0x1dec30880250ed6 0x1c60f182ad0dba 0xab416e81fb0e31 0x2140138e3a83c7) (w 0x1cb43ab881f025a 0x188c16e87f90212 0xade1b882ad0d9e 0x2f445986e10f0d))))) (q (q (q (q (w 0x29c0fd82650006 0x584042812d104a 0x4243fc881f03d2 0x44c16e88b5021e) (w 0xadc4608371055a 0x6bc57a887d0412 0x13a05ec187034e 0x55c14a42098fce)) (q (w 0x1b3c37a8d5d0c7e 0x22f415680d31182 0x1b845e4415786e2 0x18442b58ace852b) (w 0x82445942b7855a 0x42445a881f02ae 0x2f445b8113021e 0x22c66d813a817b))) (q (q (w 0x90a045c2270666 0xa0c116881f01aa 0x78c0fd808b0d6e 0x22843fc88370472) (w 0xa440ee8bc08277 0x7fc03382dd157a 0x65c43e804f0276 0xab405e88a3031a)) (q (w 0x78c35b40bd830e 0x23ec77d8371126e 0x1b14376413b91b2 0x7ec09681dd17ca) (w 0xdc415681e305ba 0x64c0cf813b009e 0x23f2096c0bd035a 0x1d942f0804318fa)))) (q (q (q (w 0x1b3c44582951d2a 0x8e20abc8f91202 0x23dc07d87bd03f6 0x13c0ab890301a6) (w 0x55e47f82ad11f2 0x9c20c6c5c5096d 0x22c55e818d19d6 0x43408a88f301ee)) (q (w 0x4ec096899902ae 0x2f40d68193033e 0x2f5415b408b830e 0x235425086cf0dea) (w 0x82446b88df06ee 0x44c0878109002a 0x22c463837113da 0x6b40c9819f0276))) (q (q (w 0x64c45b408b817a 0x56205ecaf511f6 0x4ae042874d0256 0xddc096c2e500a9) (w 0x21f40d688928277 0x6a40d788b682af 0x9c71d82dc82b3 0xb440428f410e32)) (q (w 0x1b3c013c757059e 0xab446087f9103e 0x3dc013418d827a 0x6b44f18efb0d9e) (w 0x55c0878109031a 0x61c15680bd02b2 0x21430740278276 0x321c03c40bd814e)))))) (q (q (q (q (q (w 0x7ec13280bd1222 0xdb416e80a7021e 0x3dc0954079855a 0x25c17e8ace814f) (w 0xe7c3678e990db2 0x10cc1ce8427085a 0x1ef438c80a71222 0x4240878113055a)) (q (w 0x64c460407980f2 0x1e413580979206 0x4ec0c3808b004e 0x207c454804e80f3) (w 0x228c08781090ff2 0x230443e86cf032e 0x22e03c813b027a 0x22345e587fd0085))) (q (q (w 0x1cb444a81d3190e 0x213c44b80f70eda 0x44c08781091122 0x22c0d489991136) (w 0x9c09d82ad00f2 0x1e60ff804e804f 0x22e471819f1181 0x22a053c21d0dd9)) (q (w 0x9e013813b04d6 0x13c08a80710b71 0x26c4481859511f2 0x1c2419c4071920a) (w 0x2f60dc8e0a8117 0x13a095cce11011 0x139c1c0418d909a 0x6342ef879500a2)))) (q (q (q (w 0x1b94219842d05c6 0x254406812b006e 0x1b943ae412b9012 0x10b4219812b115e) (w 0x10b473d8809084e 0x22ba095c4270866 0x10cc04a818d9362 0x64e4048427085a)) (q (w 0x1fbc40f8c9b1445 0x4ae0c9880d0256 0x20242198f230319 0x20220c6c42d084e) (w 0x1efc18f41939362 0x67e5db801a832f 0x6a0abc15902ad 0x7cc00d415986f2))) (q (q (w 0x6be210801a8353 0x1ba093c6db024d 0x3c1b9406f86c6 0x78e01d882283bb) (w 0x6a0f9c1bb166d 0xe1c00d41ff9ba2 0x8e632d86708413 0xec2121c6e70ee9)) (q (w 0xe6424c42658076 0xa4632e8af684e3 0x15a14ac65b1a59 0x168c74340578af6) (w 0x4e61718138856f 0x83a169c6410969 0x74400d420f8aaa 0xbb626185dc85b3))))) (q (q (q (q (w 0x1b143ab81450505 0x1c5c15d41458da2 0x1c30483050252 0xfbc30681a5009e) (w 0x1ffc50e8f491dea 0x6c32184b91c36 0xa4c0274007874e 0x77e0ef804e834b)) (q (w 0x13a102c205009d 0x1b40274283850e 0x19e033804e80db 0x13a0fdc1fb009d) (w 0x84c02741fd83fa 0x13e10c804e8427 0x1420c9c1930c71 0x1fbc3ca827d1af2))) (q (q (w 0x63409588090326 0x1b9c026862a8257 0x64e105804e831b 0x63210cc1a319c5) (w 0x19841cc839f05c6 0xc744ce4287903e 0x143f74287850e 0x343a149c2e505c6)) (q (w 0x207a15dca070b22 0x216c63542ef8526 0xbce64082dc85e3 0x80a0c6c6610319) (w 0x29a42c68e790586 0x1ad2161c3a70aaa 0x16417ac66b1eb6 0x1fdc10688ed0fb2)))) (q (q (q (w 0x7bc10181d3057a 0x190c1d388430aaa 0x1bec10580730a2a 0x3a409582df0fde) (w 0x3b0414387e5103e 0xa1e791899d102a 0x20a402c82f50251 0x326c3f442bd841a)) (q (w 0x7ec5f14287850e 0x207c1438a6285eb 0xb8c3af899c850f 0x1d8c3f242f9903e) (w 0xbe43f480e9063a 0x205403983d5103e 0x207c5b68287101a 0x9ac143cf23133a))) (q (q (w 0x17cc13e42f9933a 0x130c28684ed0702 0xb943f783990dc2 0xbf6143881f05f2) (w 0x18c0718563178d 0x7040df884f002a 0xe9c17287ef0256 0x1f9414982fd0fd2)) (q (w 0xa1c40f82f9031a 0x202a0dfc399073e 0x2441c6835f0436 0x82c17e87e9037e) (w 0x4ac14982e50fde 0x6fe17c8287103e 0x5442783291b65 0xa1c40f81890322))))))) (q (q (q (q (q (q (w 0x207c79381bf1546 0xb9417c401585f2 0x1bf45744191903e 0xb3410e828c837f) (w 0xa1c156820b0dc2 0x202c2cc841a8437 0x86c1808d671b9a 0x6443f782930422)) (q (w 0x1fa408988f3032a 0x210c095828704e2 0x64640f82f9002a 0xa4c0c684310fc9) (w 0x207c1cf83990256 0x5442182f9050e 0xc0423a41918322 0x27dc423421181b2))) (q (q (w 0x20bc6be82d3097e 0x86e5108d5707aa 0x9c60dc835d0121 0x198c5d7884311e6) (w 0xff41d583c50436 0x20bc06f87db074a 0x214c42e8a1d1442 0x191c095838f10aa)) (q (w 0x1f9430482e50fde 0x207c149881507aa 0x397c0c8880d05f2 0xbe440f87e50526) (w 0xe641cf8287031a 0x19640de8c668257 0xb940854085810a 0x4340c8410b85c6)))) (q (q (q (w 0x64633086ae831b 0x6f64718ed5180d 0x25e44b58cc112cd 0xa0c116421b80e6) (w 0xe9c4764287834a 0x170c0af42fd8ac6 0x19dc1e0862882bf 0xc162618b0285ff)) (q (w 0x19dc10586610d69 0x11c061431f8952 0x2544594047818e 0x77c0ba40c79186) (w 0xcce6618c46865b 0xccc6e08575025d 0x8bc598412f91e2 0xcee03c804e8673))) (q (q (w 0x83219ec4ad0181 0x265c19243438cb2 0x23e014808e864b 0x278a1a4c1a50419) (w 0x22dc16f82e504d6 0xb7411f821284d7 0xd0e036834286b3 0xd84538825b0f95)) (q (w 0x1bfc3048bfb0e6e 0x19bc0ea861684b7 0xc4c3378bd306c3 0x1064282841286c7) (w 0xdae10e8c7686cf 0x8021b9c43903b1 0x8061af82ad1112 0x18da1b9c3730511))))) (q (q (q (q (w 0x22c394876b089a 0x22e36e87090cf6 0x1dac663869308e1 0xde60e680af0116) (w 0x1ec41bc81cd083d 0x81420e828686f3 0x281c00f8366840b 0x3d243cf844286cf)) (q (w 0x64a1bfc6090252 0xe060f58a0700f2 0x12c116821d0419 0x151c359404b83fa) (w 0x1eec1c243878d22 0x20ac5608bb505c6 0x27c4647835f0252 0x26d4105866b0cee))) (q (q (w 0xe3604c82888713 0x3b9c5d6869305c6 0x82c29483e9070e 0xe1e37784d104ba) (w 0x1ad4229836719e9 0x82c5f784a71a8a 0x173c3878f1086cf 0x3b9a1c7c4d104ba)) (q (w 0x134412e838f06ce 0xd9e1c3820b1ca2 0x35146e186d10475 0x8ee34885d50e82) (w 0x29a45da87bb0511 0x1a4c1c643878faa 0x345444e84ad0d62 0x8ec7738389070e)))) (q (q (q (w 0xfa44da89fb0416 0x14a417184d104ba 0x18fc3308a07191e 0xd9e37784d106ce) (w 0xbce34981fb05e5 0x52037c77900dd 0x15bc00680110026 0x153c6a140158afe)) (q (w 0x287441787db06fe 0x2154429885d14d2 0xe262e189a2870f 0x2df21c6c03712d1) (w 0x69435a438f9ac6 0x4aa1cac6610cf2 0xe5e46681e9022a 0x1c1c1cb80f10595))) (q (q (w 0x1343144397919a 0x17dc72d43998cc2 0x8941cb439b8b8a 0xf41ec8908844b) (w 0x1824083879f01ce 0x19144b98b2b12de 0xe6201eca6912ce 0x1da1cbcc850cee)) (q (w 0x11e41cd439d804a 0x130c28685db0e8e 0x12c109439f8b8a 0x44006812a8097) (w 0x19fc358400d8026 0x2de400640118952 0x1704605800c8027 0x6e628681b90c06)))))) (q (q (q (q (q (w 0x143460580ef0025 0xe141b586ec8027 0x8321b5c20b03b2 0xb42120c241048e) (w 0xb8c02a4247808a 0x1b7419a80a6874b 0xcd627d8968814f 0x90c16583a10a5d)) (q (w 0x32121c661009a 0xea605783e90116 0x10dc663852907d1 0x2cac4b78cb106fe) (w 0x1bbc38a80af06f2 0x29a4322833512c6 0x214c4178855143a 0x25c46f7885d0fb6))) (q (q (w 0xde6096896712d2 0x15540a782110485 0x22ac01e83a50423 0x1f6c1bc89790aaa) (w 0x2154429885d105e 0x25c44b386451bde 0x25b2121c12d12d2 0x39a121c243025a)) (q (w 0x65c16540e787b2 0x175c171813086f3 0x53c01e41318dde 0x89415285630602) (w 0x215432282e3043a 0x21743ed8853105e 0x25c426589671bde 0x175c455813112f2)))) (q (q (q (w 0x1bbc121812d12d2 0x3b60768440807b 0x230c098c1cd0511 0xb8c1d48366844b) (w 0xbcc5f14243844a 0x22841b3c35f0512 0x191407682e30753 0x76410043af8c32)) (q (w 0x14a412183af0403 0xf4197803d0dde 0x230a121c03d06e6 0x3b41d4432f806e) (w 0xf241718225844a 0xf412185c51a8a 0xebc20d803c875f 0x8044fa82430b8a))) (q (q (w 0xb8c4b24201807a 0xddc11180030487 0xebe4fa8201007a 0xc19b86e706d5) (w 0xebc10083770446 0xbc41e54337807a 0x30c40a781f7137a 0x26fc4dc82ad03b2)) (q (w 0xebc1008337134a 0x8143b3403d807a 0x33ac2df84e50a72 0x12bc1ca8abd1e3e) (w 0x3415683e68403 0x2bc0ee808b0c16 0x8741a4408b8dba 0x43400f829283bb))))) (q (q (q (q (w 0x211416983cf0826 0x16a400087a50742 0x35cc4b78485122e 0x22c4bc821119b2) (w 0x22ac0ca8ca5140e 0x29a4512882f103a 0x23bc42a885310ba 0x25b408a81130de2)) (q (w 0x7e4096896312e2 0xe9401e83ef0e66 0x303c19a40018006 0x60018001040b) (w 0x189c1d086d501fd 0xf207fc6e70c52 0x70a108c3a50116 0x114453584cf0686))) (q (q (w 0xe542578a071236 0x44c265810d043a 0x12bc61488e1022a 0xe9410885130b8a) (w 0x2940064211807a 0x30a428985810ae2 0xd0c17740a58b8a 0x132c08681c3043a)) (q (w 0x238405281150226 0x61088000814b 0x53c1ac81fb0e31 0x846156816d009a) (w 0x600180010409 0x29a45128b6b0551 0x2e409a42058aaa 0x33642d4843f19de)))) (q (q (q (w 0x48c10288191ae6 0x1a8c3bb877f028e 0x2dec18080d90d4e 0x53c03a88ef119a) (w 0x155402681130422 0x25cc4b689790282 0x154045812d12c6 0x41d2803d07de)) (q (w 0xe9401e83ef014a 0x33ba045c0010c7e 0x206466c843f0172 0x8143538b890b42) (w 0x3645ee8b7b14da 0x53c03a88ab0602 0x12e42aa8211119a 0x25ac4b689790282))) (q (q (w 0x4b44b189730b3e 0x41d2803d07de 0x8044e640a58116 0x29406985c90c82) (w 0x601e80010116 0x22e16d823f02e9 0x230a000c0011559 0x13a052c905032a)) (q (w 0x842c8841705ea 0x228407688c28043 0x83420086288403 0x13246a281a30cf2) (w 0x394429c800d0b9e 0x8920d1ca070416 0x35120d1c1a3104a 0x95c2cc8485072a)))))))) (q (q (q (q (q (q (w 0xea441288b703fe 0x88c12e80030fe6 0x73401e83770346 0x61c14482f317c6) (w 0x4105835f0716 0xf41f783ad05c6 0x120d1c9f50002 0xf400081a307de)) (q (w 0x25bc16189788003 0x278404d403d92ce 0x1d14387800c8137 0x320d1c5c519d6) (w 0x369c05783910ae6 0x5b40bd820c815f 0x2adc69441cd803e 0x143c199812f153e))) (q (q (w 0xb8c412412f91e2 0x90c000800f0423 0x3e607c81b08447 0x2be00080af1219) (w 0x3c4418a855d037d 0xb8c45583a90de2 0xe92057c0af05c2 0x2be11180af06e6)) (q (w 0x374168804519e9 0x6c608a82ad0dc2 0x43409580fd048d 0x2bc37082ad022a) (w 0x1b406040af8002 0xe540e18885010e 0x2af41b8835f050e 0xe7c6e1801306d2)))) (q (q (q (w 0x176c2fb882d0016 0x130c1cd8a770afa 0x8d2005c50d0076 0x15f4005823b0fc6) (w 0xe6c3488a770e82 0xec28685f70bb6 0x21e00084c3015e 0x173c0068da70001)) (q (w 0x230c057c0870baa 0x2bc0d841bf85c6 0xdca057c001037e 0x265a0d8c0870b8a) (w 0x4345e7812b0a0e 0x259470741bf8986 0x6c40c382e30752 0x16641d2820b1bf6))) (q (q (w 0x2be05783ef010e 0x4340a280fd0255 0x182c431873f05e6 0x342618397022a) (w 0x1b8404385d50b9e 0x37ea057c001015e 0x103c2c8812f038a 0x143c1da84a708e6)) (q (w 0xe9410588b1140e 0x342ec85c50002 0x2bc04385d50b9e 0x2a7c2148d9e825f) (w 0x220c42c80fb0266 0xf7c53c83b51b26 0x4bc37088b10a1e 0x342e280010986))))) (q (q (q (q (w 0x2bc04385d50b9e 0x259a0d8c2e3025f 0x14057812f05ca 0x4aa057c0af0362) (w 0x3ec2148a9f1b3e 0xed46c988591106 0x2bc28783df14f2 0x426181b10dc2)) (q (w 0x17542e7800d0b8a 0x3a0c14a4087810e 0x21c46240af9002 0x4bc2d5845c825f) (w 0xd141d382688363 0x2a2c20b866b1172 0x21f446183311a36 0x151410782e11156))) (q (q (w 0x17bc2f58493090e 0x22b404381b1145e 0x214c51a8855143a 0x4bc378885d103a) (w 0x70e08988f68363 0x102417181b11165 0x17c42ab88a08363 0x83e378885d103a)) (q (w 0x88e4828aeb118d 0x289437f82c3015d 0x16742d386f110aa 0x22ac540887c815f) (w 0xb8405788c31146 0x22b410784930bca 0x1bc442e881d0aa6 0x2be0d8812f0b56)))) (q (q (q (w 0x20740578b831141 0xb8c0d886f110ba 0x4044b340af93ea 0x3b44da82e1041f) (w 0x6c405789a511a6 0x66422e40af810e 0x22ac011841710fa 0x1554461833101db)) (q (w 0x307446141b19156 0x3b607683010662 0x4bc17088ab0362 0xb8c45982e3015e) (w 0x8046fa88aa8363 0x2bc0d8818705c2 0x68408988c6844b 0x6c40578225032a))) (q (q (w 0x23540d088b2844b 0x259405781b1044a 0x1cec54940af85c6 0x1a1c72441b197f6) (w 0x3b1a112c5a7090e 0xf5c006423b9362 0x1ad435686cd0d2a 0x3b1c64d8724847f)) (q (w 0x295411d8a010aaa 0x90e28a87de8477 0x3211dcec70476 0x91e31880d10712) (w 0x25e212bc32509e1 0x25a4134c96d0aaa 0xaa628387de8527 0x8fe6f88675047d)))))) (q (q (q (q (q (w 0x20bc51a80a904b5 0x7cc4478ddb102e 0xd8c59988f70b56 0x4442ac85490c12) (w 0x26ec4de86ff0c86 0x271c4df89c11302 0xc7403984f91d7e 0x3452169c23b0526)) (q (w 0x7cc44e80630ee6 0x27c464780a50c86 0x2ccc7a188c313f6 0xbbe03981110aaa) (w 0x73a178c7710239 0x84c35686b503f6 0x73e09481d30cd6 0x18c1788a1d0d1a))) (q (q (w 0x2ca40f981871126 0x27743218ec10416 0x2364039831d13b6 0x22dc11587eb0ac6) (w 0xa4c18e82d305de 0x9dc3ef85171362 0x1ccc11d85450552 0xaa656188b284ef)) (q (w 0x49e5398507024d 0x2722169c75f0525 0xc7462242ef8d82 0x444179cec10416) (w 0x2842f742ef85de 0xb4c64d82ee8143 0xb4e13b823b1362 0x26ec2b182f311b1)))) (q (q (q (w 0x279c093822b1936 0x151413b82d312da 0x4fc69a41278476 0x15141518aa484ef) (w 0xa8e11d89770662 0x37c4330870b047d 0x30211fc1cb0416 0x22bc352802d0156)) (q (w 0x1b433d819302ea 0x4dc17c8ad715a2 0x45408682dd037e 0x44c63b81fb038a) (w 0x72c10582291bea 0x25dc2a282a30126 0x1b9426181270476 0xcc4105828c805b))) (q (q (w 0x155c47185450126 0x25dc4f1802d138a 0x19a2016c23b024e 0x2f62055c48714ba) (w 0xd8c12d40f981f2 0x1bfc3048643199a 0x205c4fc8a35105e 0x27fc0f9889b1bb6)) (q (w 0x44c48189b31336 0xe0409541bf93de 0x278c0df850f188e 0x28244e280f9021a) (w 0x8ec4bb85450c0a 0x157447185490ab2 0x23044f18a090aaa 0x25da07cc127005a))))) (q (q (w 0x1574471823b06ce 0x282c4f1802d1412 0x95a016c12701f2 0xd541c240f98986) (w 0x150c06a8137029a 0x12a445780f90d8a 0x6e400985fd0712 0x158c4e284c30a1a)) (w 0xdc504854511c6 0x8ec4bb820b005a 0x25dc01680138442 0xf98476))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114497145),(1,66527433515093),(2,106110992842804),(3,463926292795531337),(5,9408852909568250519605),(6,14631420108),(7,15369674953),(8,1071980420131061933),(9,614086269754224687998894317621),(10,1139534415615680718),(12,16979255381),(13,8322211925),(15,13490004101),(16,8560194579841957470353),(17,12953575448),(19,4362502177),(22,1008924522084802613),(23,7121298993149788815517),(27,16980385985),(29,123709488275657),(30,69291121012069971385190066534906069045),(31,21104030033899525819792412865741619225),(32,2435177404754204680196),(33,9187505487084370067540),(34,11074052148),(35,7674638256168252833927),(37,8560127016499953066036),(38,15369281588),(39,127555161342088),(40,139102986444852),(41,869298093987979409),(42,12885893144),(43,76473118411321321530704076),(45,9335065932723656401095),(50,21763099804354644795244548),(51,9731907719),(52,1139533865389334624),(53,172884214037704915515739414656665107464221),(54,9731907717),(55,9408974490812586098741),(56,86869740519454),(57,16711688264),(58,15369142324),(60,1368199),(61,1044958823038181577),(62,12818784280),(63,4685909894469454905376),(66,1013396237553041541),(67,17114521721),(69,105016045371528),(70,63473212974265539158703144723340951583),(71,9002984003701568512133),(72,12953567392),(73,139102986444973),(74,139102516093015),(75,1116979577060073505),(76,106115557081140),(77,479138343962291096286975437379767795712031),(80,29319919473846178935898120),(81,38551952828461553868751357334133022856),(82,1134993975838253089),(83,16979959860),(84,1720444883153936415),(85,314473646016451016044577366048),(86,139102986395700),(87,7933054824775393484853),(88,139101174472756),(89,1711436586065436741),(90,37783433305411991298613273),(91,4523514670462009017169062422265996),(93,15385021453372368724041),(94,9408852908468268966047),(95,12987079838376688607257),(98,123315119551120690450546719),(99,558512880086581272),(100,1139536064412590180),(101,12987079838376689000521),(102,1117016417008885846),(103,479138676269290042515943663331532865798173),(104,1139534415481471191),(105,123703179010133),(107,9298122889581065871412),(110,9298118361792853803060),(111,8376892688969767052955846304800777),(115,462801633372736456281407706387979075878937),(117,4612122919274128515092),(118,292674906362058170791070112895802561273880),(119,1013430327111753888),(120,86321663205428),(121,9002970472558433034292),(122,117107988783156),(123,86321663090740),(124,9150584977882767663157),(125,117108525670452),(126,117107988668468),(127,6896603643066257636832965005320244),(128,1144053406526021704),(129,8412688192242478899252),(130,9150598490336890331256),(131,15385147564608570695757),(133,1135024762164027417),(136,1135023664799686749),(140,7707630123939939599821518391328796),(141,544992185599803465),(146,36573732722546268940345376),(148,13134568225872584286281),(149,9798992004),(150,12885893185),(151,118205956694040),(152,17114833089),(153,959348643239198744),(154,84633256720428729542844424),(156,2576175541247500710423878523133977),(157,991297),(159,12953460911),(160,1026926276277772352),(161,2576175538225075449395465035399212),(162,138000387440692),(165,8302007728900203356305),(167,15369470004),(168,103372308125991633848950878),(169,32038895686787773401235486),(171,123154966519841),(172,4685909891720541683777),(173,9408956492909435781240),(174,12986944727637813633041),(175,9150598493086072537208),(176,1031422181739896884),(177,1008927826794635420),(179,2576175541247426891915787344781343),(180,16980582629),(182,15638241481),(183,8412724220484440031319),(186,96768164659336),(187,10330505461644010881041),(188,4624703864185955755168694620381208),(189,15369281669),(190,314470019017617731374547206164),(191,47756148957507152031260696),(192,102762421323924269040902169),(193,14966702223),(194,117110606028852),(197,386578382959305066761281567924922548912145),(198,14429503620),(200,1071986469055889584),(201,127556302192776),(203,671110017394835484),(207,1531271707766267929),(209,1148541614467678398),(210,1450157),(212,12544222867120810532889),(215,4685909891720541372436),(216,4259615213976105121872004117032728697103548447),(218,14093884498192760496175),(222,47192624274219782528588158063958294559),(225,118211727753246),(227,106394844035934000012558368),(230,125907571703941),(231,7221166762564142899593600769269797),(232,4686035998007800537120),(236,12953559092),(237,1315106069726666756),(238,127554959769652),(239,11611185285),(240,38387896201690913408540698),(241,1013430327111753862),(242,117656200593472),(243,9335174022963675185252),(244,95118292983860),(245,13490004103),(246,1022576860456655824562393112658),(247,31133566511757490439618580),(248,15237582618668124790857),(250,1026915284114505781),(252,876630),(253,1433767),(254,11745419399),(255,3579091736499086163988),(256,76168082564865370607755288),(257,12544240884268099248148),(258,15385147560759206051860),(259,65894427067769522454855813),(260,436896998315253785),(261,1581233),(262,127555161325704),(263,9372085510109460496448),(264,125352446599221),(265,127555161342116),(266,8302007727800557142149),(267,127554490237064),(268,127558718357677),(269,1121464482708127808),(270,11611185204),(271,17614096561584327188257083269163991089),(272,15101075613),(273,940910598013398489220927365150),(274,38387195238936259928244256),(277,138555176222816),(278,12483674284),(279,16712016101),(280,14020088513049668231213),(281,4685909879624235917343),(282,9408969986661927780404),(284,4021840609816753848364),(285,968339896823980085),(286,122114716118265315558211590),(287,1139544861513056449),(288,130307698565256),(289,16711950551),(291,9335065933273747882199),(294,1139533865390080096),(297,9298059812248247607377),(298,10551960975468025610271),(300,1720444884831576111),(301,34897343597550057887119129673395410492580658888748),(302,138552828133500),(304,1022615548480955718678665158726),(305,124825649438156246720233486),(306,76473118393303623680966832),(307,4612235510914549817373),(308,9298167925025503092800),(309,15033172033),(310,3579091739247999762464),(311,871568124268118714406713032728),(312,15101075615),(313,127557309030589),(314,131402243891334),(315,12953551023),(317,1531277205459083332),(318,12953321524),(319,1121523864927010913),(320,38388007003775639711572030),(321,1450159),(322,7932964712649061032000),(323,1523889),(324,17114341564),(325,4204022622071227701919227094065830941015220294),(327,57730893922596551362576416),(328,33551455035463848864268334),(329,9298167936027263213632),(330,32946918338680239438708780),(331,16712007732),(332,7416370328337436999816),(333,314474552489378214395135647773),(334,14020088505352818434077),(335,110513871962248),(338,37783396443444093938540569),(339,1139516821348941998),(340,1135023660840230936),(341,119860794826885),(342,1466420),(343,12550823988),(344,12013690932),(345,12987070831176628543513),(346,1071986468787331217),(347,1932114065640579157),(349,110514207752337),(350,578534526819377401949337871829424654590020),(353,1032479775533247790653549125685),(355,1062963873215545519),(356,7768700182563646550120300613918744),(357,103365100077108),(358,1098981675118133300),(359,1098981675118002228),(360,1098976176620339252),(362,475407363092481705463263961113),(363,1044961021926613044),(364,572010484829167648),(374,117112149622918),(376,1873515038850056200),(379,12581251468755078471705),(381,105015240130715),(382,20771378191899166632367094494142898196),(383,1044961021927202980),(386,9003024538847128756420),(396,1013428127953821748),(397,4095636590562067726380),(398,2040037),(399,125909182554305),(400,103916399468596),(401,139100906020916),(403,106115557072948),(404,106115556941876),(405,1531277205459083284),(406,792728653314195589),(407,123708011151384),(409,7969952819826344042629),(410,7896161332229927927872),(412,136904567349461),(413,127555161096327),(414,7563957783479456989320),(415,4686036004055584063548),(416,9298010295745312423989),(417,127554355863685),(425,1135037413527748797),(427,106115691282591),(428,1044939029345517732),(432,107599010100150317097590829),(433,37783433336941040000999469),(434,140204176163038),(435,17114341533),(437,16376143924),(442,1144036915261579422),(444,6936714435726596800540),(447,32705069114395361789558216706421112410616195743810),(448,13490462855),(451,513166414460335514055178663519309865173021),(452,1013430876934693071),(454,1139534415010627648),(455,1139538264443027620),(457,262474421489161483201370275844),(458,15369633965),(460,129757741613108),(462,900801848755167366),(466,12885893173),(469,99135754586070623149301765),(470,123708011126856),(483,140202833830081),(486,1026937276964839556),(501,12953567420),(502,117661570228358),(504,136352327180313),(513,136904567431383),(515,900825486711398464),(523,869299194304897169),(529,15053020595190753755202),(533,1144039658134380649),(536,37783396429939893804277812),(537,120406322233476),(538,136901815214132),(541,2515281262251981731508037960089628),(542,114860939934234693262360653),(546,703177750449056501326776868884),(547,487302462271852093208375145450702344044550),(552,574473095154568256077478568134),(554,7564052382712339865754),(555,1135037413527888044),(558,14428651544),(559,1139547059529613432),(563,1720444885033148487),(567,129661352860747545828704270),(571,945885326617274931470811078664),(575,959372834509135924),(581,32945590051500394952376348),(584,4686035998008135917599),(586,831925025839625061987854589985),(592,9150598488138068492316),(593,9335115464621499588753),(594,139102986289204),(597,3579082729299630088217),(608,9039904513996642435272),(613,140202833797292),(617,117110941655092),(621,1720444885033271343),(628,1044947826982265005),(631,990910679573102740),(633,9150598491986426708088),(635,188022797295635),(638,5771608088),(648,12986944728737727979552),(655,1072120154468925087420699058196),(658,210562785665094),(662,38388006945224996063715360),(666,1026935627428962436),(668,125907840344240),(671,954848891298914397),(672,9371959417022582866041),(677,436899197472735261),(685,12986944719391476154397),(691,2150173130585465956269840052797468),(699,4095636594410358423596),(706,436896997912944672),(709,8560302678328850587780),(712,13490069641),(715,1121523865598214217),(717,38387453493361539474243616),(733,2555846082063747991168796903096350),(741,9187455935386055524416),(744,9408942983210132496584),(747,9150598488138068787264),(764,37782510954693659789369373),(768,527425932572828993108897931316),(770,9150553404306864480351),(773,1868003),(776,1098981675117879348),(781,1139538264174731440),(785,12751790132),(788,1062977070777794724),(791,1139531116745236680),(797,4612122917624860950560),(798,13208620918393862373446),(804,4686022487209253806111),(809,12986944724889437282336),(812,1450129),(815,37783433354946641343717405),(816,1908965),(817,4686017986908497043529),(818,9372008966514961432752),(819,881501563393400308432514744324),(820,14093884496543895789647),(833,1135037413527748780),(843,139654017433774),(844,17114554527),(847,126035202730826948493983789),(848,38387896215219308503482400),(849,15938549880221713530900),(851,37782068079683264107937804),(861,37782326446705681499455508),(865,1927607717301207090),(871,16712114228),(878,16980549684),(880,16443416628),(883,16443547700),(885,134698496884788),(886,134153036398644),(892,140202430939295),(905,139098758094900),(908,103915527053364),(920,1540284404713701407),(932,136904768684084),(933,1751936540138848260),(934,103363288014900),(935,14647043593583743614985),(936,1720466325644230707),(937,1751958533056086060),(938,117658348593286),(939,1098976177224319028),(940,623995531359238160629116338228),(941,1878051627853185044),(942,2040052),(943,2040021),(944,3547445),(947,125907840344228),(948,9408956494009484279928),(949,139100905914420),(955,3547417),(956,1135011021691519029),(958,3416349),(959,3547421),(960,3547423),(962,3252517),(964,77077581316609641717039261),(966,139649050722388),(967,32038858743756181790359570),(968,134698496589876),(969,1139527816666407069),(970,139101174136884),(973,14352044320389790793794),(974,15237506058024617959494),(975,886464203882927368394676707396),(976,139101174267956),(977,14020088513049668321325),(978,14942340130748496445506),(979,124826092304153396034289690),(980,3416373),(981,9298230997419579277484),(982,309517654397566402960363356180),(986,3350841),(987,126035018123768025208995866),(990,959364588843016244),(994,3547457),(995,14094852773213029195807),(1000,3318097),(1003,37783396429937145025208372),(1004,3481929),(1005,3514697),(1006,139102516387892),(1007,2040024),(1008,14610298737421724516418),(1013,1008859098793811989),(1018,3449173),(1026,3514711),(1038,3514721),(1042,125352446599192),(1043,3449189),(1044,3481957),(1047,3383655),(1049,3449191),(1050,3481959),(1052,1098981673708707892),(1053,139098758209588),(1054,136348301197342),(1060,972894623742074901),(1061,1860053722890649650),(1064,990910679572701236),(1067,25569468520),(1072,544992186069606473),(1075,15385147558010427047996),(1076,9335065928324669931654),(1080,88556251396616849887117316),(1092,140200685658164),(1100,12618144960200965808201),(1106,4686036011203483730014),(1107,1031441424602669108),(1111,1117012568181407864),(1119,12987070831177568067609),(1124,37783396429933295929032733),(1125,9150598476589773553692),(1128,8449622214435878797445),(1141,314474552489441279634735104029),(1146,124830741054816000081059905),(1160,136350113235064),(1168,5829873742162616893465),(1173,188022595969055),(1175,2251609936497299083896645445173292),(1180,563003285842878496),(1181,9335043411976606220476),(1182,9335016377178527531072),(1197,14905541226988472623148),(1202,109959283810328),(1217,9371972920119111884869),(1224,586853704731496090487578239174),(1230,1116972980930379896),(1240,2072825),(1283,1908937),(1287,124826276812127629019258942),(1289,1720444885033271358),(1290,188022797295701),(1291,127555160875089),(1292,38386973864499874327928857),(1293,38388006841633956350369812),(1294,3416421),(1296,3383639),(1298,3416445),(1300,37783433354953239219109920),(1301,37783433323428041827393568),(1304,188022797295667),(1306,3383679),(1320,9150310206077084893214),(1321,1148523470914060318),(1325,3137889),(1328,954868682239672345),(1332,3416405),(1333,13355860100),(1336,1720444885033402462),(1338,14093884498193632993367),(1342,1139516815106646040),(1343,57126431012789236640964640),(1344,139101174227089),(1348,74957828449063699302916116),(1350,139104060145843),(1351,139104663568468),(1353,262470492037476332793191841836),(1355,1103491867922202676),(1365,141574580437472461531079393268395602608153),(1367,106114684526737),(1368,107598382910851810972835861),(1374,17114325164),(1375,29319845709414273399390228),(1376,3514709),(1393,13208364209366677250121),(1397,14020097521897922011165),(1402,86867928686625),(1404,3449175),(1405,4686022481711024578591),(1410,1720480069539831902),(1412,38388006895683748747452445),(1413,37783433305411993916112928),(1414,37783433305410893599178784),(1418,12581147876616525348872),(1427,1711437685778513980),(1429,8412616123095850721344),(1432,136904768676053),(1433,12953313437),(1442,1071984268623085677),(1446,4685909891720541544477),(1448,1711498158918287452),(1463,267426484283635815526437519368),(1464,9335169515514951745656),(1469,864776896871931929),(1470,1139538264443338916),(1471,2793753),(1476,27808430166941764950327304),(1478,3800443658184346378260),(1479,1126004373065261210),(1482,3579091736498750930976),(1483,188024743452742),(1485,1126034062429560979),(1487,4686035998005518393373),(1495,12618144960200697258015),(1497,1062977070509400240),(1498,12544222866020157857817),(1501,116558702747780),(1502,1148555358497333441),(1503,136905574064343),(1506,2150128559605231334346751075393563),(1507,27808430103891370167140360),(1509,16711950549),(1510,1013430876934512785),(1511,16443228326),(1512,3121509),(1516,136353871331448),(1518,423388948346871828),(1521,106115557081245),(1524,841868142865338988141386137620),(1530,257515709381291294091886362632),(1533,314470321470415540720478142508),(1543,117655865049153),(1546,8781442908838572581009),(1549,4612231011163079073852),(1550,4686036011203080978492),(1556,1013431976714756297),(1557,1139544860908699805),(1560,140200686010534),(1561,4686036011203080994878),(1570,9408884438062700298397),(1572,38388006873161902521286687),(1576,16040476847),(1579,13208364209916567396390),(1584,314474552120375782775898505247),(1590,4686035992509906690079),(1595,12953575596),(1597,139101174472878),(1601,1117002666804584549),(1603,16711950537),(1604,14093884498192089227295),(1606,1148539962448511135),(1609,1860056470931382303),(1613,16711868629),(1621,38388006895683750760792096),(1622,4685909893919564873760),(1623,136353871233054),(1625,12987079838376621506589),(1630,586815014419263926450411569160),(1636,37887298265750795507885342006801834129),(1638,1720444882952609823),(1640,118210385412126),(1642,3137817),(1644,12987070831176964505632),(1650,1711436584052023325),(1652,72241877984119475637133508),(1655,262470492148165809933201719312),(1659,1139538263033618577),(1665,13134568226422474448964),(1670,9003002018100078477460),(1673,108312969494662),(1674,99135754568056224505602065),(1675,38388007003775639711367199),(1684,981902929958609095),(1685,38388006895682650913603616),(1688,9150485859658302169097),(1692,1711471770773463132),(1698,140202632290476),(1701,76472970796824789261975684),(1702,556756452740108147897103624001679421251592),(1703,106114683756605),(1704,1117012568382709880),(1705,106115624206369),(1706,604183655912936430039030988932),(1708,57430543936511419664228425),(1711,9372080983420290474079),(1712,140201625632927),(1715,38388006895682649101434911),(1717,122408425186410819356295234),(1721,12987070831177568526368),(1731,106115489857681),(1732,140201625657503),(1734,1071986468787429552),(1740,106390084249006641368277023),(1746,38387896273767753061204000),(1747,140204712829133),(1752,1067478469435760772),(1754,15680200877151237996552),(1769,16711868617),(1770,1697910392141611040),(1771,16711852233),(1773,12986944728737324933137),(1778,38388006850642802590851092),(1784,139105000005852),(1786,16980123808),(1789,140200685994144),(1792,9408870925615087616175),(1795,1860043277261791305),(1805,1540287703248683081),(1806,36573843403010710727557149),(1807,1013431976714739913),(1809,37782510954696409709248544),(1822,604181237950603200797040853126),(1825,188022998655063),(1830,7563957791726800871560),(1832,1148545462221480112),(1833,129757943029936),(1839,206716307021897),(1843,8560302678878136598664),(1849,108209708009455645025157126),(1851,38388006954232195318456352),(1862,3800484194429417627686),(1864,589330793883514454853947883652),(1872,37783396443450691880722449),(1874,1144031963700273247),(1883,1585320401457225760),(1887,1121515609998917656),(1888,2040041),(1889,136904767930392),(1891,136347495440437),(1892,9371954918371362455710),(1894,262470492037476332790507159556),(1896,626471413061271037147977580700),(1898,1116978477548609557),(1900,1540300897388216351),(1913,1711437685778645052),(1924,119688268305299409180672066),(1928,140204511576257),(1933,869283245211238424),(1935,17114579116),(1952,12819202207),(1956,13134550211474074664996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720959 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc45fd8a1d06c1 0xe141a0811d05d2 0x10dc342801118ee 0x2f3c18240118c12) (w 0x1cf41d081f7068a 0x20bc51a861518ae 0x18243b8876f143a 0x19ac37f8011023a)) (q (w 0xf0c10a802b08b6 0x266c4fc864317b2 0x12a42cc8a0b0416 0x3840af831f13de) (w 0x171c48181890aa2 0x14345e68d3101f2 0x28244718563138a 0x151411d8977006e))) (q (q (w 0x88446083ef005a 0x46016823b12ee 0xb400885c50025 0x232a008c23b12ee) (w 0x12bc4e286070ac6 0x28242a2803b0a26 0x444d94013806e 0xb411d89770026)) (q (w 0x2dc2008c02d0486 0x8fc33086751ca6 0x128a009c6e50416 0xd46868b710e4e) (w 0x31ec0fd81750062 0x2f6403686e50416 0x31dc16d832c8057 0x2f64036802b070a)))) (q (q (q (w 0x12b4768402b8416 0x1a5c76484c10d62 0xdf4049867d02c6 0x27ba016cc7706b6) (w 0x5d433081d303de 0x2f640fd806d009e 0x14a4016838518f6 0xac4e289f91366)) (q (w 0x37d41058113038a 0x7ec63b82a68057 0x12c42c8819319ee 0xaa016c20b140e) (w 0x44c0e2802d0262 0x224060402b9bea 0xc60ad8183095a 0x1a4413a833d115d))) (q (q (w 0x35143a3870f0492 0x2f6403680311e22 0x4541af806f038a 0x2e7c5058dfb0512) (w 0x282410581131206 0x238c07089e30056 0x33ba015c0111182 0x19a4091843f0316)) (q (w 0x28d41a881470292 0x21944758b090efe 0x2bac37f85ab10de 0x77c5ec4031862a) (w 0x24c33e8155049e 0xcc46fa838518ee 0x28201ac02b0416 0x44c48181950b56))))) (q (q (q (q (w 0x282c44d8d310926 0x105a01dc9b306ce 0x44c48185ab051e 0x1aba037c3671416) (w 0x6c4342852b1aa2 0x28ac4fc86691b4a 0x82c4cd89ff13de 0x19ac6b38313060e)) (q (w 0x16ac00886ff1452 0x7345ec4089940e 0x28d4105803b0112 0xc0403780bf102e) (w 0x6541b38a0b1ace 0xafc00881131206 0x240c0ca80111ace 0xee1b38a0b0226))) (q (q (w 0xef421783e3040d 0x2822037c333003e 0x230401580350076 0xae46083f113c6) (w 0x1c6c25d83a30529 0x29a451284d909be 0x13cc0828606806b 0x704286814b01de)) (q (w 0x5ec047820c8077 0x96a044c6610dd2 0x2244f789f90c86 0x2f64286899b13fe) (w 0xec44d80810106 0x28d441789b30416 0x48c090814910ca 0x21bc3bf8189028e)))) (q (q (q (w 0x282418a86ff0e3e 0x4446080e1006e 0x88447182711206 0x98a01dc02b12ee) (w 0xd4412c809f0d16 0x1d4c3a5879b03ee 0xe8c33087830426 0x74c00e823703b6)) (q (w 0x60435d84df13de 0x48c08f803b138a 0x6240a381490242 0x28d43fa82711206) (w 0x21bc432886b0efe 0x266c4ff80110e3e 0x230407089b30416 0x1bfc11088e3062a))) (q (q (w 0xac4bb80371412 0x30c13a82b4803b 0x31dc124824b008e 0x7046c3838b06ba) (w 0x2dfc0c0403b8966 0x271418f89ef023a 0x17141af800b0346 0x34c40ce801d1416)) (q (w 0x238c070803b1136 0x230400889b30442 0x2e4bb820b0056 0x7c1068d131ccd) (w 0x43400eca070256 0x2c2898381008f 0x3b1c01589770416 0x186c69482648017)))))) (q (q (q (q (q (w 0x1142015c51301a2 0x63c14d405b80b6 0x19a452d80ca8113 0x1a2405d8a92811f) (w 0xc0c11286b91032 0x32b42f5859b0616 0x16ac119834d0c92 0x6540be40938336)) (q (w 0x24c22e409f8b56 0xe9c18980348127 0x336455f8b0d1032 0x2ee58a84de8143) (w 0x3064dd87eb0405 0xc4c344848d0471 0x26c44fd40c3860e 0x4a450b85e88197))) (q (q (w 0x1fdc53488291032 0x44c10180a51abe 0x2cc44f889c701d2 0x3b0410589b11d86) (w 0x2944d88978814b 0x29627c821b0196 0x44c10182f711fd 0x27a459889bf01d2)) (q (w 0x3b0445d89ad13fa 0x359c06187ac8197 0x16ac04f808f0142 0x23f437f80e9032a) (w 0x22e44c689f3137a 0x359c6a78caa811f 0x88a04fc1950b56 0x34544368881155e)))) (q (q (q (w 0xb0c10187d51582 0x27c47b80e9074e 0x354c2f5409f8e2a 0xb0c2d580231032) (w 0x190c04f8ebf1146 0x74c3ec82bc813f 0xe9c10181ef0fee 0x27c46289c901d2)) (q (w 0x2cc4089808f0c86 0x13e410587df00e6 0x2fc668408f9d82 0x2cc44b4803d1032) (w 0x22ac4bd896f0c86 0x1c54065808f12ce 0x2c18e8ec1014a 0x73c7a4403d8022))) (q (q (w 0x190c1d387f71052 0x276c4ee89bb0182 0x1f7c0398b310a2a 0x1bea047cec10416) (w 0xc7401e808f0b96 0x2c760801109f2 0x1bd43628bbc807b 0x2ea047cec10fbe)) (q (w 0x1ad4106848500b2 0x4a4443866b0cb2 0x74c3ec88291a2a 0x190c10181ef0fee) (w 0x3a418e896f1656 0x259c455897112d2 0x27e7608b31011e 0x25b4050c5d10de5))))) (q (q (q (q (w 0xf404f808f0b96 0x2c00884f91d82 0xce404988b2807b 0x22ec45888c5116e) (w 0x100c16f88ad117a 0x137c1608f48811f 0x2c9c43587f5104e 0xe9c4d888c3061a)) (q (w 0x22c43218c9b1166 0xb7c46288b91176 0xf40058011011e 0x24e16f803c811f) (w 0x3204fc5150141 0x434033806d0866 0x1ad434882410cfe 0x16642428f1f06ca))) (q (q (w 0x228c57a8d990be2 0x21f432c81130eba 0xc34433881902ba 0x22e41d389b11186) (w 0x22cc4588ec1063a 0x3b0404f40a19936 0x23c04980a1116e 0x374c0058011007a)) (q (w 0x67408e400b8016 0x54a008c89b1a62 0x28d44958a1309b6 0x226a01ec5ad1442) (w 0x26cc5ca84931502 0xdc4f1800b13aa 0x36246d388ae811f 0x68404785a31416)))) (q (q (q (w 0x278c29388e30c5e 0x2c4ea80370f26 0x3052047c9771182 0x6cc1c18be303f6) (w 0x226c34283450542 0x21e46ed8a711426 0x288440288e3102e 0x25dc2d18151016a)) (q (w 0x23c50486ff1182 0x2c4ea89f907aa 0x9c44f140939366 0x24e50589770126) (w 0x2042d082950e41 0x5247218151172e 0x1df45128a210c86 0x124c3b8876f17ea))) (q (q (w 0x266c44d8d310022 0x15744d989d507aa 0x6dc6fd409f8342 0x10dc005809f0542) (w 0x3846c48699115e 0x2f204fc3151182 0x2866c484f30952 0x278c04f8b3311c5)) (q (w 0x362434c88af0142 0xf540478a090126 0x26cc4bb89d513f2 0x1554544408f8016) (w 0x275400d88c101d2 0x294404840938016 0x27141ae8093013f 0x26cc0b28977011e))))))) (q (q (q (q (q (q (w 0xbe0d9802e811f 0x24e0fd801f0325 0x281c4bb8c7b1222 0x103c08480b68143) (w 0x13a41da8459191a 0xfb46a888af0d6a 0x34ac5058d890df2 0x28450487790aba)) (q (w 0x275404883850602 0x82c503835d0016 0x68447189770702 0x286460808f11c6) (w 0x42401780930255 0x82c503835d0142 0x24e04789770702 0x22bc35a85391321))) (q (q (w 0x362437c83ed1aa2 0x27544718b4d1416 0x28600589c506ba 0x37ec1c18d391415) (w 0x2b0443680a10366 0x148c00d85550352 0x82c1c08093138a 0x230400589d5140e)) (q (w 0x178c4bb835d011e 0x25dc0b2835d013e 0x1e941fa823c811f 0x16145ca854b13de) (w 0x27fc4cd80130ab6 0x121c766401387aa 0x17a4091811f087e 0xc542ae81470292)))) (q (q (q (w 0x17403080131412 0x27fc4cd80e1023a 0x1694460819512ee 0x2c4ea808f1206) (w 0x162413b8c2a8027 0xfe2030ca8f0662 0x124c08e85e91092 0x24e4d9889b1a62)) (q (w 0x19ac337819113dd 0x50c24283130e3a 0x2e5437f80a90d0a 0x37ec50581c714e2) (w 0x238c0308a090376 0x25dc4cd820b0026 0x240c2d288c1032a 0x2c4ea83d5011e))) (q (q (w 0x6a44e28093138a 0x1f6441a881710f2 0x1ddc3bf8a69144a 0x1ffc4018a21100a) (w 0x27e41ea8151100e 0x240c2d288c1032a 0x149c4d989d5011e 0x712009c00b0bc6)) (q (w 0x1846fa802d805a 0x2754504801b08be 0xd7c505406192ee 0xb1453a8301070a) (w 0xe4c35981d70d0a 0x27fc2f78eb7090a 0x27542d2800b13aa 0x3adc1c980e50016))))) (q (q (q (q (w 0x1cc4518892b09ee 0x1ea45108a351042 0x27fc3b8876f0eee 0x240c2d288c1032a) (w 0x27544fc820b140e 0x178c009806112ee 0x24e4f7800b011e 0x169446080b511c5)) (q (w 0x178c03089d51206 0x27e009800b011e 0x7d40dd82450531 0x16402f820d1136) (w 0xe4c00b80e5023a 0x13fc35c809f1456 0x27fc398892b09ee 0x240c2d288c1032a))) (q (q (w 0x27544fc820b140e 0x23c2f1806112ee 0x3c04989ef0016 0x22fc471405f8026) (w 0x275448185a51182 0x23c2f1801300c2 0xc4c3d140938016 0x1bfc53a80a917f6)) (q (w 0x27c6228a0a813f 0x21e404989391d6e 0x28844028a25102e 0x3c4f7805f0ffe) (w 0x169446081951336 0x27e41058a071206 0x4c030897713aa 0x17e005808f0bc6)))) (q (q (q (w 0x17c4e280e901d5 0x169446085e300c2 0x2c4ea808f1206 0x18f461840138026) (w 0x3c443a386d10d0a 0x282c35e859906be 0x20bc5d78e1b02a2 0x384008876f1442)) (q (w 0xf54110803b11c6 0x2754047890313f2 0x4c4f188c10016 0x464bb820b1366) (w 0x1cf202fc4b90cbd 0x1641a2811d19aa 0x1a0c1a98241070a 0x3c28c8ce9076a))) (q (q (w 0x1bfc2da805f138a 0x2c4ea80371412 0x1acc3428bb30cd6 0x82c00884af140e) (w 0x884471818901c2 0x240c00989e312ee 0x103a030c8c1011e 0x92c2298d450bea)) (q (w 0x37ec14483ed115e 0x18450583c71ca2 0x281c10583811766 0x4425789770016) (w 0x230416f801313c6 0x6941208bb28023 0x117a009cf1f140e 0x9ac4b640618af6)))))) (q (q (q (q (q (w 0x24e4d889d6811f 0x286084810f0255 0x29600f81eb0255 0x4205ac0df07f5) (w 0x2de00589b90ebe 0x158c0318a170175 0xe9c321831505fa 0xec4e688d71122)) (q (w 0xfbc290831d0442 0x25ac03987df0416 0x13440058093139e 0x4476080b701d2) (w 0x2c2cb40b785be 0x25a205ec0111d82 0x2f403989671bae 0xc7402140bd8022))) (q (q (w 0x2c3ef8c870a36 0x2dba05ec0bd0022 0x18241d3864300c6 0x237446d887f07aa) (w 0x1b2c332866b00be 0x88418e803b0dea 0x6c76087330dfe 0x1f7c290820b016e)) (q (w 0x1cc1f7800b09a2 0x17d46fd405f8022 0x32f2060c20b1e22 0xf54304864300c6) (w 0x27cc4c1889f0cca 0x1b1436580c113fa 0x17c18e803b0dea 0x1f7c10583ef0a42)))) (q (q (q (w 0x44760800b00e6 0x1d1202fc0b709a2 0x28542cc85a514a6 0x25ec510875d0d8a) (w 0x25b426c82d50fe2 0x12e400d801904d2 0x2f402f80b701d2 0x37c6da40c18022)) (q (w 0x190c3f887f707aa 0x2cac5f489670c12 0x30418e8c8712de 0x4402f896312e2) (w 0x2dc05e80e90972 0x37c43668b7c80bf 0xfb41dc8412816f 0x3584004801f001a))) (q (q (w 0x1a641b880a10556 0xb7c02f40bd9d82 0x641c6824c80bf 0x44760827e8033) (w 0x22e2060c3ef0016 0x22c2061c8b1001e 0x4402f80cb9bae 0x30602f88b30182)) (q (w 0x4402f8bcb116d 0x30602f88b30182 0x22e2068c31d0021 0x30445d80d1000e) (w 0x346005805f116a 0xaec3fa83a104f5 0x2c9c1e7815710d6 0x22dc2aa815905b2))))) (q (q (q (q (w 0x1cc455830d1162 0x30400d801101a2 0x321c005805f116a 0x34402f88b1118a) (w 0x12542f340e18022 0x2f40bf40e58bd6 0x22c425c88b70aaa 0x6c06880731156)) (q (w 0x2c02f88b50182 0x22c4643801101c2 0x2e02f801101a2 0x17e45d801185c6) (w 0x2182057c0af0015 0x2f61ea800b04c2 0x25aa060c2e10015 0xe344e340d1806e))) (q (q (w 0x3a60fd82dc81c3 0x37a068c0d113ad 0x21c4eb40df8d7a 0x21c4b540eb941a) (w 0x21c4f340ef92f6 0x19841c740f99396 0x14342bd8246820b 0x35ac28887a4824f)) (q (w 0x4c60d3855b1966 0x2a44508251019d 0xe14451833118f6 0x2074011811314fa) (w 0x22dc429885d146a 0x22b4461832f0de2 0x231402f8645117a 0x82c00588b5010e)))) (q (q (q (w 0x3b2067c0111156 0xd44538809b0286 0x228c0548d170b56 0x22b457588a10226) (w 0x22ac04388c5117a 0x28d442a8a250022 0x1bc442e881d10a6 0x26e005805f0c8a)) (q (w 0xe2400686971b19 0x14340f185450cd6 0x22cc3bc8c1d1de6 0x22841008385062a) (w 0x289404d88b70442 0x17c32286f110aa 0x82c0058087118a 0x22ac01181150e2a))) (q (q (w 0x4445a80cf0022 0x15a006c00b05c2 0x2dc3568c7b0d2a 0x198433a810505fe) (w 0x440e981d51172 0x36471e40578416 0x1b42a282c502ea 0x7140fd85eb0ea2)) (q (w 0xc041988c7b0b56 0xe1422e810d0256 0x44c048811514fa 0x130c37280570046) (w 0x2bc3b08a35103a 0x22dc42f885310ba 0xfbc461832f0de2 0x21c462805f0c8a)))))))) (q (q (q (q (q (q (q (w 0x82c006800b116a 0xd8a02bc0111156 0x215c779409b8c12 0x83401486290cd6) (w 0x26c45c866102f6 0xc4c08a810d0256 0x22ac10580570dfe 0x21c462805f0c8a)) (q (w 0x34008800b116a 0x242006c00b05c2 0x8c0f885b51e36 0x3437888531c0e) (w 0x22ac005805f0c8a 0x8c05e40298022 0x1bc44298029118a 0x2c02f8645001a))) (q (q (w 0x2c17080111156 0x276c01b89f0801b 0x15e06889ca8053 0x15c043803713cd) (w 0x4044b4405f81d6 0x34c04a80e08123 0x3ba02bc06900ae 0x7ec027405f80be)) (q (w 0xd74084802f014a 0x1a600089c8805f 0x26e4e580cd12d5 0x340a054c3ad12cd) (w 0x1aca057c0b30cda 0xeb402a40b38416 0x2de008800d0016 0x1824018866b1561)))) (q (q (q (w 0x1a1445d88250d5e 0x121451a882714e2 0x2240c7886510d6 0x22f44568aeb0aba) (w 0x304455820b140e 0x22dc08988a30b56 0x2c04388c5016e 0x34458800f0186)) (q (w 0x4540c640318022 0x143c01888a100de 0xc6008800d1162 0x228403e802110f9) (w 0xaa45858b9f0332 0x44c45185ab0062 0x22c450380c11156 0x231437f8715001a))) (q (q (w 0x2dc45b800b010e 0xe040c640218022 0x34458850f00de 0x228418688ab116a) (w 0x13f2018c011062a 0x7340c6406f8022 0x1bc0b38381104a 0x22ac10580311166)) (q (w 0x2dc45b8021061a 0x231400688b1115a 0x4400588b5010e 0x30408088aa8043) (w 0x230c006800b010e 0x8600888b50042 0xa72018c0230705 0x121445086b50cd6))))) (q (q (q (q (w 0x1be144826f0f12 0x1112043c01b018d 0x2dc45b40898aca 0x84400540b78022) (w 0x22ec0f68864817b 0x61c01883010e3e 0xb6425c85a30dfe 0x445982a9118a)) (q (w 0x2dc38a80bd001e 0xe94105800d1162 0x2c0088021010e 0x27c01788a28063) (w 0x307421e88a10a92 0x22b42d186ff15d6 0xe9410588b1140e 0xc45980c3010e))) (q (q (w 0x28d442a8a25001a 0x1bc442e881d10a6 0x8400580b70062 0x37ea017c0111176) (w 0xe941058a0700de 0xc459800f010e 0x289400680111162 0x1bc442e881d10aa)) (q (w 0x8400580b70062 0x212c25f825a801f 0xbc21e82b9060e 0x3c46285a30dfe) (w 0x207445d860906c2 0x2874512882f146a 0x2154429885d0186 0xc400186f11166)))) (q (q (q (w 0x21c45e88ad001a 0x8400580b70022 0x362a28dd48017 0x1f6c4298a3508ed) (w 0x22645fd400f90ba 0x764376401195c6 0x1b9c09d8979009a 0x3d409540218016)) (q (w 0xab408a8075114e 0x5b41ac402f8016 0x2c0a782ad009a 0x24f402687a08063) (w 0x8404a802f181e 0x2672010c00b09a2 0xc8c07a82830096 0x1d433088a70ed6))) (q (q (w 0x2c02682ad029e 0xd6403c80dc8097 0x134156814f00ea 0x2822037c00b045e) (w 0x1bc010c0210096 0xa2a010c02102d2 0xa444298a3508ce 0x46407d85450a92)) (q (w 0x6d453a843d1142 0x1bfc2d1828100d6 0x28d442a8a25117a 0x2c42e881d10a6) (w 0x1ae15880f28097 0x1aa037c00b08fd 0x1e4018406b8016 0x2c03a88b10266)))))) (q (q (q (q (q (w 0x15247038290813f 0x10f42f58653036a 0x215451285a314ea 0x217440e8853146a) (w 0x111c38e40b78dfe 0x2e5c35e8c1b08d6 0xf5408d80390f3a 0x2594180813310c2)) (q (w 0x20bc0a780751176 0x21544298a251442 0x27c1f788ad0042 0x86005802f116a) (w 0xfbc01089650de1 0x12410b4021813e 0x43c477409f80f2 0x12409f8174817b))) (q (q (w 0x53c02680990183 0x4d2061c00b00f2 0x2f40c4811b01be 0x25ac4b3897112c6) (w 0x214c3bb80c3119a 0x1e401886f110be 0x1d445380fb0256 0x1ac17282ad005e)) (q (w 0x2c3738021009a 0xbe04f812a8043 0x1ac010863f05ae 0x8600586e7009a) (w 0x1ac4ce8661013d 0xab445386e7009a 0xba010c00b0042 0x229c373804d00d6)))) (q (q (q (w 0x84117800b055a 0x157419483788043 0x3fa017c00b0a7e 0x2c5348a2516a2) (w 0xd2c3c786c28063 0x36c15b830f0c66 0x34ac0ac8cab1cee 0x6b437f85a3035e)) (q (w 0xa5a05ec00b0972 0x6c04940c38016 0x31e00582cc8127 0x7a2066c00b05a1) (w 0x2c16740cf8016 0x36e005832681a3 0x3ea06ec00b0595 0x2c07a40df8016))) (q (q (w 0x3b600580fc81d7 0x1b3a079c00b05cd 0x2c36e40f58016 0x3f600586e081f7) (w 0xaba07fc00b0559 0x2c19041018016 0x2c600580b0820b 0x2a5a084c00b0dd5)) (q (w 0x2c37641198016 0x4de00587128237 0x10d209dc00b0e31 0x2c04c413f8016) (w 0x52e005874c8133 0x1d620a6c00b0ead 0x2c3b541538016 0x55e005823482ab))))) (q (q (q (q (w 0x1e520acc00b0f21 0x2c3d0415b8016 0x40e005810282bb 0x188a0afc00b0f79) (w 0x2c30841638016 0x586005816082cb 0x1f720b3c00b0fad 0x2c21841698016)) (q (w 0x5ee005827c82db 0x20ea0bec00b1071 0x2c056417f8016 0x60e00584a4815b) (w 0x21420c5c00b0631 0x2c300418f8016 0x61600581848323 0x122a0c9c00b1111))) (q (q (w 0x2c33341998016 0xfe005803e8337 0x2322099c00b0265 0x2c3a4419d8016) (w 0x35e00580d68347 0x65a002c00b0009 0x2c02841978016 0x69600584d280a3)) (q (w 0xca2078c00b01e1 0x2c07b41a78016 0x4d6005813481ef 0x1c2026c00b0099) (w 0x2c0a240718016 0x1160058044828b 0x872013c00b004d 0x2c0a741a98016)))) (q (q (q (w 0x1d60058074829f 0x772053c00b014d 0x2c1cc41b18016 0x6d6005836a8367) (w 0xc2005c00b03b1 0xc637f8a251a72 0x8b20dbc0f70255 0x12bc1ca82871c02)) (q (w 0x1b603680848373 0x2822042c1a701a1 0x48c3db41bb8456 0x1c142d8854f0976) (w 0x71612189c4837f 0x278a034c0691389 0x44ec40f981f2 0x34c4f341c793aa))) (q (q (w 0x446241cb8002 0x3bc4bb41cd9182 0x73e000854081df 0x5540fd866106b1) (w 0x13407f88c303a7 0x74c50441d5829e 0xc740a7804d01fe 0x23020eac1d505ca)) (q (w 0x7661bb81d780aa 0x7c46841db863a 0xc744e241dd8b16 0x77e0ed802105ca) (w 0x32ba0f1c2e503b5 0x87a0f4c9e30922 0x47c1bd81350e9e 0x7a42dd816b0242))))))) (q (q (q (q (q (q (w 0x118421f85330fc2 0x1dfc1598d73028e 0x1a8c3e187711032 0x238c2aa82050d4e) (w 0x364180899b13c6 0x77c0ed802700ea 0x13e40fc81e303aa 0x19841ac81fb0276)) (q (w 0x30c0a780ff009a 0x20444d41218cc2 0x240c1a1834d011a 0x8b4174811317b2) (w 0x137c1d080890432 0x21ac43a877f0fea 0x2c9c01886a70d46 0x9c03a80d90602))) (q (q (w 0x238c2b189f91336 0x19841ac81fb0276 0xc60a780ff009a 0x6c40dc84b30739) (w 0x282c2658227072a 0x48420186610062 0x77c0ea8075022a 0x19ac0d9403183c6)) (q (w 0x21b405087230066 0xcac2558ac11206 0x27544f184b90aaa 0x1d406c814f0602) (w 0xc40f181d5063a 0x4aa019c1db03be 0x1d407f816101e2 0x1da438887448113)))) (q (q (q (w 0x12bc3b381b904e6 0x236330814f009a 0x282c0468b8d1365 0x22425085631436) (w 0x27e425c8661013e 0x364026802113aa 0xc401981d500ea 0xc618e81df03c6)) (q (w 0x82c04c81fb0425 0x844b486610067 0x236018814f009a 0x3fc00581d312f1) (w 0x486018814f009a 0xc040778d6719a1 0x484466856309f2 0x2244b68b7b011a))) (q (q (w 0x4540a7800b1156 0x772077c31d0062 0xa9420384af0a26 0x1984077840312ee) (w 0x2c04488ab119a 0xc40a78301022a 0x12077c121011a 0x22ec46081cd0cc6)) (q (w 0x8445a88ab116e 0x40d7897a8243 0x84090897716f6 0x224046807501b2) (w 0x25b4077896b013e 0x1340a786610066 0x175a03ac31d0062 0x84330831d0066))))) (q (q (q (q (w 0x3bc018814f009a 0xd34657402180ea 0x3b5450d88e28063 0x6140b2812a8067) (w 0x3b4095404d81fa 0x114066407581d6 0x23607e80ed0113 0x3fc09689c517b2)) (q (w 0x3ae60789d4813f 0x2340c6409f813e 0x25ac077c0ff022a 0x25aa04fc09f12d2) (w 0x4dc09540eb81d6 0x97c0cc412182fe 0x359c73b852d1956 0xa4c4bc81950b56))) (q (q (w 0x4f4089812111de 0x4d608a896d09a2 0xa1401081411c39 0x22ac09a8b7b119a) (w 0x4d604f812d12da 0xd342d585551955 0x44c09089031412 0x286209bc115004e)) (q (w 0x4dc47180310c0a 0x4d44bb89e31182 0xfaa018c0eb013e 0x11406e409f8162) (w 0xa7a09ac12b01d7 0x13209bc1eb03fa 0x13607f81150016 0x3b4075414f9166)))) (q (q (q (w 0x13401840eb8256 0x5940908bba81db 0x2c407f811502b6 0x56407689c702b7) (w 0x61409a40ed8062 0x454022818c826b 0x5ae323800482c3 0x4540b0802f007e)) (q (w 0x844e089bd0b56 0x53c076804d0386 0x37c042402f8062 0x614075403f81fa) (w 0xbc02689ba810b 0x184c3ad402f8062 0x3ae2f58a291032 0x20618b80810d4d))) (q (q (w 0x6a433e8a8d018d 0x2c407d809f06ae 0x5740bc88c2818f 0x22b408981611146) (w 0x3c40db40ed8042 0x4540b080dd01e3 0x5b4482414f834e 0x8e20bcc02111fa)) (q (w 0x1c7c1a883a3062e 0x2ed467286ff0e36 0x27c45348a251432 0x2fc092881911b6) (w 0x4440bc81950b56 0x3b42688005029e 0x3ec0ad40bf8042 0xbc08984d1017e)))))) (q (q (q (q (q (w 0x67400240bf8062 0x3744f280f111b2 0x454005816102ba 0xbc01880bf13b6) (w 0xc04029402f8042 0x4e460e88911d4a 0x1410586471d42 0x22d44e889cd0e66)) (q (w 0x27a029c0210aba 0x275c053c0a718ee 0x14e0d288d700a6 0x273412e816d0009) (w 0xc44e580531372 0xc40538021005e 0x40409b822c805f 0x69c01f81350352))) (q (q (w 0x27e2029c0df00de 0x20bc51a830904b6 0x19bc07588e3037e 0x3c440c88171ace) (w 0x35cc2aa852d01b2 0x2c4e280dd1456 0x1340b081950b56 0x27fc4cd8caf022a)) (q (w 0x28244f786ff1182 0xbc4ea802113c6 0x190c1bf40a78062 0x3ec026815a817f) (w 0xbc01880a713aa 0x28c7268cc8805f 0x58c07880d08063 0x1a8458583450602)))) (q (q (q (w 0x28e07f86ff01ea 0xbc053cec10185 0x21e04388c0805f 0x1f4407240c3805e) (w 0x10f44ad81430022 0x1a7c510882f103a 0xd1c32e8687144a 0x229442a885310ba)) (q (w 0x190430486f11866 0x22b445c86ff0b46 0x844f440118042 0x2de05b8e5e81cb) (w 0x230445580111175 0x42a008c02f0186 0x6c53084f9012a 0x1e40aa80848187))) (q (q (w 0x102c27a40eb83f6 0x29403a84c7031e 0x60c141804f03d6 0xe473940ed940e) (w 0x200c08b878b106a 0x40c1ea86430262 0x3b429389b302a2 0x244440b85eb0a8a)) (q (w 0x266c2d1860911ea 0x25dc0d689ef13fe 0x5a447180ff011a 0xbc27c845f01d6) (w 0x30c50489f90042 0xbc008801b02b2 0x53414187aa8187 0x233434280df02be))))) (q (q (q (q (w 0x259c09c88a5140e 0x1c542d186630c82 0x3f44b9896f01fe 0x3ae01789710042) (w 0xb9407581410669 0x30c017801109f2 0x31443d540eb8042 0x3f40a68715140e)) (q (w 0x406010828301fe 0x13bc6d88535058d 0x34ac2a281010a4e 0x57c06882830602) (w 0x13e407e808d01be 0x40601080ff005e 0x27142aa80bd13f1 0x6b413388e30202))) (q (q (w 0x1bfc07589ff12ee 0xbc2d180110186 0x2f67608ec28023 0x12fc3828afb00e1) (w 0x4f40af843b06da 0x19c027407181fe 0x1c40a9807500f2 0x283c32c88170bd6)) (q (w 0x2aac1a28253090e 0x18244da86431ab2 0x27ec0d680ff1bae 0x25e44f88a03133e) (w 0x13e404980f50b46 0xbc4d880211d82 0x972033c011017a 0xbc27c80671362)))) (q (q (q (w 0xb2458240678022 0x32c07f81a31ab2 0x842d188b91176 0x19ac74840719d82) (w 0x12419f82ed0322 0xb74027834506da 0xc0469581fb18a2 0x2340af80d10506)) (q (w 0x3fc01085a301be 0x375c0d68ec101ea 0x26ac1ea85f88127 0x2f601089e911b6) (w 0x21dc01c88331ce5 0x1e9450980750f16 0x182431d834502a6 0x190c1ea8d590156))) (q (q (w 0x233c46988dd11be 0x3fc05e8a2b04ce 0x168c0d68dd70126 0x1c437f871501ea) (w 0xd142928a128073 0x375c4b383d51ab2 0xe44b7897101fe 0x44010802f0b46)) (q (w 0x28c450403980ce 0x168c37f8267004e 0x1c645588b30aaa 0xcfc1438c511689) (w 0x3fc18081050276 0xbec0e484548127 0x104c02783cd0cb2 0x29ac0b18079021e))))))))) (q (q (q (q (q (q (q (w 0x5f40d48197014a 0x24c09f811b01a2 0x21e440e85ef090a 0x3d401785a31426) (w 0x8446a80ff1d82 0x7ec09d80d0809f 0xd140b182dd01e2 0x3fc07a88d5009e)) (q (w 0x99c0d681d10086 0x1c437f85a309f2 0xc2021c021005e 0x221c32c84b10b22) (w 0x23bc0c38b7b0356 0x68c10481d10a42 0x3b04038804312d2 0xe4010802f09f2))) (q (q (w 0x25e2008c01100ce 0x2822018c977012a 0x31c016403981ae 0x13e402980391bea) (w 0x24ea016c011005e 0xd1403f85451a96 0x238c004809f0342 0x2c404a8169010a)) (q (w 0x8404384f90072 0x4427c802d0a4e 0xc5c497402d805e 0x32ac6d2826d05d6) (w 0x15742a58e231456 0x10e37f85a30342 0x397a027c6d71aa9 0x1433186470096)))) (q (q (q (w 0xddc45688c11172 0x12025c02101fa 0x29fc042406787de 0x238c1c081a10aba) (w 0x14e025805300ce 0x37c01f8045009d 0xfe01080fd00de 0x8446d88cf016d)) (q (w 0x15dc2338730809f 0xc5c5108a3511fe 0x369440b825f05d6 0x157445f8cab1a56) (w 0x198c37f85a3009e 0x13e0088005005e 0x43c02781951241 0x13e07f808d0256))) (q (q (w 0x27fc4f7804311c5 0x40c01f804f1336 0x13e402580530a4e 0x84016802f0022) (w 0x397c0c3800c805b 0x26f40488df500a2 0x1ccc00d825d138a 0x441bb85a309f2)) (q (w 0x36010802d005e 0x22e4459816b0005 0x7fa01fc0211182 0x5b44df40438342) (w 0x12e002866301ca 0x2ccc4718ed50085 0x12c4e282091206 0x168c016800d007e))))) (q (q (q (q (w 0x360538011005e 0x844f780c913e1 0xb6006808e8023 0x43c47d8baf13b9) (w 0x34017808d0256 0x214c0818a2101fe 0x141f78e5f0a4e 0x276c01784f913c6)) (q (w 0x29c010802d001a 0x34017816f007f 0x1c03940438042 0x10c4f189dd005a) (w 0xfc4dd89db005e 0x30a2006c021001a 0x144c2578a0700b6 0x2b2016c021024e))) (q (q (w 0xb414385c3002a 0x4b44b740158056 0x8400685e30052 0xa45df89ee8053) (w 0x27c407d800d139a 0x79c00840298042 0x344f8802909f2 0x90c4f740118042)) (q (w 0xae01088b88053 0x20401a402d85ca 0x1344de856301c6 0x225442a8063001e) (w 0x61c0e088db0de2 0xeb40bd82210c8a 0x1bfc4c6802d12de 0x344e6802b0022)))) (q (q (q (w 0xa401089e90042 0x3e010800d139a 0x4607f808d0141 0xac17281b512dd) (w 0x3406989bd01fa 0x27ba007c021001e 0x3e010800f014e 0x4a2014c641015d)) (q (w 0x2ca015c71b17a2 0x11a016c4af140e 0x632017c513022a 0x3ec07f811502ca) (w 0x11408280dc806b 0x3c400e812b050e 0x62c466403f821a 0x3bc4b4404392d2))) (q (q (w 0x5410589788097 0xfa00aca07005e 0xbe0068513022a 0x1a5a01fc07510d1) (w 0x1ec005802d04ee 0xb60068733140e 0x482027c22103ad 0xb940dd8051822a)) (q (w 0x14c028897880a7 0x13e11085e3009e 0x1fd41fd879f01cd 0x19b443587d51062) (w 0xe9c015871f10ce 0x3534178402b8c12 0x66c4158a1d0fb6 0xe9c78484230f0a)))))) (q (q (q (q (q (w 0x1462af854d0c12 0xf4c509846f10f1 0x16dc244809d0d0e 0xc044fc802b00a2) (w 0x26cc06e889b1a62 0x5c02280f700da 0x25c1a68bd9005e 0x27fc4cd8903138a)) (q (w 0x13c37f818b025a 0xae006822103ae 0x1e140cd80170319 0x25cc304879f1e12) (w 0x1f6c4b8811512c6 0x21740b38a1d105e 0x259c595885510a6 0x25dc021802f0de2))) (q (q (w 0x4f4110804f0056 0xe12015c021001a 0x154011820b0016 0xe1c4b840239182) (w 0x83c59581810ac2 0x343998979002a 0x1bc442a8a6912c6 0x56010800f0096)) (q (w 0x339418b825b12e1 0x542b182a5020e 0x28940df882f146a 0x258c378885510a6) (w 0x3c47788cd0096 0x2fa00ac1f905ca 0xe9c0df81810ac2 0x24144e388e513f6)))) (q (q (q (w 0x2874534800f133e 0x1bc428f885e8087 0x6740bb887e8097 0x20bc3ed80430096) (w 0x2154429885d0eee 0x37437880d910be 0x2c01681870382 0xdc0bd804d02c2)) (q (w 0x340078015075a 0x3340128174802b 0xa0c0fd8bd9008a 0x6ec084803502aa) (w 0x144c023402581fe 0xdec0c082791366 0x21bc43587c50fea 0x271418885630e3e))) (q (q (w 0x6244bb80ef069a 0x9437f811511c6 0x1e9a021c00d0bc6 0x3143d281230976) (w 0x137c24784890fe2 0xe9c76a85630176 0x1ecc3da889b1a62 0x3cc0e08119038a)) (q (w 0x5ec0da804d005a 0x9437f804306ee 0x27fc4cd890311c6 0x178c0158023002a) (w 0x56089800d001e 0x8e4ea8c0f0135 0x29c00685e3002a 0x960108824802b))))) (q (q (q (q (w 0xb94054802d12e1 0x3c3208647004a 0x320a012c015001a 0xe9c5e3402b805e) (w 0x238c4e28ed50ac6 0x8340a58076805f 0x584005802d0076 0x240c08a80430416)) (q (w 0x44c015863f001a 0x5400780251182 0x269a012c00d0486 0x8c64389cf0c86) (w 0x3c2f18015004a 0xe40184015801a 0x13e42f180e100ae 0x136c18d402381a6))) (q (q (w 0x16d43e38503199a 0x1af434f4025802a 0x3b2012ced9004a 0xae0c1803f03fa) (w 0xc4406880df11c5 0x2442016c0fd0602 0x43c07880dd008a 0x24445e780888073)) (q (w 0xe4078813b03f6 0x244201cc0ff021e 0xe601c8f41019e 0x115c34183751c3d) (w 0x1ccc2578a070d6a 0x21201dc021001a 0x9c41c0803b01b6 0x3a01dc20b001a)))) (q (q (q (w 0xaa012c015004a 0x2442015c0fd00c2 0xcea01fc0ff011a 0x9e40c7801d014a) (w 0x240c6248c610a8a 0xac504802d007e 0x3fc27c8a070a32 0x540ec82e5004e)) (q (w 0x47c020401d801a 0x201c3c0817102e6 0xf540a88e8d0756 0x26cc4cd84f90c86) (w 0xd3464987d313f2 0x238c48182510b6a 0x1840b489110306 0x23401384f9001e))) (q (q (w 0x76400e82e501fe 0x159a015c015001a 0x140c33683d1178a 0x1e0457c871d04aa) (w 0x21dc25f88650462 0x312463081e110f6 0xd346448c6d1926 0x5400685e30b6a)) (q (w 0xb441e800f0dfe 0x744d9802b1412 0x76417289ff1336 0x9c07f84d1011a) (w 0x31b401c8902803b 0x271400d84b90066 0x5400e81d905ca 0xdc0dd401d814e))))))) (q (q (q (q (q (w 0x8e2f180230062 0x1a7c01e802917f5 0x214c1a78a1d144a 0x1bc44528c3310aa) (w 0x3c37f86090c82 0x542da897312c6 0x4600888ee8053 0x13e401d89710052)) (q (w 0xae00a8715003a 0x191c00880290049 0x214c51a8a2110aa 0x3401580a91cbe) (w 0x92008c00f003a 0x288442a8647175e 0x5472f8853146a 0x6d4008400f801e))) (q (q (w 0x6d44bb401181fa 0x5407e80230022 0x23da008c01d001a 0x3406983ad001e) (w 0x3b546f2400f802a 0x128400789c51206 0x175c12e822104e2 0x13e42f180110032)) (q (w 0x29c00e800d002a 0x3e0058084801b 0x46006812f1169 0x5609581571735) (w 0x7ec03c815f0266 0x3f403e88c505ba 0x6600680ff011a 0x1a4000842b0005)))) (q (q (q (w 0x182c1bb80110032 0x3a2008c00d0042 0x5200cc0ff06de 0x4200ac0fd00ea) (w 0x22c08d401185ca 0xb740248abd0352 0x2340af801500f2 0x5600c80ff01fa)) (q (w 0x2f6200ec1550069 0x4ec06e4023808a 0x2f640e3402581e2 0x182c0088a0b002a) (w 0xa6010800d06ee 0x206408e80b919b1 0x3e410286a70ee2 0xd0c0d8889b0996))) (q (q (w 0x3b54013801f140e 0x238c18881d900d2 0x282408a8023004a 0x182c00a81c7003a) (w 0x44505801906ee 0x7e010800d0052 0x20a40a388710335 0x1fec3fb805d0efe)) (q (w 0x190c1d38181005e 0xa400b801f1366 0x238c76a83110ac6 0x28240ec8023004a) (w 0x44c08a8903003a 0x18244cd8027038e 0x282c00a80690032 0x444f783770c16))))) (q (q (q (q (w 0x5d200ec021001a 0xda455e81a9050e 0x3fc03c81eb05ba 0x27bc00e80071366) (w 0x182c505801500d2 0x84006801106ee 0x2af45c7822c803f 0x940a280d50352)) (q (w 0x4ec00f87550256 0x282c05084f90032 0x7e006801d0022 0x2e242cc80590025) (w 0x238c76a856317ba 0x278c00389b3003e 0x9c05089030412 0x76425c801b13de))) (q (q (w 0x44505801500d2 0x3400e83770c16 0x20c03240078042 0x2e24280839307ba) (w 0x266c4ff81bd023e 0x51c3f88a210972 0x67c3fd877f0292 0x3b5400d88e30ac6)) (q (w 0x1c7c37e87448027 0x16640068a0b06e2 0xfbc009890317ba 0xc4476a8017004e) (w 0x2b04436801b0ac6 0x11401288e3033e 0x1a400c80070012 0x182c0088a0b002a)))) (q (q (q (w 0x340ec801d06ee 0xe9c05a40138042 0x4c4d9864307aa 0x67c3f887f70fb2) (w 0x24022802511c6 0x1a400e81d9000e 0x282c3048019002a 0x182c008899b13de)) (q (w 0x1e010800d06ee 0x29c003801113f1 0x26403c80c0800f 0x23408d806b0256) (w 0x25ec034878d01fa 0x2600680ff000e 0x5840ae816d1419 0x14323800303ca))) (q (q (w 0x1c4bd89f31416 0xe010800d0012 0x239c2b181670759 0x58400580dd01e2) (w 0x72c0e7805f022a 0x24268800313ce 0x1c4bd8a0b13e6 0x3a001c021001a)) (q (w 0x1a430580150326 0x1600680210006 0x44bb800b0511 0x1c001800509a2) (w 0x14e 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h75 h76 h81 h91 h115 h120 h123 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720959 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z979 91),Z4157,(R u91 Z979 91),(R u91 Z979 91)⟩,Z1848,(R Z2484 u128 128)⟩,⟨⟨Z261,Z3897,Z261,Z261⟩,(R (R Z1205 u20 20) u56 56),(R u101 Z2000 101),Z2797⟩,⟨⟨(R Z507 u76 76),Z3975,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1500,(R (R (R Z2194 u11 11) u44 44) u59 59),(R u57 Z3111 57)⟩,⟨⟨(R u75 Z763 75),Z4081,(R u75 Z763 75),(R u75 Z763 75)⟩,Z1646,Z2370,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1057 21),(R u37 Z1882 37),Z2580⟩,⟨⟨(R Z323 u5 5),(R Z3918 u76 76),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1228 120),Z2046,(R u120 Z2892 120)⟩,⟨⟨Z621,Z4006,Z621,Z621⟩,Z1532,(R Z2271 u76 76),(R Z3183 u58 58)⟩,⟨⟨Z790,Z4100,Z790,Z790⟩,Z1712,Z2387,Z3555⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1106 85),(R u37 Z1910 37),Z2649⟩,⟨⟨Z402,(R Z3937 u76 76),Z402,Z402⟩,(R u28 Z1302 28),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨Z681,(R Z4031 u20 20),Z681,Z681⟩,Z1551,(R u101 Z2317 101),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z823,Z4118,Z823,Z823⟩,Z1755,Z2412,Z3613⟩⟩,⟨⟨⟨Z156,Z3866,Z156,Z156⟩,(R u21 Z1145 21),(R u37 Z1960 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z471,Z3956,Z471,Z471⟩,(R u28 Z1407 28),Z2144,(R u121 Z2976 121)⟩,⟨⟨Z722,Z4049,Z722,Z722⟩,Z1587,Z2347,Z3339⟩,⟨⟨Z922,Z4136,Z922,Z922⟩,Z1791,Z2434,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,Z4165,Z1019,Z1019⟩,Z1858,(R u57 Z2490 57)⟩,⟨⟨Z286,Z3904,Z286,Z286⟩,Z1216,Z2018,Z2824⟩,⟨⟨(R u91 (R u75 Z550 75) 91),(R Z3981 u20 20),(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1510,(R u75 Z2214 75),(R u121 Z3132 121)⟩,⟨⟨Z778,Z4085,Z778,Z778⟩,(R Z1656 u128 128),Z2374,Z3503⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u101 Z1891 101),Z2590⟩,⟨⟨Z335,(R Z3923 u76 76),Z335,Z335⟩,(R u57 Z1254 57),(R u120 Z2051 120),(R u120 Z2901 120)⟩,⟨⟨Z647,(R Z4017 u20 20),Z647,Z647⟩,Z1538,(R Z2275 u76 76),(R Z3205 u128 128)⟩,⟨⟨Z794,Z4105,Z794,Z794⟩,Z1727,Z2391,Z3564⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3830,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1110 85),(R u37 Z1915 37),(R u120 Z2684 120)⟩,⟨⟨Z406,(R Z3943 u20 20),Z406,Z406⟩,Z1334,(R u121 Z2102 121),(R u121 Z2933 121)⟩,⟨⟨Z697,Z4036,Z697,Z697⟩,Z1561,Z2332,(R Z3263 u123 123)⟩,⟨⟨(R Z828 u76 76),Z4123,(R Z828 u76 76),(R Z828 u76 76)⟩,Z1760,Z2416,Z3632⟩⟩,⟨⟨⟨Z174,Z3875,Z174,Z174⟩,(R u85 Z1159 85),(R u37 Z1970 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z475,Z3961,Z475,Z475⟩,Z1447,Z2158,(R u121 Z2980 121)⟩,⟨⟨Z738,Z4068,Z738,Z738⟩,(R u91 Z1592 91),Z2353,Z3399⟩,⟨⟨Z926,(R Z4141 u115 115),Z926,Z926⟩,(R Z1814 u115 115),(R Z2457 u44 44),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3746,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1036 u92 92),Z1866,Z2548⟩,⟨⟨Z292,Z3908,Z292,Z292⟩,Z1220,Z2026,(R u120 Z2840 120)⟩,⟨⟨(R u75 Z556 75),Z3990,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1516,Z2252,(R u121 Z3144 121)⟩,⟨⟨Z782,(R Z4089 u115 115),Z782,Z782⟩,(R u37 (R u1 Z1666 1) 37),Z2378,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),(R u101 Z1896 101),Z2600⟩,⟨⟨(R Z352 u69 69),(R Z3928 u76 76),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1271 121),(R u120 Z2056 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z654,(R Z4022 u20 20),Z654,Z654⟩,Z1542,(R u37 Z2290 37),(R Z3210 u128 128)⟩,⟨⟨Z805,Z4109,Z805,Z805⟩,Z1734,Z2398,Z3582⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u101 Z1936 101),Z2689⟩,⟨⟨(R u65 Z437 65),Z3948,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1338 u92 92),Z2117,(R u121 Z2941 121)⟩,⟨⟨Z709,Z4040,Z709,Z709⟩,Z1573,Z2339,Z3322⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4127,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1770,Z2421,Z3645⟩⟩,⟨⟨⟨Z183,Z3880,Z183,Z183⟩,(R u85 Z1169 85),(R u101 Z1985 101),(R Z2776 u56 56)⟩,⟨⟨Z491,Z3967,Z491,Z491⟩,Z1470,Z2166,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z747 u11 11),(R Z4072 u115 115),(R Z747 u11 11),(R Z747 u11 11)⟩,(R u91 Z1598 91),Z2359,Z3433⟩,⟨⟨(R Z931 u81 81),Z4146,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1825,(R (R Z2461 u44 44) u64 64),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1040 u92 92),Z1870,(R Z2565 u58 58)⟩,⟨⟨Z305,Z3913,Z305,Z305⟩,(R u120 Z1224 120),Z2042,(R u120 Z2886 120)⟩,⟨⟨(R u28 Z577 28),Z3999,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1521,Z2260,Z3167⟩,⟨⟨Z786,Z4093,Z786,Z786⟩,(R u101 (R u65 Z1692 65) 101),Z2382,Z3525⟩⟩,⟨⟨⟨Z88,Z3792,Z88,Z88⟩,(R u21 Z1083 21),(R u37 Z1906 37),(R Z2616 u59 59)⟩,⟨⟨Z366,(R Z3932 u76 76),Z366,Z366⟩,(R u28 Z1289 28),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨(R Z666 u69 69),(R Z4026 u20 20),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1546,(R u101 Z2307 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z813,Z4114,Z813,Z813⟩,Z1751,Z2406,Z3598⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,(R u21 Z1133 21),(R u101 Z1941 101),Z2693⟩,⟨⟨Z459,Z3952,Z459,Z459⟩,(R u91 (R u75 Z1381 75) 91),(R (R Z2140 u44 44) u58 58),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z718,Z4044,Z718,Z718⟩,Z1583,Z2343,Z3328⟩,⟨⟨(R Z904 u20 20),Z4132,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1775,Z2427,Z3656⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3885,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1182,(R u101 Z1996 101),(R u120 Z2792 120)⟩,⟨⟨Z503,Z3971,Z503,Z503⟩,(R u85 Z1482 85),Z2170,(R (R Z3102 u92 92) u123 123)⟩,⟨⟨(R u75 Z756 75),Z4077,(R u75 Z756 75),(R u75 Z756 75)⟩,Z1609,Z2366,Z3446⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z4151 u115 115),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,(R Z1840 u44 44),Z2474,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z985 u81 81) u115 115),Z4158,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,Z1851,(R Z2485 u128 128)⟩,⟨⟨Z262,(R Z3900 u20 20),Z262,Z262⟩,Z1213,Z2009,Z2804⟩,⟨⟨(R Z508 u76 76),Z3978,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1501,(R (R (R Z2195 u11 11) u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨(R u75 Z768 75),Z4082,(R u75 Z768 75),(R u75 Z768 75)⟩,(R Z1653 u92 92),Z2371,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),Z2583⟩,⟨⟨Z331,(R Z3919 u76 76),Z331,Z331⟩,Z1235,(R u120 Z2047 120),(R u120 Z2895 120)⟩,⟨⟨Z622,Z4011,Z622,Z622⟩,Z1533,(R Z2272 u76 76),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z791,Z4102,Z791,Z791⟩,Z1723,Z2388,Z3557⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1107 85),(R u37 Z1911 37),Z2650⟩,⟨⟨Z403,(R Z3938 u76 76),Z403,Z403⟩,Z1305,(R u121 Z2093 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z687,(R Z4032 u20 20),Z687,Z687⟩,Z1552,Z2325,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z824 u76 76),Z4119,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1756,Z2413,Z3615⟩⟩,⟨⟨⟨Z159,Z3868,Z159,Z159⟩,Z1154,(R u37 Z1961 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z472,Z3958,Z472,Z472⟩,(R u28 Z1410 28),Z2147,(R u121 Z2977 121)⟩,⟨⟨Z723,Z4065,Z723,Z723⟩,Z1588,Z2348,Z3341⟩,⟨⟨Z923,Z4138,Z923,Z923⟩,Z1796,Z2435,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1022,Z4166,Z1022,Z1022⟩,Z1859,(R (R Z2537 u81 81) u115 115)⟩,⟨⟨Z287,Z3905,Z287,Z287⟩,(R u120 Z1217 120),Z2020,Z2826⟩,⟨⟨(R u75 Z551 75),Z3983,(R u75 Z551 75),(R u75 Z551 75)⟩,Z1511,(R Z2217 u123 123),(R u121 Z3137 121)⟩,⟨⟨Z779,Z4086,Z779,Z779⟩,(R (R Z1657 u92 92) u128 128),Z2375,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1068 85),(R u101 Z1892 101),Z2591⟩,⟨⟨Z336,(R Z3925 u76 76),Z336,Z336⟩,(R Z1256 u27 27),Z2052,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z648,(R Z4019 u20 20),Z648,Z648⟩,Z1539,Z2276,(R Z3206 u128 128)⟩,⟨⟨Z795,Z4106,Z795,Z795⟩,Z1728,Z2392,Z3566⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3833,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),(R u101 Z1932 101),(R u120 Z2685 120)⟩,⟨⟨(R u1 Z414 1),Z3944,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1335 u92 92),(R u121 Z2106 121),(R u121 Z2934 121)⟩,⟨⟨Z698,Z4037,Z698,Z698⟩,Z1562,Z2333,Z3317⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4124,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1761,Z2417,Z3635⟩⟩,⟨⟨⟨Z177,Z3876,Z177,Z177⟩,(R u85 Z1166 85),(R u37 Z1972 37),Z2753⟩,⟨⟨Z477,(R Z3963 u20 20),Z477,Z477⟩,(R u21 Z1449 21),Z2161,(R u121 Z2981 121)⟩,⟨⟨Z740,Z4069,Z740,Z740⟩,Z1595,Z2354,Z3410⟩,⟨⟨Z927,Z4142,Z927,Z927⟩,(R Z1815 u115 115),(R (R Z2458 u44 44) u64 64),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1037 u92 92),Z1867,Z2553⟩,⟨⟨(R Z297 u69 69),Z3909,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u120 Z1221 120),Z2029,(R u120 Z2841 120)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z3993,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1518,Z2254,Z3155⟩,⟨⟨Z783,(R Z4090 u115 115),Z783,Z783⟩,(R u37 (R u1 Z1672 1) 37),Z2379,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),(R u101 Z1898 101),Z2606⟩,⟨⟨Z353,(R Z3929 u76 76),Z353,Z353⟩,(R u121 (R u91 Z1274 91) 121),(R u120 Z2057 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z657,(R Z4023 u20 20),Z657,Z657⟩,Z1543,(R u37 Z2291 37),Z3211⟩,⟨⟨Z806,Z4111,Z806,Z806⟩,Z1735,Z2399,Z3586⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3858,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u21 Z1130 21),(R u101 Z1937 101),(R u120 Z2690 120)⟩,⟨⟨(R u65 Z440 65),Z3949,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1339,Z2135,(R u121 Z2942 121)⟩,⟨⟨Z710,Z4041,Z710,Z710⟩,(R Z1574 u27 27),Z2340,Z3323⟩,⟨⟨Z883,Z4128,Z883,Z883⟩,Z1771,Z2424,Z3652⟩⟩,⟨⟨⟨Z186,Z3881,Z186,Z186⟩,(R u85 Z1170 85),(R u101 Z1986 101),(R Z2777 u56 56)⟩,⟨⟨Z492,Z3968,Z492,Z492⟩,(R u85 Z1475 85),Z2167,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R Z749 u11 11),Z4073,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1599,Z2361,Z3436⟩,⟨⟨(R Z932 u81 81),Z4147,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1831,Z2465,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1041 u92 92),(R u37 Z1873 37),(R Z2566 u58 58)⟩,⟨⟨Z308,Z3915,Z308,Z308⟩,Z1225,(R u120 Z2043 120),(R u120 Z2888 120)⟩,⟨⟨(R u28 Z579 28),Z4001,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1527,Z2261,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z787,Z4097,Z787,Z787⟩,(R u101 (R u65 Z1698 65) 101),Z2383,Z3536⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1085 21),(R u37 Z1907 37),(R Z2618 u59 59)⟩,⟨⟨Z377,(R (R Z3933 u76 76) u115 115),Z377,Z377⟩,Z1296,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨(R Z670 u69 69),(R (R Z4027 u20 20) u115 115),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1548,(R u101 Z2310 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z817,Z4115,Z817,Z817⟩,Z1752,Z2408,Z3603⟩⟩,⟨⟨⟨Z146,Z3862,Z146,Z146⟩,(R u21 Z1140 21),Z1957,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z463,Z3953,Z463,Z463⟩,(R u91 (R u75 Z1384 75) 91),(R (R Z2141 u44 44) u58 58),(R u121 Z2973 121)⟩,⟨⟨Z719,Z4045,Z719,Z719⟩,(R u91 Z1584 91),Z2344,Z3331⟩,⟨⟨(R Z906 u20 20),Z4133,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1782,Z2428,Z3658⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3886,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1190,(R u101 Z1997 101),(R u120 Z2793 120)⟩,⟨⟨Z504,Z3972,Z504,Z504⟩,(R u85 Z1487 85),Z2181,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R u75 Z757 75),Z4078,(R u75 Z757 75),(R u75 Z757 75)⟩,(R Z1630 u64 64),Z2367,Z3449⟩,⟨⟨(R u91 Z967 91),(R Z4152 u115 115),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z1842 u44 44),Z2476,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3722,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1016,Z4159,Z1016,Z1016⟩,Z1854,(R Z2486 u128 128)⟩,⟨⟨Z284,Z3901,Z284,Z284⟩,Z1214,Z2011,Z2806⟩,⟨⟨(R Z509 u76 76),Z3979,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1504,Z2201,(R u57 Z3117 57)⟩,⟨⟨Z774,Z4083,Z774,Z774⟩,(R (R Z1654 u92 92) u128 128),Z2372,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R u101 Z1889 101),Z2588⟩,⟨⟨Z333,(R Z3920 u76 76),Z333,Z333⟩,(R u57 Z1242 57),Z2048,(R u120 Z2897 120)⟩,⟨⟨(R Z643 u5 5),Z4013,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1536,(R Z2273 u76 76),Z3192⟩,⟨⟨Z792,Z4103,Z792,Z792⟩,Z1724,Z2389,Z3559⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3824,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u37 Z1912 37),Z2655⟩,⟨⟨Z404,(R Z3939 u76 76),Z404,Z404⟩,(R Z1313 u58 58),(R u121 Z2096 121),(R u121 Z2931 121)⟩,⟨⟨Z693,(R Z4033 u20 20),Z693,Z693⟩,Z1553,Z2329,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z825 u76 76),Z4121,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1758,Z2414,Z3619⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3873,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1156 85),(R u37 Z1962 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z473,Z3959,Z473,Z473⟩,(R u28 Z1413 28),Z2150,(R u121 Z2978 121)⟩,⟨⟨Z724,Z4066,Z724,Z724⟩,Z1589,Z2349,Z3351⟩,⟨⟨Z924,Z4139,Z924,Z924⟩,Z1798,Z2437,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,Z4167,Z1027,Z1027⟩,Z1862,Z2541⟩,⟨⟨Z288,Z3906,Z288,Z288⟩,(R u120 Z1218 120),Z2022,(R Z2829 u56 56)⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z3987,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,Z1513,Z2250,(R u121 Z3138 121)⟩,⟨⟨Z780,Z4087,Z780,Z780⟩,(R (R Z1658 u92 92) u128 128),Z2376,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1894 101),Z2592⟩,⟨⟨Z346,(R Z3926 u76 76),Z346,Z346⟩,(R u121 (R u91 Z1265 91) 121),(R u120 Z2053 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z650,(R Z4020 u20 20),Z650,Z650⟩,Z1540,(R u37 Z2278 37),(R Z3207 u128 128)⟩,⟨⟨Z796,(R Z4107 u115 115),Z796,Z796⟩,Z1729,Z2394,Z3569⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3835,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),(R u101 Z1933 101),(R u120 Z2686 120)⟩,⟨⟨(R Z429 u11 11),Z3946,(R Z429 u11 11),(R Z429 u11 11)⟩,(R Z1336 u92 92),(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨⟨Z700,Z4038,Z700,Z700⟩,Z1563,Z2335,Z3318⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4125,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1763,Z2418,Z3641⟩⟩,⟨⟨⟨Z179,Z3878,Z179,Z179⟩,(R u85 Z1167 85),(R u37 Z1974 37),Z2770⟩,⟨⟨Z478,Z3964,Z478,Z478⟩,(R u21 Z1452 21),Z2164,(R u121 Z2982 121)⟩,⟨⟨(R Z745 u11 11),Z4070,(R Z745 u11 11),(R Z745 u11 11)⟩,(R u91 Z1596 91),Z2356,Z3415⟩,⟨⟨Z929,Z4143,Z929,Z929⟩,(R Z1817 u115 115),(R Z2459 u64 64),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3756,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1038,Z1868,(R Z2562 u58 58)⟩,⟨⟨(R Z298 u69 69),Z3910,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1222,(R Z2034 u56 56),(R u120 Z2842 120)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z3995,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1519,Z2255,Z3158⟩,⟨⟨Z784,Z4091,Z784,Z784⟩,(R u37 (R u1 Z1677 1) 37),Z2380,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),Z2607⟩,⟨⟨Z360,(R Z3930 u76 76),Z360,Z360⟩,(R u121 (R u91 Z1277 91) 121),Z2059,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z660,(R Z4024 u20 20),Z660,Z660⟩,Z1544,Z2299,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z807,Z4112,Z807,Z807⟩,Z1749,Z2401,Z3587⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3859,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u21 Z1131 21),(R u101 Z1938 101),(R u120 Z2691 120)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3950,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R Z1340 u92 92),(R (R Z2138 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z712,Z4042,Z712,Z712⟩,(R u91 Z1580 91),Z2341,Z3325⟩,⟨⟨Z901,Z4130,Z901,Z901⟩,Z1773,Z2425,Z3653⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3882,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1171 85),(R u101 Z1987 101),(R u120 Z2790 120)⟩,⟨⟨Z495,Z3969,Z495,Z495⟩,(R u85 Z1478 85),Z2168,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨(R u75 Z751 75),Z4074,(R u75 Z751 75),(R u75 Z751 75)⟩,Z1603,Z2362,Z3437⟩,⟨⟨(R Z934 u81 81),(R Z4148 u115 115),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1837,Z2468,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1050 21),(R u37 Z1875 37),(R Z2567 u58 58)⟩,⟨⟨Z309,Z3916,Z309,Z309⟩,(R u120 Z1226 120),Z2044,(R u120 Z2889 120)⟩,⟨⟨(R (R Z587 u11 11) u44 44),(R Z4003 u115 115),(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,Z1529,Z2263,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z788,Z4098,Z788,Z788⟩,(R u101 (R u65 Z1703 65) 101),Z2385,Z3546⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R Z2620 u59 59)⟩,⟨⟨Z400,(R Z3934 u76 76),Z400,Z400⟩,(R u28 Z1299 28),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨Z671,(R Z4028 u20 20),Z671,Z671⟩,Z1549,(R u101 Z2311 101),(R Z3237 u59 59)⟩,⟨⟨Z818,Z4116,Z818,Z818⟩,Z1753,Z2409,Z3608⟩⟩,⟨⟨⟨Z150,Z3863,Z150,Z150⟩,(R u21 Z1142 21),Z1958,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z466,(R Z3954 u115 115),Z466,Z466⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2142 u58 58),(R u121 Z2974 121)⟩,⟨⟨Z720,Z4047,Z720,Z720⟩,(R u91 Z1585 91),Z2345,Z3333⟩,⟨⟨Z920,(R Z4134 u115 115),Z920,Z920⟩,Z1785,Z2430,Z3661⟩⟩,⟨⟨⟨(R Z193 u76 76),(R Z3895 u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,Z1196,(R u101 Z1998 101),(R u120 Z2794 120)⟩,⟨⟨Z505,Z3973,Z505,Z505⟩,(R u85 Z1488 85),(R (R Z2191 u44 44) u59 59),Z3105⟩,⟨⟨(R u75 Z761 75),Z4079,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1635,Z2368,Z3452⟩,⟨⟨Z968,(R Z4153 u115 115),Z968,Z968⟩,(R Z1843 u44 44),(R Z2482 u128 128),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3724,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1018,Z4160,Z1018,Z1018⟩,Z1857,(R Z2487 u128 128)⟩,⟨⟨Z285,Z3903,Z285,Z285⟩,(R u120 Z1215 120),Z2016,Z2823⟩,⟨⟨(R Z511 u76 76),Z3980,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1507,(R u75 Z2203 75),(R u57 Z3118 57)⟩,⟨⟨Z777,Z4084,Z777,Z777⟩,(R (R Z1655 u92 92) u128 128),Z2373,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u101 Z1890 101),Z2589⟩,⟨⟨Z334,(R (R Z3922 u20 20) u76 76),Z334,Z334⟩,(R u57 Z1245 57),(R u120 Z2049 120),(R u120 Z2898 120)⟩,⟨⟨Z645,Z4015,Z645,Z645⟩,Z1537,(R Z2274 u76 76),Z3204⟩,⟨⟨Z793,Z4104,Z793,Z793⟩,Z1726,Z2390,Z3560⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3825,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),(R u37 Z1913 37),Z2661⟩,⟨⟨Z405,Z3940,Z405,Z405⟩,Z1331,(R u121 Z2100 121),(R u121 Z2932 121)⟩,⟨⟨Z694,Z4035,Z694,Z694⟩,Z1557,Z2330,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z826 u76 76),Z4122,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1759,Z2415,Z3620⟩⟩,⟨⟨⟨Z173,Z3874,Z173,Z173⟩,(R u85 Z1157 85),(R u37 Z1969 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z474,Z3960,Z474,Z474⟩,(R u28 (R (R Z1416 u20 20) u27 27) 28),Z2156,(R u121 Z2979 121)⟩,⟨⟨Z727,Z4067,Z727,Z727⟩,(R u91 Z1591 91),Z2351,Z3390⟩,⟨⟨Z925,Z4140,Z925,Z925⟩,Z1800,(R (R Z2456 u44 44) u64 64),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,Z1865,Z2547⟩,⟨⟨Z290,Z3907,Z290,Z290⟩,Z1219,Z2024,(R Z2830 u56 56)⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z3989,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1515,Z2251,(R u121 Z3143 121)⟩,⟨⟨Z781,Z4088,Z781,Z781⟩,Z1659,Z2377,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u101 Z1895 101),Z2593⟩,⟨⟨(R Z348 u69 69),(R Z3927 u76 76),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u121 Z1268 121),(R u120 Z2054 120),(R u120 Z2908 120)⟩,⟨⟨Z651,(R Z4021 u20 20),Z651,Z651⟩,Z1541,(R u37 Z2285 37),(R Z3208 u128 128)⟩,⟨⟨Z797,Z4108,Z797,Z797⟩,Z1732,Z2395,Z3570⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3840,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1128,(R u101 Z1934 101),Z2688⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3947,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R Z1337 u92 92),Z2112,(R u121 Z2940 121)⟩,⟨⟨Z701,Z4039,Z701,Z701⟩,Z1569,Z2336,Z3321⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4126 u115 115),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1765,Z2420,Z3642⟩⟩,⟨⟨⟨Z180,Z3879,Z180,Z180⟩,(R u85 Z1168 85),Z1983,Z2771⟩,⟨⟨Z484,Z3966,Z484,Z484⟩,(R u21 Z1458 21),Z2165,Z3052⟩,⟨⟨(R Z746 u11 11),Z4071,(R Z746 u11 11),(R Z746 u11 11)⟩,(R u91 Z1597 91),Z2358,Z3432⟩,⟨⟨(R Z930 u81 81),Z4145,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1818,(R (R Z2460 u44 44) u64 64),Z3694⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,(R Z1039 u92 92),Z1869,(R Z2563 u58 58)⟩,⟨⟨Z300,(R Z3911 u115 115),Z300,Z300⟩,(R u120 Z1223 120),(R Z2035 u56 56),(R Z2858 u115 115)⟩,⟨⟨(R (R u75 Z560 75) u76 76),Z3997,(R (R u75 Z560 75) u76 76),(R (R u75 Z560 75) u76 76)⟩,Z1520,Z2257,Z3166⟩,⟨⟨Z785,Z4092,Z785,Z785⟩,(R u37 (R u1 Z1678 1) 37),Z2381,Z3524⟩⟩,⟨⟨⟨Z87,Z3791,Z87,Z87⟩,(R u21 Z1082 21),Z1905,(R Z2615 u59 59)⟩,⟨⟨Z365,(R Z3931 u76 76),Z365,Z365⟩,Z1288,Z2064,(R u57 Z2923 57)⟩,⟨⟨(R Z665 u69 69),(R Z4025 u20 20),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1545,(R u101 Z2304 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z811,Z4113,Z811,Z811⟩,Z1750,Z2402,Z3596⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1132 21),(R u101 Z1939 101),(R u120 Z2692 120)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3951,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u91 (R u75 Z1379 75) 91),(R Z2139 u44 44),(R u121 Z2944 121)⟩,⟨⟨Z713,(R Z4043 u115 115),Z713,Z713⟩,Z1582,Z2342,Z3327⟩,⟨⟨Z903,Z4131,Z903,Z903⟩,Z1774,Z2426,Z3654⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3883,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1180,(R u101 Z1995 101),(R u120 Z2791 120)⟩,⟨⟨Z502,Z3970,Z502,Z502⟩,(R u85 Z1481 85),Z2169,(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨⟨Z754,Z4076,Z754,Z754⟩,Z1606,Z2365,Z3439⟩,⟨⟨Z936,(R Z4149 u115 115),Z936,Z936⟩,(R Z1839 u44 44),Z2472,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1052 21),(R u37 Z1879 37),Z2574⟩,⟨⟨Z319,Z3917,Z319,Z319⟩,(R u120 Z1227 120),(R u120 Z2045 120),(R u120 Z2891 120)⟩,⟨⟨Z619,Z4005,Z619,Z619⟩,Z1530,Z2266,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z789,Z4099,Z789,Z789⟩,(R u101 (R u65 Z1704 65) 101),Z2386,Z3551⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3820,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),(R u37 Z1909 37),Z2647⟩,⟨⟨Z401,(R Z3935 u76 76),Z401,Z401⟩,(R u28 Z1300 28),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨Z674,(R Z4029 u20 20),Z674,Z674⟩,Z1550,(R u101 Z2313 101),Z3253⟩,⟨⟨Z819,(R Z4117 u115 115),Z819,Z819⟩,Z1754,Z2411,Z3611⟩⟩,⟨⟨⟨Z152,Z3864,Z152,Z152⟩,(R u21 Z1144 21),(R u37 Z1959 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z470,Z3955,Z470,Z470⟩,(R u28 Z1406 28),(R (R Z2143 u44 44) u58 58),(R u121 Z2975 121)⟩,⟨⟨Z721,Z4048,Z721,Z721⟩,(R u91 Z1586 91),Z2346,Z3337⟩,⟨⟨Z921,Z4135,Z921,Z921⟩,Z1787,Z2432,Z3663⟩⟩,⟨⟨⟨Z247,Z3896,Z247,Z247⟩,(R (R Z1204 u20 20) u56 56),(R u101 Z1999 101),(R u120 Z2795 120)⟩,⟨⟨(R Z506 u76 76),(R Z3974 u115 115),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1496,(R (R (R Z2193 u11 11) u44 44) u59 59),(R u57 Z3106 57)⟩,⟨⟨(R u75 Z762 75),Z4080,(R u75 Z762 75),(R u75 Z762 75)⟩,Z1640,Z2369,Z3458⟩,⟨⟨(R u91 Z970 91),Z4156,(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z1844 u44 44),Z2483,Z3718⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
