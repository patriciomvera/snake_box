import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s2710727 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 119310502109321) (lf 130307497681093)) (node (node (lf 86321394720901) (lf 123155772080156) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 53331750395977) (lf 13577312605488510795824)) (node (node (lf 117110136316053) (lf 116561118134336) (lf 117110136316053) (lf 117110136316053)) (lf 16845873339) (lf 123709622509769) (lf 17248952513)) (node (node (lf 8117414157133615939724) (lf 16644923512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557105825) (lf 9298167940976811344076) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (lf 11745435815) (lf 1794255) (lf 62129454227529)) (node (node (lf 1187857) (lf 125354929586206) (lf 1187857) (lf 1187857)) (lf 132504104607919) (lf 114912724066449) (lf 1859795)) (node (node (lf 1253511) (lf 15033983072) (lf 1253511) (lf 1253511)) (lf 139101174472891) (lf 9150593986187843240136) (lf 3227907)) (node (lf 8191210140627843104910) (lf 1613893) (lf 15101321435) (lf 3293511))) (node (node (node (lf 13355786375) (lf 125353990062096) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 14832738501) (lf 68726792429645)) (node (node (lf 1220755) (lf 16107044899) (lf 1220755) (lf 1220755)) (lf 12148170899) (lf 14295916691) (lf 2056411)) (node (node (lf 1261038684137005064) (lf 13422649416) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 9298023808194401697948) (lf 1810525) (lf 3522833)) (node (lf 53328528777233) (lf 125907840311429) (lf 53332690051153) (lf 3473749))) (node (node (node (lf 84122371432581) (lf 123155503644696) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 46730922074117) (lf 16912810108) (lf 46730922074117) (lf 46730922074117)) (lf 103366241173652) (lf 990909030104334484) (lf 17248936159)) (node (node (lf 120409073885339) (lf 131955757547606) (lf 120409073885339) (lf 120409073885339)) (lf 12953575583) (lf 123709890978005) (lf 3326245)) (node (lf 123705863938201) (lf 14430101703) (lf 9445746397716005191888) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3309943) (lf 1204359) (lf 1204359)) (lf 95119098552453) (lf 936859236700815496) (lf 125909249589412)) (node (node (lf 112710479126669) (lf 136349911810076) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 53331750363153) (lf 132507192107217)) (node (node (lf 117110136283269) (lf 12885778496) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311931) (lf 119311441666201) (lf 141304224751809)) (node (node (lf 52231030448159) (lf 138555109113976) (lf 52231030448159) (lf 52231030448159)) (lf 1153027620231151792) (lf 9298167940976408625308) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (lf 11342766215) (lf 1679437) (lf 893035)) (node (node (lf 44533509398537) (lf 138549069316126) (lf 44533509398537) (lf 44533509398537)) (lf 132503030833321) (lf 132506252353737) (lf 991319)) (node (node (lf 14429708435) (lf 1925187) (lf 14429708435) (lf 14429708435)) (lf 106115557138605) (lf 9150593986187843141784) (lf 3326211)) (node (lf 35736342749213) (lf 55531042021381) (lf 123710025162911) (lf 3457353))) (node (node (node (lf 13356032135) (lf 138548129792016) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 14832738445) (lf 139104396091621)) (node (node (lf 1466515) (lf 12886278208) (lf 1466515) (lf 1466515)) (lf 1482805) (lf 8043744303020015894674) (lf 68726792364093)) (node (node (lf 14563877013) (lf 117661971955796) (lf 14563877013) (lf 14563877013)) (lf 1564735) (lf 68725718605909) (lf 3424537)) (node (lf 53330676293657) (lf 8412634141899923931268) (lf 1585320401457348640) (lf 3408215))) (node (node (node (lf 110511187370117) (lf 131951596797976) (lf 110511187370117) (lf 110511187370117)) (lf 15906218125) (lf 16040714439) (lf 1974511)) (node (node (lf 83418980840616371454885892) (lf 109963242962996) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1466535) (lf 14564384979) (lf 140754267521214)) (node (node (lf 981886983952621714) (lf 15033262176) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819226783) (lf 121510733455517) (lf 3260715)) (node (lf 106113677861009) (lf 1646665) (lf 9445746397715736690848) (lf 3424613)))) (node (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 647245) (lf 15235342503)) (node (node (lf 918828892453707908) (lf 98966650126366) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446957) (lf 123709085573321) (lf 1153054011731837104)) (node (node (lf 7822230218758660702340) (lf 138551351017536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 68723839311925) (lf 123709622493337) (lf 141303956250849)) (node (lf 10551960982613844549646) (lf 1153027620096835744) (lf 53332690001999) (lf 3506497))) (node (node (node (lf 13221798021) (lf 11275468816) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 6241755205) (lf 1925347)) (node (node (lf 6493974569610265067656) (lf 548899) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751733905) (lf 8855446076609906966728) (lf 206716307046456)) (node (node (lf 1761439) (lf 16643981379) (lf 1761439) (lf 1761439)) (lf 139101174472877) (lf 6241869851) (lf 3514795)) (node (lf 53328528793625) (lf 117111747322053) (lf 14967070935) (lf 3244363))) (node (node (node (lf 40133852274697) (lf 11275534360) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 5436465223) (lf 139104396091565)) (node (node (lf 1220629) (lf 14228455508) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 186923151433748) (lf 1711436585126035516)) (node (node (lf 1269787) (lf 15772319828) (lf 1269787) (lf 1269787)) (lf 12953575611) (lf 68725987057741) (lf 3440925)) (node (lf 123705863954589) (lf 47833655336967) (lf 123710025212065) (lf 3293533))) (node (node (node (lf 110512261177481) (lf 10469269532) (lf 110512261177481) (lf 110512261177481)) (lf 7449485359) (lf 16040714383) (lf 16175194287)) (node (node (lf 99516339626131) (lf 125356405981236) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023605) (lf 14967038163) (lf 17249050873)) (node (node (lf 88521223397525) (lf 138553498501216) (lf 88521223397525) (lf 88521223397525)) (lf 1581121) (lf 123709890928797) (lf 3211569)) (node (lf 7084274890716363292816) (lf 57729796874249) (lf 59930430971973) (lf 3178861)))) (node (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 1695949) (lf 15168225446)) (node (node (lf 96217938927759) (lf 109961766567966) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783081) (lf 123709085573265) (lf 1153054011597390000)) (node (node (lf 14429659283) (lf 14228676692) (lf 14429659283) (lf 14429659283)) (lf 68723570810909) (lf 136904298930377) (lf 9482761497348356702400)) (node (lf 10805829775) (lf 1614019) (lf 52232641437727) (lf 3227973))) (node (node (node (lf 4764803079) (lf 109960827043856) (lf 4764803079) (lf 4764803079)) (lf 96768366002312) (lf 14027432133) (lf 62129722662989)) (node (node (lf 7674638256168252850312) (lf 14362001443) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827497320616) (lf 8855446076609906933904) (lf 2040024)) (node (node (lf 10330428900450345582600) (lf 116561655005256) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 139100905971869) (lf 14832853147) (lf 3211529)) (node (lf 18143888220177) (lf 117111478853765) (lf 122609976598687) (lf 3178833))) (node (node (node (lf 110510650499207) (lf 13087473688) (lf 110510650499207) (lf 110510650499207)) (lf 12685025453) (lf 6375989319) (lf 130307497500845)) (node (node (lf 46732801122323) (lf 1376363) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674136010772) (lf 121510599237781) (lf 1153060609606910140)) (node (node (lf 102815008792731) (lf 123159664394326) (lf 102815008792731) (lf 102815008792731)) (lf 12953575583) (lf 68725718556701) (lf 3522847)) (node (lf 123705863954577) (lf 113812943986823) (lf 123709890961617) (lf 3375457))) (node (node (node (lf 7379454317793297612932) (lf 13087506460) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879702671) (lf 62127843434569) (lf 62129722695761)) (node (node (lf 99516339658901) (lf 138550545711156) (lf 99516339658901) (lf 99516339658901)) (lf 4228358203) (lf 123709622509781) (lf 17249018097)) (node (node (lf 121506572181645) (lf 138553766936676) (lf 121506572181645) (lf 121506572181645)) (lf 11806208975238511067168) (lf 139103053717709) (lf 3391797)) (node (lf 8265006124671624741008) (lf 12101532530700077006856) (lf 1603340847951945796) (lf 3342703))))) (node (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (lf 10773132750418740527108) (lf 119311039013001) (lf 130307497435301)) (node (node (lf 95117487743109) (lf 125354795368476) (lf 95117487743109) (lf 95117487743109)) (lf 16040583343) (lf 62127843418185) (lf 13577312605488242360368)) (node (node (lf 99516339626117) (lf 117660629778496) (lf 99516339626117) (lf 99516339626117)) (lf 9224227824150620029082) (lf 136904298930391) (lf 17248821441)) (node (node (lf 8117414155484147122316) (lf 16912449643) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 141300197728433) (lf 9298167940976811344028) (lf 3277117))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (lf 11745435815) (lf 1925327) (lf 66527500738633)) (node (node (lf 26939175837705) (lf 10604077086) (lf 26939175837705) (lf 26939175837705)) (lf 132503030849681) (lf 132506252353741) (lf 1859763)) (node (node (lf 14429659271) (lf 15301640259) (lf 14429659271) (lf 14429659271)) (lf 103916399665309) (lf 8265118743802991411352) (lf 3252619)) (node (lf 1318945) (lf 55530505183301) (lf 123710025195679) (lf 3342663))) (node (node (node (lf 11208351879) (lf 9664552976) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 15906480325) (lf 68726792429613)) (node (node (lf 10403094675) (lf 16643981347) (lf 10403094675) (lf 10403094675)) (lf 1532083) (lf 14698602707) (lf 2056379)) (node (node (lf 10330428900450345582600) (lf 131954818023496) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 9298023808194401632412) (lf 53332555817045) (lf 3277077)) (node (lf 53330676293661) (lf 125908377182341) (lf 53332690051105) (lf 3490133))) (node (node (node (lf 92918464454789) (lf 125354526933016) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 46732801155093) (lf 105565196386356) (lf 46732801155093) (lf 46732801155093)) (lf 99517749035156) (lf 990910679573102740) (lf 17248936127)) (node (node (lf 120409073901723) (lf 136353804124246) (lf 120409073901723) (lf 120409073901723)) (lf 12819325087) (lf 139103322218715) (lf 3162411)) (node (lf 106113677893777) (lf 13893165191) (lf 8302034753247350751392) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (lf 125905692598437) (lf 972888033719779464) (lf 1062975421309026468)) (node (node (lf 112710479093893) (lf 138548935098396) (lf 112710479093893) (lf 112710479093893)) (lf 35737416622097) (lf 62127843385361) (lf 132507192107185)) (node (node (lf 6641530511650192507012) (lf 15772155968) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723570860085) (lf 136903762043033) (lf 141304224686305)) (node (lf 10551816850933027127310) (lf 1153027620231151776) (lf 1826911) (lf 3375425))) (node (node (node (lf 13221601413) (lf 83572547584016) (lf 13221601413) (lf 13221601413)) (lf 1433767) (lf 6241787981) (lf 909419)) (node (node (lf 82209907429036952849055752) (lf 1376291) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751766673) (lf 123709085524113) (lf 25099698262)) (node (node (lf 1761427) (lf 1597547) (lf 1761427) (lf 1761427)) (lf 106115557138589) (lf 9150593986187708924056) (lf 3350935)) (node (lf 53328528793629) (lf 97926090784102505085681668) (lf 15101321423) (lf 3490121))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 128655344124076) (lf 15906480269) (lf 132507057823949)) (node (node (lf 1728659) (lf 1376323) (lf 1728659) (lf 1728659)) (lf 33538930286629) (lf 1744981) (lf 208915598770268)) (node (node (lf 10805780617) (lf 123159530176596) (lf 10805780617) (lf 10805780617)) (lf 35738356244511) (lf 53332555767885) (lf 3473689)) (node (lf 53330676293649) (lf 8412670172895966150788) (lf 12986944728738600452128) (lf 3178845))) (node (node (node (lf 110512261111941) (lf 136349643374616) (lf 110512261111941) (lf 110512261111941)) (lf 1433647) (lf 13893165199) (lf 16175194319)) (node (node (lf 86321931657363) (lf 116560312827956) (lf 86321931657363) (lf 86321931657363)) (lf 1564839) (lf 122610110881991) (lf 140754267390142)) (node (node (lf 1286173) (lf 15772418144) (lf 1286173) (lf 1286173)) (lf 1564847) (lf 139103053766813) (lf 3309867)) (node (lf 123705863905425) (lf 44535120453641) (lf 9445746396616225063072) (lf 3457381)))) (node (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (lf 99517413499013) (lf 876621) (lf 16040648871)) (node (node (lf 9961593105863934074886) (lf 105563719991326) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62126769446929) (lf 132505178595529) (lf 1085498367919390896)) (node (node (lf 7822230220957885309060) (lf 13422362691) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 68723839311917) (lf 136903762026697) (lf 141303956250817)) (node (lf 10805829787) (lf 1597507) (lf 53332690001951) (lf 3522881))) (node (node (node (lf 7231862348606289805445) (lf 98965710602256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96768366002340) (lf 7315497029) (lf 2056427)) (node (node (lf 7674566190327676371080) (lf 1597475) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607913) (lf 8265082710607389065360) (lf 17181909208)) (node (node (lf 1761415) (lf 16644595832) (lf 1761415) (lf 1761415)) (lf 139101174472861) (lf 14967087323) (lf 3547567)) (node (lf 35736342749201) (lf 125907840344261) (lf 122610245099679) (lf 3260747))) (node (node (node (lf 9739988966106397196292) (lf 98966247473176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315267629) (lf 6376005711) (lf 132507057627309)) (node (node (lf 15944596496403) (lf 14362673238) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674337476644) (lf 186922681532436) (lf 1711436585126035516)) (node (node (lf 32437673631771) (lf 131955623329876) (lf 32437673631771) (lf 32437673631771)) (lf 106115691405471) (lf 53332555702301) (lf 3490077)) (node (lf 88521357598865) (lf 12027664488512300269574) (lf 123710025179345) (lf 3342685))) (node (node (node (lf 110512261243017) (lf 11275567132) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 8781650092566125265038) (lf 1958095)) (node (node (lf 117108525670547) (lf 12080472116) (lf 117108525670547) (lf 117108525670547)) (lf 66524279119897) (lf 14430134471) (lf 17249050865)) (node (node (lf 103914654638235) (lf 15301697636) (lf 103914654638235) (lf 103914654638235)) (lf 11806208975238779568176) (lf 139103322218701) (lf 3309873)) (node (lf 8264866511433774596240) (lf 12101532530700077023300) (lf 59930430971941) (lf 3244397)))) (node (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (lf 810742502202318980) (lf 1679555) (lf 15973531814)) (node (node (lf 113810124972175) (lf 116558836432926) (lf 113810124972175) (lf 113810124972175)) (lf 97318524493969) (lf 132505178595473) (lf 2056419)) (node (node (lf 10671562887) (lf 14362001475) (lf 10671562887) (lf 10671562887)) (lf 95509714816837451367415836) (lf 123709622395033) (lf 3162371)) (node (lf 14966595743) (lf 1630403) (lf 12913153249393756454942) (lf 3293509))) (node (node (node (lf 9597689991) (lf 116557896908816) (lf 9597689991) (lf 9597689991)) (lf 96768365985928) (lf 14832771277) (lf 62129722662957)) (node (node (lf 7674638256168252833928) (lf 15033172003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855234388183685070992) (lf 8855446076609772716176) (lf 2072827)) (node (node (lf 1261025489527668744) (lf 117661166649416) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 139100905906333) (lf 14967070875) (lf 3293449)) (node (lf 35736342732825) (lf 125907571875973) (lf 14967038111) (lf 3375445))) (node (node (node (lf 92919001325703) (lf 109961363914776) (lf 92919001325703) (lf 92919001325703)) (lf 11879686285) (lf 7449731143) (lf 139104127393965)) (node (node (lf 29139004497941) (lf 1925288) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608667668) (lf 990910679573217476) (lf 1153060609606779068)) (node (node (lf 120407194837147) (lf 125358687682646) (lf 120407194837147) (lf 120407194837147)) (lf 1581247) (lf 105180088500219139439820828) (lf 3178789)) (node (lf 123708011454623) (lf 14430052551) (lf 141302345474257) (lf 3408225))) (node (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (lf 16040468655) (lf 62128917192783) (lf 62129454063665)) (node (node (lf 117108525703317) (lf 12885450816) (lf 117108525703317) (lf 117108525703317)) (lf 4228341787) (lf 119311441764553) (lf 17249018081)) (node (node (lf 6936696433977169445004) (lf 16107044971) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11806208974138999439392) (lf 121510330736797) (lf 3424565)) (node (lf 303139) (lf 119310502125765) (lf 1603340847951945764) (lf 3408241))))) (node (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (lf 10773348923200854310916) (lf 972891882211819716) (lf 129757741859012)) (node (node (lf 112709673787525) (lf 10469859356) (lf 112709673787525) (lf 112709673787525)) (lf 16040452239) (lf 62128917192781) (lf 13577312604388730732592)) (node (node (lf 117108525670533) (lf 123158187999296) (lf 117108525670533) (lf 117108525670533)) (lf 1548349) (lf 123709622509721) (lf 141304224751857)) (node (node (lf 8117414157133615890572) (lf 136355548954736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 141300197630113) (lf 9298167940976811278492) (lf 3211583))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (lf 11342766215) (lf 1794243) (lf 66528037642313)) (node (node (lf 44531361882121) (lf 131951999451166) (lf 44531361882121) (lf 44531361882121)) (lf 106114751766697) (lf 123709085556881) (lf 1728691)) (node (node (lf 1761433) (lf 15302418532) (lf 1761433) (lf 1761433)) (lf 139100906021045) (lf 9150593986187843240088) (lf 3260675)) (node (lf 18144022470681) (lf 55531042054213) (lf 123710025162959) (lf 3408201))) (node (node (node (lf 1368199) (lf 131951059927056) (lf 1368199) (lf 1368199)) (lf 1532077) (lf 13758931085) (lf 110016382146554406048989228)) (node (node (lf 12013707411) (lf 16912449571) (lf 12013707411) (lf 12013707411)) (lf 1466515) (lf 14430134419) (lf 16846119099)) (node (node (lf 10805780629) (lf 136352864600136) (lf 10805780629) (lf 10805780629)) (lf 9298010295745849426076) (lf 68725987057755) (lf 3375385)) (node (lf 35736342700049) (lf 8412670172896167502018) (lf 1585320401457348688) (lf 3539285))) (node (node (node (lf 110510650499205) (lf 10201423896) (lf 110510650499205) (lf 110510650499205)) (lf 12684992653) (lf 14027448463) (lf 1957999)) (node (node (lf 46732801187861) (lf 12080144436) (lf 46732801187861) (lf 46732801187861)) (lf 846776247694688404) (lf 1761367) (lf 17248805055)) (node (node (lf 837756402579759250) (lf 138552827412566) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564859) (lf 123709890977949) (lf 3195179)) (node (lf 123705863938193) (lf 14430036103) (lf 9445746397716005191840) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (lf 99517145063557) (lf 972891882211819656) (lf 129757741613220)) (node (node (lf 112711552835717) (lf 10603487262) (lf 112711552835717) (lf 112711552835717)) (lf 62126769446959) (lf 62128917192721) (lf 132507057660081)) (node (node (lf 7822122132367603810436) (lf 131954281152576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35738221977645) (lf 123709622493385) (lf 141304224686273)) (node (lf 10551960966121102983182) (lf 9445602264933595480224) (lf 53332690034775) (lf 3408193))) (node (node (node (lf 11074183301) (lf 85771570872336) (lf 11074183301) (lf 11074183301)) (lf 1368199) (lf 7315529805) (lf 1941739)) (node (node (lf 114910844559503) (lf 12080021539) (lf 114910844559503) (lf 114910844559503)) (lf 132504104607917) (lf 132505178546321) (lf 2039929)) (node (node (lf 1302663) (lf 16107044931) (lf 1302663) (lf 1302663)) (lf 139101174472885) (lf 1794139) (lf 3416479)) (node (lf 18144022437905) (lf 97926681079912863791333380) (lf 123710025097375) (lf 3162443))) (node (node (node (lf 40133852209159) (lf 86871619387416) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 8707854109071898083468) (lf 132507057823917)) (node (node (lf 12013756563) (lf 1597608) (lf 12013756563) (lf 12013756563)) (lf 33538930286613) (lf 51132995510293) (lf 208915598770236)) (node (node (lf 14563877001) (lf 125358553464916) (lf 14563877001) (lf 14563877001)) (lf 35738356146207) (lf 68725987057749) (lf 3490073)) (node (lf 88521357631633) (lf 1630279) (lf 1585320401457250336) (lf 3244381))) (node (node (node (lf 92919001391241) (lf 138548666662936) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 16040845519) (lf 16175194287)) (node (node (lf 99516071190675) (lf 117659824472116) (lf 99516071190675) (lf 99516071190675)) (lf 12752142502) (lf 14967054551) (lf 140753462083774)) (node (node (lf 85837127663781805736280084) (lf 131956428636256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1564831) (lf 123709890928845) (lf 3326251)) (node (lf 123708011454617) (lf 57729259986953) (lf 1876195) (lf 3506533)))) (node (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 745551) (lf 15973761222)) (node (node (lf 87420906365063) (lf 10603749406) (lf 87420906365063) (lf 87420906365063)) (lf 11215908654132681342992) (lf 114912858284177) (lf 9445818464107209818288)) (node (node (lf 10671562899) (lf 13423370312) (lf 10671562899) (lf 10671562899)) (lf 68723839311901) (lf 119311307448473) (lf 141303956119745)) (node (lf 88521357615247) (lf 565315) (lf 53332689936415) (lf 3547567))) (node (node (node (lf 1105927) (lf 105562780467216) (lf 1105927) (lf 1105927)) (lf 792726454291169416) (lf 5167947789) (lf 1941613)) (node (node (lf 7674638247921714299016) (lf 13422362659) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030800529) (lf 8855378520966094717072) (lf 2097401)) (node (node (lf 963857191877623942) (lf 16912449603) (lf 963857191877623942) (lf 963857191877623942)) (lf 103915996946589) (lf 14832853203) (lf 3383707)) (node (lf 53328528793617) (lf 112713432342661) (lf 14967070879) (lf 3293515))) (node (node (node (lf 9740205138888510980100) (lf 105563317338136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7315234853) (lf 7449747535) (lf 139104127590605)) (node (node (lf 29138736029715) (lf 15033761888) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674337476628) (lf 1531274456545656852) (lf 141304224768221)) (node (node (lf 50029859676187) (lf 136353669906516) (lf 50029859676187) (lf 50029859676187)) (lf 12953575611) (lf 68725987057693) (lf 3522845)) (node (lf 106113677910169) (lf 118211393167559) (lf 123710025179297) (lf 3211615))) (node (node (node (lf 6198790635083801870468) (lf 98966515908636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 1712209) (lf 1958063)) (node (node (lf 117110136283283) (lf 131953475846196) (lf 117110136283283) (lf 117110136283283)) (lf 66524816023577) (lf 14967038151) (lf 17249050849)) (node (node (lf 103914654638229) (lf 131956697071716) (lf 103914654638229) (lf 103914654638229)) (lf 11806208975238779568160) (lf 123709890863261) (lf 3326257)) (node (lf 8265006124671624773784) (lf 12101532526851584983048) (lf 57731139018789) (lf 3309933)))) (node (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (lf 1026915284316102788) (lf 1794253) (lf 130857051930790)) (node (node (lf 113811198713999) (lf 117658348077086) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 123709085556937) (lf 2056403)) (node (node (lf 1302681) (lf 14362894422) (lf 1302681) (lf 1302681)) (lf 106115557187765) (lf 136904298930329) (lf 3187075)) (node (lf 10671579279) (lf 1728707) (lf 12913148743045081579550) (lf 3211591))) (node (node (node (lf 1122439) (lf 117657408552976) (lf 1122439) (lf 1122439)) (lf 876589) (lf 15906513101) (lf 68727060930637)) (node (node (lf 1204243) (lf 15301640227) (lf 1204243) (lf 1204243)) (lf 1482931) (lf 14430150867) (lf 16980599003)) (node (node (lf 1261038684137005076) (lf 123158724870216) (lf 1261038684137005076) (lf 1261038684137005076)) (lf 7084401006900703232156) (lf 14698569883) (lf 3293453)) (node (lf 53328528777241) (lf 125908377247941) (lf 14966972575) (lf 3391829))) (node (node (node (lf 110511187370119) (lf 116558433779736) (lf 110511187370119) (lf 110511187370119)) (lf 15906250925) (lf 7449862223) (lf 9298240007368016167084)) (node (node (lf 46731190542357) (lf 16107503728) (lf 46731190542357) (lf 46731190542357)) (lf 103915996881045) (lf 990910679573217428) (lf 1139548160517701820)) (node (node (lf 102814874558611) (lf 14362173526) (lf 102814874558611) (lf 102814874558611)) (lf 106115691307167) (lf 105181121531399715726917660) (lf 3227941)) (node (lf 88521223381137) (lf 118210990497927) (lf 141302345474209) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 116558702215196) (lf 24740957921293) (lf 24740957921293)) (lf 11745419407) (lf 53331750412305) (lf 13577312605488510992464)) (node (node (lf 99516071190661) (lf 13087801408) (lf 99516071190661) (lf 99516071190661)) (lf 12819341499) (lf 136903762043093) (lf 17249018049)) (node (node (lf 8117288054694580748428) (lf 16108052592) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691421873) (lf 139103053717661) (lf 3473717)) (node (lf 1351717) (lf 110514274869385) (lf 1603338648727093284) (lf 3441009))))) (node (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 99517413531813) (lf 7969930299079227113608) (lf 129757741858980)) (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 62128917192777) (lf 141303419363565)) (node (node (lf 117110136348821) (lf 125357211287616) (lf 117110136348821) (lf 117110136348821)) (lf 35738222026805) (lf 136903762043081) (lf 141304224751841)) (node (node (lf 1302559) (lf 138554572243056) (lf 1302559) (lf 1302559)) (lf 869299194305052832) (lf 9298154428528259072156) (lf 3277119))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (lf 1384615) (lf 1053962173398220994) (lf 1621361843598295112)) (node (node (lf 44532435656713) (lf 136350046027806) (lf 44532435656713) (lf 44532435656713)) (lf 97318390276241) (lf 132505178579089) (lf 137454121795762)) (node (node (lf 1302675) (lf 876611) (lf 1302675) (lf 1302675)) (lf 139100906021021) (lf 9150562459341049888920) (lf 3293443)) (node (lf 18144022470673) (lf 55530236715013) (lf 15101321431) (lf 3424585))) (node (node (node (lf 1630343) (lf 136349106503696) (lf 1630343) (lf 1630343)) (lf 1925293) (lf 15906611405) (lf 110016824868412175078228012)) (node (node (lf 1269907) (lf 12080971828) (lf 1269907) (lf 1269907)) (lf 12550824083) (lf 14698569875) (lf 2072701)) (node (node (lf 10268876937) (lf 138551887888456) (lf 10268876937) (lf 10268876937)) (lf 9298023808193998979228) (lf 53332555816989) (lf 3408153)) (node (lf 53328528744465) (lf 7822338331541218279556) (lf 12986944728738600452128) (lf 3359063))) (node (node (node (lf 92919001325701) (lf 15771828248) (lf 92919001325701) (lf 92919001325701)) (lf 15906349229) (lf 14966972615) (lf 1648378493627121710)) (node (node (lf 46732801122309) (lf 13087703092) (lf 46732801122309) (lf 46732801122309)) (lf 103366241058964) (lf 188022797295686) (lf 140754267521246)) (node (node (lf 981871590655615122) (lf 125359358771296) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325087) (lf 139103053766869) (lf 3244331)) (node (lf 123708011454621) (lf 7896134315035445444742) (lf 9445746397716005126304) (lf 3391845)))) (node (node (node (node (lf 106662426886276) (lf 3449251) (lf 106662426886276) (lf 106662426886276)) (lf 125906229469349) (lf 972891882211803272) (lf 16040878247)) (node (node (lf 918828891648401540) (lf 11275583518) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605713) (lf 101553901283135817486237712) (lf 1153054011731837136)) (node (node (lf 7822230220957885309074) (lf 136352327729216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 35738221977629) (lf 136904298930389) (lf 141304224555201)) (node (lf 10551960982613844549658) (lf 1153027620231053472) (lf 53332690034719) (lf 3440961))) (node (node (node (lf 13221666949) (lf 86871082516496) (lf 13221666949) (lf 13221666949)) (lf 92919941079177) (lf 5436448781) (lf 1958123)) (node (node (lf 97316510998665) (lf 12885426211) (lf 97316510998665) (lf 97316510998665)) (lf 132503030833297) (lf 132506252353681) (lf 8121032761)) (node (node (lf 14429708423) (lf 16107724912) (lf 14429708423) (lf 14429708423)) (lf 106115557073053) (lf 6376104027) (lf 3449251)) (node (lf 35736342749209) (lf 97926681115943859833552900) (lf 15101321375) (lf 3195211))) (node (node (node (lf 40133852209157) (lf 10200834072) (lf 40133852209157) (lf 40133852209157)) (lf 3288703013) (lf 1695823) (lf 139104396091597)) (node (node (lf 14161240211) (lf 13423149128) (lf 14161240211) (lf 14161240211)) (lf 31339638464533) (lf 186923151433796) (lf 208915598639164)) (node (node (lf 972865490711117960) (lf 14227955796) (lf 972865490711117960) (lf 972865490711117960)) (lf 1432179320012783646) (lf 53332555767837) (lf 3522841)) (node (lf 106113677910173) (lf 47834058006599) (lf 1585320401323032608) (lf 3277149))) (node (node (node (lf 110511187435657) (lf 86871887822876) (lf 110511187435657) (lf 110511187435657)) (lf 3288719375) (lf 14966972559) (lf 16175194319)) (node (node (lf 117108257235091) (lf 123157382692916) (lf 117108257235091) (lf 117108257235091)) (lf 35737953542169) (lf 14564384967) (lf 137454927200446)) (node (node (lf 85837127663781805736230924) (lf 136354475212896) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819226783) (lf 139103322218709) (lf 3178801)) (node (lf 123708011454609) (lf 57729796874309) (lf 1876069) (lf 3228009)))) (node (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (lf 125905692565637) (lf 12175328519692063703106) (lf 15973761190)) (node (node (lf 113809185431687) (lf 13087522846) (lf 113809185431687) (lf 113809185431687)) (lf 11216124826914795126800) (lf 132506252353743) (lf 1153054011731607728)) (node (node (lf 1253523) (lf 14227767363) (lf 1253523) (lf 1253523)) (lf 68723570810925) (lf 136903762026649) (lf 141303419248833)) (node (lf 105014166282395) (lf 581699) (lf 52232909938719) (lf 3178821))) (node (node (node (lf 1006706695) (lf 9664225296) (lf 1006706695) (lf 1006706695)) (lf 92919873962120) (lf 7315628109) (lf 68727060930661)) (node (node (lf 7674638256168252850316) (lf 14227767331) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607889) (lf 8855446076609906966672) (lf 17181909208)) (node (node (lf 1253401) (lf 16913031292) (lf 1253401) (lf 1253401)) (lf 139100905971885) (lf 16846135515) (lf 3178761)) (node (lf 53330676293663) (lf 125908377215173) (lf 14967038159) (lf 3342667))) (node (node (node (lf 92918464454791) (lf 10201096216) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 5436465167) (lf 139104127590573)) (node (node (lf 46730922074131) (lf 15302197348) (lf 46730922074131) (lf 46730922074131)) (lf 1387139475112755220) (lf 1531274456545656852) (lf 1153060609606910172)) (node (node (lf 87421711769747) (lf 138552693194836) (lf 87421711769747) (lf 87421711769747)) (lf 12953575599) (lf 68725718556749) (lf 3359007)) (node (lf 106113677910161) (lf 13893181639) (lf 123710025113761) (lf 3318163))) (node (node (node (lf 7379382255801213173892) (lf 105563585773596) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 53331750412361) (lf 1974385)) (node (node (lf 86321931657349) (lf 136351522422836) (lf 86321931657349) (lf 86321931657349)) (lf 1531963) (lf 999917878962176198) (lf 17249050817)) (node (node (lf 121506840682645) (lf 136354743648356) (lf 121506840682645) (lf 121506840682645)) (lf 11806208975238779502624) (lf 139103322218653) (lf 3375413)) (node (lf 8265006124671624773776) (lf 12101532530700077023240) (lf 59930162274341) (lf 3285391)))) (node (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (lf 1026919682631049348) (lf 1695939) (lf 66528037642341)) (node (node (lf 927837191354310790) (lf 123155906297886) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751783057) (lf 132505178579145) (lf 2056371)) (node (node (lf 14429708441) (lf 15033172035) (lf 14429708441) (lf 14429708441)) (lf 106115557187741) (lf 136903761928345) (lf 3195139)) (node (lf 14966579355) (lf 1859779) (lf 123710025195735) (lf 3227975))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 876591) (lf 14027432077) (lf 68727060930605)) (node (node (lf 1812111379) (lf 1925155) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 14698586323) (lf 16980598971)) (node (node (lf 1261038683667202056) (lf 125357748158536) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 9298023808194401697964) (lf 9224371956933029675162) (lf 3326223)) (node (lf 35736342732817) (lf 117111747289221) (lf 1843297) (lf 3424597))) (node (node (node (lf 110512261111943) (lf 117657945423896) (lf 110512261111943) (lf 110512261111943)) (lf 12684992677) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 29138736029701) (lf 16644374648) (lf 29138736029701) (lf 29138736029701)) (lf 103366241173668) (lf 972894631594852500) (lf 1153060608667254972)) (node (node (lf 120407060603027) (lf 15772336214) (lf 120407060603027) (lf 120407060603027)) (lf 12953575599) (lf 105181121517887267174711324) (lf 3309861)) (node (lf 106113677893785) (lf 13490512007) (lf 141302345441489) (lf 3473761))) (node (node (node (lf 9887797121270329483268) (lf 117658213859356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 62127843434513) (lf 13577312605488510992432)) (node (node (lf 117108257235077) (lf 109964048269376) (lf 117108257235077) (lf 117108257235077)) (lf 12685107355) (lf 119311441764505) (lf 17248952545)) (node (node (lf 8117414157133615939732) (lf 16643981419) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691421857) (lf 139103053652125) (lf 3506485)) (node (lf 55528894341157) (lf 119310502125705) (lf 13134568226422339960868) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc3c36e857d1111 0x203c3ee498b860a 0xcd4173498d8e92 0x5ea4c7c1030426) (w 0x1b2a4c8c25f04c2 0x1fa44c9c72f1042 0x18dc1d286210bfe 0xd541af824a932b)) (q (w 0x174034800e86ab 0x266640f87e6932f 0x1d1439a87c709cd 0x164c273499b8282) (w 0x267e07182d4933b 0x1f1a4d0c5b709ed 0x207c40e49a39052 0x1b2c4d3c7db134b))) (q (q (w 0x185a4d5c5c91353 0x1a7437349ad8d46 0x192401783c8935f 0x1af436b84db09ba) (w 0x30c0b249b1897e 0xbfc0b4417182e2 0x3a4d9c17d030a 0x136c26e802f01e6)) (q (w 0x26de34e84dc936b 0x1aec36b49b98dae 0x3b407e800e9377 0x45408d800e937b) (w 0x46e1dc84de822b 0x36c16a49bf8212 0x92a4e1c30f1383 0x23aa1a9c35306ba)))) (q (q (q (w 0x271647b88e90a26 0x243c47f85131201 0x145c28f8938938f 0x251428a89549393) (w 0x144c42e49c99392 0x27264e4886b10b6 0x272e28f851d1279 0x272c4b7851b1289)) (q (w 0x216c28c88609397 0x1b6a4e6c9cb10d6 0x243a4e7c6bb0dee 0x27464b788a703b6) (w 0x24424e9c81f0f19 0x1eba4eac6fd0de2 0x1aec36d49d79032 0x276e19689ce93b3))) (q (q (w 0x1aca4eec8290fb1 0x203c3bd49df8de2 0x27863ed85ca8ef7 0x1e4439887e10b99) (w 0x24f4284895893c7 0x141428d893a93cb 0x1bdc48749e593ca 0x1ef24f3c9d51312)) (q (w 0x27ae3ed89e9903e 0x173a4eec9dd0f8d 0x27b63de872d0fb6 0xf6c4f7c2270c31) (w 0x27ce1ed861893e3 0x217c42d89f110a1 0x27de3f187e093eb 0x278c1bb49f98f22))))) (q (q (q (q (w 0x27f64e9877893f7 0x136a4ffc80f0f7d 0x1aec36c4a018762 0x281637a89d89407) (w 0x138a503c2a50495 0xd241bc4a098762 0x150431a86dc9417 0x1cc63988752941b)) (q (w 0x105c3b587d70f69 0x19c412547538482 0x3a508c62f141f 0xf740074a1381ea) (w 0x285e10382e6942b 0xe3a50cc32d0db5 0x28760ea8a1b86c2 0x1db6120872b0ed9))) (q (q (w 0x137250fc3390db5 0x15ec2134a218afa 0xaf41704a238ad2 0x102c21c840c944b) (w 0x28a612b824a944f 0x3a515c81f0ef1 0x193c36f49339266 0x1f8c3bf4a2d8afe)) (q (w 0x258a518c7c3145f 0x24ea519c5090a3e 0x28ce51989450a16 0x1f063f588010f81) (w 0x138a51ac5fd09a6 0x28de1d8857b01e6 0x28e6434861f10c5 0xb8251dc2270c35)))) (q (q (q (w 0xd941254a3d8672 0x1cb43de84d2947f 0x290e4f684d69483 0x1ad23e1c7e30f85) (w 0xe6c50a4a458de2 0x25640f68902942b 0x2926407880c948f 0x1af429f4a4b8f1e)) (q (w 0x1dae3b58240949b 0x8e2527c56f1409 0x57c29f4a518452 0x81c11d415f898e) (w 0xacc1c74a53854a 0x225e44b800e94ab 0x295e08f81230232 0x295c48e81151139))) (q (q (w 0x29662aa816e94af 0x3a51ec2bd1479 0x24ea52dc121022e 0x208252ec3e107ae) (w 0x297e16a877b8ef6 0x155418c8a618d9e 0x288c4da4a6381b6 0x288e4078820936b)) (q (w 0xb6c532c77b0d9d 0x284e0848a1294cf 0x1b3a534c6370da5 0x4142714a6b8aaa) (w 0x109c007857b0762 0x26d64da84bf0982 0x3a536c57b1411 0x2072075c0f701d6)))))) (q (q (q (q (q (w 0x29be1ba89d393a6 0x53a3bdc77b05a5 0x296c4cb8a7181ee 0x89c4684997822e) (w 0x29ce1db860894b7 0x213253ac5130d71 0xe841f94a77836e 0x29ee113885094f3)) (q (w 0x1f7453ec80f0f4d 0x1734540c3f714ff 0x2a1635d86e69507 0x181430482630cc1) (w 0xc9419b824a950f 0x2a2e40e86ce9513 0x269c3674a8d8e5a 0x2a1a548c5cf151f))) (q (q (w 0x20743664a938786 0x1f9c2fc4a958e5a 0x1f9e1f987a50e5a 0x1ae254bc2bd05c5) (w 0x27ac2674a998a46 0x56c2b5853e9537 0x2a7e32a8604953b 0x1a9a550c6550c0d)) (q (w 0x92a551c2c70d7e 0x1ca2552c3270676 0x1ef426747298e56 0x3c4007472b8e5a) (w 0x2aa616186a6954f 0x28f2362c4c30d8a 0x3942684aab8206 0x269c2e74aad8a9e)))) (q (q (q (w 0x1cbc3df84ce955f 0x2ace3678ab19042 0x23fa55ac3510715 0x172255bc907074a) (w 0x29bc36749eb93d6 0x27f64fe837494df 0x38c2684ab985aa 0x208439787bf1577)) (q (w 0x2af624385ce8e5f 0x1a4422f8653084d 0x241a55fc39b0d2e 0x18dc30288f10622) (w 0x2b0636586cf0c6a 0xc44547ca8f0b91 0x1a5c12e868e9587 0x92a331c68f0cc6))) (q (q (w 0x274c3664ac58d86 0x2b26188837b158f 0xdea565c63f0d99 0x1f8c3d54acd8512) (w 0x1d3e399874e8f57 0x133a567c48d0b99 0x37443a4ad1874a 0x2b5623a85ce95a7)) (q (w 0x135c56bc9ff1041 0x29944cf4ad98d96 0x1f0c2684a658622 0x2b763678adb904a) (w 0x2b7e071854d0622 0x1c8639187210001 0x1c8e2a6872f0d95 0x1b3a397c6350d95))))) (q (q (q (q (w 0x18dc4a14ae1860a 0xe944784ae3927e 0xc445304ae591d2 0x10ce21986ca95cf) (w 0xb7a574c227118d 0xbbc5734aeb857a 0x2bbe4638aed81c6 0x2372578c2230495)) (q (w 0x5640c04af38c6e 0x1cce399878095eb 0x23723c0c21515d5 0x2be64678af7890e) (w 0x232257dc3a10c11 0x1ef42684aef95de 0x2bfe3ed8afd8e5a 0x121c1f94b018b9e))) (q (q (w 0x1d9e3b382409607 0x7242a684871601 0x264e4c987be960b 0x233a56dcadb0d95) (w 0x1ec420b4b07844e 0x2c2618e824a8f63 0xc8e19a83230495 0x1b4a585c90b10ee)) (q (w 0x20043ff49d393a6 0x1a14586c7df0fff 0x7f454b4b0f8b9e 0xe9431083f29623) (w 0x1bc437c89869627 0x16d40ad853e962b 0xe942694b178d82 0x2c6e11388e09633)))) (q (q (q (w 0x2a8a58ec6b50de2 0xb41704aa3898a 0x2c860118078963f 0xb5a591c25f05c1) (w 0x1c1435a4b2581c6 0x1ea640087a8964f 0x38c5694b298e96 0x2cae594814295a7)) (q (w 0x181a596c0511061 0xe842694b2f8cae 0x7240de88769663 0x2cd64f487469667) (w 0x1c6c0004b3789a6 0x153c268471b8e3a 0xb840168aa68e3b 0x2a9e15e832315d6))) (q (q (w 0x172259cc0cb0d4d 0x3040074b3b8a9e 0xaf457582e1005a 0x2b163198ac4967b) (w 0x207426783a11581 0x17243ed872d0f7a 0x2cd409e4ac18a9a 0x2cd42684b3f89a2)) (q (w 0x2b8657082e09683 0x2a9a5a1c1fb1649 0x1bf435a4aa78456 0xc1406e8adc968b) (w 0x236c5538b3d10e6 0x15341138b4515de 0x29ec024839b1636 0x2d1e11388c89637))))))) (q (q (q (q (q (q (w 0x1e3c3a4c80f0e91 0xde45a5c13d1693 0x2d3e1618302969b 0x1ba258dc6f11635) (w 0xd244fe4b518d76 0x2c6c35a4b53933e 0x2d5638488c89637 0x1de6396877905a9)) (q (w 0x92c18082fd0ddd 0xaf454b82e104be 0x119c11588db0c26 0x284c35c84fd07ce) (w 0x89c53a839b0092 0x2d5e1e186089427 0x296a548c4871521 0x148a509cb1b1426))) (q (q (w 0xdb43774b5987f6 0x2c6e58d8a5a96b7 0x1ae25aec3110d99 0x2d8658d8b5f89fa) (w 0x26d25b1c15702fd 0x1241cd83e70a26 0x2d9604380b6936b 0x2d9e1cd8b5f07cd)) (q (w 0x28be3a68a2f05a9 0x27742e64b69827a 0x2ca40a04b6b89ce 0x2dbe2c98b6a96db) (w 0x23225b8c0d50279 0x138a5b9c2270dfa 0x26d44394b758786 0x7245b446338c66)))) (q (q (q (w 0x29ec5b98b1d0622 0xfcc31088dc936b 0x21ba5bbc8cf11ae 0x97c09380c70306) (w 0xf0c303800f04c2 0x60c57b887a96f3 0x97c2c980c716d6 0x181c5bc800f04c2)) (q (w 0x2de61e6839b0786 0x2b145bc8af311ad 0x1a74270863511a6 0x1b3c36685410df2) (w 0x26744694af38392 0x2be45bb4b79911e 0x2dde1d083c30df2 0x173c57cc6f915f1))) (q (q (w 0x3c5bb84e10a82 0x1e943ed8b79024e 0x207439a872d0f8e 0xf341cd8af31036) (w 0x34434e83110392 0x12431983d7136a 0x8ac1138b1b0c22 0x2d845b98b1d14f6)) (q (w 0x1f1c4ce888e8c67 0xdb41ba878b0e6a 0x72446986ef0692 0x1cd606884e08e5b) (w 0x1f6c2e783d715f1 0xc445468a7b0392 0xb14353478b963a 0x1cb240dc4c10f8f))))) (q (q (q (q (w 0xc443c585550c66 0x119c30983cd163a 0x284c4638a7b07c2 0xd9c377463396e6) (w 0x18ca396cac50496 0x1bf44714633844e 0x20765098ae88f17 0x18cc40e82ef16e5)) (q (w 0x2c6c5b386b514f6 0x1dfc16a46338092 0x2c6c53a8632903b 0x26d628586b88c67) (w 0x1840594a138c66 0x2ba628b86b894f7 0x2e4058843f0961 0x2be628f86b895e7))) (q (q (w 0x27b62a789ed1559 0x298618c80e514c1 0xc4458dc1b7151d 0x2d9e06884d096c3) (w 0x2a3a4fec9fd05a5 0x1b2a5b9c3190356 0xc5c3664b778c6e 0x164c5b043178c7e)) (q (w 0x2c742a686fd168e 0x103c1d08ab296c3 0x28cc49d883d00de 0x173c23a8487091a) (w 0x6dc545881f0fb6 0x2d844b089030622 0x1bf437c86330d5a 0x1f52519cb1d0a9a)))) (q (q (q (w 0x16762ce841713ae 0xcfa4ebc08114f5 0x5f412c8a8b85fe 0x2ce25b0c0b7030a) (w 0x9d41258ac5058e 0x1b0c1b286ee858f 0x5fc0ab888e9673 0x2e40368b39067e)) (q (w 0x3c5b08087058e 0xb2436380eb13ae 0x1b443942c78dfa 0x9d412d872c867f) (w 0x21bc19f80b90166 0x70c0d182c7067f 0x1cb408e882e8e5b 0x119c22f846b0b02))) (q (q (w 0xf9c21184190842 0x16fc024839b07d2 0x1cb60e584cb0d8e 0x147c5b0c073029d) (w 0x265e28f899696f3 0x20e40758b791061 0x18cc024839b105a 0x3ae0e581c30346)) (q (w 0x18ca4cbc39b132d 0x275c08a4b7995f2 0x21ec08ac45f08d6 0x3ac5bc83e71132) (w 0x184c024839b0e5a 0x2c7430886331466 0x452075c1c30346 0x121c4f641158736)))))) (q (q (q (q (q (w 0x774452889910de 0x1b446e41d383a6 0x1ec58380b3090e 0x1efc407875102de) (w 0x153455680e513da 0xe6c163472d8622 0x117c23384230092 0x74c396833f08d6)) (q (w 0x119c22f846b0b02 0xf9c21184190842 0x184c024839b16f2 0x28cc26586c70b7e) (w 0x2c7430886330df2 0xa4c1bb41d381d6 0x2c1c2a68a90858f 0x25d219fcb1d0622))) (q (q (w 0x18d41d083a50c0a 0x20943de86d3099e 0x1f843ed87e3103e 0x21144a184890b9e) (w 0xc442a68611067e 0x3ac0e98af9163a 0x18ca075c6330df2 0x3ac5198893023a)) (q (w 0x2ba452d40eb8dfa 0x18cc4da80eb0c66 0x265c08a83e681d7 0x72c44888751066) (w 0xe6c0d181b70386 0x47444841158092 0x45456081d38b26 0x23b457488eb06e2)))) (q (q (q (w 0x2c7430886f911ea 0x1e2c0758a130c66 0xca458440eb81d6 0xcfe12f8342822b) (w 0x2a9c54b8b3d1672 0x1bf430980490736 0x108c4de8b1d0d8e 0x1ae428f83e708ce)) (q (w 0x284c1cd863301d6 0x9141a340eb8092 0x3ac35a43418682 0xd1e52f86cc81d7) (w 0x138a308c22711a9 0x117c2f146138742 0x1cb6188837a8c67 0xdea3a8cb4b06f5))) (q (q (w 0x29823c5c3150376 0x264c26747bd8ab2 0x1f8631b83a50f7f 0x3ac35a86fb0c21) (w 0x18dc1d28ad88c23 0x1b3240fc0dd0ab2 0x1fa42fc49938c6e 0x1b344108997901e)) (q (w 0x275e2ac8adc937b 0x28ce18c8a1381ca 0x296e34b843d0d21 0x45213ec27d013d) (w 0x29861c7838b053e 0x374553c55909a1 0xe4415583549583 0x122c1fb4ad98716))))) (q (q (q (q (w 0x54c0aa8752960f 0x55659a813a82a7 0x4d2584c5ed0c31 0x92a58ec0050006) (w 0x96415d4b398cea 0x2cf61c7838b04f6 0x69406e815509a5 0x2de651187e882ab)) (q (w 0x40c57582fd0685 0x169427b4343805a 0x5a4197818296f7 0x2baa046c245011a) (w 0x2df615e8b1f963e 0x2dfe261859f09ed 0x1baa5c0c12b1265 0x92a5c1c35b0b4e))) (q (q (w 0x1baa5c2c31f065e 0x2d0409d4b878b5e 0x2e2655b84d29683 0x4ea5c5c0dd13ad) (w 0x6125c6c3f71652 0x17b430b4b8f84c2 0x2e4e40787fc9723 0xe3c1c883571709)) (q (w 0x92c5c28ab4972b 0x2ad65ca82ad0542 0x15cc5cbc49d0bd5 0x1b4656b86d09733) (w 0x17ea3f4c80f0fd1 0x1f042fc480f96f2 0x125c2d285e88f83 0x2de60348a7095af)))) (q (q (q (w 0xcfa3f5c8010fd5 0xcfe17182e105fa 0xe3a3d3cb930f4d 0xab4125480184ea) (w 0xe2c1c8835106ae 0x2e6e11582ec9727 0xc0a406ca231019 0xd6c1764a2382b2)) (q (w 0x8401182e6973b 0x2e0e3818b82973f 0x28a25d0c6490db1 0x10430c4a2984ee) (w 0x2e9601286089747 0xfe25d3c6a305bd 0x9ec3744ba98916 0x17aa5d5c355071e))) (q (q (w 0x1ca40004bad887a 0x2ebe15081148e53 0x20061ab880105d9 0xe441c783570229) (w 0x2ece04a80b89763 0x28fa5dac6690dd1 0x8641714a3f86d6 0x9fe13f82ec976f)) (q (w 0x2ee635d836b0dd2 0xb8a5ddc3df0819 0x19943774b239646 0x1e4e3ca8792977b) (w 0xae25dfc48b0d09 0x26c2394bc184ae 0xaf45dc8a889787 0x2f1656286e89773)))))))) (q (q (q (q (q (q (q (w 0xbb25e3c7150d6d 0x122c4154bc9808a 0x2f362b784dc9797 0x92a5e7c27b1589) (w 0x2a9a5e8c3310642 0x9ec5a84bd381ca 0x1a7c3744bd597a2 0x2f662f6861497af)) (q (w 0xdda5edc25d0c0d 0x1d625eec63713a6 0x19c456247598f2a 0x1baa5efc6ed0dd6) (w 0x2ebc5c94be18692 0xd9c3754b939762 0x25e25d7cac50496 0x8725d8c947074a))) (q (q (w 0x9f25f1c02904c2 0xe6c1f340438086 0xf161cc83c484fb 0xf2a1f3c39d0991) (w 0xe641e343cb8732 0xf261cc83c8878f 0x1982264c62d0cbd 0x18b432e465f8c5a)) (q (w 0x191e31486468c5b 0xeba322c6290c89 0xe541d643af872a 0xf4e1cb83d2875b) (w 0xeaa101c1fb0405 0x18ac33343ab872a 0x8160fd82048cbb 0x2afa330c05f14a1)))) (q (q (q (w 0x10944d84247848e 0x26c62aa8b728ccf 0x2f52046c41d0119 0x1c9c00043838706) (w 0x1c7e38f80008e4f 0x902000c7250001 0x1d9412047258ec6 0x9063b482408ec7)) (q (w 0x105a3b2c7ad082d 0x1ecc20b47698f5e 0x1ebe3da84168f5b 0x1aaa20bc7b7082d) (w 0x20a43ab46ab9012 0x1d363f1874c8eaf 0x1d023aac7950ea9 0x205c39247418f2a))) (q (q (w 0x1d9640b87648e4b 0x1d8a38fc8190e3d 0x20643b447639032 0x1d76403875c8ed3) (w 0x1e7a3cac8070f31 0x201c3f74799900e 0x63fb80008f3f 0x1eb2120c7f70481)) (q (w 0x1f5c39d47ad8fee 0x1cf63eb873c8e77 0x1e823cdc7d70f35 0x1f5c3e847a18fae) (w 0x1c9e3eb87268f67 0x1cfa3d7c7d70f5d 0x1e243b0473f8f12 0x1dd63c487748ec3))))) (q (q (q (q (w 0x3a20fc41f001d 0xe64007439d873a 0x1e26459800e8733 0x3a3dac92b001d) (w 0xe6c00743938726 0xe7e1cf800e8737 0x3a20dc41b001d 0x23340074425884a)) (q (w 0x1f46492800e8f6f 0x3a3ebc915001d 0x23f400747e39232 0x1fde49b800e8fdf) (w 0x3a403c92f001d 0x21640074809923a 0x2066490800e902f 0x3a414c8e7001d))) (q (q (w 0x34213400f90f2 0x1e0038426801b 0x199a005c00b084d 0x140464427883a) (w 0xdf61be8382811b 0xe0e09081170fdd 0x138c26083b90739 0x103a333c56f09ba)) (q (w 0x21e62548859876e 0xb8c59180230439 0x2c00689329167 0x103a466c981000e) (w 0xe62473c4a90776 0x24ca47ec121022e 0xbb248ac121022e 0x128c347433f867e)))) (q (q (q (w 0x16ac00549198c96 0x99c36d491d8b42 0x1a74492c4c91243 0x1374271892b8886) (w 0x87a497c56f1372 0x8a4330823704ae 0x83c16082e28cc3 0x26065258374926f)) (q (w 0x29461498637177d 0xb8a55fc6690d21 0x2efe15e8b73841a 0x2f5647a861f11e1) (w 0x2f9645086231131 0x2f9e30f8625127d 0x2fa64a686231271 0x2fae4bc861f130d))) (q (q (w 0x2fb64a6861f12a5 0x2fbe188831510e9 0x110c492c9250dad 0x188c4784bf189b6) (w 0x188c4a34bf391d2 0xd945144bf592f2 0x26b411c823705da 0x264a5fbc2270cd2)) (q (w 0x2fee3fd8bf9934a 0x2ff609081170f6d 0x185a5ffc2231589 0x300e3348c01844e) (w 0x9645e74c058bda 0xd7c1c74c078dda 0x262a1afcbd106fa 0xd7c1c5437d8c6a)))))) (q (q (q (q (q (w 0x30260e48abc86bf 0x6121d5c7970755 0x17ea605c2e717c6 0x37426b4c0d9332) (w 0x304624383f8981f 0x290e2a780dd1485 0x135a595cb2b07f1 0x13f435b44d7966a)) (q (w 0x304e35d86ea966b 0xb8401682630439 0x1b7c36d869f05be 0xaac14f824a982b) (w 0x11ec2428416982f 0x306e31c867c9833 0x28362e78a0d0d09 0x19fa60ec58f0b91))) (q (q (w 0x2a7260fc6290c56 0x16ce35e85b30986 0x191e3d787f50c8d 0x30723fac543099d) (w 0x35c09e4a9d8a86 0x308e22384c89843 0x233257fcaff0b91 0x18ec33f4c258b62)) (q (w 0x9043c14c278cca 0xd84609431b8636 0x1d0a3c1c6f70b76 0xf6420340018002) (w 0x30a622386da8e87 0x2802615c3d51341 0x343f74a018af2 0x2ea3f7c0070016)))) (q (q (q (w 0x304a616c08100ca 0x1645d94c2f8dee 0x30c624285ce9767 0x30ce0fd85fb1179) (w 0x224a61ac45d0cf9 0x18dc2fc4c378262 0xe5449189351873 0x30f62a685ce9877)) (q (w 0x30fe31486cd1305 0x3032620c35b070d 0x13ec26e4c438c6e 0x24ca623c107188b) (w 0x24ca5d9cc2d1766 0x2e02624c129025e 0x1bdc5014b818266 0x31361b68c129897))) (q (q (w 0x1ee2627c7250edd 0x13da247c48f0eca 0x1bcc54247b987b6 0x314e3798c1298a3) (w 0xd6c1c4832917bd 0x4ac3fb4c558e02 0x1dd420b4c578266 0x316e31486ca98b3)) (q (w 0x1b3a62ec2510da5 0x19043654c5f8612 0x600080e898c3 0x2892074c5bb1125) (w 0x1d3c40a4c63865a 0x319e2dd88a898cb 0x280a634c6690d2d 0xcb45754c6b865a))))) (q (q (q (q (w 0x31be1ad838898db 0x1f3c06b80d30abd 0x34e3d887ad0e42 0x1b6a622c4bd1889) (w 0x2432638c2e50d3e 0x2442639c6f30dee 0x31ce63989870e02 0x9be136826f0321)) (q (w 0x1ac263ac4370bf1 0x31e60a08c7798ca 0x185263dc6690dd9 0x31fe3348c7d87b6) (w 0x17ea640c4bd09c1 0x9443664c838c52 0x12f462346438c86 0x321623b83f6988f))) (q (q (w 0xdd2643c0310731 0xfe2644c3090696 0x94c62e4c8b8912 0x1bbc334871898bb) (w 0x4243fb4c8d8dd6 0x32463d58812991f 0x1382649c6690c35 0x1ac264ac4bd020e)) (q (w 0x325e1bd8a4b9496 0x17fa3f7c90b0fdd 0xd341bc490b83fa 0x326e31485f89933) (w 0x280a64ec66f1509 0x276264fc3370ca2 0x341cd4ca18de6 0x329623a840c9947)))) (q (q (q (w 0x185a653c2eb0ddd 0x2f7a654c66d0456 0x1c041ad8c55055a 0x1c005880898ab) (w 0x2d24afc95f001a 0x29fc1fc4cab813e 0x7345d94a7f8b9a 0x1e1e3c3834e9767)) (q (w 0xbac656c69b0ddd 0xf6c3348c930c2a 0x127c1d88406995f 0x13dc2d8803d119a) (w 0x32c61ee84bd1856 0x1bcc64f8a3f0dd5 0x2a042e74cb38d76 0x1d243c783749503))) (q (q (w 0x2d265a48142996b 0x32de2bf856b1199 0x2f7a65cc6bf0db9 0xfe265dc70106aa) (w 0x17ea3d4c74b0f52 0x2f1265ec253049e 0x1c0415682a106aa 0xab61d383f48543)) (q (w 0x2f1619581071449 0x1ee265fc9af09ed 0xf223dcc4fb097a 0x330626e84df0882) (w 0x269426785f10d95 0xa0c5d745f193d2 0x330e64f8c13150a 0x33165758b7d0439))))))) (q (q (q (q (q (q (w 0x185a663c0070791 0x1be433486e70d36 0x332e34d86149993 0x332433480eb0dce) (w 0xc545374cc98df2 0x2b1c1ba4a6f8aaa 0x19ac52e861a999b 0x333e06e8afe94bb)) (q (w 0x1372638c33918e1 0x2262668c4bd09fa 0x16ec44a4cd38b76 0x335e3788a0299ab) (w 0x1bba66cc6370d09 0x117c2584cdb88d2 0x337e2a685c899bb 0xd52670c5550b91))) (q (q (w 0x15343954c9f993e 0xf541ee8ca299c7 0x3400588069947 0x1b8430d4ce592fa) (w 0xe6a370c3db0f72 0x12f44df4ce781ea 0x18fc4e9837a99d3 0x16e427b49d38626)) (q (w 0x9420245b987aa 0x3d426f4ceb881a 0x2bac19c810c99db 0x30a466b4cef952e) (w 0xed425084069853 0xd9c3744cd780ca 0xabc1518ac50496 0xd9e3378662855f)))) (q (q (q (w 0x198e32785791375 0xa8e1518099016d 0x33c6338836f0dd1 0xb82662cbb91989) (w 0x2c2679c1070646 0x98c5754cf5812a 0x1aec5dc8cc50db2 0xabc34b4cc58de2)) (q (w 0x316662c8296855f 0x1732645c0511915 0x33de23b83f308b2 0x17e267cc28b1931) (w 0xf22320c3a30c82 0x26946304cfb8886 0x313e627829698c3 0x7e05c801f016d))) (q (q (w 0xdea67ec6690d25 0x16542e64cff851e 0x340e11082ec9a03 0x34161ed82271925) (w 0x80a683c5b109ed 0x17c4358425584aa 0x17c63ed87dd1492 0x184630a86110c2d)) (q (w 0x11c23384f504f9 0x342e06381689a13 0x160a686c4870b89 0x204a2c1c589083a) (w 0x12242e6458993ee 0x70c59d4d0f838e 0x344607c82e09677 0x1ada689c4910bd1))))) (q (q (q (q (w 0x1bec35b4d158e0e 0x11240bc80909a2f 0x2cc05c825b004e 0x5e635488d2804f) (w 0x346646f8449824a 0x1b5a68dc6a911bd 0xd6c1af4d1d8c92 0x347e28e8d1686bf)) (q (w 0x275a559c3a51565 0x182c46b49d7862a 0x237a690c6350c6e 0x134a691c4491a3e) (w 0x14745e347c18f82 0xa8633482a0978f 0xfd2692c17911bd 0x18d43064d27874a))) (q (q (w 0xfe01f8ba29a53 0x32fa5d1c64b0d31 0x1ada65fc45f08c6 0x269c2e54d2b8dfa) (w 0x34be08e888e9a5b 0x4944698d318b26 0x234a699cd2311aa 0x16242e64d35824a)) (q (w 0x235c30f88dc9a6f 0xe243458c4a9a73 0x34ee5a8867117a2 0x2d4269ec6f706bd) (w 0x27a45564d3f8dee 0x153c57f4d418fb6 0x351624686849a87 0x2eae1978bab1709)))) (q (q (q (w 0x2c3a6a3c05d0739 0x3462587c293091a 0x85451f4d498d72 0x353618a86ce9a97) (w 0x30626a7c315151d 0x80c2e78a9d0ec2 0xf40a743a98752 0x35461828a8e8ec3)) (q (w 0x1b4a6a9c4750811 0x2c8c10e4aaf955e 0xccc4394d5585c6 0x147c2848d249aaf) (w 0x1bdc1c54d599a92 0x356e1ad833303be 0x357628b84ff1a49 0x357435681250a41))) (q (q (w 0x35860a48c629abf 0x1f6c2e2858b1825 0x35844638aad13d2 0x153c6af88df0e12) (w 0x21cc1ad8d5d11a2 0x233c2438d491ab6 0x356e69188d51ab2 0x18126aec4ff02f1)) (q (w 0x235c397c5ed0e5e 0x269426783a1074a 0x15342e287db13d2 0x145c46988d11a62) (w 0x356c4708d190a16 0x352469188d5090e 0x1ad2698cd59119e 0x237469287138e26)))))) (q (q (q (q (q (w 0x2372698c1251a62 0x150457f4d5b8c4a 0xaf458f8bfc9abf 0x2ff646f82f1118e) (w 0x358669888c90d6a 0x2ff66988bfd1191 0x17f24f6c1c313d9 0x185a6b1c4d3059e)) (q (w 0x358a6b2c61501d6 0x2ff26b1c9e91332 0x17325fecd610de2 0x358a6b0c1b70b26) (w 0x17b446b83a50c42 0x4744478d610fb6 0x233c2438d311192 0x358e69188d51ab2))) (q (q (w 0x27a456885ed11ad 0x153c0e185cf0fb6 0x358c463833910e6 0x121c69888c917fa) (w 0x348c46a8d59119e 0x359e1b786ea9ac7 0x231c54486751ac9 0x1ba26b4c8db155a)) (q (w 0x1aec51f86f10cea 0x35a44398aa50676 0x132c2908bfd11b6 0x23546ac84e51a92) (w 0x2ff64f48d631a46 0x2ff43ed8d611a5d 0x23246ac88cf090e 0x2ff669188d51a62)))) (q (q (q (w 0x14845fe8b2711b9 0x35646a48d230996 0x145c68d4bfd89ca 0x34d46a48bfd11a2) (w 0x34be2f6860697fb 0x18126b1c6f90d69 0x235c31a8d698bda 0x1cac56886d30742)) (q (w 0x28926b5c9e9134a 0xc1418a887301f2 0x34c44648bfd11c2 0x121c6b188dc9adb) (w 0x35b46b587db0b8a 0x352428b88d10a9a 0x233c5fe88e11a32 0x34cc69188d51ab2))) (q (q (w 0x19a437c82ae9adb 0x6dc41888dd111e 0x172423a8489090e 0xc446b587db0b8a) (w 0x15346998d6d118e 0x238468c851711a2 0x233c69888c917fa 0x348c46a8d491ab2)) (q (w 0xdac5cd42af91b6 0x21cc68cccf317fb 0x17242a6855511a2 0x231c15e81c911b6) (w 0x1f6c157885105de 0x9fe141827e9a47 0x231c15e88db1a31 0x21cc157885105de))))) (q (q (q (q (w 0xaf45704d198aaa 0x2144570c2ef118e 0x35344394d31855e 0xbbc4638d31020e) (w 0x348c4d282af10a2 0x2c44184d199a32 0x269457040a38146 0x3464468854d1a46)) (q (w 0x27a45b382af10a2 0x3464468854d1a46 0x2d9e07887b695c3 0x9dc1bb81f50145) (w 0xdc41a483690502 0x28e5cd807b0096 0xb8446d86f11771 0x231c57088e1057a))) (q (q (w 0x214417a88df05de 0x3d43db4d19855e 0x28c0b74d238212 0x1e4c3a787550276) (w 0x2a242a785c90fca 0x2aac5be8873060a 0xaf40e485bf11b6 0x23440688ae111c2)) (q (w 0xbbc4638d191a46 0x21ca051c2af10a2 0x28c3db80f11a86 0x34640688d2311a2) (w 0x214417788c70392 0xaf45e440a3855e 0x2f2646d8cc49557 0x2aac5e488db1a95)))) (q (q (q (w 0xbbc46384cb19de 0xbd446f8ae111c2 0x2400182af10a2 0x2ee436d40a38146) (w 0x238446d86bb0de2 0x231c17a88df15c2 0x33be157885105de 0x346467784d913bd)) (q (w 0x2b8447080a311a2 0xabc42882f511be 0x97460b82ba8147 0x236c69f838904f6) (w 0x327e64f8d3a95c3 0x20c2607c3a5181d 0x2f144634cef83c6 0x3466157885105e6))) (q (q (w 0x2e72637c28918dd 0x2f5e115867517ae 0x28c698cb451191 0x26a631b89a89a67) (w 0x15544688d1910e5 0x8ac08a4d198a9a 0x236c6918a251a87 0xabc42882f3118e)) (q (w 0x352605188c9008a 0xabc42881bd199d 0x333e05188c91a32 0xcac5128b1f16cd) (w 0x35244688ccf10e6 0x231c15e8b9d008a 0x214469988df05e6 0x333e05188c9055e))))))))) (q (q (q (q (q (q (q (q (w 0x3466199857d139d 0x59a6a4c6f70d69 0xc0c06081770a66 0x304c69d8ae10336) (w 0xaf41af8c631896 0x231c19689db06b6 0x1aec69988df05e6 0x236c66788e10dee)) (q (w 0x28c46482af10a2 0x30402287b68147 0x17b46b2416785da 0xd7e12e838882ef) (w 0x136a570c75d0f61 0x162c6644c4b897a 0x232417a88df0146 0x2c12664c2af10a2))) (q (q (w 0x1ad446f4b0581a2 0x2144667c8c905ea 0x2b542044d33855e 0x134446789e90fb6) (w 0x3ac4688555160a 0x348c017802110e6 0x724591898f01a2 0x1bc44708cc911ba)) (q (w 0x49c3db82ed1a66 0x231c1b68aab057a 0x232417a88df05de 0x134256ac2af10a2) (w 0xbc4688d210da2 0x34860688d23005a 0x30242e78d53119d 0x18dc369882513ee)))) (q (q (q (w 0xb8c45988d70062 0x183c2aa8d21176e 0xc8c37780eb10e6 0x28c2c588db158a) (w 0x238466488dd0392 0xc141768d330de2 0xaf409387b716fa 0xbd446f836d1556)) (q (w 0x214446482ef118e 0xbb41158ad5055e 0xbbc46382bd06da 0x183e15788511192) (w 0x35aa459c5070d71 0x2af417087db060a 0xaf40e4854d160a 0x1bc44708cc911ba))) (q (q (w 0x234c45988cf1a66 0x28c307888f0b26 0xbd446f82ef118e 0x2b5615788511192) (w 0x237c56a8b5f11a1 0xabc42888c905ea 0x183c447859311a6 0x183e5a280a38146)) (q (w 0x28c5ce88db1a85 0x237c17988c7057a 0x2b5615788510c1e 0xaf458f81671449) (w 0x231c1ad8ad502cf 0x28c30788df05e6 0x2f5a051c2af10a2 0xd5c05188d50e06))))) (q (q (q (q (w 0x136a307c8db022a 0x2ea256ac50d076e 0xd6c0b34b0580a2 0xd4451441678c1e) (w 0x15bc36f460f95d6 0x332625486989753 0x28c46a87150d69 0x59c46382f311be)) (q (w 0x1e020b3c2af10a2 0x59c6674d21866a 0x237c37d82af10a2 0x23540b388c905ea) (w 0x28e15788510146 0x5f20b3c10316cd 0x1b4a0cfc19b033e 0x154431e8abd134e))) (q (q (w 0xc4c62e837a855f 0x2d9e2f686a6934f 0x317626d802f09b9 0x6f42a784d70279) (w 0x19c53844d781ba 0x333e0de85ce94e3 0xb52691c0db0279 0x19c43764d339462)) (q (w 0x2b3e0da8ace9a77 0x17826a1c6a91235 0x138a6a5c4a90a02 0x2c0a6a6c1050772) (w 0x2c0e1ca83970c4a 0x1c2c6a9c4af0bcd 0x35ae1eb86149ab3 0x83c1734d6d8ce6)))) (q (q (q (w 0x35c633486e69adf 0x26ca319c5a50c65 0x16ac3764d738116 0x202a6bbc66f1aeb) (w 0x39416a4d798e56 0x35f6131821a9af7 0x18726bfc3330dbd 0x32443584d818ce6)) (q (w 0x36161db84de9b07 0x1b626c3c57d0db9 0x362632b86bb0662 0x137a6c5c5ed14e5) (w 0x17226c6c4dd0882 0x15b42714d8f836e 0x364e02384f69b23 0x364a6cac4430991))) (q (q (w 0x1aca6cbc4bd09fa 0x86a388c5030e22 0x7442f24d998cb2 0xe5407184d29b37) (w 0x367e02881409b3b 0x360a6d0c30f05a9 0x2802581cb030c4a 0x28826d1c4bd09f6)) (q (w 0x369625e84ff01f6 0x1bb26d3c493081d 0xf7c2054da98cde 0x36b631a8d869b57) (w 0xdd26d7cd9d122d 0x2cdc09e4db18376 0xedc2714db3872a 0x36de26084dc9b6b)))))) (q (q (q (q (q (w 0x239a6dcc2770d29 0x9a432f48e780d2 0x36f62608d849b77 0x29326dfc5ed0c11) (w 0x1c3c50c4dc18b3e 0x118423186ec9b87 0x371e34e86d69b8b 0x2b2a6e4c3db0c35)) (q (w 0x122c3414acb8626 0x99c32f4dcb8526 0x373e18882d29b9b 0x129e25380890175) (w 0x313a6e8c4930d2d 0x330a458c9271162 0xf5c2064c4f8de6 0x374e0e183749987))) (q (q (w 0x8da6eac5930b91 0xedc6254dd78452 0x376635086049897 0xfd26edc6bb1705) (w 0x360e1ca83971b06 0x1a843048d7d0c09 0x3776254840e9afb 0x8da6a1c1251a85)) (q (w 0x37861088ddf844e 0x24c26f1c0ef1b79 0xdea6a1cd430d72 0x8443044de58f26) (w 0x2dac0db88fa9bcf 0x24b42c986fd090e 0x358c48f89130d6a 0x1aa4498851d0a3e)))) (q (q (q (w 0x49408e891b112a 0x1b5a1cbcd43072e 0x147635d86490de6 0x136a44ac5170d6d) (w 0x1bd44dd4d438ade 0x202c3584de98ade 0xd7e1af8a029bd7 0x86a64ec5ab1939)) (q (w 0x83c54b4ded84c2 0x1a8c27789ee9bdf 0xd6c465822705da 0x36ba6f8c6a91236) (w 0x247c40584f913d2 0x246c3128b030d62 0x37c447d82f50d52 0x1ac26d7c39710ae))) (q (q (w 0x27a4491880b0c3e 0x245c30c8d9d0bda 0x36bc48984fb07b6 0x23ec17a86a91236) (w 0x89c1cb88571be2 0x37ce03582369b5f 0x14411882a7106d 0x244c3128d830096)) (q (w 0x4ac10383931be6 0xaf41768a3f0266 0x24a41138daf11ca 0x23ec17a86a91236) (w 0x232c1cb88571be2 0x89c277861a906f 0x19a4354891b1196 0xdd241bc837125a))))) (q (q (q (q (w 0x19420349298622 0x33ac22183ca9b07 0x125c1b343cb880a 0x1f8a1b3c6ff0832) (w 0x25440058007001a 0x83c15f82de92a3 0x281e14c8a06857f 0x2a94336829d0d21)) (q (w 0x6ac4f54daf8dbe 0x105a6f8c54f155a 0x238a6fac4370a5e 0x3740718877143e) (w 0x37de19c8876943f 0x2f0a6fcc5ed13dd 0x6dc4174bc3892a 0x72453b4dfb8396))) (q (q (w 0x92c5528cb894ef 0x36407387289973 0x37fe17886b09bfb 0x3440b4e018c4a) (w 0x219e43380070016 0x37062b184c31b81 0x380e34e86f5170d 0x3816248849d0015)) (q (w 0x92a703ca3f16a1 0x1b6c36b826705fa 0x25f40038ce49c13 0x33960d28d2292fb) (w 0x382e01680210461 0x1732683c4c31a0d 0x8d2706c489036a 0x383e0318209054e)))) (q (q (q (w 0x2002708c6590c15 0x2e145d588018d3e 0x2eae1ad87030716 0x22e26e7c1fb1b9d) (w 0x15546a74e13824a 0x385611382ec9a9f 0x1e2270bc3cd09cd 0x2a245be82e10182)) (q (w 0x22fc55582ed0442 0x3f45db4e19857a 0x48408b87891c37 0x81c6624e1d857a) (w 0xdac54482df147e 0x22aa662c2bd117e 0x2a2416f8cc5041e 0x331615e88bf06d6))) (q (q (w 0x33166628e191155 0x21c409681030f11 0x3040d781bb111a 0xb7c10388aa911b) (w 0x1e245558a3f066a 0x30415e88bf0206 0x32d665a813c85bf 0x81c57582590461)) (q (w 0x32d40518e19947e 0x2aac01e80450692 0xc5444680d1117e 0x331446282df10e2) (w 0x223612c8e0a85bf 0xaf470a82eb0686 0xb7c3c48b7d06e2 0xb7e4558cc50182))))))) (q (q (q (q (q (q (w 0xaf445f8a3f05d9 0xb7c59188ab044e 0x121c54042df857a 0x11430782388687) (w 0x3043c48aab007a 0xaf445f8b7d05c2 0x2a061ab8d028c1f 0x22bc455860f022a)) (q (w 0xb7e15e88bf05be 0x15344ca8e1d1179 0x145c28f88b7116a 0x213c66288c503f6) (w 0x1ad437c88c105be 0x2656092884e8c1f 0x22ea307c60f0d71 0xb7c427860f1a3e))) (q (q (w 0x183e0848b7285bf 0x8da5b9c4fb19d1 0x3862662c20d0042 0xbac6628789007a) (w 0xaf470a80c1117e 0xb7c35488c2998b 0x894063813485bf 0x4ac5df878899d3)) (q (w 0xb7c45c8133198a 0x33160d4837485bf 0x22aa5c8c22b1721 0x343c442df85be) (w 0xe2a705c0070016 0x13ec6c24e1983aa 0x19a45a84e1d897a 0x18d418286dc9c3f)))) (q (q (q (w 0x173c3428c970a82 0x3886149848d0396 0xf1a63ec5ed18f9 0x140c68b4e238886) (w 0x389e37d86b49c4b 0x173a714c54d09a1 0x18dc6194e2b8912 0xc7415f4e2d917a)) (q (w 0x29561ad8a54863b 0x185c717c46904f9 0x38ce332867c9c63 0xb7c45682ef1b9d) (w 0x15ec2b48e0a9c6b 0xedc2704e0b917e 0x22f430f8e2c9c6f 0x17f41d084de9c73))) (q (q (w 0x375271dc1fb117a 0xbc46e74dd58362 0x37426e7c2df115a 0x19a43084dd18cde) (w 0x38fe16182ec9c7b 0x1322720c5190d65 0x2d82721c44b04d2 0x152c6184b618a36)) (q (w 0x391e2bb86da9c8b 0x1b6a724c69d09c1 0x19c45e84e4b8afa 0x393e23085ea9c9b) (w 0x30ce45e861f1865 0x1732511c2c31445 0x281a728c58b08ea 0x9742644e538586))))) (q (q (q (q (w 0x1aa45a288c29cab 0x188457c88b49caf 0x1fa471a8e2d109e 0x264c41388210e66) (w 0xc446b188c1117a 0x230c35a86f1118a 0x22bc16f88ad0d52 0x8446f94e2d9cae)) (q (w 0xb14023878904fa 0x13941138df905da 0x38b40bb86e30ce6 0x230c35a8e271176) (w 0x213a3c4c8ab0d52 0x1ccc71a89b5936a 0xc442a686cf104e 0xb7c4568705118a))) (q (q (w 0x1e2445c87111176 0x2d7c45b47058d6a 0x1c163c488b90e0a 0x1c163828713115d) (w 0x1c463c48b5f1171 0x30242a68a451189 0x141c45d884f116a 0x22e435c85030a16)) (q (w 0x22dc38288c10f12 0x1c163bf89f70e22 0x1ae42858abb109d 0x1c5446288bb0a9a) (w 0x1e2445c86b50e12 0xb7c4568711116e 0x1c14457877f0f86 0x22b41778b428e0b)))) (q (q (q (w 0x1c1438888b705be 0x22e45a288af136a 0x17b44f847058f12 0x1c463c48e128e13) (w 0x230c389c6250d61 0xc41e347158e0a 0xc1472588b6936b 0xbcc0fd82d31686)) (q (w 0xb7c45687051186 0x19443348e0693e3 0x22fc31a8c331182 0x2e42709c7051186) (w 0x384c5528b918cea 0x15f4709c6d70db6 0x27c43be87eb117e 0x38b6388884f0d76))) (q (q (w 0x13442a088bf1c25 0x22dc16f88ad01c6 0x1fac3bf87c31c5a 0x213c35d89f10efa) (w 0x341445549f18e22 0x187c31188c1116a 0x1c1446187891172 0x38b632886de9c27)) (q (w 0x2e0c457830f1b61 0x1e342d38c130692 0x21c406d82d71456 0x1c4442782f313e2) (w 0xb7c45687051186 0x1aec3c488b903f6 0x38d660288bc9b63 0x36c445d81bd0279)))))) (q (q (q (q (q (w 0x36c16b877f0e9a 0x213c17989f110e2 0x1c1446181fb0e22 0x26524f8c2df115a) (w 0x36c63c488b905e6 0xb7c45687051186 0x27c64f888c49c97 0x395e45e8c051155)) (q (w 0x22b417886b11c26 0x202c38288c305be 0x1c144618dcf1456 0x300c4554e5993e2) (w 0x22bc1ad8bb50d36 0x1c244554bb59cb2 0x38e438a88b51cb3 0x1df451587eb1016))) (q (q (w 0x2ed446087891172 0x1c144618e4b13e2 0xe2472982ec8e2b 0xc141ad88ab044e) (w 0x1c546e782d3115e 0xb7c45681fb117e 0x1c144618e4b13e2 0x121c3128a788e2b)) (q (w 0xf6c70588b51902 0x22e46fc83cd07c2 0x22fe38288c30f12 0x18943118e351181) (w 0x27c638288c30d62 0x18943118e571181 0x231253cc7051186 0x1c0437988af1b9e)))) (q (q (q (w 0x22ac4f888150e66 0x2ed638a87051186 0x266446288bf1c71 0x22dc40987ab1016) (w 0x36c43880d11686 0x27c440a873305ae 0x7ec38288c31156 0x230445d82df115a)) (q (w 0x12c301823a917f 0x28341fc8c330512 0x361c0e483a10c6a 0x15f435d88af1902) (w 0x202c4cc88bf0dee 0x1ffc40989f70f56 0x34416983051022 0x1e2445c8b43116e))) (q (q (w 0x1ccc16b80db10e2 0x1c5445589f1102a 0x22b40fd87051186 0x22ec460848705be) (w 0x22dc27c8a79176a 0x27c440a87331686 0x22b43c488b91156 0x1c4442748af85be)) (q (w 0x396445e4711915e 0x28ac40586b11c26 0x13ec42788b71686 0x22e438888b50a12) (w 0x22b438288c30f12 0x1c144618db105be 0x38ea388c2df115a 0x1c1446185ef0c46))))) (q (q (q (q (w 0x1e2445c84bd0e22 0x13741f08e0a909f 0x1c4442788bd1bf2 0x1c463c488b9097a) (w 0x384c45a87091179 0x28ac40586b113e2 0xbcc3c488b91686 0xb7c45687051186)) (q (w 0x27c437088b4909f 0x22be3c488b90e2a 0x21c437087111169 0x266416b80d101b6) (w 0x22bc40a880b0e66 0x22e438a81fb044e 0x1c1446182f30f12 0x213c45b82df115a))) (q (q (w 0x22ac3c488b9132a 0xb7e1cb885683f7 0xb7a1cbc44b1b75 0x1bdc6c446e19b3a) (w 0x1c463798e1e8e0b 0x378a38ac4fb1895 0x143443c47898a2a 0x215e28d88e6909f)) (q (w 0x109a438c6291be9 0x143433344278ace 0x21e63108a508ccf 0x30a2455c55718c1) (w 0x6cc67c48ad8d76 0xd9e2118366915f 0x191a211c0030cc1 0x70c53746478c52)))) (q (q (q (w 0x22d627d8cb08cc3 0xb7a45bc7011725 0x77c5d548b99b66 0x22f60de8a429177) (w 0x327a45fc29113a5 0x106425c48c18e02 0x1408944b98976 0x1bc4456410f821e)) (q (w 0x12ee2878d148227 0x2f5a211c05f0845 0x1c442348ad86d6 0x17c49948c391be) (w 0x81c63648c591be 0x150c2a5841691cf 0x274e7218184932b 0x80416b49f18dbe))) (q (q (w 0x283637a8a848403 0x17aa521c6ff1aa5 0x11044da4a518956 0x134c6fe8994936b) (w 0x149a537c1fb15a2 0x29e62f285e70952 0x2d0e2438637155d 0x17825d5c6bb0d4d)) (q (w 0x375a5dac4a90a1a 0x30343ed4bd780b6 0x166a614c637157a 0x339a2cdc7690faa) (w 0xfec26e47698212 0x30ce2a484ce8fab 0x27a42ab8433099d 0x7b40a74433934a)))))))) (q (q (q (q (q (q (q (w 0xaf43074c4b8a22 0x25d431189428c1f 0x19d430d4be797ce 0x327e33a86ee98c3) (w 0x25ba4eec9dd09cd 0x1aa44ac4cb18d52 0x20bc0e0886e99cf 0x6ac0da882c8383)) (q (w 0x18bc59c41c18382 0x179259cc61d105b 0x15d42f34cf99c9e 0xd845c34d538946) (w 0x36761138b9c9b13 0x19f434182530c8d 0x33fe0e28cfe8c8f 0x360a5bfc3db16fd))) (q (q (w 0x1bd46264d838772 0x249432b86d69b63 0x36ee35084e09b67 0x17226e7c1af0281) (w 0x54a6ebc5cd0856 0x7ec38d415383f6 0x1c7e0fd871e8e37 0x1c82394c1fb0e51)) (q (w 0x7ec393472183f6 0x1dae0fd876a8e4f 0x1d9a3b6c1fb0ed9 0x7ec392476783f6) (w 0x1d8e0fd87628e4b 0x1d4a120c1fb0481 0x7ec18d475383f6 0x34e0fd80d28637)))) (q (q (q (w 0x1a62000c1fb0001 0x1d4a0fdc28908ea 0x3cc3db4de388ee 0x21ac27f89629beb) (w 0x13f428b885e9bfb 0x19c48a4dfd9bfa 0x1f3a709cddf1c17 0x362c4ad4e1f8f5a)) (q (w 0xa3c3a94e359276 0x38c55c428f891e 0x17b46004e3985de 0x98c12b86929c77) (w 0x15438d87369c97 0x393e24386828e6f 0x394e2c6854315fd 0x2062538ca711229))) (q (q (w 0x25ac00680070016 0x193c24f868e92d7 0x396639484169caf 0x396e23b83cf07e5) (w 0xe32670c1c319c1 0x393469f4e5d83c6 0x397e21d84069c9b 0xec46c68c5d0042)) (q (w 0x8e401182329cc3 0x399634f86d69cc7 0x2f2e4348bcb10b5 0x399e13482670309) (w 0x156e3b287cb0ab5 0xcf210bc2170c19 0x1862734c2430492 0x1ec2735c22907ca))))) (q (q (q (q (w 0x1bba736c5910b1a 0xc3c6bd4e6f947e 0x39c62a68d8e9af7 0xee407f851509c5) (w 0x39d608484e09ce7 0x300273bc04104f9 0x53a317c6310c5e 0x18fc3a946318182)) (q (w 0x300607f8c4a8c7f 0xe6a625c0ff029d 0x179a73cc02f0186 0x12f462e4e7b8ae2) (w 0x18bc46d4e7d8ade 0x236e15e82ec8c5f 0x39fe183830d0ed9 0xde2740c3130ea5))) (q (q (w 0x15243654e838392 0x3a1e1b68b869d0b 0x1f6a3fcc76d0ff1 0x7f416d4e8999c6) (w 0xe9474485c49d17 0x3a3607187789d13 0x18e43a94e8f85de 0x2d241bd463b8c76)) (q (w 0x3a4618282d49693 0x9562fe82550bf1 0x3a4e2d484f90bc5 0x173a74ac7250fe1) (w 0x31d624083a318ea 0x13c026871f0ee1 0x12ac2f14771852e 0x17342a28c189d2f)))) (q (q (q (w 0xc2c3664e998b92 0x3a762fb82d29d37 0xc4c74fc29106e5 0x1a0c129867c9d43) (w 0x24a60e489289d47 0x173a752c4370cf9 0xa343a94ea78a96 0x114c22c83f29d53)) (q (w 0x35fa756c3a11d57 0x2dd26bfc70f0aee 0xff43064b75820a 0x3ac612782d29d5f) (w 0xf1a4c0c9810d61 0x1ccc6bd43c7804a 0x3ad607387209d67 0x3ade22e84530d05))) (q (q (w 0x304a6d8c5af1b61 0x15dc6384eb98dea 0x1f3c2ae4c718e16 0x10542ae47ad8f5a) (w 0x1f3e1968df68abb 0x318c636802d0219 0xcb43878c149bef 0x15dc53c89f0982b)) (q (w 0x25ea53cc1e70e1e 0xa4c3424ebb8cfa 0x29e61998a789d7b 0x12442558007011d) (w 0x9a432a86bd0a4e 0x1b6c2f381850bca 0x1c3c2bb8d7f0666 0xb6a134c62f03ce)))))) (q (q (q (q (q (w 0x22620ffc30d03fe 0x12a42024ebf9b62 0x3e41958c0a9d83 0x8b430c40f983be) (w 0x114422d867c9817 0x3b163348bd89d87 0x183251fc62f147d 0xc2c1694ec78c92)) (q (w 0xd2c1a687669d93 0x1576208855c9d97 0x2212745c3051d15 0x283a766c9690aee) (w 0x97c5ef8a8505fa 0x18bc35d8ba11d8e 0x37b60148dec941f 0x241c617c35b185d))) (q (q (w 0x1bdc37a89049d8f 0x17b433486169d9f 0x3b4e1ad86ea9da3 0xeb61d6879b0ebd) (w 0x3b4a3cdc1210fed 0x238c37b88e30d76 0x3b5e33a8a0c9dab 0x92a1aac62f06a9)) (q (w 0x18bc1a9424b8c5e 0x2a4e3178a9286a7 0xc8a552c62f1549 0x18bc54343238c5e) (w 0x4563178114950f 0x2e525c2c62f1709 0x18bc5c94b958c5e 0x28a63178a289727)))) (q (q (q (w 0x2a225e8c62f17a1 0x18bc5d74a898c5e 0x2ee63178bb8975f 0x2fda530c62f14c1) (w 0x18bc0034bf78c5e 0x2b663178ad8800f 0x2a60bc62f182d 0x18bc006400b8c5e)) (q (w 0x2476317891c801b 0x313a659c62f1965 0x18bc65d4c4f8c5e 0x331e3178cc69977) (w 0x2302679c62f19e5 0x18bc45b48c18c5e 0xa8631782a0916f 0x2ad269ec62f1a79))) (q (q (w 0x18bc6514ab58c5e 0x22ee31788ba9947 0x381a704c62f1c11 0x18bc5034e078c5e) (w 0x36be3178dae940f 0x32e2702c62f1c09 0x18bc7374cb98c5e 0x2bc63178af09cdf)) (q (w 0x2e4a317c62f1c99 0x1c4144b938e2e 0x3b6613f8e6e9c9b 0x1b742258e670991) (w 0xce435d81851942 0x3b7615e8d9c9db7 0x288a194c32906a9 0xa641528a07158a))))) (q (q (q (q (w 0x3b7e0e783611882 0x3936006800b1c99 0xe2c1c882a506a9 0x82c326860c9dc3) (w 0x2f7e51f8bde9dc7 0x1eda772c321140d 0xe3a773c007001a 0xc84774c355140e)) (q (w 0x1bdc775cee10662 0x2eba777c1ed1ddb 0xdbc69d4cf199e2 0x3bc65dc8a249a77) (w 0x33a2779ca3f0dd5 0xb0c18182ed0326 0x2040194ce98496 0x3bde18886d29deb))) (q (q (w 0x3be6183830d0ed5 0x23ba77dc31510e5 0x3b6277ec86101c6 0x1bcc5074ed98d76) (w 0x212c0728852941f 0x2242644ad395a6 0x3bfe0c286dd010e 0x1bb264fc36f193d)) (q (w 0x2a9436f4f018cca 0x2c8c76c8a889e07 0xbb276cc2bd144a 0xc244c04225844a) (w 0x17fe31b85fe9e0b 0x340a783c20f1b7d 0xaf419a8b0b147e 0x28fc1918a169617)))) (q (q (q (w 0xcbc7744a1786d6 0x1c0c681cee1063e 0x2a9414d80b09dd3 0x2040be8185033a) (w 0x3c2604c80b0833b 0x276637a8aa513b1 0x3822785c3cd1bf1 0x1aec3758f0d86d6)) (q (w 0x92a788c6f51e1f 0x92a789c29d0552 0x6140bf808702b2 0xd343a94f15954a) (w 0x3ba60f38ee89e2f 0x92a78cc20f15d5 0x286a1b1c36906c6 0xa946744ee59dca))) (q (q (w 0x33a61ad83890532 0x3c0a78dc6511375 0x3c6a781c6890ce2 0x81c5754f1b8de6) (w 0x34005800e9e3b 0x97c36f400f800e 0x3c860fe85fa9e3f 0x205a791c43d0811)) (q (w 0x3c9642580f10206 0x1a5a505c2891415 0x37e44b34f278952 0x3cae01e82309e53) (w 0xe3a796ced713b1 0x3cbe381835b054a 0x281430c82231549 0x1a42798c5770bda))))))) (q (q (q (q (q (q (w 0x3cb2799c6690552 0x2c7734f2d8aee 0x3cd635189ee9dcf 0x83c18e8a070475) (w 0xe441528352863b 0xe7c4f743919c32 0x2a2413b82309c33 0x2b967858ae49e6f)) (q (w 0x3c2e38584970bcd 0x8ca55ac7171569 0xfca79cce63043e 0x9a453c442b8856) (w 0x83c641897284d3 0x77c6814a7983fa 0x156418c86d083bf 0xaf419f46d197a6))) (q (q (w 0x320e0938932867f 0x38c430c4f3b825a 0x222406e886a9c63 0x8841918a249e7b) (w 0x3cfe15e8a1705da 0xc8c110836b05d9 0x3d0e02386189e83 0x1aa47a2ce2711ed)) (q (w 0x1aa479f8f449e8f 0x3d261cb80329e8b 0xdb470a4f4b8c1a 0xfa47184f4d9122) (w 0x95c1254f4f89ca 0x1ac731823704f6 0x1a8c1748f4f11d2 0x9ee16288290586)))) (q (q (q (w 0x1bba7a7cb0d0d05 0x4b47a6869f04f6 0x23bc2c9889106da 0x3d162c58f451e7e) (w 0x8c47a6c259147d 0xb9c1138f5185da 0x24540338f53841a 0x89c19f4f55857a)) (q (w 0x162c1b880d11db2 0x1aa468f88f6867f 0x74c4774d1f95a6 0x3d1419f8ad31a3e) (w 0x28fc70a41d381a2 0x34419fc2bd1646 0x3b666b188f49a3f 0x268c2678ae509cd))) (q (q (w 0x39c43ed87d913d2 0x291447c4ae58a9a 0x4744488ae51ce3 0x23bc35488f715f2) (w 0xf344f74ae59e8e 0x17b44784f5789ce 0x26942a68b771eae 0x337c3ec89a30fb6)) (q (w 0x1be437888f511f2 0x2b9442981c90d6a 0x23dc3eccf4711de 0x74e35481d31a3e) (w 0x2b960b5832b1615 0x21dc06e838310a9 0x2c2c54081149617 0x2a5c170820d15ca))))) (q (q (q (q (w 0x238a540c0d1057a 0x2a0447b8a97968a 0x3c720e9c6a903a6 0xda61b483630646) (w 0x2ef2540c2dd1e6d 0x3d046884ae58b16 0x3cac09a4b0b857a 0x884176836904ee)) (q (w 0x3c416e82bd0646 0xbb45ff86a684ef 0x4b41b1839f073a 0x4d451f8aaa86d3) (w 0x9dc575820706d2 0x40c07882bd09ca 0xd8a13bcb0b1e7e 0xbb21b4c2eb111a))) (q (q (w 0x51c7a8488d947e 0x4d20a3c2dd057a 0x3040a3810d06d2 0x2bac1038a3e828f) (w 0x89c15e82ed028e 0x9dc19f84e50996 0xc090810c828f 0x132c19f81470182)) (q (w 0x3d143ec410d84ee 0x51e354810d11ee 0x444291802d1be5 0x30435c8e270292) (w 0x23dc27284cb0293 0x89c0a386a9021a 0x9de3838e46828f 0x9ea16ec6e30d69)))) (q (q (q (w 0xdb40bb82ed025a 0x164c31b889111e2 0x1f6c4128ce10da6 0x2fbc55389e90f86) (w 0x1bc447788f90a9e 0x89c35a8e2711ea 0x74c0a388751ac6 0x2a5c354810d11ee)) (q (w 0x436354810d11ee 0x8e20a3c20b165d 0x5de14482931186 0x23320e9c5651199) (w 0x38aa13dc499094a 0x16b4466433f8396 0x16b62d68f0a86d3 0x211a3ecc5b51199))) (q (q (w 0x1c2c68e4a978526 0x2aae597824a954f 0x2aaa585c29317b9 0x9d454482bf174e) (w 0x1cc13ac2370476 0x78c1c342bf841e 0x19c02d87f69557 0x2ffe19182e697bb)) (q (w 0x9d2670c7931009 0xbc7114275841e 0x18fa017c6090c0e 0x15d4006463f8c7a) (w 0xccc4714d118aca 0x115433f4d1f90ea 0x1d3c6e744558d0a 0x38ae33788cc9c47)))))) (q (q (q (q (q (w 0x2a923d4c7a90281 0x79c6814e478506 0x3c2e3398a0c9a07 0x18320e9c57503a5) (w 0x2332795c64b0766 0x1f6279bc5a10b56 0x14441947d98b7a 0x3cfe0d181e50282)) (q (w 0x3d062b185731c99 0x16fc4e581e114e1 0x1f0c4128ef69397 0xb527a2cbd30ab2) (w 0x272c43580e305de 0x1ccc3f485f9074a 0x1aa44c988271042 0x3d1444486370622))) (q (q (w 0x1aa44c28637021a 0x26244bb86ff1397 0x34a27a2c6fb0d52 0x3782694cb5d0742) (w 0x1aa47a3c91500ce 0x38ec0238e2e9eaf 0x3d662728e2f9bf2 0x3d6e10883bb0c19)) (q (w 0x139c0d78eb70b35 0x5dc4d187ff0ea2 0x89c3bb877d079a 0x1aa449882d51bf2) (w 0x155c17780e30622 0x3d640868aed0a92 0x1bfc4c28f5710d6 0x1aa44c48f450b7e)))) (q (q (q (w 0x82c5ed823482ef 0x1df60d78b688eef 0x3d6a5edc3d11cb1 0x396610883bb1e92) (w 0x17b47a2c2271c61 0x5de37d81769e93 0x3d5e0398de11229 0x3d6e48a806717ed)) (q (w 0x2fda7aecadf10d6 0x3d7438c4f5f80e6 0x25bc086898906e2 0x3c827aec6a902ee) (w 0x264c4108ddf0fd2 0x20644b680670c6e 0x3d86086831112ce 0x377a7b1c5931635))) (q (q (w 0x20843f486371e42 0x19c45087e98d9e 0x15347b188a5112e 0x47409081171ec2) (w 0x5dc37c810d0622 0x164c6c74f219eba 0x2c3e0e58b0e9b1f 0x1be4413899312d9)) (q (w 0x218417782d50e66 0x5dc1648efd12ce 0x3c8408683111eba 0x1c4587882a9dfb) (w 0x1be443487e90c6e 0x2b7c4318ab310b6 0xc447908efd0a9a 0xe6a3f4cf5d021a))))) (q (q (q (q (w 0x28c46bd4ab3808e 0x1a8c57c8e309463 0x377c1048a3f05da 0x48408b8bdd0f36) (w 0x1fa47ae84e5044e 0xa246a28848961f 0x2ec46ef823300e2 0x2c9426981fd0bee)) (q (w 0x1d2c51589e90ffe 0x2c54113813d0e8e 0x21b407182ef0392 0x1fa44b88979161e) (w 0x1fa67ae8177021a 0xffc1628e591031 0x5243718e3105da 0x17b41138e3b008e))) (q (q (w 0x13942658d631e52 0x17bc0bb810d0592 0x5267ae87e90d72 0x2be4587c1211e91) (w 0x17b46f3881697bb 0x2f744268127025a 0x20844ff84cf0742 0xc442728f630d9e)) (q (w 0x1fa40a48adf0a9a 0x2c3a0a4c10d1eba 0x3d743f48af909ca 0x18240fe8b24961f) (w 0x27a426983a10bda 0x38c09e87471456 0x2c3c43682ef0392 0x5244b887e9021a)))) (q (q (q (w 0x1c0c487414982ee 0xbb20bbc6a912de 0x1bf448247e9935a 0x5de0a481770df6) (w 0x2c3e23a82890d05 0xc1418c8edf1111 0xb3c2fd4bdd9312 0x89c7318914859f)) (q (w 0x1b3c5ee88a69bcf 0x1f0c3ed88251baa 0x21ac07184d113d2 0x36741618a071bce) (w 0x15340a4890f021a 0x2f760bb86a91312 0x173a6f3ce950c89 0x27aa74ac1c7091a))) (q (q (w 0x3b7e556854f037a 0x241c31b880f16ed 0x19c6ef81fd0422 0x2d646b443838706) (w 0x18dc4838b090d72 0x21540718adb0c6a 0x2d1c37c890d0706 0x153437e89d50996)) (q (w 0x5dc2df8bdd13aa 0x5260a4810d09ca 0x2fdc4e58de112ed 0x2624354891500ce) (w 0x243c354886b12de 0x47445341778d52 0x4341888f630707 0x5dc35489890a9a)))))))))) (q (q (q (q (q (w 0x5de354890f10d6 0x71402882931691 0x12944c288470dfb 0x33e42d188cd0946) (w 0xfa429385eb0bca 0x3a343a3480f826e 0x74440749cb827a 0x1df6177877c901f)) (q (w 0x127446686c11d0d 0x203c2f389450922 0x1df445385af03a2 0x2bb42a085591112) (w 0x52427284cb12de 0xbbc07189890622 0x434354890f02ee 0x434487817715be))) (q (q (w 0x22220bbc6a91312 0xc14509477d83be 0x26246818ee11112 0x21aa509c1ed101f) (w 0x284c4b74b49823a 0x37c43be4a1390d6 0x21ac5a488a70b26 0x1aa40a4810d1426)) (q (w 0x128c2f5477d82ee 0x15640288b409427 0x79c0f78889108e 0x38c3548a550346) (w 0x2d661598a1a9693 0x75c42380510275 0x1f143a78b590346 0x25bc2a680e309a2)))) (q (q (q (w 0x2f76354810d1692 0x26745a083eb0b8d 0x2f7445385930362 0x1eec4f489a30fb6) (w 0x2d244b7854d09a2 0x2d2608680e30d52 0x2f7615986691e4d 0x171c12f858b17bd)) (q (w 0x29602580a50476 0x4ea6f0c49f0d31 0xc6452c8389014a 0x73c0eb8889108e) (w 0x1d3c1b08b590346 0x27a43ed87c50eaa 0x25bc2a680e309a2 0x296159898917ba))) (q (q (w 0x171c1e6804b1949 0x164c0d8899d1682 0x268c3ed80a5114e 0x153426887bb13d2) (w 0x25145ee896f0a4a 0x52427284cb1692 0x4dc0bb86a91312 0x296086877d01c6)) (q (w 0x377a2e3c5a11199 0x12c16c8b4983fa 0xc643e28b410e66 0x79c4448bd30ab2) (w 0x26240a4880f0346 0x1df407181770d52 0x75c50d42d9821a 0x3a5445388470562))))) (q (q (q (q (w 0x13444f487db1baa 0x261416c896f0a9a 0x5dc3be80e3014a 0x1aa44c48149021a) (w 0x5de1618d9c814b 0x332216cc1af0279 0x28ac6bd43cb8796 0x52435a80a48efb)) (q (w 0x5262d78d9a814b 0x28a2407c15b02f9 0xc144c94a1b86ca 0x27bc1ff82389453) (w 0x1bd44b74b59844e 0x29ba5e9c6a9014a 0x29f472d8b1307a2 0x35843ed87dd13d2))) (q (q (w 0x279c3798985090e 0x1b1c086811d114e 0x25141d28931014a 0x1aa44358bd30d52) (w 0x29f47ac897694fb 0x20b44d64a7d8d52 0x20b651f82ed0586 0x24541138ddf0412)) (q (w 0x2f763548b1380e6 0x32960e5829306f1 0x1aa44358bdd14f9 0x1e9e3d3867c94fb) (w 0xb5416b830d0409 0xa9c14d824a97bb 0x396e36389e69b37 0x17dc3a9828d0d09)))) (q (q (q (w 0x7fc16a8b25060e 0x1ffc26980e305de 0x152c2e08a2b13d2 0x4f459f87470e96) (w 0x43417780e31262 0x29f40e4858d0b22 0x2f4c37989851cb6 0x2d6a746c6a9014a)) (q (w 0x17043ff86470cca 0x4f459f874b0a96 0x162c07189310d8e 0x16342c8810d05de) (w 0x229c72d8a7d0392 0x1bcc4c286bb0b26 0x3a3435480a517a6 0x3a36148837a8c8f))) (q (q (w 0xf3423a84051289 0x139c2e683a1074a 0x27a44d187e509a6 0x4f43a387450e9e) (w 0x4dc27285bf0a4a 0x3bf60e485258996 0x43407186a905de 0x396c53e8bd30c8e)) (w 0x790c6a9014a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982155915292),(15,7674638256168252850309),(19,66800826099900788803485832),(23,8449626715836416032917),(31,15167725703),(33,113260906135695),(70,544755581855044992760196268165),(81,1376313),(82,9297920179767735935061),(105,168797668150216573936684183442075429158916),(116,1004420927289032734),(117,136902553690209),(124,68916889154720540321357977),(134,92914571714612),(135,954862087519273109),(137,139104932700348),(138,106115557138606),(141,7969952822025367224453),(163,1139536614974136489),(164,9445746396616224661661),(169,2150128559605231334346751075393563),(170,3136252754349661560840),(175,9224371956933029240979),(179,815243902068105350),(184,837758051981418645),(187,12953542825),(188,14362673273),(206,42041297915282864026091046714267992197),(207,8228238736214193242252),(224,711654512695975969),(233,9150598491985956544632),(239,1153027618821611673),(253,1153054011596349489),(255,93091014645394101443600404),(256,11363649243757330726917),(257,1315079681447600132),(258,1315106069726666756),(267,1062975419295572101),(274,104465551401095),(288,1806001728584532012),(291,77380144857956366622785709),(293,12483674284),(298,107605171312670934074556420),(308,42041865961419791052419105605586976916),(311,10551960975468025610271),(314,1139536611954204808),(315,9335178538108174434461),(317,9150598490336890331256),(318,963883583378350214),(319,16040476847),(327,1248986025796747394734326425294449235749904430),(336,16174817457),(337,72845455265533977341075596),(342,99135754586070623149162501),(343,37783101264009320020279328),(351,9335083936124767641753),(355,96718234826099057001496593),(359,107598382910851808221372437),(364,10330469446041534144532),(366,16712065215),(367,548888),(395,1711436585461260333),(397,307041168527758110209454997532),(398,1031430429688012936),(401,103915996954781),(404,106115691421877),(415,12986944727637813633041),(416,1135012671898681500),(417,279805884528888644087987830792),(419,4612172440176251281428),(425,106115691282591),(426,12953575596),(431,9445872482560639467693),(433,12819202207),(435,1135039612551176399),(436,74961702855362755492569208),(446,5132068674704774976970396268994613),(449,136349710483486),(456,77378373745318368485040281),(457,80273342496835),(459,138554573168781),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(468,263407994123715282749315435502526718220154641978753055),(469,14315051745353585434628),(470,10810242428942808555524),(471,11953940565911115702276),(482,1026937276964864197),(483,954875284611965065),(484,1026932878649892996),(485,42540184490400455946929042787837460656),(489,1468220762757849094),(499,981902380739747986),(523,15053020595190753755202),(525,112709740839044),(527,113809252466820),(529,1026931228040044679),(530,120406322233476),(531,77380587593325485431103688),(533,99135754550044025355288644),(537,229256563695693),(548,11275542649),(554,13577312604388730724400),(583,2271892346101135253292025345753104),(595,72845344589573134576918664),(604,1080987069898621072),(605,139104932864213),(612,1080994217999302828),(619,3579051193655133184025),(654,139104396026076),(658,337580048454271288243168121519588948254740),(685,2150173130585465956269840052797468),(686,12839492374438441771036),(705,1135030266232471708),(708,3088737),(717,262472306053458110236139733022),(718,262472003637517751443241058334),(726,76473450434699699634307231),(729,1139531116677685405),(732,7969961829225025052831),(739,9150598493085468557432),(760,106692315812000538479468600),(767,107599010140684363212816420),(775,117110136447109),(776,16712057058),(777,990910679572709445),(790,1135039063399366828),(791,1139543209829449917),(792,972865490711109768),(793,68010194893611054185111712),(797,2292182188181463838263381710028846),(799,2535581007852476998544656895000622),(800,13134644787616005333065),(801,1711436584655921197),(802,13429734148748914294828),(803,636376139828978503962292052053),(814,201218077605934),(815,1135039063399170220),(816,4612122903329531953181),(817,1153060609002741965),(819,9335065928324669931654),(853,27112964182),(866,124259512541371),(872,563009332753899549),(880,186922681524277),(894,279796514173050885457527865361),(898,139103590424749),(900,125908511432873),(904,16980517054),(905,1693419987928686648),(906,1031445275377049801),(909,1751936540138848260),(910,1531277205324406804),(911,1769950938648330244),(912,1787965337157812228),(913,4612172460519162552345),(914,1751958533056086060),(915,1823994134176776196),(916,1842008532686258180),(917,229254349103172),(918,96718677547953527026221088),(919,1711493765636530268),(920,3514653),(921,3547445),(922,990909030104334357),(923,21763099804354644795244548),(925,3318025),(926,3318029),(927,3350799),(928,3547409),(929,65289669037080275546341511),(932,3449113),(934,3514649),(935,3547417),(936,19647258430254538794672148),(937,262470492037476332793191841836),(938,3547421),(939,3383583),(940,3547423),(942,3252517),(944,972865490711117959),(945,1769972931565568044),(946,14352044320389790793794),(947,1783483730447679532),(948,959376134184804486),(949,1819512527466643500),(950,1842030525603495980),(952,18610672720312785016853349397329739785),(954,3350833),(955,8449626694393858932872),(956,1878034033720860692),(957,1715904447135522852),(958,15384967399179978973213),(960,125906699329709),(961,139102650900639),(963,1801474489457164318),(964,1031441426146336915),(965,96718677547953526690521113),(969,3547457),(970,3252549),(972,3252551),(973,1134991228535865468),(975,3252585),(976,3318087),(979,12138466567739165966416),(980,257515709381282300087240957960),(981,3514697),(982,2515281263158786803703400460992540),(983,14942340130748496445506),(984,14610298737421724516418),(985,3318109),(986,80273342496875),(987,92368775725188),(988,122060220833993),(990,562996686424023069),(991,563009333223923780),(992,3984965149813551693844),(993,3514709),(995,137454121795731),(999,1139514621720789020),(1000,1026900988382969956),(1002,66498779337646440900501652),(1003,900800198816596040),(1004,1117015316825890936),(1008,4612194980716792684617),(1009,954843394345042004),(1011,32644834507269867032854596),(1012,15973466278),(1013,3481957),(1015,981897982156210240),(1018,1531277205727518788),(1019,1134987379439861884),(1020,1652879341253935148),(1023,3481969),(1024,1153059506269577376),(1027,1080944183911415920),(1028,963850593599782998),(1030,3121529),(1031,66499000473372251483439244),(1035,684627416702812184),(1036,1008886589873487968),(1037,137454121820307),(1038,1927573629621936148),(1039,37783101282028116576018457),(1044,810728206269186100),(1046,1409190),(1051,14563614787),(1063,8892362091552025682056),(1067,8892362091551219982469),(1068,8449581680390435315848),(1075,981897982155882520),(1080,15053034108739421585474),(1084,111225787599526599590420497),(1094,11946786982),(1098,140754200207513),(1099,711649014467035166),(1109,1878069770868924493),(1110,17181450415),(1111,11806208971939372064785),(1112,33852395074151213481426960),(1113,16711868617),(1114,74962293115141568198664312),(1115,132504104640672),(1116,382842805724381204),(1117,123708011421849),(1118,3579051200253008257049),(1119,37783101241484723672686624),(1120,139104395731125),(1121,1117003217701371920),(1122,9150490364358582894712),(1126,1117012568181407864),(1133,12752167078),(1139,1139516820744937641),(1150,13221699716),(1157,13134824933800324931652),(1162,136349710581880),(1164,9445818464106740195533),(1166,123710025072775),(1168,9445872513899875238061),(1170,77380587633869427754893516),(1172,792319407653467451461200158745),(1173,633901773527709959895014596805),(1175,633901773527669425848832401556),(1177,1116972980930379896),(1179,1031423831812767891),(1192,981901280825409620),(1199,981902380337037398),(1205,1008926177124515936),(1214,1080983771162443888),(1216,36573843258877928788131872),(1221,5132068674705623946038599567777845),(1222,2892057),(1223,99517413433477),(1224,6383316631413488566420),(1225,1711436585461653564),(1226,123314344747336099095494722),(1227,1896074823731028036),(1228,3416421),(1229,28412966809695373456777224),(1230,1540284404713701407),(1231,11363577188362517651481),(1232,972895731106570438),(1233,3383639),(1234,3416445),(1235,940931148534558564588303261728),(1236,1589839395522650204),(1237,4612172460519766851616),(1238,15973376166),(1239,140753462083795),(1240,4612122919271846371357),(1241,544759509646406076895413289100),(1242,995412079304810661),(1243,1130524467246309524),(1244,77380587570808037050065044),(1245,140754468831452),(1246,4612172464368527114300),(1247,7969952822025367494789),(1248,11363464596172608610329),(1249,11363487114170745462809),(1250,8006697641899207491636),(1251,8006751685094735937600),(1252,977347095474798616),(1253,25691887528330433447272468),(1254,977347096280104984),(1255,139102986444988),(1256,9150310206077084893214),(1257,594282856124500891624589729940),(1258,141303955292224),(1259,562996687027806228),(1260,1139534415548235933),(1261,139102986444981),(1262,194070111248454),(1263,16980582616),(1264,15348127970173423058976),(1265,1445708813008764960),(1266,977365238222078024),(1267,141295566651456),(1268,3416405),(1269,1535780805556273184),(1270,3579051200252807127069),(1271,15168225449),(1272,5192923328738667914020240177209492),(1273,124259243991206),(1274,1017897084441395224),(1275,3514721),(1276,2892097),(1277,240188780329896536974230421536),(1278,19647332235249631598247968),(1279,3449173),(1280,9335025395928628043977),(1281,140754468831420),(1282,139103322210492),(1283,106115355779241),(1284,8117540287063462060180),(1285,11806776492014082392096),(1286,139104194666718),(1287,1139543212245631172),(1288,132507191689388),(1289,77380144799410672119685280),(1290,968384434159108228),(1291,860287045972762772),(1292,9445872513898734166197),(1293,12819243173),(1294,1153027619291390105),(1295,5192923331760687188994212902412309),(1296,9335025395928627650708),(1297,9224227824150619873437),(1298,12617949332),(1299,972890232944377992),(1300,1711471770639147109),(1301,3416373),(1302,9445872508949925167261),(1303,1265544484398473236),(1304,12581062299976127127581),(1305,68725181423645),(1306,3837377677627759034388),(1307,7969952819276588228755),(1308,8855464059666629992472),(1309,15973531817),(1310,139100368904340),(1311,1564844),(1312,229253879201812),(1313,8892344075504718184593),(1314,2072825),(1315,7895931627206777421888),(1316,3449209),(1317,176479737282616),(1318,9335052421375286984858),(1319,139103322153148),(1320,77379554481080115246923921),(1321,869294245496037512),(1322,1153054008711389344),(1323,84121498599454),(1324,703187724824897537175839735820),(1325,1153054011731583152),(1326,1085481320790540360),(1327,1715904447135522836),(1328,9445602264933125587089),(1329,4612122898381125427225),(1330,37782326446708430479990809),(1331,37782326334113491791937556),(1332,14020088508101866258492),(1333,1711436584387575837),(1334,7969952819276588228756),(1335,462801633332184016474497205829285567700998),(1336,74961370570743159851262072),(1337,1031448573777617060),(1338,16711852233),(1339,711652310518341665),(1340,13134897024933561196648),(1341,62870046267194771252543621),(1342,636376139828978503961755164696),(1343,257520848090832965900827885576),(1344,626455393059973521956687487112),(1345,257520848090832965900962103304),(1346,140754468847838),(1347,9298240002969432588484),(1348,139100905971886),(1349,9298023808193998979227),(1350,229256563753020),(1351,4612122919274463854624),(1352,37783101264017566357487648),(1353,76171182104325592368906373),(1354,229256563884092),(1355,9150233644884560453681),(1356,9187487472685860585624),(1357,194069977014340),(1358,12986944727088862855199),(1359,1139536614974398660),(1360,1139536614974398628),(1361,1139534964968611987),(1362,139100905914525),(1363,9335178533710396661980),(1364,137454121795771),(1365,7121298999746992775313),(1366,1531277205324603421),(1367,37782916796576829731733536),(1368,209463139803204),(1369,13355860100),(1370,1085491218207735965),(1371,8412616123095850721344),(1372,19647332235249631598215188),(1373,1531274456545533977),(1374,12987016787981905764384),(1375,140753663525040),(1376,1531292598487195673),(1377,37782510954696408232796192),(1378,16845750444),(1379,176480005750844),(1380,37782916652441848634540064),(1381,1711436585461358637),(1382,11806713380046312505376),(1383,12987016787982039638033),(1384,1531279404817883209),(1385,810733705034899477),(1386,8449622216635707965641),(1387,77380144799408473029337248),(1388,1153027620096704657),(1389,563009333223923732),(1390,563000536660934676),(1391,4612122914324849532953),(1392,10810269458237556883522),(1393,8855464086055177527368),(1394,137451705065567),(1395,4612100385330992422932),(1396,16711852185),(1397,12617949348),(1398,4612100396326712680473),(1399,58035080926042198874169369),(1400,102266125492391),(1401,4868332964281059952614886513688712),(1402,66497856896837421320347788),(1403,1080956276055875657),(1404,16711753881),(1405,125909249327173),(1406,229254349103124),(1407,3579091739247865233428),(1408,3579082728199984250900),(1409,4464621025926817800248),(1410,99136086640974748669124625),(1411,99136086640974748803276808),(1412,15369552038),(1413,2535581005434108737882547497992209),(1414,3023201),(1415,13577744987886713684072),(1416,12147916837),(1417,1117003219849126008),(1418,141303955292272),(1419,990912328638914717),(1420,1531279404348022804),(1421,37782510954696408232853535),(1422,117658348617861),(1423,103366241173637),(1424,7379454324941129851014),(1425,99517749108884),(1426,11363577186163292930073),(1427,16980582641),(1428,2695449),(1429,2109568691251464602314677927706632),(1430,756683907134595081),(1431,1139536614974136484),(1432,186930197864468),(1433,864776896871931929),(1434,140754200223957),(1435,154487088513044),(1436,1017922379920539814),(1437,12986944728738130567197),(1438,633897844481704544924962390160),(1439,3394583746319357255700),(1440,3394583733124747919368),(1441,309519165702428384634585186336),(1442,2040001),(1443,12886270016),(1444,11342512165),(1445,1445686268859195412),(1446,19647332217230833632878612),(1447,1126004373065261210),(1448,140754468847806),(1449,472918787079029052231194509337),(1450,1157564209166614592),(1451,1031448573777313925),(1452,1017932826287669417),(1453,137454927200415),(1454,1711436585125814325),(1455,16711868629),(1456,8301940149613870915732),(1457,66497856775239681491239059),(1458,62870636653085369849487502),(1459,137454323122354),(1460,2213861519563484766228),(1461,3579091736498750930976),(1462,1481715065878159368),(1463,3579060207452397240351),(1464,10330428911995687477267),(1465,968391031363379333),(1466,8449599696438547423365),(1467,1711436585461653596),(1468,7969898751339095335045),(1469,8302007728900404797638),(1470,12617949317),(1471,1013430327178879177),(1472,136353871331448),(1473,137454054727873),(1474,106115557081245),(1475,1153058958661370015),(1476,102767107283366575700705300),(1477,562996686692261913),(1478,257515709381291294091886362632),(1479,66497856833789775383339156),(1480,1876143),(1481,1085491218207908000),(1482,1153027619291398301),(1483,77379554481080115515695264),(1484,77380587521266241387438240),(1485,12752142511),(1486,12953469094),(1487,103366240837765),(1488,9445872513900143747260),(1489,9445818459157528420528),(1490,1031448570488758405),(1491,124807187701924),(1492,9445872506202488479932),(1493,139103389237426),(1494,77379997225458082443272352),(1495,1153043562075881631),(1496,9298185943824139460677),(1497,5030552625516973389041000359534712),(1498,77380144799411771899814089),(1499,1031423832416747653),(1500,140754468446389),(1501,972891882211311751),(1502,137453853196399),(1503,99517144924293),(1504,8855301943827497287845),(1505,71939277553794800009076881),(1506,117110941851805),(1507,136904298733721),(1508,1139547610224697512),(1509,8855337958878606925848),(1510,9335065929974743187604),(1511,138004749754540),(1512,139101174472878),(1513,636376139828978503962359160917),(1514,8855464075059792781364),(1515,92919739654279),(1516,15973785798),(1517,17614096576439607659686152916426702852),(1518,762659319474267696775185989636),(1519,140753663410348),(1520,140754267390015),(1521,125355601207437),(1522,8412616104406569263134),(1523,1080989268317249641),(1524,8412670170691841892436),(1525,9298240002412830990441),(1526,8855464092651978825812),(1527,810733703222796349),(1528,42540427933789595742189732397735125202),(1529,8412616116501197168692),(1530,9298185943824139755625),(1531,16174620808),(1532,1878069771674361916),(1533,1661896989560578108),(1534,1458351),(1535,815247201072816276),(1536,8301994206003068993669),(1537,16175087785),(1538,16175112361),(1539,9445863491304303337649),(1540,106389641527147772022104089),(1541,15168225415),(1542,1878060425221546020),(1543,102762421323924269040902169),(1544,99136086640987943144554504),(1545,140754468716734),(1546,76472970819353782246613160),(1547,106115355779217),(1548,123314603042287727034376258),(1549,111225344864159682825683021),(1550,12986944727639021322271),(1551,1657386792460812336),(1552,10330559518034148663315),(1553,1080994217999442092),(1554,9150589481488167305336),(1555,111229993457177056514539565),(1556,2535581006341135288118527773671456),(1557,972895731106570441),(1558,62871559003799854209179781),(1559,16980361409),(1560,12987016787981905797152),(1561,1531292598890307652),(1562,111225344855152483168288847),(1563,118210385412126),(1564,13134644792564009181252),(1565,13135216812939207835715),(1566,12987070831176964505632),(1567,208924121587772),(1568,106115489988768),(1569,15385147569556574478372),(1570,990910129817329812),(1571,8117535783463566090397),(1572,1117010915759259768),(1573,7969952794534355206277),(1574,140754468716703),(1575,1139543211775533215),(1576,139104396099806),(1577,139104395968702),(1578,132506050896053),(1579,138552894587004),(1580,18611342099259593226771535723690819600),(1581,208915598762076),(1582,990910679573217413),(1583,1711436584052072507),(1584,13288988838),(1585,139101174407316),(1586,3088665),(1587,1135029716073283614),(1588,140753663295664),(1589,1153060608667033781),(1590,139101174407332),(1591,140750441906225),(1592,76473450434678256271859860),(1593,141295566585920),(1594,881519697280694527320983674912),(1595,154489504727096),(1596,4464580470987431288840),(1597,140753663410366),(1598,130857253396681),(1599,132506319511753),(1600,990910129817288852),(1601,1116980127755960440),(1602,99135754568059523376398344),(1603,108312969494662),(1604,96718677547955176494858271),(1605,99135754568056224505602065),(1606,76171551124774360572231870),(1607,76170185763930494244798588),(1608,3088713),(1609,16174858406),(1610,8117535783463230546077),(1611,36573843258876829008003104),(1612,96716463898127886784397343),(1613,1603340298196131908),(1614,1153060609002840271),(1615,137453853073567),(1616,139104395952316),(1617,8043748802220925706372),(1618,96718234970215894479208465),(1619,137454927200423),(1620,16175087791),(1621,4219251282054889266484086431613062),(1622,130857119236286),(1623,132506051076297),(1624,136354475016279),(1625,139104395968693),(1626,19647332235249630188871700),(1627,9335169515514481582200),(1628,9335115471767049961629),(1629,132506050896044),(1630,1603338648726937645),(1631,9445732883618252595407),(1632,68916741670855888258367620),(1633,972891882614497416),(1634,96716463925156082222358557),(1635,8412697195593711812805),(1636,9445818463006959935664),(1637,16846274758),(1638,37782916652445147639250976),(1639,12986944727638283100185),(1640,1121517267924459668),(1641,1004420927825969182),(1642,122609975451678),(1643,7969916788280344584325),(1644,111225787599528250737033264),(1645,1126021966526472382),(1646,8855446076609772716231),(1647,12987070831177568526368),(1648,3023169),(1649,1878069770600489028),(1650,10330428911995620401177),(1651,123159664599136),(1652,633900865873916376712977064088),(1653,972891882211819653),(1654,7969952822025031950483),(1655,869287097865052176),(1656,9445858998152183775391),(1657,959366238379032733),(1658,53198639737299335484866695),(1659,871608923411475773052359835680),(1660,9445746396616225054880),(1661,1067478469435760772),(1662,132506990543024),(1663,96716463916146683206115345),(1664,12986944721041146249247),(1665,1153045212618367133),(1666,132505581199529),(1667,120411020517574),(1668,14966915271),(1669,119859250970779),(1670,12987016787982040137801),(1671,12986944728737324933137),(1672,1013431426018943123),(1673,77379554490087314904653984),(1674,139104932864216),(1675,16711950552),(1676,139102516682909),(1677,16644374615),(1678,9445872513900143747292),(1679,9334903780586948034588),(1680,125906229502109),(1681,10330428911995687510041),(1682,16644751528),(1683,99135754586077220420763656),(1684,114856402210834593568268341),(1685,16711876801),(1686,14056855885013754445856),(1687,15839568036),(1688,16711483456),(1689,1535760462040702996),(1690,11275542614),(1691,1697910392141512736),(1692,1080989266169765993),(1693,1153054010657595551),(1694,16980123808),(1695,139104194404542),(1696,1589824000480419869),(1697,9335065929974743187652),(1698,111225344855152483302244369),(1699,7785431306752970793092),(1700,16980582593),(1701,77380144799411771899830473),(1702,8117540287063193264261),(1703,4612122919272651685917),(1704,6973432263148254756896),(1705,77380144799411770892746909),(1706,8412530547011919970436),(1707,1139516821281767452),(1708,76473450434700800018350225),(1709,1080956277666685001),(1710,977398228403298425),(1711,8153897781426227773460),(1712,12986944724889504325663),(1713,2040049),(1714,136905171419233),(1715,1153058958459920543),(1716,15839568068),(1717,130857052004553),(1718,15168299209),(1719,1031427680908943508),(1720,140754267545822),(1721,4462669916623847844076646281920645),(1722,1153052361591742654),(1723,1153054010859184318),(1724,207264116547652),(1725,11363577191111296720925),(1726,8449559153044570308740),(1727,1139540463197888669),(1728,124258707095718),(1729,65289853509024612403519621),(1730,8449581680390569533588),(1731,9335178530960543547549),(1732,1153058958661394591),(1733,125908377215140),(1734,972894631594926228),(1735,12986944727638753157151),(1736,8302007727800557535380),(1737,999917878962176135),(1738,1080994217999245484),(1739,1121518367436087431),(1740,71637304344289428509073540),(1741,102266461036689),(1742,12953469097),(1743,10330505474838620217361),(1744,11363487114170745462804),(1745,1139528917520589001),(1746,1139528917520195737),(1747,8892303534860459868296),(1748,1153054010657857726),(1749,972888033585070215),(1750,9335178518314481852525),(1751,77380587593334831548014749),(1752,16980385951),(1753,77380587633869427217891501),(1754,8449599696438547783828),(1755,990910679572709523),(1756,77380144857966262831538351),(1757,1022438075987951764),(1758,8449581680389965119635),(1759,15369535652),(1760,1139534415481462938),(1761,9335178524913699397813),(1762,140751515803838),(1763,1153060608667254995),(1764,130856313757862),(1765,111225344864159680946511889),(1766,1135039063399170237),(1767,10330469446041534144520),(1768,1153054009651175600),(1769,96717644530288698296041501),(1770,12986944727638752878617),(1771,1585320401457225760),(1772,129757741736132),(1773,139103322169537),(1774,8892344072204908527752),(1775,11342741640),(1776,9445818463005617758384),(1777,17614238560735380151456110419145769004),(1778,15975173134797358104608),(1779,277331515939669825596911108140),(1780,139104060448981),(1781,228706539601976),(1782,98967322140813),(1783,125906229469332),(1784,3579091735397427044381),(1785,905316444975431813),(1786,7859069666459330330756),(1787,76472380379406792505098386),(1788,15369552041),(1789,711647912471830561),(1790,977398225181523992),(1791,1693419987324641333),(1792,13872496541111801094197),(1793,1139534414944387231),(1794,1013429776953188487),(1795,140754468847788),(1796,9445872513898734149806),(1797,1116985626589208696),(1798,12986944728737324982289),(1799,779215655408902277),(1800,8449626711987856973988),(1801,1116985627327537272),(1802,12752142505),(1803,188029843783767),(1804,891805644750897284),(1805,1031423832416788613),(1806,1031442526463664276),(1807,12876304794493026664514),(1808,500954135271504590834185972977202096439313),(1809,15975173132596656939016),(1810,16711950551),(1811,2040033),(1812,1531292599292960788),(1813,9150670559476404813944),(1814,9445872508950931800237),(1815,125908444315817),(1816,1017931176953036934),(1817,13577880060690827116624),(1818,7896165820434983075912),(1819,8449599694789079015572),(1820,25692072022796618007052313),(1821,15973785769),(1822,16712081634),(1823,12752216230),(1824,140754200305865),(1825,131957302001805),(1826,12987016787981436035104),(1827,1139542110183596189),(1828,1130524467044843668),(1829,1085498366040055973),(1830,981897982156111924),(1831,111225344864159682557190192),(1832,1585389678407458848),(1833,3579078225700204052500),(1834,1080994217999302833),(1835,9445872508952139899081),(1836,623994323798522638502382862469),(1837,141304223694912),(1838,77378373754336014173970577),(1839,66801121450496542247518344),(1840,65289853518034010883276933),(1841,96768366002309),(1842,1153060608667254963),(1843,8744747577974843482260),(1844,864795044384989340),(1845,124259243729031),(1846,119687567288493311217205314),(1847,137454927200428),(1848,136901278269492),(1849,990909029500002437),(1850,8117526774614708363397),(1851,963883583378350217),(1852,896324638145159302),(1853,77379554490085665703985309),(1854,9335065929974877429893),(1855,15089914069593136472110),(1856,20771337592410081520240230993746149422),(1857,96717644530288698027540505),(1858,1711436585126027349),(1859,140754267414687),(1860,309515538777382077359308013641),(1861,11364045620448124641300),(1862,96718234826097957221539872),(1863,15384967399180247408665),(1864,1387212592837468180),(1865,68010194889106355112902815),(1866,12987016787981905371153),(1867,68010268698602296885641361),(1868,8276094665860639745236720700375072),(1869,1711436585125765173),(1870,93091309955436014677196853),(1871,96718234826099057001693229),(1872,96718677764131257546375213),(1873,13577312605488242360365),(1874,111225344864159682288812109),(1875,12986944723789992796192),(1876,18777495598732707710884520403124232236),(1877,12101532538946816909380),(1878,12101951378661038481481),(1879,8707894637619850805385),(1880,11363464596172608774189),(1881,15975263209538684624925),(1882,119989023840511190087385094),(1883,13577312602189103489072),(1884,139103322226878),(1885,111230030337156604477898832),(1886,111225344855152482161532945),(1887,1139534414205222942),(1888,8892344072204908544196),(1889,13577312604388730724423),(1890,16175112390),(1891,1139536064949289024),(1892,11363757331797856657444),(1893,14610298723676822274079),(1894,1139532208941039644),(1895,141304223498304),(1896,16175112358),(1897,140754267390145),(1898,1139532763595538484),(1899,139103322226863),(1900,136901278171188),(1901,76472970796814341418229908),(1902,12953493673),(1903,3579091735397427027993),(1904,1153027620096778400),(1905,1085493417432424617),(1906,77380587377136207488352415),(1907,119860593524904),(1908,123708011520157),(1909,1153060605781156000),(1910,139101174309024),(1911,1139534413736255641),(1912,140754468380820),(1913,140754267390124),(1914,59243416400319521383055493),(1915,14020088505352482988085),(1916,14905446628856040955950),(1917,756690507694350397),(1918,337580048454271288243168121524538361192468),(1919,42041906563379013144303608042341171345),(1920,140752388079727),(1921,77380587593336480815784093),(1922,309521583664603946653502079008),(1923,125907236200617),(1924,53199193144132843315757192),(1925,139103322226895),(1926,1153060609606779071),(1927,140754468716764),(1928,139103322226908),(1929,132503634845865),(1930,626464157218668824716580651153),(1931,17614096554156082120668585983861948447),(1932,125906699329705),(1933,139104395952301),(1934,103366241132713),(1935,9445872506202152607909),(1936,636376139828978503962694705237),(1937,8744680039376146169992),(1938,6678405983748827086872),(1941,1085493418036633764),(1942,139103322226845),(1943,1013416030641660064),(1944,9335083949320048025757),(1945,1153054011597103273),(1946,13289021609),(1947,1117016417612955768),(1948,8412526042313049579686),(1949,136350113235064),(1950,9150287705672744869909),(1951,5679631816447748581184259733487641),(1952,9335065932723052249140),(1953,15167963271),(1954,1017931176953061510),(1955,1117018613011914872),(1956,1031441975835172998),(1957,623994323798500117755466940549),(1958,12819341489),(1959,13023910283276955811888),(1960,6973670993515756421256),(1961,6678523088335195406469),(1962,9150400305011493077112),(1963,9150616495386866688120),(1965,1117025210081681528),(1967,132504641413273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2710727,get4 s2710727 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2710727 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d146fc89a31c2d 0xbbc0e48e17827a 0x1b1c4f38f2781c6 0x191c5e98f2112ee) (w 0x1aa4052810d14fa 0x15dc2c58f108c8f 0x29408680e51112 0x222253ec6a912de)) (q (w 0x47445381a91e5a 0x2f4e2c586a9014a 0x1aec26885411c11 0x8c2790cc1306d6) (w 0x82448a4f29844e 0xa4c423806d1e52 0x1f143c983770512 0x3cb4444830f1e42))) (q (q (w 0x2f4c6098349147e 0x2940868f5b130a 0x25bc2c5886b0c8e 0x233253eca7d0d52) (w 0x3c3c5e9c5630ae6 0x3c8650686a90ce6 0x29f44358eef121d 0x29f635480a512de)) (q (w 0x3bbe2c98c4d114d 0x191c052858b14fa 0x3cb40524a7d8d52 0x25bc08680e51112) (w 0x1a2c30d4f598d52 0x36bc48a8d091cc6 0x45c6b989148d17 0x168446681e10aee)))) (q (q (q (w 0x22247ac85af0b56 0x29408680d101ca 0x3d66354896f10d6 0x25bc05286471e41) (w 0x382c7a84f218d52 0x7f431a86df1cca 0xe941138a350f82 0x2d2451a47c18d52)) (q (w 0x28d41d0840e946b 0x25144e68073093a 0x168446685730f82 0x191c0528f210b56) (w 0x1aa4435896f1eb2 0x29c458985208f83 0x14862df84e50996 0xa4c6a24a358d52))) (q (q (w 0xe944f48a6e94e3 0x25141e883cf0fb6 0x12345898b6b0b9a 0x24c40a58bf7130a) (w 0x28d40ee88470346 0x27aa51ac6a9021a 0x2224556854f0386 0x27ae08686a9146a)) (q (w 0x139c6ce83cd1e69 0x222455687bb1346 0x4344f5890f03be 0x29f4354886b0c8e) (w 0x194479947bb8f82 0x27ae31a89ba8f83 0x7560ea8ee50721 0x21aa1c8c57713b1))))) (q (q (q (q (w 0x38ea4ecc6a91e8e 0x27644bb4a358ce6 0x2a923ddc6a90f76 0x276635d86db1ace) (w 0x1f62537c58b1ddd 0x1aec4ec86d70caa 0x25bc6d880a493b3 0xc145024a7d8d52)) (q (w 0x4f43a38a2b05aa 0x29f44538b49835e 0xbbc07180a50aee 0x1aa44b7810d0f76) (w 0x229c5178ce49a8b 0x3514444830f14fa 0x1eec17780e30d52 0x162c77e4a7d821a))) (q (q (w 0x38c32380a5189a 0x29f408687bb05de 0x164c2924d458d52 0x29f40e48d45114e) (w 0x4343dd82ef01c6 0x37944024d458d52 0x37962c58c4c9acf 0x37946af89d912ed)) (q (w 0x3c9a4ecc1c901c6 0x3b7c4444d5f8b26 0x357c4538de513b2 0x1aa46a2897714fa) (w 0x4343dd8647014a 0x1ba433a8bd093b3 0x139435d835b19d2 0x243c77587bb026e)))) (q (q (q (w 0x294354864713b2 0x19441aa83888c8f 0x1aec67447bb8566 0x1bc43234a7d9dd6) (w 0x12241fb40a5814a 0x1eb624187ac99d3 0x191c052c0a50d69 0x379655286da9a8b)) (q (w 0x2c3633e8b0d0b99 0x1bac705c70506a9 0x3b7e19989ce9ccb 0x1aec374846d1825) (w 0x2d565aa86b49dcb 0xd5277ec66b0c35 0x275435a4f218ca2 0x17d426949d58d8e))) (q (q (w 0x1c443288a3e9e4f 0x76e0ed888e9e67 0x3d1e43a8ad30e39 0x233210dc25f0435) (w 0x273c2238f518a66 0x3b9433a8bd11406 0x1c141aa8c131a7e 0x1aa432388de8e0b)) (q (w 0x3c843484f5993aa 0x3c8615086690e22 0x164c4f4848d13c1 0x229c556854f108e) (w 0x75444481a303d2 0x237c43581df1dda 0x7564ea8f21130a 0x75477681ed12dd)))))) (q (q (q (q (q (w 0x21ac36389e711be 0x18844c241d593aa 0x1cc52941df92ee 0x280c22388df0992) (w 0xcb44ed88c10e0a 0x1822382c94510d6 0x1c12460c3bb0432 0x75447b86c713ce)) (q (w 0x83c017470593aa 0x237c4bb85ed1ade 0x3c824f0c3e90c42 0x1c144f089850e1a) (w 0x132c0ea88f7065a 0x7563548f5913aa 0x34fa382ca070471 0x187c4b349e18cea))) (q (q (w 0x19d430b4a5392da 0xeec1088dbe955b 0x2754354897e9adf 0x29f446f41d583aa) (w 0x27540ea813709ca 0x3bb61eb861a83ab 0x2f44198835513c1 0x75672d81d513c3)) (q (w 0x752473c8e706a9 0x88479c41d58d52 0x3bf61eb8efc9cb7 0x3c862b185730fdd) (w 0x2ab61258af11559 0x243a54fc3b3153d 0x27540ea8f398d52 0x2756328824a83ab)))) (q (q (q (w 0x381c32882590d21 0x19ac6b54f598cd2 0x288e511824a9ad7 0x2a9419d86711c0d) (w 0x19bc7a886ea9eb7 0x19443278e07147e 0x1bcc35d8a030db6 0x3d460dd88808ca3)) (q (w 0x11d431a83cd0fcd 0x3d762bb8a048fcf 0x2ca7b0cb2711bd 0x19d45524f63892a) (w 0x19d47034f659c0e 0xcee19d8f649c0f 0x2eb636b8bad1249 0x288a7b3cc4d111d))) (q (q (w 0x288e36e865706c6 0x3da632a857f0dad 0x381a7b5c43d1249 0x1b5a7b6c3910486) (w 0x196c36f4f6b9ed6 0x2cba7b7caa50496 0x3be2597c6571e3e 0x247413e4f1f851a)) (q (w 0xb0c0b08302923b 0x19541258a3f119a 0x2e4455286dd0cae 0x19cc5ad4f718d76) (w 0x15fc46687d91ee7 0x25ba3ecc6bb0ad6 0x12742074f759b62 0x3b942d088cd1eef))))) (q (q (q (q (w 0x29427bcc6f51826 0x273444488470aee 0x68c0d781a90366 0xdea4e6c96f128a) (w 0x237a4f1c1cb13c6 0x3b942e34a51948a 0x39a432a8e090dd6 0x1bd435d8a050dae)) (q (w 0x33c29e83e68b8f 0x33e1618aa90606 0x386a181c50116fd 0x13e473e453d857a) (w 0x2dfe37a8c9c940b 0x313a64ec7031b11 0x79c55a4c4f8b76 0x29563808a54956b))) (q (q (w 0x3d6a6c4c06b1cb1 0xbbc4944e1b8de6 0x39663798f029253 0x18ea31fc6290c7d) (w 0x1c343dd463b8c52 0x1eee37b8a7c8e1b 0x288a53ec6211851 0x7340ce4a23954a)) (q (w 0x304c76b8e08833b 0x28ac2fa8b249853 0x4f43a389e909a6 0x1c1e38386b48beb) (w 0x1b6c36f86bf13a9 0x51c12549d5954a 0x39a6511869b0d7e 0x39f60e280510285)))) (q (q (q (w 0x29143798f590ca1 0x1b6c1338f648ca3 0xa343404f038dae 0x152c2e087ff0ea6) (w 0x199409e8b3f0e96 0xbbc2c5859116b6 0xc1c18681c91ca6 0x3cec6b789770a4a)) (q (w 0x7243ec86dd0c6a 0x25fc49882ef0d76 0x7541878889060a 0x14944bb4e53948a) (w 0x7241778d5f0b26 0x149472988a68a4b 0x149652281d5130a 0x7540e482ef1395))) (q (q (w 0x21ac4b786510a4a 0x15045a44525948a 0x3dd445389cd167e 0xfa40ea82ef0dea) (w 0x21ac52885250b7e 0xda2292ca4511ee 0x1f6473443698b46 0x25dc4f68b911112)) (q (w 0x1c444c28621090e 0x7544ec88f706da 0x2514528896f12fe 0x19466d88a450a4a) (w 0x2e444b783910b8d 0x150458c89771abe 0x6bc3a38b3f13d2 0xdc432888a705b2))))))) (q (q (q (q (q (q (w 0x25140ea8a5105de 0x291447b886b0a4a 0x27522e3c11d0a4b 0x3d7c29246519a76) (w 0x342464947d994a2 0x1bcc3ec82271ae2 0x25123ecca510d76 0x1f644c286211626)) (q (w 0x75452889d90a4a 0x3dc23ecca4512fe 0x22242a08e3b0ce6 0x1f644bb8df115fe) (w 0x23dc4b78593036e 0x75452885c7114e 0x286c70945c7948a 0x89c38889151cc6))) (q (q (w 0x87c0188f788fb3 0x377c11c8257147e 0x25da4e5c5ef044e 0x1cc28d89cb1eae) (w 0x2736023827c9397 0x25143108e2f12ed 0x171c3ec89851396 0x1394528852513b2)) (q (w 0x7560ea8a4512fe 0x149624e8491000d 0x3c1c13a8aa1078d 0x2f0a13ac5ed041e) (w 0x4f21e3c5bd0ce6 0x2a2478e45c78376 0x89c176836b147e 0x29440ea836b857a)))) (q (q (q (w 0x19763fc865c83ab 0xfa4310827512ed 0x1f6606e887284eb 0x1fe60e181c91095) (w 0x17b40678b910495 0x26c7b140cf947e 0x17b433986109397 0x1f663ec88508c23)) (q (w 0x2a624eac1d10bcd 0x2c4c43549d987d2 0x291452881d501c6 0x29144a28a4511ee) (w 0x2a663798ef09437 0xa44589c28d0ed9 0x29441b58a1a9693 0x2fdc0a5852086d7))) (q (q (w 0x2224071886b12de 0x291452881d501ca 0x52c54c88f68297 0x52e52281d501a2) (w 0x1aec5568327019d 0x139447b80e51112 0x17b40a381d50996 0x52c4c2862112ee)) (q (w 0x25fc528864706d6 0x52c4c28275148a 0x294432384cb06d6 0x179a067ca4512fe) (w 0x24543458e630d1a 0x15dc0f08daf044e 0x22240f08b610e16 0x34452880cf01ca))))) (q (q (q (q (w 0x29140ea80e310d6 0x3da42d5891c8297 0x1aec37a8f2d1e62 0x52c4c2862112ee) (w 0x21ac0f08b61128a 0x23dc07280e31112 0x191c0ea80d109ca 0x33c522897f14a2)) (q (w 0x7540688a3c819f 0x3d5479e414b819e 0x75406880cf0296 0x235a067ca4514a2) (w 0x233a0a5c8cf0c46 0x1aa406741d59ab6 0x1c443e08a3e819f 0x91c55642758de6))) (q (q (w 0xbd442943279e26 0x1486632813c86d7 0x2c0068007073d 0x1f0634d86da8d17) (w 0xbb435182c31559 0xdaa48ec227147e 0x144c359436b85e2 0x33c4684a1b91be)) (q (w 0x1bc446f4a1b9436 0x15e44f54a1b9436 0x16d43328ee70cfa 0xdb462686e91dca) (w 0x1d3c3ff82d9111e 0x33c46887e50fbe 0x162c7b349eb8d76 0x1bc44f585cd1ac2)))) (q (q (q (w 0x233c46e84870c42 0x286c0e488df11ae 0x12ec46a49eb9ec2 0x33c4f588df11a2) (w 0x2aa225dc0a310a2 0x15e477349eb897e 0x27ac7734a1b8ace 0x1b5c59786550496)) (q (w 0x2e4430886f11436 0x33c46f88d10d76 0x173225dc4bb0bda 0x130451049eb9e9e) (w 0xd6c7724a3d81e6 0x2a664c6813c94a3 0x2d52556c5930b9a 0x27844e744bb8976))) (q (q (w 0x2d5c01684e2939f 0xda42f24b2f8786 0x1c3c4e888a71732 0x211a4e8c90f12de) (w 0x27442f581ad0956 0x25bc387856f0a1a 0x237a4e8c1a3121e 0x26346ea44bb8976)) (q (w 0x31dc0a14b5585b2 0x1aec49089ba96c3 0xdd478f83789243 0x12ee35484ba9733) (w 0x2f0e04081050309 0x31360678a4512a9 0x229a63bcda11111 0x29ba6adc8cd1ee6)))))) (q (q (q (q (q (w 0x1bc46ad4a6f8d6a 0x37542c58a6f0daa 0x4f43a787e50b92 0x15f42b385791666) (w 0x11c4f746d58a82 0x98c10f4a6f9e8a 0x2ab26adc2331cc6 0x24344e38893090e)) (q (w 0x4f43a687911d06 0x29dc0d88892955b 0xa2412e8363155a 0x1b7417683491ab6) (w 0x29bc34d86a30bda 0x139459386b914ea 0x3062556c227019e 0x35840c7876d0a62))) (q (q (w 0x229c146859316aa 0xc1c13a836d130a 0xd2465a8e83061a 0x1d143ab893112fe) (w 0x1d3c3f2874d0f22 0x6720c7c1c9027a 0x121c423894500e2 0x73454b419d891a)) (q (w 0x288c33289d30d02 0x17342c58c9f0dde 0x261435d8105033a 0x67679d863504ea) (w 0x31da120c2410f0d 0x1f943a587ff033a 0x6760e4813d0e9e 0x102411a83b11ca9)))) (q (q (q (w 0x25146fc81fd00e2 0x121c1e682d7108e 0x35844ce8475091a 0x1b744c2819d114e) (w 0x1f940c786bb04ea 0x4f43a2874f1346 0x1b54556890f0392 0x63e25d8c4d044e)) (q (w 0x6762b385791199 0x4f20c7ce91031d 0x1ad448786d58392 0x4f40e489e68f0f) (w 0x63c3bf874d0f0e 0x29144b7418f8d8e 0x291447b418f831e 0x1ad20c7c18f0f0f))) (q (q (w 0x2676363890f13ce 0x63c4ce82ef0f0d 0x1e1e6d888a6831f 0x25524cec2ef16d1) (w 0x26724d1c0cf149e 0x1e1c0d789a3060a 0x63c38388f7121e 0xb0c5038e62831f)) (q (w 0x89c1ac82ed1e76 0x1c1e27287ba86b3 0x396c03880571e91 0x2f441c081f30e0a) (w 0x1c1c19983310642 0x35241ac82271dd6 0xdc436389e709ca 0xd662b789ce8643))))) (q (q (q (q (w 0x33c6a489550642 0x8d20c7c4bb031e 0x2d5a190c26304ba 0x21f21c0c5ed0422) (w 0x382225dc56f0aee 0xe6c4f747078d36 0x8246ef4787873e 0xe444908e069347)) (q (w 0x30a21c8c56f0dea 0x279e35d86f50b5e 0x21aa0c7c6a9031d 0x63e0c786a9148a) (w 0x20a254bc4ab081d 0x3cc5b14aad81e6 0x2d560798932964f 0xdea5b1c49912a1))) (q (q (w 0x93e18682db049e 0x36d216dc57d1bc9 0x24ac4dc4bd18a1a 0x24ae2be8a2109c6) (w 0xe624dcc1d91ab1 0xf0c1de800b001a 0x341ce84e09853 0x31360058007198e)) (q (w 0x31de17982ef121d 0x2f6a663c1c91301 0x2f6e1fc83f70746 0xf4602683d11335) (w 0x2544233846d0c29 0x5fc0c2853b0896 0x79c6bf82690f82 0x5fe43e83330976)))) (q (q (q (w 0x9a638984871a6d 0x367a29dc6a911ed 0xe8464d47c1838a 0x352635488889a6f) (w 0x138c49584bf1851 0x248451f8ee51442 0xfa427283910a52 0xa44765492b8afa)) (q (w 0x356e5528dac9ab3 0x352449586f51961 0x24ae0c780db01a2 0x17ac2d084a512a1) (w 0x20ec0f28f2d19f2 0x1d3c4808dcf00a2 0x52440a817f1136 0xbcc38986f50976))) (q (q (w 0x21f44a589530a4e 0x13941f4892b12aa 0x63c06d80d1019e 0x14345e8892e8293) (w 0x21ec37a817f8ade 0x381c16d492b9102 0xb6e35d857d1242 0x32c267cc15f0019)) (q (w 0x36c0a4892b0722 0x25520a4c18f01a2 0x33c0a4892b8d52 0x193c2d0800e8293) (w 0x1aec6f48d7116fe 0x31326afc6f31102 0x193c2d0800b0cce 0x37a46b88b7f0a3a)))))))) (q (q (q (q (q (q (q (w 0x357c2be8cb10d76 0x1bcc0c780db01a2 0x386c51641498292 0x33c0a4892a8ccf) (w 0x2dfe06d8d488293 0xefc0cf8f731899 0x138c79d802b16ea 0x19d46ad85f8833f)) (q (w 0x89c6fc861d12ee 0x26640a083ed11be 0x1f943ed83cd0e9e 0x229c2c98d6116d6) (w 0x243c24381c9033e 0x31dc35d86a9130a 0x288425f86a11a32 0xfa429484e30742))) (q (q (w 0x15f406885bf09ca 0x5260c7814916fe 0x2a946c383210991 0x38dc1fd83b118c2) (w 0x15f435d84e11442 0x15f42708a210802 0xc861d884e0833f 0x6140c181931639)) (q (w 0x233433a808b154a 0x35b430b83df0736 0x1a8426084bf13de 0x237c2be8227033e) (w 0x5244a280d109ca 0x24ac0c78b7f0d52 0x1bcc16d4149819e 0x63c06d86a91112)))) (q (q (q (w 0x2914067892b0292 0x63e2b789e68293 0x67e38985891811 0x14ea16dc5791c99) (w 0x159c16d43ed8292 0xfb652283ec85b7 0x21aa200c1cd1e29 0xfb652283ed0d52)) (q (w 0x2ca29dc2931061 0x118c005492b812a 0x37646c249e78872 0x8125bfc649076e) (w 0x36c5b44017802e 0x356e35282ec9a93 0x357e42380511289 0x18be19883550c5d))) (q (q (w 0x2c1ce810b09c1 0x1954614800d000e 0x1aec1b78e089aff 0x2db65b683f69b5b) (w 0x35c26d7c69d09b5 0x6e46cf4db58b42 0xbcc17a88e29b9f 0x3796060810a9bb3)) (q (w 0x30a46bf8dc71a85 0x2c1ce4d7f8ade 0x28f45ba869d1ed2 0x15bc6148d7f1a86) (w 0x350e2d58f0a947b 0x347a6bfc5530b9d 0x1bc20747cf8f9e 0x7a41c7406f8a2a))))) (q (q (q (q (w 0xedc28a84da83d3 0x36be6d786da9a3f 0x35fa6e3c269119d 0x387c2af4d7f890a) (w 0x31861158c609bd3 0x274e2be89d31b0d 0x381e25084951dcd 0x138a709c6a10c15)) (q (w 0x18ac75d48fd91fa 0x541d74e1f8c52 0x1ac200ac3f707e6 0x1ec0c245898b12) (w 0x3374231861a9ca7 0x12546614cdd8962 0x395618789809987 0x396e33e84371bd1))) (q (q (w 0x398e06f80d50e51 0x173a328c6f30ca1 0x1ffc40989f71cb6 0xedc2044e5b9022) (w 0x17c03588069cd3 0x173c0fd837a900f 0x14745d08541060a 0x1e4c37986bb0c92)) (q (w 0x7ee40989f7102a 0x12c421e84390c09 0x241c31188fe9743 0x3aee003839c9d23) (w 0x38fa061c0c30215 0x241a382c70506a2 0x2322778c90d0c3e 0x36b470141db83b6)))) (q (q (q (w 0x12fc58b4dad8dea 0x103c02084049c07 0x33161878cc48083 0x3c1e249849f000d) (w 0x395617a81bb1ca9 0x3a5a156c04f0559 0x12413e4e9783ca 0x236a785c6150c2e)) (q (w 0x2f241f648db844e 0x225468d4f159a36 0x225668d86f11e2a 0x257278ac3a519c5) (w 0x23644bd89411a0a 0x13da682c6a90c3e 0x23ca78ec5a70a02 0xbcc48488d91dba))) (q (q (w 0x91c1254f1f85ea 0x1b043618ca90c2a 0x19a415086e90d36 0x25ca123c35b0e02) (w 0x189430f89410e12 0x91c654c97b11b2 0x367679a8d9c9e63 0x3cd65c1869d1e39)) (q (w 0x25741ed8d9d11b1 0xe341828c3e9b3b 0x169c38181ef185e 0x121c24589691086) (w 0x36744a04f3d86b6 0x307c70f82891e7a 0x202c40889a50ffe 0x2574798897b0d62)))))) (q (q (q (q (q (w 0x236c46c4d9d848e 0x260c5ae88f31e63 0x3cf648486290e22 0x260c5ae878111e5) (w 0xc1451f862903f6 0xdb445181b706ea 0x7ee1a488150f26 0x23623c0c23d0405)) (q (w 0x1e045ae898304ea 0x25cc64d85fb003a 0x26643148f3d03f6 0x7ee48486b11016) (w 0x1c44b98d370811 0x250442183db0e12 0x236423a8487091a 0x1ffc0fd897b1c3e))) (q (q (w 0x1ac440588111332 0x301446c41fb92ba 0x188c68247819952 0x7ea3c0c78112e6) (w 0x253a0fdc6b1101a 0x326c1d083a5192a 0x20346908972901b 0x25044798541110a)) (q (w 0x31fc5ae8c5b062a 0x1a6c4c18c3f147e 0x1bfc6b88a0d0dda 0x20362d386290cd2) (w 0x304a53cca790465 0x260c37a8147147e 0x17b453c88f316ba 0x29e611385a70c52)))) (q (q (q (w 0x221476681e50bcd 0x304c4518349198a 0x2d744c18db10dea 0x326c2fd801d0406) (w 0xa4c4218a7912e6 0x307c46c84750512 0x1ffc406897b1c3e 0x20443c98999134a)) (q (w 0x169c35888151016 0x367448481fb12d2 0x7ee4ae823d0c52 0x203678f812510c9) (w 0x1d7c355878103f6 0x31144a041fb92ba 0x253c393857d009a 0x38c06a88851306))) (q (q (w 0x5046728b5d01a2 0x202c3a789a5027a 0x249c3148dff102a 0x3d4a355c011035e) (w 0x12c46c8843857a 0x1d3c09e814101a2 0x1aac47986b1102a 0x1ed46ce8909035e)) (q (w 0x4ac09988a310ca 0x1e040fd8131024a 0x387a355c95d101a 0x25a23c0c97b090e) (w 0x389c4c1894f0e46 0x21943148a4516be 0x1aac4bf895d024a 0x2c8c51f8f30901b))))) (q (q (q (q (w 0x1fc0b74927857a 0x2d043e280510eaa 0x22144a7854f09a2 0x2df40818109060a) (w 0x21943da81b10022 0x8f4092812b0266 0x25a449380d10826 0x22cc71288a31282)) (q (w 0x257440688f30262 0x1aac4bf81fb0e7a 0x7ee2d387b880ff 0x13da11ec109176d) (w 0x2f62209c4bd09f2 0x62409e466b8cd6 0x1aae67583988313 0x173239ec0e30279))) (q (q (w 0x15545a147c58396 0xbfc0b98164901b 0x1b6c0c9c193018e 0x108421384b490cb) (w 0x2b547b54427883a 0x158c35e84270952 0x22164328dc0884f 0x2554213c4bf084d)) (q (w 0x249e67086809147 0x158c2f28197170d 0x36b429f41978d7a 0x65e2b186bd032e) (w 0x179435e8f0303e1 0x158c2f084ab032e 0x1af4442496986e2 0x304a4b9c5630bca)))) (q (q (q (w 0xafc46942fd85fa 0x3dac6d982fd067a 0x25a40f089730db6 0x179435e841d06e2) (w 0x158c2f084a9019e 0xbf61bf8c12857f 0x240c17e86bd0db5 0xbf606785630bca)) (q (w 0xbf46e088650bc9 0xafe2b186bd057e 0x17940f58d710969 0x158c35e84210bc2) (w 0x2a1217ec2bf083a 0x65c2f281f11cb2 0x158c2f084af05fa 0x1b7c386885083e3))) (q (q (w 0x33c42f8dc10326 0xbf42b185e503e2 0xd44346838886ff 0x31c0c981650dbe) (w 0x79c0cb85e11b82 0x2caa0c9c5630bca 0x24ec0288623074a 0x20f44ad88ed05e6)) (q (w 0x79c569837f0326 0x2a9c25781f11432 0x11d42f281a30d7a 0xbf406785630bc2) (w 0x3742904193857e 0x24ec43f82f50e26 0x33c481885f12c2 0x12d40f781e5110a))))))) (q (q (q (q (q (q (w 0x108415f82fd0326 0x68c2f086bd083a 0x258a0c9c5630bca 0x64c06789730d66) (w 0x7c635489488327 0x17940f582bf884e 0x25cc0c985630bc2 0xd46354890285fb)) (q (w 0x23b429f832502e1 0x1af435484bf179a 0xd24609437f8ac6 0xbd4312868d9302) (w 0xdfc42e893912a6 0x12bc35e86db060a 0xbf415f81ef06a2 0x17942f081a3032e))) (q (q (w 0xdfe0c989730ac6 0x2f3462e80c30a7d 0xdfc16481f1097e 0x1af417e82bf03ca) (w 0x64c2b185e50bc2 0xbfc0b840c392e6 0x1af425f8bcd0a7e 0x1acc4aa41718ac6)) (q (w 0x1af406186db02e2 0x64c0cb85630bca 0x12ac72088a28187 0x1aa4095894882e3) (w 0xbfc0b9816502e2 0x109c0cb85e50a7e 0x178406181930956 0x5c635e85630db6)))) (q (q (q (w 0x39044a486a91145 0x12ac21381710986 0x64c2b185e10186 0x20543a781408187) (w 0x189468e895282e3 0x5920c9c93917d2 0x65e36d82ff018e 0x188c4b08aa712b5)) (q (w 0xd745c342bf8c4a 0x99c125833d032e 0x1b6c36b853f05fe 0x158c35e8949097e) (w 0x12d20cbc6a91e5a 0x143420e84211a76 0x88414342fd8186 0x19f4144866511a6))) (q (q (w 0xd243c987ff06f6 0x1c4c4c088151022 0xbf44dc809912c2 0x1b6c18285e708ea) (w 0xbd40dd86d70c6a 0x30c286893b057e 0x258217ec6bd0ac6 0x1e4c1bd82931a76)) (q (w 0x76441e86b1102a 0x1b6c544830505fa 0x24ec15f82f50376 0x1af42b180c30a1a) (w 0x33ec3008baa857f 0x1407a80cd09c2 0x12fc29f82bf02ca 0x252443f885f0a1a))))) (q (q (q (q (w 0x1b6c36b83250d52 0x1af40cb8dc306a2 0x33679680c30ac6 0x59617a81930d19) (w 0x5960b283050db5 0x5960b28b831201 0x6ec44d8c9d1201 0x217443e8165034a)) (q (w 0x3cb4066850109f2 0x33606185630d7a 0x334288850503e1 0xbcc4b140cd8186) (w 0x1684769416590be 0x65e38786bd0327 0x234215fceeb11bd 0xafc68a850f1dd6))) (q (q (w 0x30ba15fc6a90e1e 0x180c6d742fd8baa 0x1c3c636832d1752 0x294451e42ff8ade) (w 0x65e0cb870f05fe 0x239c35f8a070711 0xfb46e18c15065a 0x1c3c2b782fd032e)) (q (w 0x3046fb4197857e 0xafc0f382fd98c6 0x25220cbc3ed032e 0x65e0cb83591bb6) (w 0x1eea15fc3a50bf1 0xbcc5b442ff9bb6 0xc9435a8962864b 0xbf447682ff060a)))) (q (q (q (w 0x3bac43f81a301ba 0x1c3c6ed885f1a06 0xbf60cb80cf0996 0x65c17fc0cf11a5) (w 0x233a0cbcddb05fa 0x169468942fd965a 0x328c76043258a02 0x34003897d0732)) (q (w 0x34f2196c5010016 0x23420cbc19703da 0x1a8430e42ff85fe 0x167c061435989ee) (w 0xdfe2b48e0286bb 0x109e33983e10c29 0x1696099812b0731 0x18060a080130279))) (q (q (w 0x1b72301c5a71d71 0x124768468d8d76 0x1a946c640499d8a 0xa2c146848e8d67) (w 0xe6c1ce84f68517 0x3362d180cc8d7f 0x1f8a386c4851835 0x2474090814d1346)) (q (w 0x53646886b9022e 0x4d2387c4891505 0xc4416a47bb8182 0x2f5c033878690cb) (w 0x221608b8227046e 0x23a4476848716dd 0x28fc59188f51122 0xf3435a82ed0df2)))))) (q (q (q (q (q (w 0x30428980eb0192 0x326093851714ee 0x3ae2db85b11c99 0x142420280450d55) (w 0x23b2355c3db0232 0xc441b948a38d52 0x239e3248d2e86e7 0x10aa4b4c5050bd1)) (q (w 0x6dc4c0442b8862 0x25ee2d38a0c92e7 0x3ad24bec6550c15 0x15b45cb49a381b2) (w 0x281e2ca85c49373 0x25a638185a712d1 0x1bba50cc2f5198d 0x28f637687190d76))) (q (q (w 0x2b4253ccc350ea5 0x15347444a838a82 0x13f46954aa7890e 0x2cae2a286ca95a3) (w 0x1ac25a0c6350d99 0x28ac10045218a42 0x2e1e2b884e296df 0x2e5e14981c506f5)) (q (w 0x225a281c50309ed 0x141440b81af0262 0x169c1ce839b09ee 0x6dc52b8866912f) (w 0x109444b896b0392 0x225e272841b083e 0x37bc3e88637057d 0x3441a486030fee)))) (q (q (q (w 0x202c4cc80e31052 0xbd429087130f6e 0x24cc78e87d70c4a 0x205c44b839d0a06) (w 0x104c3f186bf0a0a 0x1fda15fc39b0b4e 0xc143b38f5d0612 0xde41ba8291051a)) (q (w 0x5040268721057e 0x205400787930e9e 0x1c4c06e80d701c2 0x189440b82f50a42) (w 0x1f5c49987e30a0a 0x3c7428184130d7e 0x10941c987b50b4e 0xe7420d841f0736))) (q (q (w 0x3944203400f912e 0x34429042bf89ee 0x2cd21c9cc810613 0x1e1c3db45038de2) (w 0x1ed607185208f0f 0x35e06b80e10e4d 0xafa070c4f909b5 0x1d3c4fb81410096)) (q (w 0x345a15fc8151026 0x97c5c7450f8a1e 0x2e1a12fce670c16 0x167c6c947d18a22) (w 0x1b0c19386148faf 0x35c4334869b0d82 0x1bd406143278dfe 0x185607f84de8187))))) (q (q (q (q (w 0x1f8e15e80451739 0x202407e80671085 0x23b442f81170242 0x380417a80a30fef) (w 0x2022421c6250d62 0x1fda44bc1170242 0x1fde17a80a305e2 0x2da2495c0591255)) (q (w 0x9b41a74a5781c6 0x2cd62a885ce869f 0xf843354b878902 0x2e3e1db8d7c8cd7) (w 0x119605d84650161 0x36125d4c29f1709 0x11dc5b54b8f971e 0x209c77b4bab8b22))) (q (q (w 0x15b45434bd78c6e 0x15ec2b480069827 0x2dee1f08b7a982b 0x306e06080c702f5) (w 0x33b260fc53902d1 0x14342f14c358982 0x5f45458184987f 0xc540df837a9517)) (q (w 0x1eb623c87ac837f 0x3b02622c0d50e4d 0xee430a4c6387b6 0x31b62b484dc8c2b) (w 0x30fa3e8c0fb0fa1 0x3acc3f24c3f8ae2 0xb4062839a9937 0x137462e8de4818b)))) (q (q (q (w 0x32a6261856109f2 0x1612670c6531bc1 0x1ac2676c4190842 0x1a67dc61f05ea) (w 0x2bc2651cca307aa 0x51c4f988291546 0x231c2f68d6f1cd6 0x10ec7264aa397aa)) (q (w 0x3642578c53308c2 0x15d46b94d03877a 0xa1404f4d05883a 0x2cf659e86e8850b) (w 0x344e09781290d7d 0x330268ac0030215 0x128c7264cc19bca 0x6b43d44497892e))) (q (q (w 0x15343f041ad8916 0x34865a288f69a3b 0x2af269bcdc50bd1 0x167269dcf150fb6) (w 0x2ea456c4d7388f6 0x127c5d14b95972a 0x137429b87c69747 0x1f1e2f684bd0182)) (q (w 0x30a45d4c64b1ad1 0x1f1c3358e4d1b23 0x23d473583811052 0x23a431285ed118e) (w 0xf6c57884048f8f 0x1f1c1db87150f72 0x10141d880ea8f8f 0x3aa6cec3db0f72))))))))) (q (q (q (q (q (q (q (q (w 0x2f543dc8d9d093e 0x20a23e3c7c717e6 0x17b473583810256 0x13ec5f98bd5918e) (w 0x80c60647c78f8e 0x1d9c478875d0c6e 0x19dc3638c891b12 0x231c146829111e6)) (q (w 0xa12101c0d10022 0xd2c0c5428588e2 0x29343a981510317 0x39142e6858b0b2a) (w 0x23bc29684c30ad6 0x125425084ab1c9a 0x80c47c80b508ea 0xdc2908ad30102))) (q (q (w 0x202c47988e50e6e 0x204c4fb87590f26 0x1c414682910512 0x23a446382931066) (w 0x20543a781af1842 0x23ac429836b0d62 0xc14281410022 0x1ac440a874f035e)) (q (w 0x80e429836b1122 0x13c238c04d0e41 0x16262c485ce981b 0x3626448811f10a5) (w 0x1bdc47181b70392 0x16242318af1150a 0x3676477854108ea 0x13fe25e84ff09ed)))) (q (q (q (w 0x36260e381b51b11 0x1624092836b1da9 0x20cc6c488a30a82 0x124c24a88ef1546) (w 0x228c57884750922 0x118c5788a0c9b5b 0x2f665ec8bf2941b 0x36745f9c12506d5)) (q (w 0x2f645788a0d1daa 0x228c231845f1b5a 0x2f6609288a2941b 0x214c56981bd1601) (w 0x23ac477887517b2 0x393416d8f410ad6 0x10ec2a08475141a 0x2c0631a8604941b))) (q (q (w 0x269447883a10e5d 0x173c3ed85f11536 0x23b409888910362 0x11d442986a90d5e) (w 0x23ac47788f90a82 0x3932357cbd9141a 0x23d2397c4910606 0x23a431288c7064e)) (q (w 0x2bc435788a30e5e 0x1f1c45146af8876 0x1ee445146af8d5e 0x2b41c34a9b95e2) (w 0xd8464f81a1170a 0x2bc429c853703c6 0x160421084b70b06 0x1aa4476872f141a))))) (q (q (q (q (w 0x23c2056c43b1536 0x16244d480a30e12 0x2b447147098b9e 0x1c240d881c91122) (w 0x14d427b850910a6 0x1cbc1ed88ef0b02 0x11d454d86a911da 0x23e421d8af10a82)) (q (w 0x2b647a86af141a 0x23c229ac1311145 0x16044d4870997aa 0x1aa421085cf11da) (w 0x11d447784b10362 0x23e447a843b0a82 0x22440568853141a 0x26bc5bd40ad8a6a))) (q (q (w 0x176c57884631146 0x37624d4c0ad0bb2 0x69447685211706 0x23ac43a8ad30d52) (w 0x39342b085370aca 0x14d444880ad1352 0x2f64357843b10a6 0x125c29b8d70815b)) (q (w 0x26a60568af10bb6 0x238c6ec81c90b11 0x36763808d709537 0x11d409288531536) (w 0x2b43578af10a82 0x26a42c0853711de 0x214a2c0ca0d0876 0x15a443a81bd024a)))) (q (q (q (w 0x2a6c6658d9c941b 0x11d422f84ff10a6 0x23bc3578af10a82 0x2b433485811352) (w 0xdac0368bf689ff 0x36742c488e30146 0x39342598537141a 0x11d42c087b909fe)) (q (w 0x1abc21d8af10a82 0x228c4d488ef015a 0x12ce4d789a0815b 0x23bc2ec85db0d6d) (w 0x13da27fc0ad11ee 0x23da2c0c4fd097a 0x33722edc0ad0d6a 0x10ec46382270df2))) (q (q (w 0x2b447b84ff0b7e 0x95c48e44ff8bb6 0x1abe6ef82390bb7 0x13fc20188c7044e) (w 0x2b605688f70d72 0x100e74a89f9172d 0x36141db86a1150d 0x1ee437a84b089ff)) (q (w 0x228c5ea80eb124a 0x107421088eb015a 0x2f0c5f746f98d82 0x6ec2904925860a) (w 0x3fc082885310ea 0x79449249a981a2 0x138c1d089bd17de 0x31c2128bf31352)))))) (q (q (q (q (q (w 0x12c425a84f90fae 0x23c429f87b90c6e 0x2b43e38bd501d6 0x19dc25f841d0842) (w 0x1be447c88a30d82 0x35c2063c8eb0cee 0x19a472b86f981d6 0x228c55186bb0de6)) (q (w 0x24963638e7111ee 0x3b924d4c1291051 0x1bdc73249af9c16 0x28360cb88ee93f3) (w 0x1a9a4d7c6f7135d 0x393426182e985d2 0x17b430c8673153e 0x23dc45183db18fa))) (q (q (w 0x2a6e35d86c71ce2 0x321c01682db1b75 0x186c11a82030ce6 0x4cc11389ef1c32) (w 0xf6c49283e90256 0x1b1c73888f71146 0x20cc46380710512 0x23dc45181310526)) (q (w 0x23da016c6c71ce2 0x80e3638e710a6a 0xd343778c270635 0xde41bd83490696) (w 0x204406e87930ffe 0x23ac3588521102a 0x23c449288f30f72 0x39c447b88a31536)))) (q (q (q (w 0xb6e0d786bb0d8e 0x33ec15f83b50b49 0x3ac27684f111de 0x22440d782db0b4e) (w 0x214c1b5802d0406 0x228c1ed8a9b11e2 0x4943638e7111ee 0x1b1c73888f71146)) (q (w 0x1a60348d46805b 0x30b2101c7831121 0x3bfc0ac8111182e 0x2242bf84a10302) (w 0x19404089ca8303 0x4bc0c087871c9a 0x6c443a87cf1122 0x19dc54d8853037a))) (q (q (w 0x131434e802d11c6 0x20cc0d184bd0986 0x39c447b88a31b12 0x23dc45181250d8e) (w 0x23da0c0c6c71ce2 0xafe3638e7117b2 0x153c57f858b1da9 0x12f4475887515a6)) (q (w 0x1b1c73888f71146 0x3b542bf80ea85b7 0x39c447b88a3139e 0xb6c18dc8e30d8e) (w 0x28340168181057e 0x238a0c0c02d11c6 0x393215fc02d032e 0x23dc0c088a31856))))) (q (q (q (q (w 0x228a16dc6c71ce2 0x1b1c73888f71a0e 0x23dc45183db05b6 0x228a16dc6c71ce2) (w 0x1b1c73888f707b6 0x123463789ea86d7 0x6c466b86651066 0xd6c44887871a7e)) (q (w 0x1e0c4f081330256 0x49427b88530b16 0x249445182db06d6 0x23bc0c0802d11c6) (w 0x1b1c73888f7057e 0x60601688e30dee 0x23bc2e48541139d 0xb6e01688e3057e))) (q (q (w 0x1f6c4f4831b1e8d 0xb476a858b05b6 0x214c0d884fb11d6 0x23dc45181810a12) (w 0xafc47786c71ce2 0x228c01688e30406 0xb63638e7111ee 0x23d437986bb1ae1)) (q (w 0x19a472b4181805a 0x3ac01688f50de6 0x39c447b88a30302 0xadc72e402d8d8e) (w 0x19bc2db8c508303 0xafe24b85e08407 0xfcc1fc803907a5 0xc6e1ef8b0885b7)))) (q (q (q (w 0x17921b5c5ed1cd5 0x22421dac5e9015a 0x39a21e9c1b1025e 0x13c602f849787b2) (w 0xedc26080f309c1 0x101c05684da8a6b 0xf46c980eb0762 0x12f447484fb07ba)) (q (w 0x169c38183b4815b 0x24962c787528f9f 0xe6a4e5c1051559 0x16062c08d970182) (w 0x34524d4c12f1351 0x39e429f49e18012 0x15a44074a0d89b6 0x11c623887b0901f))) (q (q (w 0x367a128c25106f1 0x2e1457a4a9b838e 0x231a551c29f182e 0x26441480b100c6) (w 0x6140be8b8502ae 0x13e43e74aad9396 0xf4c5518aac8f9f 0x1f3c47781b11122)) (q (w 0xf4e09288530346 0x22441e980811351 0x68c3e788ef0362 0x6f443a812510a6) (w 0x1f3c47781c71066 0xf4e09288530346 0x15042aa89cf11f1 0x10e425a47cf90ea))))))) (q (q (q (q (q (q (w 0x34405184e3064e 0x23a40288b8d16da 0x11d422f83cd10a6 0x127439744399066) (w 0xed42f081ef0872 0x13e42d387030826 0xf4c69087c7024a 0x2b44e584dc876b)) (q (w 0x10e625e83e909f6 0x265a397c3c31901 0x19f464087fd0742 0x199439788f10c6e) (w 0x4ac414835b0dde 0x3b4c38088f5090e 0x348468c88f90f8e 0x10e447483b511de))) (q (q (w 0x28a40c147fd9396 0x4c44cb8d0b1042 0x1cbc47887c70c6e 0x36a24cbc9cb1052) (w 0xac4cb88f50e02 0x23e4690882906b6 0x1b0472686c31a32 0x272c3fe8c810742)) (q (w 0x1b040af47fd8256 0x1ff609987fc932f 0x11324d4c70118f5 0x26cc31681e30972) (w 0x20a404583bf011a 0xd6c098812b1352 0x4cc4e5841d1a32 0x1ff45ea83b50872)))) (q (q (q (w 0x22409589b28117 0x138a25cc1e3011b 0x14453f83a109da 0x214c25c88330912) (w 0x162c2dd80eb0b62 0x1f1c1e983b511de 0x272a1e9cd21024a 0x138a1e9c3d30266)) (q (w 0x2b427d83b11396 0x3ac1e980ad91d2 0xed447787cf0116 0x115c3a9408b8a82) (w 0x21d42aa88f8876b 0x150447480ad005a 0xf4e2d388ef01d6 0x115e62e85a509b5))) (q (q (w 0x12f42a087cf89fa 0x273e1448cfc8ffb 0x3a0c1bd834d1d01 0x136a514c1c91912) (w 0x89c2218c9309d6 0x11d413488f5139e 0x173423b8a29118e 0xf4c2c5881313ee)) (q (w 0x23cc2a288e50852 0x3ac35888150f26 0x22443e384bd0a82 0x169c47781c90b76) (w 0x1ff447b8dd911c6 0x1ff609288530116 0x23d4331c6f30cc5 0x39c447b8dd904d2))))) (q (q (q (q (w 0x7241e987fd11f2 0x162c2d380eb11de 0x22c471812510a6 0x1b7432d8a3e81d7) (w 0x15041a48a19060a 0x39c447b88f90d76 0x1674069818887a7 0xe841c9465b8a5e)) (q (w 0xc14663865b1d56 0x199433e86350d1a 0x13c02683d30dde 0x2394243826902e2) (w 0x238c2a084e511e6 0x23d435d842901d6 0x1eac40a874f0cc6 0x1ac440887ff1026))) (q (q (w 0xb4474808b1bb2 0x1f1c092885311f2 0x23bc0e48e7111ee 0x214c47c8f0f0dea) (w 0x22c4718541024a 0x18dc384439381d6 0x1ffc37686650cfa 0x1ac407584871022)) (q (w 0x22c3e388f51bb2 0x4944298541015a 0xf4e1c9855510ea 0x3a84364828d14f1) (w 0xd2450c83791e0a 0x1ffc243826907a6 0x205440880ad0f26 0x15542a286b110ea)))) (q (q (q (w 0x239447787190392 0x1b1c214854111e6 0x1f1c471839311ea 0x214c04588f71bb2) (w 0x30400743d3824a 0x13e46c98c5d09ba 0x1604668400f897a 0x160625e84fd18ba)) (q (w 0x238c47a800f07a5 0x150407585810116 0x13e437f82be87a7 0xc2215fc0eb0a82) (w 0x107415f88ef0392 0x238c09288531bb2 0x160447b87c70116 0x502184c54101d6))) (q (q (w 0x20a405e865b981a 0xefc67b87b10266 0x27dc1848c810742 0x204c056874f0f56) (w 0x15143588875102a 0xafc47781c90aaa 0x1f1c47988e507a6 0x10a409288531bb2)) (q (w 0x3ac2c088f7083a 0x22c47183930a82 0x121c71986e6815b 0x18dc47a88ef0e32) (w 0x3402184c6c711ea 0xad4794439388ee 0x322c0128833118e 0x32041d083c90062)))))) (q (q (q (q (q (w 0x1ac440987ab015a 0x10e4474808b1bb2 0x23dc3e3812510a6 0x17bc2a080eb0b02) (w 0xf4e47781331396 0x1ec2384c6f31e1d 0x2f467b865b8cb6 0x1cbc64088290742)) (q (w 0x72447988e51396 0x27dc3d588150e9e 0x376447186b11026 0x214c21c88e90116) (w 0x160447b87c7024a 0x39ba3fec54101d6 0x4cc3fe49cf9422 0x15442a283d311e2))) (q (q (w 0x3ac38488f911de 0x1b0437c43d38a82 0x2b41e982bf0dfe 0x13e479f85e2857f) (w 0x23a438988150e9e 0x4944298dd9018e 0x15042c088f70872 0x22c47182bf11ea)) (q (w 0x27a1e9c0eb0996 0xac37780b50502 0xc2472d8c810cca 0x272c3c3872f11e2) (w 0x1ffc0b588f311ca 0x31c29684211022 0x9a42ca815f0996 0x20cc4638d9b0096)))) (q (q (q (w 0x23bc243817100a2 0x23d46ec871307a6 0x160447b87c7057e 0x238c1bf8891035e) (w 0x214c21c88e90116 0x3ac29f8161024a 0x31e09984bd0a82 0xc24140cc751bd1)) (q (w 0x2f43c3872f11e2 0x23cc47285210002 0x202c4cc816b0996 0x20443ff881313ee) (w 0x13c134852f089e 0x37643898171009a 0x7243e382bf11ea 0x4cc4e5808b11c6))) (q (q (w 0x2b40638e4d11de 0x160447b843911d2 0x494429854101d6 0x104c79f86328003) (w 0x31c726800109f2 0x1c4c40a874f015a 0x214c21c88e91bb2 0x22c15f88f5024a)) (q (w 0x1504075858111ee 0x32247548a288003 0x7241348acb0b3a 0x23bc22785510a8a) (w 0x1aec0078e4d11f2 0x1e4c4d280010d82 0x23d438988151016 0x239421c88e9057e))))) (q (q (q (q (w 0x376447184e511e6 0x1504075858111ee 0x2b409288530116 0x13c06985208003) (w 0x3e3588171009a 0x99405a81950175 0x18d40b1868d067a 0x224433e82890a7e)) (q (w 0x117475b8e4d0962 0x12c007844f0b2a 0x9a471081711066 0x1ffc47488f5090e) (w 0xb435d870913ee 0x1ac447c88131022 0x23bc2aa85470aa6 0x1f1c25e88f311ca))) (q (q (w 0x3ac2c088f71bb2 0x21d40dd80ad0a82 0x238c09288530002 0x4654400f8116) (w 0x3932000c00f024a 0x12f4056800116f6 0x1372000c00f09f2 0xee42d2400f9bfa)) (q (w 0x1407b8d04805b 0x17b40a3408b83c2 0x2f64f48b18815b 0x31e377869f05d9) (w 0x186a075c4a11255 0x4fa0a3c2271a12 0x36c43f416385fa 0x70c6a7419590be)))) (q (q (q (w 0x9f42338cda84cb 0xefc042844c857f 0xd341a58724810b 0xc26354896485fb) (w 0x28921e9c3df1815 0x32c35383010182 0x2baa180c2bd0bda 0x92c10a860704ce)) (q (w 0x10e618085ed0456 0x854303826705c9 0x99c13f824a84cf 0xc0421c86170182) (w 0x2eda133c2bd0bda 0x9fe10c88c1005e 0x17b4172c22d1e85 0x99c21cc7870603))) (q (q (w 0x9fe15e85ed04fe 0xe663048b570731 0xb941cc82190f0d 0x99e13f82670bda) (w 0x25f213fc3e51815 0xe6610c80070782 0x902226cf391205 0x38422c0c28d0522)) (q (w 0x35641ba4215842a 0x223a319cc0d06f6 0x40c3c346a78262 0x6cc44f40f181e2) (w 0x28fc71f46f9907e 0x1ff661486048f8f 0x23da43ac1d511bd 0x33c4b148e59146)))))))) (q (q (q (q (q (q (q (w 0xf8c6c048f392aa 0x15a44f0422d845a 0xf8e25f84df09b6 0x30a43fe8d991b7d) (w 0x11146b448f98bda 0x35e435844458896 0x15b4773492b874a 0x10b43a9497d8ac2)) (q (w 0xdec1ba86d304da 0x239a216c9a718be 0x239e3248d69136a 0x86417082c10f0d) (w 0xc9c46449b585ce 0x290a508c905121a 0x15146f14a2583ca 0x290e6eb85c90b9a))) (q (q (w 0x1343af80d71631 0x15842b688cc81af 0x29e60ac81a08ebf 0x2942556caa30175) (w 0x49444b4a518dee 0x30e2d080c2912f 0x25a24e5c1071395 0x1b040c9496983da)) (q (w 0x1f5e26187d68327 0x32fa565c50118c5 0x15fc7b74ad38b6e 0x2bd63118d2695e3) (w 0x2eaa259c5b70965 0x78c5514aff879e 0x8fe11f828a9547 0xa3a0d6c0510359)))) (q (q (q (w 0xbbc4e1423f847e 0xa3e0718a408517 0x27a216cc5b0859 0x9e605d80b304f2) (w 0x290618884cd1519 0x2db61cb8e671515 0x36d25c6c3b31751 0x27525d4c6ff0d82)) (q (w 0x33fa2d1c5650b46 0x18944c343138626 0x1c3c349d5928e 0x56e0ad81571757) (w 0x19ac18183b30659 0x1b3a196c6771596 0x169c7884acb8a5e 0x2f562408ea6976f))) (q (q (w 0x18224e0c3191381 0x17b44f94bef8776 0x3ae04480ea97e7 0x364a5fbc6f50bc9) (w 0x3cc6db4c0b8b4e 0x30b637a85e6984f 0x8441e18dbb0c11 0x318e5528d8698b7)) (q (w 0xae2637c2f10f79 0x353215cc2450492 0x158456a4c7b8ae2 0x1aa44c44ca9897e) (w 0xaea665ce27197f 0xe2c12c8b3d1002 0x1baa12cc35b071e 0x29215dc6c10b6a))))) (q (q (q (q (w 0xe2e4708cbf1306 0x251c3108e2f12f1 0x2be41c588e109ca 0x32fa1c5ccbf10da) (w 0xe2e1c589871ac6 0x332c26584e513b1 0x16d61c58137197e 0x152c736879f0c4d)) (q (w 0x1ab449a8983167e 0x72417785b5197e 0x332c4b8838b01c6 0xbbc0e48e171222) (w 0x238466589711222 0x2d144bc838b01c6 0x32fc4c180a5197e 0x2d1465f40a591c2))) (q (q (w 0xbbc0e485f48b6b 0x2942da89111a8a 0x238466589711306 0x2384086838b01c6) (w 0x2efc08b879a814b 0x305c0ae817a8717 0x1c04634415d815e 0x17d60d885208b6b)) (q (w 0x189e1d98f230c09 0x406080838b11c1 0x255c052812512c9 0xcc41af41018202) (w 0xd7e11387048663 0x163420b8c191669 0x26a21c5ce990b22 0x6d42e7470586b6)))) (q (q (q (w 0x2b94341479b891a 0x1ffc40989f70b8a 0x1bfc5da45c59022 0x6fe14981be8f3f) (w 0x30f21d5c7650755 0x447548018392 0xf3c64240018a9a 0x260e1df84e2879f)) (q (w 0x39c24d4c43d0c19 0x671388ef0002 0x1a846be802314e5 0x70c18a880c93b3) (w 0x164c4ee8d8e901b 0x23ac08688c693bb 0x1ae4285851711da 0x2b9653788c6821b))) (q (q (w 0x23c446384ef1bf1 0x23ac71e88f51a76 0x39c457284fd0002 0x214c0e488e90d72) (w 0x34844718e2711de 0x34ec4754ae58d5a 0x1ae473884fd0002 0x238c71388ef0392)) (q (w 0x20a2000c6ad1a42 0x28ec58e80470192 0x1ad470a86e306da 0x238c46380010a46) (w 0x389c47786ad1a42 0x1a8c42988e90d72 0x43457285ed11e2 0x8246f940019db2)))))) (q (q (q (q (q (w 0x4b409388290193 0x22444638227123a 0xfa44e2854d13ba 0x1ae4000850711da) (w 0x238c71388ef1ce2 0xbb2000c6ad1a42 0x28ec35186b50dc6 0x41e6822713de)) (q (w 0x82c4424001918e 0x13f600088e4821b 0x3abc03b8025042d 0x8cc6ef82a704ba) (w 0x11c48e820b021a 0x1f02086c2271bf2 0x376447a871318ca 0x23dc15282a911c6))) (q (q (w 0x20cc11988918002 0x89c033806310a6 0x2f6442948e391d2 0x8c415388331122) (w 0x20ce00088f7044e 0x20a6414812b1145 0x23a4419803d11c6 0x1e1a419c00111ee)) (q (w 0x13f4429c12b0266 0x1bba27ec8330412 0x92c59c86751a12 0x385434f86a30586) (w 0x13f611384fd147e 0x108c48e80c91051 0x447b810d09fa 0x15546674001844e)))) (q (q (q (w 0x92c5628aa88193 0x19f423c87648847 0x446344fd9d0a 0xe4c610865a8003) (w 0x2772414ca9d17aa 0x10b42e74833879a 0x228e2aa83151123 0x24e04980bf0319)) (q (w 0x96205fc4c11c6d 0x9663818ee9172a 0x16d2414c1b11051 0x74461f45b58566) (w 0x3d3434a48c78b5e 0x256a471c64f0dbe 0x174447148e58c3e 0x350c6b8895f0bae))) (q (q (w 0x1aec3888ba90cd2 0x16842d5895e8ba3 0x238e07a8c8e8baf 0x1baa00dc01b0755) (w 0xc1472943ab8d82 0x1d040688b970156 0x14440a8b610f26 0xa4c17a8713038a)) (q (w 0x2e145518f088157 0xd8c2de81a08e83 0xaac1a98a7891d3 0xbd438942ab982e) (w 0x20de41b893086a7 0x3092475c0810169 0x36443f748ed8b6e 0x23c6016840a91df))))) (q (q (q (q (w 0x1e1a47ac56d1305 0x255a076cd5501da 0x1e1a47bc965014a 0x46a48ec10501e6) (w 0x16e460a411b820a 0x4bc09487871a9a 0x2852097c4fb097a 0x16e636085b102be)) (q (w 0x28224e2c6a912c1 0xf642024a098ada 0x4ac403835e87b3 0x26144e2894311ba) (w 0x38c7144807968a 0x2aa676e8d389547 0x2b9603280810e81 0x3b0259ac6a910bd))) (q (q (w 0x1aa443f4b3d87ae 0x28262868a0896c3 0x201a531c2f314c5 0x35441c44b95848e) (w 0x162c0cd81f3056e 0x66e38088b718aa 0x3b9a45bc10110d9 0x249c1bd4b978ad6)) (q (w 0x2ba428588f6924f 0x145c428450b8d72 0x2f660a6885c95d3 0x148a612c3c311a1) (w 0xc043c3811715d2 0x21b2180c6b90b7e 0x29bc1804ae98a16 0x23e400643018bda)))) (q (q (q (w 0x17b440d86c10c22 0x4dc291843904ce 0x17b42df8a6f0602 0x131c5b343018d72) (w 0x32c21144398d82 0x341d98d690cb2 0x17b43088b910872 0xc041e98787058a)) (q (w 0x108a065c8530bda 0xc062f68b9109d2 0x10e647081c91591 0x35a432c83010d71) (w 0x10e2180c0cb0782 0x72c49344398146 0x2ba44158bcb0622 0x3594332853b0872))) (q (q (w 0x36fc10880a30c6a 0xf9c28b82670002 0xf046b486590846 0x106413e86190456) (w 0x10746b185ed0006 0x1ae406580050602 0xf046df821111ba 0x10a1f3c0cb1ac6)) (q (w 0xf9c05d80b50332 0x9f430c822b1782 0x36fc10880230602 0x106422283c11742) (w 0x358c1b885bf0bda 0x12c2021c0cb0006 0x2b7c612419988c6 0x946ef885111c2))))))) (w 0x17b40218a87190e 0x32c00180051ac6 0x115c2670002 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,66498779337617298539855896),(10,6653432566578965862614287772098630),(11,1315106069726666765),(13,2150158272584468679683760567369749),(15,7674638256168252850309),(19,66800826099900788803485832),(22,118211795820741),(23,8449626715836416032917),(31,15167725703),(32,972891882211803271),(33,76171514145707373395451969),(36,16175112327),(52,950370032562618505),(55,7859249834636835233937),(63,876630),(66,71334740884036637108084869),(69,8301958157964865118341),(70,4462669919647822609087602692882577),(73,389327891109150978406024250376240696000518),(81,1376313),(82,138546787311701),(85,299475070634979469584038736476118171459601),(86,139103590260905),(94,1878056575655550996),(95,8449599694788474601619),(97,139103322202328),(98,896314743211597958),(99,130856783429798),(100,12987070831176628543513),(101,136904566669409),(102,77380587521267887567216724),(103,16979255381),(105,168797668150216573936684183442075429158916),(107,841887784256970507512711421961),(112,8302025743299115630788),(116,1004420927289032734),(117,61964864567030738534408327),(118,68915450241121648733372548),(120,99516339626118),(124,68916889154720540321357977),(128,138550613057660),(134,1876137),(135,954862087519273109),(137,139104932700348),(138,106115557138606),(141,7969952822025367298181),(151,968391031363199133),(163,130856850620585),(164,9334863232798682423321),(165,1026930677478531177),(166,136903425990740),(169,2150128559605231334346751075393563),(170,3136252754349661560840),(173,7600977380114030616710),(174,3914970572460414878002624829989001),(175,9224371956933029240979),(177,84632186827337432043823124),(178,9150548914448850427957),(179,815243902068105350),(184,1697887847991943176),(187,12953542825),(188,14362673273),(191,77380587588825184137191572),(192,77380144655278989489971345),(196,84628312538155611974737940),(197,86440594444905540514693134),(199,139103322153119),(201,140752589643969),(202,7895909108658213396501),(203,16980385985),(204,8855513638850856059080),(205,328069424010642181852484670817030453821472),(206,9335169515514951745656),(207,299615645240548861401681559577),(214,279805883643336832810406322193),(223,96718677764131257143500817),(224,711654512695975969),(233,9150598491985956544632),(234,1080973873006977129),(237,1013402285940146206),(239,9150666049822886010953),(244,9445602264932789985425),(248,117661972242516),(253,123709488275657),(255,93091014645394101443600404),(256,11363649243757330726917),(257,139104395911375),(258,1315106069726666756),(266,8449626711987857039533),(267,1062975419295572101),(269,851279296895164548),(274,104465551401095),(277,76171514145704621395157057),(278,15168299143),(286,1031441424804364421),(287,152464114477142015958780081212701322723377),(288,3910993502291873857566),(291,1974465),(293,12483674284),(295,792374714829082662683344633876),(296,96716463925156631978287136),(298,107605171312670934074556420),(300,1080987618580365469),(303,567044850418962585529831628948),(306,563003286044024861),(307,1876149),(308,36574175444404036694376480),(311,10551960975468025610271),(314,16980517033),(315,9335178538108174434461),(316,515045321926098099812703469702),(317,9150598490336890331256),(318,963883583378350214),(319,15168364679),(320,2182537059191931829334084356843591552592367510482770460700),(322,131402243891334),(325,1387144422915022873),(327,1878047778421514265),(336,16174817457),(337,72845455265533977341075596),(341,549703714644373313368162967694),(342,99135754586070623149301765),(343,37783101264009320020279328),(348,1080969476235993256),(349,140752186753183),(351,9224335917139552092294),(355,96718234826099057001496593),(359,107598382910851808221372437),(364,10330469446041534144532),(365,812187197062818173496804843588),(366,16712065215),(367,548888),(370,1851527),(372,137454121795751),(382,14352044306644888551455),(383,139102583947432),(385,123709756727497),(388,138552827412601),(393,96718677547953526489161745),(395,1711436585461260333),(397,125907571622023),(398,1031430429688012936),(400,8117526774615312507028),(401,103915996954781),(402,9445746393866841956512),(403,132506252460201),(404,106115691421877),(406,1085493419378925769),(408,1153060605781328045),(413,140754468446365),(415,12986944727637813633041),(416,1135012671898681500),(417,279805884528888644087987830792),(419,4612172440176251281428),(423,1432179320012808222),(424,117660630065216),(425,13872496541111801094169),(426,12953575596),(428,8781650096964708647078),(430,9445872500154771898583),(431,12953395336),(433,12819202207),(435,1135039612551176399),(436,9150598493085333971064),(437,125908511170695),(441,96718677547956825762471984),(446,5132068674704774976970396268994613),(447,120410818732189),(448,125908376952965),(449,136349710483486),(453,8276094665860639745236720230613024),(456,139103322153117),(457,12986944720490987782175),(459,138554573168781),(460,76473007717344430653874309),(461,109411205955716),(462,116008275722372),(463,124804368744580),(468,263407994123715282749315435502526718220154641978753055),(469,140752388317374),(470,10810242428942808555524),(471,11953940565911115702276),(474,2150158271677700482952799449350159),(482,1026937276964864197),(483,932355637073141905),(484,1026932878649892996),(485,42540184490400455946929042787837460656),(487,99135754568063921825587208),(488,28412966823206172338888711),(489,15168249991),(492,7969930302377963323527),(497,66196658576715274691739783),(502,139100301754455),(512,76472675441731484377055377),(513,279803768724115273412132413457),(521,1013431976379195590),(523,15053020595190753755202),(525,112709740839044),(527,113809252466820),(529,124258908225708),(530,120406322233476),(531,15168364751),(533,12101532537847171063878),(534,4237577169921530836801556756306684348327198752),(537,229256563695693),(548,11275542649),(550,136353804714048),(554,13577312604388730724400),(555,990910679707459794),(562,7637744768020833730696),(568,17614096554156082378927485722017472516),(583,2271892346101135253292025345753104),(587,69218862422775455957450887),(595,72845344589573134576918664),(601,9445804941212290506950),(604,4462669919647822757706390396108945),(605,1139534415614607388),(612,1080994217999302828),(619,3579051193655133184025),(632,69218862422775455957721223),(638,35536996200111713604464201476677827555177620119618),(639,623994323798590216689807859860),(641,139104932782293),(645,138555176460412),(647,16711950549),(654,139104396026076),(656,4464580470987431288852),(658,1013429776953188485),(666,8449599694788474675347),(669,756683909819277361),(670,125906229338245),(685,2150173130585465956269840052797468),(686,12839492374438441771036),(704,34156065406625514898464798),(705,1135030266232471708),(708,36573843403009610880581664),(717,262472306053458110236139733022),(718,262472003637517751443241058334),(721,9445746396065931976861),(722,14430019716),(726,76473450434699699634307231),(729,1139531116677685405),(730,132505111371945),(732,66499000721093323551645828),(738,7647087448024468304248801189298224),(739,10330469446041399926804),(744,77380587593328783831343190),(747,1013432526067826774),(749,11879653541),(760,106692315812000538479468600),(762,36573843402989816382693396),(767,107599010140684363212816420),(768,1261038684137005061),(769,139103322169534),(775,117110136447109),(777,990910679572709445),(778,7969952822025367265413),(787,8449626711988192723080),(790,1135039063399366828),(791,139104395731133),(792,972865490711109768),(793,29231292883013629463020623470289966920219263909897),(797,279807395833728110513388732462),(799,309519165997544756919495245870),(800,13134644787616005333065),(801,1711436584655921197),(802,13429734148748914294828),(803,9150346227178059522133),(808,9335137990867785343133),(813,381133865048005235161358487826345784188946),(814,4095654608808867905580),(815,1135039063399170220),(816,4612122903329531953181),(817,139104395894989),(819,1153060609002676381),(821,132506520838351),(837,124809201172684),(838,139104060407996),(851,14429782046),(853,968388282584195225),(855,11342758024),(857,972894631259168916),(863,8191327264453851922564),(866,124259512541371),(872,563009332753899549),(874,10330613566179090046996),(880,186922681524277),(892,8264852992934283845665),(894,279796514173050885457527865361),(898,16175055041),(899,9445872501254350430382),(900,139104395968732),(902,111225344864159682825822285),(903,257520848090801439051752808456),(904,16980517054),(905,1693419987928686648),(906,1031445275377049801),(909,1751936540138848260),(910,1531277205324406804),(911,1769950938648330244),(912,1787965337157812228),(913,4612172460519162552345),(914,1751958533056086060),(915,1823994134176776196),(916,1842008532686258180),(917,229254349103172),(918,96718677547953527026221088),(919,8449599695888791535749),(920,3514653),(921,3547445),(922,990909030104334357),(923,21763099804354644795244548),(925,3318025),(926,10330559518035558006809),(927,3350799),(928,4462608014786180301107984052879496),(929,65289669037080275546341511),(932,3449113),(934,3514649),(935,3547417),(936,19647258430254538794672148),(937,262470492037476332793191841836),(938,3547421),(939,3383583),(940,3547423),(942,3252517),(943,9150598491986426708088),(944,972865490711117959),(945,1769972931565568044),(946,14352044320389790793794),(947,1783483730447679532),(948,959376134184804486),(949,1819512527466643500),(950,1842030525603495980),(952,18610672720312785016853349397329739785),(954,3350833),(955,8449626694393858932872),(956,1878034033720860692),(957,1715904447135522852),(958,15384967399179978973213),(960,13577884560991651110985),(961,139102650900639),(963,9798992004),(964,1031441426146336915),(965,96718677547953526690521113),(969,3547457),(970,3252549),(972,3252551),(973,12987016787981905420305),(975,8892344075504718618825),(976,3318087),(979,12138466567739165966416),(980,257515709381282300087240957960),(981,3514697),(982,20605326109423714648438051064108302364),(983,14942340130748496445506),(984,14610298737421724516418),(985,3318109),(986,36573843348946622330699801),(987,92368775725188),(988,122060220833993),(989,963857191877648518),(990,562996686424023069),(991,563009333223923780),(992,10330505479788033155089),(993,3514709),(994,12986944728737795022865),(995,12550766758),(999,1121517267924459730),(1000,1013427027301343385),(1002,66498779337646440900501652),(1003,1013430327178879111),(1004,756690509506453525),(1008,4612194980716792684617),(1009,12953493639),(1011,71636566447463096423882820),(1012,15973466278),(1013,3481957),(1015,981897982156210240),(1018,1531277205727518788),(1019,963836846482661433),(1020,702645111263600673),(1022,8707894651365021622478),(1023,3481969),(1024,106390084249001693230407705),(1027,131954348261448),(1028,963850593599782998),(1030,37783101282034713646080029),(1031,66196547657539709675143308),(1035,684627416702812184),(1036,1008886589873487968),(1037,137454121820307),(1038,1927573629621936148),(1039,37783101282028116576018457),(1044,58491711151697928791387780509860093977),(1046,1409190),(1049,7342241041083630362655),(1051,16644776003),(1057,113646922795236373201231937),(1063,8892362091552025682056),(1065,1761412),(1067,8892362091551219982469),(1068,8449581680390435315848),(1074,11363757335096391540756),(1075,981897982155882520),(1080,15053034108739421585474),(1082,1117024662406365289),(1084,111225787599526599590420497),(1090,11342741657),(1094,11946786982),(1096,34714589253346086510867337332210799097867137384480),(1098,1139536064345866327),(1099,10268737622),(1105,4237620758465098451033005608500179732246298653),(1109,1878069770868924493),(1110,17181450415),(1111,11806208971939372064785),(1112,33852395074151213481426960),(1113,16711868617),(1114,74962293115141568198664312),(1115,138550612819992),(1116,382842805724381204),(1117,123708011421849),(1118,3579051200253008257049),(1119,37783101241484723672686624),(1120,1031448572972146821),(1121,1117003217701371920),(1122,9150490364358582894712),(1123,8301994214252627615901),(1126,1117012568181407864),(1133,12752167081),(1137,9298118379386046562428),(1138,8412679134459850465366),(1139,9335137994716143583432),(1140,7637726753623263887502),(1141,62870636581019528467644549),(1142,1117015317564457080),(1143,72846230222468997331812416),(1144,7969961830873889816712),(1145,1139547059529613432),(1146,8302007727800557142149),(1147,138552828133500),(1150,8117540287059971965060),(1157,13134824933800324931652),(1162,136349710581880),(1164,9445818464106740195533),(1166,117108525670534),(1168,140754468700333),(1170,17614238573113873849913672600012554271),(1171,2292184664665230442980263334379552),(1172,96718677692073663508422681),(1173,36573843421024009725747256),(1175,633901773527669425848832401556),(1177,1116972980930379896),(1179,1031423831812767891),(1192,981901280825409620),(1199,981902380337037398),(1204,1013428127618572441),(1205,1008926177124515936),(1209,299612925157333125248449970207),(1213,139104194666711),(1214,1013431426489106600),(1216,36573843258877928788131872),(1217,8117540287063461625989),(1221,5132068674705623946038599567777845),(1222,2892057),(1223,99517413433477),(1224,6383316631413488566420),(1225,1711436585461653564),(1226,123314344747336099095494722),(1227,999920078253432979),(1228,3416421),(1229,28412966809695373456777224),(1230,2398346974699089764372),(1231,11363577188362517651481),(1232,972895731106570438),(1233,14647097636781151133702),(1234,3416445),(1235,940931148534558564588303261728),(1236,1031439227391869092),(1237,4612172460519766851616),(1238,15973376166),(1239,139103590539457),(1240,4612122919271846371357),(1241,544759509646406076895413289100),(1242,1031427680908771462),(1243,1130524467246309524),(1244,77379554463064067738771616),(1245,140754468831452),(1246,4612172464368527114300),(1247,7969952822025367494789),(1248,11363757330148387692569),(1249,11363487114170745462809),(1250,131955757621360),(1251,8006751685094735937600),(1252,977347095474798616),(1253,959353042293014580),(1254,117661570236615),(1255,1126032412893462700),(1256,5132063712366074191956375471661081),(1257,5132068672287477158941551637012628),(1258,9298239987019668201577),(1259,562996687027806228),(1260,567040921078029975302104744073),(1261,139102986444981),(1262,3579082729298825060383),(1263,16980582616),(1264,810733705035423879),(1265,240188780329896535874450358289),(1266,977365238222078024),(1267,1076480171736342663),(1268,3416405),(1269,279807698175895012607363776544),(1270,3579051200252807127069),(1271,15168225449),(1272,5192923328738667914020240177209492),(1273,124259243991206),(1274,1017897084441395224),(1275,3514721),(1276,1139548160047956161),(1277,240188780329896536974230421536),(1278,19647332235249631598247968),(1279,3449173),(1280,9335025395928628043977),(1281,140754468831420),(1282,1139534415213011077),(1283,12986944727638283509791),(1284,1013427027905683604),(1285,11806776492014082392096),(1286,41542878107970445643222130851709100166),(1287,1139543212245631172),(1288,999904677909495872),(1289,77380144799410672119685280),(1290,968384434159108228),(1291,860287045972762772),(1292,36573843402994766265679897),(1293,1139532216055480488),(1294,1153027619291390105),(1295,5192923331760687188994212902412309),(1296,9335025395928627650708),(1297,76473782494107422701117597),(1298,8892344075504718160017),(1299,972890232944377992),(1300,29231426687488808817556849196952186265974580961305),(1301,3416373),(1302,9445872508949925167261),(1303,1265544484398473236),(1304,12581062299976127127581),(1305,68725181423645),(1306,15369625769),(1307,7969952819276588228755),(1308,8855464059666629992472),(1309,15973531817),(1310,74962256325242260932788414),(1311,1564844),(1312,126035128763687424691183637),(1313,479138343962291102634094280808997119688736),(1314,2072825),(1315,7895931627206777421888),(1316,3449209),(1317,176479737282616),(1318,9335052421375286984858),(1319,139103322153148),(1320,16980238529),(1321,8855464099249048592480),(1322,132504104542368),(1323,3136216739298148614169),(1324,703187724824897537175839735820),(1325,1153054011731583152),(1326,1085481320790540360),(1327,1715904447135522836),(1328,9445602264933125587089),(1329,4612231007312170688537),(1330,37782326446708430479990809),(1331,37782326334113491791937556),(1332,14020088508101866258492),(1333,1711436584387575837),(1334,7969952819276588228756),(1335,124259176874153),(1336,111225344855152483302383633),(1337,1031448573777617060),(1338,16711852233),(1339,711652310518341665),(1340,67102393593621030745907342),(1341,62870046267194771252543621),(1342,309519165702428384634584989728),(1343,257520848090832965900827885576),(1344,626455393059973521956687487112),(1345,1531345376119529545),(1346,140754468847838),(1347,9298240002969432588484),(1348,139100905971886),(1349,5111711971772587458231506138464396),(1350,229256563753020),(1351,4612122919274463854624),(1352,37783101264017566357487648),(1353,76171182104325592368906373),(1354,229256563884092),(1355,8302007721202883371144),(1356,1589801456935051284),(1357,10330613570577136558097),(1358,12986944727088862855199),(1359,1139536614974398665),(1360,1139536614974398628),(1361,12544348973407935045657),(1362,139100905914525),(1363,37783101282034715055530057),(1364,8855464082210645024873),(1365,7121298999746992775313),(1366,4462645154196284682130860201312392),(1367,37782916796576829731733536),(1368,209463139803204),(1369,13355860100),(1370,132506252222621),(1371,8412616123095850721344),(1372,19647332235249631598215188),(1373,1531274456545533977),(1374,12987016787981905764384),(1375,140753663525040),(1376,1531292598487195673),(1377,37782510954696408232796192),(1378,16845750444),(1379,176480005750844),(1380,37782916652441848634540064),(1381,1711436584253612092),(1382,11806713380046312505376),(1383,12987016787982039638033),(1384,136903627808961),(1385,1153040266292764879),(1386,8449622216635707965641),(1387,77380144799408473029337248),(1388,1153027620096704657),(1389,563009333223923732),(1390,563000536660934676),(1391,4612122914324849532953),(1392,10810269458237556883522),(1393,8855464086055177527368),(1394,4462627823036804602467986711912581),(1395,4612100385330992422932),(1397,12617949348),(1398,4612100396326712680473),(1399,58035080926042198874169369),(1400,9445872489157440684189),(1401,4868332964281059952614886513688712),(1402,99136381775375726545518600),(1403,1080956276055875657),(1404,16711753881),(1405,125909249327173),(1406,229254349103124),(1407,436896997912944672),(1408,125909249589357),(1409,4464621025926817800248),(1410,99136086640974748669124625),(1411,99136086640974748803276808),(1412,15369552038),(1413,2535581005434108737882547497992209),(1414,279807698323500492044639010848),(1415,13577744987886713684072),(1416,12147916837),(1417,123616834497173789994262572),(1418,141303955292272),(1419,990912328638914717),(1420,1531279404348022804),(1421,37782510954696408232853535),(1422,117658348617861),(1423,103366241173637),(1424,7379454324941129851014),(1425,99517749108884),(1426,11363577186163292930073),(1427,66498779238544706425299091),(1428,2695449),(1429,1711436585126076507),(1430,756683907134595081),(1431,8449626720235536687237),(1432,186930197864468),(1433,864776896871931929),(1434,117657945710616),(1435,154487088513044),(1436,1017922379920539814),(1437,12986944728738130567197),(1438,8892344072205311221956),(1439,3394583746319357255700),(1440,208923115102268),(1441,309519165702428384634585186336),(1442,2040001),(1443,12886270016),(1444,15089945617330784911409),(1445,1445686268859195412),(1446,19647332217230833632878612),(1447,1126004373065261210),(1448,140754468847806),(1449,472918787079029052231194509337),(1450,74961259836229473207877752),(1451,1031448573777313925),(1452,1017932826287669417),(1453,137454927200415),(1454,1711436585125814325),(1455,16711868629),(1456,117658214146076),(1457,68010121088617062100770900),(1458,62870636653085369849487502),(1459,137454323122354),(1460,2213861519563484766228),(1461,3579091736498750930976),(1462,5111761502976050173715964948095124),(1463,15385039451826012979205),(1464,10330428911995687477267),(1465,968391031363379333),(1466,8449599696438547423365),(1467,1711436585461653596),(1468,7969898751339095335045),(1469,1013428677844287695),(1470,12617949317),(1471,76473450452711899523522708),(1472,136353871331448),(1473,137454054727873),(1474,106115557081245),(1475,12987070831176427577376),(1476,102767107283366575700705300),(1477,562996686692261913),(1478,132506520756425),(1479,567041827846181653771925487748),(1480,1876143),(1481,1085491218207908000),(1482,12952928328),(1483,9335047910078071242909),(1484,8194885795656482901275589967519776),(1485,12752142511),(1486,12953469094),(1487,103366240837765),(1489,9445818459157327061168),(1490,1031448570488758405),(1491,124807187701924),(1492,16175079643),(1493,981897982155833478),(1494,5192923331761425220963724154306720),(1495,1153043562075881631),(1496,9298185943824139460677),(1497,5030552625516973389041000359534712),(1498,77380144799411771899814089),(1499,139103322210519),(1500,140754468446389),(1501,972891882211311751),(1502,137453853196399),(1503,99517144924293),(1505,66498779238544706290983045),(1506,117110941851805),(1507,136904298733721),(1508,1139547610224697512),(1510,9335065929974743187604),(1511,138004749754540),(1512,8449622216635707891860),(1513,9335169517714511872120),(1514,12986944723789791436832),(1515,130568600713360667660787765),(1516,136903425425432),(1517,29961965646353279914391515904291907012083186728964),(1518,762659319474267696775185989636),(1519,140753663410348),(1520,140754267390015),(1521,125355601207437),(1522,8412616104406569263134),(1523,1080989268317249641),(1524,8412670170691841892436),(1525,9298240002412830990441),(1526,8855464092651978825812),(1527,1031448572972007557),(1528,42540427933789595742189732397735125202),(1529,125908511432870),(1530,9298185943824139755625),(1531,9335065933273747882144),(1532,1878069771674361916),(1533,1661896989560578108),(1534,1458351),(1535,815247201072816276),(1536,8301994206003068993669),(1537,16175087785),(1538,16175112361),(1539,9445863491304303337649),(1540,106389641527147772022104089),(1541,1013428677844287623),(1542,14647043593583743614985),(1543,102762421323924269040902169),(1544,99136086640987943144554504),(1545,623994323798635259284292280516),(1546,995412629462950021),(1547,106115355779217),(1548,123314603042287727034376258),(1549,846764701413171340),(1550,12986944727639021322271),(1551,995397782834733202),(1552,10330559518034148663315),(1553,1080994217999442092),(1555,990910679572783251),(1556,1031444175731146949),(1557,972895731106570441),(1558,9335065933273747816608),(1559,16980361409),(1560,12987016787981905797152),(1561,1531292598890307652),(1562,972894630655205523),(1563,118210385412126),(1564,13134644792564009181252),(1565,13135216812939207835715),(1566,12987070831176964505632),(1568,106115489988768),(1569,15385147569556574478372),(1570,122406174444903459155132420),(1571,8117535783463566090397),(1572,1117010915759259768),(1573,7969952794534355206277),(1574,564567156877952006079993413780),(1575,1139543211305771167),(1576,139104396099806),(1577,139104395968702),(1579,138552894587004),(1580,18611342099259593226771535723690819600),(1581,8449599694786327117957),(1582,990910679573217413),(1583,1711436584052072507),(1584,1622191),(1585,9335178530960543432861),(1587,1135029716073283614),(1589,1153060608667033781),(1590,8080646798916378140820),(1591,4612231000715906424861),(1592,76473450434678256271859860),(1593,141295566585920),(1594,881519697280694527320983674912),(1595,1116998264529788953),(1596,4464580470987431288840),(1597,8302007727800288780421),(1598,130857253396681),(1599,132506319511753),(1600,990910129817288852),(1601,1116980127755960440),(1603,108312969494662),(1604,96718677547955176494858271),(1605,99135754568056224505602065),(1606,76171551124774360572231870),(1608,3088713),(1609,16174858406),(1610,8117535783463230546077),(1611,36573843258876829008003104),(1612,96716463898127886784397343),(1613,13023784157745156366365),(1614,137454054547615),(1615,137453853073567),(1616,139104395952316),(1617,981902929958609095),(1618,96718234970215894479208465),(1619,137454927200423),(1620,1031448024424554697),(1621,4219251282054889266484086431613062),(1622,130857119236286),(1623,132506051076297),(1624,136354475016279),(1625,139104395968693),(1626,19647332235249630188871700),(1627,9335169515514481582200),(1628,9335115471767049961629),(1629,132506050896044),(1630,1603338648726937645),(1632,4624924244112600568747583270486148),(1633,972891332455571592),(1634,96716463925153882997776413),(1635,299612925157333125248449970201),(1636,9445818463006959935664),(1638,37782916652445147639250976),(1641,1004420927825969182),(1642,122609975451678),(1643,7969916788280344584325),(1644,111225787599528250737033264),(1647,12987070831177568526368),(1648,9445818445962918887597),(1649,1878069770600489028),(1650,10330428911995620401177),(1651,123159664599136),(1652,99135754568056224639754248),(1653,972891882211819653),(1654,1135030266232430748),(1655,869287097865052176),(1656,9445858998152183775391),(1657,959366238379032733),(1658,53198639737299335484866695),(1659,871608923411475773052359835680),(1660,75566055071188231870718099),(1664,12986944721041146249247),(1665,8449622214436684669076),(1667,120411020517574),(1668,14966915271),(1669,119859250970779),(1670,12987016787982040137801),(1671,12986944728737324933137),(1672,1013431426018943123),(1673,999917878961758340),(1675,16711950552),(1676,139102516682909),(1677,16644374615),(1678,4612194980717128228937),(1679,8449599694789079015577),(1681,10330428911995687510041),(1682,16644751528),(1684,114856402210834593568268341),(1685,16711876801),(1686,14056855885013754445856),(1687,15839568036),(1688,16711483456),(1689,1535760462040702996),(1690,11275542614),(1691,77379554490087314904563872),(1692,1080989266169765993),(1693,309519165702428384635390599200),(1694,16980123808),(1695,139104194404542),(1696,1589824000480419869),(1697,16980385999),(1700,2213861519563484799001),(1701,77380144799411771899830473),(1702,8117540287063193264261),(1705,77380144799411770892746909),(1707,1139516821281767452),(1708,119687825583426245512011807),(1709,14161526950),(1710,977398228403298425),(1711,9150485859658302169097),(1712,12986944724889504325663),(1713,2040049),(1715,13613989893362535497760),(1716,15839568068),(1717,132506319446217),(1718,15168299209),(1719,125907571646597),(1720,140754267545822),(1721,18777495616069006712212121279420448798),(1722,1153052361591742654),(1723,1153054010859184318),(1725,11363577191111296720925),(1726,8449559153044570308740),(1727,12987016787980898795549),(1729,65289853509024612403519621),(1730,8449581680390569533588),(1733,125908377215140),(1734,972894631594926228),(1735,12986944727638753157151),(1736,8892362087703735025869),(1737,999917878962176135),(1738,1080994217999245484),(1742,137455128527041),(1744,11363487114170745462804),(1745,1139528917520589001),(1746,1139528917520195737),(1747,8892303534860459868296),(1749,972888033585070215),(1752,16980385951),(1756,77380144857966262831538351),(1757,1022438075987951764),(1758,8449581680389965119635),(1762,140751515803838),(1763,495226795063196950313214345248),(1764,130856313757862),(1765,111225344864159680946511889),(1766,1135039063399170237),(1767,10330505474838418890769),(1768,1153054009651175600),(1769,96717644530288698296041501),(1770,12986944727638752878617),(1771,1585320401457225760),(1772,864790092622274585),(1774,8892344072204908527752),(1775,11342741640),(1778,810733705035423876),(1779,277331515939669825596911108140),(1780,2515281262251981731506388558430236),(1781,228706539601976),(1782,98967322140813),(1783,125906229469332),(1784,3579091735397427044381),(1786,7859069666459330330756),(1788,15369552041),(1789,711647912471830561),(1790,977398225181523992),(1791,1693419987324641333),(1792,13872496541111801094197),(1794,1013429776953188487),(1795,981899631222128785),(1796,9445872513898734149806),(1798,12986944728737324982289),(1799,779215655408902277),(1801,1062975420302393508),(1802,12752142505),(1805,139104395698333),(1806,1031442526463664276),(1808,500954135271504590834185972977202096439313),(1809,15975173132596656939016),(1811,2040033),(1813,9150670559476404813944),(1814,9445872508950931800237),(1815,125908444315817),(1816,1017931176953036934),(1818,7896165820434983075912),(1819,8449599694789079015572),(1820,25692072022796618007052313),(1821,15973785769),(1825,131957302001805),(1826,12987016787981436035104),(1827,1139542110183596189),(1828,1130524467044843668),(1829,1085498366040055973),(1831,111225344864159682557190192),(1834,36573843258877928318148633),(1839,66801121450496542247518344),(1840,65289853518034010883276933),(1841,15089733919008555704326),(1844,8449568166842304348296),(1847,137454927200428),(1849,990909029500002437),(1850,8117526774614708363397),(1851,963883583378350217),(1853,77379554490085665703985309),(1854,84627500890423567606513681),(1855,15089914069593136472110),(1857,96717644530288698027540505),(1859,140754267414687),(1861,11364045620448124641300),(1862,96718234826097957221539872),(1863,15384967399180247408665),(1864,8412616123098266935360),(1865,68010194889106355112902815),(1866,12987016787981905371153),(1867,68010268698602296885616785),(1869,1711436585125765173),(1870,93091309955436014677196853),(1871,96718234826099057001693229),(1873,13577312605488242360365),(1874,111225344864159682288812109),(1877,12101532538946816909380),(1878,12101951378661038481481),(1880,11363464596172608774189),(1883,13577312602189103489072),(1885,8043730788922128744582),(1886,111225344855152482161532945),(1887,1139534414205222942),(1889,13577312604388730724423),(1891,1139536064949289024),(1892,11363757331797856657444),(1893,14610298723676822274079),(1895,141304223498304),(1896,16175112358),(1897,140754267390145),(1899,139103322226863),(1901,76472970796814341418229908),(1902,12953493673),(1903,139102986444957),(1904,1153027620096778400),(1905,1085493417432424617),(1907,119860593524904),(1908,123708011520157),(1910,130855776886950),(1911,633901773822790251698073624663),(1912,8855464081656862548032),(1913,140754267390124),(1914,59243416400319521383055493),(1915,14020088505352482988085),(1916,14905446628856040955950),(1917,756690507694350397),(1918,132505044328614),(1920,140752388079727),(1923,1085487370991116421),(1924,53199193144132843315757192),(1925,1071980970491101384),(1926,1153060609606779071),(1927,140754468716764),(1929,132503634845865),(1930,15385147562959034818633),(1931,17614096554156082120668585983861948447),(1932,125906699329705),(1933,139104395952301),(1934,1013428127752855750),(1936,9335065932723052347456),(1938,6678405983748827086872),(1939,12544258903614410760212),(1941,1085493418036633764),(1942,139103322226845),(1943,1013416030641660064),(1945,16980517101),(1946,1013428127148851393),(1947,1117016417612955768),(1949,136350113235064),(1957,623994323798500117755466940549),(1958,12819341489),(1960,8264843959344669401113),(1972,9445872513899338244253),(1974,140754468741277),(1979,8302007723402242588808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2710727 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5342a68ab11ded 0x181c31a822b0a16 0x2a1c54983a1190e 0x17b413380010086) (w 0x32c00180051ac6 0x456f88508087 0x8ae5c88422829b 0x141c47b814d11a1)) (q (w 0x10c28f85131ade 0x291413386b90196 0x10c08688c88087 0x389c4b84043968a) (w 0x5362d083aa8197 0x4340218e2711a9 0xffc2ed8dde8087 0x3852180c9ef16b2))) (q (q (w 0x1ae418086a305ba 0x28ec1ff86ae85bb 0xb7611386b905ba 0x1a8c4f784ef14dd) (w 0x89c371830185da 0xc021e0c6b50d72 0x3a0a180c6b9044e 0xf021f3c2ef1696)) (q (w 0xa9c03b43c185ba 0x1de1138ddf0466 0x24141a1c6210685 0xffe48688ff120e) (w 0xc440a08a8d0e8d 0x32e43080cb05de 0x10e64b089dd1149 0x111649d89dd1131)))) (q (q (q (w 0xd0c4ad89dd1141 0xffc0658439088a 0x264411c81a30096 0x1504676807704ae) (w 0xf2408b852309c2 0xf3435c82270736 0x1de16e827d0832 0x32e58e82091109)) (q (w 0x30459180770001 0xdb468580cb0736 0x39bc5228e2706ca 0x1a8413e8421168a) (w 0x342402384ef0d36 0xf0451d8617135a 0x89c16e86b90602 0x2c9c3c340778086))) (q (q (w 0x7245a140cb9786 0x1e9460842dd8622 0x13c1d380df16de 0x10fc0cc43018c42) (w 0xe9e61387868687 0x2cdc0a143c19a9a 0x10e62c689aa87ff 0x2c643e188250d99)) (q (w 0x11160908786887f 0x2f42ff80d11621 0x10fa274c3a51332 0xc44699443f8c6e) (w 0x142e0f382588a0f 0x2e6a28fc32305c1 0x1dc46e435786ae 0xf3e1e78bda8a47))))) (q (q (q (q (w 0x176e1888bf90f49 0xf3c06a8a2f0271 0x121c31081c90bb6 0xb742a283010622) (w 0x1a14589838a8273 0x26943ff87e51d36 0x7243a3874b0e9e 0x303457f87b08603)) (q (w 0x3a6c5a443cf81aa 0x1e34413838b06f6 0x1dfc515873313ee 0x1b9a1c5c3110392) (w 0x15ac77385b70ce6 0x1aec19d81130db6 0x203443941138de2 0x12f43e745db919e))) (q (q (w 0x2af445988ce8bff 0x150477b882513ee 0x2b7c31b88d10bfe 0x235c46488e10392) (w 0xaf45fe8cf28bff 0x23442a68d3a8c23 0x233c40688730c22 0x7242ff80011166)) (q (w 0x17fe47088d71192 0x235c4598d1d119d 0x184456888d08c23 0x21ca2ffc8e10bfe) (w 0xe942438113117a 0x22cc467850311a2 0x2142089c8d70bfe 0x10c0898503824a)))) (q (q (q (w 0xcc2089c52300ee 0xd5c08a433186b6 0x2f6208ac2bd16fa 0x1e1a1abc0cf112a) (w 0x53c3b0811700c2 0x3ec28b81dd0bff 0x234c44a82fe8c23 0x145e28b8d2a8cb3)) (q (w 0x14ec0e58d6710f1 0xc4443986111062 0x28c28b88c9101a 0x1b540ff83008397) (w 0x4e41578545079e 0x7241c582dd0622 0x34c424386210c6e 0x29d446781cb10a2))) (q (q (w 0x234c05188cb11b2 0x148c089865911c2 0x4e603b804311ae 0x233c3918af910a1) (w 0x18dc09c88d11a3a 0x10c46b865911c2 0x4e6089852300ee 0x20344398bfd0645)) (q (w 0x2df408a88e11192 0x48407688cf06ae 0x235c15e813715f2 0x34428f87d881db) (w 0x45615e854d15b6 0x234453a8cf30bb5 0x2ff44708637022a 0x34c446b82bd1792)))))) (q (q (q (q (q (w 0x4e400088d301da 0x148c03b80430226 0x3b660f817a8087 0x1dc713804311a9) (w 0x159400340439ac6 0x4ac3db40778aea 0x15ac2bf89508227 0x251c1f6893a822b)) (q (w 0x72e60a8c5c8273 0x7fe0718311087d 0x224a16ecacb1145 0x30544c14301962e) (w 0xa4c4f14357800e 0x186c4f3840c8717 0x18dc36843cf8816 0x145e0918786887f))) (q (q (w 0x1e1a28fc6731ae9 0x1e003800b001a 0x46428b400d8ae6 0x2b641948a608a2f) (w 0x148e25f8c6c8653 0x2eea1e3c3d7078d 0xb8400045db807e 0x233c1d288d085c3)) (q (w 0x17342978de88c23 0x1abe3788f0e8cb3 0xe6a35ac57d10fd 0x33aa03bc0771a22) (w 0xc545c545258a4a 0x12447028eba8d73 0xfc20546cd893a 0x3bec470403f87be)))) (q (q (q (w 0xf402283ce8da3 0x1b5636888c8879f 0x2e4059825b0121 0x15940058baa8123) (w 0x12d212dc5751a22 0xc0ad817d0102 0x1b8e68b88d482fb 0x2a12274c62109d1)) (q (w 0x3aea378c6730b6e 0x15fc00347238016 0xc1c55c47618ad6 0x159c2bc80068f9f) (w 0x225656f8948910b 0x30f244cc49d000d 0x35460648a39532 0x2fe449f48bd8282))) (q (q (w 0x24fe2b88c2691f3 0x2b5420784c10d99 0x264a4c1c3b71952 0x6bc46449918596) (w 0x15f46a649e3911e 0x85e12e821693df 0x179424e859f1dcd 0xc9619285010bd6)) (q (w 0x1af42b38a0d09b9 0x23540cb88c8893b 0x33a22f5c1b1035e 0x1b6a506c831165a) (w 0xcac0004a2f9436 0x29862d88ee6948b 0x15042a78d570dbd 0x29d654c85ce94df))))) (q (q (q (q (w 0x16dc4d084691509 0x235c5a188dc9343 0x1234677838c9527 0x2a6633f867d0512) (w 0x2ac608283bf1901 0x346a568c2850161 0x2dc43944ad98086 0x21d2574c595082e)) (q (w 0x1d3c5744af9848e 0x5c440a804f009a 0x2144098888f0d62 0x456c88d3024a) (w 0x154443988d1178a 0x30bc47085550a9a 0x232c2c585c30a5e 0x2be446788d90146))) (q (q (w 0x17fa588c04311be 0x153446880fb1aba 0x21444398d3d11c2 0x237c0d181b10356) (w 0x2d0434a45ff8086 0x6041828b850ce2 0xadc380855510e6 0x29443178a2e9627)) (q (w 0x234458988e10d76 0xadc0f488511052 0x173446e84750e02 0x383441885ff04d2) (w 0x2c441ad88d91196 0x202c4d288150e9e 0x2be4358881313ee 0x10c46f88cf0146)))) (q (q (q (w 0x237c3c1817883d3 0x4c446942b78086 0x7a60f4888f15b2 0x28bc3278a6105fd) (w 0x1aec37b862f0dbe 0x20443ff8a988bff 0x19541998d390d62 0x153c53788730c6a)) (q (w 0x16c47738da311a2 0x1bdc02188df0146 0x19942ff817911ba 0x237c5288c2f1a7e) (w 0x18be2a0835b0086 0x13ec0998d4d0225 0x234456c88d30f07 0x23842aa854d10e6))) (q (q (w 0x7a62a081e90c5e 0x2cfa317c1330225 0x37aa517c1b101c6 0x7f446b8aa91886) (w 0x59c1738677136a 0x28c0008b950656 0x28ba0b3c04311be 0x140c353832b8146)) (q (w 0x2344317800302ce 0x18be1f481e90f06 0xcac00087e302cd 0x15a46158ee682cf) (w 0xcae25e84fb0af6 0x223c281816711a2 0x7a41f4862f0262 0x20c4197818082cf))))))) (q (q (q (q (q (q (w 0x12242c5870117be 0x2af42c485c911ba 0x204c4fb835b0362 0x10c46f80a30d62) (w 0x233c57c81e90a06 0x59e353804302ce 0x27dc28185eb0b91 0x3da469c86b11026)) (q (w 0x16c44478ee7145a 0x30bc15b83330b16 0x238437b86bb14a2 0x10c46f80a302ce) (w 0x37c4000416783d2 0x15e422388d118d6 0x60615b888f0dee 0x37c44688da31b8d))) (q (q (w 0x276c2ff800111ba 0x223c77381ab0302 0x30bc15b858b0b62 0x10c46f80a314a2) (w 0x148433c88a28303 0x214405187d915b6 0xade0de85028357 0xc14467819b1525)) (q (w 0x16fc5b9823d163e 0x1edc15e8137056e 0x298c000812b0fc6 0xd6c439804311be) (w 0x228c1f78b948337 0x1f6426b81ab0a42 0x28c09b819b11a2 0x604470804311be)))) (q (q (q (w 0x59c2818873056e 0x2c7c000416783d2 0x59e0b381788303 0x66e6c683210a51) (w 0x237a0d5c69d09bd 0x4fa0b3c04302ce 0x5e20f4c04f01be 0x19dc12c423d8b4e)) (q (w 0x9660b388d503ce 0xc1410a8bcf0719 0x207c0008add11ae 0x233c3de87d90882) (w 0x1a6c36088d10b0e 0x238427c85010a82 0x179c37688510dd6 0x169c4b486030bd2))) (q (q (w 0x59c46a87030146 0x237c0bc825910e6 0x210ac35b0086 0xc0c25a87bd0652) (w 0x2b4c773856311c2 0x1c0c05185d90876 0x85412c88730cee 0x59c46a86a911a6)) (q (w 0x148215bc04311be 0x10c46f80a3034a 0x5c2190c25910e6 0x1c4c4188b2d0372) (w 0x371415d8ee7094a 0x1f64190888f06c2 0x141446781d510a2 0x169c15b85e5064a))))) (q (q (q (q (w 0x237c05186a911a6 0x59c46a87030086 0x85412c88730cee 0x237c27c8178856f) (w 0x23440b388d50086 0x8f42f24325856e 0x1c0c1ad8dc512fa 0xc9410a816711aa)) (q (w 0x10c46f82b711a2 0x21d41ed8f34842b 0x1aa43ec88d30642 0x96433b804311be) (w 0x7b4428837103b6 0x76e0b388d5042a 0x76c46881fb02f1 0x10c46f816711aa))) (q (q (w 0x20543a78dce83b7 0x28c0ed88cf0e26 0x964439804311be 0x7bc41881ed10a2) (w 0x76e0b388d5042a 0x1aa446985a70e09 0x76c46e804311be 0x1c720b3c16711aa)) (q (w 0x5e20edc8730fb2 0x19ac0a541ef89f6 0x2e400f8078842b 0x2c642a680d280f3) (w 0x13423b8481099e 0xab457a87f507e6 0x2c9c3db423d874a 0x9bc04942599786)))) (q (q (q (w 0x24e0268c0d027a 0x1514773866311c1 0x2ba400042b78a5a 0xab41d0804d192a) (w 0x170400a83f307ee 0x10ac2a088150e9e 0x5626588130f56 0x1e5c00a80930281)) (q (w 0x1d943d88a290e7e 0x1e4c0e48de9082e 0x10ac40a87590e9e 0x5ac26588130f56) (w 0xadc13488dc802b 0x232c1c980150a5e 0x2844fb81c911b2 0x1ac440987ab141a))) (q (q (w 0xf3405181671192 0x1dd47588296802b 0x23840008545082e 0x1e404c8aa50646) (w 0x9a42e6847508ee 0xfa446c80a31196 0xc1444781cd0142 0xb5203cc26d0512)) (q (w 0xe8464a80010e6a 0x331c03c85c107e6 0x73412c8305192e 0x72409b8015111e) (w 0x28344fb88150e66 0x1eac1e6842b0a82 0x59c46486b11026 0xf84051804311be)))))) (q (q (q (q (q (w 0x200ac4bd07ca 0x1e606887691b42 0x13ac1f9870915ed 0x1e464084dd0742) (w 0xf342a088150e66 0x232435888130f56 0x28c02188df02ce 0x155447084bd07ca)) (q (w 0x1eda00ac01510e6 0x1e62d981290732 0x17b43058e8b0d19 0x40718b310caa) (w 0x16cc2f68ee700f2 0x223c46b887311c2 0x20a411e854f0a9a 0xf841f2801511a2))) (q (q (w 0x1ccc3a788d91196 0x27dc40589e9102a 0x204c3d583cd0a82 0x28c02188df0d62) (w 0x5602188df02f2 0x1cbc1df880f1899 0x30540408e7500f3 0xf9409484bd0f6e)) (q (w 0x41c35488d307c2 0x28340e683e911a2 0x237c35888130f56 0x41e680a30086) (w 0x40c1518bfe8127 0x235c68980810432 0x1aa411e852b11a6 0x232c00080930996)))) (q (q (q (w 0xfa409b85bf11b2 0x67c46e880b13d2 0x17242c585cf08ea 0x7344fb81c9002a) (w 0x1ac440987ab141a 0x10c46f81671192 0x3202049c3cd0146 0x73460a808100f2)) (q (w 0x40e09487b680f3 0x40a094cacb0859 0x40e1f083e500f2 0x40c11ec1051be9) (w 0x2aec468817907ca 0x202c4f483e90126 0x541e687ab141a 0x10c46f86b11026))) (q (q (w 0x313c47040938146 0x1e4c0e488cb05ba 0x27dc40589a5102a 0x10c46f86b11026) (w 0x313c36841038146 0x54049819f11ba 0x232402188df0146 0x270c000810302ce)) (q (w 0x67c46e85c90e66 0x11dc447809310e6 0x204c4fb80150b9e 0x237c05186b1102a) (w 0x59c46481c90086 0x24e02188df02f2 0x99c5908be30169 0x44e5809f05ce))))) (q (q (q (q (w 0xc14368831104d6 0x28a421687530512 0x31444708c5f134e 0x23441f083e50cd2) (w 0x3754414858f11a6 0x12042c58093030e 0x172446e847508ee 0x283400a819f0b9e)) (q (w 0x1d3c4d287ab13ee 0x205440588130f26 0x232c02188df0d62 0xf3409b88d90146) (w 0xfa40b388c90392 0x1c243318a60802b 0x10c46f40938406 0x96628c8d1a8207))) (q (q (w 0x363473080c10f6d 0xf472f426b897a 0x3b9c1d8826b09b6 0x341c25e84fb1856) (w 0x41c000426b89f6 0x3b9c2b98a12820f 0x36e437442ad95ae 0x2b8412a42b78ce2)) (q (w 0xc863a3813c85bb 0xc8e242863d155d 0x2a3a160c2c10001 0x3d3405843258a8a) (w 0x3fc47a40b18342 0xdb415d40ff8a22 0x2241518aa48343 0x16b42d18951145a)))) (q (q (q (w 0x12ec0ec84af0e16 0x12945b142a382d6 0x8404c80b08653 0x9dc040817d154a) (w 0x33467c89550f0e 0x174c194815b0d7a 0x12942ef84990956 0xa8c0b584bb03b2)) (q (w 0x76461640b1825a 0x16bc058816b0976 0x2c42d78bf68163 0x2c60b581d90976) (w 0x2066c74f0b8d 0x84c000417d866a 0x81e10380008427 0x213bc2e30001))) (q (q (w 0xb9c00042a3931e 0x42e164810a85c7 0x2088c2c90221 0x3f400040f581ea) (w 0x426084800081fb 0x2106c20d0001 0xb241a242bd857a 0xca6164833c85cf)) (q (w 0x2107c20f0001 0xb2410f42198432 0xcce1648340843f 0x219ac3390001) (w 0x2bac0004337866e 0xcf61648aee8673 0x21a0cb9f0001 0x2ee400043459512)))))))) (q (q (q (q (q (q (q (w 0xfbe5d380008733 0x2215cbbf0001 0x32cc0004441926e 0x121664a80008903) (w 0x225ac9bf0001 0x311c00044bb99e6 0x140e1648d7c89af 0x228ccb730001)) (q (w 0x1da4000452b9bde 0x43e164810e8b0f 0x22d1c60f0001 0x31c4000453d8a7a) (w 0x3e607c80008b5b 0x218ec31d0001 0x3c9400045c19dba 0x176654080008ba7))) (q (q (w 0x22efcf190001 0x3b6c00045eb9726 0x183e50b80008bff 0x522317c8c10001) (w 0xb246ec41498592 0x19e646d80008c7b 0x37921f6c2c907d9 0xb2454546bd8592)) (q (w 0x86e164821a8e0b 0x37b238ecc350001 0xb2466047358592 0xf8e16483e28e7f) (w 0x2782078c0f10001 0x99c00047698592 0x1dd61648b6c84cf 0x2762080c1010001)))) (q (q (q (w 0x22dc00047978592 0x203e47180008fc7 0x4e240fc2c9171d 0x13a400041398592) (w 0xb2602189548003 0x57614f8b8502b9 0x2cfa14fc5ed17dd 0x7b442f80dd0346)) (q (w 0x23dc0f38b610ab2 0x1702274c949032e 0x7b427480a302ca 0x170405144e98d5a) (w 0x3b840bb82e690eb 0x59438188bb1e5e 0x13a40cb86ad10ea 0x3dc77a41658146))) (q (q (w 0xb9e2e088d282ef 0xb9c3de8ee916c1 0x65c47b894911a6 0x49c404416582ca) (w 0x38bc4ad42e7825a 0x13a61f4862311a6 0x15a42e0c57b000d 0xd6c3818d369013)) (q (w 0x3fc44b48758b56 0x1c0c43a8193000e 0xdc452381650a22 0x2f1c4b1487592b2) (w 0x186a43ac95910ea 0x109c339869b194e 0x1a2a1f0c3e10b6e 0x1372451c61714b6))))) (q (q (q (q (w 0x21aa45bc4c10ac2 0x2f4c5db48c18086 0x5fc479897b0ce6 0x5fe71389890dea) (w 0x236e02c8d831265 0x14340bf86c709fd 0xd2433c44ff9412 0x22dc46648e385de)) (q (w 0xee41eb83df0f0e 0x2824286840f081a 0x22de05088c2881b 0xc540df88e306ed) (w 0x237c56382930376 0x25dc31b88b7108e 0x238e4878889062a 0x1d7c46684bf09b9))) (q (q (w 0x2304471840d0922 0x261427f8a090a1a 0xd24112440d82fe 0x2fe43c688df06ee) (w 0x71426e83c10d4a 0x15c474b88470526 0x243c5048f370a1a 0x137435282e0844b)) (q (w 0x15c411283050622 0x1434460890f081a 0x5fc4c284ff12ee 0x28240c988cc82ff) (w 0xd6c28f41938e06 0x143c0bf87030326 0x64e248889882ff 0x19e2112c2730cb9)))) (q (q (q (w 0x1a8478e43778c1e 0x2b22206c9f307b6 0x64a248c1c50526 0xe5c70944ff8606) (w 0x42401984df072f 0xce38e89330432 0x8664878c7705b1 0x2f340608d930d7d)) (q (w 0x13e42d384bd140a 0x19cc653835885b3 0xd661ed84f70d3a 0x13140228ceb0d7d) (w 0xc8a022c3db09ee 0x10ec46643238aa2 0x35345aa44df8a66 0x12f427d8c2a8a1f))) (q (q (w 0x22663398a3c8cf3 0x10143b480210735 0x260c5e884c10d9a 0x1b366548ad5076e) (w 0x23066a680f30835 0x2432471cc5d0d79 0x7446a94807900e 0x1b042d886e691eb)) (q (w 0x22a40988964926f 0x29606780a492a3 0x3bcc50f80ad1711 0x1aec7678d431e42) (w 0x2adc61c40ad8b7e 0x1b2427e4969920e 0x81416a84d10eb6 0x2c9407183170cca)))))) (q (q (q (q (q (w 0x25a42f782671c76 0x23ec05689110866 0x27a440a87331212 0x1ffc40589a51332) (w 0x284431286b11022 0x10c48788ff0b7e 0x15040828612815b 0x18dc5bb88770bf2)) (q (w 0x168c488890719ca 0x240427c8a050702 0x1d3c4cc89a5015a 0x4435888151016) (w 0x28443128c3710a6 0x103447f85bf0b4e 0x2b6021890f168e 0x264c06882cd06ed))) (q (q (w 0x208c43b8b890e26 0x1fac2ac87c31016 0x25a43f087ed1332 0x243c47f8625120e) (w 0x2844488810d0086 0x2d1c20685bf0b4e 0x3b5c7908e08859b 0x1aec3018ecf1a86)) (q (w 0xb362df85a7059a 0x2154056863d0b45 0xb34480812510a6 0x2432056c043121e) (w 0x188c312890711de 0x2322166c043121e 0xf6c51d40ad815a 0x2a9c086897686ef)))) (q (q (q (w 0x237c0528247130a 0x22ec4b7410d8b26 0x28cc052440d821a 0x103620688890867) (w 0x1036206853d1229 0x15042ac80f91111 0x261431086470fc2 0x7b44bf80a50bd6)) (q (w 0x29544c240f992ee 0x22ec444843f11be 0x25dc07c80a503da 0x3e6086896f081a) (w 0x12c55a81551111 0x191c310835f130a 0x25bc4bf83a511be 0x3e607c886b021a))) (q (q (w 0x37e41af86731ced 0x3e44bb88df1c76 0x3e635483e909ca 0xcc2076c0ed0309) (w 0x4944b1410d8dee 0x192c30240f981f2 0xa404741558766 0xc3c35a8964811f)) (q (w 0x297c77b43318622 0x2d7421b86448767 0x1832206c3110d9e 0x3c1c207443f841e) (w 0x14f65fd887889fb 0x108420e84b104f1 0x3dc08e80811366 0x17ae0ee80050006))))) (q (q (q (q (w 0x184e5a88f4d0d21 0x15345738a4119c5 0x240c12389608c7b 0x1e2403488588c8b) (w 0xcc448146478a2a 0x192e21d85848663 0x1c8a35ac3190ef1 0x1814205843d08be)) (q (w 0x12fc3508515076e 0x1a6323878900d2 0x15b47028743000d 0x17468f83b71952) (w 0x1a430a87890f0e 0x1746d5445f8a2a 0x145430a87890f0e 0x1ff202ec3b700d2))) (q (q (w 0x1a62c2868b0c92 0x21fc4b28a6310bd 0x361401086bc8c2b 0x12a42498069097e) (w 0xedc20584050876 0x3145b3464780ba 0x31625f85371b0a 0x14de6c58b8d0b0a)) (q (w 0xf6c30a86491ad1 0x191c02e83b70d52 0x1b262b78ce68c2b 0x185436485370c8d) (w 0xedc59e895e8a6f 0x14dc2b686a91952 0x843cb8d848a6f 0x191a30ac3b700d6)))) (q (q (q (w 0x1a229bc53707b6 0x2e341eb875f018a 0x10c6c585370c8e 0x5544278584818b) (w 0x2dfc40f86a100be 0xc3b483e31b0a 0x31602e83b7018a 0x1a842608b2f0215)) (q (w 0xedc06284db09c6 0x369c00540c580ba 0x140c1ce815500be 0x2dd461386a1097e) (w 0xf5e06283b709b6 0x140c1ce849309e1 0xf8e1db84c10e46 0x2e005849307b1))) (q (q (w 0x1a2403a822f0c35 0x10145398605095a 0x3cc1cd839f0816 0x2c02e83e31b0a) (w 0x3141eb857b0ad2 0x185427e4075876e 0x3141eb856900ea 0x18bc20f4075876e)) (q (w 0x148c35087230016 0x1c740838a6d1b0a 0x1a2062c3b700ea 0xe7420284db0952) (w 0x1c741cd841b083e 0x31606283b700ea 0x2e005849f0081 0x8be31786a10969))))))) (q (q (q (q (q (q (w 0x8bc1db800b0189 0x8bc559400b80ea 0x3161db80750e3a 0x1094062803d0815) (w 0x1d438e822f0016 0xc0443b400b876e 0x159c03440758fde 0x12fc39140698afa)) (q (w 0x1c045d140c58982 0x1a1c377422f8566 0x11b4034430199e2 0x283c379851d0d1e) (w 0x14341db86490cc6 0x12fc1f140698016 0x273c1998b4e8737 0x15a429985391976))) (q (q (w 0x2a199ca3f0d82 0xc720f7cc0503de 0x24ca18ec8df00be 0xe7e29585a301ea) (w 0x237a1ebca3f0dd1 0x144c1eccd8b041e 0x1a21f1c1ef0016 0x144c0f7819d0926)) (q (w 0x162c18040698016 0x37542e48349114e 0x20943c989f71252 0x18d40e48ef7104e) (w 0x1ba42998e2a8603 0x243c1aa87011976 0x183434d864d0602 0x27241db8f2b14e6)))) (q (q (q (w 0x14344b784cb07d2 0x26242a084fb12c6 0x2c28981ef00d2 0x137c769430187c6) (w 0x181434c8dd10d36 0x1c041db864d04ae 0x2c28981ef0602 0x161411788de8837)) (q (w 0x374415988de845f 0xccc117857b119a 0xf8c28687010836 0x2c28981ef00d2) (w 0x173c3bd842c845f 0x1e343ed85910b1a 0xc440e48a8d151e 0x7f411789c718ee))) (q (q (w 0x150403489890602 0x24c426583e91392 0x7bc4b1850d12de 0xf8c00584fb0a26) (w 0x24a41a7837a80d3 0x312117c3110392 0xedc71b8dbb02aa 0x3445b4415580d2)) (q (w 0x36ec6b581548603 0x31dc03483b70602 0x144c4b789c90392 0x271c1f183110a1a) (w 0xfa400581ef0996 0x55428e898882ab 0x1a4005851303de 0xe3c0ba86bc82ab))))) (q (q (q (q (w 0xe6c71b83550712 0xf8c034805d1746 0xacc10883b71dc6 0x237c0aa870102aa) (w 0x362c005851303de 0x32a40c988c68017 0x6bc4b78889114e 0x21ac48781c90376)) (q (w 0x104499406980ba 0x14341db8c7b127e 0x1064b78ca90326 0x174085831d1265) (w 0x138c35084c1165e 0x25bc28683b709b6 0xe5a085c04100d2 0x2cc1588d850e6a))) (q (q (w 0x19400f8033004e 0x27440d183b70006 0x64c286806906e2 0x1d7c04d800b1952) (w 0x6e4423896f0216 0x10444481a5114e 0x36f200fc05d10d6 0x1643c380278182)) (q (w 0x1d7c04d801f0122 0x229c423810b0ada 0x10444481a50372 0x25bc2868ca90326) (w 0x7e0d1805d10d6 0x101a019c0f31b79 0x2ecc155846711b6 0x312020c4950136)))) (q (q (q (w 0x202426d83c101d6 0x68c1db80330082 0x229c0e3884700d2 0x7c0de88890362) (w 0x2c5a020c05d10d6 0x68c0758007018a 0x6c445381c7108e 0x21ac00f81bd1112)) (q (w 0x2b94065409180ba 0x125424b40b38f0e 0x68c05980590122 0x229c0e3884700d2) (w 0x7c0de88890362 0x39a202cc05d10d6 0x564233817b015e 0x2ecc60b82ab063e))) (q (q (w 0x202426c84950136 0x211c03481a300b2 0x22240d888a7038e 0x174435801f037a) (w 0x119c73440418082 0x1a40d180b90556 0x14d4404809b092a 0x211c0de88890082)) (q (w 0x7c0d888a7038e 0x23a202cc05d10d6 0x26c02c815d16ca 0x55c29a8809092a) (w 0x229c444804101e6 0x71c0d881bd108e 0x21ac0d18069003e 0x17b4543401f80ba)))))) (q (q (q (q (q (w 0x2c2be8041876e 0x1a608288c480b3 0x1a2048c41900b1 0x29ca057c0910a6a) (w 0x36ec4d9825f011e 0xedc0488535015e 0x23e2108419116e 0x2312048c0f300d1)) (q (w 0x237a004c0090006 0x23c0048c8300d6 0x17c10d8a448013 0x8c2258933030a) (w 0x36ec0628a730c0a 0x202429a83b71c6e 0x202429a80690012 0x100c46140098012))) (q (q (w 0x15042be89890622 0x23e4358c77121e 0x23c29a80691b75 0x1741db850d12de) (w 0x2312034c00b130a 0x1a8403480330236 0x15ec2be8a868067 0x29cc01188c50a6a)) (q (w 0xce00583b70066 0xedc21f8dcd05c1 0x15f4034c8df0016 0x41c29a82c10af6) (w 0x1a8c034408f8066 0xedc2bd857d150e 0x1a601981070016 0x1a46dd862f1189)))) (q (q (q (w 0xcc08383b7011e 0x14d42bd80588067 0x28c02f806b1266 0x17343f2874f0282) (w 0x21ac70e89630b26 0x229c025801f00ba 0x211c0058985091a 0x73c0f3896f03c6)) (q (w 0x2604880330012 0x1d1c35a81491311 0x36c025801f0286 0x17443580091112) (w 0x1e1c2a080be8067 0x230c02f806b1d2a 0x261402e886b02ce 0x17c1cf40598016))) (q (q (w 0x2312019c03311be 0x258c70e80210182 0x2c02040338066 0x1a603580a28083) (w 0x9e0198027118a 0x1af409d898d00b1 0x14344b7804b003e 0x36c63b802700d2)) (q (w 0x21ac01980091112 0x110446f400980ba 0x1a4462800901ea 0x64c20740098066) (w 0xedc4b7850d1952 0x352443540278012 0xce1ec801f00ba 0xcc63b835f0145))))) (q (q (q (q (w 0xf64004805d10d6 0x22242bd80408067 0x102019c0330083 0xf644c480330632) (w 0xc640518d488067 0x2ab405d88890562 0x2eba020c86b03ae 0x10438c8a3d0cea)) (q (w 0x20944fb8e95108e 0x164c45383630d96 0x26142df89ab0b16 0x237a020c86b1312) (w 0x14d43c3810518b6 0xf7c02085551112 0x189c225843d0c6a 0x362c543860504c6))) (q (q (w 0x2400f83b70bda 0x258c1ec89890016 0x17401380330e2a 0x21ac0a483d8803f) (w 0x102a013c01f00ba 0x1c5427d819d07aa 0x2600f8009076e 0x26004802712c5)) (q (w 0x9e35d86e51e19 0x52c10a8d911dcd 0x137406086be8067 0x25f43eb859f18ba) (w 0x7ec0ea82150066 0x178a020c4f9097a 0x2704470405983b2 0x161c11e849d10e6)))) (q (q (q (w 0x129400384131b26 0x4f40b181a31d26 0x7ec27c84bd0146 0x1a62d480d112fa) (w 0x1a40b389e30279 0x2054399874f01a2 0x214405180410d62 0x12f44be84dd024a)) (q (w 0x13e45bd404189f2 0x35da020c041097a 0x1040bc40698dfe 0x23e01c87288083) (w 0x2352048c4890f89 0x2324188804114d6 0xe4c46740af82ce 0x15442a287530f06))) (q (q (w 0x2d7436782530a82 0x32241bd837504da 0x232c05188d9036e 0x1aa4469804111aa) (w 0x21cc0b388c90622 0x2be3ed878d015e 0x1a9a019c03303a9 0x2be35488d3015e)) (q (w 0x17cc31a8d2f11ad 0x1ac41698b5d03fa 0x59c46483110146 0x2d72057c0af1456) (w 0x2ce188837b04a6 0x1b3c117839310e1 0x1e140e4831116ba 0x2364521876d0ec6))))))))) (q (q (q (q (q (q (q (q (w 0xc441bd826d1196 0x23540e480b31252 0x2fe05181671192 0x23240518c890d4d) (w 0x1aa43dc88d28183 0x8fc23e8296818b 0xc942e68dd71832 0x1dbc46780c50b16)) (q (w 0x304392876d017e 0x24a41bd826d0166 0x27dc22488510392 0x2bc40a88130f26) (w 0x23640b388c90622 0x10446a88cb0146 0x322a057c6a911a6 0xe8401986b11922))) (q (q (w 0x28c26b8485119e 0x1aa4469804111aa 0xc13383c8817f 0x5f451f8c8c8183) (w 0x33e40608c8705c6 0x108420e86c10b62 0x121408380410d5a 0x9da060c6a911a6)) (q (w 0x121415e81070062 0x234a062c6a911a6 0x1692019c6a90066 0x1aa44698485018a) (w 0x32e1f58140818b 0x12ea062c0af0189 0x19bc00a8473013a 0xcc46e85b70936)))) (q (q (q (w 0x15ec2b4819f1dce 0x1aa446980c50a82 0x59c46480af057a 0x10446a844910a2) (w 0x162200ac8cf0146 0x28c2a085690066 0x2fa062c04111aa 0x20c424480c50182)) (q (w 0x2bc36388cf002a 0x21440b388c90392 0x5602088d50892 0x234c00a832b09ad) (w 0x29aa00ac0af0d52 0x59c00a88730daa 0x56363804111aa 0x32343dc86c10065))) (q (q (w 0x198413283490b16 0x28c35881671192 0x234c02088d50d5a 0x208452486c70d52) (w 0x305408940af802a 0x1eda05fc7830266 0x16c40af823d0e5e 0xcc02485690d82)) (q (w 0xf8405f814b03aa 0x292405788730d62 0x234c05180151042 0x31d446b40158d52) (w 0x3aac6f488530e5e 0x148406884e10742 0x14bc4cc87ab13ee 0xd4c0cf880b1026))))) (q (q (q (q (w 0x23740ea81c904d2 0x236468c80931192 0x12f426588cb0146 0x5ac02088d5119e) (w 0x23846d288510afa 0xce35488d3002a 0x12604982031435 0x3440698ead09c1)) (q (w 0x5c4027804d0b8e 0x154c2a3874f0f56 0x9a440a88130a82 0x23740ea8353033e) (w 0x232c05188d90092 0x238435488d3097a 0x21cc0de88cf002a 0x232402088d50066))) (q (q (w 0x1124428403382ce 0x59c46440338066 0x328c2d8849c8083 0x2384500826b07ba) (w 0x12f401984fb002a 0x5608186a911a6 0xb52019c1930bc1 0x267c19a4049860e)) (q (w 0x2edc17f4093860a 0x122c05540af802a 0x2fe0718e7c8157 0x267a060c3111d1d) (w 0x31640a87330622 0x28c46880eb8e26 0x99c0b388c9002a 0x2bc470804311be)))) (q (q (q (w 0x2be467885111ba 0x2bc46a88290d4d 0x2054409874f13ee 0x236446e871302f2) (w 0x237c46788cb0146 0x214400a88d10086 0x99a079c51d015f 0x54468854d15da)) (q (w 0x3b9a085c04101eb 0x19a45d486ff1232 0x237c35488d30cd6 0x238408588d50086) (w 0x49442880af01e6 0x2be02188df02f2 0x44a079c0431a49 0x14040c985250bb6))) (q (q (w 0x42e1ed85ed0606 0x3c1c01189a9096d 0x33ac2058e0708c6 0x279c2ed40238776) (w 0x4ac01187b7007e 0x42c1ed8c7d0bda 0x2a7c2138ee68047 0x142442880f511c2)) (q (w 0x235446485ed0046 0x2bc0b380f30216 0x130c36082e88047 0x2bc0798bf30046) (w 0xcf413340238bda 0x2be1a48a3c807f 0x3d602185bf194a 0x2602089cc9f1445)))))) (q (q (q (q (q (w 0x47c428411b84a2 0x76c46841498392 0xc5456e4155802a 0x150400a88d110e6) (w 0x1f620abc0410046 0x1aa44698157024a 0x54468804311be 0x158c6a18ee682af)) (q (w 0x55c47080230ae6 0x1edc352818082af 0x48c37a81191342 0x2b6469a41198a0a) (w 0x238401f885082b3 0x23441b885410aee 0x55c0ac8023002a 0x7f457d403f8082))) (q (q (w 0x1ccc4ff82d3099e 0x1b3c41388210bda 0x150400a88d10622 0x59c46480a30046) (w 0xd24629415784ce 0x121c6e988dd02b3 0x17242e7878d0b16 0x3941878c9b15fa)) (q (w 0x5446880a30386 0x223a0aec1671192 0x30240db8851023e 0x59c46485410b9e) (w 0x1c4c0814163890e 0x23740b187dd1492 0x15ac2bf8ee70406 0x28c133815d10e6)))) (q (q (q (w 0xfc46a80230a82 0x29446988e1119e 0xfe00a88d102ae 0x8c2c1812505fd) (w 0x28c40aa4157802a 0x5446888730146 0x55e2df815704ce 0x5260db8149111d)) (q (w 0x6dc4708ac304cd 0x16ec773888f0afe 0x15042c585330b6e 0x23820aec1570046) (w 0x99c31e83e10ec2 0x234401180a30fb6 0x21420b1c157002a 0x1d8428488e1067a))) (q (q (w 0x17b45f98427008a 0x150400a88d104ce 0x4a2022c03f0046 0x112094c4530622) (w 0x5240b185cf08ea 0xdc4011854102ba 0x104081817902ae 0xfc12c86e28047)) (q (w 0x8c46a86a911be 0x11408588d2808b 0x8e01f802311aa 0x310c45f8ef70751) (w 0x269431b854d19c6 0x335c773403f836e 0x162c418851706b2 0x341c46e85c90f36))))) (q (q (q (q (w 0xf6c284811f111e 0x1a2c24f86aa808b 0x341c6498c7f0b6e 0x42e1ed8509195e) (w 0x193c51682b71549 0x526773811f893e 0x29c41a585950c75 0x1ffc65288af159e)) (q (w 0x20442a1879313ee 0x1ac42c488151026 0x28c46e8d39091a 0x234401188d71196) (w 0x1aec0a44157802a 0x32ba0a4c2030de6 0x17c466f815d8b16 0x72401188d70a9a))) (q (q (w 0x59c464804311be 0x58e051801511a2 0x5843388f1b0495 0x130c2d88937149a) (w 0x238437981490ad6 0x526092885102c6 0x586651866f0965 0x17842ba85651dce)) (q (w 0x140425485a70dfe 0x96a0a4c14911aa 0x58e2d3850106b2 0xc4c22a82250cfd) (w 0x1e4c3ff8c8906f2 0x34e435888151022 0x238446f888f0c6e 0x20c429d81a303a2)))) (q (q (q (w 0x3a5c2f186f50df6 0x28c46c81630bc2 0x494428802311ae 0x59c464814911ba) (w 0x58e27f85a70a02 0x3adc13982f90c75 0x3a0c64b86850d06 0x20443ff88150f26)) (q (w 0x1ac440989f70b9a 0xdc0c541758392 0x14840a0875301a6 0x54444785950c02) (w 0x381c2618a4d0b66 0xa3429d82910b9a 0x5d43a7875913ee 0x152c40a881311c2))) (q (q (w 0x1ac42a0854d0a86 0x10c46f8d390b12 0x235c46580a311b2 0x7240a488dd0046) (w 0x58c46a81671192 0x494428801511a2 0x55c081415188ea 0x16c44478e071062)) (q (w 0x7240a481510b76 0x58c46a81671192 0x214a0a8c12510a2 0x3c412582e30426) (w 0x105c3a98e7f05ee 0x25c146888f153a 0x3a0c418809b013a 0x3d4239811b1302))))))) (q (q (q (q (q (q (w 0x236444c86730692 0x20543c981511196 0x1ac440989f71c8a 0x237c05180231a72) (w 0x237400a88d10086 0x58c46a81c90292 0x49442881671192 0x1ccc04983d5089e)) (q (w 0x8c69c86b1102a 0x234402188df0146 0x4944288149002a 0x20543998092813b) (w 0x1d3c39e40938d62 0x234405187b481eb 0x32aa08dc1c9002a 0x10740b482490572))) (q (q (w 0x1324002800300ca 0x60c13181cd043a 0x148406882e30bfe 0x388436e88311c86) (w 0x1aec04e87610126 0x1ffc40989f70392 0x234405186b11022 0x8c69c811b002a)) (q (w 0x23540a8804311be 0x23740b388c902c6 0x19609288510292 0x337c01f8b2b1ae5) (w 0x202c4d286371002 0x1ac440989f71c8a 0x242c171403f8392 0x18d429080d1099a)))) (q (q (q (w 0x16dc2e487610dba 0x1aec04980650b16 0x27dc08d803f11c2 0x1ac440588131332) (w 0x72402188df1a72 0x59c464816311aa 0x235c46580a311b2 0x139400a88d10046)) (q (w 0x52446e812510a2 0x8c69c8102807f 0x24e24387ac80cb 0x234419a8a830db9) (w 0x8c46b88cf002a 0x244029409d93d2 0x1c7c3d887391d56 0x2f407180d91346))) (q (q (w 0x18e44f486210fea 0x180c72386de80a7 0x2f62bb86f512f6 0x121c1f9803900a5) (w 0x39c10040538c42 0x2f446a8c1100a6 0x18dc47086bb013a 0x184446588d90c6a)) (q (w 0x1eac40588150e66 0x2344358881313ee 0x233c31080a3002a 0x232401188d7007e) (w 0x202c4cc85f902ce 0x5430880a30d62 0x235c01f88cf0c42 0x2e5a029c1030046))))) (q (q (q (q (w 0x1bcc70d8ca1145a 0x27602988dd0406 0x202c04e8ce311c1 0x10c46f814b0d62) (w 0x8c46b86110146 0x27600a88d1007e 0x784282835d0559 0x52c08140d990a2)) (q (w 0x22ac40540e78046 0x237c4bd86b111c2 0x234405180430cd2 0x237401188d7002a) (w 0x39c04e88d500a6 0x114457a4103807e 0x14140a7411b87f2 0x95406b885103c2))) (q (q (w 0x6430889991196 0x2c64068809d11aa 0x202c4f4802311ae 0x234407380a30d62) (w 0x12c01f88cf002a 0xb7206bc04311be 0x238461980d70236 0x23640fe80190b5a)) (q (w 0x14c46e86111196 0x2664081809d11aa 0x2c6406888130f56 0x202c4f4802311ae) (w 0x28c02188df0d62 0x233c00a88d101ce 0x2a41bd40d7807e 0x35c2fe40a7814e)))) (q (q (q (w 0x8c46b80150c22 0x237c358880b1332 0xfc07380a30086 0x169c37f85e48153) (w 0x21442a081e10a0a 0x23441888e8f0e56 0x8c46b80150c22 0x27446a805311ba)) (q (w 0x10c46f86b11016 0x2a401f80e70146 0x1c2c14780d881af 0x202c05480d711c2) (w 0x28c02188df0d62 0x235c00a861111a2 0x235402988dd0046 0x10401f80e7013a))) (q (q (w 0x169c657403f81e6 0x1202029cad911a6 0x1564395409d8b4e 0x23243be809d11c2) (w 0x234c01f887302ce 0x8c46b861115b2 0x5446886b11016 0x39c02188df0146)) (q (w 0x37458c405380a6 0x233c073892a813b 0x153c01188d70146 0x54468804311be) (w 0x552054c03f10e6 0xfc56c88d30216 0x35e02988d50152 0x21cc3ed815d1675)))))) (q (q (q (q (q (w 0x234456c88d3007e 0x35a054c0a9002a 0x14c46a80a913d2 0x1140ed40538082) (w 0x121c4f489f7119e 0x1ac42c4880b1026 0x2344051854f0386 0x234c01f8873002a)) (q (w 0x237402188df15b2 0x29a2022c05300ca 0x8c46b88e10da2 0x2a602988dd007e) (w 0x35e56c835911a5 0x35c0c9800d0bc1 0x169c05486f50186 0x234c02288d50a02))) (q (q (w 0x1ac440589a515b2 0x19402188df0146 0x30c01940d780a6 0xce28085a70dea) (w 0x54468855911c2 0x35c2a0803f10e6 0x2b64469804511aa 0x23842ac80a881af)) (q (w 0xfc439801511a2 0xd1408c800c8153 0x1bd406182831e1e 0x2a42d3897b0c06) (w 0x2744288505134a 0x1ac440589e90efa 0x14c032804311be 0xfc43980d7119e)))) (q (q (q (w 0x54468802311ae 0x234c02288d50146 0x158c006401595b2 0x5600a8040801b) (w 0x83417140238532 0x10632a8006807f 0x11636c8c230db5 0x1cb2029c10500f1)) (q (w 0x21a44b689870392 0x275c4364065921a 0x4cc095881680f3 0xbb2054c5a3166a) (w 0x841a282210bb2 0x1e415e88530302 0x28c2e986a90fee 0x34442e885505e2))) (q (q (w 0x1e4215885280f3 0x28c35487f70266 0xbc4054885505e2 0x5203cc8550146) (w 0x188c42d40a38416 0x6a466640a990c6 0xc445fc40c3862a 0x183c09980f081af)) (q (w 0x212c40580d7002a 0x213443186370186 0xd6c42a807906da 0x1ac4354885f0692) (w 0x212a061c35b00f2 0xfdc23a87bd16ca 0x8d414283cd0096 0x38ec6fc820b06d6))))) (q (q (q (q (w 0xa2400a89f5044e 0x1e4c3d5882b06e6 0x205440981a30366 0x1aa442f86b11302) (w 0x99c18885ed109a 0x541c0885281b3 0x28fc06c885d01bb 0xd6c42a807906da)) (q (w 0x1dda073c0c30692 0x82c5398a351cee 0x39c00a82271bf2 0x30c2f680d910ba) (w 0xd6c42a80790692 0x52061ca3f06da 0x1aa44fa40d98bbe 0x30c51c86250bda))) (q (q (w 0x301400a40c38cee 0x216c1ed8b3481cf 0x214431182271926 0x30c43480e710c6) (w 0x290c1c9892481e7 0x42e11380148207 0x3c4c08cc2070465 0x28fc1b2810b002a)) (q (w 0x5208dc0c310d2 0x52e2d38149864e 0x1aa442f897310c2 0x21a4079811b0622) (w 0x1e41b6884d0186 0x30e1ad88550692 0xfe41f98013011d 0x23e56285c48027)))) (q (q (q (w 0x10c4c4854d0591 0x46e1ed8f1c81e7 0x134a0a8c0c11015 0x1ccc3e188271a52) (w 0xbc407182d50efe 0x1b400a41558622 0x55e31a8b0c80db 0x520aec48b1d79)) (q (w 0x188c35841639c76 0x1e4c44841679276 0x27dc40589a5102a 0x83400a41699026) (w 0x5e611d801482eb 0x5201fc03f0029 0x16c00a417b840e 0x60e114801480b7))) (q (q (w 0x520c2c20f0029 0x88c00a418b8462 0xfe07e803e834b 0x227c44081a7107d) (w 0x2fc436b40fd8382 0xc642aa86d2834f 0x70611b80148373 0x16dc213869b1b39)) (q (w 0x16d421e896b03ab 0x1c0449b82a1157e 0x32c20ecc0150cd2 0x7640edc9590086) (w 0x19a41bb814683b3 0xc441038338828f 0x383c44b41ef860a 0x6bc0d98861107e)))))))) (q (q (q (q (q (q (w 0x7bc08c82f11302 0x32b444f82a90692 0x188c0a38b5b1cde 0x89c2728377127a) (w 0x1a6c60289670cd2 0x241413a89711806 0x339c021896f03b2 0x296a08cc04312de)) (q (w 0x520a3c6e91416 0x16ec37341198232 0x127465141b38d76 0x7661ee84bd1b46) (w 0x72444e8e8712b1 0x111c4af41ef835e 0x143463d42078a66 0x21c60d80ec8417))) (q (q (w 0x2182076c24502fa 0x5f653b889f035e 0x8363fc8f5110c1 0x21aa107cdfb0df1) (w 0x52109c8a7035e 0x6ec43542158856 0x5ec19c41bb9112 0x16c42db80068437)) (q (w 0x1d4c60c8d00843b 0x8860db830d1cfe 0xc9208ac57d0229 0xe9414742239596) (w 0x89e2d385d6844b 0x292114c13105cd 0x118426f422f9582 0x8d655180a48463)))) (q (q (q (w 0x364211bc10506ad 0x14344dc423b8832 0x8fe2db8358847b 0x27e2030c06102ed) (w 0x18ac32e41778d76 0x9461788da0848b 0x3232129c6291bcd 0x188c49542558086)) (q (w 0x6e1ca801a84b3 0x28f212dc6f50ba1 0xc443bc426b8086 0x9d62a2843884e7) (w 0x1d02055c6250155 0x12341c541d783ae 0xa3e37986128507 0x1b3214cc1c907cd))) (q (q (w 0xbbc24842ab8a1a 0xa961528014855b 0x52153c2a70029 0x82400a42a98552) (w 0xac615880148413 0x52159c2b50029 0xa6c00a429d853a 0x1c603880148537)) (q (w 0x52039c0730029 0x18c00a406780ce 0x15e02b801480c7 0x5202fc05f0029) (w 0x1ac00a42118422 0x8ce119801480d7 0x307200ac2390029 0xa8400a42398a8a))))) (q (q (q (q (w 0xade0858618856b 0x325a15cc0431265 0xc6a160c2f50392 0xb764ea8beb0216) (w 0xb8608583df1925 0x3b445fa42e785ba 0xb740c182e705d3 0xb7617489d48307)) (q (w 0x28c3c384c10455 0x2fcc47b8d8b0422 0x7da115c2dd0bda 0x53c60a811d0566) (w 0x145473980151bba 0x7020a7c2b50772 0x1ac62b42b580e6 0xf6c01684fb0816))) (q (q (w 0x3722016c2dd0612 0x2fac01688f70cd2 0xd52016c2dd0456 0x8ae0e082ed0412) (w 0x42c016c1830059 0x944515880b0d62 0x92a0c1c0db05e6 0x3d2a128c2a9053a)) (q (w 0x143a16ec2110776 0x15f427d8a210266 0x9bc1da42e7897a 0x64454e8b4d0b9a) (w 0x9be37986668323 0x17340c8847b1e2d 0x1f9454e87450eae 0x6460d8813d0e9e)))) (q (q (q (w 0x106465b8ab112a9 0xbde0858b9c85d3 0xada070c4bd01c1 0x357c58342f9939a) (w 0xbe217fc945108e 0x3842f6850d0832 0x2da070c3bd0ada 0x300201dc0bb0076)) (q (w 0x18c422240b780ce 0xbe401e878685f3 0xc0600c8204807b 0x219a189c2090315) (w 0x240a18ac5610ada 0x3a7a18dc2f110ea 0x28c65c431d861a 0xb5a18fc6551542))) (q (q (w 0x341c4b542d781aa 0x146438e8818864f 0xcce60a8d4c8657 0x41c536852312d5) (w 0x341c2b485b8820f 0x1e1a19ac6790666 0x1b7a19ec121022e 0x8445ab434f8876)) (q (w 0xf6c47843538bda 0x136c325840686ab 0x341c4b58da30762 0xd5e1ed8679097a) (w 0x19e41d883fd064d 0xc9e1ab805f0656 0x87c12582c30455 0x540e082a50046)))))) (q (q (q (q (w 0xacc107421f8216 0x8ae62582f8841f 0xc4a195c10b0029 0x108c3c382a500ce) (w 0x42c35186a5058a 0x26b21abc2f70242 0xd5c17b810b0cea 0xd660858b0886af)) (q (w 0xa9c043805719e9 0xbb47a6823286bb 0xdae1888a5686bf 0x193c347828f069d) (w 0x35c433485b112d6 0x3c3a1a7c6f10d76 0x339a1b9c5b10ad6 0x228a1a7c971069e))) (q (q (w 0x19a41b28b4704a2 0x19a449b82030e22 0x16c402089ba86ef 0x1064d78177110a) (w 0x30bc44284ed034d 0x10425e86bb14a2 0x1a443f386968083 0x694336829d0c36)) (q (w 0x69e0cb890082ef 0x1bc414ec00d1e1d 0x18c56843818b4e 0x4444f8438b8006) (w 0x38b45ef411182be 0x1934154869882bf 0x19d4152824a872b 0x1bac376838d0d86)))) (q (q (w 0x2dc08b803c871b 0x1a01ec51103da 0x1aca05bc51f029a 0x4d41c787690baa) (w 0x32743758b83054a 0x1a7c16282c30496 0xf417b88ad0a16 0x1a5205bc35b016e)) (q (w 0x64a0a6c4a30ca6 0x14342f485e50ac2 0x16ac2d080068327 0x181a0c9c23d0326) (w 0x1e1a11ec6570146 0x2dc05b00ce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,126035128889805807785943092),(3,14631420108),(4,1117018615965098104),(5,132506520821961),(6,139103322218702),(7,66498779337617298539855896),(9,8296317647994327530687072294838290),(10,11812520072),(11,1315106069726666765),(13,262470492258846274375459053589),(15,9298276031765579112568),(17,12953460911),(19,139103187992767),(22,1134998373884960873),(23,8449626715836416032917),(25,1139534415548571849),(29,7674638256168252833927),(30,123709353894041),(31,103364361756724),(32,9445872508400840646849),(33,249),(34,77380587633869427754631340),(36,11363487115820214427668),(41,532378599793567362925697572997),(43,9731907719),(44,68010268698602297355395217),(45,10268852361),(46,125908377215129),(47,13490004103),(48,7231862353554964619397),(49,9731907717),(50,53174231592895680924214401328138854448),(51,10268778629),(52,132506252337342),(53,13490004101),(54,10268844169),(55,7859249834636835233937),(56,13490069641),(57,13490135177),(58,544757093492074487237017059356),(59,8302030241950000717958),(60,864774699459485720),(63,876630),(66,71334740884036637108084869),(69,8301958157964865118341),(70,4462669919647822609087602692882577),(71,62643723390043975978960810764956991536),(72,12986944728737325260817),(73,2515298597341651348065471051612188),(78,12544240880419002884121),(81,15369347237),(82,8322211925),(83,96717054234477239810007049),(84,8412616101108034379800),(85,4462526301070741855843290250944529),(86,123709488103488),(87,74962256325242260932788287),(88,76472860080309007312625748),(89,940931148534436962450360606752),(91,9445813953359213240373),(94,1139540463198068893),(95,693272114366997164340728242193),(96,15385147554160794050585),(97,860271100101074968),(98,113945870567538933316886553),(99,130856783429798),(100,12987070831176628543513),(101,84627796074365792395984921),(102,15975173132596522721300),(103,16979255381),(105,168797668150216573936684183442075429158916),(107,15385147569556372856885),(108,15369470004),(110,15369691349),(112,1031448024290336973),(115,1974501),(116,1004420927289032734),(117,2535600816101256544424247492517913),(118,52291945368091361583177780),(120,86321663098932),(121,1135023662383767645),(122,15975263204590680801305),(124,74960521948436180108910623),(126,1008893188419747873),(127,1013427027905290373),(128,138548733771828),(129,3925101313739088668212658934113614508121653279),(131,554662427453350380565204566068),(132,117107988668468),(133,167),(134,16980123821),(135,954848893111279669),(136,1569464773761402969892950731481271852497811459318341468213),(137,76473782494108525299753117),(138,1139532215585316948),(140,16175071328),(141,123709488251081),(143,77380587633869975967047837),(148,517282369375194297971451101774061398040608),(151,968391031363199133),(156,7896107267044367990837),(163,6491004974035404778891135804702752),(164,16175079646),(165,16175079639),(166,77380144857960215316136109),(167,4888588139203884193121089040220293),(168,13909408028264029921305),(169,2150128559605231334346751075393563),(170,567026108563539366415868272665),(171,586817734834426487486341054496),(172,139104395968575),(173,7600977380114030616710),(174,111225344855152481691770897),(175,9445872508951066280124),(176,633898145938499794024397373641),(177,1949925),(178,8301998720050741059670),(179,113646923151025142816751672),(180,513166580471830881938432501763856839147552),(184,1697887847991943176),(186,11074052148),(187,77380144574166911358148676),(188,11812503688),(189,11611185204),(190,1008893188150665249),(191,72543851171088151530864760),(192,103366039478324),(193,76166901973223210572029977),(194,15369281588),(196,84628312538155611974737940),(197,96768164659336),(199,139103322153119),(200,84566322259478138890712066092735627704701069773971476),(201,1153045213960806560),(202,7895909108658213396501),(203,16980385985),(204,8855513638850856059080),(205,5030592245342030360152408532910228),(206,9335169515514951745656),(207,299615645240548861401681559577),(208,17181663391),(210,1433767),(211,1139534415010627648),(213,1130522268021588116),(214,279805883643336832810406322193),(217,1153060608801431711),(220,14020088505352818434077),(221,9150287705672744706081),(223,96718677764131257143500817),(224,11141415048),(229,7969952822025702842501),(233,9150598491985956544632),(234,132505581248705),(235,544751954929949145337651363976),(236,76472749417889753648931015),(237,15034138720),(239,9150666049822886010953),(244,10330505474840029503493),(247,77380476791190725576630297),(248,117661972242516),(253,123709488275657),(255,309519165702374330993159348249),(256,11363649243757330726917),(257,139104395911375),(258,1315106069726666756),(259,8744761115165628940374),(260,11611185285),(261,1013427027636887685),(262,1008892088639037473),(263,8892339547161917661217),(264,15369281669),(265,9150296712871999447073),(266,9933201460),(267,1031432078687051909),(268,693321382484719246351232344084),(269,12617883700),(270,14967038156),(271,125357278691381),(272,32154296157679423470220414865566514355998795612191),(273,14020088499305101885472),(274,15385039467770274029593),(275,123710025072726),(276,10671390806),(277,972894628239057032),(278,15168299143),(279,1531271707766267929),(280,1117015317967151224),(281,11812520100),(282,12544222867120810532889),(283,8043753310768690602117),(284,12987070831177366765599),(285,1085493418909147341),(286,139103590695085),(287,118761685901513),(288,3910993502291873857566),(290,499942443484299308),(291,1974465),(293,12483674284),(295,792374714829082662683344633876),(296,16174760113),(297,33853944789819433645621292),(298,9298285036216658690238),(300,4464566979983315640376),(301,9335137992516650147926),(303,567044850418962585529831628948),(306,563003286044024861),(307,1876020),(308,36574175444404036694376480),(309,8855509135252101005502),(311,139104395829405),(313,15385147543165073793044),(314,4612172460519565484064),(315,97867541938228),(316,515045321926098099812703469702),(317,9150598490336890331256),(318,963883583378350214),(319,15168364679),(320,2182537059191931829334084356843591552592367510482770460700),(321,34155733495837676966182929),(322,131402243891334),(325,1387144422915022873),(327,1139543212849725629),(332,29318849481636656904871956),(333,11879702673),(334,1153060607929073870),(335,125907571605637),(336,16174817457),(337,95118292983860),(338,12953460909),(339,11879686289),(340,16174686381),(341,567044548187584258459097563189),(342,37783101313542317509124113),(343,37783101264009320020279328),(344,12953460881),(345,16174686353),(346,110512060006553),(347,1851590),(348,80273342496888),(349,140752186753183),(350,1466420),(351,9224335917139552092294),(352,36573843402994766131363865),(355,96718234826099057001496593),(356,14228062292),(358,65894316409819773692092480),(359,107598382910851808221372437),(363,11363446580123690803219),(364,139103322169557),(365,812187197062818173496804843588),(366,76171182104311844110925957),(367,548888),(368,16174882951),(369,103365100077108),(370,1851527),(371,76473708644076886600949880),(372,626472621212241802047096029268),(379,1581234),(380,972865490711019652),(382,14352044306644888551455),(383,6653244428708837631189820144926745),(384,1315106069726666773),(385,123709756727497),(388,138552827412601),(393,792728653314195589),(394,8302030245798761136152),(395,1711436585461260333),(397,64683176598057553211367477),(398,96718234826099056733233197),(399,76473007717345530098335901),(400,1873528233459392532),(401,4612194978516762591264),(402,4612122919274396745760),(403,554662427527168882057367257140),(404,7084401006900166230069),(405,1441928),(406,1085493419378925769),(408,66801047699544089108652085),(409,7969952819826344042629),(410,8080646800016091455645),(411,139100905906228),(412,12617809972),(413,140754468446365),(414,1253508),(415,12986944727637813633041),(416,103363288014900),(417,8855513638850856026253),(418,139100905914420),(419,4612172440176251281428),(423,9445818456403111518304),(424,117660630065216),(425,15369674885),(426,972895731307847816),(427,1581209),(428,1876166),(430,6383294112865595826311),(431,103915795562660),(433,12819202207),(435,1135039612551176399),(436,9150598493085333971064),(437,37782068102214457995034649),(441,1153060607526363293),(443,9445872508950596288576),(446,5132068674704774976970396268994613),(447,120410818732189),(448,140754468741335),(449,136349710483486),(453,72239811696550850480668805),(454,9445732870972190982304),(456,139103322153117),(457,12986944720490987782175),(458,1153054011127627949),(460,140754468446260),(462,116008275722372),(467,8117540287060240285828),(469,140752388317374),(470,10810242428942808555524),(471,11953940565911115702276),(473,309517654212968340239942066196),(482,1026937276964864197),(483,113812943659153),(485,42540184490400455946929042787837460656),(487,981903479513071751),(488,28412966823206172338888711),(489,15168249991),(491,140754267521196),(496,1761487),(502,139098422173749),(503,124807187562548),(511,25692182676224067458203656),(512,76472675441731484377055377),(518,940944446718664416743829970988),(523,15053020595190753755202),(529,124258908225708),(531,15168364751),(537,47834460495901),(550,136353804714048),(555,990910679707459794),(559,1031448024021803161),(562,7637744768020833730696),(568,17614096554156082378927485722017472516),(583,2271892346101135253292025345753104),(595,72845344589573134576918664),(604,4462669919647822757706390396108945),(612,1080994217999302828),(628,963836847757901897),(643,12581242443961221947412),(645,131956496408733),(647,5030582340612753309935096401281144),(654,139104396026076),(656,4464580470987431288852),(658,8302016736648811298949),(666,8449599694788474675347),(670,37783101282021518969634833),(685,2150173130585465956269840052797468),(686,12839492374438441771036),(704,34156065406625514898464798),(708,36573843403009610880581664),(717,262472306053458110236139733022),(718,262472003637517751443241058334),(722,14430019716),(736,995415378712182941),(739,10330469446041399926804),(757,4868332968512300235693847414374533),(762,36573843402989816382693396),(769,139103322169534),(790,1135039063399366828),(793,29231292883013629463020623470289966920219263909897),(798,126035128817739416312676405),(799,309519165997544756919495245870),(800,13134644787616005333065),(801,1711436584655921197),(802,117655261069376),(808,9335137990867785343133),(812,3925099952609621026552091478920976908415139868),(813,381133865048005235161358487826345784188946),(815,1135039063399170220),(817,139104395894989),(828,118211795869897),(838,139104060407996),(855,139104932839644),(858,15385147538217069944852),(860,562996687027806233),(862,702645114753810485),(866,124259512541371),(868,9335047914476721348704),(880,186922681524277),(894,279796514173050885457527865361),(898,5111711971772292256281481385705525),(899,9445872501254350430382),(900,139104395968732),(902,111225344864159682825822285),(903,257520848090801439051752808456),(904,16980517054),(905,1693419987928686648),(909,1751936540138848260),(911,1769950938648330244),(912,1787965337157812228),(914,1751958533056086060),(915,1823994134176776196),(919,8449599695888791535749),(920,3514653),(921,3547445),(923,21763099804354644795244548),(925,3318025),(926,10330559518035558006809),(927,4624924244112600568734388862353461),(932,3449113),(934,3514649),(935,3547417),(936,19647258430254538794672148),(937,262470492037476332793191841836),(938,3547421),(940,3547423),(942,3252517),(943,9150598491986426708088),(944,139103053660317),(946,14352044320389790793794),(947,1783483730447679532),(949,1819512527466643500),(950,1842030525603495980),(952,18610672720312785016853349397329739785),(954,5111761502976050173704969630416949),(956,1878034033720860692),(958,15384967399179978973213),(960,13577884560991651110985),(963,9798992004),(965,96718677547953526690521113),(969,3547457),(970,3252549),(972,3252551),(975,8892344075504718618825),(976,3318087),(979,12138466567739165966416),(980,257515709381282300087240957960),(981,3514697),(983,14942340130748496445506),(984,14610298737421724516418),(985,3318109),(986,36573843348946622330699801),(988,122060220833993),(989,963857191877648518),(991,563009333223923780),(992,10330505479788033155089),(993,3514709),(995,12550766758),(999,19647332230746031970844692),(1000,1013427027301343385),(1002,66498779337646440900501652),(1008,4612194980716792684617),(1009,138546787024920),(1012,15973466278),(1019,963836846482661433),(1022,8707894651365021622478),(1023,3481969),(1027,131948912115776),(1028,121510330744989),(1030,37783101282034713646080029),(1031,9298118361792853803060),(1037,137454121820307),(1038,1927573629621936148),(1044,58491711151697928791387780509860093977),(1046,1409190),(1049,7342241041083630362655),(1051,16644776003),(1057,113646922795236373201231937),(1065,1761412),(1067,8892362091551219982469),(1074,11363757335096391540756),(1084,111225787599526599590420497),(1090,139103053717710),(1094,11946786982),(1098,529902414494705247877689942041),(1099,10268737622),(1110,17181450415),(1112,33852395074151213481426960),(1113,16711868617),(1114,74962293115141568198664312),(1116,382842805724381204),(1118,8052809881137044401676432707887125),(1119,37783101241484723672686624),(1120,544758907139062834766384636038),(1121,1117003217701371920),(1122,9150490364358582894712),(1126,1117012568181407864),(1137,544758907139085328025174319157),(1138,8412679134459850465366),(1139,9335137994716143583432),(1141,62870636581019528467644549),(1142,1117015317564457080),(1145,1139547059529613432),(1146,77380144799411770892738717),(1147,138552828133500),(1148,126038929310911355553382460),(1150,8117540287059971965060),(1162,136349710581880),(1166,117108525670534),(1168,140754468700333),(1171,2292184664665230442980263334379552),(1172,96718677692073663508422681),(1175,633901773527669425848832401556),(1179,140753462059223),(1192,138546787303454),(1209,299612925157333125248449970207),(1213,139104194666711),(1216,36573843258877928788131872),(1221,5132068674705623946038599567777845),(1224,114852565058370486040698917),(1225,1711436585461653564),(1226,123314344747336099095494722),(1227,999920078253432979),(1228,3416421),(1229,28412966809695373456777224),(1230,2398346974699089764372),(1234,3416445),(1235,940931148534558564588303261728),(1238,15973376166),(1240,4612122919271846371357),(1243,1130524467246309524),(1246,4612172464368527114300),(1248,11363757330148387692569),(1250,131955757621360),(1257,5132068672287477158941551637012628),(1258,9298239987019668201577),(1262,3579082729298825060383),(1263,16980582616),(1266,977365238222078024),(1268,3416405),(1269,279807698175895012607363776544),(1270,3579051200252807127069),(1271,9335025395928023670917),(1275,3514721),(1277,240188780329896536974230421536),(1278,19647332235249631598247968),(1279,3449173),(1281,140754468831420),(1282,1139534415213011077),(1283,12986944727638283509791),(1284,1013427027905683604),(1290,968384434159108228),(1292,36573843402994766265679897),(1294,1153027619291390105),(1297,76473782494107422701117597),(1298,8892344075504718160017),(1299,972890232944377992),(1300,29231426687488808817556849196952186265974580961305),(1301,3416373),(1307,7969952819276588228755),(1308,8855464059666629992472),(1311,1564844),(1317,176479737282616),(1318,9335052421375286984858),(1319,139103322153148),(1321,8855464099249048592480),(1324,703187724824897537175839735820),(1325,1153054011731583152),(1326,1085481320790540360),(1329,4612231007312170688537),(1330,37782326446708430479990809),(1331,37782326334113491791937556),(1334,7969952819276588228756),(1336,111225344855152483302383633),(1338,29319845686883078707027988),(1339,711652310518341665),(1340,67102393593621030745907342),(1341,62870046267194771252543621),(1342,309519165702428384634584989728),(1343,257520848090832965900827885576),(1346,140754468847838),(1351,4612122919274463854624),(1352,37783101264017566357487648),(1354,229256563884092),(1355,8302007721202883371144),(1357,10330613570577136558097),(1358,12986944727088862855199),(1359,1139536614974398665),(1362,139100905914525),(1365,7121298999746992775313),(1367,37782916796576829731733536),(1368,8117535783463834329221),(1369,13355860100),(1370,132506252222621),(1372,19647332235249631598215188),(1373,1531274456545533977),(1374,12987016787981905764384),(1378,16845750444),(1380,37782916652441848634540064),(1382,11806713380046312505376),(1391,4612122914324849532953),(1393,8855464086055177527368),(1398,4612100396326712680473),(1400,9445872489157440684189),(1401,4868332964281059952614886513688712),(1407,436896997912944672),(1408,125909249589357),(1409,4464621025926817800248),(1410,99136086640974748669124625),(1412,15369552038),(1413,2535581005434108737882547497992209),(1414,279807698323500492044639010848),(1415,13577744987886713684072),(1418,141303955292272),(1420,1531279404348022804),(1421,37782510954696408232853535),(1426,11363577186163292930073),(1428,2695449),(1433,864776896871931929),(1434,117657945710616),(1436,1017922379920539814),(1441,309519165702428384634585186336),(1443,12886270016),(1444,15089945617330784911409),(1449,472918787079029052231194509337),(1453,137454927200415),(1454,1711436585125814325),(1455,16711868629),(1456,117658214146076),(1460,2213861519563484766228),(1461,3579091736498750930976),(1464,10330428911995687477267),(1468,7969898751339095335045),(1469,1013428677844287695),(1472,136353871331448),(1473,137454054727873),(1474,106115557081245),(1475,12987070831176427577376),(1480,1876143),(1484,8194885795656482901275589967519776),(1490,1031448570488758405),(1494,5192923331761425220963724154306720),(1496,9298185943824139460677),(1497,5030552625516973389041000359534712),(1498,77380144799411771899814089),(1499,139103322210519),(1502,137453853196399),(1505,66498779238544706290983045),(1514,12986944723789791436832),(1515,130568600713360667660787765),(1518,762659319474267696775185989636),(1519,140753663410348),(1520,140754267390015),(1522,8412616104406569263134),(1523,1080989268317249641),(1524,8412670170691841892436),(1526,8855464092651978825812),(1529,125908511432870),(1530,9298185943824139755625),(1532,1878069771674361916),(1539,9445863491304303337649),(1540,106389641527147772022104089),(1541,1013428677844287623),(1542,14647043593583743614985),(1543,102762421323924269040902169),(1545,623994323798635259284292280516),(1548,123314603042287727034376258),(1552,10330559518034148663315),(1555,990910679572783251),(1556,1031444175731146949),(1557,972895731106570441),(1560,12987016787981905797152),(1563,118210385412126),(1565,13135216812939207835715),(1568,106115489988768),(1570,122406174444903459155132420),(1572,1117010915759259768),(1579,138552894587004),(1580,18611342099259593226771535723690819600),(1582,990910679573217413),(1584,1622191),(1585,9335178530960543432861),(1587,1135029716073283614),(1591,4612231000715906424861),(1593,141295566585920),(1594,881519697280694527320983674912),(1595,1116998264529788953),(1596,4464580470987431288840),(1600,990910129817288852),(1603,108312969494662),(1604,96718677547955176494858271),(1605,99135754568056224505602065),(1609,16174858406),(1611,36573843258876829008003104),(1612,96716463898127886784397343),(1614,137454054547615),(1615,137453853073567),(1616,139104395952316),(1617,981902929958609095),(1621,4219251282054889266484086431613062),(1622,130857119236286),(1626,19647332235249630188871700),(1629,132506050896044),(1630,1603338648726937645),(1633,972891332455571592),(1634,96716463925153882997776413),(1636,9445818463006959935664),(1638,37782916652445147639250976),(1641,1004420927825969182),(1642,122609975451678),(1644,111225787599528250737033264),(1648,9445818445962918887597),(1649,1878069770600489028),(1651,123159664599136),(1659,871608923411475773052359835680),(1664,12986944721041146249247),(1665,8449622214436684669076),(1667,120411020517574),(1668,14966915271),(1670,12987016787982040137801),(1671,12986944728737324933137),(1681,10330428911995687510041),(1686,14056855885013754445856),(1689,1535760462040702996),(1696,1589824000480419869),(1697,16980385999),(1700,2213861519563484799001),(1701,77380144799411771899830473),(1702,8117540287063193264261),(1708,119687825583426245512011807),(1709,14161526950),(1711,9150485859658302169097),(1712,12986944724889504325663),(1718,15168299209),(1725,11363577191111296720925),(1727,12987016787980898795549),(1729,65289853509024612403519621),(1735,12986944727638753157151),(1738,1080994217999245484),(1745,1139528917520589001),(1746,1139528917520195737),(1752,16980385951),(1757,1022438075987951764),(1764,130856313757862),(1765,111225344864159680946511889),(1766,1135039063399170237),(1769,96717644530288698296041501),(1771,1585320401457225760),(1774,8892344072204908527752),(1780,2515281262251981731506388558430236),(1790,977398225181523992),(1791,1693419987324641333),(1792,13872496541111801094197),(1805,139104395698333),(1808,500954135271504590834185972977202096439313),(1809,15975173132596656939016),(1816,1017931176953036934),(1818,7896165820434983075912),(1820,25692072022796618007052313),(1826,12987016787981436035104),(1828,1130524467044843668),(1829,1085498366040055973),(1831,111225344864159682557190192),(1834,36573843258877928318148633),(1841,15089733919008555704326),(1847,137454927200428),(1849,990909029500002437),(1853,77379554490085665703985309),(1854,84627500890423567606513681),(1855,15089914069593136472110),(1862,96718234826097957221539872),(1864,8412616123098266935360),(1866,12987016787981905371153),(1867,68010268698602296885616785),(1869,1711436585125765173),(1870,93091309955436014677196853),(1873,13577312605488242360365),(1874,111225344864159682288812109),(1877,12101532538946816909380),(1887,1139534414205222942),(1889,13577312604388730724423),(1891,1139536064949289024),(1892,11363757331797856657444),(1893,14610298723676822274079),(1896,16175112358),(1897,140754267390145),(1899,139103322226863),(1903,139102986444957),(1910,130855776886950),(1911,633901773822790251698073624663),(1912,8855464081656862548032),(1915,14020088505352482988085),(1916,14905446628856040955950),(1918,132505044328614),(1920,140752388079727),(1924,53199193144132843315757192),(1925,1071980970491101384),(1927,140754468716764),(1930,15385147562959034818633),(1939,12544258903614410760212),(1942,139103322226845),(1945,16980517101),(1947,1117016417612955768),(1949,136350113235064),(1958,12819341489),(1972,9445872513899338244253),(1974,140754468741277),(1979,8302007723402242588808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2710727 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98e12e826302f1 0x6c41c7c2f30f69 0xe5e48088551126 0x25021cdc2f300f1) (w 0xcdc10d439f8f02 0x86c06c80448437 0xd3408140458732 0x2e1c49480b31912)) (q (w 0x11635d804481b3 0x105a03cc2f500f1 0xe6651483379692 0x816102875d0fe5) (w 0xd3a1d4c477140d 0x89a1a7c9710de6 0x1aec37a8f2d1ed2 0x21b40c1888a876b))) (q (q (w 0x22404b8006877b 0x1a01dc03b0172 0xec04bc4a50932 0x816102840c8783) (w 0x1bfc03482bb000d 0x26e04d800680d3 0xa241528023011d 0xbcc414408f870e)) (q (w 0x204c4fb88150e9e 0x393c5628bbc8577 0xe1c14482a50046 0xdcc08f80068047) (w 0x47e35d86f30406 0x34021b9c6651d45 0xcdc1bd438788f6 0x2e641a6834b0442)))) (q (q (q (w 0x1e4c72283870f5e 0x202c4f486e1102a 0x88640989f7153a 0x1d3c110873d10d1) (w 0x2f721e4c6b1102a 0x134c2a5801d075a 0x15ac0af401d89a2 0x9bc70d80070b62)) (q (w 0xf220afc6f30406 0x14c40c6426f836e 0x8860db8220831b 0xbe2120c26d0481) (w 0x146c0f0807316f2 0x6040d2834485f3 0x86c51f885305da 0x5840034181857a))) (q (q (w 0x352c28085750aca 0x5a20b0c5a70dfe 0x88c65e87530aa2 0x26944cc81c90582) (w 0x1120b4c6b11016 0x3d340c540458dea 0x6c443642eb85d6 0xac455543459152)) (q (w 0x1d84511884c875b 0x212c43682210d76 0x202c399863d1af6 0x21a47008869102a) (w 0x2e44213812510b6 0xbc4272807f0bda 0xf56098884c8793 0x1ac409288690442))))) (q (q (q (q (w 0x139403f83c917ce 0x49443043c985e2 0x21521e4c3c907b3 0x14821e4c3c9024a) (w 0x7241c743dd85e6 0x8f42798422871f 0x42c5848b910bda 0x2b7c4ea838e87c7)) (q (w 0x3ac4b8438f87c6 0xf8c1c7893d12da 0x72429040eb85e6 0x3ac5f380e3071f) (w 0x2c644b343e785e6 0x202c4f483e7127a 0xbcc0758be70d62 0xaec61b40eb81c6))) (q (q (w 0x23fc48689050e26 0xf2417980eb11f6 0x38c2075c4e500fe 0x17b458483c9808e) (w 0x47444e43e78216 0x258442f822107d7 0x2f9c35486b112ba 0x88617881db07ce)) (q (w 0x44c75583a512b5 0x162c2ce887f0f56 0x153c2a58813113a 0x9a431285410a86) (w 0x1aec0cf87130576 0x4e448d895d12c2 0x72456f80a511ee 0x884673813705e2)))) (q (q (q (w 0xe02075c0eb06a2 0x8944ba41138dea 0x178c587818a8443 0x214c277821100c6) (w 0x1ffc6e5882b03ca 0x1894425881100ee 0x216c4348c6f1c02 0xf8c09285a710da)) (q (w 0x199413f83e11612 0x1de2f6810b0c2e 0xbc413fc1af0a41 0x22a21c0c62501c6) (w 0x5441c0c3810262 0x84442941519c02 0x5460a8898702aa 0x134c5ae83a11601))) (q (q (w 0x1dfc39987c3104e 0x251c0aac31105aa 0xf8c03b80e302a2 0x1de17880eb0bda) (w 0x14b412c80930cf9 0x2bc405e80070c6a 0x1df41b286651096 0x180c4bd8d431dae)) (q (w 0x494431886d0dea 0x1ffc2d386a900fe 0x202c4f486e11022 0x218a049c2f10d62) (w 0x24c1888bf9024a 0x21a417886b11016 0x24e5f3812510b6 0xa9c003838b0221)))))) (q (q (q (q (q (w 0xcec57881e5010e 0x28fc11288831082 0x350c76b800d06ca 0x1aec301897b1b62) (w 0x4462d381250dea 0x202c08888650701 0x38c73e87330516 0x1ac440a874f0126)) (q (w 0x3ac178807717ce 0x2f9c358880b0442 0x3ac03b809305e2 0x251c13f8ebe8223) (w 0x24c0718111018a 0xbc403b8be70d62 0x1de07580ad01d6 0x1df437a8f6d16c1))) (q (q (w 0xf9c4ad80d711ee 0x258417888431016 0x1aa403b844d1276 0xa7a03bc6ad01d6) (w 0x289c00340938422 0x1cc2848d07047e 0x9bc42640eb87b6 0x44617888611472)) (q (w 0x27a45928f270039 0x4f452987471456 0x5f408880e30a42 0x42c03f8bf30262) (w 0x3ac27283e905e2 0x3bc40988396803b 0x74482810b17e6 0x20b200ec07701d6)))) (q (q (q (w 0x1cc15a801504ae 0x7459a41118216 0xe720a8c0770222 0x108c00384c70126) (w 0x2b7c47b823d153e 0xf4c6b686a912b2 0x7403b85ed1722 0xe3c4ac409382a2)) (q (w 0x88607182f10d52 0x2b7c05288e512c1 0x544049822114a6 0x7600e8351003a) (w 0x149426283cf0739 0x140418183db0236 0x46e08880768127 0x3454f82271e1d))) (q (q (w 0x55447b41518dea 0x1aa42f68d6d02a2 0x54607182f10126 0x1bd435481ef0a41) (w 0x1ac406288f70d76 0x38c0a8895b0c3e 0x2584178811b10be 0x7435480770126)) (q (w 0x1dc00e8093089a 0x239c28e401d8d5a 0x316073801c80ef 0x1c52d820f028d) (w 0x80c37989370366 0x21b43118a4b0d76 0x19a4092885b10c6 0x13d4656411b85e2))))) (q (q (q (q (w 0x4940618c930c2e 0x19a4062811b0216 0xa3c50140c5803a 0x46e33486f31e66) (w 0x2fd445482bb0d61 0x4c408d8935128e 0xbc4272807f0232 0x51c56f8118828f)) (q (w 0x31600e80c501ce 0x39e00e8b471da1 0x19dc4888c7306ed 0x546092839a828f) (w 0x51c78a880b0d62 0x241407389070c46 0x31600e80c511fe 0x314334810b1b91))) (q (q (w 0x1c1c78540c5803a 0x1a5c348849b040e 0x27dc048883d0566 0xe9431181771026) (w 0x1dc2c5895b02ce 0x24ec3798711150a 0x19a405288f712b2 0x16c128832a80ef)) (q (w 0x26b4176811706ca 0x2cd4048c6690216 0x76c178807715be 0x23da03bc0c5003a) (w 0x44459a40e78236 0x1dc07381db15be 0x3141a880c5003a 0x89c154814c80ef)))) (q (q (q (w 0x185c34d86e707ae 0x31637f86690216 0x7600e80770d52 0x108c15282090465) (w 0x1a8c3c389ad0cea 0xbdc099812b1ab6 0x1de00e835b0216 0xada073cbbd0cf9)) (q (w 0x108a0a3c2f70d46 0x22b46ad86a3021a 0x1bdc1ad810b05ee 0x42c1e48146821b) (w 0x740a6c2f70d46 0x1ac152801482ab 0xf7c33a87870846 0x356c35182c5135a))) (q (q (w 0xd6c08582f7028e 0x1de03b801d02aa 0x1c0449b81d5000d 0x1a7c5c141558cd2) (w 0x189442d417785ee 0x373417141b390d2 0x181c304802f0886 0x1efa017c5ed030a)) (q (w 0x181c30486350742 0x202a0c2c5ed030a 0xd7c19c41d599c6 0x4ac099878702ea) (w 0x1dc0f7c2bd0216 0x17c0358786840f 0x21c15380ba841f 0x86c4464087839a))))))) (q (q (q (q (q (q (w 0x1dc47b82bd0216 0x17c3dd421b840e 0x5ec1af81c105c6 0x4441768a3f06da) (w 0x75202fc2bd0216 0x24ec4ad8167074a 0x15340c286a90fee 0x81c03b805f00ee)) (q (w 0x76c10383510436 0xaf417b4111840e 0x19a452d8154830b 0x4420aac2a10e02) (w 0xa72088c077030a 0x99a0eac5a70dea 0x3b451f420780ee 0x4cc09882ed01e2))) (q (q (w 0x21240f282bd0216 0x1eac04e8b051116 0x1c4c405881313d2 0x4043f1897900f2) (w 0x261c48889471762 0x44c049820717ce 0xba03cc0770222 0x1dc08881130126)) (q (w 0x6000880a805f 0x1ac443d8883110e 0xa8c05682f50d72 0xbb43c38a3f0186) (w 0x42c0958133024a 0xbc0498be7057a 0xbe03c811100ee 0x11608880770089)))) (q (q (q (w 0x256c49d800102cd 0x1aa403b826700be 0x11447b89610fee 0x1aa401786ad089a) (w 0x61408886a9018a 0xf8c4ab400180ee 0x17dc16b402f8002 0xfdc33e8c0d008b)) (q (w 0x3aac22c845d0f9a 0x14bc63a8de90abe 0x7240cf828b04d2 0x245c4a7812510ba) (w 0x266440a8733129a 0x204c4fb87ab1016 0x2fb435888110ffe 0x254c49c848705e2))) (q (q (w 0x240401780011296 0xa24475405f8002 0x18d433e867f08ea 0x4cc04f868d00e2) (w 0x2a9408a883b10a6 0x199443e8e210262 0xf84630861b0516 0x1aec4a9894b0216)) (q (w 0x27dc40a873312ae 0x1ac440887ff1026 0x2404178802f17da 0x17c075885d07b6) (w 0x154419b402f8002 0x325c1a5852f0b2a 0x18944b982690b12 0xe1a02fc1b7090e))))) (q (q (q (q (w 0xd34409816913ee 0x2fb450c86b10696 0x3ac5f9885d129a 0x226c0db805f1272) (w 0x245c4a7810b0262 0xbc188800112a6 0x448082f11296 0xa52017c00103e2)) (q (w 0x336418b867d04e2 0x1dcc16d83af0c6e 0x1ec43d787950f32 0xd5c0174077890e) (w 0x2a6c2a2807680f3 0x87a03bcabd170e 0x12c03b893917e6 0x27dc3ff8141070e))) (q (q (w 0x20443a789a50f56 0x1ac440a880b1026 0xbcc1b88917129e 0x1de0d884e50216) (w 0x2fb43128bf31271 0x4c4008889b00ee 0x7c4085895310a6 0x442e810d12ae)) (q (w 0xbc000894b00f2 0x26944fb80d8805f 0x202c40989570f26 0x1ac408d889b102a) (w 0x24e45f481310392 0x2447688dc910ba 0x252c48b894f0216 0x55448082f10cd2)))) (q (q (q (w 0x40f88001005e 0x409281f0805f 0x120c23c841680ef 0xa3433e852d0eda) (w 0x2bc41bc8635000e 0xc1c3c987ff017a 0x93440a881110fa 0x2fb43898e551302)) (q (w 0xd241b28a3f0cca 0xf8c49c81af1dae 0x226c2d3860312f6 0x346d889490066) (w 0x1bd40d386a91a86 0x254c0178917129e 0x403b885d05e6 0xb544c98300801b))) (q (q (w 0x2604765875d05a6 0x189418881af0166 0x269440a87330f26 0x1e617987131016) (w 0x24e403c81311135 0x253c0bb8093015a 0x1dc42e8953005e 0x7c4000800d12ae)) (q (w 0x301c1c6400d8002 0x16bc1b08c9d143a 0x52c0f840778e06 0x36000802f001a) (w 0xdbc04c829b050d 0x7ba017c675034a 0x600081f1001a 0x30c2006cb870205)))))) (q (q (q (q (q (w 0xe4c3d740998aa2 0xd2c3b58a9d17aa 0x2f618586ce813b 0x3a9206cc3730ddd) (w 0x62437780d30cca 0x14bc35d86c70692 0x1443b840d38b16 0x15c031878680a3)) (q (w 0x8740ec84f680af 0x3ae27d84bd1b46 0x3b664482390731 0x4f2078c10510a5) (w 0x13c0698b99188a 0x2af42438171009a 0x1d3c3c98b0304d2 0xe1c40887ff102a))) (q (q (w 0x1ac440989f70392 0xa447658b9881a7 0x3543428c0d0e4e 0x60c6f4813d086e) (w 0x139403f838700f2 0x1ffc40a874f0f26 0x9a42978b031022 0x13440989f7157a)) (q (w 0x7242438171009e 0x32241cc41018d62 0x334c07689468223 0x375c134847b1226) (w 0x3b60e4858b0b9a 0x2e641a480d91d95 0x148406a8c0d0e4e 0x1e4c0b8804d009e)))) (q (q (q (w 0x1ac440887ff102a 0x1c242b3800681b3 0x214a089c6630406 0x6940634115842a) (w 0x11c20b4cb8502cf 0xe1c0a0809901aa 0x27dc0d885f50472 0x20543a781e91026)) (q (w 0x5e204cc2f30d62 0x1ff20c2c06b0422 0x1020c4c0070caa 0x14bc14040418dee) (w 0x29dc1c382690b12 0x5ac4298053109a 0xb7c272807f0996 0x218c4058999090e))) (q (q (w 0x1aec710882b07c6 0x1ffc436881313ee 0x216c4348dff1022 0x14e00081250f72) (w 0x6960fa828515e5 0x61c2ce8e9d1d55 0x214c0018063034a 0xa2413586650cfa)) (q (w 0x374c2978c970692 0x35fc1348589061e 0x20ac029820d1096 0x1aec1f18e2110c6) (w 0xe6c272807f10da 0x1e4c434848705be 0x27dc3d588150e66 0x37fc40887ff1026))))) (q (q (q (q (w 0x215443087b910b6 0xf52029c001024a 0x139403f831100be 0x215443482df0736) (w 0xc4c42941a590c2 0x4ac41582a700ae 0x1aec3398e211cde 0x1ffc0d2886d00a6)) (q (w 0x37fc409881113ee 0x218442d886910aa 0x4941cd810b0f72 0xa0445040538002) (w 0x132c0698c0919ee 0x1eac40589990002 0x724358881313ee 0x90c1538caa834f))) (q (q (w 0x9e40b9868d1b2a 0x14fc0d3883902e7 0x1c258852d06fe 0xe841df802b004a) (w 0x1fc3dc81051902 0x1ccc14583e309ca 0x204c4fb8e21102a 0x1aec35888110ffe)) (q (w 0x20dc00181250736 0x12f4029885318ba 0x69e3568001110a 0x3aac33e80450e35) (w 0x157c2ce86650f96 0x31d4297804d16b6 0x3024134817110de 0x220c43d848701a6)))) (q (q (q (w 0x4462e8837034e 0x1ab40e4828b10a6 0x1fc3dc84bd0996 0x2054399805309ca) (w 0x27dc3d5880b1332 0x1ac440887ff1026 0xf8c35d81250736 0x2af2008c001110a)) (q (w 0x14b40d883870502 0x32041df800700ea 0x12f4265816b020a 0x348a022c8fb110a) (w 0x214c02288771666 0x1ee400888ff1d8e 0x1d3c02984e500fe 0x27dc4058999102a))) (q (q (w 0x4941cd86b11026 0xfd2008c00107c6 0x120c06587b1181a 0x148406c80d508f2) (w 0x14b41bf889f02fa 0x32041d083bf000e 0xa2c4408853020a 0x4449e891f120a)) (q (w 0x1fc3dc86bb110a 0x1ccc3a7805309ca 0x1ac440987ab102a 0x4600081250736) (w 0x251c09881011151 0x132c00889711222 0x4092839b0f72 0x5cc29f401180a6)))))))) (q (q (q (q (q (q (q (w 0x1c258884506fe 0xefc01580251916 0xc0828c810742 0x1aec1f18885110e) (w 0x250c4c3828b10a6 0x12f4008896d121a 0x1eac40a87330f72 0xe6c02986b11026)) (q (w 0x2282008c001024a 0x264c61d8ae300be 0xc44429835316ba 0x2664272807f0f72) (w 0xe6c358880b134a 0x1b1c0988001024a 0x23fc04c88928057 0x1fc3dc802b11f6))) (q (q (w 0x4c4000805309ca 0x3224059800c8057 0x22940e4892904da 0x24b4486894300ca) (w 0x139403f87b90056 0x202c4d288150f26 0x14c358881313ee 0x4c400081250736)) (q (w 0x1e444f400d8d8e 0x344b6893d120a 0x139403f87b90262 0x1622006c00100a6) (w 0x1ac440989f70cb2 0x341f080108057 0x21b45a18862801b 0x46430885b10d2)))) (q (q (q (w 0xc1400882f318f1 0x20240f980fd1882 0x840128c810a82 0x8240c5804b00ae) (w 0x19cc33a8423054a 0x31c09886a306a6 0x10417b88530256 0x1ee425e800d06b6)) (q (w 0x3600081250216 0x3172008c78d1599 0x222a010c001062a 0x214c27c84bd0396) (w 0x2282022c00103aa 0x1e447c405397f2 0x221a029c31100a6 0xa2c02280530396))) (q (q (w 0x1ac440a880b0e66 0xd4c272807f0f72 0x5dc056839b0042 0x13e45bd813110a6) (w 0x425e8125001a 0x3406e8be6801b 0x452006c0010f72 0x4cc09587870212)) (q (w 0x36000800d0043 0xcd450a8a371945 0x11633c84fb0666 0xe22029c1050e5d) (w 0x1c0465d835b065e 0xb440a140658542 0x18d40bc85fb0096 0xac23a86931c96))))) (q (q (q (q (w 0x26644fb839318ea 0x205440588130e9e 0x24444b981831bfe 0x251c436834512f2) (w 0xe6c4b889351152 0x22f429040758552 0x6c411c83930f62 0x23ec44989070c82)) (q (w 0x26644fb892911fe 0x202c40987930e9e 0x30c3588119102a 0x4c4737834900ea) (w 0x3b4430b869b195a 0x5543dc810b0736 0x3408984cb0cd2 0x139403f8001024a))) (q (q (w 0x642f9820480eb 0x26944fe8ab9199a 0x46412689290f1a 0xc44737834902fa) (w 0x2a434d8cad0262 0x3b4430b802d1d22 0x5543dc810b0736 0x44c33b80750cd2)) (q (w 0x660008125001a 0x203c13b817518ad 0x82016c133057a 0x340a580010032) (w 0x660d2885a801b 0x4331804102a1 0x342db85b1000e 0x21b41ab891080eb)))) (q (q (q (w 0x1d617882f300ea 0x12f42bc84ed08ad 0x16dc2d880070002 0x2444c340ad801a) (w 0x162c63381b704d2 0x2b400685a712e2 0x30a464040c380ea 0x34e11b83a68197)) (q (w 0x42c64984eb07ca 0x261c06183bd0af6 0x162c00081b704d2 0x319c2db85b1000e) (w 0x169c03a80ad12e2 0x5544c340c3801a 0x2444092834504d2 0x1d405689710186))) (q (q (w 0x342dd85a70b16 0x1d40c0802c80eb 0x49400c402d8002 0x17ea00cc00d0b4e) (w 0x1f6c4cc89a51322 0x1d631b84870b9a 0x68c0da808d1055 0x1d413440ad909a)) (q (w 0x24740658863015a 0x1c2dd858b1012 0x4cc00685b70b62 0xb409281b310d2) (w 0x212a03ac3e90002 0x49442680751362 0xb400685bb0b16 0x21841ab801880eb)))))) (q (q (q (q (q (w 0xfa400685a700ea 0x2cc0814019805a 0xd2c3c989a513ee 0x20544058813069a) (w 0x1d61888dff12e6 0x30a430480a30845 0x45f38b910bda 0x24b403a890c8147)) (q (w 0x2b617981b104d2 0x2b407480ed1149 0x2054409879313ee 0x162c25e80a30d62) (w 0x16c400384290b76 0xb436383e90b6e 0x6417984e500fe 0x2112056c001001a))) (q (q (w 0x204c4fb8d0f0972 0x24740658be70d62 0x162c13488871012 0x16dc2d880070b76) (w 0x4cc000800d07d2 0x202448e808c8187 0x71c0d8886f105e 0x2b409980c30346)) (q (w 0x1c2dd800114c6 0xb400685b70b62 0x3202046c01905e6 0x2202056c809123a) (w 0x214c1df80ad1382 0x1c4c40a81330e66 0x64179808d12da 0x16c400385a70002)))) (q (q (q (w 0x66016800d0b6e 0x1d2046c0910735 0x8ec05440ad82fa 0x2340488855015a) (w 0x10a42dd85a70002 0x342db85b1000e 0x139403f802d07d2 0x2132046c2df0032)) (q (w 0x342dd808d0122 0xd34458408d8032 0x25cc64b8c890166 0x20543c9831100ea) (w 0x1d6358880b134a 0xc94136847718b1 0x286464b80b30b9a 0x3354074831102fa))) (q (q (w 0x1c21485bb0b4e 0x1fc01685b70b62 0x4dc00c867709ca 0x202c4d288150f26) (w 0x1ac440989f71a1e 0x234006858b05e6 0x2b60d881408153 0x1ec40568b711819)) (q (w 0xe4c11c807511f6 0x204c3a789f71a1e 0x6c417986b1102a 0x1e44059840c80eb) (w 0x1fc43a3874d134a 0xe4c1f88765015a 0xc9431182f30b9a 0x94a056c1b10622))))) (q (q (q (q (w 0x32240598b5d069a 0x1f6c3c989a51252 0x30e0d882f30fca 0x2b2065c23b1245) (w 0x32c16686230186 0x1c21480750c46 0x8ec5f240758cee 0x404680750152)) (q (w 0x16c400385bb0b16 0xb41f4800d0b6e 0x1d600c84e500fe 0x23600685a707b1) (w 0xbf43b787c1052d 0x1d3c4d2837b0166 0x2054405834d0f26 0xc4417886b11302))) (q (q (w 0x8ec4b340a9835e 0x241404680a90c46 0x169c0008075113e 0x16dc2d880070b76) (w 0x139403f802d001a 0x640aa80190cee 0x200cc0010042 0x1ac1aa40218042)) (q (w 0x49442d84fb10a6 0x101a016c0010032 0x11603884a1008a 0x28a03ac4ed0019) (w 0x42d885b7097a 0x42c649408d801a 0x17242a084568147 0x12f4358881313ee)))) (q (q (q (w 0xb417980010b16 0x34a056c075001a 0x298c099887b0af6 0x2b40468663128e) (w 0x16dc2d8800700ea 0xb4000800d0032 0x137446086bc80eb 0x10141e7806b0876)) (q (w 0x13ec25e83db0816 0x403a808d8762 0x342db85b1000e 0x11203ac02d026e) (w 0x21bc41784fb0762 0x6f40e381b119a6 0x16dc2d880070b76 0x11403a8020808b))) (q (q (w 0x3400c8001005a 0x1c092808c8043 0x8449e85b70b62 0x400685a70032) (w 0xb40838326805b 0x64010893d09f6 0x400685a70b6e 0x129c04d80b8801b)) (q (w 0x13b44ef4019839a 0x49443580218d5e 0x1161778541005b 0x153402280431311) (w 0xcdc2ca8190808b 0xa64148854b0a86 0x38c0e487cf1262 0x20a203ac5410042))))))) (q (q (q (q (q (q (w 0x1e3c3c8874913ee 0x26e09888a6811b 0x93c04e40ad8042 0xd340e480e3011a) (w 0x1d3c3f287471456 0x724071873d1172 0x150401680ad00ea 0x2c5427686b6805b)) (q (w 0x150401689850d5e 0x114272807f0a9a 0x2512016c4cb01e6 0x3d43f240218042) (w 0x1d60e485cd008b 0x7243e783370531 0x11ec03a408d81c6 0x1fc056808d0b2a))) (q (q (w 0x84459893109ca 0x84459809a813b 0xcdc73f8750815b 0x38c23d8c190167) (w 0x2cc4ca40b98392 0xd3405c80750b2a 0x72404e80ad0696 0x1fc2a5854301c6)) (q (w 0x84459893109ca 0x21ac63b8541005a 0x150401088b3024a 0x2612010c02d06e2) (w 0xb401089431166 0x1b14003402182be 0x8f45c8831f0496 0x23b2016c5ed084e)))) (q (q (q (w 0x150403ac7090cc6 0x3a3204ec02112aa 0x2e641a682fd1cfe 0x26c1c387e50f26) (w 0x26143e587d30f66 0x369443581c905de 0x37a42af895512fe 0x24c44bf816b0d8e)) (q (w 0x1692056c021013a 0x15040788c810e5e 0x26644fb8c748167 0x1c32061c78d0f22) (w 0xb6c12287ab1006 0xc743d08307051a 0x121c5cc837506f2 0x23ac0fc40cb8822))) (q (q (w 0x9740ad8003013e 0x274c52684c9004a 0x1c5528c631902 0x66433a8003020a) (w 0xd2437788530ce6 0x2cc4bb80c30196 0x16fc1b8854109ca 0x1aec17784bd12fe)) (q (w 0x2b4214843111da 0x2740758985128a 0x25546d2886b0392 0xb40ef409f8042) (w 0x3ac4a28541013e 0xb604e802112aa 0x262c146824502ad 0xdd41bc831d060e))))) (q (q (q (q (w 0x17343f287930d76 0x1c339826a813f 0xd2442982e911da 0x7242df8371013e) (w 0x121c6d2886b05de 0x26144aa80eb128a 0x17b42138188813f 0x14b4297809f03be)) (q (w 0x3ac4a2802d082a 0xb604e802112aa 0x840168b5f0591 0x70c1878b688043) (w 0xa2a016c2ef01b6 0xd2c19b409d8e66 0x13940168dfc813f 0x48c15c402d9112))) (q (q (w 0x12f426e8c5d01de 0xb462e84dd0d7a 0x22242a78955097a 0x8602180210a82) (w 0x139443580fb001d 0x255425e8889001f 0xbbc45e8cb4805b 0x1d244fb83930f62)) (q (w 0xc44494878f0f22 0x29b446640ad8392 0x22d461583350a1e 0x32b2059c4bd09f6) (w 0x42c64986171a12 0x24c44bf80ad0692 0x2cc04d8669128a 0x15142a88541005a)))) (q (q (q (w 0x1554444854d12aa 0x3a016c0211312 0x3c04493400f897a 0x173431f83370b16) (w 0x13b411b40c3870e 0x2332065c5b11702 0x32c1d588531562 0x1e4c1bd8337089e)) (q (w 0xd341a580c30fca 0x24c44bf80ad0692 0x7244c284870622 0x25544a2800f05de) (w 0x35345c0400f8136 0xb438c800f09f6 0x15442a289551112 0x15044c4854d0aaa))) (q (q (w 0x10c01085bf06e2 0xd341a580b8801f 0x1372010c47b011a 0x236605802d923a) (w 0x15044aa84bd09f2 0x26e021800f12de 0xbbc05f8b291609 0xf0404082b8815b)) (q (w 0x2e602b81e508ca 0x2e405d8089000d 0x1e02b81e504f6 0x1d1c0af80c11311) (w 0x28944a28847017e 0x169c43582ef02c2 0x157423a82da8113 0x1c7c3e685e70f3a)))))) (q (q (q (q (q (w 0x13c0268c0d03ca 0x2b41ff8c21108e 0x8941d287470f4a 0x1bd44a2897703be) (w 0x13943638033076a 0x38c177816b1262 0x2244c285a710d6 0x25bc04d81310426)) (q (w 0xce0218541001e 0x13e17782730641 0xcc4c4886b01c6 0x10c04d81310426) (w 0x238c26e4033824a 0x180c5a989548113 0x26e177830f05b2 0x255425e84f90111))) (q (q (w 0x26c4c480ad8ab2 0x25bc2a0886b0376 0x10c0198889001e 0xa6c784400f824a) (w 0x150403a80408067 0x106021800f121e 0x87c095806b1189 0x153c76f888880eb)) (q (w 0x1044aa8541121e 0x106021800f12de 0x2f0c040806303ad 0x357c38740b9839e) (w 0x353205dc945108e 0x1e9c17f40bf89f6 0x251422e845903be 0x61c09780b90b3a)))) (q (q (q (w 0x2614498897f09ca 0x1ffc07340c180a6 0x2a6c1d0874b1c92 0xe2c0b340c3835a) (w 0xac45e18081170a 0x30c42380cb83c6 0x18dc082886b06b6 0x30e453805312ee)) (q (w 0x1d3c4cc82cf0275 0x62a069c8050ff6 0x32041c28c87004a 0xbdc085869f1da6) (w 0xe0828003000a 0x19f4011866502d1 0x357c00180d306b6 0xfa402989770c6e))) (q (q (w 0x77c061835b0196 0xe029898510d6 0x19941d08e490ddd 0x357c0e38b0d14fe) (w 0xd8405c80c1108e 0x261424381050b76 0x14c05f894503be 0x121c2c58002800b)) (q (w 0x6c44c280bf128a 0x2ea001c86b114e 0x1dbc76182950142 0x9c432187250ea6) (w 0x26943ff8e9b19b2 0x2c342e687db0fbe 0x1445381b10006 0x24c44bf800f121e))))) (q (q (q (q (w 0x18dc2a2855110d6 0x77c4c2848712ee 0x222402980bf128a 0x26242a689550aaa) (w 0x1504021896f0082 0x2ac4476400390a6 0x25542aa888900ca 0x25bc02089890a9a)) (q (w 0x3c48780030a82 0xe0218b810086 0x26242a080ad1111 0xc007890f032e) (w 0x3c487850b000b 0x2ad400240238006 0x8c007890f0006 0x29d2001c1250086))) (q (q (w 0x2d0c53e82cb05a2 0x25dc03a8945090e 0x2e940e040058006 0xbdc35180050422) (w 0x42c0d8898510a6 0x4344c48131114e 0x160aa896f10d6 0x2cc33c83350b81)) (q (w 0x72453a400f89f6 0x31dc4a28985090e 0x8e001896f121e 0x3a32012c04d0281) (w 0x229c1a68ecb1df2 0x1c9c3908b990262 0x8c06f80d5004a 0x1f943c9874f0392)))) (q (q (q (w 0x31dc4a289851812 0x25fc498896f121e 0x3345eb40238006 0x244bb80eb1312) (w 0x21ac06d89850006 0x25546998aba804b 0xc18780db004a 0x230c1aa402590d6)) (q (w 0xc4431b8aaf091a 0x2427d898912ee 0x26140e4800305ce 0x82020c96f121e) (w 0x72472285cf153a 0x255409888a7008a 0x8c01288890082 0x24c44bf8003130a))) (q (q (w 0x1448781c918ee 0x44a010c96f10d6 0x1f944c485c90b16 0xc3a3874f0d6a) (w 0x243c06d81c90b8e 0x162c0ac402398ee 0x72400185c91c72 0x2b7c4c4830f1a82)) (q (w 0x243c444802312aa 0x844b7886b000a 0x172409485ce804b 0x1d3c4d287910fca) (w 0x3122020c7470e9a 0xacc1bf801900c6 0x724020813c8033 0x62022c0031262))))))))) (q (q (q (q (q (q (q (q (w 0xcfc2e7884708ea 0x269c12040198006 0x2694494837b017a 0x643f287db0f26) (w 0x7244bf8003030e 0x660af89890622 0x2e1c1d482390cb5 0x502026c1c90082)) (q (w 0xdec4d3834d00a2 0x1f6c3c989a51252 0x64453804d0fca 0xc44020804501aa) (w 0x25fc001815f1312 0x243c0e48c771262 0x664a2867712de 0x255456f815f1311))) (q (q (w 0x944b7890f0032 0x6643580050042 0x8c4aa8d3309a1 0x243c1878c770006) (w 0x3c444402381b6 0x47c4c4400f8046 0x243c007895515be 0x8400c80231112)) (q (w 0x16002896f10d6 0x197a007c90f02ee 0x660c2860d042e 0x12010c06b05b9) (w 0x26c00240238296 0x3c444886b0376 0x1d7400b8a66804b 0xdd414682fb0ece)))) (q (q (q (w 0x1e340b6816f0f16 0x20743bc88bf0e62 0xc2f780251312 0x6ec4c282ef12fe) (w 0x2224187886b01b6 0x281439f4017801e 0x144aa84bd09f2 0x946998c0e804b)) (q (w 0x36c4a282ef0006 0x3c444830f10d6 0x18dc1d9402592ee 0x5c4bb80251312) (w 0xc44480db061e 0x2614435800f05de 0x142bb8bb6802f 0x29944aa4025802e))) (q (q (w 0x15c4046404585de 0x262402284bd09f2 0x140018017004a 0x24c011886b001e) (w 0xe0218125000a 0xe84002c071152d 0x97c0148704801f 0x1e1c3ba83c30c16)) (q (w 0xda402c4017923a 0x258c1f689888047 0x19d45c240258006 0x1c0c0f3838d0dda) (w 0x116001814c8053 0x243a026c703016d 0x3846814045808a 0x14e107821e80a3))))) (q (q (q (q (w 0x7c02cc2f7058a 0x258c1f68045121e 0xac400a401f8006 0x3a54423810b1186) (w 0x3cc11a89e90fb6 0x2614435801f12aa 0xc4b183ed008a 0x845594063921e)) (q (w 0x51c02c810f058a 0x25bc00f850b05ee 0xc4b183ed00c6 0x66a00fc045121e) (w 0x4b448e4021923a 0x229c1b686eb136e 0x2da2022c58b0b26 0xf4457f84171cc6))) (q (q (w 0x1554444804500c7 0x25fc49885410a8a 0x2554001896305de 0xc444c282af15be) (w 0x25142948a910392 0xdc438c81c9130a 0xfb44c483110b7e 0x21ac00f800312c6)) (q (w 0x23341e98020808b 0x1bac339869b0d3a 0x229c1b6837f04d6 0x16fc4b1858b0b26) (w 0x1dd425080848043 0x4b40e688cd0f0e 0x1961bf8127078e 0x72454a878d0221)))) (q (q (q (w 0x116c58640718c6e 0x724038847b16d6 0xe471140718c6e 0x7242e68b6b0fca) (w 0xe433d8ac88073 0x2da413a84171cc6 0x1d618881c905de 0xe43f287371c45)) (q (w 0x1c403a847b070e 0x37c06a8065114e 0x25fc4988b6901a2 0x25dc31b827507d2) (w 0x72456f89550012 0x26241888283108e 0xc4b182ef06e2 0x15544448021130a))) (q (q (w 0xdc438c85410aa2 0x21ac56f89550b7e 0xc4b183ed1312 0x2eca010c045003e) (w 0x363c14488a7024e 0x2744fb837b1112 0x209c41288470f26 0x2abc3698475091a)) (q (w 0x244bb86370042 0xc4456f8955008a 0xbbc4c283ed1312 0x7c0e4800312c6) (w 0xfb44b1402190d6 0x8b446640398006 0x15c42f68051002e 0xa4c0038846808b)))))) (q (q (q (q (q (w 0x18dc56489850512 0x7441bf804512ee 0x34406d8889024e 0x4b400b4045933a) (w 0x68c01c83710bda 0x49c010896f0ae2 0x233200bc01f0376 0x39bc3398f3b010a)) (q (w 0x1c153862d158a 0x211c04b8017005e 0x7142b8812706fe 0xe400f886b0376) (w 0x114010896f0b5e 0xdc443582ef130a 0x2624188802112de 0x3522003c01f0072))) (q (q (w 0x209a00bc31105de 0x1ec43698c0d1c46 0x1e3431940458ab6 0x120c1d18a950f52) (w 0x25dc0ef8637008a 0x166402780d507ce 0x132c01082ef0b2e 0x24c44bf8213002e)) (q (w 0xc444a28007114e 0x261400f80391312 0x5e001896310d6 0x18dc5648d591999) (w 0x35439083e712ee 0x5c5b483d101be 0x24c400388a70426 0xbbc4c2896312fe)))) (q (q (q (w 0x2624188800310d6 0x1e4a2801f0072 0x229a00bc27d06b1 0x8643af83b10046) (w 0x1d1c66184ab000a 0xab413988471186 0x14344bb80d10c6e 0x2614003800902fe)) (q (w 0x7c1b8886b05de 0xe44c4802112de 0x25dc0968016800b 0x258c052894503fe) (w 0x178c42384990006 0x26144a285270dfa 0x150418880e305de 0x156444481d10b5e))) (q (q (w 0x29400f886b15da 0xc4b1800512aa 0xd1a003c02112de 0x29418880e305de) (w 0x18341088f3a802f 0x5c31a835907f6 0x5e001896312ee 0x1a0427384530b35)) (q (w 0x2ecc2048289079a 0x1fec33281270742 0x2b1473784d30f92 0x21c017850704e6) (w 0x3a5c00b86371186 0x26740e288470956 0xbbc4c2897f1262 0xc442a4855701c6))))) (q (q (q (q (w 0x22242d781870a82 0x258c0528aed0ab2 0x84003896f0006 0x144aa801f10d6) (w 0x1c109836a800f 0xbbc0028955014a 0x21ac0018963003e 0x1e4878247000b)) (q (w 0x31a00bcd091671 0x19a42c5810b06da 0x1a6c15f401f800a 0xdb46498617008e) (w 0x14334810b0043 0x20cc64940238006 0xc94031810b0aa2 0xc4401188a70b26))) (q (q (w 0x25fc49883ed1312 0x2514177800512c6 0x1c4b781c90006 0x1040a1402390d6) (w 0x72417780db0aaa 0x1d1c51589c08083 0xdb447a8068808b 0x39ec293404f8dfe)) (q (w 0x8c0a4800480a3 0x14602885e880c7 0x50a031c58b00c5 0x22240dd80db008a) (w 0x1c012886b05de 0x13e2d7804e808b 0x1160228023000a 0x266c032c3cd0145)))) (q (q (q (w 0x144b180450426 0x1c435800305de 0x6ec6a4404580c6 0x9418882ef1112) (w 0x142031c86b000e 0x18c0f284a71e6e 0x357c25782b30dfe 0xc01180450096)) (q (w 0x2ed2011c00510d6 0x116479856f0e16 0x1143798eef12dd 0x8c002800312c6) (w 0x10bc24740518b16 0x1e3452c80c9014e 0x20743bc873113ee 0xbbc2c685910082))) (q (q (w 0x1d7a020c0db061e 0x2554005879f06ce 0x50c3a389e9045e 0xbbc002800312c6) (w 0x21ac06d8023000e 0xaa41318cc88017 0x12c034c6ff17be 0x25bc00280230016)) (q (w 0x6ec02889890082 0x258c4bf89311112 0x1c00286770006 0x162c01183e910d6) (w 0x164c32888a68017 0x23cc022857d12de 0x1062c589631312 0x258c2c9801f114d))))))) (q (q (q (q (q (q (w 0x265c462401f8006 0x338403581d3119a 0x1a41ca82a906ce 0x162c37f8bdf0952) (w 0x8c00580410d8e 0x7c4b78003000a 0x7e2b8879e8017 0x9418881c91339)) (q (w 0x1e1a020c86b000e 0x2da2022c20b024e 0xbbc002804f0426 0x94188806310d6) (w 0x96020896f000e 0x185c46686a10335 0x19a408585411dfa 0x2c06885bf151e))) (q (q (w 0x1401180030392 0x1c01c89890622 0x94071895506fe 0x36ea005c06310d6) (w 0x324c30b86a10faa 0x150401cc6690216 0x2554068806513ba 0x14011802501c6)) (q (w 0x1c435800b114e 0x7a003c00312c6 0x1c4b78a091e6e 0x9406880e312aa) (w 0x21ac002802300c6 0x141ab890e800b 0x2e2be8400800f 0x15f407d89ef11f9)))) (q (q (q (w 0x8e08e8004803f 0x964a283e703bd 0x372c1638665015d 0x824211404186e2) (w 0x356c0c586a3122a 0xa24085867505da 0x1aec377866513d6 0x2622025c945090e)) (q (w 0x1b42c9804b04ca 0x1ffc0128041108e 0x35843f287930fbe 0x8c4538985090e) (w 0x258c4a281c3061e 0x142df80070006 0x1b410481788097 0x12c51f8915054e))) (q (q (w 0x1e4c1878041108e 0x943ef87ff0fca 0x229c0e184871ac2 0x1c4a280050046) (w 0x26142df800312c6 0x199414489ea8097 0x16c104861d0316 0xb1448a8d091672)) (q (w 0x164c17686a30586 0x121c00280250216 0x229c0e18985128a 0xc4b180070046) (w 0x9840c5404f8096 0x211c237806d016a 0xb1c0ce82310512 0xd2451f802713f6))))) (q (q (q (q (w 0x20344c4804b009e 0x1e4c08583e712ee 0x27b46b089550fca 0x70c4a28985090e) (w 0x8c4538593061e 0x140018963000e 0x29c2025c0050122 0x1c2df804106fa)) (q (w 0x1aec00188f3130a 0x1b42f589148083 0x9243518016809f 0x9c63182ed0486) (w 0x211c53880410c6a 0x1e4c3ff810b009e 0x6dc6b087e50fbe 0x15f435d811d114e))) (q (q (w 0x16fc4b1800711e6 0x2614243804b1112 0xc0028025128a 0x211c2a0804e802f) (w 0xf9c4bb88791686 0x6dc6b087df0ffe 0x2624188811d114e 0x258c0038005002e)) (q (w 0x12c44485bf0006 0x2444a28985090e 0x2440024017800a 0x164c01188a6804f) (w 0x2452011c00312c6 0x20c05a40419ce6 0x11ac2338e6f054e 0x125448a8d8308d2)))) (q (q (q (w 0x1cc28a8041033a 0x7c0fb404b8d76 0x1454115811d0096 0xee4037401f80e6) (w 0x27dc2e58475122a 0x7dc2aa81b9104a 0x68c08e80231112 0x18dc03985150456)) (q (w 0x1c1b8801f1312 0x25dc4c280050b7e 0x3bda025c0170012 0x123473985411a5a) (w 0x12c0ee8847122a 0x68c00f89890c6e 0xdc42df80730456 0x14540118985000e))) (q (q (w 0x5c0048977000a 0xc442a68b1a8013 0x244aa8383014a 0x258c00380050046) (w 0x1da003c0270006 0x19cc776400983da 0xca408587c6802f 0x15bc37a8a4f1242)) (q (w 0x25bc0028955007a 0xc1f3401f800e 0x8c29e89768047 0x7ac423801f1312) (w 0x14444a289850456 0xf44878889061e 0x1c4b7800512aa 0x8e08b805a803f)))))) (q (q (q (q (q (w 0x8aa00fc005003e 0x144400f81e10046 0x14003896f12aa 0x3e400488a6803f) (w 0x2514002800712de 0x10cc00f4009803e 0x1c12011c00312c6 0x211c03080810412)) (q (w 0x1f843fd815d0a82 0x25dc1e28bf90c6e 0x245404580f707ce 0x22240f08025023a) (w 0x2448783110046 0x7c26580cf014a 0x25bc0018963128a 0x264c28005000e))) (q (q (w 0x2c2a00fc56f0081 0x15042ee81ab17c2 0x3fc73983b91e6e 0x7c4c48915028a) (w 0x68c0f5830f108e 0xf41158977121e 0x1cc28d898508be 0x25bc00482f91112)) (q (w 0x1200fc005000e 0x3ddc00c402386ae 0x1fa200cc3bb0422 0x11fc34086650216) (w 0x1f41a4834d02a6 0x25fc49882931616 0x29ea012c6370352 0x101c0f5827908d6)))) (q (q (q (w 0xe8401288470956 0x5b426a807b086a 0x1d544ff87ff02de 0x3bdc41388211046) (w 0x48400c89770c6e 0x47445381a9122a 0x156418c8023121e 0x255447980a501ca)) (q (w 0x1cc17c8889003e 0x258c4c280090a36 0x14003896f0006 0x8aa001c043004e) (w 0xa1a002c1eb00da 0xa6c019803b0686 0x7341b18a790496 0x1e0e6835d012a))) (q (q (w 0x2a004c89512b1 0xdfc0178007123a 0xb6c00987a28033 0xe1c06a802b0862) (w 0x15c00c889d0a42 0x21fc41e858b184e 0xa2c71082690a82 0x43448181c9033e)) (q (w 0x3435d86a90216 0x1ccc2438b030996 0x204c4fb87ab102a 0x1c4c40887ff073e) (w 0x431283e905e6 0x1aa400140138006 0x14a400989650033 0xc1f486ad001a))))) (q (q (q (q (w 0x113c11b82288027 0x3443f859d06fe 0x22200fc1870006 0x8e43b82f70d4a) (w 0xbdc09686a50059 0x4354801e804b 0x2c0c356800d0a52 0xfa440887ff073e)) (q (w 0x9a45c38a630c4a 0x204c4fb8abd0a8a 0x4c00182f30e26 0x3404c889c803f) (w 0x20443ff839f1606 0x18941f482f30e26 0xcbc59c40278006 0x7c35480268057))) (q (q (w 0x220a00fc0030026 0xc145c286d30c6e 0xbdc34f808f193e 0xdb440589a507ce) (w 0x19cc11b8786804f 0x2ccc0d0812d024e 0x170c013871904d6 0x3400086ad0b16)) (q (w 0x9e1b681a30d8e 0x954003891d136d 0x4b43c3400786fe 0x15c00385bd046e) (w 0x49c1bf8025106a 0x9c68685410046 0x14a4000836d0216 0x18941f486ad001a)))) (q (q (q (w 0x1c4c40989f7090e 0x4c53186c705e6 0x7c0e381c90006 0x4d4023802a800f) (w 0x1a8c16182c5075a 0x20bc1ad82f70216 0x71c003889310de 0x298c00f81c90362)) (q (w 0x2714001800d0026 0x339a003c003001a 0x2cd40038003001a 0x20ea003c003001a) (w 0x4e43e889b0162 0x7e4b281971205 0x6bc29083910329 0x259400f818f113a))) (q (q (w 0xc00682f30c4a 0x8e1b08028803f 0xbcc02682731205 0x1c4c4058003001a) (w 0xc000801f05e6 0x16bc0114025800e 0x1c1404082288047 0x25c0938057010e)) (q (w 0x8c48180ab107a 0x74406886c7001a 0xc000837f0ae2 0x7c0068025032a) (w 0x8e00380030002 0x403c804d1205 0x2274001800d12ba 0x7c0118003001a)))))))) (w 0x1aa40018001000e 0x3400140078006 0xc00389c5003f 0xf)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1736825),(1,983093),(2,1013428677709602961),(3,1080947478352011289),(4,554661822953182230305288134681),(5,76472417187314452443332753),(6,1761401),(7,1013428676904230981),(8,15348488242198546415648),(9,76472860080267767102799888),(10,11812520072),(11,13893181606),(12,712757),(13,262470492258846274375459053589),(14,954868682239680565),(15,1761333),(16,8892402617900485361823),(23,11745353873),(28,1085488470771179668),(30,123709353894041),(31,103364361756724),(34,8301994210401518329990),(36,11363487115820214427668),(38,1080987619922812981),(41,1026931228912271413),(44,125357816029237),(46,125908377215129),(47,170161290326080236404376879884821498101791),(51,10268778629),(57,13490135177),(63,876630),(72,1974425),(78,1950094376336334873),(79,18777495598732707710884520403459776543),(84,20771641883031961537639818026889240601),(98,16175079510),(107,15385147569556372856885),(133,167),(134,2072769),(141,2072817),(156,7896107267044367990837),(167,4888588139203884193121089040220293),(177,1949925),(178,8301998720050741059670),(186,11074052148),(189,11611185204),(198,86441664509216638659452942),(199,139103322153119),(201,1153045213960806560),(223,96718677764131257143500817),(224,11141415048),(237,15034138720),(253,123709488275657),(256,11363649243757330726917),(273,14020088499305101885472),(276,10671390806),(277,972894628239057032),(290,499942443484299308),(291,1974465),(301,9335137992516650147926),(313,15385147543165073793044),(318,963883583378350214),(336,16174817457),(341,567044548187584258459097563189),(342,37783101313542317509124113),(346,110512060006553),(350,1466420),(352,36573843402994766131363865),(367,548888),(368,16174882951),(369,103365100077108),(370,1851527),(373,105016045371528),(388,138552827412601),(397,64683176598057553211367477),(401,4612194978516762591264),(406,1085493419378925769),(408,66801047699544089108652085),(414,1253508),(416,103363288014900),(423,1085490663821090912),(425,15369674885),(427,1581209),(428,1876166),(431,103915795562660),(451,12987016787981033013279),(455,36573843402994765862739988),(456,139103322153117),(457,12986944720490987782175),(485,42540184490400455946929042787837460656),(489,15168249991),(494,4464580469338163847188),(499,15369683144),(501,117658012532766),(502,139098422173749),(503,124807187562548),(512,76472675441731484377055377),(559,1031448024021803161),(628,963836847757901897),(666,8449599694788474675347),(704,34156065406625514898464798),(802,117655261069376),(868,9335047914476721348704),(902,111225344864159682825822285),(904,16980517054),(915,1823994134176776196),(921,3547445),(925,3318025),(935,3547417),(940,3547423),(949,1819512527466643500),(963,9798992004),(969,3547457),(983,14942340130748496445506),(989,963857191877648518),(1000,1013427027301343385),(1023,3481969),(1027,131948912115776),(1028,121510330744989),(1037,137454121820307),(1065,1761412),(1067,8892362091551219982469),(1090,139103053717710),(1099,10268737622),(1166,117108525670534),(1175,633901773527669425848832401556),(1192,138546787303454),(1225,1711436585461653564),(1228,3416421),(1234,3416445),(1246,4612172464368527114300),(1266,977365238222078024),(1275,3514721),(1292,36573843402994766265679897),(1311,1564844),(1326,1085481320790540360),(1329,4612231007312170688537),(1391,4612122914324849532953),(1434,117657945710616),(1494,5192923331761425220963724154306720),(1529,125908511432870),(1545,623994323798635259284292280516),(1594,881519697280694527320983674912),(1611,36573843258876829008003104),(1612,96716463898127886784397343),(1616,139104395952316),(1634,96716463925153882997776413),(1718,15168299209),(1774,8892344072204908527752),(1780,2515281262251981731506388558430236),(1791,1693419987324641333),(1808,500954135271504590834185972977202096439313),(1818,7896165820434983075912),(1849,990909029500002437),(1892,11363757331797856657444),(1918,132505044328614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2710727 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x8e001800d1669 0x3442f4007800e 0x7c08d8964804b 0x344b24027800e) (w 0xc35480268053 0xae006889c804f 0x91c016c00d1205 0x82019c0070006)) (q (w 0xfa4085800d0cd2 0x344ac40218006 0x257427480a88077 0xac00680030cee) (w 0x1c01980030042 0x1e00186a9004e 0xa009c01312a1 0x3448d4021869e))) (q (q (w 0xc1788048804f 0xc00380248067 0xa2003c0030d52 0x14a012c003021a) (w 0xb400140418256 0x4c4a54025804a 0x20f401784008027 0x2562021ce210afa)) (q (w 0x344ad4047831e 0xc179838e8093 0x13e1ee80028097 0xac02483530451) (w 0x15409f40518006 0xbcc35888150e9e 0x2562029c1c50006 0x4c449d887f008a)))) (q (q (q (w 0x1441008053006a 0x205404e87330026 0xac0e282f30d62 0x72022c003035e) (w 0x13c022801d8996 0xcc3b5873b0096 0x1ac440a83710e66 0x2a019c00305e6)) (q (w 0x14d43c3400b805e 0x6342e4402f86a6 0x256c38687af0b1e 0xd40a08037005e) (w 0xe1c3b582450e4e 0xc1c1a58a18806b 0x20f4005802b006a 0xe444ac81c91c42))) (q (q (w 0x1aec49d887f0afa 0x37c06a8001001a 0xa404e803301a2 0x27dc40a87590e9e) (w 0x1ac440887ff1026 0x11a005c00305e6 0x71400e80130262 0x12c1b8802b009e)) (q (w 0x1ac440a809d0052 0x3262009c00305e6 0x10c4ac401d835e 0x3435d818f10fe) (w 0x4c06880db0002 0xa34014801d0056 0x27dc3ff80250016 0x205440988110f26))))) (q (q (q (q (w 0xc17980070d62 0xc00686448017 0x344b040138016 0xc141988ca0803b) (w 0x438883491432 0x960018371003e 0x24ec000825b0325 0x9401086f3003e)) (q (w 0xc0098029003a 0x2e03f800b000e 0xba009c0270005 0x1e1a010c5ed07a6) (w 0x17b41a983d31036 0x46c4b0861f0092 0x2594012c0010d76 0x4c005801f1276))) (q (q (w 0x2022005c0070006 0x4e2f680211ada 0xb84404891d0071 0x2a010c10b1dfa) (w 0x38d2005c0030d52 0xe4443f402783fa 0xb0440a8959013a 0xc00082f30d62)) (q (w 0x240c4b0830d0522 0x9451f810d0e22 0x4e4005824d07da 0xc24001801f000e) (w 0x24ea005c003003e 0x3443f4025801a 0x3b244c980268053 0x269440a87330616)))) (q (q (q (w 0x2fcc02040279016 0x4c02c402f8216 0x1c012802d0002 0xc0058a630052) (w 0x286401385808067 0x12430f8dff0582 0x24010801312c2 0xa42df82f3003e)) (q (w 0xcc005831114c6 0xc003807f004a 0x88c1c3801a804f 0x204c4d2827313ee) (w 0x187c6ff89bd1016 0x258402483230c6e 0x3400480210026 0xc440e48adf004e))) (q (q (w 0x1fc01280290066 0x298c2df82f3000e 0xc35480030016 0xbc02681648013) (w 0xec00380250cee 0xf2a00dc0030012 0x1c5c0fd850107b6 0x1914150832d0952)) (q (w 0x1c012801b100e 0xc004803b005a 0x20f200dc0030d52 0x187c15689bd001e) (w 0x7ec18880030c6e 0xedc609400f8a1a 0x3c02485ed0556 0x258400d800b0d8e)))))) (q (q (q (q (q (w 0x94004803b03f6 0x31400c8003000e 0xc00480190076 0x86001800102d6) (w 0x2584009800f0091 0x40fd8003018a 0x9401d80210052 0x1c004801b0032)) (q (w 0x1e011800b0006 0x225c0a28a5d029d 0x1cc092822b12c2 0x256a004c10b07d2) (w 0xc092893b0c46 0xc46ee400b800e 0x27940ed8961112e 0xfa40398125056a))) (q (q (w 0x3e003810b0016 0x225c090885704f9 0x49423481db12c2 0x3c003816306b2) (w 0x1c092895a801f 0x2009c0030c3e 0x4940ed893b08be 0x189400980070006)) (q (w 0x2582007c003001e 0x4e00f81db018a 0x1443f81bf1079 0x1e344de83a10fa2) (w 0x144431b80d70622 0x5145d64005800e 0x1bd435d892f0d92 0xc6c33b800512ca)))) (q (q (q (w 0xc000851112b6 0x240a002c00703b6 0x76c0008005007a 0x4c00780070006) (w 0xf9a002c003001a 0x1c001800100ba 0x16001800d000a 0x12006c091000d)) (q (w 0xfaa002c0030d52 0x35c008400f824a 0x1240858009002a 0xbc4188800f036e) (w 0x1c28a80730006 0x225c4428e728013 0x4944b2810b002e 0xaa004c0070012))) (q (q (w 0xb7c188805f023a 0x741788007026e 0x27c64b400f8006 0x31d46f4830f198a) (w 0xe4c2e685cf0b1e 0x3c08e889d036e 0x1c024813705be 0x132c006801d090e)) (q (w 0x202c4cc88150f26 0xbc4358881313ee 0x9400581250006 0x1fc00380030012) (w 0x1c09283e68013 0x14003800900ba 0xb2002c0030d52 0x1c001801906ae))))) (q (q (w 0x60018001000a 0x415e400385c6 0x1e0008340800b 0x5d2004c00107dd) (w 0x40bd400b8002 0x6000803e801b 0x2c0e0835f000d 0x2003c10b000a)) (q (w 0x619e806705d6 0x1eea003c00710a5 0x1c001800905ca 0x28fc006800106da) (w 0xd7c002810b05da 0x42c1768a3f001a 0xa 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h59 h64 h75 h81 h91 h92 h115 h116 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2710727 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,Z1859,Z2573⟩,⟨⟨Z284,Z3952,Z284,Z284⟩,(R u85 Z1169 85),Z2022,(R Z2883 u64 64)⟩,⟨⟨Z501,Z4068,Z501,Z501⟩,(R u85 Z1482 85),Z2254,(R u127 Z3299 127)⟩,⟨⟨Z721,Z4157,Z721,Z721⟩,Z1646,Z2376,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z967 91),(R u101 Z1895 101),Z2659⟩,⟨⟨Z353,Z3973,Z353,Z353⟩,Z1217,Z2050,(R u121 Z2942 121)⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z4086,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,Z1530,Z2270,Z3321⟩,⟨Z774,Z1712,(R u127 Z2411 127),Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3910,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),Z2770⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4009,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u121 Z1271 121),(R u121 Z2100 121),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R (R Z590 u11 11) u44 44),Z4108,(R (R Z590 u11 11) u44 44),(R (R Z590 u11 11) u44 44)⟩,Z1549,Z2329,Z3399⟩,⟨Z792,Z1757,Z2437,Z3712⟩⟩,⟨⟨⟨Z178,Z3931,Z178,Z178⟩,(R u85 Z1108 85),(R u101 Z1986 101),Z2803⟩,⟨⟨Z474,(R Z4032 u20 20),Z474,Z474⟩,(R (R Z1337 u92 92) u122 122),(R Z2168 u122 122),(R u127 Z3245 127)⟩,⟨⟨Z654,Z4129,Z654,Z654⟩,(R u127 Z1589 127),Z2356,Z3496⟩,⟨Z816,(R u115 Z1808 115),Z2482,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3856,(R u65 Z25 65),(R u65 Z25 65)⟩,Z921,(R Z1867 u116 116),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z288,Z3958,Z288,Z288⟩,Z1182,Z2029,Z2888⟩,⟨⟨Z505,Z4073,Z505,Z505⟩,Z1504,Z2258,Z3303⟩,⟨⟨Z734,Z4165,Z734,Z734⟩,(R Z1654 u92 92),Z2381,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u115 Z972 115),Z1905,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z372,Z3979,Z372,Z372⟩,Z1221,Z2054,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u75 Z551 75),Z4092,(R u75 Z551 75),(R u75 Z551 75)⟩,Z1537,Z2274,Z3327⟩,⟨Z780,Z1732,Z2415,Z3656⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3916,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u101 Z1940 101),Z2790⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R Z4019 u20 20),(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1288,Z2112,Z3178⟩,⟨⟨(R u75 Z595 75),Z4114,(R u75 Z595 75),(R u75 Z595 75)⟩,Z1553,Z2335,Z3434⟩,⟨Z796,Z1761,(R (R Z2458 u44 44) u64 64),Z3718⟩⟩,⟨⟨⟨Z182,Z3936,Z182,Z182⟩,(R u85 Z1112 85),(R u101 Z1996 101),(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨Z484,Z4038,Z484,Z484⟩,(R u91 (R u75 Z1381 75) 91),(R u75 Z2200 75),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R Z670 u69 69),Z4135,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u91 Z1596 91),Z2362,Z3522⟩,⟨Z820,Z1818,Z2486,Z3778⟩⟩⟩,⟨⟨⟨⟨Z35,Z3862,Z35,Z35⟩,Z925,(R u37 Z1873 37),(R u115 Z2636 115)⟩,⟨⟨(R Z298 u69 69),Z3964,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1197,Z2042,(R Z2907 u116 116)⟩,⟨⟨Z509,Z4077,Z509,Z509⟩,Z1513,Z2262,Z3307⟩,⟨(R Z749 u11 11),(R Z1658 u92 92),Z2387,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3900 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1036 u92 92),(R u37 Z1910 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z400,Z3989,Z400,Z400⟩,Z1225,Z2058,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4097,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1541,(R u37 Z2285 37),Z3337⟩,⟨Z784,Z1749,(R u127 Z2420 127),Z3665⟩⟩,⟨⟨⟨Z159,(R Z3922 u20 20),Z159,Z159⟩,(R u21 Z1078 21),(R u37 Z1959 37),Z2794⟩,⟨⟨Z459,(R Z4023 u20 20),Z459,Z459⟩,Z1305,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z618,Z4119,Z618,Z618⟩,(R u91 Z1580 91),Z2343,Z3454⟩,⟨Z807,Z1774,Z2465,Z3747⟩⟩,⟨⟨⟨Z186,Z3941,Z186,Z186⟩,(R u21 Z1133 21),(R u101 Z2000 101),(R u127 Z2841 127)⟩,⟨⟨Z491,Z4042,Z491,Z491⟩,Z1407,(R u75 Z2209 75),(R u127 Z3291 127)⟩,⟨⟨Z698,Z4139,Z698,Z698⟩,Z1606,Z2368,Z3546⟩,⟨Z824,Z1837,Z2553,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,Z929,(R u101 Z1889 101),(R (R (R u115 Z2644 115) u116 116) u123 123)⟩,⟨⟨Z334,Z3969,Z334,Z334⟩,Z1213,Z2046,(R Z2911 u116 116)⟩,⟨⟨(R u75 Z542 75),Z4082,(R u75 Z542 75),(R u75 Z542 75)⟩,Z1519,Z2266,Z3316⟩,⟨(R u75 Z755 75),(R u101 (R u65 Z1692 65) 101),Z2400,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3906,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1932 101),Z2765⟩,⟨⟨Z404,Z3997,Z404,Z404⟩,Z1230,Z2062,(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R Z586 u11 11),Z4103,(R Z586 u11 11),(R Z586 u11 11)⟩,Z1545,(R u101 Z2311 101),Z3352⟩,⟨Z788,Z1753,Z2426,Z3689⟩⟩,⟨⟨⟨Z174,Z3927,Z174,Z174⟩,(R u85 Z1104 85),(R u37 Z1969 37),Z2798⟩,⟨⟨Z469,(R Z4028 u20 20),Z469,Z469⟩,(R (R Z1313 u25 25) u58 58),Z2156,(R Z3206 u122 122)⟩,⟨⟨Z647,Z4124,Z647,Z647⟩,(R u91 Z1585 91),Z2348,Z3467⟩,⟨Z812,Z1798,Z2472,Z3758⟩⟩,⟨⟨⟨Z191,Z3948,Z191,Z191⟩,(R u85 Z1158 85),Z2017,Z2871⟩,⟨⟨Z497,Z4048,Z497,Z497⟩,(R u21 Z1449 21),Z2250,(R u127 Z3295 127)⟩,⟨⟨Z715,Z4146,Z715,Z715⟩,(R Z1631 u64 64),Z2372,Z3564⟩,⟨Z828,(R Z1844 u44 44),(R (R Z2562 u49 49) u58 58),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z904 u20 20),Z1862,Z2586⟩,⟨⟨Z285,Z3953,Z285,Z285⟩,(R u85 Z1170 85),Z2023,(R Z2884 u64 64)⟩,⟨⟨Z502,Z4069,Z502,Z502⟩,Z1496,Z2255,(R u127 Z3300 127)⟩,⟨⟨Z722,Z4158,Z722,Z722⟩,Z1647,Z2378,Z3602⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u115 Z969 115),(R u101 Z1896 101),Z2661⟩,⟨⟨Z365,Z3975,Z365,Z365⟩,Z1218,Z2051,(R u121 Z2943 121)⟩,⟨⟨(R u75 Z547 75),Z4087,(R u75 Z547 75),(R u75 Z547 75)⟩,Z1532,Z2271,Z3322⟩,⟨Z777,Z1724,Z2412,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3912,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),(R u101 Z1937 101),Z2771⟩,⟨⟨(R u65 Z437 65),Z4011,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 (R u91 Z1274 91) 121),(R u121 Z2102 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z591 u44 44),Z4110,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1550,Z2330,Z3417⟩,⟨Z793,Z1758,Z2439,Z3713⟩⟩,⟨⟨⟨Z179,Z3932,Z179,Z179⟩,(R u85 Z1109 85),(R u101 Z1987 101),Z2804⟩,⟨⟨Z475,Z4035,Z475,Z475⟩,(R (R Z1338 u92 92) u122 122),(R Z2169 u122 122),(R u127 Z3246 127)⟩,⟨⟨Z660,Z4130,Z660,Z660⟩,(R u91 Z1591 91),Z2358,Z3517⟩,⟨Z817,(R u115 Z1810 115),Z2483,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,Z922,(R Z1868 u116 116),(R Z2592 u122 122)⟩,⟨⟨Z291,Z3959,Z291,Z291⟩,Z1190,Z2030,Z2889⟩,⟨⟨Z506,Z4074,Z506,Z506⟩,Z1507,Z2259,Z3304⟩,⟨(R Z745 u11 11),(R Z1655 u92 92),Z2382,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u115 (R u91 Z980 91) 115),(R u37 Z1907 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z379,(R Z3981 u20 20),Z379,Z379⟩,Z1222,Z2055,(R (R u59 (R (R Z3024 u27 27) u51 51) 59) u63 63)⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4093,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,Z1538,Z2275,Z3328⟩,⟨Z781,Z1734,(R u127 Z2416 127),Z3658⟩⟩,⟨⟨⟨Z141,Z3918,Z141,Z141⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1941 101),Z2791⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R Z4020 u20 20),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1299,Z2117,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u75 Z596 75),Z4115,(R u75 Z596 75),(R u75 Z596 75)⟩,Z1556,Z2340,Z3436⟩,⟨Z797,Z1763,(R Z2459 u64 64),Z3742⟩⟩,⟨⟨⟨Z183,Z3937,Z183,Z183⟩,Z1129,(R u101 Z1997 101),(R u115 Z2838 115)⟩,⟨⟨Z486,Z4039,Z486,Z486⟩,(R u91 (R u75 Z1384 75) 91),Z2201,(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z671,Z4136,Z671,Z671⟩,(R u127 (R u91 Z1597 91) 127),Z2365,Z3524⟩,⟨Z821,Z1825,Z2487,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,Z926,(R u37 Z1876 37),(R u115 Z2639 115)⟩,⟨⟨(R Z323 u5 5),Z3966,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1202,Z2043,(R Z2908 u116 116)⟩,⟨⟨Z511,Z4079,Z511,Z511⟩,Z1515,Z2263,Z3308⟩,⟨(R u75 Z751 75),Z1659,Z2389,Z3619⟩⟩,⟨⟨⟨Z87,Z3901,Z87,Z87⟩,(R (R Z1037 u92 92) u116 116),(R u37 Z1911 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z401,Z3990,Z401,Z401⟩,Z1226,Z2059,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4098,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1542,(R u101 Z2304 101),Z3339⟩,⟨Z785,Z1750,Z2421,Z3666⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3923,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1080 21),(R u37 Z1960 37),Z2795⟩,⟨⟨Z460,(R Z4024 u20 20),Z460,Z460⟩,(R (R Z1310 u25 25) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z621,Z4120,Z621,Z621⟩,Z1582,Z2344,Z3456⟩,⟨Z808,(R Z1791 u51 51),Z2466,Z3749⟩⟩,⟨⟨⟨Z187,(R Z3943 u20 20),Z187,Z187⟩,(R u21 Z1144 21),Z2009,(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z492,Z4044,Z492,Z492⟩,Z1410,(R u75 Z2211 75),(R u127 Z3292 127)⟩,⟨⟨Z700,Z4142,Z700,Z700⟩,(R Z1628 u64 64),Z2369,Z3550⟩,⟨Z825,(R Z1839 u44 44),Z2554,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z930 u81 81),(R u101 Z1890 101),(R (R (R u115 Z2645 115) u116 116) u123 123)⟩,⟨⟨Z335,Z3970,Z335,Z335⟩,Z1214,Z2047,(R u121 Z2939 121)⟩,⟨⟨(R u75 Z543 75),Z4083,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1525,Z2267,Z3317⟩,⟨(R u75 Z757 75),(R u101 (R u65 Z1698 65) 101),(R Z2406 u63 63),Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3907,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1933 101),Z2766⟩,⟨⟨Z405,Z3999,Z405,Z405⟩,Z1231,Z2063,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z4104,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,Z1546,(R u101 Z2317 101),Z3357⟩,⟨Z789,Z1754,(R u127 Z2427 127),Z3707⟩⟩,⟨⟨⟨Z175,Z3928,Z175,Z175⟩,(R u85 Z1105 85),(R u37 Z1970 37),Z2799⟩,⟨⟨Z471,(R Z4029 u20 20),Z471,Z471⟩,(R Z1314 u58 58),(R Z2164 u122 122),(R Z3207 u122 122)⟩,⟨⟨Z648,Z4125,Z648,Z648⟩,(R u127 (R u91 Z1586 91) 127),Z2351,Z3488⟩,⟨Z813,(R u115 Z1799 115),Z2475,Z3759⟩⟩,⟨⟨⟨Z247,Z3949,Z247,Z247⟩,(R u85 Z1159 85),Z2019,Z2878⟩,⟨⟨Z498,Z4065,Z498,Z498⟩,(R u21 Z1461 21),Z2251,(R u127 Z3296 127)⟩,⟨⟨Z718,Z4154,Z718,Z718⟩,(R Z1632 u64 64),Z2373,Z3566⟩,⟨(R u21 (R u1 Z836 1) 21),Z1846,(R (R Z2563 u49 49) u58 58),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z906 u20 20),(R Z1865 u116 116),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z286,Z3955,Z286,Z286⟩,(R u85 Z1171 85),Z2025,(R Z2885 u64 64)⟩,⟨⟨Z503,Z4070,Z503,Z503⟩,Z1500,Z2256,Z3301⟩,⟨⟨Z723,Z4162,Z723,Z723⟩,Z1652,Z2379,Z3608⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z970 91),(R u101 Z1898 101),Z2664⟩,⟨⟨Z366,Z3977,Z366,Z366⟩,Z1219,Z2052,(R u121 Z2944 121)⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z4088,(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,Z1533,Z2272,Z3323⟩,⟨Z778,Z1726,Z2413,Z3653⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3914,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1062 85),(R u101 Z1938 101),Z2776⟩,⟨⟨(R u65 Z440 65),Z4013,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 (R u91 Z1277 91) 121),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨⟨(R u75 Z592 75),Z4111,(R u75 Z592 75),(R u75 Z592 75)⟩,Z1551,Z2332,Z3432⟩,⟨Z794,Z1759,(R (R Z2456 u44 44) u64 64),Z3715⟩⟩,⟨⟨⟨Z180,Z3934,Z180,Z180⟩,(R u85 Z1110 85),(R u101 Z1988 101),Z2806⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,(R Z1339 u122 122),Z2170,(R u127 Z3247 127)⟩,⟨⟨(R Z665 u69 69),Z4131,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u127 (R u91 Z1592 91) 127),Z2359,Z3519⟩,⟨Z818,(R u115 Z1811 115),Z2484,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,Z923,(R Z1869 u116 116),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z292,Z3961,Z292,Z292⟩,Z1191,Z2031,Z2901⟩,⟨⟨Z507,Z4075,Z507,Z507⟩,Z1511,Z2260,Z3305⟩,⟨(R Z746 u11 11),Z1656,Z2383,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3896,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u115 (R u91 Z982 91) 115),(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z389,Z3983,Z389,Z389⟩,Z1223,Z2056,Z3052⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4095,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1539,Z2276,Z3331⟩,⟨Z782,Z1735,Z2417,Z3661⟩⟩,⟨⟨⟨Z150,Z3919,Z150,Z150⟩,Z1076,Z1957,Z2792⟩,⟨⟨(R u65 Z449 65),(R Z4021 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1300,Z2135,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u75 Z600 75),Z4116,(R u75 Z600 75),(R u75 Z600 75)⟩,Z1561,Z2341,Z3437⟩,⟨Z805,Z1765,(R (R Z2460 u44 44) u64 64),Z3745⟩⟩,⟨⟨⟨Z184,Z3938,Z184,Z184⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R u115 Z2839 115)⟩,⟨⟨Z488,Z4040,Z488,Z488⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u75 Z2203 75),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z694,Z4137,Z694,Z694⟩,(R u127 (R u91 Z1598 91) 127),Z2366,Z3525⟩,⟨Z822,Z1828,(R u121 (R u115 Z2516 115) 121),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,Z927,(R u37 Z1879 37),(R (R (R u115 Z2641 115) u116 116) u123 123)⟩,⟨⟨Z331,Z3967,Z331,Z331⟩,(R Z1203 u20 20),Z2044,Z2909⟩,⟨⟨(R u75 Z539 75),Z4080,(R u75 Z539 75),(R u75 Z539 75)⟩,Z1516,Z2264,Z3309⟩,⟨Z752,(R u37 (R u1 Z1666 1) 37),Z2391,Z3620⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,(R Z1038 u116 116),(R u37 Z1912 37),Z2753⟩,⟨⟨Z402,Z3993,Z402,Z402⟩,Z1227,Z2060,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R u75 Z560 75),Z4099,(R u75 Z560 75),(R u75 Z560 75)⟩,Z1543,(R u101 Z2307 101),Z3341⟩,⟨Z786,Z1751,(R u127 Z2424 127),Z3668⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3925,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1083 21),(R u37 Z1961 37),Z2796⟩,⟨⟨Z462,(R Z4025 u20 20),Z462,Z462⟩,(R (R Z1311 u25 25) u58 58),(R (R Z2142 u41 41) u58 58),Z3187⟩,⟨⟨Z622,Z4121,Z622,Z622⟩,(R u127 Z1583 127),Z2345,Z3458⟩,⟨Z809,Z1796,Z2468,Z3752⟩⟩,⟨⟨⟨Z188,Z3944,Z188,Z188⟩,(R u85 Z1156 85),Z2011,(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z495,Z4046,Z495,Z495⟩,Z1413,(R u75 Z2214 75),(R u127 Z3293 127)⟩,⟨⟨Z709,Z4144,Z709,Z709⟩,(R Z1629 u64 64),Z2370,Z3551⟩,⟨Z826,(R Z1842 u44 44),Z2557,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z932 u81 81),(R u101 Z1891 101),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z336,Z3971,Z336,Z336⟩,Z1215,Z2048,(R u121 Z2940 121)⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z4084,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,Z1527,Z2268,Z3318⟩,⟨(R u75 Z761 75),(R u101 (R u65 Z1703 65) 101),(R Z2408 u63 63),Z3644⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3908,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u21 Z1048 21),(R u101 Z1934 101),Z2767⟩,⟨⟨Z406,Z4001,Z406,Z406⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨⟨(R (R Z588 u11 11) u44 44),Z4105,(R (R Z588 u11 11) u44 44),(R (R Z588 u11 11) u44 44)⟩,Z1547,(R u101 Z2320 101),Z3378⟩,⟨Z790,Z1755,(R u127 Z2428 127),Z3708⟩⟩,⟨⟨⟨Z176,Z3929,Z176,Z176⟩,(R u85 Z1106 85),(R u37 Z1972 37),Z2801⟩,⟨⟨Z472,(R Z4030 u20 20),Z472,Z472⟩,Z1331,(R Z2166 u122 122),(R Z3209 u122 122)⟩,⟨⟨Z650,Z4127,Z650,Z650⟩,Z1587,Z2353,Z3491⟩,⟨Z814,Z1800,Z2477,Z3760⟩⟩,⟨⟨⟨Z261,Z3950,Z261,Z261⟩,(R u85 Z1167 85),Z2020,(R Z2880 u64 64)⟩,⟨⟨Z499,Z4066,Z499,Z499⟩,(R u85 Z1475 85),Z2252,(R u127 Z3297 127)⟩,⟨⟨Z719,Z4155,Z719,Z719⟩,Z1634,Z2374,Z3568⟩,⟨Z883,Z1848,(R (R Z2565 u49 49) u58 58),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,Z920,Z1866,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z287,Z3957,Z287,Z287⟩,Z1180,Z2028,Z2887⟩,⟨⟨Z504,Z4071,Z504,Z504⟩,Z1501,Z2257,Z3302⟩,⟨⟨Z724,Z4163,Z724,Z724⟩,(R Z1653 u92 92),Z2380,Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u115 (R u91 Z971 91) 115),(R u101 (R Z1904 u69 69) 101),(R (R Z2671 u20 20) u51 51)⟩,⟨⟨Z371,Z3978,Z371,Z371⟩,Z1220,Z2053,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4091,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1536,Z2273,Z3325⟩,⟨Z779,Z1728,(R u127 Z2414 127),Z3654⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3915,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 Z1064 85),(R u101 Z1939 101),Z2778⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R Z4017 u20 20),(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u121 Z1280 121),(R u121 Z2109 121),Z3158⟩,⟨⟨(R u75 Z593 75),Z4112,(R u75 Z593 75),(R u75 Z593 75)⟩,Z1552,Z2333,Z3433⟩,⟨Z795,Z1760,(R Z2457 u44 44),Z3716⟩⟩,⟨⟨⟨Z181,Z3935,Z181,Z181⟩,(R u85 Z1111 85),(R u101 Z1995 101),(R (R Z2832 u51 51) u63 63)⟩,⟨⟨Z479,Z4037,Z479,Z479⟩,(R (R Z1340 u92 92) u122 122),(R (R (R Z2192 u11 11) u41 41) u44 44),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨(R Z666 u69 69),Z4133,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u127 Z1595 127),Z2361,Z3521⟩,⟨Z819,Z1813,Z2485,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3861,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z924,(R Z1870 u116 116),(R u115 Z2633 115)⟩,⟨⟨(R Z296 u69 69),(R Z3963 u20 20),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1196,Z2034,(R Z2906 u116 116)⟩,⟨⟨Z508,Z4076,Z508,Z508⟩,Z1512,Z2261,Z3306⟩,⟨(R Z747 u11 11),(R Z1657 u92 92),Z2386,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3897,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1018,(R u37 Z1909 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z391,Z3987,Z391,Z391⟩,Z1224,Z2057,(R u59 Z3061 59)⟩,⟨⟨(R u75 Z556 75),Z4096,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1540,(R u37 Z2278 37),Z3333⟩,⟨Z783,Z1737,(R u127 Z2418 127),Z3663⟩⟩,⟨⟨⟨Z156,Z3920,Z156,Z156⟩,(R u21 Z1077 21),Z1958,Z2793⟩,⟨⟨(R u65 Z450 65),(R Z4022 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1302,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z617 u92 92),Z4118,(R Z617 u92 92),(R Z617 u92 92)⟩,(R (R Z1579 u27 27) u63 63),Z2342,Z3439⟩,⟨Z806,Z1770,(R (R Z2461 u44 44) u64 64),Z3746⟩⟩,⟨⟨⟨Z185,Z3940,Z185,Z185⟩,(R u21 Z1132 21),(R u101 Z1999 101),(R u127 Z2840 127)⟩,⟨⟨Z489,Z4041,Z489,Z489⟩,Z1406,(R u75 Z2205 75),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z697,Z4138,Z697,Z697⟩,(R u127 Z1599 127),Z2367,Z3545⟩,⟨Z823,Z1830,Z2541,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,Z928,(R u37 (R Z1888 u5 5) 37),(R (R (R u115 Z2642 115) u116 116) u123 123)⟩,⟨⟨Z333,Z3968,Z333,Z333⟩,(R Z1205 u20 20),Z2045,(R Z2910 u116 116)⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z4081,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,Z1518,Z2265,Z3310⟩,⟨Z753,(R u37 (R u1 Z1672 1) 37),Z2395,Z3632⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3904,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1039 u92 92) u116 116),(R u37 Z1913 37),Z2764⟩,⟨⟨Z403,Z3995,Z403,Z403⟩,Z1228,Z2061,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,Z1544,(R u101 Z2310 101),Z3351⟩,⟨Z787,Z1752,(R u127 Z2425 127),Z3670⟩⟩,⟨⟨⟨Z173,Z3926,Z173,Z173⟩,(R u85 Z1103 85),(R u37 Z1962 37),Z2797⟩,⟨⟨Z463,(R Z4026 u20 20),Z463,Z463⟩,(R (R Z1312 u25 25) u58 58),(R (R Z2143 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨⟨Z645,Z4122,Z645,Z645⟩,(R u91 Z1584 91),Z2346,Z3460⟩,⟨Z811,(R u115 Z1797 115),Z2470,Z3756⟩⟩,⟨⟨⟨Z189,Z3946,Z189,Z189⟩,(R u85 Z1157 85),Z2016,Z2859⟩,⟨⟨Z496,Z4047,Z496,Z496⟩,Z1447,(R Z2217 u123 123),(R u127 Z3294 127)⟩,⟨⟨Z710,Z4145,Z710,Z710⟩,(R Z1630 u64 64),Z2371,Z3563⟩,⟨Z827,(R Z1843 u44 44),Z2560,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z934 u81 81),(R u101 Z1894 101),Z2658⟩,⟨⟨(R Z352 u69 69),Z3972,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1216,Z2049,(R u121 Z2941 121)⟩,⟨⟨(R u75 Z545 75),Z4085,(R u75 Z545 75),(R u75 Z545 75)⟩,Z1529,Z2269,Z3319⟩,⟨(R u75 Z763 75),(R u101 (R u65 Z1704 65) 101),Z2409,Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1052 21),(R u101 Z1935 101),Z2768⟩,⟨⟨(R u1 Z411 1),Z4006,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1268 121),(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨⟨(R (R Z589 u11 11) u44 44),Z4106,(R (R Z589 u11 11) u44 44),(R (R Z589 u11 11) u44 44)⟩,Z1548,Z2325,Z3390⟩,⟨Z791,Z1756,Z2435,Z3710⟩⟩,⟨⟨⟨Z177,Z3930,Z177,Z177⟩,(R u85 Z1107 85),(R u101 Z1985 101),Z2802⟩,⟨⟨Z473,(R Z4031 u20 20),Z473,Z473⟩,(R (R Z1336 u92 92) u122 122),(R Z2167 u122 122),(R Z3210 u122 122)⟩,⟨⟨Z651,Z4128,Z651,Z651⟩,(R u127 Z1588 127),Z2354,Z3495⟩,⟨Z815,(R u115 Z1801 115),Z2478,Z3761⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3951,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1168 85),Z2021,(R Z2881 u64 64)⟩,⟨⟨Z500,Z4067,Z500,Z500⟩,(R u85 Z1481 85),Z2253,(R u127 Z3298 127)⟩,⟨⟨Z720,Z4156,Z720,Z720⟩,Z1635,Z2375,Z3569⟩,⟨Z901,Z1853,(R Z2567 u58 58),Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
